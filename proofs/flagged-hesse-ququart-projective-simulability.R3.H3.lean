import OMAReductions.R_flagged_hesse_ququart_projective_simulability_R3
import Mathlib

/-!
Problem: flagged-hesse-ququart-projective-simulability.R3.H3
Strict real-linear separation of any non-projective-simulable ququart POVM from
the compact convex set of projectively simulable families, via compactness of the
set of projective measurements, Caratheodory / IsCompact.convexHull, and geometric
Hahn-Banach separation.
-/

open OMA.S_flagged_hesse_ququart_projective_simulability
open OMA.R_flagged_hesse_ququart_projective_simulability_R3
open Matrix
open scoped BigOperators

section FlaggedHesseR3H3

/-- The set of `N`-outcome projective measurements on `ℂ⁴`. -/
private def pvmSet (N : ℕ) : Set (Fin N → M4) :=
  { P | (∀ a, (P a)ᴴ = P a ∧ P a * P a = P a) ∧
        (∀ a b, a ≠ b → P a * P b = 0) ∧
        (∑ a, P a) = 1 }

private lemma pvmSet_isClosed (N : ℕ) : IsClosed (pvmSet N) := by
  have h1 : IsClosed (⋂ a : Fin N, { P : Fin N → M4 | (P a)ᴴ = P a }) := by
    refine isClosed_iInter fun a => isClosed_eq ?_ (continuous_apply a)
    exact continuous_pi fun i => continuous_pi fun j =>
      continuous_star.comp ((continuous_apply i).comp ((continuous_apply j).comp (continuous_apply a)))
  have h2 : IsClosed (⋂ a : Fin N, { P : Fin N → M4 | P a * P a = P a }) :=
    isClosed_iInter fun a => isClosed_eq ((continuous_apply a).mul (continuous_apply a)) (continuous_apply a)
  have h3 : IsClosed (⋂ a : Fin N, ⋂ b : Fin N, ⋂ _ : a ≠ b, { P : Fin N → M4 | P a * P b = 0 }) :=
    isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ =>
      isClosed_eq ((continuous_apply a).mul (continuous_apply b)) continuous_const
  have h4 : IsClosed { P : Fin N → M4 | (∑ a, P a) = 1 } :=
    isClosed_eq (continuous_finsetSum Finset.univ fun a _ => continuous_apply a) continuous_const
  have heq : pvmSet N =
      ((⋂ a : Fin N, { P : Fin N → M4 | (P a)ᴴ = P a }) ∩
       (⋂ a : Fin N, { P : Fin N → M4 | P a * P a = P a })) ∩
      ((⋂ a : Fin N, ⋂ b : Fin N, ⋂ _ : a ≠ b, { P : Fin N → M4 | P a * P b = 0 }) ∩
       { P : Fin N → M4 | (∑ a, P a) = 1 }) := by
    ext P
    simp only [pvmSet, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, forall_and]
  rw [heq]
  exact (h1.inter h2).inter (h3.inter h4)

private lemma projector_entry_norm_le_one {A : M4} (hH : Aᴴ = A) (hI : A * A = A) (i j : Fin 4) :
    ‖A i j‖ ≤ 1 := by
  have hdiag : (A * A) i i = A i i := congrFun (congrFun hI i) i
  have hsum : (A * A) i i = ∑ k : Fin 4, ((‖A i k‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hki : A k i = star (A i k) := by
      have h := congrFun (congrFun hH k) i
      simpa [conjTranspose_apply] using h.symm
    rw [hki, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hre : ∑ k : Fin 4, ‖A i k‖ ^ 2 = (A i i).re := by
    have h := congrArg Complex.re (hsum.symm.trans hdiag)
    simp only [Complex.re_sum, Complex.ofReal_re] at h
    exact h
  have hle_diag : ‖A i i‖ ^ 2 ≤ (A i i).re := by
    have h := Finset.single_le_sum (f := fun k : Fin 4 => ‖A i k‖ ^ 2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ i)
    linarith
  have hdiag_le_one : (A i i).re ≤ 1 := by
    have h1 : (A i i).re ^ 2 ≤ ‖A i i‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      nlinarith [sq_nonneg (A i i).im]
    nlinarith
  have hsq_le : ‖A i j‖ ^ 2 ≤ 1 := by
    have h := Finset.single_le_sum (f := fun k : Fin 4 => ‖A i k‖ ^ 2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ j)
    linarith
  nlinarith [norm_nonneg (A i j)]

private lemma pvmSet_isCompact (N : ℕ) : IsCompact (pvmSet N) := by
  have hbox : IsCompact (Set.pi Set.univ fun _ : Fin N =>
      Set.pi Set.univ fun _ : Fin 4 =>
        Set.pi Set.univ fun _ : Fin 4 => Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
      isCompact_closedBall (0 : ℂ) 1
  refine hbox.of_isClosed_subset (pvmSet_isClosed N) ?_
  intro P hP a _ i _ j _
  rw [Metric.mem_closedBall, dist_zero_right]
  exact projector_entry_norm_le_one (hP.1 a).1 (hP.1 a).2 i j

private def toCoord (N : ℕ) : (Fin N → M4) ≃ₗ[ℝ] (Fin N × Fin 4 × Fin 4 → ℂ) where
  toFun M p := M p.1 p.2.1 p.2.2
  invFun v a i j := v (a, i, j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma continuous_toCoord (N : ℕ) : Continuous (toCoord N) :=
  continuous_pi fun p =>
    (continuous_apply p.2.2).comp ((continuous_apply p.2.1).comp (continuous_apply p.1))

private lemma isCompact_convexHull_of_isCompact {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {S : Set E} (hS : IsCompact S) :
    IsCompact (convexHull ℝ S) := by
  classical
  let K : ℕ := Module.finrank ℝ E + 1
  let T : Set ((Fin K → ℝ) × (Fin K → E)) :=
    stdSimplex ℝ (Fin K) ×ˢ Set.pi Set.univ fun _ : Fin K => S
  let Φ : (Fin K → ℝ) × (Fin K → E) → E := fun p => ∑ i : Fin K, p.1 i • p.2 i
  have hT : IsCompact T :=
    (isCompact_stdSimplex ℝ (Fin K)).prod (isCompact_univ_pi fun _ => hS)
  have hΦ : Continuous Φ :=
    continuous_finsetSum Finset.univ fun i _ =>
      ((continuous_apply i).comp continuous_fst).smul ((continuous_apply i).comp continuous_snd)
  have heq : convexHull ℝ S = Φ '' T := by
    apply Set.Subset.antisymm
    · intro x hx
      rw [convexHull_eq_union] at hx
      simp only [Set.mem_iUnion, exists_prop] at hx
      rcases hx with ⟨t, htS, haff, hxt⟩
      have ht_ne : t.Nonempty := by
        rw [← Finset.coe_nonempty, ← convexHull_nonempty_iff (𝕜 := ℝ)]
        exact ⟨x, hxt⟩
      obtain ⟨x₀, hx₀⟩ := ht_ne
      have hcard : t.card ≤ K := by
        have h := haff.card_le_finrank_succ
        rw [Fintype.card_coe] at h
        exact h.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
      rw [Finset.convexHull_eq] at hxt
      rcases hxt with ⟨f, hf0, hfsum, hcm⟩
      let e : Fin t.card ≃ t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
      let w : Fin K → ℝ := fun i =>
        if hi : i.1 < t.card then f (e ⟨i.1, hi⟩).1 else 0
      let P : Fin K → E := fun i =>
        if hi : i.1 < t.card then (e ⟨i.1, hi⟩).1 else x₀
      refine ⟨(w, P), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · intro i
        dsimp [w]
        split_ifs with hi
        · exact hf0 _ (e ⟨i.1, hi⟩).2
        · exact le_rfl
      · have hsum_split : (∑ i : Fin K, w i) = ∑ j : Fin t.card, f (e j).1 := by
          let emb : Fin t.card ↪ Fin K := ⟨Fin.castLE hcard, Fin.castLE_injective hcard⟩
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
          · rw [Finset.sum_map]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp [w, emb, j.isLt]
          · intro i _ hi
            simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists] at hi
            have hge : ¬ i.1 < t.card := by
              intro hlt
              exact hi ⟨i.1, hlt⟩ (Fin.ext rfl)
            simp [w, hge]
        rw [hsum_split]
        rw [← Finset.sum_coe_sort t f] at hfsum
        exact (Fintype.sum_equiv e _ _ fun _ => rfl).trans hfsum
      · intro i _
        dsimp [P]
        split_ifs with hi
        · exact htS (e ⟨i.1, hi⟩).2
        · exact htS hx₀
      · dsimp [Φ]
        have hsum_vec : (∑ i : Fin K, w i • P i) = ∑ j : Fin t.card, f (e j).1 • (e j).1 := by
          let emb : Fin t.card ↪ Fin K := ⟨Fin.castLE hcard, Fin.castLE_injective hcard⟩
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
          · rw [Finset.sum_map]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp [w, P, emb, j.isLt]
          · intro i _ hi
            simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists] at hi
            have hge : ¬ i.1 < t.card := by
              intro hlt
              exact hi ⟨i.1, hlt⟩ (Fin.ext rfl)
            simp [w, hge]
        rw [hsum_vec]
        have hcm' : t.centerMass f id = ∑ a ∈ t, f a • a :=
          Finset.centerMass_eq_of_sum_1 t id hfsum
        rw [← hcm, hcm', ← Finset.sum_coe_sort t (fun a => f a • a)]
        exact Fintype.sum_equiv e _ _ fun _ => rfl
    · rintro x ⟨⟨w, P⟩, ⟨⟨hw0, hwsum⟩, hP⟩, rfl⟩
      have hcm : Finset.univ.centerMass w P = ∑ i : Fin K, w i • P i :=
        Finset.centerMass_eq_of_sum_1 Finset.univ P hwsum
      dsimp only [Φ]
      rw [← hcm]
      exact Finset.univ.centerMass_mem_convexHull (fun i _ => hw0 i) (by linarith)
        (fun i _ => hP i (Set.mem_univ i))
  rw [heq]
  exact hT.image hΦ

private lemma projSimulable_iff_mem_convexHull {N : ℕ} (M : Fin N → M4) :
    IsProjSimulable M ↔ M ∈ convexHull ℝ (pvmSet N) := by
  constructor
  · rintro ⟨L, p, P, _, hp0, hpsum, hPh, hPo, hPs, hMeq⟩
    have hPmem : ∀ j : Fin L, P j ∈ pvmSet N := fun j => ⟨hPh j, hPo j, hPs j⟩
    have hcm : Finset.univ.centerMass p P = M := by
      rw [Finset.centerMass_eq_of_sum_1 Finset.univ P hpsum]
      funext a
      rw [hMeq a, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => rfl
    rw [← hcm]
    exact Finset.univ.centerMass_mem_convexHull (fun j _ => hp0 j) (by linarith) (fun j _ => hPmem j)
  · intro hM
    rw [convexHull_eq] at hM
    rcases hM with ⟨ι, s, w, z, hw0, hwsum, hz, hcm⟩
    have hs_ne : s.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp [hne] at hwsum
    let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
    refine ⟨s.card, fun j => w (e j).1, fun j => z (e j).1, hs_ne.card_pos,
      fun j => hw0 _ (e j).2, ?_, fun j => (hz _ (e j).2).1, fun j => (hz _ (e j).2).2.1,
      fun j => (hz _ (e j).2).2.2, ?_⟩
    · rw [← Finset.sum_coe_sort s w] at hwsum
      exact (Fintype.sum_equiv e _ _ fun _ => rfl).trans hwsum
    · intro a
      have hcm' : M = ∑ i ∈ s, w i • z i :=
        hcm.symm.trans (Finset.centerMass_eq_of_sum_1 s z hwsum)
      rw [hcm', Finset.sum_apply]
      have h1 : (∑ i ∈ s, (w i • z i) a) = ∑ j : Fin s.card, (w (e j).1 : ℂ) • z (e j).1 a := by
        rw [← Finset.sum_coe_sort s (fun i => (w i • z i) a)]
        exact (Fintype.sum_equiv e _ _ fun _ => rfl).symm
      exact h1

theorem OMA.solution :
    OMA.R_flagged_hesse_ququart_projective_simulability_R3.H3 := by
  intro N _ M hM
  let S : Set (Fin N × Fin 4 × Fin 4 → ℂ) := (toCoord N).toLinearMap '' pvmSet N
  have hS_comp : IsCompact S := (pvmSet_isCompact N).image (continuous_toCoord N)
  have hcomp : IsCompact (convexHull ℝ S) := isCompact_convexHull_of_isCompact hS_comp
  have hconv : Convex ℝ (convexHull ℝ S) := convex_convexHull ℝ S
  have hnotmem : toCoord N M ∉ convexHull ℝ S := by
    intro hmem
    have hmem' : toCoord N M ∈ (toCoord N).toLinearMap '' convexHull ℝ (pvmSet N) := by
      rwa [LinearMap.image_convexHull]
    rcases hmem' with ⟨Q, hQ, hQM⟩
    have hEq : Q = M := (toCoord N).injective hQM
    exact hM ((projSimulable_iff_mem_convexHull M).mpr (hEq ▸ hQ))
  obtain ⟨g, u, hlt, hgt⟩ := geometric_hahn_banach_closed_point hconv hcomp.isClosed hnotmem
  refine ⟨g.toLinearMap.comp (toCoord N).toLinearMap, fun Q hQ => ?_⟩
  have hQmem : toCoord N Q ∈ convexHull ℝ S := by
    rw [← LinearMap.image_convexHull]
    exact ⟨Q, (projSimulable_iff_mem_convexHull Q).mp hQ, rfl⟩
  exact (hlt (toCoord N Q) hQmem).trans hgt

end FlaggedHesseR3H3
