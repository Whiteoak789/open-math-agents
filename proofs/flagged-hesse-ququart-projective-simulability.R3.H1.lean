import OMAReductions.R_flagged_hesse_ququart_projective_simulability_R3
import Mathlib

/-!
Problem: flagged-hesse-ququart-projective-simulability.R3.H1
Caratheodory / simplex reduction of any finite-outcome ququart POVM to at most 16
real-linearly independent rank-one effects without decreasing a given real-linear score
on the depolarized measurement.
-/

open OMA.S_flagged_hesse_ququart_projective_simulability
open OMA.R_flagged_hesse_ququart_projective_simulability_R3
open Matrix
open scoped BigOperators ComplexOrder

section FlaggedHesseR3H1

private noncomputable def depLin (v : ℝ) (N : ℕ) : (Fin N → M4) →ₗ[ℝ] (Fin N → M4) where
  toFun := depolarize v
  map_add' E G := by
    funext a
    simp only [depolarize, Pi.add_apply, trace_add, add_div, add_smul, smul_add]
    abel
  map_smul' r E := by
    funext a
    simp only [depolarize, Pi.smul_apply, RingHom.id_apply]
    change (v : ℂ) • ((r : ℂ) • E a) +
        ((1 - v : ℝ) : ℂ) • ((((r : ℂ) • E a).trace / 4) • (1 : M4)) =
      (r : ℂ) • ((v : ℂ) • E a + ((1 - v : ℝ) : ℂ) • (((E a).trace / 4) • (1 : M4)))
    rw [trace_smul, smul_eq_mul, mul_div_assoc, smul_add, smul_smul, smul_smul, smul_smul,
      smul_smul, smul_smul]
    congr 1
    · rw [mul_comm]
    · congr 1
      ring

private def rankOne (u : Fin 4 → ℂ) : M4 :=
  vecMulVec u (star u)

private lemma rankOne_hermitian (u : Fin 4 → ℂ) : (rankOne u)ᴴ = rankOne u := by
  ext i j
  simp [rankOne, conjTranspose_apply, vecMulVec_apply, mul_comm]

private lemma rankOne_smul_sqrt {r : ℝ} (hr : 0 ≤ r) (u : Fin 4 → ℂ) :
    rankOne ((Real.sqrt r : ℂ) • u) = r • rankOne u := by
  ext i j
  simp only [rankOne, vecMulVec_apply, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul',
    Complex.star_def, Complex.conj_ofReal, Matrix.smul_apply, Complex.real_smul]
  have hsq : (Real.sqrt r : ℂ) * (Real.sqrt r : ℂ) = (r : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hr]
  calc
    (Real.sqrt r : ℂ) * u i * ((Real.sqrt r : ℂ) * (starRingEnd ℂ) (u j))
        = ((Real.sqrt r : ℂ) * (Real.sqrt r : ℂ)) * (u i * (starRingEnd ℂ) (u j)) := by ring
    _ = (r : ℂ) * (u i * (starRingEnd ℂ) (u j)) := by rw [hsq]

private lemma rankOne_trace_re (u : Fin 4 → ℂ) :
    (rankOne u).trace.re = ∑ i : Fin 4, ‖u i‖ ^ 2 := by
  simp only [rankOne, Matrix.trace, Matrix.diag_apply, vecMulVec_apply, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma rankOne_trace_re_pos {u : Fin 4 → ℂ} (hu : u ≠ 0) :
    0 < (rankOne u).trace.re := by
  rw [rankOne_trace_re]
  have hex : ∃ i : Fin 4, u i ≠ 0 := by
    by_contra h
    push Not at h
    exact hu (funext h)
  obtain ⟨i, hi⟩ := hex
  exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ i, by positivity⟩

private def hermCoord : M4 →ₗ[ℝ] (Fin 4 × Fin 4 → ℝ) where
  toFun A p :=
    if p.1 < p.2 then (A p.1 p.2).re
    else if p.2 < p.1 then (A p.2 p.1).im
    else (A p.1 p.1).re
  map_add' A B := by
    funext ⟨i, j⟩
    dsimp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' r A := by
    funext ⟨i, j⟩
    dsimp only [Pi.smul_apply, RingHom.id_apply]
    change (if i < j then ((r : ℂ) * A i j).re
      else if j < i then ((r : ℂ) * A j i).im
      else ((r : ℂ) * A i i).re) =
      r * (if i < j then (A i j).re
        else if j < i then (A j i).im
        else (A i i).re)
    split_ifs <;> simp

private lemma eq_zero_of_hermCoord_eq_zero {A : M4} (hH : Aᴴ = A) (h0 : hermCoord A = 0) :
    A = 0 := by
  have hzero : ∀ i j : Fin 4, hermCoord A (i, j) = 0 := fun i j => congrFun h0 (i, j)
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hre : (A i j).re = 0 := by simpa [hermCoord, hij] using hzero i j
    have him : (A i j).im = 0 := by
      have hnot : ¬ j < i := not_lt.mpr hij.le
      simpa [hermCoord, hnot, hij] using hzero j i
    exact Complex.ext hre him
  · have hre : (A i i).re = 0 := by simpa [hermCoord] using hzero i i
    have hconj : star (A i i) = A i i := by
      have h := congrFun (congrFun hH i) i
      simpa [conjTranspose_apply] using h
    have him : (A i i).im = 0 := by
      have h := congrArg Complex.im hconj
      simp only [Complex.star_def, Complex.conj_im] at h
      linarith
    exact Complex.ext hre him
  · have hre : (A j i).re = 0 := by simpa [hermCoord, hji] using hzero j i
    have him : (A j i).im = 0 := by
      have hnot : ¬ i < j := not_lt.mpr hji.le
      simpa [hermCoord, hnot, hji] using hzero i j
    have hji0 : A j i = 0 := Complex.ext hre him
    have hconj : star (A j i) = A i j := by
      have h := congrFun (congrFun hH i) j
      simpa [conjTranspose_apply] using h
    rw [← hconj, hji0, star_zero]
    rfl

private lemma card_le_sixteen_of_hermitian_linIndep {k : ℕ} (F : Fin k → M4)
    (hH : ∀ j, (F j)ᴴ = F j) (hind : LinearIndependent ℝ F) : k ≤ 16 := by
  have hind' : LinearIndependent ℝ (hermCoord ∘ F) := by
    refine Fintype.linearIndependent_iff.mpr fun c hc => ?_
    have hmap : hermCoord (∑ j, c j • F j) = 0 := by
      rw [map_sum]
      simpa [Function.comp_def] using hc
    have hsumH : (∑ j, c j • F j)ᴴ = ∑ j, c j • F j := by
      rw [conjTranspose_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ext a b
      simp only [conjTranspose_apply, Matrix.smul_apply]
      change star ((c j : ℂ) * F j b a) = (c j : ℂ) * F j a b
      rw [star_mul', Complex.star_def, Complex.conj_ofReal]
      have hj := congrFun (congrFun (hH j) a) b
      simpa [conjTranspose_apply] using congrArg ((c j : ℂ) * ·) hj
    have hzero : ∑ j, c j • F j = 0 := eq_zero_of_hermCoord_eq_zero hsumH hmap
    exact Fintype.linearIndependent_iff.mp hind c hzero
  have hle := hind'.fintype_card_le_finrank
  simpa [Module.finrank_pi, Fintype.card_fin] using hle

private lemma psd_eq_sum_rankOne {A : M4} (hA : A.PosSemidef) :
    ∃ u : Fin 4 → Fin 4 → ℂ, A = ∑ r : Fin 4, rankOne (u r) := by
  let hH := hA.isHermitian
  let U : M4 := (hH.eigenvectorUnitary : M4)
  let ev : Fin 4 → ℝ := hH.eigenvalues
  refine ⟨fun r i => (Real.sqrt (ev r) : ℂ) * U i r, ?_⟩
  have hspec := hH.spectral_theorem
  ext i j
  have hspec_ij := congrFun (congrFun hspec i) j
  simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    star_eq_conjTranspose, conjTranspose_apply, Function.comp_apply] at hspec_ij
  rw [hspec_ij, Matrix.sum_apply]
  trans ∑ r : Fin 4, U i r * ((ev r : ℂ) * star (U j r))
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul]
    rw [Finset.sum_eq_single x]
    · simp only [↓reduceIte, RCLike.ofReal_eq_complex_ofReal]; dsimp only [U, ev]; ring
    · intro b _ hbx; simp [hbx]
    · simp
  · refine Finset.sum_congr rfl fun r _ => ?_
    simp only [rankOne, vecMulVec_apply, Pi.star_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
    have hnn : 0 ≤ ev r := hA.eigenvalues_nonneg r
    have hsq : (Real.sqrt (ev r) : ℂ) * (Real.sqrt (ev r) : ℂ) = (ev r : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hnn]
    calc
      U i r * ((ev r : ℂ) * star (U j r))
          = ((Real.sqrt (ev r) : ℂ) * (Real.sqrt (ev r) : ℂ)) * (U i r * star (U j r)) := by
            rw [hsq]; ring
      _ = (Real.sqrt (ev r) : ℂ) * U i r * ((Real.sqrt (ev r) : ℂ) * star (U j r)) := by ring

private lemma refine_povm_to_nonzero_rankOne {N : ℕ} (E : Fin N → M4) (hE : IsPOVM E) :
    ∃ (m : ℕ) (u : Fin m → Fin 4 → ℂ) (b : Fin m → Fin N),
      (∀ j, u j ≠ 0) ∧
      (∀ a, E a = ∑ j, if b j = a then rankOne (u j) else 0) ∧
      (∑ j, rankOne (u j)) = 1 := by
  choose w hw using fun a => psd_eq_sum_rankOne (hE.1 a)
  let S : Finset (Fin N × Fin 4) := Finset.univ.filter fun p => w p.1 p.2 ≠ 0
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  refine ⟨S.card, fun j => w (e j).1.1 (e j).1.2, fun j => (e j).1.1, ?_, ?_, ?_⟩
  · intro j
    exact (Finset.mem_filter.mp (e j).2).2
  · intro a
    rw [hw a]
    have hsum_e : (∑ j : Fin S.card, if (e j).1.1 = a then rankOne (w (e j).1.1 (e j).1.2) else 0) =
        ∑ p ∈ S, if p.1 = a then rankOne (w p.1 p.2) else 0 := by
      rw [← Finset.sum_coe_sort S (fun p => if p.1 = a then rankOne (w p.1 p.2) else 0)]
      exact Fintype.sum_equiv e _ _ fun j => rfl
    rw [hsum_e]
    have hsum_all : (∑ p ∈ S, if p.1 = a then rankOne (w p.1 p.2) else 0) =
        ∑ p : Fin N × Fin 4, if p.1 = a then rankOne (w p.1 p.2) else 0 := by
      refine Finset.sum_subset (Finset.subset_univ S) fun p _ hp => ?_
      have hw0 : w p.1 p.2 = 0 := by
        by_contra hne
        exact hp (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hne⟩)
      split_ifs <;> simp [rankOne, hw0]
    rw [hsum_all, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a]
    · simp
    · intro x _ hxa; simp [hxa]
    · simp
  · have h1 : (∑ j : Fin S.card, rankOne (w (e j).1.1 (e j).1.2)) =
        ∑ a : Fin N, ∑ j : Fin S.card, if (e j).1.1 = a then rankOne (w (e j).1.1 (e j).1.2) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => by simp
    rw [h1]
    have h2 : ∀ a : Fin N,
        (∑ j : Fin S.card, if (e j).1.1 = a then rankOne (w (e j).1.1 (e j).1.2) else 0) = E a := by
      intro a
      rw [hw a]
      have hsum_e : (∑ j : Fin S.card, if (e j).1.1 = a then rankOne (w (e j).1.1 (e j).1.2) else 0) =
          ∑ p ∈ S, if p.1 = a then rankOne (w p.1 p.2) else 0 := by
        rw [← Finset.sum_coe_sort S (fun p => if p.1 = a then rankOne (w p.1 p.2) else 0)]
        exact Fintype.sum_equiv e _ _ fun j => rfl
      rw [hsum_e]
      have hsum_all : (∑ p ∈ S, if p.1 = a then rankOne (w p.1 p.2) else 0) =
          ∑ p : Fin N × Fin 4, if p.1 = a then rankOne (w p.1 p.2) else 0 := by
        refine Finset.sum_subset (Finset.subset_univ S) fun p _ hp => ?_
        have hw0 : w p.1 p.2 = 0 := by
          by_contra hne
          exact hp (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hne⟩)
        split_ifs <;> simp [rankOne, hw0]
      rw [hsum_all, Fintype.sum_prod_type, Finset.sum_eq_single a]
      · simp
      · intro x _ hxa; simp [hxa]
      · simp
    simp_rw [h2]
    exact hE.2

private lemma reduce_rankOne_frame {v : ℝ} {N : ℕ} (f : (Fin N → M4) →ₗ[ℝ] ℝ) (target : ℝ) :
    ∀ m : ℕ, ∀ (u : Fin m → Fin 4 → ℂ) (b : Fin m → Fin N),
      (∀ j, u j ≠ 0) →
      (∑ j, rankOne (u j)) = 1 →
      target ≤ f (depolarize v (fun a => ∑ j, if b j = a then rankOne (u j) else 0)) →
      ∃ (k : ℕ) (u' : Fin k → Fin 4 → ℂ) (b' : Fin k → Fin N),
        1 ≤ k ∧ k ≤ 16 ∧
        (∑ j, rankOne (u' j)) = 1 ∧
        LinearIndependent ℝ (fun j => rankOne (u' j)) ∧
        target ≤ f (depolarize v (fun a => ∑ j, if b' j = a then rankOne (u' j) else 0)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro u b hunz hsum hscore
    let F : Fin m → M4 := fun j => rankOne (u j)
    by_cases hind : LinearIndependent ℝ F
    · have hm_pos : 1 ≤ m := by
        by_contra hm0
        have hm_eq : m = 0 := by omega
        subst hm_eq
        have h01 : (0 : M4) = 1 := by simp at hsum
        have h00 := congrFun (congrFun h01 0) 0
        simp at h00
      have hm16 : m ≤ 16 :=
        card_le_sixteen_of_hermitian_linIndep F (fun j => rankOne_hermitian (u j)) hind
      exact ⟨m, u, b, hm_pos, hm16, hsum, hind, hscore⟩
    · obtain ⟨c0, hc0_sum, j_ne, hc0_ne⟩ : ∃ c0 : Fin m → ℝ, (∑ j, c0 j • F j) = 0 ∧ ∃ j, c0 j ≠ 0 := by
        have hnot := mt Fintype.linearIndependent_iff.mpr hind
        push Not at hnot
        exact hnot
      let L : (Fin N → M4) →ₗ[ℝ] ℝ := f.comp (depLin v N)
      let dir : (Fin m → ℝ) → (Fin N → M4) := fun c a => ∑ j, if b j = a then c j • F j else 0
      have hdir_neg : dir (-c0) = -dir c0 := by
        funext a
        simp only [dir, Pi.neg_apply, neg_smul, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
      obtain ⟨c, hc_sum, hc_ne, hdrift⟩ :
          ∃ c : Fin m → ℝ, (∑ j, c j • F j) = 0 ∧ (∃ j, c j ≠ 0) ∧ 0 ≤ L (dir c) := by
        by_cases hpos : 0 ≤ L (dir c0)
        · exact ⟨c0, hc0_sum, ⟨j_ne, hc0_ne⟩, hpos⟩
        · refine ⟨-c0, ?_, ⟨j_ne, by simp [hc0_ne]⟩, ?_⟩
          · simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, hc0_sum, neg_zero]
          · rw [hdir_neg, map_neg]
            linarith
      -- Some coefficient c j must be strictly negative (since trace of ∑ c j • F j = 0)
      have hex_neg : ∃ j : Fin m, c j < 0 := by
        by_contra hnn
        push Not at hnn
        obtain ⟨j1, hj1⟩ := hc_ne
        have hcj1 : 0 < c j1 := lt_of_le_of_ne (hnn j1) (Ne.symm hj1)
        have htr0 : (∑ j, c j • F j).trace.re = 0 := by rw [hc_sum]; simp
        have htr_eq : (∑ j, c j • F j).trace.re = ∑ j, c j * (F j).trace.re := by
          rw [trace_sum, Complex.re_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          change ((c j : ℂ) • F j).trace.re = c j * (F j).trace.re
          rw [trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
          ring
        rw [htr_eq] at htr0
        have htr_pos : 0 < ∑ j, c j * (F j).trace.re := by
          refine Finset.sum_pos' (fun j _ => mul_nonneg (hnn j) (rankOne_trace_re_pos (hunz j)).le) ?_
          exact ⟨j1, Finset.mem_univ j1, mul_pos hcj1 (rankOne_trace_re_pos (hunz j1))⟩
        linarith
      let Sneg : Finset (Fin m) := Finset.univ.filter fun j => c j < 0
      have hSneg_ne : Sneg.Nonempty := by
        obtain ⟨j, hj⟩ := hex_neg
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
      obtain ⟨j0, hj0_mem, hj0_min⟩ := Finset.exists_min_image Sneg (fun j => (-c j)⁻¹) hSneg_ne
      have hcj0_neg : c j0 < 0 := (Finset.mem_filter.mp hj0_mem).2
      let t : ℝ := (-c j0)⁻¹
      have ht_pos : 0 < t := inv_pos.mpr (by linarith)
      have hcoeff_nn : ∀ j : Fin m, 0 ≤ 1 + t * c j := by
        intro j
        by_cases hj : c j < 0
        · have hj_mem : j ∈ Sneg := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
          have hle : t ≤ (-c j)⁻¹ := hj0_min j hj_mem
          have hmul : t * (-c j) ≤ 1 := by
            have h1 := mul_le_mul_of_nonneg_right hle (by linarith : 0 ≤ -c j)
            rwa [inv_mul_cancel₀ (by linarith : -c j ≠ 0)] at h1
          linarith
        · push Not at hj
          nlinarith
      have hcoeff_j0 : 1 + t * c j0 = 0 := by
        dsimp only [t]
        have hne : -c j0 ≠ 0 := by linarith
        calc
          1 + (-c j0)⁻¹ * c j0 = 1 - (-c j0)⁻¹ * (-c j0) := by ring
          _ = 1 - 1 := by rw [inv_mul_cancel₀ hne]
          _ = 0 := sub_self 1
      let Keep : Finset (Fin m) := Finset.univ.filter fun j => 0 < 1 + t * c j
      have hj0_not : j0 ∉ Keep := by
        simp [Keep, hcoeff_j0]
      have hKeep_lt : Keep.card < m := by
        have hsub : Keep ⊂ Finset.univ :=
          Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h => hj0_not (h ▸ Finset.mem_univ j0)⟩
        simpa using Finset.card_lt_card hsub
      let e : Fin Keep.card ≃ Keep := (Fintype.equivFinOfCardEq (Fintype.card_coe Keep)).symm
      let u' : Fin Keep.card → Fin 4 → ℂ :=
        fun r => (Real.sqrt (1 + t * c (e r).1) : ℂ) • u (e r).1
      let b' : Fin Keep.card → Fin N := fun r => b (e r).1
      have hu'_nz : ∀ r, u' r ≠ 0 := by
        intro r h0
        have hpos : 0 < 1 + t * c (e r).1 := (Finset.mem_filter.mp (e r).2).2
        have hsq_ne : (Real.sqrt (1 + t * c (e r).1) : ℂ) ≠ 0 := by
          exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
        apply hunz (e r).1
        ext i
        have hi := congrFun h0 i
        simp only [u', Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
        exact (mul_eq_zero.mp hi).resolve_left hsq_ne
      have hF'_eq : ∀ r : Fin Keep.card, rankOne (u' r) = (1 + t * c (e r).1) • F (e r).1 :=
        fun r => rankOne_smul_sqrt (hcoeff_nn (e r).1) (u (e r).1)
      have hsum_keep : ∀ g : Fin m → M4, (∀ j, j ∉ Keep → g j = 0) →
          (∑ r : Fin Keep.card, g (e r).1) = ∑ j : Fin m, g j := by
        intro g hg
        rw [show (∑ r : Fin Keep.card, g (e r).1) = ∑ j ∈ Keep, g j by
          rw [← Finset.sum_coe_sort Keep g]
          exact Fintype.sum_equiv e _ _ fun _ => rfl]
        exact Finset.sum_subset (Finset.subset_univ Keep) fun j _ hj => hg j hj
      have hsum' : (∑ r : Fin Keep.card, rankOne (u' r)) = 1 := by
        simp_rw [hF'_eq]
        rw [hsum_keep (fun j => (1 + t * c j) • F j) (fun j hj => by
          have hle0 : 1 + t * c j ≤ 0 := by simpa [Keep] using hj
          have h0 : 1 + t * c j = 0 := le_antisymm hle0 (hcoeff_nn j)
          rw [h0, zero_smul])]
        calc
          ∑ j : Fin m, (1 + t * c j) • F j
              = (∑ j : Fin m, F j) + t • (∑ j : Fin m, c j • F j) := by
                rw [Finset.smul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun j _ => by rw [add_smul, one_smul, mul_smul]
          _ = 1 := by rw [hsum, hc_sum, smul_zero, add_zero]
      have hgroup_eq :
          (fun a => ∑ r : Fin Keep.card, if b' r = a then rankOne (u' r) else 0) =
          (fun a => ∑ j : Fin m, if b j = a then F j else 0) + t • dir c := by
        funext a
        simp_rw [hF'_eq]
        rw [hsum_keep (fun j => if b j = a then (1 + t * c j) • F j else 0) (fun j hj => by
          have hle0 : 1 + t * c j ≤ 0 := by simpa [Keep] using hj
          have h0 : 1 + t * c j = 0 := le_antisymm hle0 (hcoeff_nn j)
          split_ifs <;> simp [h0])]
        simp only [Pi.add_apply, Pi.smul_apply, dir, Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hba : b j = a
        · simp [hba, add_smul, mul_smul]
        · simp [hba]
      have hscore' : target ≤
          f (depolarize v (fun a => ∑ r : Fin Keep.card, if b' r = a then rankOne (u' r) else 0)) := by
        change target ≤ L (fun a => ∑ r : Fin Keep.card, if b' r = a then rankOne (u' r) else 0)
        rw [hgroup_eq, map_add, map_smul, smul_eq_mul]
        have hbase : target ≤ L (fun a => ∑ j : Fin m, if b j = a then F j else 0) := hscore
        nlinarith
      exact ih Keep.card hKeep_lt u' b' hu'_nz hsum' hscore'

theorem OMA.solution :
    OMA.R_flagged_hesse_ququart_projective_simulability_R3.H1 := by
  intro v _ _ N _ E hE f
  obtain ⟨m, u, b, hunz, hEeq, hsum⟩ := refine_povm_to_nonzero_rankOne E hE
  have hscore : f (depolarize v E) ≤
      f (depolarize v (fun a => ∑ j, if b j = a then rankOne (u j) else 0)) := by
    have hfun : E = fun a => ∑ j, if b j = a then rankOne (u j) else 0 := funext hEeq
    rw [← hfun]
  exact reduce_rankOne_frame f (f (depolarize v E)) m u b hunz hsum hscore

end FlaggedHesseR3H1
