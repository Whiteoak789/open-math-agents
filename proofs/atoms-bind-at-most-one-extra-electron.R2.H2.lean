-- Credit: @CainMinami
import OMAReductions.R_atoms_bind_at_most_one_extra_electron_R2

open BigOperators MeasureTheory
open OMA.S_atoms_bind_at_most_one_extra_electron

namespace OMA.P_atoms_bind_at_most_one_extra_electron_R2_H2

/-! ### Helper lemmas for sums, products, continuity, and compact support -/

private lemma hasCompactSupport_of_zero {α β γ : Type*} [TopologicalSpace α] [R1Space α]
    [Zero β] [Zero γ] {f : α → β} (hf : HasCompactSupport f) {g : α → γ}
    (h : ∀ x, f x = 0 → g x = 0) : HasCompactSupport g :=
  HasCompactSupport.of_support_subset_isCompact hf fun x hx =>
    subset_tsupport f fun h0 => hx (h x h0)

private lemma hasCompactSupport_finset_sum {ι α β : Type*} [TopologicalSpace α] [R1Space α]
    [AddCommMonoid β] {s : Finset ι} {f : ι → α → β}
    (hf : ∀ i ∈ s, HasCompactSupport (f i)) :
    HasCompactSupport (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty =>
    exact HasCompactSupport.of_support_subset_isCompact isCompact_empty (by simp)
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma contDiff_finset_sum {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : WithTop ℕ∞} {s : Finset ι} {f : ι → E → F}
    (hf : ∀ i ∈ s, ContDiff ℝ n (f i)) :
    ContDiff ℝ n (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using contDiff_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma contDiff_finset_prod {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {s : Finset ι} {f : ι → E → ℂ}
    (hf : ∀ i ∈ s, ContDiff ℝ n (f i)) :
    ContDiff ℝ n (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using contDiff_const
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuousAt_finsetSum {ι α : Type*} [TopologicalSpace α]
    {s : Finset ι} {f : ι → α → ℝ} {x : α}
    (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y => ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-! ### Part 1: Strict positivity of the kinetic energy quotient -/

private lemma e3_basis_decomp (y : E3) :
    y = ∑ a : Fin 3, (y.ofLp a) • EuclideanSpace.single a (1 : ℝ) := by
  ext b
  simp [Pi.single_apply]

private lemma pi_e3_basis_decomp {N : ℕ} (v : Fin N → E3) :
    v = ∑ i : Fin N, ∑ a : Fin 3,
      ((v i).ofLp a) • (Pi.single i (EuclideanSpace.single a (1 : ℝ)) : Fin N → E3) := by
  funext j
  rw [Finset.sum_apply]
  have h1 : ∀ i : Fin N,
      (∑ a : Fin 3, ((v i).ofLp a) •
        (Pi.single i (EuclideanSpace.single a (1 : ℝ)) : Fin N → E3)) j =
        if j = i then v i else 0 := by
    intro i
    rw [Finset.sum_apply]
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte, Pi.smul_apply, Pi.single_eq_same]
      exact (e3_basis_decomp (v j)).symm
    · simp [Pi.smul_apply, hji]
  simp [h1]

private lemma normSq_nonneg {N : ℕ} (ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ) :
    0 ≤ normSq ψ := by
  unfold normSq
  exact Finset.sum_nonneg fun s _ => integral_nonneg fun x => sq_nonneg _

private lemma normSq_pos {N : ℕ} {ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ}
    (hne : normSq ψ ≠ 0) : 0 < normSq ψ :=
  lt_of_le_of_ne (normSq_nonneg ψ) hne.symm

private lemma kinetic_integrand_cont {N : ℕ} {f : (Fin N → E3) → ℂ}
    (hf : ContDiff ℝ 1 f) :
    Continuous (fun x : Fin N → E3 =>
      (1 / 2 : ℝ) * ∑ i : Fin N, ∑ a : Fin 3,
        ‖fderiv ℝ f x (Pi.single i (EuclideanSpace.single a (1 : ℝ)))‖ ^ 2) := by
  have hfd : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  refine continuous_const.mul (continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun a _ => ?_)
  exact ((ContinuousLinearMap.apply ℝ ℂ
    (Pi.single i (EuclideanSpace.single a (1 : ℝ)))).continuous.comp hfd).norm.pow 2

private lemma kinetic_integrand_hasCompactSupport {N : ℕ} {f : (Fin N → E3) → ℂ}
    (hk : HasCompactSupport f) :
    HasCompactSupport (fun x : Fin N → E3 =>
      (1 / 2 : ℝ) * ∑ i : Fin N, ∑ a : Fin 3,
        ‖fderiv ℝ f x (Pi.single i (EuclideanSpace.single a (1 : ℝ)))‖ ^ 2) :=
  hasCompactSupport_of_zero (hk.fderiv ℝ) fun x hx => by simp [hx]

private lemma kinetic_pos_of_admissible {N : ℕ} (hN : 1 ≤ N)
    {ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ}
    (hA : Admissible ψ) (hnorm : normSq ψ ≠ 0) :
    0 < kinetic ψ := by
  have hnonneg : ∀ s : Fin N → Fin 2,
      0 ≤ ∫ x : Fin N → E3, (1 / 2 : ℝ) * ∑ i : Fin N, ∑ a : Fin 3,
        ‖fderiv ℝ (ψ s) x (Pi.single i (EuclideanSpace.single a (1 : ℝ)))‖ ^ 2 := by
    intro s
    exact integral_nonneg fun x => by positivity
  have hkin_nonneg : 0 ≤ kinetic ψ := Finset.sum_nonneg fun s _ => hnonneg s
  by_contra hle
  push Not at hle
  have hkin_zero : kinetic ψ = 0 := le_antisymm hle hkin_nonneg
  have hall_zero : ∀ s : Fin N → Fin 2, ∀ x : Fin N → E3, ψ s x = 0 := by
    intro s
    have hs_int_zero :
        ∫ x : Fin N → E3, (1 / 2 : ℝ) * ∑ i : Fin N, ∑ a : Fin 3,
          ‖fderiv ℝ (ψ s) x (Pi.single i (EuclideanSpace.single a (1 : ℝ)))‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => hnonneg t)).mp hkin_zero s (Finset.mem_univ s)
    have hcont := kinetic_integrand_cont (hA.1 s).1
    have hcomp := kinetic_integrand_hasCompactSupport (hA.1 s).2
    have hint : Integrable (fun x : Fin N → E3 => (1 / 2 : ℝ) * ∑ i : Fin N, ∑ a : Fin 3,
        ‖fderiv ℝ (ψ s) x (Pi.single i (EuclideanSpace.single a (1 : ℝ)))‖ ^ 2) volume :=
      hcont.integrable_of_hasCompactSupport hcomp
    have hae : (fun x : Fin N → E3 => (1 / 2 : ℝ) * ∑ i : Fin N, ∑ a : Fin 3,
        ‖fderiv ℝ (ψ s) x (Pi.single i (EuclideanSpace.single a (1 : ℝ)))‖ ^ 2) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x => by positivity) hint).mp hs_int_zero
    have heq : (fun x : Fin N → E3 => (1 / 2 : ℝ) * ∑ i : Fin N, ∑ a : Fin 3,
        ‖fderiv ℝ (ψ s) x (Pi.single i (EuclideanSpace.single a (1 : ℝ)))‖ ^ 2) = 0 :=
      (hcont.ae_eq_iff_eq volume continuous_const).mp hae
    have hfd_zero : ∀ x : Fin N → E3, fderiv ℝ (ψ s) x = 0 := by
      intro x
      have hx : (1 / 2 : ℝ) * ∑ i : Fin N, ∑ a : Fin 3,
          ‖fderiv ℝ (ψ s) x (Pi.single i (EuclideanSpace.single a (1 : ℝ)))‖ ^ 2 = 0 :=
        congr_fun heq x
      have hsum : ∑ i : Fin N, ∑ a : Fin 3,
          ‖fderiv ℝ (ψ s) x (Pi.single i (EuclideanSpace.single a (1 : ℝ)))‖ ^ 2 = 0 := by
        linarith
      have hbasis : ∀ i : Fin N, ∀ a : Fin 3,
          fderiv ℝ (ψ s) x (Pi.single i (EuclideanSpace.single a (1 : ℝ))) = 0 := by
        intro i a
        have hi : ∑ a' : Fin 3,
            ‖fderiv ℝ (ψ s) x (Pi.single i (EuclideanSpace.single a' (1 : ℝ)))‖ ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
            Finset.sum_nonneg fun b _ => sq_nonneg _)).mp hsum i (Finset.mem_univ i)
        have ha : ‖fderiv ℝ (ψ s) x (Pi.single i (EuclideanSpace.single a (1 : ℝ)))‖ ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => sq_nonneg _)).mp hi a (Finset.mem_univ a)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp ha)
      ext v
      rw [pi_e3_basis_decomp v]
      simp [map_sum, map_smul, hbasis]
    have hdiff : Differentiable ℝ (ψ s) := (hA.1 s).1.differentiable (by simp)
    have hconst : ∀ x y : Fin N → E3, ψ s x = ψ s y :=
      is_const_of_fderiv_eq_zero hdiff hfd_zero
    obtain ⟨R, hR⟩ := (hA.1 s).2.isBounded.subset_closedBall (0 : Fin N → E3)
    let i0 : Fin N := ⟨0, by omega⟩
    let y0 : Fin N → E3 := Pi.single i0 (EuclideanSpace.single 0 (max R 0 + 1))
    have hy0_norm : ‖y0‖ = max R 0 + 1 := by
      dsimp [y0]
      rw [Pi.norm_single, PiLp.norm_single]
      simp [abs_of_nonneg (by positivity : (0 : ℝ) ≤ max R 0 + 1)]
    have hy0_not_mem : y0 ∉ tsupport (ψ s) := by
      intro hmem
      have hb := hR hmem
      rw [Metric.mem_closedBall, dist_zero_right, hy0_norm] at hb
      linarith [le_max_left R 0]
    have hy0_zero : ψ s y0 = 0 := image_eq_zero_of_notMem_tsupport hy0_not_mem
    intro x
    rw [hconst x y0, hy0_zero]
  apply hnorm
  unfold normSq
  simp [hall_zero]

/-! ### Part 2: Existence of a trial wave function with negative potential energy -/

private lemma exists_negative_potential (Z N : ℕ) (hZ : 1 ≤ Z) (hN : 1 ≤ N) :
    ∃ ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ,
      Admissible ψ ∧ normSq ψ ≠ 0 ∧
      potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) ψ / normSq ψ < 0 := by
  let ε : ℝ := min (1 / 2) (1 / (3 * ((N : ℝ) ^ 2 + 1)))
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_le_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_le_bound : ε ≤ 1 / (3 * ((N : ℝ) ^ 2 + 1)) := min_le_right _ _
  let e0 : E3 := EuclideanSpace.single 0 (1 : ℝ)
  have he0_norm : ‖e0‖ = 1 := by
    dsimp [e0]
    rw [PiLp.norm_single]
    simp
  let c : Fin N → E3 := fun i =>
    if i.val = 0 then ε • e0 else (10 * (i.val : ℝ)) • e0
  let rIn : Fin N → ℝ := fun i => if i.val = 0 then ε / 4 else 1 / 2
  let rOut : Fin N → ℝ := fun i => if i.val = 0 then ε / 2 else 1
  have hrIn_pos : ∀ i : Fin N, 0 < rIn i := by
    intro i; dsimp [rIn]; split_ifs <;> linarith
  have hrIn_lt_rOut : ∀ i : Fin N, rIn i < rOut i := by
    intro i; dsimp [rIn, rOut]; split_ifs <;> linarith
  let b : (i : Fin N) → ContDiffBump (c i) := fun i =>
    ⟨rIn i, rOut i, hrIn_pos i, hrIn_lt_rOut i⟩
  have hdist_c_ne : ∀ i j : Fin N, i ≠ j → 9 ≤ dist (c i) (c j) := by
    intro i j hij
    have hval_ne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    dsimp [c]
    rw [dist_eq_norm]
    split_ifs with hi hj hj
    · omega
    · have hj1 : (1 : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hj)
      rw [← sub_smul, norm_smul, he0_norm, mul_one, Real.norm_eq_abs, abs_sub_comm,
        abs_of_nonneg (by linarith)]
      linarith
    · have hi1 : (1 : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hi)
      rw [← sub_smul, norm_smul, he0_norm, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (by linarith)]
      linarith
    · rw [← sub_smul, norm_smul, he0_norm, mul_one, Real.norm_eq_abs]
      have hdiff : (1 : ℝ) ≤ |(i.val : ℝ) - (j.val : ℝ)| := by
        rcases lt_or_gt_of_ne hval_ne with hlt | hgt
        · have hle : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hlt
          rw [abs_of_neg (by linarith)]; linarith
        · have hle : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast hgt
          rw [abs_of_pos (by linarith)]; linarith
      have h10 : |10 * (i.val : ℝ) - 10 * (j.val : ℝ)| = 10 * |(i.val : ℝ) - (j.val : ℝ)| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num)]
      linarith
  have hball_sep : ∀ i j : Fin N, i ≠ j →
      ∀ y ∈ Metric.closedBall (c i) (rOut i), ∀ z ∈ Metric.closedBall (c j) (rOut j),
        7 ≤ dist y z := by
    intro i j hij y hy z hz
    have h1 := hdist_c_ne i j hij
    have hri : rOut i ≤ 1 := by dsimp [rOut]; split_ifs <;> linarith
    have hrj : rOut j ≤ 1 := by dsimp [rOut]; split_ifs <;> linarith
    have ht1 := dist_triangle (c i) y (c j)
    have ht2 := dist_triangle y z (c j)
    rw [Metric.mem_closedBall, dist_comm] at hy
    rw [Metric.mem_closedBall] at hz
    linarith
  have hball_origin : ∀ i : Fin N, ∀ y ∈ Metric.closedBall (c i) (rOut i),
      ε / 2 ≤ dist y 0 := by
    intro i y hy
    rw [Metric.mem_closedBall] at hy
    have htri : dist (c i) 0 ≤ dist (c i) y + dist y 0 := dist_triangle _ _ _
    rw [dist_comm (c i) y] at htri
    have hci : ε ≤ dist (c i) 0 ∧ (i.val = 0 → dist (c i) 0 = ε) ∧
        (i.val ≠ 0 → 10 ≤ dist (c i) 0) := by
      dsimp [c]
      split_ifs with hi
      · refine ⟨?_, fun _ => ?_, fun h => absurd hi h⟩
        · rw [dist_zero_right, norm_smul, he0_norm, mul_one, Real.norm_eq_abs, abs_of_pos hε_pos]
        · rw [dist_zero_right, norm_smul, he0_norm, mul_one, Real.norm_eq_abs, abs_of_pos hε_pos]
      · have hi1 : (1 : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hi)
        have hval : dist ((10 * (i.val : ℝ)) • e0) 0 = 10 * (i.val : ℝ) := by
          rw [dist_zero_right, norm_smul, he0_norm, mul_one, Real.norm_eq_abs,
            abs_of_nonneg (by linarith)]
        exact ⟨by linarith, fun h => absurd h hi, fun _ => by linarith⟩
    dsimp [rOut] at hy
    split_ifs at hy with hi
    · have := hci.2.1 hi; linarith
    · have := hci.2.2 hi; linarith
  let ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ := fun s x =>
    if s = 0 then
      ∑ σ : Equiv.Perm (Fin N),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin N, ((b i (x (σ i)) : ℝ) : ℂ)
    else 0
  have hAdm : Admissible ψ := by
    refine ⟨fun s => ?_, fun τ s x => ?_⟩
    · dsimp [ψ]
      split_ifs with hs
      · constructor
        · refine contDiff_finset_sum fun σ _ => contDiff_const.mul ?_
          refine contDiff_finset_prod fun i _ => ?_
          have hbi : ContDiff ℝ 1 (b i : E3 → ℝ) := (b i).contDiff (n := (1 : ℕ∞))
          have hproj : ContDiff ℝ 1 (fun x : Fin N → E3 => x (σ i)) :=
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => E3) (σ i)).contDiff
          exact Complex.ofRealCLM.contDiff.comp (hbi.comp hproj)
        · refine hasCompactSupport_finset_sum fun σ _ => ?_
          refine HasCompactSupport.mul_left ?_
          let K : Set (Fin N → E3) :=
            Set.univ.pi (fun k => Metric.closedBall (c (σ.symm k)) (rOut (σ.symm k)))
          have hK_compact : IsCompact K :=
            isCompact_univ_pi fun k => isCompact_closedBall _ _
          refine HasCompactSupport.of_support_subset_isCompact hK_compact ?_
          intro x hx k _
          simp only [Function.mem_support, ne_eq] at hx
          have hne : ((b (σ.symm k) (x (σ (σ.symm k))) : ℝ) : ℂ) ≠ 0 := by
            intro hzero
            apply hx
            exact Finset.prod_eq_zero (Finset.mem_univ (σ.symm k)) hzero
          rw [Equiv.apply_symm_apply] at hne
          have hne' : (b (σ.symm k)) (x k) ≠ 0 := by simpa using hne
          have hmem : x k ∈ Function.support (b (σ.symm k)) := hne'
          rw [(b (σ.symm k)).support_eq] at hmem
          exact Metric.ball_subset_closedBall hmem
      · exact ⟨contDiff_const, HasCompactSupport.zero⟩
    · have hs_iff : s ∘ τ = 0 ↔ s = 0 := by
        constructor
        · intro h; funext i
          have := congr_fun h (τ.symm i)
          simpa using this
        · intro h; subst h; rfl
      dsimp [ψ]
      by_cases hs : s = 0
      · have h0τ : (0 : Fin N → Fin 2) ∘ τ = 0 := rfl
        simp only [hs, h0τ, ↓reduceIte]
        rw [Finset.mul_sum]
        refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => ?_
        have hsign : ((Equiv.Perm.sign (τ * σ) : ℤ) : ℂ) =
            ((Equiv.Perm.sign τ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) := by
          rw [map_mul, Units.val_mul, Int.cast_mul]
        have hsq : ((Equiv.Perm.sign τ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
        change ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin N, ((b i (x (τ (σ i))) : ℝ) : ℂ) =
          ((Equiv.Perm.sign τ : ℤ) : ℂ) * (((Equiv.Perm.sign (τ * σ) : ℤ) : ℂ) *
            ∏ i : Fin N, ((b i (x ((τ * σ) i)) : ℝ) : ℂ))
        simp only [Equiv.Perm.coe_mul, Function.comp_apply]
        rw [hsign]
        calc
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin N, ((b i (x (τ (σ i))) : ℝ) : ℂ)
              = (((Equiv.Perm.sign τ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) *
                  (((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin N, ((b i (x (τ (σ i))) : ℝ) : ℂ)) := by
                    rw [hsq, one_mul]
          _ = ((Equiv.Perm.sign τ : ℤ) : ℂ) *
                (((Equiv.Perm.sign τ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) *
                  ∏ i : Fin N, ((b i (x (τ (σ i))) : ℝ) : ℂ)) := by ring
      · simp [hs, mt hs_iff.mp hs]
  have hψ0_at_c : ψ 0 c = 1 := by
    dsimp [ψ]
    rw [if_pos rfl]
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin N))]
    · simp only [map_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.one_apply]
      refine Finset.prod_eq_one fun i _ => ?_
      have h1 : (b i) (c i) = 1 :=
        (b i).one_of_mem_closedBall (Metric.mem_closedBall_self (hrIn_pos i).le)
      simp [h1]
    · intro σ _ hσ
      have hex : ∃ i : Fin N, σ i ≠ i := by
        by_contra hall
        push Not at hall
        exact hσ (Equiv.ext hall)
      obtain ⟨i, hi⟩ := hex
      have hzero : (b i) (c (σ i)) = 0 := by
        by_contra hne
        have hmem : c (σ i) ∈ Metric.ball (c i) (rOut i) := by
          rw [← (b i).support_eq]; exact hne
        have hd := hdist_c_ne (σ i) i hi
        have hri : rOut i ≤ 1 := by dsimp [rOut]; split_ifs <;> linarith
        rw [Metric.mem_ball] at hmem
        linarith
      have hprod : ∏ j : Fin N, ((b j (c (σ j)) : ℝ) : ℂ) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hzero])
      rw [hprod, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hnorm_pos : 0 < normSq ψ := by
    have hcont : Continuous (fun x : Fin N → E3 => ‖ψ 0 x‖ ^ 2) :=
      ((hAdm.1 0).1.continuous).norm.pow 2
    have hcomp : HasCompactSupport (fun x : Fin N → E3 => ‖ψ 0 x‖ ^ 2) :=
      hasCompactSupport_of_zero (hAdm.1 0).2 fun x hx => by simp [hx]
    have hint : Integrable (fun x : Fin N → E3 => ‖ψ 0 x‖ ^ 2) volume :=
      hcont.integrable_of_hasCompactSupport hcomp
    have hpos0 : 0 < ∫ x : Fin N → E3, ‖ψ 0 x‖ ^ 2 := by
      rw [integral_pos_iff_support_of_nonneg (fun x => sq_nonneg _) hint]
      have hopen : IsOpen (Function.support (fun x : Fin N → E3 => ‖ψ 0 x‖ ^ 2)) :=
        isOpen_ne_fun hcont continuous_const
      have hne : (Function.support (fun x : Fin N → E3 => ‖ψ 0 x‖ ^ 2)).Nonempty :=
        ⟨c, by simp [Function.mem_support, hψ0_at_c]⟩
      exact hopen.measure_pos volume hne
    unfold normSq
    have hle : ∫ x : Fin N → E3, ‖ψ 0 x‖ ^ 2 ≤
        ∑ s : Fin N → Fin 2, ∫ x : Fin N → E3, ‖ψ s x‖ ^ 2 :=
      Finset.single_le_sum (f := fun s => ∫ x : Fin N → E3, ‖ψ s x‖ ^ 2)
        (fun s _ => integral_nonneg fun x => sq_nonneg _) (Finset.mem_univ 0)
    linarith
  have hnorm_ne : normSq ψ ≠ 0 := hnorm_pos.ne'
  let S : Set (Fin N → E3) :=
    ⋃ σ : Equiv.Perm (Fin N),
      Set.univ.pi (fun k => Metric.closedBall (c (σ.symm k)) (rOut (σ.symm k)))
  have hS_closed : IsClosed S :=
    isClosed_iUnion_of_finite fun σ => isClosed_set_pi fun k _ => Metric.isClosed_closedBall
  have hψ0_zero_of_not_S : ∀ x, x ∉ S → ψ 0 x = 0 := by
    intro x hx
    dsimp [ψ]
    rw [if_pos rfl]
    refine Finset.sum_eq_zero fun σ _ => ?_
    have hnot : x ∉ Set.univ.pi (fun k => Metric.closedBall (c (σ.symm k)) (rOut (σ.symm k))) :=
      fun hm => hx (Set.mem_iUnion.mpr ⟨σ, hm⟩)
    simp only [Set.mem_univ_pi, not_forall] at hnot
    obtain ⟨k, hk⟩ := hnot
    have hb0 : (b (σ.symm k)) (x k) = 0 := by
      by_contra hne
      have hmem : x k ∈ Metric.ball (c (σ.symm k)) (rOut (σ.symm k)) := by
        rw [← (b (σ.symm k)).support_eq]; exact hne
      exact hk (Metric.ball_subset_closedBall hmem)
    have hprod : ∏ i : Fin N, ((b i (x (σ i)) : ℝ) : ℂ) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (σ.symm k)) (by simp [hb0])
    rw [hprod, mul_zero]
  have hS_safe : ∀ x ∈ S, (∀ k : Fin N, ε / 2 ≤ dist (x k) 0) ∧
      (∀ k l : Fin N, k ≠ l → 7 ≤ dist (x k) (x l)) := by
    intro x hx
    obtain ⟨σ, hσ⟩ := Set.mem_iUnion.mp hx
    simp only [Set.mem_univ_pi] at hσ
    refine ⟨fun k => hball_origin (σ.symm k) (x k) (hσ k), fun k l hkl => ?_⟩
    exact hball_sep (σ.symm k) (σ.symm l) (fun h => hkl (σ.symm.injective h))
      (x k) (hσ k) (x l) (hσ l)
  have hcoulomb_cont : Continuous (fun x : Fin N → E3 =>
      coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x * ‖ψ 0 x‖ ^ 2) := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ S
    · obtain ⟨horig, hpair⟩ := hS_safe x hx
      have hcoul_at : ContinuousAt (coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0)) x := by
        unfold coulomb
        refine ContinuousAt.add ?_ ?_
        · refine continuousAt_finsetSum fun k _ => continuousAt_finsetSum fun m _ => ?_
          refine ContinuousAt.neg (ContinuousAt.div continuousAt_const ?_ ?_)
          · exact ((continuous_apply k).dist continuous_const).continuousAt
          · linarith [horig k]
        · refine continuousAt_finsetSum fun k _ => continuousAt_finsetSum fun l _ => ?_
          by_cases hkl : k < l
          · simp only [hkl, ↓reduceIte]
            refine ContinuousAt.div continuousAt_const ?_ ?_
            · exact ((continuous_apply k).dist (continuous_apply l)).continuousAt
            · linarith [hpair k l (ne_of_lt hkl)]
          · simp only [hkl, ↓reduceIte]
            exact continuousAt_const
      exact hcoul_at.mul (((hAdm.1 0).1.continuous.continuousAt).norm.pow 2)
    · have hev : (fun y : Fin N → E3 =>
          coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) y * ‖ψ 0 y‖ ^ 2) =ᶠ[nhds x] 0 := by
        filter_upwards [hS_closed.isOpen_compl.mem_nhds hx] with y hy
        simp [hψ0_zero_of_not_S y hy]
      exact (continuousAt_const (y := (0 : ℝ))).congr hev.symm
  have hcoulomb_comp : HasCompactSupport (fun x : Fin N → E3 =>
      coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x * ‖ψ 0 x‖ ^ 2) :=
    hasCompactSupport_of_zero (hAdm.1 0).2 fun x hx => by simp [hx]
  have hcoulomb_le : ∀ x : Fin N → E3,
      coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x * ‖ψ 0 x‖ ^ 2 ≤ -(‖ψ 0 x‖ ^ 2) := by
    intro x
    by_cases hx : x ∈ S
    · obtain ⟨σ, hσ⟩ := Set.mem_iUnion.mp hx
      simp only [Set.mem_univ_pi] at hσ
      have hpair := (hS_safe x hx).2
      let i0 : Fin N := ⟨0, by omega⟩
      let k0 : Fin N := σ i0
      have hk0_mem : x k0 ∈ Metric.closedBall (c i0) (rOut i0) := by
        simpa [k0] using hσ k0
      have hk0_pos : 0 < dist (x k0) 0 := by
        linarith [(hS_safe x hx).1 k0]
      have hk0_upper : dist (x k0) 0 ≤ 3 * ε / 2 := by
        have htri : dist (x k0) 0 ≤ dist (x k0) (c i0) + dist (c i0) 0 := dist_triangle _ _ _
        have hci0 : dist (c i0) 0 = ε := by
          dsimp [c, i0]
          rw [dist_zero_right, norm_smul, he0_norm, mul_one,
            Real.norm_eq_abs, abs_of_pos hε_pos]
        have hr0 : rOut i0 = ε / 2 := by dsimp [rOut, i0]
        rw [Metric.mem_closedBall, hr0] at hk0_mem
        linarith
      have hattr_k0 : -((Z : ℝ) / dist (x k0) 0) ≤ -(2 * (Z : ℝ) / (3 * ε)) := by
        have hZpos : (0 : ℝ) < (Z : ℝ) := by exact_mod_cast (show 0 < Z by omega)
        have hdiv : (Z : ℝ) / (3 * ε / 2) ≤ (Z : ℝ) / dist (x k0) 0 :=
          div_le_div_of_nonneg_left hZpos.le hk0_pos hk0_upper
        have hrew : (Z : ℝ) / (3 * ε / 2) = 2 * (Z : ℝ) / (3 * ε) := by ring
        linarith
      have hattr_sum :
          ∑ k : Fin N, ∑ m : Fin 1, -((Z : ℝ) / dist (x k) 0) ≤ -(2 * (Z : ℝ) / (3 * ε)) := by
        simp only [Fin.sum_univ_one]
        calc
          ∑ k : Fin N, -((Z : ℝ) / dist (x k) 0)
              ≤ -((Z : ℝ) / dist (x k0) 0) := by
                have hle : ∑ k : Fin N, -((Z : ℝ) / dist (x k) 0) ≤
                    ∑ k : Fin N, if k = k0 then -((Z : ℝ) / dist (x k0) 0) else 0 := by
                  refine Finset.sum_le_sum fun k _ => ?_
                  split_ifs with hk
                  · subst hk; exact le_rfl
                  · exact neg_nonpos.mpr (div_nonneg (Nat.cast_nonneg Z) dist_nonneg)
                simpa using hle
          _ ≤ -(2 * (Z : ℝ) / (3 * ε)) := hattr_k0
      have hrep_sum :
          ∑ k : Fin N, ∑ l : Fin N, (if k < l then 1 / dist (x k) (x l) else 0) ≤ (N : ℝ) ^ 2 := by
        calc
          ∑ k : Fin N, ∑ l : Fin N, (if k < l then 1 / dist (x k) (x l) else 0)
              ≤ ∑ _k : Fin N, ∑ _l : Fin N, (1 : ℝ) := by
                refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
                split_ifs with hkl
                · have hd : 7 ≤ dist (x k) (x l) := hpair k l (ne_of_lt hkl)
                  exact div_le_one_of_le₀ (by linarith) (by linarith)
                · norm_num
          _ = (N : ℝ) ^ 2 := by simp [sq]
      have hZ1 : (1 : ℝ) ≤ (Z : ℝ) := by exact_mod_cast hZ
      have hbound : 2 * ((N : ℝ) ^ 2 + 1) ≤ 2 * (Z : ℝ) / (3 * ε) := by
        have h1 : 3 * ε ≤ 1 / ((N : ℝ) ^ 2 + 1) := by
          have := mul_le_mul_of_nonneg_left hε_le_bound (by norm_num : (0 : ℝ) ≤ 3)
          have hrew : 3 * (1 / (3 * ((N : ℝ) ^ 2 + 1))) = 1 / ((N : ℝ) ^ 2 + 1) := by
            field_simp
          linarith
        have h2 : 2 * (1 : ℝ) / (1 / ((N : ℝ) ^ 2 + 1)) ≤ 2 * (Z : ℝ) / (3 * ε) := by
          calc
            2 * (1 : ℝ) / (1 / ((N : ℝ) ^ 2 + 1))
                ≤ 2 * (Z : ℝ) / (1 / ((N : ℝ) ^ 2 + 1)) := by
                  exact div_le_div_of_nonneg_right (by linarith) (by positivity)
            _ ≤ 2 * (Z : ℝ) / (3 * ε) := by
                  exact div_le_div_of_nonneg_left (by positivity) (by positivity) h1
        have hrew2 : 2 * (1 : ℝ) / (1 / ((N : ℝ) ^ 2 + 1)) = 2 * ((N : ℝ) ^ 2 + 1) := by
          field_simp
        linarith
      have hcoul_le_neg1 : coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x ≤ -1 := by
        unfold coulomb
        dsimp only
        nlinarith [sq_nonneg (N : ℝ), hattr_sum, hrep_sum, hbound]
      nlinarith [sq_nonneg ‖ψ 0 x‖]
    · simp [hψ0_zero_of_not_S x hx]
  have hpot_neg : potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) ψ < 0 := by
    have hpot_eq : potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) ψ =
        ∫ x : Fin N → E3, coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x * ‖ψ 0 x‖ ^ 2 := by
      unfold potential
      refine Finset.sum_eq_single 0 ?_ (fun h => absurd (Finset.mem_univ _) h)
      intro s _ hs
      have hψs : ∀ x, ψ s x = 0 := fun x => by simp [ψ, hs]
      simp [hψs]
    have hnorm_eq : normSq ψ = ∫ x : Fin N → E3, ‖ψ 0 x‖ ^ 2 := by
      unfold normSq
      refine Finset.sum_eq_single 0 ?_ (fun h => absurd (Finset.mem_univ _) h)
      intro s _ hs
      have hψs : ∀ x, ψ s x = 0 := fun x => by simp [ψ, hs]
      simp [hψs]
    have hint1 : Integrable (fun x : Fin N → E3 =>
        coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x * ‖ψ 0 x‖ ^ 2) volume :=
      hcoulomb_cont.integrable_of_hasCompactSupport hcoulomb_comp
    have hcomp2 : HasCompactSupport (fun x : Fin N → E3 => -(‖ψ 0 x‖ ^ 2)) :=
      hasCompactSupport_of_zero (hAdm.1 0).2 fun x hx => by simp [hx]
    have hint2 : Integrable (fun x : Fin N → E3 => -(‖ψ 0 x‖ ^ 2)) volume :=
      ((((hAdm.1 0).1.continuous).norm.pow 2).neg).integrable_of_hasCompactSupport hcomp2
    have hmono := integral_mono hint1 hint2 hcoulomb_le
    rw [integral_neg] at hmono
    linarith
  exact ⟨ψ, hAdm, hnorm_ne, div_neg_of_neg_of_pos hpot_neg hnorm_pos⟩

/-! ### Part 3: Regularized 3D Hardy inequality and upper bound on the ratio -/

private lemma integral_hasDerivAt_eq_zero_of_compact {h h' : ℝ → ℝ}
    (hd : ∀ t : ℝ, HasDerivAt h (h' t) t) (hcont : Continuous h')
    (hR : ∃ R : ℝ, 0 ≤ R ∧ ∀ t : ℝ, R < |t| → h t = 0 ∧ h' t = 0) :
    ∫ t : ℝ, h' t = 0 := by
  obtain ⟨R, hR0, hzero⟩ := hR
  let M : ℝ := R + 1
  have hM_le : -M ≤ M := by linarith
  have h_ind : Set.indicator (Set.Ioc (-M) M) h' = h' := by
    funext t
    by_cases ht : t ∈ Set.Ioc (-M) M
    · simp [ht]
    · simp only [Set.indicator_of_notMem ht]
      have habs : R < |t| := by
        rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
        rcases ht with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      exact (hzero t habs).2.symm
  have hint_eq : ∫ t : ℝ, h' t = ∫ t in (-M)..M, h' t := by
    rw [intervalIntegral.integral_of_le hM_le, ← integral_indicator measurableSet_Ioc, h_ind]
  rw [hint_eq, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hcont.intervalIntegrable (-M) M)]
  have hM1 : R < |M| := by rw [abs_of_pos (by linarith)]; linarith
  have hM2 : R < |-M| := by rw [abs_neg, abs_of_pos (by linarith)]; linarith
  rw [(hzero M hM1).1, (hzero (-M) hM2).1, sub_self]

private lemma integral_fderiv_single_E3_eq_zero (F : E3 → ℝ)
    (hC : ContDiff ℝ 1 F) (hK : HasCompactSupport F) (a : Fin 3) :
    ∫ y : E3, fderiv ℝ F y (EuclideanSpace.single a (1 : ℝ)) = 0 := by
  let v : E3 := EuclideanSpace.single a (1 : ℝ)
  let e1 : E3 ≃ᵐ (Fin 3 → ℝ) := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
  let e2 : (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) a
  let e : E3 ≃ᵐ ℝ × (Fin 2 → ℝ) := e1.trans e2
  have he : MeasurePreserving e volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) a).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3))
  have hfd_cont : Continuous (fun y : E3 => fderiv ℝ F y v) :=
    (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp (hC.continuous_fderiv (by simp))
  have hfd_comp : HasCompactSupport (fun y : E3 => fderiv ℝ F y v) :=
    hasCompactSupport_of_zero (hK.fderiv ℝ) fun y hy => by simp [hy]
  have hfd_int : Integrable (fun y : E3 => fderiv ℝ F y v) volume :=
    hfd_cont.integrable_of_hasCompactSupport hfd_comp
  have hcomp_eq : ∫ y : E3, fderiv ℝ F y v =
      ∫ p : ℝ × (Fin 2 → ℝ), fderiv ℝ F (e.symm p) v :=
    (he.symm.integral_comp' (fun y : E3 => fderiv ℝ F y v)).symm
  have hint_prod : Integrable (fun p : ℝ × (Fin 2 → ℝ) => fderiv ℝ F (e.symm p) v)
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (he.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hfd_int
  rw [hcomp_eq, Measure.volume_eq_prod, integral_prod_symm _ hint_prod]
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E3)
  let R0 : ℝ := max R 0
  have hslice_zero : ∀ z : Fin 2 → ℝ, ∫ t : ℝ, fderiv ℝ F (e.symm (t, z)) v = 0 := by
    intro z
    have he_line : ∀ t : ℝ, e.symm (t, z) = e.symm (0, z) + t • v := by
      intro t
      ext b
      dsimp [e, e1, e2, v]
      simp only [MeasurableEquiv.trans_apply, MeasurableEquiv.coe_toLp,
        MeasurableEquiv.piFinSuccAbove_symm_apply, PiLp.toLp_apply]
      by_cases hba : b = a
      · subst hba
        simp [Fin.insertNth_apply_same]
      · obtain ⟨c, rfl⟩ := Fin.exists_succAbove_eq hba
        simp [Fin.insertNth_apply_succAbove, hba]
    have hline_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => e.symm (s, z)) v t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ => e.symm (0, z) + s • v) v t := by
        simpa using ((hasDerivAt_id t).smul_const v).const_add (e.symm (0, z))
      exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall he_line)
    have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => F (e.symm (s, z)))
        (fderiv ℝ F (e.symm (t, z)) v) t := by
      intro t
      have hF : HasFDerivAt F (fderiv ℝ F (e.symm (t, z))) (e.symm (t, z)) :=
        (hC.differentiable (by simp) (e.symm (t, z))).hasFDerivAt
      exact hF.comp_hasDerivAt t (hline_deriv t)
    have hline_cont : Continuous (fun t : ℝ => e.symm (t, z)) := by
      have : (fun t : ℝ => e.symm (t, z)) = fun t => e.symm (0, z) + t • v := funext he_line
      rw [this]
      exact continuous_const.add (continuous_id.smul continuous_const)
    refine integral_hasDerivAt_eq_zero_of_compact hderiv (hfd_cont.comp hline_cont)
      ⟨R0, le_max_right R 0, fun t ht => ?_⟩
    have hnorm_ge : |t| ≤ ‖e.symm (t, z)‖ := by
      have hcoord : (e.symm (t, z)).ofLp a = t := by
        dsimp [e, e1, e2]
        simp [Fin.insertNth_apply_same]
      have hsq : t ^ 2 ≤ ‖e.symm (t, z)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hle := Finset.single_le_sum (f := fun b : Fin 3 => ‖(e.symm (t, z)).ofLp b‖ ^ 2)
          (fun b _ => sq_nonneg _) (Finset.mem_univ a)
        simpa [hcoord, Real.norm_eq_abs, sq_abs] using hle
      have h1 : Real.sqrt (t ^ 2) ≤ Real.sqrt (‖e.symm (t, z)‖ ^ 2) := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg _)] at h1
    have hnot : e.symm (t, z) ∉ tsupport F := by
      intro hmem
      have hb := hR hmem
      rw [Metric.mem_closedBall, dist_zero_right] at hb
      linarith [le_max_left R 0]
    refine ⟨image_eq_zero_of_notMem_tsupport hnot, ?_⟩
    have hnot_fd : e.symm (t, z) ∉ tsupport (fderiv ℝ F) :=
      fun h => hnot (tsupport_fderiv_subset ℝ h)
    rw [image_eq_zero_of_notMem_tsupport hnot_fd]
    simp
  simp [hslice_zero]

private lemma integral_fderiv_single_eq_zero {N : ℕ} (F : (Fin N → E3) → ℝ)
    (hC : ContDiff ℝ 1 F) (hK : HasCompactSupport F) (i : Fin N) (a : Fin 3) :
    ∫ x : Fin N → E3, fderiv ℝ F x (Pi.single i (EuclideanSpace.single a (1 : ℝ))) = 0 := by
  cases N with
  | zero => exact i.elim0
  | succ M =>
    let v0 : E3 := EuclideanSpace.single a (1 : ℝ)
    let v : Fin (M + 1) → E3 := Pi.single i v0
    let e : (Fin (M + 1) → E3) ≃ᵐ E3 × (Fin M → E3) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M + 1) => E3) i
    have he : MeasurePreserving e volume volume :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (M + 1) => E3) i
    have hfd_cont : Continuous (fun x : Fin (M + 1) → E3 => fderiv ℝ F x v) :=
      (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp (hC.continuous_fderiv (by simp))
    have hfd_comp : HasCompactSupport (fun x : Fin (M + 1) → E3 => fderiv ℝ F x v) :=
      hasCompactSupport_of_zero (hK.fderiv ℝ) fun x hx => by simp [hx]
    have hfd_int : Integrable (fun x : Fin (M + 1) → E3 => fderiv ℝ F x v) volume :=
      hfd_cont.integrable_of_hasCompactSupport hfd_comp
    have hcomp_eq : ∫ x : Fin (M + 1) → E3, fderiv ℝ F x v =
        ∫ p : E3 × (Fin M → E3), fderiv ℝ F (e.symm p) v :=
      (he.symm.integral_comp' (fun x : Fin (M + 1) → E3 => fderiv ℝ F x v)).symm
    have hint_prod : Integrable (fun p : E3 × (Fin M → E3) => fderiv ℝ F (e.symm p) v)
        (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (he.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hfd_int
    rw [hcomp_eq, Measure.volume_eq_prod, integral_prod_symm _ hint_prod]
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : Fin (M + 1) → E3)
    have hslice_zero : ∀ x' : Fin M → E3,
        ∫ y : E3, fderiv ℝ F (e.symm (y, x')) v = 0 := by
      intro x'
      let ins : E3 → (Fin (M + 1) → E3) := fun y => e.symm (y, x')
      have hins_eq : ∀ y : E3, ins y = e.symm (0, x') +
          ContinuousLinearMap.single ℝ (fun _ : Fin (M + 1) => E3) i y := by
        intro y
        funext j
        dsimp [ins, e]
        simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, ContinuousLinearMap.single_apply]
        by_cases hji : j = i
        · subst hji
          simp [Fin.insertNth_apply_same]
        · obtain ⟨c, rfl⟩ := Fin.exists_succAbove_eq hji
          simp [Fin.insertNth_apply_succAbove]
      have hins_contDiff : ContDiff ℝ 1 ins := by
        have hfun : ins = fun y => e.symm (0, x') +
            ContinuousLinearMap.single ℝ (fun _ : Fin (M + 1) => E3) i y := funext hins_eq
        rw [hfun]
        exact contDiff_const.add
          (ContinuousLinearMap.single ℝ (fun _ : Fin (M + 1) => E3) i).contDiff
      have hins_fderiv : ∀ y : E3,
          HasFDerivAt ins (ContinuousLinearMap.single ℝ (fun _ : Fin (M + 1) => E3) i) y := by
        intro y
        have h1 : HasFDerivAt (fun z : E3 => e.symm (0, x') +
            ContinuousLinearMap.single ℝ (fun _ : Fin (M + 1) => E3) i z)
            (ContinuousLinearMap.single ℝ (fun _ : Fin (M + 1) => E3) i) y := by
          simpa using (ContinuousLinearMap.single ℝ (fun _ : Fin (M + 1) => E3) i).hasFDerivAt.const_add
            (e.symm (0, x'))
        exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall hins_eq)
      let G : E3 → ℝ := fun y => F (ins y)
      have hG_C : ContDiff ℝ 1 G := hC.comp hins_contDiff
      have hG_K : HasCompactSupport G := by
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) (max R 0)) ?_
        intro y hy
        have hmem : ins y ∈ tsupport F := subset_tsupport F hy
        have hb := hR hmem
        rw [Metric.mem_closedBall, dist_zero_right] at hb ⊢
        have hnorm : ‖y‖ ≤ ‖ins y‖ := by
          have h1 : ins y i = y := by
            dsimp [ins, e]
            simp [Fin.insertNth_apply_same]
          simpa [h1] using norm_le_pi_norm (ins y) i
        exact hnorm.trans (hb.trans (le_max_left R 0))
      have hG_fderiv : ∀ y : E3, fderiv ℝ G y v0 = fderiv ℝ F (e.symm (y, x')) v := by
        intro y
        have hF : HasFDerivAt F (fderiv ℝ F (ins y)) (ins y) :=
          (hC.differentiable (by simp) (ins y)).hasFDerivAt
        have hcomp := hF.comp y (hins_fderiv y)
        change fderiv ℝ (F ∘ ins) y v0 = fderiv ℝ F (e.symm (y, x')) v
        rw [hcomp.fderiv]
        simp [v, ins]
      simp_rw [← hG_fderiv]
      exact integral_fderiv_single_E3_eq_zero G hG_C hG_K a
    simp [hslice_zero]

private lemma complex_dot_le (z w : ℂ) :
    |z.re * w.re + z.im * w.im| ≤ ‖z‖ * ‖w‖ := by
  have hz : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hw : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hsq : (z.re * w.re + z.im * w.im) ^ 2 ≤ (‖z‖ * ‖w‖) ^ 2 := by
    rw [mul_pow, hz, hw]
    nlinarith [sq_nonneg (z.re * w.im - z.im * w.re)]
  have h1 : Real.sqrt ((z.re * w.re + z.im * w.im) ^ 2) ≤ Real.sqrt ((‖z‖ * ‖w‖) ^ 2) :=
    Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (mul_nonneg (norm_nonneg z) (norm_nonneg w))] at h1

private lemma fin3_cauchy_schwarz (u v : Fin 3 → ℝ) (hu : ∀ a, 0 ≤ u a) (hv : ∀ a, 0 ≤ v a) :
    ∑ a : Fin 3, u a * v a ≤
      Real.sqrt (∑ a : Fin 3, (u a) ^ 2) * Real.sqrt (∑ a : Fin 3, (v a) ^ 2) := by
  have hsq : (∑ a : Fin 3, u a * v a) ^ 2 ≤
      (∑ a : Fin 3, (u a) ^ 2) * (∑ a : Fin 3, (v a) ^ 2) := by
    simp only [Fin.sum_univ_three]
    nlinarith [sq_nonneg (u 0 * v 1 - u 1 * v 0),
      sq_nonneg (u 0 * v 2 - u 2 * v 0),
      sq_nonneg (u 1 * v 2 - u 2 * v 1)]
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun a _ => sq_nonneg (u a))]
  have hnonneg : 0 ≤ ∑ a : Fin 3, u a * v a :=
    Finset.sum_nonneg fun a _ => mul_nonneg (hu a) (hv a)
  rw [← Real.sqrt_sq hnonneg]
  exact Real.sqrt_le_sqrt hsq

private lemma hardy_reg {N : ℕ} (f : (Fin N → E3) → ℂ)
    (hC : ContDiff ℝ 1 f) (hK : HasCompactSupport f) (i : Fin N) {ε : ℝ} (hε : 0 < ε) :
    ∫ x : Fin N → E3, (1 / Real.sqrt (‖x i‖ ^ 2 + ε ^ 2)) * ‖f x‖ ^ 2 ≤
      ∫ x : Fin N → E3, ‖f x‖ * Real.sqrt (∑ a : Fin 3,
        ‖fderiv ℝ f x (Pi.single i (EuclideanSpace.single a (1 : ℝ)))‖ ^ 2) := by
  let S : (Fin N → E3) → ℝ := fun x => Real.sqrt (‖x i‖ ^ 2 + ε ^ 2)
  have hS_pos : ∀ x, 0 < S x := fun x => Real.sqrt_pos.mpr (by positivity)
  have hS_sq : ∀ x, S x ^ 2 = ‖x i‖ ^ 2 + ε ^ 2 := fun x => Real.sq_sqrt (by positivity)
  have hnorm_sq_cd : ContDiff ℝ 1 (fun x : Fin N → E3 => ‖x i‖ ^ 2 + ε ^ 2) := by
    have hrew : (fun x : Fin N → E3 => ‖x i‖ ^ 2 + ε ^ 2) =
        fun x => (∑ b : Fin 3, ((x i).ofLp b) ^ 2) + ε ^ 2 := by
      funext x
      rw [EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hrew]
    refine (contDiff_finset_sum fun b _ => ?_).add contDiff_const
    have hcoord : ContDiff ℝ 1 (fun x : Fin N → E3 => (x i).ofLp b) :=
      ((EuclideanSpace.proj b).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => E3) i)).contDiff
    exact hcoord.pow 2
  have hS_cd : ContDiff ℝ 1 S := hnorm_sq_cd.sqrt fun x => ne_of_gt (by positivity)
  let w : Fin 3 → (Fin N → E3) → ℝ := fun a x => (x i).ofLp a / S x
  have hw_cd : ∀ a : Fin 3, ContDiff ℝ 1 (w a) := by
    intro a
    have hcoord : ContDiff ℝ 1 (fun x : Fin N → E3 => (x i).ofLp a) :=
      ((EuclideanSpace.proj a).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => E3) i)).contDiff
    exact hcoord.div hS_cd fun x => (hS_pos x).ne'
  have hfnorm_cd : ContDiff ℝ 1 (fun x : Fin N → E3 => ‖f x‖ ^ 2) := by
    have hrew : (fun x : Fin N → E3 => ‖f x‖ ^ 2) =
        fun x => (f x).re * (f x).re + (f x).im * (f x).im := by
      funext x; rw [Complex.sq_norm, Complex.normSq_apply]
    rw [hrew]
    exact ((Complex.reCLM.contDiff.comp hC).mul (Complex.reCLM.contDiff.comp hC)).add
      ((Complex.imCLM.contDiff.comp hC).mul (Complex.imCLM.contDiff.comp hC))
  let F : Fin 3 → (Fin N → E3) → ℝ := fun a x => w a x * ‖f x‖ ^ 2
  have hF_cd : ∀ a : Fin 3, ContDiff ℝ 1 (F a) := fun a => (hw_cd a).mul hfnorm_cd
  have hF_comp : ∀ a : Fin 3, HasCompactSupport (F a) := fun a =>
    hasCompactSupport_of_zero hK fun x hx => by simp [F, hx]
  let v : Fin 3 → (Fin N → E3) := fun a => Pi.single i (EuclideanSpace.single a (1 : ℝ))
  have hF_fderiv : ∀ a : Fin 3, ∀ x : Fin N → E3,
      fderiv ℝ (F a) x (v a) =
        ((‖x i‖ ^ 2 + ε ^ 2 - ((x i).ofLp a) ^ 2) / (S x) ^ 3) * ‖f x‖ ^ 2 +
          w a x * (2 * ((f x).re * (fderiv ℝ f x (v a)).re +
            (f x).im * (fderiv ℝ f x (v a)).im)) := by
    intro a x
    have hline_deriv : HasDerivAt (fun t : ℝ => x + t • v a) (v a) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (v a)).const_add x
    have hF_deriv1 : HasDerivAt (fun t : ℝ => F a (x + t • v a)) (fderiv ℝ (F a) x (v a)) 0 := by
      have h1 : HasFDerivAt (F a) (fderiv ℝ (F a) x) (x + (0 : ℝ) • v a) := by
        simpa using ((hF_cd a).differentiable (by simp) x).hasFDerivAt
      exact h1.comp_hasDerivAt 0 hline_deriv
    have hcoord_line : ∀ t : ℝ, ((x + t • v a) i).ofLp a = (x i).ofLp a + t := by
      intro t
      simp [v, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same]
    have hnorm_line : ∀ t : ℝ,
        ‖(x + t • v a) i‖ ^ 2 + ε ^ 2 = (‖x i‖ ^ 2 + ε ^ 2) + 2 * ((x i).ofLp a) * t + t ^ 2 := by
      intro t
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have hterm : ∀ b : Fin 3,
          ‖((x + t • v a) i).ofLp b‖ ^ 2 =
            ‖(x i).ofLp b‖ ^ 2 + if b = a then 2 * ((x i).ofLp a) * t + t ^ 2 else 0 := by
        intro b
        simp only [v, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, Real.norm_eq_abs, sq_abs]
        split_ifs with hba
        · subst hba; ring
        · simp
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    have hS_line : HasDerivAt (fun t : ℝ => S (x + t • v a)) (((x i).ofLp a) / S x) 0 := by
      have hpoly : HasDerivAt (fun t : ℝ => (‖x i‖ ^ 2 + ε ^ 2) + 2 * ((x i).ofLp a) * t + t ^ 2)
          (2 * ((x i).ofLp a)) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => (‖x i‖ ^ 2 + ε ^ 2) + 2 * ((x i).ofLp a) * t)
            (2 * ((x i).ofLp a)) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * ((x i).ofLp a))).const_add
            (‖x i‖ ^ 2 + ε ^ 2)
        have h2 : HasDerivAt (fun t : ℝ => t ^ 2) (0 : ℝ) 0 := by
          simpa using hasDerivAt_pow 2 (0 : ℝ)
        have h3 : HasDerivAt (fun t : ℝ =>
            ((‖x i‖ ^ 2 + ε ^ 2) + 2 * ((x i).ofLp a) * t) + t ^ 2)
            (2 * ((x i).ofLp a) + 0) 0 := HasDerivAt.add h1 h2
        rwa [add_zero] at h3
      have hpoly' : HasDerivAt (fun t : ℝ => ‖(x + t • v a) i‖ ^ 2 + ε ^ 2)
          (2 * ((x i).ofLp a)) 0 :=
        hpoly.congr_of_eventuallyEq (Filter.Eventually.of_forall hnorm_line)
      have hsqrt := hpoly'.sqrt (by positivity : ‖(x + (0 : ℝ) • v a) i‖ ^ 2 + ε ^ 2 ≠ 0)
      have hval : 2 * ((x i).ofLp a) / (2 * Real.sqrt (‖(x + (0 : ℝ) • v a) i‖ ^ 2 + ε ^ 2)) =
          ((x i).ofLp a) / S x := by
        simp only [zero_smul, add_zero, S]
        field_simp [(hS_pos x).ne']
      rwa [hval] at hsqrt
    have hw_line : HasDerivAt (fun t : ℝ => w a (x + t • v a))
        ((‖x i‖ ^ 2 + ε ^ 2 - ((x i).ofLp a) ^ 2) / (S x) ^ 3) 0 := by
      have hnum : HasDerivAt (fun t : ℝ => ((x + t • v a) i).ofLp a) 1 0 := by
        have h1 : HasDerivAt (fun t : ℝ => (x i).ofLp a + t) 1 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_add ((x i).ofLp a)
        exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall hcoord_line)
      have hdiv := hnum.div hS_line (by simpa [S] using (hS_pos x).ne')
      have hval : (1 * S (x + (0 : ℝ) • v a) - ((x + (0 : ℝ) • v a) i).ofLp a *
            (((x i).ofLp a) / S x)) / S (x + (0 : ℝ) • v a) ^ 2 =
          (‖x i‖ ^ 2 + ε ^ 2 - ((x i).ofLp a) ^ 2) / (S x) ^ 3 := by
        simp only [zero_smul, add_zero]
        have hSpos := hS_pos x
        have hSsq := hS_sq x
        field_simp [hSpos.ne']
        nlinarith [hSsq]
      rwa [hval] at hdiv
    have hf_line : HasDerivAt (fun t : ℝ => f (x + t • v a)) (fderiv ℝ f x (v a)) 0 := by
      have h1 : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v a) := by
        simpa using (hC.differentiable (by simp) x).hasFDerivAt
      exact h1.comp_hasDerivAt 0 hline_deriv
    have hre : HasDerivAt (fun t : ℝ => (f (x + t • v a)).re) (fderiv ℝ f x (v a)).re 0 :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hf_line
    have him : HasDerivAt (fun t : ℝ => (f (x + t • v a)).im) (fderiv ℝ f x (v a)).im 0 :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hf_line
    have hfnorm_line : HasDerivAt (fun t : ℝ => ‖f (x + t • v a)‖ ^ 2)
        (2 * ((f x).re * (fderiv ℝ f x (v a)).re + (f x).im * (fderiv ℝ f x (v a)).im)) 0 := by
      have h1 := (hre.mul hre).add (him.mul him)
      have hrew : (fun t : ℝ => ‖f (x + t • v a)‖ ^ 2) =
          fun t => (f (x + t • v a)).re * (f (x + t • v a)).re +
            (f (x + t • v a)).im * (f (x + t • v a)).im := by
        funext t; rw [Complex.sq_norm, Complex.normSq_apply]
      have h2 : (fderiv ℝ f x (v a)).re * (f (x + (0 : ℝ) • v a)).re +
          (f (x + (0 : ℝ) • v a)).re * (fderiv ℝ f x (v a)).re +
          ((fderiv ℝ f x (v a)).im * (f (x + (0 : ℝ) • v a)).im +
          (f (x + (0 : ℝ) • v a)).im * (fderiv ℝ f x (v a)).im) =
          2 * ((f x).re * (fderiv ℝ f x (v a)).re + (f x).im * (fderiv ℝ f x (v a)).im) := by
        simp only [zero_smul, add_zero]; ring
      rw [hrew, ← h2]
      exact h1
    have hF_deriv2 := hw_line.mul hfnorm_line
    simp only [zero_smul, add_zero] at hF_deriv2
    exact hF_deriv1.unique hF_deriv2
  have hpointwise : ∀ x : Fin N → E3,
      (2 / S x) * ‖f x‖ ^ 2 ≤
        (∑ a : Fin 3, fderiv ℝ (F a) x (v a)) +
          2 * (‖f x‖ * Real.sqrt (∑ a : Fin 3, ‖fderiv ℝ f x (v a)‖ ^ 2)) := by
    intro x
    have hdiv_ge : 2 / S x ≤
        ∑ a : Fin 3, (‖x i‖ ^ 2 + ε ^ 2 - ((x i).ofLp a) ^ 2) / (S x) ^ 3 := by
      rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin]
      have hnorm_sum : ∑ a : Fin 3, ((x i).ofLp a) ^ 2 = ‖x i‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [Real.norm_eq_abs, sq_abs]
      rw [hnorm_sum, nsmul_eq_mul]
      have hSpos := hS_pos x
      have hSsq := hS_sq x
      have hnum : 2 * (S x) ^ 2 ≤ 3 * (‖x i‖ ^ 2 + ε ^ 2) - ‖x i‖ ^ 2 := by
        nlinarith [sq_nonneg ε, hSsq]
      calc
        2 / S x = 2 * (S x) ^ 2 / (S x) ^ 3 := by field_simp [hSpos.ne']
        _ ≤ ((3 : ℝ) * (‖x i‖ ^ 2 + ε ^ 2) - ‖x i‖ ^ 2) / (S x) ^ 3 :=
          div_le_div_of_nonneg_right hnum (by positivity)
    have hcross_le :
        -(∑ a : Fin 3, w a x * (2 * ((f x).re * (fderiv ℝ f x (v a)).re +
            (f x).im * (fderiv ℝ f x (v a)).im))) ≤
          2 * (‖f x‖ * Real.sqrt (∑ a : Fin 3, ‖fderiv ℝ f x (v a)‖ ^ 2)) := by
      have h1 : -(∑ a : Fin 3, w a x * (2 * ((f x).re * (fderiv ℝ f x (v a)).re +
            (f x).im * (fderiv ℝ f x (v a)).im))) ≤
          2 * ‖f x‖ * ∑ a : Fin 3, |w a x| * ‖fderiv ℝ f x (v a)‖ := by
        rw [← Finset.sum_neg_distrib, Finset.mul_sum]
        refine Finset.sum_le_sum fun a _ => ?_
        have hdot := complex_dot_le (f x) (fderiv ℝ f x (v a))
        have habs : -(w a x * ((f x).re * (fderiv ℝ f x (v a)).re +
            (f x).im * (fderiv ℝ f x (v a)).im)) ≤
            |w a x| * |(f x).re * (fderiv ℝ f x (v a)).re +
              (f x).im * (fderiv ℝ f x (v a)).im| := by
          rw [← abs_mul]; exact neg_le_abs _
        nlinarith [abs_nonneg (w a x)]
      have hcs := fin3_cauchy_schwarz (fun a => |w a x|) (fun a => ‖fderiv ℝ f x (v a)‖)
        (fun a => abs_nonneg _) (fun a => norm_nonneg _)
      have hw_sum : ∑ a : Fin 3, |w a x| ^ 2 ≤ 1 := by
        have h1 : ∑ a : Fin 3, |w a x| ^ 2 = ‖x i‖ ^ 2 / (S x) ^ 2 := by
          simp_rw [sq_abs, w, div_pow, ← Finset.sum_div]
          rw [EuclideanSpace.norm_sq_eq]
          simp [Real.norm_eq_abs, sq_abs]
        rw [h1, hS_sq x]
        exact div_le_one_of_le₀ (by nlinarith [sq_nonneg ε]) (by positivity)
      have hsqrt_w : Real.sqrt (∑ a : Fin 3, |w a x| ^ 2) ≤ 1 := by
        simpa using Real.sqrt_le_sqrt hw_sum
      have h2 : ∑ a : Fin 3, |w a x| * ‖fderiv ℝ f x (v a)‖ ≤
          Real.sqrt (∑ a : Fin 3, ‖fderiv ℝ f x (v a)‖ ^ 2) := by
        calc
          ∑ a : Fin 3, |w a x| * ‖fderiv ℝ f x (v a)‖
              ≤ Real.sqrt (∑ a : Fin 3, |w a x| ^ 2) *
                  Real.sqrt (∑ a : Fin 3, ‖fderiv ℝ f x (v a)‖ ^ 2) := hcs
          _ ≤ 1 * Real.sqrt (∑ a : Fin 3, ‖fderiv ℝ f x (v a)‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hsqrt_w (Real.sqrt_nonneg _)
          _ = Real.sqrt (∑ a : Fin 3, ‖fderiv ℝ f x (v a)‖ ^ 2) := one_mul _
      nlinarith [norm_nonneg (f x)]
    have hsum_eq : ∑ a : Fin 3, fderiv ℝ (F a) x (v a) =
        (∑ a : Fin 3, (‖x i‖ ^ 2 + ε ^ 2 - ((x i).ofLp a) ^ 2) / (S x) ^ 3) * ‖f x‖ ^ 2 +
          ∑ a : Fin 3, w a x * (2 * ((f x).re * (fderiv ℝ f x (v a)).re +
            (f x).im * (fderiv ℝ f x (v a)).im)) := by
      simp_rw [hF_fderiv, Finset.sum_add_distrib, Finset.sum_mul]
    nlinarith [mul_le_mul_of_nonneg_right hdiv_ge (sq_nonneg ‖f x‖), hcross_le, hsum_eq]
  have hint_lhs : Integrable (fun x : Fin N → E3 => (2 / S x) * ‖f x‖ ^ 2) volume :=
    ((continuous_const.div hS_cd.continuous (fun x => (hS_pos x).ne')).mul
      hfnorm_cd.continuous).integrable_of_hasCompactSupport
        (hasCompactSupport_of_zero hK fun x hx => by simp [hx])
  have hint_F : ∀ a : Fin 3, Integrable (fun x : Fin N → E3 => fderiv ℝ (F a) x (v a)) volume := by
    intro a
    refine ((ContinuousLinearMap.apply ℝ ℝ (v a)).continuous.comp
      ((hF_cd a).continuous_fderiv (by simp))).integrable_of_hasCompactSupport ?_
    exact hasCompactSupport_of_zero ((hF_comp a).fderiv ℝ) fun x hx => by simp [hx]
  have hint_rhs_grad : Integrable (fun x : Fin N → E3 =>
      ‖f x‖ * Real.sqrt (∑ a : Fin 3, ‖fderiv ℝ f x (v a)‖ ^ 2)) volume := by
    have hcont : Continuous (fun x : Fin N → E3 =>
        ‖f x‖ * Real.sqrt (∑ a : Fin 3, ‖fderiv ℝ f x (v a)‖ ^ 2)) := by
      refine hC.continuous.norm.mul (Continuous.sqrt (continuous_finsetSum _ fun a _ => ?_))
      exact ((ContinuousLinearMap.apply ℝ ℂ (v a)).continuous.comp
        (hC.continuous_fderiv (by simp))).norm.pow 2
    exact hcont.integrable_of_hasCompactSupport
      (hasCompactSupport_of_zero hK fun x hx => by simp [hx])
  have hint_sum_F : Integrable (fun x : Fin N → E3 => ∑ a : Fin 3, fderiv ℝ (F a) x (v a)) volume :=
    integrable_finsetSum _ fun a _ => hint_F a
  have hint_rhs : Integrable (fun x : Fin N → E3 =>
      (∑ a : Fin 3, fderiv ℝ (F a) x (v a)) +
        2 * (‖f x‖ * Real.sqrt (∑ a : Fin 3, ‖fderiv ℝ f x (v a)‖ ^ 2))) volume :=
    hint_sum_F.add (hint_rhs_grad.const_mul 2)
  have hmono := integral_mono hint_lhs hint_rhs hpointwise
  rw [integral_add hint_sum_F (hint_rhs_grad.const_mul 2),
    integral_finsetSum _ (fun a _ => hint_F a),
    integral_const_mul] at hmono
  have hF_zero : ∑ a : Fin 3, ∫ x : Fin N → E3, fderiv ℝ (F a) x (v a) = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    exact integral_fderiv_single_eq_zero (F a) (hF_cd a) (hF_comp a) i a
  rw [hF_zero, zero_add] at hmono
  have hlhs_eq : ∫ x : Fin N → E3, (2 / S x) * ‖f x‖ ^ 2 =
      2 * ∫ x : Fin N → E3, (1 / S x) * ‖f x‖ ^ 2 := by
    rw [← integral_const_mul]
    congr 1; funext x; ring
  linarith

private lemma ae_coord_ne_zero {N : ℕ} (i : Fin N) :
    ∀ᵐ x : Fin N → E3, x i ≠ 0 := by
  let S : Submodule ℝ (Fin N → E3) :=
    LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin N => E3) i)
  have hne : S ≠ ⊤ := by
    intro htop
    have hmem : Pi.single i (EuclideanSpace.single 0 (1 : ℝ)) ∈ S := by
      rw [htop]; trivial
    have h0 : EuclideanSpace.single 0 (1 : ℝ) = (0 : E3) := by
      simp [S] at hmem
    have h1 := congr_arg (fun y : E3 => y.ofLp 0) h0
    simp at h1
  have hmeas : volume (S : Set (Fin N → E3)) = 0 :=
    Measure.addHaar_submodule volume S hne
  rw [ae_iff]
  have hset : {x : Fin N → E3 | ¬ x i ≠ 0} = (S : Set (Fin N → E3)) := by
    ext x; simp [S]
  rw [hset]
  exact hmeas

private lemma hardy_single {N : ℕ} (f : (Fin N → E3) → ℂ)
    (hC : ContDiff ℝ 1 f) (hK : HasCompactSupport f) (i : Fin N) :
    Integrable (fun x : Fin N → E3 => (1 / ‖x i‖) * ‖f x‖ ^ 2) volume ∧
    ∫ x : Fin N → E3, (1 / ‖x i‖) * ‖f x‖ ^ 2 ≤
      ∫ x : Fin N → E3, ‖f x‖ * Real.sqrt (∑ a : Fin 3,
        ‖fderiv ℝ f x (Pi.single i (EuclideanSpace.single a (1 : ℝ)))‖ ^ 2) := by
  let M : ℝ := ∫ x : Fin N → E3, ‖f x‖ * Real.sqrt (∑ a : Fin 3,
    ‖fderiv ℝ f x (Pi.single i (EuclideanSpace.single a (1 : ℝ)))‖ ^ 2)
  have hM_nonneg : 0 ≤ M :=
    integral_nonneg fun x => mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  let ε : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hε_pos : ∀ k : ℕ, 0 < ε k := fun k => by dsimp [ε]; positivity
  let h : ℕ → (Fin N → E3) → ℝ := fun k x =>
    (1 / Real.sqrt (‖x i‖ ^ 2 + (ε k) ^ 2)) * ‖f x‖ ^ 2
  let H : (Fin N → E3) → ℝ := fun x => (1 / ‖x i‖) * ‖f x‖ ^ 2
  have hh_nonneg : ∀ k x, 0 ≤ h k x := fun k x => by dsimp [h]; positivity
  have hH_nonneg : ∀ x, 0 ≤ H x := fun x => by dsimp [H]; positivity
  have hh_cont : ∀ k, Continuous (h k) := by
    intro k
    have hdenom : Continuous (fun x : Fin N → E3 => Real.sqrt (‖x i‖ ^ 2 + (ε k) ^ 2)) :=
      Continuous.sqrt ((((continuous_apply i).norm.pow 2)).add continuous_const)
    have hdenom_ne : ∀ x : Fin N → E3, Real.sqrt (‖x i‖ ^ 2 + (ε k) ^ 2) ≠ 0 :=
      fun x => (Real.sqrt_pos.mpr (by positivity : 0 < ‖x i‖ ^ 2 + (ε k) ^ 2)).ne'
    exact (continuous_const.div hdenom hdenom_ne).mul (hC.continuous.norm.pow 2)
  have hh_int : ∀ k, Integrable (h k) volume := fun k =>
    (hh_cont k).integrable_of_hasCompactSupport
      (hasCompactSupport_of_zero hK fun x hx => by simp [h, hx])
  have hh_mono : Monotone (fun k x => ENNReal.ofReal (h k x)) := by
    intro k m hkm x
    apply ENNReal.ofReal_le_ofReal
    dsimp [h, ε]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    refine one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity)) ?_
    have h1 : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hkm 1)
    have hsq : ((1 : ℝ) / ((m : ℝ) + 1)) ^ 2 ≤ ((1 : ℝ) / ((k : ℝ) + 1)) ^ 2 :=
      sq_le_sq' (by linarith [hε_pos m]) h1
    exact Real.sqrt_le_sqrt (by linarith)
  have hsup_ae : (fun x => ENNReal.ofReal (H x)) =ᵐ[volume]
      fun x => ⨆ k : ℕ, ENNReal.ofReal (h k x) := by
    filter_upwards [ae_coord_ne_zero i] with x hx
    have hnorm_pos : 0 < ‖x i‖ := norm_pos_iff.mpr hx
    apply le_antisymm
    · have htend_ε : Filter.Tendsto ε Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have htend_h : Filter.Tendsto (fun k => h k x) Filter.atTop (nhds (H x)) := by
        have h1 : Filter.Tendsto (fun k => ‖x i‖ ^ 2 + (ε k) ^ 2) Filter.atTop
            (nhds (‖x i‖ ^ 2 + 0 ^ 2)) :=
          tendsto_const_nhds.add (htend_ε.pow 2)
        have h2 : Filter.Tendsto (fun k => Real.sqrt (‖x i‖ ^ 2 + (ε k) ^ 2)) Filter.atTop
            (nhds ‖x i‖) := by
          have h2' := (Real.continuous_sqrt.tendsto (‖x i‖ ^ 2 + 0 ^ 2)).comp h1
          simpa [Function.comp_def, Real.sqrt_sq hnorm_pos.le] using h2'
        exact (tendsto_const_nhds.div h2 hnorm_pos.ne').mul tendsto_const_nhds
      have htend_enn : Filter.Tendsto (fun k => ENNReal.ofReal (h k x)) Filter.atTop
          (nhds (ENNReal.ofReal (H x))) :=
        (ENNReal.continuous_ofReal.tendsto (H x)).comp htend_h
      exact le_of_tendsto' htend_enn fun k => le_iSup (fun m => ENNReal.ofReal (h m x)) k
    · refine iSup_le fun k => ENNReal.ofReal_le_ofReal ?_
      dsimp [h, H]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      refine one_div_le_one_div_of_le hnorm_pos ?_
      calc
        ‖x i‖ = Real.sqrt (‖x i‖ ^ 2) := (Real.sqrt_sq hnorm_pos.le).symm
        _ ≤ Real.sqrt (‖x i‖ ^ 2 + (ε k) ^ 2) :=
          Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have hlint_le : ∫⁻ x : Fin N → E3, ENNReal.ofReal (H x) ≤ ENNReal.ofReal M := by
    rw [lintegral_congr_ae hsup_ae,
      lintegral_iSup (f := fun k x => ENNReal.ofReal (h k x))
        (fun k => (ENNReal.continuous_ofReal.comp (hh_cont k)).measurable) hh_mono]
    refine iSup_le fun k => ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hh_int k) (Filter.Eventually.of_forall (hh_nonneg k))]
    exact ENNReal.ofReal_le_ofReal (hardy_reg f hC hK i (hε_pos k))
  have hH_meas : AEStronglyMeasurable H volume := by
    have hm : Measurable H :=
      (measurable_const.div (continuous_apply i).norm.measurable).mul
        (hC.continuous.norm.pow 2).measurable
    exact hm.aestronglyMeasurable
  have hH_fin : HasFiniteIntegral H volume := by
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hH_nonneg)]
    exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
  have hH_int : Integrable H volume := ⟨hH_meas, hH_fin⟩
  refine ⟨hH_int, ?_⟩
  have hof : ENNReal.ofReal (∫ x : Fin N → E3, H x) ≤ ENNReal.ofReal M := by
    rw [ofReal_integral_eq_lintegral_ofReal hH_int (Filter.Eventually.of_forall hH_nonneg)]
    exact hlint_le
  exact (ENNReal.ofReal_le_ofReal_iff hM_nonneg).mp hof

private lemma continuous_fderiv_apply_norm_sq {N : ℕ} {f : (Fin N → E3) → ℂ}
    (hf : ContDiff ℝ 1 f) (v : Fin N → E3) :
    Continuous (fun x : Fin N → E3 => ‖fderiv ℝ f x v‖ ^ 2) :=
  ((ContinuousLinearMap.apply ℝ ℂ v).continuous.comp (hf.continuous_fderiv (by simp))).norm.pow 2

private lemma amgm_integral_step {N : ℕ} (f : (Fin N → E3) → ℂ)
    (hC : ContDiff ℝ 1 f) (hK : HasCompactSupport f) (i : Fin N) {t : ℝ} (ht : 0 < t) :
    ∫ x : Fin N → E3, ‖f x‖ * Real.sqrt (∑ a : Fin 3,
      ‖fderiv ℝ f x (Pi.single i (EuclideanSpace.single a (1 : ℝ)))‖ ^ 2) ≤
    (t / 2) * (∫ x : Fin N → E3, ‖f x‖ ^ 2) +
      (1 / (2 * t)) * (∫ x : Fin N → E3, ∑ a : Fin 3,
        ‖fderiv ℝ f x (Pi.single i (EuclideanSpace.single a (1 : ℝ)))‖ ^ 2) := by
  let g1 : (Fin N → E3) → ℝ := fun x => ‖f x‖ ^ 2
  let g2 : (Fin N → E3) → ℝ := fun x =>
    ∑ a : Fin 3, ‖fderiv ℝ f x (Pi.single i (EuclideanSpace.single a (1 : ℝ)))‖ ^ 2
  have hg1_int : Integrable g1 volume :=
    (hC.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (hasCompactSupport_of_zero hK fun x hx => by simp [hx])
  have hg2_int : Integrable g2 volume := by
    refine integrable_finsetSum _ fun a _ => ?_
    exact (continuous_fderiv_apply_norm_sq hC
      (Pi.single i (EuclideanSpace.single a (1 : ℝ)))).integrable_of_hasCompactSupport
        (hasCompactSupport_of_zero (hK.fderiv ℝ) fun x hx => by simp [hx])
  have hmix_int : Integrable (fun x : Fin N → E3 => ‖f x‖ * Real.sqrt (g2 x)) volume := by
    have hg2_cont : Continuous g2 :=
      continuous_finsetSum _ fun a _ =>
        continuous_fderiv_apply_norm_sq hC (Pi.single i (EuclideanSpace.single a (1 : ℝ)))
    exact (hC.continuous.norm.mul hg2_cont.sqrt).integrable_of_hasCompactSupport
      (hasCompactSupport_of_zero hK fun x hx => by simp [hx])
  have hamgm : ∀ x : Fin N → E3,
      ‖f x‖ * Real.sqrt (g2 x) ≤ (t / 2) * g1 x + (1 / (2 * t)) * g2 x := by
    intro x
    set u := ‖f x‖
    set w := Real.sqrt (g2 x)
    have hg2_nonneg : 0 ≤ g2 x := Finset.sum_nonneg fun a _ => sq_nonneg _
    have hw_sq : w ^ 2 = g2 x := Real.sq_sqrt hg2_nonneg
    have hsq : 0 ≤ (t * u - w) ^ 2 := sq_nonneg _
    have h2t : 0 < 2 * t := by positivity
    have hmul : (2 * t) * (u * w) ≤ (2 * t) * ((t / 2) * u ^ 2 + (1 / (2 * t)) * w ^ 2) := by
      have hrew : (2 * t) * ((t / 2) * u ^ 2 + (1 / (2 * t)) * w ^ 2) = t ^ 2 * u ^ 2 + w ^ 2 := by
        field_simp [ht.ne']
      rw [hrew]
      nlinarith
    have hle := le_of_mul_le_mul_left hmul h2t
    simpa only [g1, hw_sq] using hle
  have hcomb : Integrable (fun x : Fin N → E3 => (t / 2) * g1 x + (1 / (2 * t)) * g2 x) volume :=
    (hg1_int.const_mul (t / 2)).add (hg2_int.const_mul (1 / (2 * t)))
  calc
    ∫ x : Fin N → E3, ‖f x‖ * Real.sqrt (g2 x)
        ≤ ∫ x : Fin N → E3, ((t / 2) * g1 x + (1 / (2 * t)) * g2 x) :=
          integral_mono hmix_int hcomb hamgm
    _ = (t / 2) * (∫ x : Fin N → E3, g1 x) + (1 / (2 * t)) * (∫ x : Fin N → E3, g2 x) := by
          rw [integral_add (hg1_int.const_mul (t / 2)) (hg2_int.const_mul (1 / (2 * t))),
            integral_const_mul, integral_const_mul]

private lemma neg_potential_le (Z N : ℕ) (hZ : 1 ≤ Z) (hN : 1 ≤ N)
    {ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ}
    (hA : Admissible ψ) (hnorm : normSq ψ ≠ 0) :
    -potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) ψ ≤
      (Z : ℝ) * Real.sqrt (2 * (N : ℝ)) * Real.sqrt (normSq ψ) * Real.sqrt (kinetic ψ) := by
  have hnorm_pos : 0 < normSq ψ := normSq_pos hnorm
  have hkin_pos : 0 < kinetic ψ := kinetic_pos_of_admissible hN hA hnorm
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  let t : ℝ := Real.sqrt (2 * kinetic ψ / ((N : ℝ) * normSq ψ))
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have ht_sq : t ^ 2 = 2 * kinetic ψ / ((N : ℝ) * normSq ψ) := Real.sq_sqrt (by positivity)
  have hs_bound : ∀ s : Fin N → Fin 2,
      -(∫ x : Fin N → E3, coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x * ‖ψ s x‖ ^ 2) ≤
        (Z : ℝ) * ((t / 2) * (N : ℝ) * (∫ x : Fin N → E3, ‖ψ s x‖ ^ 2) +
          (1 / t) * (∫ x : Fin N → E3, (1 / 2 : ℝ) * ∑ i : Fin N, ∑ a : Fin 3,
            ‖fderiv ℝ (ψ s) x (Pi.single i (EuclideanSpace.single a (1 : ℝ)))‖ ^ 2)) := by
    intro s
    have hgrad_i_int : ∀ i : Fin N, Integrable (fun x : Fin N → E3 =>
        ∑ a : Fin 3, ‖fderiv ℝ (ψ s) x (Pi.single i (EuclideanSpace.single a (1 : ℝ)))‖ ^ 2) volume := by
      intro i
      refine integrable_finsetSum _ fun a _ => ?_
      exact (continuous_fderiv_apply_norm_sq (hA.1 s).1
        (Pi.single i (EuclideanSpace.single a (1 : ℝ)))).integrable_of_hasCompactSupport
          (hasCompactSupport_of_zero ((hA.1 s).2.fderiv ℝ) fun x hx => by simp [hx])
    have hhardy := fun i : Fin N => hardy_single (ψ s) (hA.1 s).1 (hA.1 s).2 i
    have hrhs_nonneg : 0 ≤ (Z : ℝ) * ((t / 2) * (N : ℝ) * (∫ x : Fin N → E3, ‖ψ s x‖ ^ 2) +
        (1 / t) * (∫ x : Fin N → E3, (1 / 2 : ℝ) * ∑ i : Fin N, ∑ a : Fin 3,
          ‖fderiv ℝ (ψ s) x (Pi.single i (EuclideanSpace.single a (1 : ℝ)))‖ ^ 2)) := by
      have h1 : 0 ≤ ∫ x : Fin N → E3, ‖ψ s x‖ ^ 2 := integral_nonneg fun x => sq_nonneg _
      have h2 : 0 ≤ ∫ x : Fin N → E3, (1 / 2 : ℝ) * ∑ i : Fin N, ∑ a : Fin 3,
          ‖fderiv ℝ (ψ s) x (Pi.single i (EuclideanSpace.single a (1 : ℝ)))‖ ^ 2 :=
        integral_nonneg fun x => by positivity
      positivity
    by_cases hcf : Integrable (fun x : Fin N → E3 =>
        coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x * ‖ψ s x‖ ^ 2) volume
    · have hdom_int : Integrable (fun x : Fin N → E3 =>
          (Z : ℝ) * ∑ i : Fin N, (1 / ‖x i‖) * ‖ψ s x‖ ^ 2) volume :=
        (integrable_finsetSum _ fun i _ => (hhardy i).1).const_mul (Z : ℝ)
      have hpt_dom : ∀ x : Fin N → E3,
          -(coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x * ‖ψ s x‖ ^ 2) ≤
            (Z : ℝ) * ∑ i : Fin N, (1 / ‖x i‖) * ‖ψ s x‖ ^ 2 := by
        intro x
        have hrep_nonneg : 0 ≤ ∑ i : Fin N, ∑ j : Fin N,
            if i < j then 1 / dist (x i) (x j) else 0 :=
          Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
            split_ifs
            · exact div_nonneg zero_le_one dist_nonneg
            · exact le_rfl
        have hcoul_ge : -(coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x) ≤
            (Z : ℝ) * ∑ i : Fin N, (1 / ‖x i‖) := by
          unfold coulomb
          simp only [Fin.sum_univ_one, dist_zero_right, Finset.sum_neg_distrib]
          rw [Finset.mul_sum]
          simp_rw [mul_one_div]
          linarith
        calc
          -(coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x * ‖ψ s x‖ ^ 2)
              = (-(coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x)) * ‖ψ s x‖ ^ 2 := by ring
          _ ≤ ((Z : ℝ) * ∑ i : Fin N, (1 / ‖x i‖)) * ‖ψ s x‖ ^ 2 :=
                mul_le_mul_of_nonneg_right hcoul_ge (sq_nonneg _)
          _ = (Z : ℝ) * ∑ i : Fin N, (1 / ‖x i‖) * ‖ψ s x‖ ^ 2 := by
                rw [mul_assoc, Finset.sum_mul]
      have hstep1 : -(∫ x : Fin N → E3,
          coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x * ‖ψ s x‖ ^ 2) ≤
          (Z : ℝ) * ∑ i : Fin N, ∫ x : Fin N → E3, (1 / ‖x i‖) * ‖ψ s x‖ ^ 2 := by
        rw [← integral_neg]
        calc
          ∫ x : Fin N → E3, -(coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x * ‖ψ s x‖ ^ 2)
              ≤ ∫ x : Fin N → E3, (Z : ℝ) * ∑ i : Fin N, (1 / ‖x i‖) * ‖ψ s x‖ ^ 2 :=
                integral_mono hcf.neg hdom_int hpt_dom
          _ = (Z : ℝ) * ∑ i : Fin N, ∫ x : Fin N → E3, (1 / ‖x i‖) * ‖ψ s x‖ ^ 2 := by
                rw [integral_const_mul, integral_finsetSum _ fun i _ => (hhardy i).1]
      have hstep3 : ∑ i : Fin N, ∫ x : Fin N → E3, (1 / ‖x i‖) * ‖ψ s x‖ ^ 2 ≤
          (t / 2) * (N : ℝ) * (∫ x : Fin N → E3, ‖ψ s x‖ ^ 2) +
            (1 / t) * (∫ x : Fin N → E3, (1 / 2 : ℝ) * ∑ i : Fin N, ∑ a : Fin 3,
              ‖fderiv ℝ (ψ s) x (Pi.single i (EuclideanSpace.single a (1 : ℝ)))‖ ^ 2) := by
        calc
          ∑ i : Fin N, ∫ x : Fin N → E3, (1 / ‖x i‖) * ‖ψ s x‖ ^ 2
              ≤ ∑ i : Fin N, ((t / 2) * (∫ x : Fin N → E3, ‖ψ s x‖ ^ 2) +
                  (1 / (2 * t)) * (∫ x : Fin N → E3, ∑ a : Fin 3,
                    ‖fderiv ℝ (ψ s) x (Pi.single i (EuclideanSpace.single a (1 : ℝ)))‖ ^ 2)) :=
                Finset.sum_le_sum fun i _ =>
                  (hhardy i).2.trans (amgm_integral_step (ψ s) (hA.1 s).1 (hA.1 s).2 i ht_pos)
          _ = (t / 2) * (N : ℝ) * (∫ x : Fin N → E3, ‖ψ s x‖ ^ 2) +
                (1 / (2 * t)) * ∑ i : Fin N, (∫ x : Fin N → E3, ∑ a : Fin 3,
                  ‖fderiv ℝ (ψ s) x (Pi.single i (EuclideanSpace.single a (1 : ℝ)))‖ ^ 2) := by
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
                  ← Finset.mul_sum]
                ring
          _ = (t / 2) * (N : ℝ) * (∫ x : Fin N → E3, ‖ψ s x‖ ^ 2) +
                (1 / t) * (∫ x : Fin N → E3, (1 / 2 : ℝ) * ∑ i : Fin N, ∑ a : Fin 3,
                  ‖fderiv ℝ (ψ s) x (Pi.single i (EuclideanSpace.single a (1 : ℝ)))‖ ^ 2) := by
                rw [← integral_finsetSum _ fun i _ => hgrad_i_int i, integral_const_mul]
                ring
      exact hstep1.trans (mul_le_mul_of_nonneg_left hstep3 (Nat.cast_nonneg Z))
    · rw [integral_undef hcf, neg_zero]
      exact hrhs_nonneg
  have hsum : -potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) ψ ≤
      (Z : ℝ) * ((t / 2) * (N : ℝ) * normSq ψ + (1 / t) * kinetic ψ) := by
    unfold potential normSq kinetic
    rw [← Finset.sum_neg_distrib]
    calc
      ∑ s : Fin N → Fin 2, -(∫ x : Fin N → E3,
          coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x * ‖ψ s x‖ ^ 2)
          ≤ ∑ s : Fin N → Fin 2, (Z : ℝ) * ((t / 2) * (N : ℝ) * (∫ x : Fin N → E3, ‖ψ s x‖ ^ 2) +
              (1 / t) * (∫ x : Fin N → E3, (1 / 2 : ℝ) * ∑ i : Fin N, ∑ a : Fin 3,
                ‖fderiv ℝ (ψ s) x (Pi.single i (EuclideanSpace.single a (1 : ℝ)))‖ ^ 2)) :=
            Finset.sum_le_sum fun s _ => hs_bound s
      _ = (Z : ℝ) * ((t / 2) * (N : ℝ) * (∑ s : Fin N → Fin 2, ∫ x : Fin N → E3, ‖ψ s x‖ ^ 2) +
            (1 / t) * (∑ s : Fin N → Fin 2, ∫ x : Fin N → E3, (1 / 2 : ℝ) *
              ∑ i : Fin N, ∑ a : Fin 3,
                ‖fderiv ℝ (ψ s) x (Pi.single i (EuclideanSpace.single a (1 : ℝ)))‖ ^ 2)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hopt : (t / 2) * (N : ℝ) * normSq ψ + (1 / t) * kinetic ψ =
      Real.sqrt (2 * (N : ℝ)) * Real.sqrt (normSq ψ) * Real.sqrt (kinetic ψ) := by
    have hlhs_nonneg : 0 ≤ (t / 2) * (N : ℝ) * normSq ψ + (1 / t) * kinetic ψ := by positivity
    have hrhs_nonneg : 0 ≤ Real.sqrt (2 * (N : ℝ)) * Real.sqrt (normSq ψ) * Real.sqrt (kinetic ψ) := by
      positivity
    apply (sq_eq_sq₀ hlhs_nonneg hrhs_nonneg).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hnorm_pos.le,
      Real.sq_sqrt hkin_pos.le]
    have hinv : (1 / t) ^ 2 = ((N : ℝ) * normSq ψ) / (2 * kinetic ψ) := by
      rw [one_div, inv_pow, ht_sq, inv_div]
    have hcalc : ((t / 2) * (N : ℝ) * normSq ψ + (1 / t) * kinetic ψ) ^ 2 =
        t ^ 2 * ((N : ℝ) * normSq ψ) ^ 2 / 4 + (N : ℝ) * normSq ψ * kinetic ψ +
          (1 / t) ^ 2 * (kinetic ψ) ^ 2 := by
      field_simp [ht_pos.ne']
      ring
    rw [hcalc, ht_sq, hinv]
    field_simp [hN_pos.ne', hnorm_pos.ne', hkin_pos.ne']
    ring
  rw [hopt] at hsum
  linarith

end OMA.P_atoms_bind_at_most_one_extra_electron_R2_H2

theorem OMA.solution : OMA.R_atoms_bind_at_most_one_extra_electron_R2.H2 := by
  intro Z N hZ hN
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro ψ ⟨hA, hnorm⟩
    exact div_pos
      (OMA.P_atoms_bind_at_most_one_extra_electron_R2_H2.kinetic_pos_of_admissible hN hA hnorm)
      (OMA.P_atoms_bind_at_most_one_extra_electron_R2_H2.normSq_pos hnorm)
  · obtain ⟨ψ, hA, hnorm, hneg⟩ :=
      OMA.P_atoms_bind_at_most_one_extra_electron_R2_H2.exists_negative_potential Z N hZ hN
    exact ⟨ψ, ⟨hA, hnorm⟩, hneg⟩
  · refine ⟨(Z : ℝ) * Real.sqrt (2 * (N : ℝ)), ?_⟩
    rintro _ ⟨ψ, ⟨hA, hnorm⟩, rfl⟩
    have hnorm_pos : 0 < normSq ψ :=
      OMA.P_atoms_bind_at_most_one_extra_electron_R2_H2.normSq_pos hnorm
    have hkin_pos : 0 < kinetic ψ :=
      OMA.P_atoms_bind_at_most_one_extra_electron_R2_H2.kinetic_pos_of_admissible hN hA hnorm
    have hT_pos : 0 < kinetic ψ / normSq ψ := div_pos hkin_pos hnorm_pos
    have hroot_pos : 0 < Real.sqrt (kinetic ψ / normSq ψ) := Real.sqrt_pos.mpr hT_pos
    rw [div_le_iff₀ hroot_pos]
    refine max_le (by positivity) ?_
    have hbound := OMA.P_atoms_bind_at_most_one_extra_electron_R2_H2.neg_potential_le
      Z N hZ hN hA hnorm
    have hroot_div : Real.sqrt (kinetic ψ / normSq ψ) =
        Real.sqrt (kinetic ψ) / Real.sqrt (normSq ψ) :=
      Real.sqrt_div hkin_pos.le (normSq ψ)
    rw [hroot_div, ← neg_div, div_le_iff₀ hnorm_pos]
    calc
      -potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) ψ
          ≤ (Z : ℝ) * Real.sqrt (2 * (N : ℝ)) * Real.sqrt (normSq ψ) * Real.sqrt (kinetic ψ) :=
            hbound
      _ = (Z : ℝ) * Real.sqrt (2 * (N : ℝ)) * (Real.sqrt (kinetic ψ) / Real.sqrt (normSq ψ)) *
            normSq ψ := by
            have hsq : Real.sqrt (normSq ψ) * Real.sqrt (normSq ψ) = normSq ψ :=
              Real.mul_self_sqrt hnorm_pos.le
            have hne : Real.sqrt (normSq ψ) ≠ 0 := (Real.sqrt_pos.mpr hnorm_pos).ne'
            field_simp [hne]
            nlinarith [hsq]
