import OMAStatements.S_mo_512942
import Mathlib

open Matrix OMA.S_mo_512942
open scoped ComplexOrder MatrixOrder Kronecker

theorem OMA.solution : type_of% @OMA.S_mo_512942.main := by
  have abs_bound (m M p q a : ℝ) (hmM : m < M) (hp : 0 < p) (hmp : m ≤ p) (hpM : p ≤ M)
      (h : Admissible m M p q a) : |a / p - q| ≤ fixedBias m M p := by
    obtain ⟨_, _, ha₀, ha₁, hb₀, hb₁⟩ := h
    have hM : 0 < M - m := sub_pos.mpr hmM
    have h1 : (a - p * q) * (M - m) ≤ (M - p) * (p - m) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hmp) (sub_nonneg.mpr ha₁),
        mul_nonneg (sub_nonneg.mpr hpM) (sub_nonneg.mpr hb₀)]
    have h2 : (p * q - a) * (M - m) ≤ (M - p) * (p - m) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hmp) (sub_nonneg.mpr hb₁),
        mul_nonneg (sub_nonneg.mpr hpM) (sub_nonneg.mpr ha₀)]
    have heq : (a / p - q) * (p * (M - m)) = (a - p * q) * (M - m) := by field_simp [hp.ne']
    rw [abs_le, fixedBias]
    exact ⟨by rw [← neg_div, div_le_iff₀ (mul_pos hp hM)]; linarith,
      by rw [le_div_iff₀ (mul_pos hp hM)]; linarith⟩
  have fixed_att (m M p : ℝ) (hmM : m < M) (hp : 0 < p) (hmp : m ≤ p) (hpM : p ≤ M) :
      ∃ q a, Admissible m M p q a ∧ |a / p - q| = fixedBias m M p := by
    let q := (p - m) / (M - m)
    have hM : 0 < M - m := sub_pos.mpr hmM
    have hq₀ : 0 ≤ q := div_nonneg (sub_nonneg.mpr hmp) hM.le
    have hq₁ : q ≤ 1 := (div_le_one hM).mpr (sub_le_sub_right hpM m)
    have hb : p - M * q = m * (1 - q) := by dsimp [q]; field_simp [hM.ne']; ring
    refine ⟨q, M * q, ⟨hq₀, hq₁, mul_le_mul_of_nonneg_right hmM.le hq₀, le_rfl,
      hb.ge, hb ▸ mul_le_mul_of_nonneg_right hmM.le (sub_nonneg.mpr hq₁)⟩, ?_⟩
    rw [show M * q / p - q = fixedBias m M p by dsimp [q, fixedBias]; field_simp [hp.ne', hM.ne'],
      abs_of_nonneg (by unfold fixedBias; positivity)]
  refine ⟨fun m M p _ hmM hp hmp hpM => ⟨fun q a => abs_bound m M p q a hmM hp hmp hpM, fixed_att m M p hmM hp hmp hpM⟩,
    fun l u hl hu => ?_, fun n k ρ E T m M hρ htr hm hM hT hTc => ?_, fun m M q hm hmM hM hq hq₁ => ?_⟩
  · have hsq : l ^ 2 < u ^ 2 := by nlinarith
    have hgap (p : ℝ) (hp : 0 < p) :
        (u - l) / (u + l) - fixedBias (l ^ 2) (u ^ 2) p = (p - l * u) ^ 2 / (p * (u ^ 2 - l ^ 2)) := by
      have h1 : 0 < u ^ 2 - l ^ 2 := by nlinarith
      have h2 : 0 < u + l := by linarith
      unfold fixedBias; field_simp [hp.ne', h1.ne', h2.ne']; ring
    refine ⟨fun p q a h => ?_, ?_⟩
    · have ⟨_, _, h1, h2, h3, h4⟩ := h
      have hmp : l ^ 2 ≤ p := by nlinarith only [add_le_add h1 h3]
      have hpM : p ≤ u ^ 2 := by nlinarith only [add_le_add h2 h4]
      have hp : 0 < p := (sq_pos_of_pos hl).trans_le hmp
      have : 0 ≤ (p - l * u) ^ 2 / (p * (u ^ 2 - l ^ 2)) := by
        exact div_nonneg (sq_nonneg _) (mul_nonneg hp.le (sub_nonneg.mpr hsq.le))
      linarith [abs_bound _ _ _ _ _ hsq hp hmp hpM h, hgap p hp]
    · have hp : 0 < l * u := mul_pos hl (hl.trans hu)
      obtain ⟨q, a, hqa, he⟩ := fixed_att _ _ _ hsq hp (by nlinarith) (by nlinarith)
      refine ⟨q, a, hqa, ?_⟩
      have := hgap (l * u) hp; simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div] at this
      linarith
  · have hnn (X : Matrix (Fin n × Fin k) (Fin n × Fin k) ℂ) (hX : X.PosSemidef) : 0 ≤ expectation ρ X := by
      obtain ⟨G, hG⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX.nonneg
      have he : (X * ρ).trace = (G * ρ * Gᴴ).trace := by
        rw [hG, star_eq_conjTranspose, Matrix.mul_assoc, Matrix.trace_mul_comm]
      rw [expectation, he]
      exact (RCLike.nonneg_iff.mp (hρ.mul_mul_conjTranspose_same G).trace_nonneg).1
    have hsub (X Y : Matrix (Fin n × Fin k) (Fin n × Fin k) ℂ) :
        expectation ρ (X - Y) = expectation ρ X - expectation ρ Y := by
      simp [expectation, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
    have hsmul (X : Matrix (Fin n × Fin k) (Fin n × Fin k) ℂ) (r : ℝ) :
        expectation ρ (r • X) = r * expectation ρ X := by
      simp [expectation, smul_mul_assoc, Matrix.trace_smul]
    have hkl (A B : Matrix (Fin n) (Fin n) ℂ) (F : Matrix (Fin k) (Fin k) ℂ) :
        (A - B) ⊗ₖ F = A ⊗ₖ F - B ⊗ₖ F := by ext ⟨i, j⟩ ⟨ι, κ⟩; simp [sub_mul]
    have hkr (A : Matrix (Fin n) (Fin n) ℂ) (F G : Matrix (Fin k) (Fin k) ℂ) :
        A ⊗ₖ (F - G) = A ⊗ₖ F - A ⊗ₖ G := by ext ⟨i, j⟩ ⟨ι, κ⟩; simp [mul_sub]
    let I : Matrix (Fin n) (Fin n) ℂ := 1
    let J : Matrix (Fin k) (Fin k) ℂ := 1
    have hcmp (F : Matrix (Fin k) (Fin k) ℂ) (hF : F.PosSemidef) :
        m * expectation ρ (I ⊗ₖ F) ≤ expectation ρ (E ⊗ₖ F) ∧
        expectation ρ (E ⊗ₖ F) ≤ M * expectation ρ (I ⊗ₖ F) := by
      have hlo := hnn _ (hm.kronecker hF)
      have hhi := hnn _ (hM.kronecker hF)
      rw [hkl, smul_kronecker, hsub, hsmul] at hlo hhi
      exact ⟨sub_nonneg.mp hlo, sub_nonneg.mp hhi⟩
    have hq' : expectation ρ (I ⊗ₖ (J - T)) = 1 - expectation ρ (I ⊗ₖ T) := by
      rw [hkr, hsub]; simp [I, J, expectation, htr]
    have ha' : expectation ρ (E ⊗ₖ (J - T)) = expectation ρ (E ⊗ₖ J) - expectation ρ (E ⊗ₖ T) := by
      rw [hkr, hsub]
    have hc := hcmp (J - T) hTc; rw [hq', ha'] at hc
    have hq1 := hnn _ (Matrix.PosSemidef.one.kronecker hTc); rw [hq'] at hq1
    exact ⟨hnn _ (Matrix.PosSemidef.one.kronecker hT), sub_nonneg.mp hq1,
      (hcmp T hT).1, (hcmp T hT).2, hc.1, hc.2⟩
  · let r : Fin 2 × Fin 2 → ℂ := fun (i, j) =>
      if i = 0 ∧ j = 0 then ((1 - q : ℝ) : ℂ) else if i = 1 ∧ j = 1 then (q : ℂ) else 0
    let e : Fin 2 → ℂ := fun i => if i = 0 then (m : ℂ) else (M : ℂ)
    let t : Fin 2 → ℂ := fun i => if i = 0 then 0 else 1
    refine ⟨diagonal r, diagonal e, diagonal t,
      PosSemidef.diagonal fun ⟨a, b⟩ => by fin_cases a <;> fin_cases b <;> simp [r, Complex.le_def, hq, hq₁],
      by simp [r, Fintype.sum_prod_type, Fin.sum_univ_two],
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try (
      simp only [← diagonal_one, ← diagonal_smul, diagonal_sub, posSemidef_diagonal_iff]
      intro a; fin_cases a <;> simp [e, t, Complex.le_def, hm, hmM, hM, hm.trans hmM, hmM.trans hM])
    all_goals simp [← diagonal_one, diagonal_kronecker_diagonal, expectation, trace_diagonal,
      Fintype.sum_prod_type, Fin.sum_univ_two, r, e, t, Complex.mul_re, add_comm]
