import OMAStatements.S_arxiv_2611_23279_c2
import Mathlib

namespace Kd0Rossler

open Polynomial OMA.S_arxiv_2611_23279_c2

lemma vec3_eq {u v : Fin 3 → ℝ} : u = v ↔ u 0 = v 0 ∧ u 1 = v 1 ∧ u 2 = v 2 := by
  constructor
  · rintro rfl; simp
  · rintro ⟨h0, h1, h2⟩
    funext i
    fin_cases i <;> simp [h0, h1, h2]

lemma sq_s : Real.sqrt ((57/10 : ℝ) ^ 2 - 4 * (1/5) * (1/5)) ^ 2 = (57/10) ^ 2 - 4 * (1/5) * (1/5) :=
  Real.sq_sqrt (by norm_num)

lemma s_pos : 0 < Real.sqrt ((57/10 : ℝ) ^ 2 - 4 * (1/5) * (1/5)) :=
  Real.sqrt_pos.2 (by norm_num)

lemma s_lt : Real.sqrt ((57/10 : ℝ) ^ 2 - 4 * (1/5) * (1/5)) < 57/10 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma zIn_pos : 0 < zIn := by
  unfold zIn; have := s_lt; apply div_pos <;> linarith

lemma zIn_lt : zIn < 1/10 := by
  unfold zIn
  have h := sq_s
  have hp := s_pos
  rw [div_lt_iff₀ (by norm_num)]
  nlinarith

lemma quad_iff (z : ℝ) : 1/5 + z * ((1/5) * z - 57/10) = 0 ↔ z = zIn ∨ z = zOut := by
  have h := sq_s
  have key : 1/5 + z * ((1/5) * z - 57/10) = (1/5) * ((z - zIn) * (z - zOut)) := by
    unfold zIn zOut
    linear_combination (5/4 : ℝ) * h
  rw [key]
  constructor
  · intro h0
    have : (z - zIn) * (z - zOut) = 0 := by linarith
    rcases mul_eq_zero.1 this with h1 | h1
    · left; linarith
    · right; linarith
  · rintro (rfl | rfl) <;> ring

end Kd0Rossler

open Polynomial OMA.S_arxiv_2611_23279_c2 Kd0Rossler in
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_23279_c2.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p
    have hf : field p = 0 ↔ -(p 1 + p 2) = 0 ∧ p 0 + (1/5) * p 1 = 0 ∧
        1/5 + p 2 * (p 0 - 57/10) = 0 := by
      rw [vec3_eq]; simp [field]
    have he : ∀ z, p = eqPt z ↔ p 0 = (1/5) * z ∧ p 1 = -z ∧ p 2 = z := by
      intro z; rw [vec3_eq]; simp [eqPt]
    rw [hf, he, he]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have hy : p 1 = -p 2 := by linarith
      have hx : p 0 = (1/5) * p 2 := by linarith
      rw [hx] at h3
      rcases (quad_iff (p 2)).1 h3 with h | h
      · left; exact ⟨by rw [hx, h], by rw [hy, h], h⟩
      · right; exact ⟨by rw [hx, h], by rw [hy, h], h⟩
    · rintro (⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩)
      · refine ⟨by linarith, by linarith, ?_⟩
        rw [h0, h2]; exact (quad_iff zIn).2 (Or.inl rfl)
      · refine ⟨by linarith, by linarith, ?_⟩
        rw [h0, h2]; exact (quad_iff zOut).2 (Or.inr rfl)
  · intro h
    have h2 := congrFun h 2
    simp [eqPt] at h2
    have hs := s_pos
    unfold zIn zOut at h2
    rw [div_left_inj' (by norm_num)] at h2
    linarith
  · intro p
    apply hasFDerivAt_pi''
    intro i
    fin_cases i
    · have h := ((hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 3) p).add
        (hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 3) p)).neg
      convert h using 1
      · funext x; simp [field]
      · ext v
        simp [jac, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three]
        ring
    · have h := (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 3) p).add
        ((hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 3) p).const_mul (1/5 : ℝ))
      convert h using 1
      · funext x; simp [field]
      · ext v
        simp [jac, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three]
    · have h := (hasFDerivAt_const (1/5 : ℝ) p).add
        ((hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 3) p).mul
          ((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 3) p).sub_const (57/10 : ℝ)))
      convert h using 1
      · funext x; simp [field]
      · ext v
        simp [jac, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three]
  · set z := zIn with hz
    have hz0 := zIn_pos
    have hz1 := zIn_lt
    rw [← hz] at hz0 hz1
    set d : ℝ := (1/5) * z - 57/10 with hd
    let pz : ℝ → ℝ := fun t => t * (t - 1/5) * (t - d) + (t - d) + z * (t - 1/5)
    have hcont : ContinuousOn pz (Set.Icc (-57/10) (-28/5)) := by
      apply Continuous.continuousOn; simp only [pz]; fun_prop
    have hlo : pz (-57/10) < 0 := by simp only [pz, hd]; nlinarith
    have hhi : 0 < pz (-28/5) := by simp only [pz, hd]; nlinarith
    obtain ⟨l, ⟨hl1, hl2⟩, hl⟩ :=
      intermediate_value_Icc (by norm_num) hcont ⟨hlo.le, hhi.le⟩
    simp only [pz] at hl
    set α : ℝ := (1/5 + d - l) / 2 with hα
    set q : ℝ := l ^ 2 - (1/5 + d) * l + (1/5) * d + 1 + z with hq
    have hqa : 0 < q - α ^ 2 := by
      simp only [hq, hα, hd]
      nlinarith [mul_nonneg (show (0:ℝ) ≤ -l - 28/5 by linarith)
        (show (0:ℝ) ≤ -l - 28/5 + z/5 by linarith)]
    refine ⟨l, α, Real.sqrt (q - α ^ 2), by linarith, ?_, Real.sqrt_pos.2 hqa, ?_⟩
    · simp only [hα, hd]; linarith
    · rw [Real.sq_sqrt hqa.le]
      apply Polynomial.funext
      intro r
      simp [Matrix.charpoly, Matrix.det_fin_three, jac, eqPt]
      simp only [hq, hα, hd] at *
      linear_combination hl
