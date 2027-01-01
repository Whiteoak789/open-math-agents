import OMAStatements.S_arxiv_2606_07875_c2
import Mathlib

open Real intervalIntegral

namespace L07875

open Matrix

lemma I_cos (k : ℕ) (hk : k ≠ 0) : ∫ φ in (0:ℝ)..2*π, cos (k * φ) = 0 := by
  have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast hk
  rw [intervalIntegral.integral_comp_mul_left (fun x => cos x) hk', integral_cos]
  have : (k:ℝ) * (2*π) = ((2*k : ℕ) : ℝ) * π := by push_cast; ring
  rw [this, Real.sin_nat_mul_pi]; simp

lemma I_sin (k : ℕ) (hk : k ≠ 0) : ∫ φ in (0:ℝ)..2*π, sin (k * φ) = 0 := by
  have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast hk
  rw [intervalIntegral.integral_comp_mul_left (fun x => sin x) hk', integral_sin]
  rw [Real.cos_nat_mul_two_pi]; simp

lemma trigL (c0 c1 s1 c2 s2 c3 s3 c4 s4 : ℝ) :
    (2*π)⁻¹ * ∫ φ in (0:ℝ)..2*π, (c0 + c1 * cos φ + s1 * sin φ + c2 * cos (2*φ) + s2 * sin (2*φ)
      + c3 * cos (3*φ) + s3 * sin (3*φ) + c4 * cos (4*φ) + s4 * sin (4*φ)) = c0 := by
  have h1 := I_cos 1 one_ne_zero
  have h1' := I_sin 1 one_ne_zero
  have h2 := I_cos 2 two_ne_zero
  have h2' := I_sin 2 two_ne_zero
  have h3 := I_cos 3 (by norm_num)
  have h3' := I_sin 3 (by norm_num)
  have h4 := I_cos 4 (by norm_num)
  have h4' := I_sin 4 (by norm_num)
  push_cast at h1 h1' h2 h2' h3 h3' h4 h4'
  simp only [one_mul] at h1 h1'
  have ic : ∀ c : ℝ, ∀ k : ℝ, IntervalIntegrable (fun φ => c * cos (k*φ)) MeasureTheory.volume 0 (2*π) :=
    fun c k => (by fun_prop : Continuous fun φ => c * cos (k*φ)).intervalIntegrable _ _
  have is : ∀ c : ℝ, ∀ k : ℝ, IntervalIntegrable (fun φ => c * sin (k*φ)) MeasureTheory.volume 0 (2*π) :=
    fun c k => (by fun_prop : Continuous fun φ => c * sin (k*φ)).intervalIntegrable _ _
  have icc : ∀ f : ℝ → ℝ, Continuous f → IntervalIntegrable f MeasureTheory.volume 0 (2*π) :=
    fun f hf => hf.intervalIntegrable _ _
  rw [integral_add (icc _ (by fun_prop)) (is s4 4), integral_add (icc _ (by fun_prop)) (ic c4 4),
    integral_add (icc _ (by fun_prop)) (is s3 3), integral_add (icc _ (by fun_prop)) (ic c3 3),
    integral_add (icc _ (by fun_prop)) (is s2 2), integral_add (icc _ (by fun_prop)) (ic c2 2),
    integral_add (icc _ (by fun_prop)) (icc _ (by fun_prop)),
    integral_add (icc _ (by fun_prop)) (icc _ (by fun_prop))]
  simp only [integral_const_mul, h1, h1', h2, h2', h3, h3', h4, h4', integral_const]
  have : π ≠ 0 := pi_ne_zero
  field_simp
  simp

/-- The rotated field written out: `(a cos φ, a sin φ, a (A cos 2φ + B sin 2φ))`. -/
noncomputable def v (a A B φ : ℝ) : Fin 3 → ℝ :=
  ![a * cos φ, a * sin φ, a * (A * cos (2*φ) + B * sin (2*φ))]

lemma trig_rw (φ : ℝ) : cos (2*φ) = 2 * cos φ ^ 2 - 1 ∧ sin (2*φ) = 2 * sin φ * cos φ ∧
    cos (3*φ) = 4 * cos φ ^ 3 - 3 * cos φ ∧ sin (3*φ) = 3 * sin φ - 4 * sin φ ^ 3 ∧
    cos (4*φ) = 2 * (2 * cos φ ^ 2 - 1) ^ 2 - 1 ∧
    sin (4*φ) = 2 * (2 * sin φ * cos φ) * (2 * cos φ ^ 2 - 1) := by
  refine ⟨cos_two_mul φ, sin_two_mul φ, cos_three_mul φ, sin_three_mul φ, ?_, ?_⟩
  · rw [show 4*φ = 2*(2*φ) by ring, cos_two_mul, cos_two_mul]
  · rw [show 4*φ = 2*(2*φ) by ring, sin_two_mul, sin_two_mul, cos_two_mul]

lemma entry (f : ℝ → ℝ) (c0 c1 s1 c2 s2 c3 s3 c4 s4 : ℝ)
    (hf : ∀ φ, f φ = c0 + c1 * cos φ + s1 * sin φ + c2 * cos (2*φ) + s2 * sin (2*φ)
      + c3 * cos (3*φ) + s3 * sin (3*φ) + c4 * cos (4*φ) + s4 * sin (4*φ)) :
    (2*π)⁻¹ * ∫ φ in (0:ℝ)..2*π, f φ = c0 := by
  rw [show f = _ from funext hf]; exact trigL _ _ _ _ _ _ _ _ _

lemma avg_v (a A B : ℝ) (i : Fin 3) : (2*π)⁻¹ * ∫ φ in (0:ℝ)..2*π, v a A B φ i = 0 := by
  fin_cases i
  · exact entry _ 0 a 0 0 0 0 0 0 0 (fun φ => by simp [v])
  · exact entry _ 0 0 a 0 0 0 0 0 0 (fun φ => by simp [v])
  · exact entry _ 0 0 0 (a*A) (a*B) 0 0 0 0 (fun φ => by simp [v]; ring)

lemma stress_v (a A B : ℝ) (hAB : A ^ 2 + B ^ 2 = 1) (i j : Fin 3) :
    (2*π)⁻¹ * ∫ φ in (0:ℝ)..2*π, v a A B φ i * v a A B φ j = if i = j then a ^ 2 / 2 else 0 := by
  fin_cases i <;> fin_cases j
  · refine entry _ (a^2/2) 0 0 (a^2/2) 0 0 0 0 0 (fun φ => ?_)
    obtain ⟨e2, e2', e3, e3', e4, e4'⟩ := trig_rw φ
    simp only [v, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; rw [e2]; ring
  · refine entry _ 0 0 0 0 (a^2/2) 0 0 0 0 (fun φ => ?_)
    obtain ⟨e2, e2', e3, e3', e4, e4'⟩ := trig_rw φ
    simp only [v, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; rw [e2']; ring
  · refine entry _ 0 (a^2*A/2) (a^2*B/2) 0 0 (a^2*A/2) (a^2*B/2) 0 0 (fun φ => ?_)
    obtain ⟨e2, e2', e3, e3', e4, e4'⟩ := trig_rw φ
    simp only [v, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; rw [e2, e2', e3, e3']
    linear_combination (2*B*sin φ*a^2) * sin_sq_add_cos_sq φ
  · refine entry _ 0 0 0 0 (a^2/2) 0 0 0 0 (fun φ => ?_)
    obtain ⟨e2, e2', e3, e3', e4, e4'⟩ := trig_rw φ
    simp only [v, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; rw [e2']; ring
  · refine entry _ (a^2/2) 0 0 (-(a^2/2)) 0 0 0 0 0 (fun φ => ?_)
    obtain ⟨e2, e2', e3, e3', e4, e4'⟩ := trig_rw φ
    simp only [v, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; rw [e2]; linear_combination (a^2) * sin_sq_add_cos_sq φ
  · refine entry _ 0 (a^2*B/2) (-(a^2*A/2)) 0 0 (-(a^2*B/2)) (a^2*A/2) 0 0 (fun φ => ?_)
    obtain ⟨e2, e2', e3, e3', e4, e4'⟩ := trig_rw φ
    simp only [v, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; rw [e2, e2', e3, e3']
    linear_combination (2*a^2*(A*sin φ + B*cos φ)) * sin_sq_add_cos_sq φ
  · refine entry _ 0 (a^2*A/2) (a^2*B/2) 0 0 (a^2*A/2) (a^2*B/2) 0 0 (fun φ => ?_)
    obtain ⟨e2, e2', e3, e3', e4, e4'⟩ := trig_rw φ
    simp only [v, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; rw [e2, e2', e3, e3']
    linear_combination (2*B*sin φ*a^2) * sin_sq_add_cos_sq φ
  · refine entry _ 0 (a^2*B/2) (-(a^2*A/2)) 0 0 (-(a^2*B/2)) (a^2*A/2) 0 0 (fun φ => ?_)
    obtain ⟨e2, e2', e3, e3', e4, e4'⟩ := trig_rw φ
    simp only [v, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; rw [e2, e2', e3, e3']
    linear_combination (2*a^2*(A*sin φ + B*cos φ)) * sin_sq_add_cos_sq φ
  · refine entry _ (a^2/2) 0 0 0 0 0 0 (a^2*(A^2-B^2)/2) (a^2*A*B) (fun φ => ?_)
    obtain ⟨e2, e2', e3, e3', e4, e4'⟩ := trig_rw φ
    simp only [v, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; rw [e2, e2', e4, e4']
    linear_combination (4*B^2*cos φ^2*a^2) * sin_sq_add_cos_sq φ + a^2/2 * hAB



open OMA.S_arxiv_2606_07875_c2

lemma rad_pos (p : Fin 3 → ℝ) (hp : p 0 ≠ 0 ∨ p 1 ≠ 0) : 0 < rad p := by
  unfold rad; apply Real.sqrt_pos.mpr
  rcases hp with h | h
  · have := sq_pos_of_ne_zero h; positivity
  · have := sq_pos_of_ne_zero h; positivity

lemma rad_sq (p : Fin 3 → ℝ) : rad p ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  unfold rad; rw [Real.sq_sqrt (by positivity)]

lemma cs_one (p : Fin 3 → ℝ) (hp : p 0 ≠ 0 ∨ p 1 ≠ 0) : cosθ p ^ 2 + sinθ p ^ 2 = 1 := by
  have h := rad_pos p hp
  unfold cosθ sinθ; rw [div_pow, div_pow, ← add_div, ← rad_sq]; field_simp

lemma w_apply (a : ℝ) (p : Fin 3 → ℝ) :
    w a p = ![a * (cosθ p ^ 2 + sinθ p ^ 2), 0, a * (cosθ p ^ 2 - sinθ p ^ 2)] := by
  funext i; fin_cases i <;> simp [w, eR, eTh, eZ] <;> ring

lemma rotm_apply (φ : ℝ) (p : Fin 3 → ℝ) :
    rot (-φ) *ᵥ p = ![cos φ * p 0 + sin φ * p 1, -(sin φ * p 0) + cos φ * p 1, p 2] := by
  funext i; fin_cases i <;> simp [rot, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

lemma key (a : ℝ) (p : Fin 3 → ℝ) (hp : p 0 ≠ 0 ∨ p 1 ≠ 0) (φ : ℝ) :
    rotate φ (w a) p = v a (cosθ p ^ 2 - sinθ p ^ 2) (2 * cosθ p * sinθ p) φ := by
  set q := rot (-φ) *ᵥ p with hq
  have hq0 : q 0 = cos φ * p 0 + sin φ * p 1 := by rw [hq, rotm_apply]; rfl
  have hq1 : q 1 = -(sin φ * p 0) + cos φ * p 1 := by rw [hq, rotm_apply]; rfl
  have hrq : rad q = rad p := by
    unfold rad; congr 1; rw [hq0, hq1]
    linear_combination (p 0 ^ 2 + p 1 ^ 2) * sin_sq_add_cos_sq φ
  have hqp : q 0 ≠ 0 ∨ q 1 ≠ 0 := by
    by_contra h; push_neg at h
    have h2 := rad_pos p hp
    have : rad q = 0 := by unfold rad; rw [h.1, h.2]; simp
    linarith
  have hc : cosθ q = cos φ * cosθ p + sin φ * sinθ p := by
    unfold cosθ sinθ; rw [hrq, hq0]; ring
  have hs : sinθ q = -(sin φ * cosθ p) + cos φ * sinθ p := by
    unfold cosθ sinθ; rw [hrq, hq1]; ring
  have h1 := cs_one q hqp
  have h1p := cs_one p hp
  unfold rotate
  rw [← hq, w_apply, h1]
  funext i
  obtain ⟨e2, e2', -, -, -, -⟩ := trig_rw φ
  fin_cases i
  · simp [rot, Matrix.mulVec, dotProduct, Fin.sum_univ_three, v]; ring
  · simp [rot, Matrix.mulVec, dotProduct, Fin.sum_univ_three, v]; ring
  · simp only [rot, Matrix.mulVec, dotProduct, Fin.sum_univ_three, v, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Matrix.of_apply]
    rw [hc, hs, e2, e2']
    linear_combination (-(a * (cosθ p ^ 2 - sinθ p ^ 2))) * sin_sq_add_cos_sq φ

end L07875

open OMA.S_arxiv_2606_07875_c2 L07875 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2606_07875_c2.main := by
  intro a ha p hp
  have h1p := cs_one p hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold divergence
    rw [Fin.sum_univ_three]
    have d1 : (fun t => w a (Function.update p 1 t) 1) = fun _ => 0 := by
      funext t; rw [w_apply]; rfl
    have d2 : (fun t => w a (Function.update p 2 t) 2) = fun _ => a * (cosθ p ^ 2 - sinθ p ^ 2) := by
      funext t; rw [w_apply]
      simp [cosθ, sinθ, rad, Function.update]
    have d0 : (fun t => w a (Function.update p 0 t) 0) =ᶠ[nhds (p 0)] fun _ => a := by
      have hopen : ∀ᶠ t in nhds (p 0), (Function.update p 0 t) 0 ≠ 0 ∨ (Function.update p 0 t) 1 ≠ 0 := by
        rcases hp with h | h
        · filter_upwards [(continuous_id.tendsto (p 0)).eventually_ne h] with t ht
          left; simpa using ht
        · exact Filter.Eventually.of_forall fun t => Or.inr (by simpa using h)
      filter_upwards [hopen] with t ht
      rw [w_apply, cs_one _ ht]; simp
    rw [d1, d2, d0.deriv_eq]; simp
  · rw [w_apply, h1p]; intro h
    have := congrFun h 0; simp at this; exact ha this
  · funext i
    unfold rotAvg
    simp only [key a p hp]
    simpa using avg_v a _ _ i
  · have hAB : (cosθ p ^ 2 - sinθ p ^ 2) ^ 2 + (2 * cosθ p * sinθ p) ^ 2 = 1 := by
      linear_combination (cosθ p ^ 2 + sinθ p ^ 2 + 1) * h1p
    funext i j
    unfold stressAvg
    simp only [key a p hp]
    rw [stress_v a _ _ hAB i j]
    simp [Matrix.one_apply]
