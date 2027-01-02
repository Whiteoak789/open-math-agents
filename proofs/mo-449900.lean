import OMAStatements.S_mo_449900
import Mathlib

namespace OMA.S_mo_449900
noncomputable section
section
open scoped Quaternion
open Real

def axis (a : ℝ) : ℍ := ⟨0,-sin a,cos a,0⟩

def segment (a h : ℝ) : ℍ := (cos h : ℍ) + (sin h) • axis a

def stage : ℕ → ℝ → ℝ → ℍ
  | 0, a, h => segment a h
  | n+1, a, h => stage n a (h/3) * stage n (a+π/3) (h/3) *
      stage n (a-π/3) (h/3) * stage n a (h/3)

theorem axis_c (a : ℝ) : (axis a).re = 0 ∧ (axis a).imI = -sin a ∧ (axis a).imJ = cos a ∧ (axis a).imK = 0 :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem sqsum (q : ℍ) : q.re^2+q.imI^2+q.imJ^2+q.imK^2 = ‖q‖^2 := by
  rw [← Quaternion.normSq_def',Quaternion.normSq_eq_norm_mul_self,sq]

theorem unit_of (q : ℍ) (h : q.re^2+q.imI^2+q.imJ^2+q.imK^2 = 1) : ‖q‖=1 := by
  nlinarith [sqsum q,norm_nonneg q]

theorem axis_norm (a : ℝ) : ‖axis a‖ = 1 := unit_of _ (by simp [axis_c])

theorem segment_unit (a h : ℝ) : ‖segment a h‖=1 := by
  apply unit_of
  simp [segment,axis_c]
  linear_combination sin h^2 * sin_sq_add_cos_sq a + sin_sq_add_cos_sq h

theorem stage_unit (n : ℕ) (a h : ℝ) : ‖stage n a h‖=1 := by
  induction n generalizing a h <;> simp [stage,segment_unit, *]

theorem segment_err (a h : ℝ) (h0 : 0≤h) (h1 : h≤1) : ‖segment a h - 1 - h • axis a‖ ≤ h^2 := by
  rw [show segment a h - 1 - h • axis a = ((cos h - 1 : ℝ) : ℍ) + (sin h-h) • axis a by
    simp [segment,sub_smul]; abel]
  apply (norm_add_le _ _).trans
  rw [Quaternion.norm_coe,norm_smul,axis_norm,mul_one,Real.norm_of_nonpos (sub_nonpos.2 (cos_le_one h)),
    Real.norm_of_nonpos (sub_nonpos.2 (sin_le h0))]
  nlinarith [one_sub_sq_div_two_le_cos (x:=h),sin_ge_sub_cube h0,mul_nonneg (sq_nonneg h) (sub_nonneg.2 h1)]

theorem mul_dist (a b c d : ℍ) (hb : ‖b‖=1) (hc : ‖c‖=1) :
    ‖a*b-c*d‖ ≤ ‖a-c‖ + ‖b-d‖ := by
  rw [show a*b-c*d = (a-c)*b + c*(b-d) by noncomm_ring]
  simpa [hb,hc] using norm_add_le ((a-c)*b) (c*(b-d))
end

section
open scoped Quaternion Topology
open Real Filter

theorem four_err (a h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    ‖stage 1 a h - stage 0 a h‖ ≤ 4*h^2 := by
  let s := h/3
  let F (b : ℝ) := segment b s
  let U (b : ℝ) := s • axis b
  let b := a+π/3
  let c := a-π/3
  have hs : 0 ≤ s := by dsimp [s];positivity
  have hs1 : s ≤ 1 := by dsimp [s];linarith
  have lin (j : ℝ) : ‖U j‖ = s := by simp [U,norm_smul,axis_norm,abs_of_nonneg hs]
  have err (j) : ‖F j-1-U j‖ ≤ s^2 := segment_err j s hs hs1
  have append (P V : ℍ) (j m e : ℝ) (hV : ‖V‖ ≤ m*s) (he : ‖P-1-V‖ ≤ e*s^2) :
      ‖P*F j-1-(V+U j)‖ ≤ (e+1+2*m)*s^2 := by
    have move := norm_add_le (F j-1-U j) (U j)
    rw [sub_add_cancel] at move
    have v := mul_le_mul hV (show ‖F j-1‖ ≤ 2*s by nlinarith [err j,lin j,mul_le_mul_of_nonneg_left hs1 hs])
      (norm_nonneg _) ((norm_nonneg _).trans hV)
    rw [show P*F j-1-(V+U j) = (P-1-V)*F j + (F j-1-U j) + V*(F j-1) by noncomm_ring]
    refine norm_add₃_le.trans ?_
    rw [norm_mul,norm_mul,show ‖F j‖=1 from segment_unit ..,mul_one]
    linarith [err j]
  have e2 := append (F a) (U a) b 1 1 (by simp [lin]) (by simpa using err a)
  have e3 := append _ _ c 2 _ (by linarith [norm_add_le (U a) (U b),lin a,lin b]) e2
  have e4 := append _ _ a 3 _ (by linarith [norm_add₃_le (a := U a) (b := U b) (c := U c),lin a,lin b,lin c]) e3
  rw [show U a+U b+U c+U a = h • axis a by
    ext <;> simp [U,b,c,s,axis_c,sin_add,sin_sub,cos_add,cos_sub] <;> ring] at e4
  have w := norm_sub_le (F a*F b*F c*F a-1-h • axis a) (segment a h-1-h • axis a)
  simp only [sub_sub_sub_cancel_right] at w
  dsimp [s] at e4
  exact w.trans (by linarith [segment_err a h h0 h1,sq_nonneg h])

theorem stage_diff (n : ℕ) (a h : ℝ) (h0 : 0≤h) (h1 : h≤1) :
    ‖stage (n+1) a h - stage n a h‖ ≤ 4*h^2*(4/9:ℝ)^n := by
  induction n generalizing a h with
  | zero => simpa using four_err a h h0 h1
  | succ n ih =>
    let U (b : ℝ) := stage (n+1) b (h/3)
    let V (b : ℝ) := stage n b (h/3)
    let b := a+π/3
    let c := a-π/3
    have delta (j) : ‖U j - V j‖ ≤ 4*(h/3)^2*(4/9:ℝ)^n := ih j (h/3) (by positivity) (by linarith)
    have e2 := mul_dist (U a) (U b) (V a) (V b) (stage_unit ..) (stage_unit ..)
    have e3 := mul_dist (U a*U b) (U c) (V a*V b) (V c) (stage_unit ..) (by simp [V,stage_unit])
    have e4 := mul_dist (U a*U b*U c) (U a) (V a*V b*V c) (V a) (stage_unit ..) (by simp [V,stage_unit])
    refine e4.trans ?_
    rw [pow_succ _ n]
    linarith [delta a,delta b,delta c]
end

section
open scoped Quaternion Topology
open Matrix Real Filter

theorem special (q : ℍ) (hq : ‖q‖=1) : rotation q ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  have h := sqsum q
  rw [hq,one_pow] at h
  rw [mem_specialOrthogonalGroup_iff,mem_orthogonalGroup_iff]
  constructor
  · ext i j
    simp only [Matrix.mul_apply,Fin.sum_univ_three,Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;> simp [rotation] <;> first | linear_combination congr($h^2) | ring
  · rw [det_fin_three]
    simp [rotation]
    linear_combination congr($h^3)

theorem rot_mult (p q : ℍ) : rotation (p*q) = rotation p * rotation q := by
  ext i j
  rw [Matrix.mul_apply,Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [rotation] <;> ring

theorem cont_rot : Continuous rotation := by
  have := Quaternion.continuous_re
  have := Quaternion.continuous_imI
  have := Quaternion.continuous_imJ
  have := Quaternion.continuous_imK
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> dsimp [rotation] <;> fun_prop
end

section
open scoped Quaternion Topology
open Real Filter

def mirror (q : ℍ) : ℍ := ⟨q.re,-q.imI,q.imJ,q.imK⟩

theorem mirror_c (q : ℍ) : (mirror q).re = q.re ∧ (mirror q).imI = -q.imI ∧ (mirror q).imJ = q.imJ ∧ (mirror q).imK = q.imK :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem mirror_stage (n : ℕ) (a h : ℝ) : mirror (stage n a h) = stage n (-a) h := by
  have mirror_mul (p q : ℍ) : mirror (p*q) = mirror q * mirror p := by
    ext <;> simp [mirror_c] <;> ring
  induction n generalizing a h with
  | zero => ext <;> simp [mirror_c,stage,segment,axis_c]
  | succ n ih =>
    simp only [stage,mirror_mul,ih,mul_assoc]
    ring_nf

theorem zero_x (n : ℕ) (h : ℝ) : (stage n 0 h).imI = 0 := by
  have e := congr(($(mirror_stage n 0 h)).imI)
  simp [mirror_c] at e
  linarith

theorem represents (n : ℕ) (a h : ℝ) : rotation (stage n a h) = rolling n a (2*h) := by
  induction n generalizing a h with
  | zero =>
    have := sin_sq_add_cos_sq a
    have := sin_sq_add_cos_sq h
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [stage,rolling,segment,axis_c,rotation,turn,forward,sin_two_mul,cos_two_mul',Matrix.mul_apply,Fin.sum_univ_three] <;> grind
  | succ n ih => simp only [stage,rolling,rot_mult,ih,← mul_div_assoc]
end

section
open scoped Quaternion Topology
open Matrix Real Filter

def component (q : ℍ) : Fin 3 → ℝ := ![q.imI,q.imJ,q.imK]

def basis (j : Fin 3) : ℍ := ⟨0,![1,0,0] j,![0,1,0] j,![0,0,1] j⟩

theorem basis_c (j : Fin 3) : (basis j).re = 0 ∧ (basis j).imI = ![1,0,0] j ∧ (basis j).imJ = ![0,1,0] j ∧ (basis j).imK = ![0,0,1] j :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem matrix_error (q p : ℍ) (hq : ‖q‖=1) (hp : ‖p‖=1) (i j : Fin 3) :
    |rotation q i j - rotation p i j| ≤ 2*‖q-p‖ := by
  have action (q : ℍ) : rotation q i j = component (q*basis j*star q) i := by
    fin_cases i <;> fin_cases j <;> simp [component,basis_c,rotation] <;> ring
  have unit : ‖basis j‖=1 := unit_of _ (by fin_cases j <;> simp [basis_c])
  have h := mul_dist (q*basis j) (star q) (p*basis j) (star p)
    (by rw [norm_star,hq]) (by rw [norm_mul,hp,unit,mul_one])
  rw [← sub_mul,norm_mul,unit,mul_one,← star_sub,norm_star] at h
  have le (x : ℍ) : |component x i| ≤ ‖x‖ := by
    refine abs_le_of_sq_le_sq ?_ (norm_nonneg x)
    rw [← sqsum]
    fin_cases i <;> simp [component] <;> nlinarith [sq_nonneg x.re,sq_nonneg x.imI,sq_nonneg x.imJ,sq_nonneg x.imK]
  have e (A B : ℍ) : component (A-B) i = component A i - component B i := by
    fin_cases i <;> rfl
  rw [action,action,← e]
  exact (le _).trans (by linarith)
end

end
end OMA.S_mo_449900

open OMA.S_mo_449900 in
theorem OMA.solution : type_of% @OMA.S_mo_449900.main := by
  have h (n) : dist (stage n 0 (1/2)) (stage (n+1) 0 (1/2)) ≤ 1*(4/9:ℝ)^n := by
    rw [dist_eq_norm']
    exact (stage_diff n 0 (1/2) (by norm_num) (by norm_num)).trans_eq (by ring)
  obtain ⟨q,hq⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ (by norm_num) h)
  have hu : ‖q‖=1 := tendsto_nhds_unique hq.norm (by simp [stage_unit])
  have eq (n) := represents n 0 (1/2)
  norm_num at eq
  refine ⟨q,hu,?_,special q hu,?_,fun n i j => ?_⟩
  · exact tendsto_nhds_unique ((Quaternion.continuous_imI.tendsto q).comp hq) (by simp [Function.comp_def,zero_x])
  · simp_rw [← eq]
    exact (cont_rot.tendsto q).comp hq
  · have e := dist_le_of_le_geometric_of_tendsto (4/9:ℝ) 1 (by norm_num) h hq n
    rw [dist_eq_norm] at e
    ring_nf at e
    rw [← eq]
    linarith [matrix_error (stage n 0 (1/2)) q (stage_unit ..) hu i j]
