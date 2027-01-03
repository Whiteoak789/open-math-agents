import OMAStatements.S_arxiv_2303_04446_c2

open OMA.S_arxiv_2303_04446_c2
open Polynomial

namespace OMA.P_arxiv_2303_04446_c2

def counter : System 1 where
  A := fun _ _ => 1
  B := fun _ => 0
  C := fun _ => 1
  ν := 1
  lam := -3
  θi := 1
  θo := 0
  ν_pos := by norm_num
  θi_pos := by norm_num
  θo_mem := by norm_num

theorem growing : Unstable counter := by
  let f : ℝ → ℝ := fun t => Real.exp (4 - 2*t)
  let g : ℝ → ℝ := fun t => Real.exp (2*t)
  let z : ℝ → ℂ := fun t => ((f t - g t : ℝ) : ℂ)
  have hf (t : ℝ) : HasDerivAt f (-2 * f t) t := by
    have h := (hasDerivAt_const t (4 : ℝ)).sub ((hasDerivAt_id t).const_mul 2)
    convert h.exp using 1 <;> simp [f, id] <;> ring
  have hg (t : ℝ) : HasDerivAt g (2 * g t) t := by
    convert ((hasDerivAt_id t).const_mul (2 : ℝ)).exp using 1 <;>
      simp [g, id] <;> ring
  have hd : deriv z = fun t => ((-2 * f t - 2 * g t : ℝ) : ℂ) := by
    funext t
    exact ((hf t).sub (hg t)).ofReal_comp.deriv
  have hdd (t : ℝ) : deriv (deriv z) t = 4 * z t := by
    rw [hd]
    have h : deriv (fun y => ((-2 * f y - 2 * g y : ℝ) : ℂ)) t =
        ((-2 * (-2 * f t) - 2 * (2 * g t) : ℝ) : ℂ) := by
      simpa only [Pi.sub_apply] using
        (((hf t).const_mul (-2 : ℝ)).sub ((hg t).const_mul (2 : ℝ))).ofReal_comp.deriv
    rw [h]
    simp only [z, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_ofNat]
    ring
  refine ⟨1, fun _ => z 0, z, by norm_num, ?_, Or.inl ?_, ?_, ?_, ?_, ?_⟩
  · change ContDiff ℝ 2 (Complex.ofRealCLM ∘ fun t => f t - g t)
    apply Complex.ofRealCLM.contDiff.comp
    dsimp [f, g]
    fun_prop
  · intro he
    have h : z 0 = 0 := congrFun he 0
    have hp : 1 < Real.exp 4 := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (by norm_num)
    have hr : f 0 - g 0 = 0 := Complex.ofReal_eq_zero.mp h
    norm_num [f, g] at hr
    linarith
  · simp [counter, Fin.sum_univ_one]
  · norm_num [counter, z, f, g]
  · intro i
    simp [counter, Fin.sum_univ_one]
  · intro t _
    rw [hdd]
    norm_num [counter]
    ring

noncomputable def weight (p : ℝ[X]) (k : ℕ) : ℝ :=
  (k.factorial : ℝ) * p.coeff k

noncomputable def gap {n : ℕ} (v : States 1 n) : ℝ :=
  v.1 0 - (v.2 : ℝ[X]).coeff 0

noncomputable def form (n : ℕ) : LinearMap.BilinForm ℝ (States 1 n) :=
  LinearMap.mk₂ ℝ
    (fun u v => gap u * gap v +
      ∑ k ∈ Finset.range n, weight u.2 k * weight v.2 k)
    (by
      intros
      simp only [gap, weight, Prod.fst_add, Prod.snd_add, Pi.add_apply,
        Submodule.coe_add, coeff_add, mul_add, add_mul, Finset.sum_add_distrib]
      ring)
    (by
      intros
      simp only [gap, weight, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
        Submodule.coe_smul, coeff_smul, smul_eq_mul, mul_sub, mul_add,
        Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm] <;> ring)
    (by
      intros
      simp only [gap, weight, Prod.fst_add, Prod.snd_add, Pi.add_apply,
        Submodule.coe_add, coeff_add, mul_add, add_mul, Finset.sum_add_distrib]
      ring)
    (by
      intros
      simp only [gap, weight, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
        Submodule.coe_smul, coeff_smul, smul_eq_mul, mul_sub, mul_add,
        Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm] <;> ring)

theorem weight_gen {n : ℕ} (v : States 1 n) (k : ℕ) :
    weight (generator counter n v).2 k = weight v.2 (k+2) - 3 * weight v.2 k := by
  change weight ((1 : ℝ) • derivative (derivative (v.2 : ℝ[X])) +
    (-3 : ℝ) • (v.2 : ℝ[X])) k = _
  simp only [weight, one_smul, coeff_add, coeff_smul, smul_eq_mul, coeff_derivative]
  rw [show k + 2 = (k + 1) + 1 by rfl, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  ring

theorem wt_zero {n k : ℕ} (p : degreeLT ℝ n) (h : n ≤ k) : weight p k = 0 := by
  rw [weight, coeff_eq_zero_of_degree_lt ((mem_degreeLT.mp p.property).trans_le (by exact_mod_cast h)), mul_zero]

theorem positiveOr {n : ℕ} (v : States 1 n) (hv : v ≠ 0) :
    gap v ≠ 0 ∨ 0 < ∑ k ∈ Finset.range n, weight v.2 k * weight v.2 k := by
  by_contra! h
  have hz (k : ℕ) : weight v.2 k = 0 := by
    by_cases hk : k < n
    · have hs := Finset.single_le_sum
        (f := fun j => weight v.2 j * weight v.2 j)
        (fun j _ => mul_self_nonneg _) (Finset.mem_range.mpr hk)
      nlinarith [h.2]
    · exact wt_zero v.2 (by omega)
  have hp : v.2 = 0 := by
    apply Subtype.ext
    ext k
    have hk := hz k
    rw [weight, mul_eq_zero] at hk
    simpa using hk.resolve_left (by exact_mod_cast Nat.factorial_ne_zero k)
  apply hv
  refine Prod.ext (funext fun i => ?_) hp
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  simpa [gap, hp] using h.1

theorem feasibleAll (n : ℕ) : Feasible counter n := by
  refine ⟨form n, ?_, ?_, ?_⟩
  · intro u v
    simp [form, mul_comm]
  · intro v hv
    change 0 < gap v * gap v + ∑ k ∈ Finset.range n, weight v.2 k * weight v.2 k
    rcases positiveOr v hv with h | h
    · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr h)
        (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) h
  · intro v hv hb
    have hgap : gap v = 0 := by
      rw [gap, sub_eq_zero, coeff_zero_eq_eval_zero]
      exact (by simpa [counter, Fin.sum_univ_one] using hb.1.symm)
    have hp := (positiveOr v hv).resolve_left (not_not_intro hgap)
    change gap (generator counter n v) * gap v +
      ∑ k ∈ Finset.range n, weight (generator counter n v).2 k * weight v.2 k < 0
    simp only [hgap, mul_zero, zero_add, weight_gen]
    let a := weight (v.2 : ℝ[X])
    have hshift : (∑ k ∈ Finset.range n, a (k+2) * a (k+2)) ≤
        ∑ k ∈ Finset.range n, a k * a k := by
      have he := Finset.sum_range_add (fun k => a k * a k) 2 n
      rw [Nat.add_comm 2 n, Finset.sum_range_succ, Finset.sum_range_succ,
        show a n = 0 from wt_zero v.2 le_rfl,
        show a (n+1) = 0 from wt_zero v.2 (by omega)] at he
      simp only [mul_zero, add_zero, Nat.add_comm 2] at he
      linarith [Finset.sum_nonneg (s := Finset.range 2) (f := fun k => a k * a k)
        (fun _ _ => mul_self_nonneg _)]
    have hsum := Finset.sum_le_sum (s := Finset.range n) (fun k _ =>
      show (a (k+2) - 3 * a k) * a k ≤ (a (k+2) * a (k+2) - a k * a k) / 2 -
        2 * (a k * a k) by nlinarith [sq_nonneg (a (k+2) - a k)])
    simp only [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum] at hsum
    change 0 < ∑ k ∈ Finset.range n, a k * a k at hp
    change (∑ k ∈ Finset.range n, (a (k+2) - 3 * a k) * a k) < 0
    linarith

end OMA.P_arxiv_2303_04446_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2303_04446_c2.main) := by
  open OMA.P_arxiv_2303_04446_c2 in
  intro h
  obtain ⟨n, hn⟩ := h 1 Nat.zero_lt_one counter growing
  exact hn (feasibleAll n)
