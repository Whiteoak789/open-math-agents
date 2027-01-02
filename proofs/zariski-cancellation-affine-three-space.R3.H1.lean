import OMAReductions.R_zariski_cancellation_affine_three_space_R3
import Mathlib

open MvPolynomial

namespace OMA.P_zariski_cancellation_affine_three_space_R3

abbrev V := Fin 4 → ℂ
abbrev P := MvPolynomial (Fin 4) ℂ

lemma quadratic_induction (Q : P → Prop) (hc : ∀ a, Q (C a))
    (hl : ∀ a i, Q (C a * X i)) (hq : ∀ a i j, Q (C a * X i * X j))
    (ha : ∀ p q, Q p → Q q → Q (p + q)) (p : P) (hp : p.totalDegree ≤ 2) : Q p := by
  have hm (s : Fin 4 →₀ ℕ) (a : ℂ) :
      let q : P := monomial s a
      (q.totalDegree ≤ 0 → ∃ b, q = C b) ∧
      (q.totalDegree ≤ 1 → ∀ i, Q (q * X i)) ∧ (q.totalDegree ≤ 2 → Q q) := by
    refine MvPolynomial.induction_on_monomial (motive := fun q : P =>
      (q.totalDegree ≤ 0 → ∃ b, q = C b) ∧
      (q.totalDegree ≤ 1 → ∀ i, Q (q * X i)) ∧ (q.totalDegree ≤ 2 → Q q)) ?_ ?_ s a
    · intro b
      exact ⟨fun _ => ⟨b, rfl⟩, fun _ => hl b, fun _ => hc b⟩
    · intro q j ih
      by_cases hz : q = 0
      · subst q
        simp only [zero_mul]
        exact ⟨fun _ => ⟨0, (map_zero C).symm⟩, fun _ _ => by simpa using hc 0,
          fun _ => by simpa using hc 0⟩
      rw [totalDegree_mul_of_isDomain hz (X_ne_zero j), totalDegree_X]
      refine ⟨by omega, ?_, fun hh => ih.2.1 (by omega) j⟩
      intro hh i
      obtain ⟨b, hb⟩ := ih.1 (by omega)
      rw [hb]
      exact hq b j i
  rw [p.as_sum]
  refine Finset.sum_induction _ _ ha (by simpa using hc 0) ?_
  intro s hs
  apply (hm s (coeff s p)).2.2
  exact le_trans (totalDegree_monomial_le s (coeff s p)) ((le_totalDegree hs).trans hp)

abbrev D := Module.Dual ℂ V

lemma affine_derivative (p : P) (hp : p.totalDegree ≤ 2) :
    ∃ (L : D) (B : V →ₗ[ℂ] D), ∀ (f : ℂ → V) (v : V) (t : ℂ),
      (∀ i, HasDerivAt (fun z => f z i) (v i) t) →
      HasDerivAt (fun z => eval (f z) p) ((L + B (f t)) v) t := by
  let e : Fin 4 → D := fun i => LinearMap.proj i
  refine quadratic_induction (fun q => ∃ (L : D) (B : V →ₗ[ℂ] D),
    ∀ (f : ℂ → V) (v : V) (t : ℂ),
      (∀ i, HasDerivAt (fun z => f z i) (v i) t) →
      HasDerivAt (fun z => eval (f z) q) ((L + B (f t)) v) t) ?_ ?_ ?_ ?_ p hp
  · intro a
    refine ⟨0, 0, ?_⟩
    intro f v t hf
    simpa using (hasDerivAt_const t a)
  · intro a i
    refine ⟨a • e i, 0, ?_⟩
    intro f v t hf
    simpa [e] using (hf i).const_mul a
  · intro a i j
    refine ⟨0, (e j).smulRight (a • e i) + (e i).smulRight (a • e j), ?_⟩
    intro f v t hf
    simpa [e, LinearMap.smulRight_apply, Pi.mul_def, mul_assoc, mul_comm, mul_left_comm] using!
      ((hf i).const_mul a).mul (hf j)
  · rintro q r ⟨L, B, hq⟩ ⟨M, E, hr⟩
    refine ⟨L + M, B + E, ?_⟩
    intro f v t hf
    simpa [Pi.add_def, add_assoc, add_comm, add_left_comm] using! (hq f v t hf).add (hr f v t hf)

lemma separate (L : D) (B : V →ₗ[ℂ] D) (h : ∀ x, L + B x ≠ 0) :
    ∃ d : V, ∀ x, (L + B x) d = 1 := by
  have hn : L ∉ LinearMap.range B := by
    rintro ⟨x, hx⟩
    apply h (-x)
    rw [map_neg, hx, add_neg_cancel]
  obtain ⟨F, hF, hker⟩ := Submodule.exists_le_ker_of_notMem hn
  obtain ⟨w, hw⟩ := (Module.evalEquiv ℂ V).surjective F
  have hw' (g : D) : g w = F g := by
    rw [← hw]
    rfl
  refine ⟨(F L)⁻¹ • w, ?_⟩
  intro x
  have hb : F (B x) = 0 := hker (show B x ∈ LinearMap.range B from ⟨x, rfl⟩)
  rw [map_smul, hw', map_add, hb, add_zero, smul_eq_mul, inv_mul_cancel₀ hF]

lemma section_curve (p : P) (σ : P →ₐ[ℂ] Polynomial P) (hσ : σ p = Polynomial.X)
    (heval : ∀ b, Polynomial.eval p (σ b) = b) (x : V) :
    ∃ (f : ℂ → V) (v : V), f (eval x p) = x ∧ (∀ z, eval (f z) p = z) ∧
      ∀ i, HasDerivAt (fun z => f z i) (v i) (eval x p) := by
  let q := fun i : Fin 4 => Polynomial.map (eval x) (σ (X i))
  let f : ℂ → V := fun z i => Polynomial.eval z (q i)
  refine ⟨f, fun i => Polynomial.eval (eval x p) (Polynomial.derivative (q i)), ?_, ?_,
    fun i => (q i).hasDerivAt _⟩
  · funext i
    change Polynomial.eval (eval x p) (Polynomial.map (eval x) (σ (X i))) = x i
    rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, heval, eval_X]
  · intro z
    have hh (b : P) : eval (f z) b = Polynomial.eval z (Polynomial.map (eval x) (σ b)) := by
      induction b using MvPolynomial.induction_on with
      | C a =>
        have hc : σ (C a) = Polynomial.C (C a) := σ.commutes a
        rw [hc, Polynomial.map_C, Polynomial.eval_C, eval_C, eval_C]
      | add b c hb hc =>
        rw [map_add, map_add, Polynomial.map_add, Polynomial.eval_add, hb, hc]
      | mul_X b i hb =>
        rw [map_mul, eval_X, map_mul, Polynomial.map_mul, Polynomial.eval_mul, hb]
    rw [hh, hσ, Polynomial.map_X, Polynomial.eval_X]

end OMA.P_zariski_cancellation_affine_three_space_R3

open OMA.P_zariski_cancellation_affine_three_space_R3 in
theorem OMA.solution : OMA.R_zariski_cancellation_affine_three_space_R3.H1 := by
  unfold OMA.R_zariski_cancellation_affine_three_space_R3.H1
  intro p σ hσ heval hdeg
  obtain ⟨L, B, hder⟩ := affine_derivative p hdeg
  have hn (x : V) : L + B x ≠ 0 := by
    obtain ⟨f, v, hx, hf, hv⟩ := section_curve p σ hσ heval x
    have hd := hder f v (eval x p) hv
    rw [hx, show (fun z => eval (f z) p) = id from funext hf] at hd
    intro hz
    have hu := hd.unique (hasDerivAt_id (eval x p))
    simp [hz] at hu
  obtain ⟨d, hd⟩ := separate L B hn
  refine ⟨d, ?_⟩
  intro x t
  let f : ℂ → V := fun z i => x i + d i * z
  have hh (z : ℂ) : HasDerivAt (fun y => eval (f y) p - y) 0 z := by
    have hv (i : Fin 4) : HasDerivAt (fun y => f y i) (d i) z := by
      simpa [f] using! (((hasDerivAt_id z).const_mul (d i)).const_add (x i))
    have h := hder f d z hv
    rw [hd] at h
    simpa [Pi.sub_def] using! h.sub (hasDerivAt_id z)
  have hc := is_const_of_deriv_eq_zero (fun z => (hh z).differentiableAt)
    (fun z => (hh z).deriv) t 0
  have hzero : f 0 = x := by ext i; simp [f]
  change eval (f t) p - t = eval (f 0) p - 0 at hc
  rw [hzero, sub_zero] at hc
  exact sub_eq_iff_eq_add.mp hc