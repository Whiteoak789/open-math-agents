import OMAStatements.S_mo_425698
import Mathlib

/-! New: one table `N` holds all Christoffel symbols of the cone at `t ≠ 0`. Lemma `A` proves it, and the curvature (`C`) comes from deriving the table, with no use
of smoothness. Ricci is then one sum over the curvature table. The almost-contact and quaternion identities are left to `simp` with the hypotheses. -/

open OMA.S_mo_425698 Sum Finset Matrix

noncomputable def N {n} (g v : Fin n → Fin n → (Fin n → ℝ) → ℝ) : (c a b : Fin n ⊕ Unit) → (Fin n → ℝ) × ℝ → ℝ
  | inl k, inl i, inl j, p => bChris n g v k i j p.1
  | inr _, inl i, inl j, p => -p.2 * g i j p.1
  | inl k, inr _, inl j, p | inl k, inl j, inr _, p => if k = j then p.2⁻¹ else 0
  | _, _, _, _ => 0

variable {n} {g v : Fin n → Fin n → (Fin n → ℝ) → ℝ} (s : ∀ i j y, g i j y = g j i y) (h : ∀ i j y, ∑ k, g i k y * v k j y = if i = j then 1 else 0) {t : ℝ} (z : t ≠ 0)
include s h z

theorem A c a b x : cChris n (coneG n g) (coneInv n v) c a b (x, t) = N g v c a b (x, t) := by
  have h i j : ∑ k, v i k x * g j k x = if i = j then 1 else 0 := by
    have : (of fun i j ↦ g i j x) * of (fun i j ↦ v i j x) = 1 := by ext; simp [mul_apply, one_apply, h]
    simpa [mul_apply, one_apply, s] using congr($(mul_eq_one_comm.1 this) i j)
  have e a b c d : (t ^ 2)⁻¹ * a * (t ^ 2 * b + t ^ 2 * c - t ^ 2 * d) = a * (b + c - d) := by grind
  have f a b : (t ^ 2)⁻¹ * a * (2 * t * b) = 2 * (t⁻¹ * (a * b)) := by grind
  cases c <;> cases a <;> cases b <;> simp [cChris, N, coneInv, coneG, cDeriv, bChris, bDeriv, e, f, ← mul_sum, h]
  grind

theorem C d c a b x : cRiem n (coneG n g) (coneInv n v) d c a b (x, t) = match d, c, a, b with
    | inl l, inl k, inl i, inl j => bRiem n g v l k i j x - ((if l = i then g j k x else 0) - if l = j then g i k x else 0)
    | _, _, _, _ => 0 := by
  have B c a b d : cDeriv d (cChris n (coneG n g) (coneInv n v) c a b) (x, t) = cDeriv d (N g v c a b) (x, t) := by
    cases d
    · simp [cDeriv, A s h z]
    · exact Filter.EventuallyEq.deriv_eq ((eventually_ne_nhds z).mono fun _ k ↦ A s h k ..)
  have u i j := funext (s i j)
  have M k i j : bChris n g v k i j x = bChris n g v k j i x := by simp [bChris, u, add_comm]
  have L i j k : ∑ e, g i e x * bChris n g v e j k x = 1 / 2 * (bDeriv j (g k i) x + bDeriv k (g j i) x - bDeriv i (g j k) x) := by
    simp only [bChris, mul_left_comm (g _ _ _), ← mul_sum]
    congr 1
    simp_rw [mul_sum, ← mul_assoc]
    rw [sum_comm]
    simp [← sum_mul, h]
  simp only [cRiem, B, A s h z]
  cases d <;> cases c <;> cases a <;> cases b <;> simp [N, cDeriv, bRiem, bDeriv, z] <;> try grind
  iterate 2 split_ifs <;> simp [sq]
  · simp [mul_assoc, ← mul_sum, L, bDeriv, u]
    ring

omit s h z

theorem OMA.solution : type_of% @OMA.S_mo_425698.main := by
  refine ⟨fun n g v x t z s h ↦ ⟨fun a b ↦ ?_, ?_, fun l _ a b ↦ ?_⟩, fun n g v x t z _ _ s h ↦ ⟨by simp [A s h z.ne', N], fun l w c a b ↦ ?_⟩, fun n g v x t z _ _ s h ↦ ⟨fun a b d ↦ ?_, by simp [C s h z.ne'], fun i j k l ↦ C s h z.ne' ..⟩, fun n g v x t z _ _ s h ↦ ?_, fun V _ _ φ ξ η g t l z w ⟨a, b, c, d, e, f, k⟩ ↦ ⟨fun u ↦ by ext <;> simp [coneJ, *, z.ne', mul_div_cancel₀], fun u v ↦ ?_, fun u ↦ ?_, fun u ↦ ?_⟩, fun V _ _ φ ξ η g t z h ↦ ?_⟩
  · have e a b : t ^ 2 * a * ((t ^ 2)⁻¹ * b) = a * b := by field_simp
    cases a <;> cases b <;> simp [coneG, coneInv, e, h]
  · rw [show of (fun a b ↦ coneG n g a b (x, t)) = fromBlocks (t ^ 2 • of fun i j ↦ g i j x) 0 0 1 by ext (_ | _) (_ | _) <;> simp [coneG]]
    simp [-smul_of, pow_mul]
  · cases a <;> cases b <;> simp [coneG] <;> ring
  · cases c <;> cases a <;> cases b <;> simp [A s h, N, w.ne', z.ne', mul_assoc]
  · cases d <;> simp [C s h z.ne']
  · have a k j : cRic n (coneG n g) (coneInv n v) k j (x, t) = match k, j with
      | inl k, inl j => bRic n g v k j x - (n - 1) * g k j x
      | _, _ => 0 := by
      cases k <;> cases j <;> simp [cRic, C s h z.ne', bRic, s]
      ring
    simp [a, sub_eq_zero]
  · simp [coneJ, *]
    grind
  · have := e (φ u.1) u.1
    simp [d, c, f, coneJ] at *
    grind
  · simp [coneJ, mul_div_mul_left, w.ne']
    grind
  · have ⟨_, _, _, _, _⟩ := h 0
    intros
    constructorm* _ ∧ _ <;> ext <;> simp [coneJ, *, z.ne', mul_div_cancel₀] <;> abel
