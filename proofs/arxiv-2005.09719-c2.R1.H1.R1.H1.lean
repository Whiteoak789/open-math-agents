import OMAReductions.R_arxiv_2005_09719_c2_R1_H1_R1

/-!
# Base case `|C| = 2` of the balance conjecture for finite Weyl groups

Step `arxiv-2005.09719-c2.R1.H1.R1.H1`.
Credit: @Kqmano (this proof).
Earlier work used: the conjecture is due to Christian Gaetz and Yibo Gao, *Balance constants for
Coxeter groups*, arXiv:2005.09719, Conjecture 1.2; the corrected statement is by
@GuillaumeBAUD-coder; the reductions are by @adavidzh (`R1`) and @derek1403 (`R1.H1.R1`).

Proof. Let `C = {u, v}` with `u ≠ v`, and let `s` be a right descent of `v * u⁻¹`. The element
`s * u` lies on a shortest path from `u` to `v` in the left Cayley graph, so convexity puts it in
`C`, and it is not `u`. Hence `v = s * u`. The reflection `t = u⁻¹ * s * u` satisfies `u * t = v`
and `v * t = u`. Multiplying by a reflection always changes the length, so `t` is an inversion of
exactly one of `u` and `v`, namely the longer one.

Finiteness of `W` and the crystallographic condition on the Coxeter matrix play no role when
`|C| = 2`.
-/

namespace CoxeterPair

open OMA.S_arxiv_2005_09719_c2

variable {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The two elements of a convex pair differ by a simple reflection on the left. -/
theorem eq_simple_mul {C : Finset W} (hconv : IsLeftConvex cs C) {u v : W} (hu : u ∈ C)
    (hv : v ∈ C) (huv : u ≠ v) (hC : ∀ x ∈ C, x = u ∨ x = v) :
    ∃ i : B, v = cs.simple i * u := by
  have hne : v * u⁻¹ ≠ 1 := fun h => huv (mul_inv_eq_one.mp h).symm
  obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hne
  have hlen := (cs.isRightDescent_iff).mp hi
  have hmem : cs.simple i * u ∈ C := by
    refine hconv u hu v hv _ ?_
    have h1 : cs.simple i * u * u⁻¹ = cs.simple i := by group
    have h2 : v * (cs.simple i * u)⁻¹ = v * u⁻¹ * cs.simple i := by
      rw [mul_inv_rev, cs.inv_simple, mul_assoc]
    rw [h1, h2, cs.length_simple]
    omega
  refine ⟨i, ?_⟩
  rcases hC _ hmem with h | h
  · exact absurd (mul_eq_right.mp h) (by
      intro h1
      have h2 := cs.length_simple i
      rw [h1, cs.length_one] at h2
      omega)
  · exact h.symm

end CoxeterPair

open CoxeterPair OMA.S_arxiv_2005_09719_c2 in
theorem OMA.solution : OMA.R_arxiv_2005_09719_c2_R1_H1_R1.H1 := by
  classical
  intro B W _ _ M cs _ _ C hcard hconv
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hcard
  obtain ⟨i, hi⟩ := eq_simple_mul cs hconv (by simp) (by simp) huv (by simp)
  have ht : cs.IsReflection (u⁻¹ * cs.simple i * u) := ⟨u⁻¹, i, by group⟩
  have hut : u * (u⁻¹ * cs.simple i * u) = v := by rw [hi]; group
  have hvt : v * (u⁻¹ * cs.simple i * u) = u := by
    rw [hi]
    calc cs.simple i * u * (u⁻¹ * cs.simple i * u)
        = (cs.simple i * cs.simple i) * u := by group
      _ = u := by rw [cs.simple_mul_simple_self, one_mul]
  have hlen : cs.length v ≠ cs.length u := by
    have h := ht.length_mul_left_ne u
    rwa [hut] at h
  have hone : (withInversion cs {u, v} (u⁻¹ * cs.simple i * u)).card = 1 := by
    unfold withInversion
    rw [Finset.filter_insert, Finset.filter_singleton, hut, hvt]
    rcases lt_or_gt_of_ne hlen with h | h
    · rw [if_pos h, if_neg (by omega)]
      simp
    · rw [if_neg (by omega), if_pos h]
      simp
  exact ⟨_, ht, by rw [hone]; norm_num, by rw [hone]; norm_num⟩
