import OMAStatements.S_mo_38982_c2
import Mathlib

namespace W11Trop

open OMA.S_mo_38982_c2

lemma exists_argmax {d : ℕ} (x : Fin d → ℝ) (hs : ∑ i, x i = 1) : ∃ i, ∀ j, x j ≤ x i := by
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hs
    exact zero_ne_one hs
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ x hne
  exact ⟨i, fun j => hi j (Finset.mem_univ j)⟩

end W11Trop

open W11Trop OMA.S_mo_38982_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_38982_c2.main := by
  intro d
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨i, hx, _⟩
      exact hx
    · intro hx
      obtain ⟨i, hi⟩ := exists_argmax x hx.2
      exact ⟨i, hx, hi⟩
  · intro i j
    constructor
    · rintro ⟨_, h⟩
      by_contra hji
      have := h j
      simp [Pi.single_apply, hji, Ne.symm hji] at this
      linarith
    · rintro rfl
      refine ⟨⟨fun k => ?_, ?_⟩, fun k => ?_⟩
      · by_cases hk : k = j <;> simp [Pi.single_apply, hk]
      · simp
      · by_cases hk : k = j <;> simp [Pi.single_apply, hk]
  · intro i
    intro x hx y hy a b ha hb hab
    refine ⟨⟨fun k => ?_, ?_⟩, fun k => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have := hx.1.1 k
      have := hy.1.1 k
      positivity
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hx.1.2, hy.1.2]
      linarith
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have := hx.2 k
      have := hy.2 k
      nlinarith
  · intro i j hij
    rw [Set.disjoint_left]
    rintro x ⟨_, hi⟩ ⟨_, hj⟩
    have := hi j (Ne.symm hij)
    have := hj i hij
    linarith
  · ext x
    simp only [Set.mem_diff, Set.mem_iUnion, Set.mem_inter_iff, not_exists]
    constructor
    · rintro ⟨hx, hQ⟩
      refine ⟨hx, ?_⟩
      obtain ⟨i, hi⟩ := exists_argmax x hx.2
      have := hQ i
      simp only [openPiece, Set.mem_setOf_eq, not_and, not_forall, not_lt] at this
      obtain ⟨j, hji, hj⟩ := this hx
      exact ⟨i, j, Ne.symm hji, le_antisymm hj (hi j), hi⟩
    · rintro ⟨hx, i, j, hij, hxij, hmax⟩
      refine ⟨hx, fun k hk => ?_⟩
      by_cases hki : k = i
      · subst hki
        have := hk.2 j (Ne.symm hij)
        linarith
      · have := hk.2 i (Ne.symm hki)
        have := hmax k
        linarith
