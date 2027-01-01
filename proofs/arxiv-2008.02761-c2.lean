import OMAStatements.S_arxiv_2008_02761_c2
import Mathlib

open OMA.S_arxiv_2008_02761_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2008_02761_c2.main := by
  intro X Y _ _ D U μ ν hD hU hrev
  -- the image of `μ` under the down step is `ν`
  have hdown : ∀ y, ∑ x, μ x * D x y = ν y := by
    intro y
    calc ∑ x, μ x * D x y = ∑ x, ν y * U y x := Finset.sum_congr rfl (fun x _ => hrev x y)
      _ = ν y * ∑ x, U y x := by rw [Finset.mul_sum]
      _ = ν y := by rw [hU y, mul_one]
  -- the image of `ν` under the up step is `μ`
  have hup : ∀ x', ∑ y, ν y * U y x' = μ x' := by
    intro x'
    calc ∑ y, ν y * U y x' = ∑ y, μ x' * D x' y := Finset.sum_congr rfl (fun y _ => (hrev x' y).symm)
      _ = μ x' * ∑ y, D x' y := by rw [Finset.mul_sum]
      _ = μ x' := by rw [hD x', mul_one]
  refine ⟨?_, hdown, ?_, ?_⟩
  · intro x
    unfold downUp
    rw [Finset.sum_comm]
    calc ∑ y, ∑ x', D x y * U y x' = ∑ y, D x y * ∑ x', U y x' := by
          refine Finset.sum_congr rfl (fun y _ => ?_)
          rw [Finset.mul_sum]
      _ = ∑ y, D x y := by simp [hU]
      _ = 1 := hD x
  · intro x'
    unfold downUp
    calc ∑ x, μ x * ∑ y, D x y * U y x' = ∑ x, ∑ y, μ x * D x y * U y x' := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun y _ => ?_)
          ring
      _ = ∑ y, ∑ x, μ x * D x y * U y x' := Finset.sum_comm
      _ = ∑ y, (∑ x, μ x * D x y) * U y x' := by
          refine Finset.sum_congr rfl (fun y _ => ?_)
          rw [Finset.sum_mul]
      _ = ∑ y, ν y * U y x' := by simp [hdown]
      _ = μ x' := hup x'
  · intro x x'
    unfold downUp
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    have h1 := hrev x y
    have h2 := hrev x' y
    calc μ x * (D x y * U y x') = (μ x * D x y) * U y x' := by ring
      _ = (ν y * U y x) * U y x' := by rw [h1]
      _ = (ν y * U y x') * U y x := by ring
      _ = (μ x' * D x' y) * U y x := by rw [h2]
      _ = μ x' * (D x' y * U y x) := by ring
