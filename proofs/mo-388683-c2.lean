import OMAStatements.S_mo_388683_c2
import Mathlib

namespace MO388683C2

open OMA.S_mo_388683_c2

lemma sum_cells (μ : YoungDiagram) (g : ℕ × ℕ → ℤ) :
    ∑ c ∈ μ.cells, g c = ∑ i ∈ Finset.range (μ.colLen 0), ∑ j ∈ Finset.range (μ.rowLen i), g (i, j) := by
  apply Finset.sum_finset_product
  rintro ⟨i, j⟩
  simp only [YoungDiagram.mem_cells, Finset.mem_range]
  constructor
  · intro h
    refine ⟨YoungDiagram.mem_iff_lt_colLen.mp (μ.up_left_mem le_rfl (Nat.zero_le j) h),
      YoungDiagram.mem_iff_lt_rowLen.mp h⟩
  · rintro ⟨_, h⟩
    exact YoungDiagram.mem_iff_lt_rowLen.mpr h

lemma sum_range_cast (n : ℕ) : ∑ j ∈ Finset.range n, (j : ℤ) = (n.choose 2 : ℤ) := by
  rw [Nat.choose_two_right, ← Finset.sum_range_id]
  push_cast
  rfl

lemma sum_snd (μ : YoungDiagram) :
    ∑ c ∈ μ.cells, (c.2 : ℤ) = ∑ i ∈ Finset.range (μ.colLen 0), ((μ.rowLen i).choose 2 : ℤ) := by
  rw [sum_cells μ (fun c => (c.2 : ℤ))]
  exact Finset.sum_congr rfl (fun i _ => sum_range_cast _)

lemma sum_swap (μ : YoungDiagram) (g : ℕ × ℕ → ℤ) :
    ∑ c ∈ μ.transpose.cells, g c = ∑ c ∈ μ.cells, g c.swap := by
  apply Finset.sum_nbij' Prod.swap Prod.swap
  · intro c hc
    simpa [YoungDiagram.mem_cells, YoungDiagram.mem_transpose] using hc
  · intro c hc
    simpa [YoungDiagram.mem_cells, YoungDiagram.mem_transpose] using hc
  · intro c _; simp
  · intro c _; simp
  · intro c _; simp

lemma sum_fst (μ : YoungDiagram) :
    ∑ c ∈ μ.cells, (c.1 : ℤ) = ∑ j ∈ Finset.range (μ.rowLen 0), ((μ.colLen j).choose 2 : ℤ) := by
  have h1 : ∑ c ∈ μ.cells, (c.1 : ℤ) = ∑ c ∈ μ.transpose.cells, (c.2 : ℤ) := by
    rw [sum_swap μ (fun c => (c.2 : ℤ))]; rfl
  rw [h1, sum_snd μ.transpose, YoungDiagram.colLen_transpose]
  exact Finset.sum_congr rfl (fun j _ => by rw [YoungDiagram.rowLen_transpose])

lemma formula (μ : YoungDiagram) : contentSum μ =
    (∑ i ∈ Finset.range (μ.colLen 0), ((μ.rowLen i).choose 2 : ℤ)) -
    (∑ j ∈ Finset.range (μ.rowLen 0), ((μ.colLen j).choose 2 : ℤ)) := by
  unfold contentSum
  rw [Finset.sum_sub_distrib, sum_snd, sum_fst]

lemma anti (μ : YoungDiagram) : contentSum μ.transpose = -contentSum μ := by
  unfold contentSum
  rw [sum_swap μ (fun c => (c.2 : ℤ) - (c.1 : ℤ)), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun c _ => by simp)

end MO388683C2

theorem OMA.solution : type_of% @OMA.S_mo_388683_c2.main := by
  refine ⟨MO388683C2.formula, MO388683C2.anti, ?_⟩
  intro μ h
  have := MO388683C2.anti μ
  rw [h] at this
  linarith
