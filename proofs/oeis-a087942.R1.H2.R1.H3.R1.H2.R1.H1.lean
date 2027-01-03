import OMAReductions.R_oeis_a087942_R1_H2_R1_H3_R1_H2_R1

-- Step oeis-a087942.R1.H2.R1.H3.R1.H2.R1.H1
-- Credit: @Cube-Oakley

-- Finite verification of the binary Goldbach conjecture for even m with 300 < m <= 600, used in https://oeis.org/A087942.

namespace A087942Goldbach

def ok (m a : ℕ) : Bool :=
  decide (a < m / 2 + 1 ∧ a.Prime ∧ (m - a).Prime)

def row (i : ℕ) : Bool :=
  ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97] : List ℕ).any
    (ok (2 * (151 + i)))

theorem rows : (List.range 150).all row = true := by decide +kernel

theorem witness (i : ℕ) (hi : i < 150) :
    ∃ a ∈ Finset.range (2 * (151 + i) / 2 + 1), a.Prime ∧ (2 * (151 + i) - a).Prime := by
  have h := List.all_eq_true.mp rows i (List.mem_range.mpr hi)
  obtain ⟨a, -, ha⟩ := List.any_eq_true.mp h
  simp only [ok, decide_eq_true_eq] at ha
  exact ⟨a, Finset.mem_range.mpr ha.1, ha.2⟩

end A087942Goldbach

theorem OMA.solution : OMA.R_oeis_a087942_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro m hlo hhi he _ _
  obtain ⟨k, rfl⟩ := he
  obtain ⟨i, rfl⟩ : ∃ i, k = 151 + i := ⟨k - 151, by omega⟩
  rw [← two_mul]
  exact A087942Goldbach.witness i (by omega)
