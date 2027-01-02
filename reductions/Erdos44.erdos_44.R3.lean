import FormalConjectures.ErdosProblems.«44»

namespace OMA.R_Erdos44_erdos_44_R3

def H1 : Prop :=
  ∀ (N : ℕ), 1 ≤ N → ∀ (A : Finset ℕ), A ⊆ Finset.Icc 1 N → IsSidon (A : Set ℕ) →
    ∀ k : ℕ, ∃ (M : ℕ) (B : Finset ℕ), N < M ∧ B ⊆ Finset.Icc (N + 1) M ∧
      IsSidon ((A ∪ B : Finset ℕ) : Set ℕ) ∧
      (1 - 1 / ((k : ℝ) + 1)) * Real.sqrt M ≤ ((A ∪ B).card : ℝ)

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, 1 / ((k : ℝ) + 1) ≤ ε

theorem main : H1 → H2 → type_of% @Erdos44.erdos_44 := by
  intro h1 h2 N hN A hA hSidon ε hε
  obtain ⟨k, hk⟩ := h2 ε hε
  obtain ⟨M, B, hM, hB, hSid, hcard⟩ := h1 N hN A hA hSidon k
  refine ⟨M, hM, B, hB, by simpa only [Finset.coe_union] using hSid, le_trans ?_ hcard⟩
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

end OMA.R_Erdos44_erdos_44_R3
