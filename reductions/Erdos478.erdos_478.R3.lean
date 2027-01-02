import FormalConjectures.ErdosProblems.«478»

namespace OMA.R_Erdos478_erdos_478_R3

def H1 : Prop :=
  ∀ m : ℕ, ∃ P : ℕ, ∀ p ≥ P, p.Prime →
    |(((Finset.Ico 1 p).image (fun k => Nat.factorial k % p)).card : ℝ) / p -
      (1 - 1 / Real.exp 1)| ≤ 1 / ((m : ℝ) + 1)

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, 1 / ((m : ℝ) + 1) < ε

theorem main : H1 → H2 → type_of% @Erdos478.erdos_478 := by
  intro h1 h2
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m, hm⟩ := h2 ε hε
  obtain ⟨P, hP⟩ := h1 m
  rw [Filter.eventually_inf_principal, Filter.eventually_atTop]
  refine ⟨P, fun p hp hprime => ?_⟩
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (hP p hp hprime) hm

end OMA.R_Erdos478_erdos_478_R3
