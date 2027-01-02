import FormalConjectures.ErdosProblems.«979»

namespace OMA.R_Erdos979_erdos_979_R3

def H1 : Prop :=
  ∀ k ≥ 2, ∀ M N : ℕ, ∃ n ≥ N, (M : ENat) ≤ (Erdos979.solutionSet n k).encard

def H2 : Prop :=
  ∀ x : ENat, (∀ M : ℕ, (M : ENat) ≤ x) → x = ⊤

theorem main : H1 → H2 → type_of% @Erdos979.erdos_979 := by
  intro h1 h2 k hk
  apply h2
  intro M
  apply Filter.le_limsup_of_frequently_le
  · exact Filter.frequently_atTop.mpr fun N => h1 k hk M N
  · exact ⟨⊤, Filter.Eventually.of_forall fun _ => le_top⟩

end OMA.R_Erdos979_erdos_979_R3
