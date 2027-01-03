import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R2_H2_R3

namespace OMA.R_ComplexityTheory_NP_ne_coNP_R2_H2_R3_H1_R1

open ComplexityTheory

def H1 : Prop :=
  ∃ M : DecisionProblem, M ∈ coNP ∧ (∀ N : ℕ, ∃ x, N ≤ x.length ∧ M x = false) ∧ M ∉ NP

def H2 : Prop :=
  ∀ M : DecisionProblem, M ∈ coNP →
    (fun x => !M x) ∈ NP ∧ (fun x => !(!M x)) = M

theorem main : H1 → H2 → OMA.R_ComplexityTheory_NP_ne_coNP_R2_H2_R3.H1 := by
  rintro ⟨M, hco, hinf, hnotNP⟩ h2
  obtain ⟨hNP, hinv⟩ := h2 M hco
  refine ⟨fun x => !M x, hNP, ?_, ?_⟩
  · intro N
    obtain ⟨x, hxlen, hxfalse⟩ := hinf N
    exact ⟨x, hxlen, by simp [hxfalse]⟩
  · simpa only [hinv] using hnotNP

end OMA.R_ComplexityTheory_NP_ne_coNP_R2_H2_R3_H1_R1
