import OMAReductions.R_ComplexityTheory_P_eq_BPP_R1_H1_R3

namespace OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R3_H1_R1

def H1 : Prop :=
  ∀ (p : Polynomial ℕ) (R : (List Bool × List Bool) → Bool),
    ComplexityTheory.IsPolyTime R →
    ∀ k : ℕ, ∃ (q : Polynomial ℕ) (G : (List Bool × ℕ) → List Bool),
      ComplexityTheory.IsPolyTime G ∧
      ∀ x : List Bool,
        0 < q.eval x.length ∧
        (∀ i < q.eval x.length,
          (G (List.replicate x.length false, i)).length = p.eval x.length) ∧
        |(((Finset.range (q.eval x.length)).filter
            fun i => R (x, G (List.replicate x.length false, i)) = true).card : ℚ) /
            ((q.eval x.length : ℕ) : ℚ) -
         ((Finset.univ.filter
            fun r : Fin (p.eval x.length) → Bool => R (x, List.ofFn r) = true).card : ℚ) /
            (2 : ℚ) ^ (p.eval x.length)| ≤ (1 : ℚ) / ((x.length : ℚ) + 2) ^ (k + 1)

def H2 : Prop :=
  ∀ n k : ℕ, (1 : ℚ) / ((n : ℚ) + 2) ^ (k + 1) < (1 : ℚ) / ((n : ℚ) + 2) ^ k

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R3.H1 := by
  intro h1 h2 p R hR k
  obtain ⟨q, G, hG, hx⟩ := h1 p R hR k
  refine ⟨q, G, hG, fun x => ?_⟩
  obtain ⟨hpos, hlen, herr⟩ := hx x
  exact ⟨hpos, hlen, lt_of_le_of_lt herr (h2 x.length k)⟩

end OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R3_H1_R1
