import OMAReductions.R_ComplexityTheory_P_eq_BPP_R3_H2_R3

namespace OMA.R_ComplexityTheory_P_eq_BPP_R3_H2_R3_H1_R2

def H1 : Prop :=
  ∀ (p : Polynomial ℕ) (V : (List Bool × List Bool) → Bool),
    ComplexityTheory.IsPolyTime V →
    ∀ k : ℕ, ∃ (q : Polynomial ℕ) (G : (List Bool × ℕ) → List Bool),
      ComplexityTheory.IsPolyTime G ∧
      ∀ x : List Bool,
        0 < q.eval x.length ∧
        (∀ i < q.eval x.length,
          (G (List.replicate x.length true, i)).length = p.eval x.length) ∧
        |(((Finset.range (q.eval x.length)).filter
            fun i => V (x, G (List.replicate x.length true, i)) = true).card : ℚ) /
            ((q.eval x.length : ℕ) : ℚ) -
         ((Finset.univ.filter
            fun r : Fin (p.eval x.length) → Bool => V (x, List.ofFn r) = true).card : ℚ) /
            (2 : ℚ) ^ (p.eval x.length)| < (1 : ℚ) / ((x.length : ℚ) + 2) ^ k

def H2 : Prop :=
  ∀ (a b c d m : ℕ), 0 < b → 0 < d → 0 < m →
    |(a : ℚ) / (b : ℚ) - (c : ℚ) / (d : ℚ)| < (1 : ℚ) / (m : ℚ) →
    (m : ℤ) * |(d : ℤ) * (a : ℤ) - (b : ℤ) * (c : ℤ)| < (b : ℤ) * (d : ℤ)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_eq_BPP_R3_H2_R3.H1 := by
  intro h1 h2 p V hV k
  obtain ⟨q, G, hG, hx⟩ := h1 p V hV k
  refine ⟨q, G, hG, fun x => ?_⟩
  obtain ⟨hpos, hlen, herr⟩ := hx x
  refine ⟨hpos, hlen, ?_⟩
  have hcast := h2
    (((Finset.range (q.eval x.length)).filter fun i => V (x, G (List.replicate x.length true, i)) = true).card)
    (q.eval x.length)
    (((Finset.univ.filter fun r : Fin (p.eval x.length) → Bool => V (x, List.ofFn r) = true).card))
    (2 ^ p.eval x.length)
    ((x.length + 2) ^ k)
    hpos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
    (by simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using herr)
  simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using hcast

end OMA.R_ComplexityTheory_P_eq_BPP_R3_H2_R3_H1_R2
