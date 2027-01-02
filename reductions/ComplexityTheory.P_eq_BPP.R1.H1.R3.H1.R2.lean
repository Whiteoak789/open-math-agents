import OMAReductions.R_ComplexityTheory_P_eq_BPP_R1_H1_R3

namespace OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R3_H1_R2

def H1 : Prop :=
  ∀ (p : Polynomial ℕ) (R : (List Bool × List Bool) → Bool),
    ComplexityTheory.IsPolyTime R →
    ∀ k : ℕ, ∃ (q : Polynomial ℕ) (G : (List Bool × ℕ) → List Bool),
      ComplexityTheory.IsPolyTime G ∧
      ∀ x : List Bool,
        0 < q.eval x.length ∧
        (∀ i < q.eval x.length,
          (G (List.replicate x.length false, i)).length = p.eval x.length) ∧
        ((x.length : ℤ) + 2) ^ k * |((2 ^ p.eval x.length : ℤ) *
            (((Finset.range (q.eval x.length)).filter
              fun i => R (x, G (List.replicate x.length false, i)) = true).card : ℤ) -
          ((q.eval x.length : ℕ) : ℤ) *
            ((Finset.univ.filter
              fun r : Fin (p.eval x.length) → Bool => R (x, List.ofFn r) = true).card : ℤ))| <
          ((q.eval x.length : ℕ) : ℤ) * (2 ^ p.eval x.length : ℤ)

def H2 : Prop :=
  ∀ (a b c d m : ℕ), 0 < b → 0 < d → 0 < m →
    (m : ℤ) * |(d : ℤ) * (a : ℤ) - (b : ℤ) * (c : ℤ)| < (b : ℤ) * (d : ℤ) →
    |(a : ℚ) / (b : ℚ) - (c : ℚ) / (d : ℚ)| < (1 : ℚ) / (m : ℚ)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R3.H1 := by
  intro h1 h2 p R hR k
  obtain ⟨q, G, hG, hx⟩ := h1 p R hR k
  refine ⟨q, G, hG, fun x => ?_⟩
  obtain ⟨hpos, hlen, herr⟩ := hx x
  refine ⟨hpos, hlen, ?_⟩
  have hcast := h2
    (((Finset.range (q.eval x.length)).filter fun i => R (x, G (List.replicate x.length false, i)) = true).card)
    (q.eval x.length)
    (((Finset.univ.filter fun r : Fin (p.eval x.length) → Bool => R (x, List.ofFn r) = true).card))
    (2 ^ p.eval x.length)
    ((x.length + 2) ^ k)
    hpos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
    (by simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using herr)
  simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using hcast

end OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R3_H1_R2
