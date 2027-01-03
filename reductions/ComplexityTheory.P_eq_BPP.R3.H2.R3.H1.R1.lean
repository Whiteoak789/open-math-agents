import OMAReductions.R_ComplexityTheory_P_eq_BPP_R3_H2_R3

namespace OMA.R_ComplexityTheory_P_eq_BPP_R3_H2_R3_H1_R1

def H1 : Prop :=
  ∀ (p : Polynomial ℕ) (V : (List Bool × List Bool) → Bool),
    ComplexityTheory.IsPolyTime V →
    ∀ k : ℕ, ∃ (q : Polynomial ℕ) (G : (List Bool × ℕ) → List Bool),
      ComplexityTheory.IsPolyTime G ∧
      ∀ x : List Bool,
        0 < q.eval x.length ∧
        (∀ i < q.eval x.length,
          (G (List.replicate x.length true, i)).length = p.eval x.length) ∧
        ((x.length : ℤ) + 2) ^ (k + 1) * |((2 ^ p.eval x.length : ℤ) *
            (((Finset.range (q.eval x.length)).filter
              fun i => V (x, G (List.replicate x.length true, i)) = true).card : ℤ) -
          ((q.eval x.length : ℕ) : ℤ) *
            ((Finset.univ.filter
              fun r : Fin (p.eval x.length) → Bool => V (x, List.ofFn r) = true).card : ℤ))| ≤
          ((q.eval x.length : ℕ) : ℤ) * (2 ^ p.eval x.length : ℤ)

def H2 : Prop :=
  ∀ (n k : ℕ) (a b : ℤ), 0 ≤ a → 0 < b →
    ((n : ℤ) + 2) ^ (k + 1) * a ≤ b → ((n : ℤ) + 2) ^ k * a < b

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_eq_BPP_R3_H2_R3.H1 := by
  intro h1 h2 p V hV k
  obtain ⟨q, G, hG, hx⟩ := h1 p V hV k
  refine ⟨q, G, hG, fun x => ?_⟩
  obtain ⟨hpos, hlen, herr⟩ := hx x
  have hb : (0 : ℤ) < ((q.eval x.length : ℕ) : ℤ) * (2 ^ p.eval x.length : ℤ) :=
    mul_pos (by exact_mod_cast hpos) (by positivity)
  exact ⟨hpos, hlen, h2 x.length k _ _ (abs_nonneg _) hb herr⟩

end OMA.R_ComplexityTheory_P_eq_BPP_R3_H2_R3_H1_R1
