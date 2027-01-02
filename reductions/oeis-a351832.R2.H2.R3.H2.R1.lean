import OMAReductions.R_oeis_a351832_R2_H2_R3

/-! Split the two residue/divisor branches: (n % 8 = 2, d = 8) vs (n % 16 = 6, d = 4). -/

namespace OMA.R_oeis_a351832_R2_H2_R3_H2_R1

open Finset

/-- Branch n % 8 = 2 and d = 8. -/
def H1 : Prop :=
  ∀ (n c r : ℕ), n % 8 = 2 →
    ¬ (n%952 = 934 ∨ n%1544 = 1158 ∨ n%1608 = 702 ∨
        n%2856 = 2646 ∨ n%2952 = 2430 ∨ n%4824 = 1206) →
    c+n = (n+1)^6 → r < 32 → (r^6+c)%32 = 8 →
    ∀ N : ℕ, ∃ T ≥ N,
    let B := fun i : ℕ => (((32*i+r)^6+c)/8).primeFactorsList.filter
      (fun p => decide (p%4 = 3))
    let S := (range T).filter (fun i => (B i).all (fun p => decide (T < p^2)))
    2 * (∑ i ∈ S, ((B i).filter (fun p => !decide (p ≤ T))).length) < 3*S.card

/-- Branch n % 16 = 6 and d = 4. -/
def H2 : Prop :=
  ∀ (n c r : ℕ), n % 16 = 6 →
    ¬ (n%952 = 934 ∨ n%1544 = 1158 ∨ n%1608 = 702 ∨
        n%2856 = 2646 ∨ n%2952 = 2430 ∨ n%4824 = 1206) →
    c+n = (n+1)^6 → r < 32 → (r^6+c)%16 = 4 →
    ∀ N : ℕ, ∃ T ≥ N,
    let B := fun i : ℕ => (((32*i+r)^6+c)/4).primeFactorsList.filter
      (fun p => decide (p%4 = 3))
    let S := (range T).filter (fun i => (B i).all (fun p => decide (T < p^2)))
    2 * (∑ i ∈ S, ((B i).filter (fun p => !decide (p ≤ T))).length) < 3*S.card

theorem main : H1 → H2 → OMA.R_oeis_a351832_R2_H2_R3.H2 := by
  intro h1 h2 n c r d hbr hforb hc hr hmod
  rcases hbr with ⟨hn, hd⟩ | ⟨hn, hd⟩
  · subst hd; exact h1 n c r hn hforb hc hr hmod
  · subst hd; exact h2 n c r hn hforb hc hr hmod

end OMA.R_oeis_a351832_R2_H2_R3_H2_R1
