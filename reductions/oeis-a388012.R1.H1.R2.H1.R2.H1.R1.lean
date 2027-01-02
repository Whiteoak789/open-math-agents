import OMAReductions.R_oeis_a388012_R1_H1_R2_H1_R2

/-! Split the prime p ≡ 1 (mod 5) by residue modulo 4. -/

namespace OMA.R_oeis_a388012_R1_H1_R2_H1_R2_H1_R1

open ArithmeticFunction

/-- Case p ≡ 1 (mod 4). -/
def H1 : Prop :=
  ∀ p e q f z : ℕ,
  let w := q^f*z
  let u := p^e*w
  let T := (∑ j ∈ Finset.range (2*f+1), q^j) * sigma 1 (z^2)
  let S := (∑ j ∈ Finset.range (2*e+1), p^j) * T
  let g := S.gcd (u^2)
  p.Prime → q.Prime → p ≠ q → p % 5 = 1 → q % 5 = 1 → p % 4 = 1 →
  5 ∣ 2*e+1 → 0 < f → ¬ p ∣ w → ¬ q ∣ z → ¬ 5 ∣ T →
  q ∣ p^4+p^3+p^2+p+1 →
  (∀ t : ℕ, t.Prime → t ≠ 5 → t ∣ p^4+p^3+p^2+p+1 → t ∣ w) →
  (∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r ∣ z ∧ t ∣ z ∧ r ≠ t) →
  (∀ t : ℕ, t.Prime → t ∣ u → 23 ≤ t) →
  61^2 ∣ u → ¬ 3 ∣ S →
  Odd (S.factorization 13) → S = 5*g*13^(S.factorization 13) →
  169*S ≠ 180*u^2 + 5*g

/-- Case p ≡ 3 (mod 4). -/
def H2 : Prop :=
  ∀ p e q f z : ℕ,
  let w := q^f*z
  let u := p^e*w
  let T := (∑ j ∈ Finset.range (2*f+1), q^j) * sigma 1 (z^2)
  let S := (∑ j ∈ Finset.range (2*e+1), p^j) * T
  let g := S.gcd (u^2)
  p.Prime → q.Prime → p ≠ q → p % 5 = 1 → q % 5 = 1 → p % 4 = 3 →
  5 ∣ 2*e+1 → 0 < f → ¬ p ∣ w → ¬ q ∣ z → ¬ 5 ∣ T →
  q ∣ p^4+p^3+p^2+p+1 →
  (∀ t : ℕ, t.Prime → t ≠ 5 → t ∣ p^4+p^3+p^2+p+1 → t ∣ w) →
  (∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r ∣ z ∧ t ∣ z ∧ r ≠ t) →
  (∀ t : ℕ, t.Prime → t ∣ u → 23 ≤ t) →
  61^2 ∣ u → ¬ 3 ∣ S →
  Odd (S.factorization 13) → S = 5*g*13^(S.factorization 13) →
  169*S ≠ 180*u^2 + 5*g

theorem main : H1 → H2 → OMA.R_oeis_a388012_R1_H1_R2_H1_R2.H1 := by
  intro h1 h2 p e q f z w u T S g hp hq hne hp5 hq5
  by_cases hm : p % 4 = 1
  · exact h1 p e q f z hp hq hne hp5 hq5 hm
  · have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
    exact h2 p e q f z hp hq hne hp5 hq5 (by omega)

end OMA.R_oeis_a388012_R1_H1_R2_H1_R2_H1_R1
