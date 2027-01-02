import OMAReductions.R_HyperperfectNumber_mccranie_odd_hyperperfect_conjecture_R3_H2_R2

/-! Split odd squares m > 1 according to divisibility by 3. -/

namespace OMA.R_HyperperfectNumber_mccranie_odd_hyperperfect_conjecture_R3_H2_R2_H1_R1

open ArithmeticFunction

/-- Case 3 divides m. -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m → IsSquare m → 1 < m → 3 ∣ m →
    let h := sigma 1 m - m
    let N := m*(sigma 1 m - 1)+h
    ∀ D ∈ N.divisors,
      let E := N/D
      let k := (m-D)/h
      let q := (E-(sigma 1 m - 1))/h
      D+k*h=m → q*h+(sigma 1 m - 1)=E →
      k%4=3 → 1 < k → q.Prime → q%4=1 → q.Coprime m →
        ((3*k+1)/2).Prime ∧ q=3*k+4 ∧ m=((3*k+1)/2)^2

/-- Case 3 does not divide m. -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m → IsSquare m → 1 < m → ¬ 3 ∣ m →
    let h := sigma 1 m - m
    let N := m*(sigma 1 m - 1)+h
    ∀ D ∈ N.divisors,
      let E := N/D
      let k := (m-D)/h
      let q := (E-(sigma 1 m - 1))/h
      D+k*h=m → q*h+(sigma 1 m - 1)=E →
      k%4=3 → 1 < k → q.Prime → q%4=1 → q.Coprime m →
        ((3*k+1)/2).Prime ∧ q=3*k+4 ∧ m=((3*k+1)/2)^2

theorem main : H1 → H2 → OMA.R_HyperperfectNumber_mccranie_odd_hyperperfect_conjecture_R3_H2_R2.H1 := by
  intro h1 h2 m hm hsq hgt
  by_cases h3 : 3 ∣ m
  · exact h1 m hm hsq hgt h3
  · exact h2 m hm hsq hgt h3

end OMA.R_HyperperfectNumber_mccranie_odd_hyperperfect_conjecture_R3_H2_R2_H1_R1
