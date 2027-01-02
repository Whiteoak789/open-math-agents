import FormalConjectures.Wikipedia.Pell
import Mathlib

-- Reduction PellNumbers.infinite_pellNumber_primes.R2 of PellNumbers.infinite_pellNumber_primes
-- Credit: @Zauberio

/-!
# Unbounded-Witness `Nat.Prime` Form of Infinitely Many Prime Pell Numbers
-/

namespace OMA.R_PellNumbers_infinite_pellNumber_primes_R2

open PellNumbers

/-- Above every threshold `N`, there exists an index `n > N` with `(pellNumber n).Prime`. -/
def H1 : Prop :=
  ∀ N : ℕ, ∃ n : ℕ, N < n ∧ (pellNumber n).Prime

/-- Bridge from unbounded `Nat.Prime` witnesses to `Infinite {n | Prime (pellNumber n)}`. -/
def H2 : Prop :=
  (∀ N : ℕ, ∃ n : ℕ, N < n ∧ (pellNumber n).Prime) →
    Infinite {n : ℕ | Prime (pellNumber n)}

theorem main : H1 → H2 → type_of% @PellNumbers.infinite_pellNumber_primes :=
  fun h1 h2 => h2 h1

end OMA.R_PellNumbers_infinite_pellNumber_primes_R2
