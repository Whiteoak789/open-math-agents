-- corrects: oeis-a094846
import Mathlib

/-!
# A094846: the class numbers of the fields belonging to A094845 increase strictly

Source: https://oeis.org/A094846, comment of Jianing Song (2026): "Conjecture: Let h(D) be the class number of
the quadratic field with discriminant D, then {h(A094845(n)) : n >= 4} is strictly increasing. If this is
true, then a(n) = h(A094845(n+3))."

**What was wrong.** The first edition only checked that the listed terms of A094846 increase. No class number
appeared in it.

**What changed.** A001986, A094845 and the class number are defined, and the conjecture is stated.

Notes.
* A001986(n) is the least prime r ≡ 3 (mod 8) with Legendre(-r, q) = -1 for every odd prime q up to the n-th
  odd prime. A094845 lists its records. As A001986 does not decrease, they are its distinct values in
  increasing order: 19, 43, 67, 163, 222643, 1333963, 2404147, ...
* A094845(n) is listed without its sign: the field is ℚ(√-r), of discriminant -r, since r ≡ 3 (mod 4). This is
  the field of A001987, of which A094846 lists the records.
* The class number of discriminant -r is given as the number of reduced binary quadratic forms
  a x² + b x y + c y² of discriminant b² - 4ac = -r, by Gauss's theorem. They are all primitive, as r is prime.
* From these definitions the class numbers are 1, 1, 1, 1, 33, 79, 107, 311, 487 for n = 1, ..., 9. From n = 4
  on, they are the first terms of A094846.
-/

namespace OMA.S_oeis_a094846_c2

/-- A001986: the least prime `r ≡ 3 (mod 8)` with `Legendre(-r, q) = -1` for every odd prime `q` up to the
`n`-th odd prime. (`Nat.nth Nat.Prime` counts from 0, so the `n`-th odd prime is `Nat.nth Nat.Prime n`.) -/
noncomputable def leastPrime (n : ℕ) : ℕ :=
  sInf {r : ℕ | r.Prime ∧ r % 8 = 3 ∧
    ∀ q : ℕ, q.Prime → q ≠ 2 → q ≤ Nat.nth Nat.Prime n → jacobiSym (-(r : ℤ)) q = -1}

/-- A094845: the distinct values of A001986 in increasing order, with offset 1. -/
noncomputable def D (n : ℕ) : ℕ :=
  Nat.nth (fun r : ℕ => ∃ k : ℕ, 1 ≤ k ∧ leastPrime k = r) (n - 1)

/-- The class number of discriminant `-r`: the number of reduced forms `(a, b, c)`. -/
noncomputable def h (r : ℕ) : ℕ :=
  {f : ℤ × ℤ × ℤ | f.2.1 ^ 2 - 4 * f.1 * f.2.2 = -(r : ℤ) ∧
    -f.1 < f.2.1 ∧ f.2.1 ≤ f.1 ∧ f.1 ≤ f.2.2 ∧ (f.1 = f.2.2 → 0 ≤ f.2.1)}.ncard

/-- The class numbers `h(A094845(n))`, `n ≥ 4`, are strictly increasing. -/
theorem main : ∀ n : ℕ, 4 ≤ n → h (D n) < h (D (n + 1)) := by sorry

end OMA.S_oeis_a094846_c2
