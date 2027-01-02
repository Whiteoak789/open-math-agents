-- corrects: oeis-a271648
import Mathlib

/-!
# A271648: the number of permutations of length 2n + 3 containing the pattern 2143...(2n)(2n-1)

Source: https://oeis.org/A271648 (Nathaniel Shar, 2016): "For n >= 2, a(n) = (32/3)*n^6 + 32*n^5 + (80/3)*n^4 +
(16/3)*n^3 + 38/3*n^2 + 59/3*n + 13 (conjectured)."

**What was wrong.** The first edition stated Colin Barker's generating function together with his recurrence "for
n>6". The numerator of that generating function has degree 8, so the recurrence can hold only for n > 8, and
the statement was refuted by this slip in the printed range alone.

**What changed.** The formula of the author of the sequence is stated, for n ≥ 2 as in the source. The source
remarks that the formula, the generating function and the recurrence are equivalent, up to initial values.

Notes.
* The offset is 0. The formula is multiplied by 3, so that all numbers are natural numbers.
* The permutation s contains the pattern if there are positions f(0) < ... < f(2n - 1) at which the values of s
  are in the same order as the values 2, 1, 4, 3, ..., 2n, 2n - 1.
* From this definition a(0), a(1), a(2) = 6, 119, 2279, as listed. The formula gives the 20 listed terms from
  n = 2 on, and not those for n = 0 and n = 1.
-/

namespace OMA.S_oeis_a271648_c2

/-- The pattern 2143...(2n)(2n-1), with positions and values counted from 0: 1, 0, 3, 2, ... -/
def pattern (n : ℕ) (i : Fin (2 * n)) : ℕ :=
  if (i : ℕ) % 2 = 0 then (i : ℕ) + 1 else (i : ℕ) - 1

/-- A271648: the number of permutations of `2n + 3` elements that contain the pattern. -/
noncomputable def a (n : ℕ) : ℕ :=
  {s : Equiv.Perm (Fin (2 * n + 3)) |
    ∃ f : Fin (2 * n) → Fin (2 * n + 3), StrictMono f ∧
      ∀ i j : Fin (2 * n), pattern n i < pattern n j ↔ s (f i) < s (f j)}.ncard

/-- Shar's conjectured formula, multiplied by 3. -/
theorem main :
    ∀ n : ℕ, 2 ≤ n →
      3 * a n = 32 * n ^ 6 + 96 * n ^ 5 + 80 * n ^ 4 + 16 * n ^ 3 + 38 * n ^ 2 + 59 * n + 39 := by sorry

end OMA.S_oeis_a271648_c2
