-- corrects: oeis-a305312
import Mathlib

/-!
# A305312 — Uniqueness of a Markoff triple with prescribed maximum

Source: https://oeis.org/A305312

The source asks whether the largest Markoff number determines the sorted
positive triple. Checking the discriminant identity for a given triple
does not address uniqueness. Weak inequalities retain (1,1,1) and (1,1,2).

For a numerical check, generating triples by replacing z by 3xy − z
and sorting gives maxima 1, 2, 5, 13, 29, 34, 89, 169, ... .
The first 12 values of 9m² − 4 agree with A305312, starting 5, 32, 221, 1517.
-/

namespace OMA.S_oeis_a305312_c2

def markoff (x y m : ℕ) : Prop :=
  0 < x ∧ x ≤ y ∧ y ≤ m ∧ x ^ 2 + y ^ 2 + m ^ 2 = 3 * x * y * m

theorem main :
    ∀ x y u v m : ℕ, markoff x y m → markoff u v m → x = u ∧ y = v := by sorry

end OMA.S_oeis_a305312_c2
