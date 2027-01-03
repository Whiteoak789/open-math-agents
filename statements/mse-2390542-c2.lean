-- corrects: mse-2390542
import Mathlib

/-!
# Prime-norm lattice points on consecutive odd diagonals

Source: https://math.stackexchange.com/questions/2390542

Use the odd diagonals n ≥ 3 in the addendum and in the reformulation
on the source page. This excludes the isolated even prime 1² + 1².
The endpoints may be chosen anew on each diagonal. All three possible
moves (2,0), (1,1) and (0,2) are allowed.
-/

namespace OMA.S_mse_2390542_c2

def primePoint (x y : ℕ) : Prop := (x ^ 2 + y ^ 2).Prime

theorem main :
    ∀ n : ℕ, 1 < n → Odd n →
      ∃ s t u v : ℕ, s + t = n ∧ u + v = n + 2 ∧
        primePoint s t ∧ primePoint u v ∧
        |(s : ℤ) - u| + |(t : ℤ) - v| = 2 := by sorry

end OMA.S_mse_2390542_c2
