-- corrects: oeis-a324036
import Mathlib

/-!
# A324036 — Iteration of the modified reduced Collatz map

Source: https://oeis.org/A324036

The conjecture in the comments concerns iteration on positive odd integers.
The linear recurrence in the first edition follows from the four residue classes.
The sequence is indexed from 0, with a(n) = fs(2n+1). The output of fs is
itself the next odd input. Recomputing a(0) through a(69) matches the entry,
starting 1, 5, 1, 11, 7, 17, 3, 23.
-/

namespace OMA.S_oeis_a324036_c2

def a (n : ℕ) : ℕ :=
  if n % 4 = 0 then (2 + 3 * n) / 2
  else if n % 4 = 2 then n / 2
  else 2 + 3 * n

def fs (x : ℕ) : ℕ := a (x / 2)

theorem main :
    ∀ x : ℕ, 0 < x → Odd x → ∃ k : ℕ, fs^[k] x = 1 := by sorry

end OMA.S_oeis_a324036_c2
