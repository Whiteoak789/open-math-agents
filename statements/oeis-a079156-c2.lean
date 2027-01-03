-- corrects: oeis-a079156
import Mathlib

/-!
# A079156: mean Manhattan displacement of self-avoiding walks on the cubic lattice

Source: https://oeis.org/A079156, comment: "A conjectured asymptotic behavior for the mean Manhattan
displacement is shown in a diagram lim n-> infinity a(n)/(A078717(n)*n^nu)=c, for some values of nu near
0.59".

**What was wrong.** The first edition copied the listed terms into a table and stated a(n) = a(n).

**What changed.** The walks are defined, and the conjectured asymptotic behavior is stated.

Notes.
* As in the source, a(n) is the sum of |x| + |y| + |z| over the end points of the self-avoiding n-step
  walks from the origin, and A078717(n) is the number of these walks, both with the first step fixed.
  By symmetry the mean a(n)/A078717(n) does not depend on that first step.
* From this definition a(2), ..., a(7) = 10, 67, 396, 2201, 11870, 62571, and there are 5, 25, 121, 589
  walks with 2, 3, 4, 5 steps, as listed.
* "nu near 0.59" is read as: nu is 0.59 when rounded to two decimals. The constant c is positive.
-/

namespace OMA.S_oeis_a079156_c2

open scoped Classical

/-- One of the six lattice steps: an axis and a sign. -/
abbrev Step := Fin 3 × Bool

/-- The coordinate of a step along an axis. -/
def coord (s : Step) (x : Fin 3) : ℤ :=
  if s.1 = x then (if s.2 then 1 else -1) else 0

/-- The place after the first `k` steps of the walk `w`, which starts at the origin. -/
def place {n : ℕ} (w : Fin n → Step) (k : Fin (n + 1)) : Fin 3 → ℤ :=
  fun x => ∑ i : Fin n, if (i : ℕ) < (k : ℕ) then coord (w i) x else 0

/-- The self-avoiding `n`-step walks whose first step is `(1, 0, 0)`. -/
noncomputable def walks (n : ℕ) : Finset (Fin n → Step) :=
  Finset.univ.filter fun w =>
    (∀ i : Fin n, (i : ℕ) = 0 → w i = (0, true)) ∧ Function.Injective (place w)

/-- A079156: the sum of the Manhattan distances from the origin to the end points. -/
noncomputable def a (n : ℕ) : ℕ :=
  ∑ w ∈ walks n, ∑ x : Fin 3, (place w (Fin.last n) x).natAbs

/-- The mean Manhattan displacement is asymptotic to `c * n ^ nu` with `nu` near 0.59. -/
theorem main :
    ∃ nu c : ℝ, 0.585 ≤ nu ∧ nu < 0.595 ∧ 0 < c ∧
      Filter.Tendsto
        (fun n : ℕ => (a n : ℝ) / (((walks n).card : ℝ) * (n : ℝ) ^ nu))
        Filter.atTop (nhds c) := by sorry

end OMA.S_oeis_a079156_c2
