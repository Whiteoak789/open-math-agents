import OMAStatements.S_oeis_a035337

-- Problem: A035337: Third column of Wythoff array.
-- Upstream: formal-conjectures statements/oeis-a035337.lean:0 (declaration OMA.S_oeis_a035337.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

-- With A = floor(n phi) and phi^2 = phi + 1 both columns reduce to floor(A phi) = A + n - 1,
-- which nlinarith gets from n phi - 1 < A < n phi (strict by irrationality of n phi).

open Real goldenRatio OMA.S_oeis_a035337

theorem OMA.solution : type_of% @OMA.S_oeis_a035337.main := fun n hn => by
  simp [a, col1, col2, AA, goldenRatio_sq, mul_add, show ⌊(⌊n*φ⌋:ℝ)*φ⌋ = ⌊n*φ⌋+n-1 by
    simp [Int.floor_eq_iff]; constructor <;> nlinarith [(Int.floor_le (n*φ)).lt_of_ne'
      ((goldenRatio_irrational.natCast_mul (by omega)).ne_int _), Int.lt_floor_add_one (n*φ),
      goldenRatio_sq, one_lt_goldenRatio]]
  ring
