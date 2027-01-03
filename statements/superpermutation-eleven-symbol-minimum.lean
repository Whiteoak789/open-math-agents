import Mathlib

/-!
# Minimum length of an eleven-symbol superpermutation

Source: https://superpermutations.com/n/11
Credit: @marcellantal

For the alphabet `A = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10}`, determine the
minimum length of a finite word over `A` containing every ordering of all
eleven symbols as a contiguous block. Repeated occurrences are allowed.

Conventions.
- The alphabet is `Fin 11`. A word is a `List (Fin 11)`.
- Each ordering is given by a permutation `σ : Equiv.Perm (Fin 11)`.
  The word `List.ofFn σ` lists the images of the eleven positions in order.
- `List.IsInfix` (`<:+:`) expresses contiguous occurrence. Blocks may overlap.
- `minSuperpermLength` takes the infimum of the possible lengths in `ℕ`.
  Since `sInf ∅ = 0` in `ℕ`, the positive lower bound also forces this set
  to be nonempty, in which case its infimum is attained.

Which part is stated. The question asks for the exact minimum without
proposing a value. Following the nine-symbol statement, `main` gives the
interval recorded in the Superpermutation Almanac on 2 January 2027:
- lower bound `43917907` (Bruno Bucciotti, 2026, bound `/b/78`);
- upper bound `43929494` (Andrei Teodorescu's verified word `W-0439`,
  26 December 2026).
-/

namespace OMA.S_superpermutation_eleven_symbol_minimum

/-- Every ordering of the eleven symbols occurs as a contiguous block in `w`. -/
def IsSuperpermutation (w : List (Fin 11)) : Prop :=
  ∀ σ : Equiv.Perm (Fin 11), List.ofFn σ <:+: w

/-- The shortest length of an eleven-symbol superpermutation. -/
noncomputable def minSuperpermLength : ℕ :=
  sInf {n : ℕ | ∃ w : List (Fin 11), IsSuperpermutation w ∧ w.length = n}

theorem main : 43917907 ≤ minSuperpermLength ∧ minSuperpermLength ≤ 43929494 := by
  sorry

end OMA.S_superpermutation_eleven_symbol_minimum
