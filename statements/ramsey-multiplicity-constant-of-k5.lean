import Mathlib

/-!
# Ramsey multiplicity constant of K₅

Source: https://github.com/teorth/optimizationproblems/blob/main/constants/89b.md
Credit: @marcellantal

Colour every edge of the complete graph on `n` vertices with one of two
colours. Minimize the number of five-element vertex sets whose ten edges
have a single colour. Determine the limit of this minimum divided by
`n.choose 5` as `n` tends to infinity.

Conventions.
- A simple graph on `Fin n` specifies the first colour. Its complement
  specifies the second. Every colouring is allowed, including constant ones.
- Cliques are vertex sets, so each monochromatic five-set is counted once.
- The minimum is attained since the set of graphs is finite and nonempty.
  For `n < 5` the count and denominator are zero. Real division gives zero
  there, and these finitely many terms do not affect convergence at infinity.

Which part is stated. The exact value is open. We assert convergence to a
real number in the recorded interval so that existence of the limit is
explicit. We use the exact bounds listed under Du2026-89b (lower) and
Nutz2026 (upper). The source reports Palomar-registered Lean verifications
for both. Du proves an eventual rational lower bound and Nutz gives a
uniform upper bound for every finite order at least five.
We omit tighter entries marked provisional pending independent checks.
-/

namespace OMA.S_ramsey_multiplicity_constant_of_k5

/-- Five-vertex cliques of either colour, counted as unordered sets. -/
noncomputable def k5 {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ := by
  classical
  exact (G.cliqueFinset 5 ∪ Gᶜ.cliqueFinset 5).card

/-- The least monochromatic count over all two-colourings of the edges. -/
noncomputable def minK5 (n : ℕ) : ℕ :=
  sInf (Set.range (fun G : SimpleGraph (Fin n) => k5 G))

/-- The minimum fraction of monochromatic five-sets. -/
noncomputable def density (n : ℕ) : ℝ :=
  (minK5 n : ℝ) / (n.choose 5 : ℝ)

/-- The Ramsey multiplicity constant exists and lies between the two bounds. -/
theorem main : ∃ C : ℝ, Filter.Tendsto density Filter.atTop (nhds C) ∧
    152415 / 100000000 ≤ C ∧ C ≤ 62996970773869175491 / 38208246329257435856896 := by
  sorry

end OMA.S_ramsey_multiplicity_constant_of_k5
