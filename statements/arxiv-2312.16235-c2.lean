-- corrects: arxiv-2312.16235
import Mathlib

/-!
# Symmetric spiders are 0-rotatable

Source: https://arxiv.org/abs/2312.16235, R. I. Rofa, 0-rotatability of classes of rooted symmetric
trees. Are rooted symmetric trees 0-rotatable? The paper says: "We define a symmetric spider to be
a spider with equal length legs. [...] We propose the conjecture that all symmetric spiders are
0-rotatable."

**What was wrong.** The first statement was the more general conjecture that all rooted symmetric
trees are 0-rotatable. That is false: the tree with the edges 0-1, 1-2, 2-3, 3-4, 3-5 and the root
0 is a rooted symmetric tree, and no graceful labelling gives the label 0 to the vertex 2.

**What changed.** The conjecture on symmetric spiders is stated.

Notes.
* The spider has k legs with l edges each. Its vertices are the centre `none` and the vertices
  `some (i, j)`, the vertex number j + 1 of the leg i, counted from the centre.
* The tree has k l edges and k l + 1 vertices. A graceful labelling is a bijection from the vertices
  to {0, …, k l} such that the differences |f(u) - f(v)| of the edges uv are distinct. An injective
  map with values at most k l is such a bijection, and then the differences are 1, …, k l.
* 0-rotatable: for each vertex there is a graceful labelling that gives it the label 0.
* Known: legs of length at most 3 (the paper); k ≤ 2, which are the paths (A. Rosa). A preprint
  claims legs of length 4 (https://arxiv.org/abs/2611.29448).
-/

namespace OMA.S_arxiv_2312_16235_c2

/-- The edge number `j` of the leg `i`, given by its end far from the centre: the other end is the
centre if `j = 0`, and the vertex `(i, j - 1)` if not. -/
def lowerEnd {k l : ℕ} (e : Fin k × Fin l) : Option (Fin k × Fin l) :=
  if e.2.val = 0 then none
  else some (e.1, ⟨e.2.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) e.2.isLt⟩)

/-- A graceful labelling of the spider with `k` legs of length `l`. -/
def IsGraceful {k l : ℕ} (f : Option (Fin k × Fin l) → ℕ) : Prop :=
  Function.Injective f ∧ (∀ v, f v ≤ k * l) ∧
    Function.Injective fun e : Fin k × Fin l => ((f (some e) : ℤ) - (f (lowerEnd e) : ℤ)).natAbs

/-- All symmetric spiders are 0-rotatable. -/
theorem main :
    ∀ k l : ℕ, 1 ≤ k → 1 ≤ l → ∀ v : Option (Fin k × Fin l),
      ∃ f : Option (Fin k × Fin l) → ℕ, IsGraceful f ∧ f v = 0 := by sorry

end OMA.S_arxiv_2312_16235_c2
