-- corrects: b2-tcs-7035
import Mathlib

/-!
# Single-exponential Directed Feedback Vertex Set

Source: TCS500 (Koucký and Rozhoň), problem TCS-7035, https://vaclavrozhon.github.io/TCS500/ and
https://lefttosolve.com/p/b2-tcs-7035

Question there: "Do there exist a uniform deterministic algorithm and constants A, c > 0, d ∈ ℕ, which decide Directed
Feedback Vertex Set on every n-vertex directed graph and deletion budget 0 ≤ k ≤ n within A 2^(ck) (n+1)^d
bit-computation steps? The answer must be YES exactly when deleting at most k vertices makes the graph acyclic."

What was wrong: the earlier statement treats tournaments only (a three-way branching on directed triangles), together
with some simple facts on general directed graphs. None of it is an algorithm for general directed graphs, and no
machine and no running time were there.

What changed: the question itself is stated, for every directed graph, with a machine and its number of steps.

Conventions.
* Algorithms are the multi-stack machines `Turing.TM2ComputableAux Bool Bool` of Mathlib, with finite stack alphabets.
  `Turing.TM2OutputsInTime` with bound `t` says that the machine halts within `t` steps with the given output. Such a
  machine and a multitape Turing machine or a RAM with logarithmic cost simulate each other with a polynomial loss,
  which only changes `A`, `c` and `d`.
* A directed graph on `{0, …, n-1}` is a Boolean matrix; loops are allowed (a vertex with a loop has to be deleted).
  The input is `n` in unary, a `false`, the `n²` bits of the matrix row by row, then `k` in unary and a `false`.
* A graph is acyclic if no vertex is joined to itself by a directed walk of positive length.
* `main` says that such an algorithm exists. A proof of its negation answers the question too.
-/

namespace OMA.S_b2_tcs_7035_c2

/-- A directed graph on `{0, …, n-1}`. -/
abbrev Digraph (n : ℕ) := Fin n → Fin n → Bool

/-- The arcs which remain when the vertices of `S` are deleted. -/
def Remains {n : ℕ} (G : Digraph n) (S : Finset (Fin n)) (u v : Fin n) : Prop :=
  u ∉ S ∧ v ∉ S ∧ G u v = true

/-- Deleting the vertices of `S` leaves no directed cycle. -/
def IsFeedbackSet {n : ℕ} (G : Digraph n) (S : Finset (Fin n)) : Prop :=
  ∀ v, ¬ Relation.TransGen (Remains G S) v v

/-- The input bits of `(G, k)`. -/
def encode {n : ℕ} (G : Digraph n) (k : ℕ) : List Bool :=
  List.replicate n true ++ [false] ++
    ((List.finRange n).flatMap fun i => (List.finRange n).map fun j => G i j) ++
    List.replicate k true ++ [false]

/-- One algorithm decides Directed Feedback Vertex Set within `A 2^(ck) (n+1)^d` steps. -/
theorem main : ∃ (M : Turing.TM2ComputableAux Bool Bool) (A c : ℝ) (d : ℕ),
    (∀ s, Finite (M.tm.Γ s)) ∧ 0 < A ∧ 0 < c ∧
    ∀ (n : ℕ) (G : Digraph n) (k : ℕ), k ≤ n →
      ∃ v : Bool, (v = true ↔ ∃ S : Finset (Fin n), S.card ≤ k ∧ IsFeedbackSet G S) ∧
        Nonempty (Turing.TM2OutputsInTime M.tm ((encode G k).map M.inputAlphabet.invFun)
          (some ([v].map M.outputAlphabet.invFun))
          ⌊A * (2 : ℝ) ^ (c * (k : ℝ)) * ((n : ℝ) + 1) ^ d⌋₊) := by sorry

end OMA.S_b2_tcs_7035_c2
