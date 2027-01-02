-- corrects: arxiv-2012.02617-c2
import Mathlib

/-!
# Line sum optimization in polynomial time

Source: https://arxiv.org/abs/2012.02617 (Shmuel Onn, *On Line Sum Optimization*), end of the
Introduction: "We conjecture that the line sum problem, which is the degree sequence problem over
H = K_{m,n}, as well as the degree sequence problem over H = K_n, are polynomial time solvable for
arbitrary functions at the vertices, not necessarily identical."

**What was wrong.** The statement was about the structure of matrices with given line sums (one
direction of the Gale-Ryser theorem). No optimization problem and no algorithm were stated.

**What changed.** The conjecture itself is stated, for both problems.

Notes.
* Line sum problem: given m, n, a number e ≤ m n and functions g i from {0, ..., n} and f j from
  {0, ..., m} to the integers, find a matrix of zeros and ones with m rows, n columns and e ones
  that minimizes the sum of the g i at the row sums plus the sum of the f j at the column sums.
* Degree sequence problem over the complete graph: given n, a number e ≤ n (n - 1) / 2 and functions
  f v from {0, ..., n - 1} to the integers, find a graph with n vertices and e edges that minimizes
  the sum of the f v at the degrees.
* Algorithms are the Turing machines with several stacks of Mathlib, with finite alphabets. They
  read a word of bits: the sizes in unary, e in binary, and the tables of the functions with a sign
  bit and the binary digits for each value. They write the entries of an optimal matrix, or of the
  adjacency matrix of an optimal graph.
-/

namespace OMA.S_arxiv_2012_02617_c3

/-- The code of a natural number: length in unary, a `false`, the binary digits. -/
def encodeNat (x : ℕ) : List Bool :=
  List.replicate x.bits.length true ++ [false] ++ x.bits

/-- The code of an integer: a sign bit and the code of the absolute value. -/
def encodeInt (z : ℤ) : List Bool :=
  decide (0 ≤ z) :: encodeNat z.natAbs

/-- The code of the values at 0, ..., d of a list of N functions. -/
def encodeTable (N d : ℕ) (f : Fin N → ℕ → ℤ) : List Bool :=
  (List.finRange N).flatMap fun i => (List.range (d + 1)).flatMap fun x => encodeInt (f i x)

/-- The entries of a matrix, row after row. -/
def encodeMatrix {m n : ℕ} (A : Fin m → Fin n → Bool) : List Bool :=
  (List.finRange m).flatMap fun i => (List.finRange n).map fun j => A i j

/-- On input `x` the machine halts within `t` steps with output `y`. -/
def Runs (M : Turing.TM2ComputableAux Bool Bool) (x y : List Bool) (t : ℕ) : Prop :=
  Nonempty (Turing.TM2OutputsInTime M.tm (x.map M.inputAlphabet.invFun)
    (some (y.map M.outputAlphabet.invFun)) t)

/-- The sum of row i. -/
def rowSum {m n : ℕ} (A : Fin m → Fin n → Bool) (i : Fin m) : ℕ :=
  (Finset.univ.filter fun j => A i j = true).card

/-- The sum of column j. -/
def colSum {m n : ℕ} (A : Fin m → Fin n → Bool) (j : Fin n) : ℕ :=
  (Finset.univ.filter fun i => A i j = true).card

/-- The value of a matrix in the line sum problem. -/
def lineValue {m n : ℕ} (g : Fin m → ℕ → ℤ) (f : Fin n → ℕ → ℤ) (A : Fin m → Fin n → Bool) : ℤ :=
  ∑ i, g i (rowSum A i) + ∑ j, f j (colSum A j)

/-- The matrix is an optimal solution of the line sum problem. -/
def IsLineOptimal {m n : ℕ} (e : ℕ) (g : Fin m → ℕ → ℤ) (f : Fin n → ℕ → ℤ)
    (A : Fin m → Fin n → Bool) : Prop :=
  ∑ i, rowSum A i = e ∧
    ∀ B : Fin m → Fin n → Bool, ∑ i, rowSum B i = e → lineValue g f A ≤ lineValue g f B

/-- The matrix is the adjacency matrix of a graph with e edges. -/
def IsGraph {n : ℕ} (e : ℕ) (A : Fin n → Fin n → Bool) : Prop :=
  (∀ u, A u u = false) ∧ (∀ u v, A u v = A v u) ∧ ∑ u, rowSum A u = 2 * e

/-- The graph is an optimal solution of the degree sequence problem over the complete graph. -/
def IsDegreeOptimal {n : ℕ} (e : ℕ) (f : Fin n → ℕ → ℤ) (A : Fin n → Fin n → Bool) : Prop :=
  IsGraph e A ∧
    ∀ B : Fin n → Fin n → Bool, IsGraph e B → ∑ v, f v (rowSum A v) ≤ ∑ v, f v (rowSum B v)

/-- The code of an instance of the line sum problem. -/
def encodeLine {m n : ℕ} (e : ℕ) (g : Fin m → ℕ → ℤ) (f : Fin n → ℕ → ℤ) : List Bool :=
  List.replicate m true ++ [false] ++ List.replicate n true ++ [false] ++ encodeNat e ++
    encodeTable m n g ++ encodeTable n m f

/-- The code of an instance of the degree sequence problem over the complete graph. -/
def encodeDegree {n : ℕ} (e : ℕ) (f : Fin n → ℕ → ℤ) : List Bool :=
  List.replicate n true ++ [false] ++ encodeNat e ++ encodeTable n (n - 1) f

/-- The line sum problem and the degree sequence problem over the complete graph are solvable in
polynomial time. -/
theorem main :
    (∃ (M : Turing.TM2ComputableAux Bool Bool) (T : Polynomial ℕ), (∀ i, Finite (M.tm.Γ i)) ∧
      ∀ (m n e : ℕ) (g : Fin m → ℕ → ℤ) (f : Fin n → ℕ → ℤ), 1 ≤ m → 1 ≤ n → e ≤ m * n →
        ∃ A : Fin m → Fin n → Bool, IsLineOptimal e g f A ∧
          Runs M (encodeLine e g f) (encodeMatrix A) (T.eval (encodeLine e g f).length)) ∧
    (∃ (M : Turing.TM2ComputableAux Bool Bool) (T : Polynomial ℕ), (∀ i, Finite (M.tm.Γ i)) ∧
      ∀ (n e : ℕ) (f : Fin n → ℕ → ℤ), 1 ≤ n → e ≤ n.choose 2 →
        ∃ A : Fin n → Fin n → Bool, IsDegreeOptimal e f A ∧
          Runs M (encodeDegree e f) (encodeMatrix A) (T.eval (encodeDegree e f).length)) := by sorry

end OMA.S_arxiv_2012_02617_c3
