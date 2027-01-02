-- corrects: tcs500-6522-graph-isomorphism-in-bqp
import Mathlib

/-!
# Graph isomorphism in BQP

Source: TCS500 (Koucký and Rozhoň), problem TCS-6522, https://vaclavrozhon.github.io/TCS500/ (formal
statement and definitions there).

Question there: does the graph isomorphism problem belong to `BQP`? The input is given by the two
complete adjacency matrices, with no promise on the graphs.

**What was wrong.** The earlier quantum circuits were not those of the source, in two ways.
* A controlled not with its two wires equal was allowed, and acted by a map which is not unitary.
  It doubles the weight of some states. With such gates one can guess a permutation at random, check
  it, and then enlarge the weight of the accepted branches without limit: then any problem in `NP`
  is decided, and the earlier statement holds for a reason that says nothing on `BQP`.
* The machine printed only the last binary digits of the numbers in each gate, and it did not print
  the number of qubits, so that the circuits were not determined by the machine.

**What changed.** The machine prints a complete code, which determines the circuit, and every gate must be
legal. Words which are not the code of two graphs must be rejected, as the source asks.

Notes.
* A machine is a finite multitape Turing machine, with the input on its first tape and an output
  stream. A function is computed in polynomial time when one machine halts on every word within
  `B (|w| + 1)^k` steps.
* A circuit is a number of wires, a list of gates `H`, `T`, `CNOT` and an output wire. All wire
  numbers must be legal, and the two wires of a `CNOT` must be distinct, so each gate is unitary.
* The circuit depends on the length `n` of the word only. Its first `n` wires start in the basis
  state given by the word. The source bounds the work by `C (r + 2)^c`, where `r` is the larger
  order of the graphs. This is the same, because the length of the word is polynomial in `r` and at
  least `r`.
* A graph of order `r` is coded as in the source: the number `t` of binary digits of `r` in unary, a
  `false`, the `t` digits, and then the entries of the matrix row by row.
* `main` is the positive answer. A proof of its negation answers the question too.
-/

namespace OMA.S_tcs500_6522_graph_isomorphism_in_bqp_c2

/-- Binary words. -/
abbrev Word := List Bool

/-- The cube `{0,1}^n`. -/
abbrev Cube (n : ℕ) := Fin n → Bool

/-- A word with its length in unary and a separator in front. -/
def frame (x : Word) : Word := List.replicate x.length true ++ [false] ++ x

/-- A list of words, as one word. -/
def tuple (xs : List Word) : Word := xs.flatMap frame

/-- The word `1^n`. -/
def unary (n : ℕ) : Word := List.replicate n true

/-- Polynomial bounds. -/
def polyBound (B k t : ℕ) : ℕ := B * (t + 1) ^ k

/-- The moves of a head. -/
inductive Move
  | left
  | stay
  | right

/-- One step of a machine: halt, or go to a next state, write one symbol on each tape, move each
head, and possibly append one output bit. -/
inductive Action (state cell tapes : Type) where
  | halt
  | step (next : state) (write : tapes → cell) (move : tapes → Move) (out : Option Bool)

/-- A finite multitape Turing machine. Its table may read one fair coin at each step. -/
structure TM where
  states : ℕ
  symbols : ℕ
  tapes : ℕ
  table : Fin (states + 1) → (Fin (tapes + 1) → Fin (symbols + 3)) → Bool →
    Action (Fin (states + 1)) (Fin (symbols + 3)) (Fin (tapes + 1))

/-- A configuration of a machine. -/
structure Config (M : TM) where
  q : Fin (M.states + 1)
  head : Fin (M.tapes + 1) → ℤ
  cells : Fin (M.tapes + 1) → ℤ → Fin (M.symbols + 3)
  revOutput : Word

/-- The start: the input is on tape `0` from cell `0` on (`1` for `false`, `2` for `true`), and all
other cells are blank (`0`). -/
def initial (M : TM) (w : Word) : Config M :=
  ⟨0, fun _ => 0, fun i pos => if i = 0 ∧ pos ≥ 0 then
    match w[pos.toNat]? with
    | none => 0
    | some false => 1
    | some true => 2
    else 0, []⟩

/-- The output of a machine that halts within `t` steps on the coins `r`; `none` if it does not. -/
def sim (M : TM) : ℕ → (ℕ → Bool) → Config M → Option Word
  | 0, _, _ => none
  | t + 1, r, s => match M.table s.q (fun i => s.cells i (s.head i)) (r 0) with
    | .halt => some s.revOutput.reverse
    | .step next wr mv out => sim M t (fun j => r (j + 1)) {
        q := next
        head := fun i => match mv i with
          | .left => s.head i - 1
          | .stay => s.head i
          | .right => s.head i + 1
        cells := fun i j => if j = s.head i then wr i else s.cells i j
        revOutput := out.toList ++ s.revOutput }

/-- Functions computed in deterministic polynomial time: all coins are `false`. -/
def FP (f : Word → Word) : Prop :=
  ∃ (M : TM) (B k : ℕ), ∀ w : Word,
    sim M (polyBound B k w.length) (fun _ => false) (initial M w) = some (f w)

/-- The code of a number: the binary digits of `n + 1`, framed. -/
def encNat (n : ℕ) : Word :=
  frame ((List.range ((n + 1).log2 + 1)).reverse.map (n + 1).testBit)

/-- The gates `H`, `T` and `CNOT`, with the numbers of their wires. -/
inductive QGate where
  | h (i : ℕ)
  | t (i : ℕ)
  | cx (i j : ℕ)

/-- The code of a gate. -/
def QGate.code : QGate → Word
  | .h i => [false, false] ++ encNat i
  | .t i => [false, true] ++ encNat i
  | .cx i j => [true] ++ encNat i ++ encNat j

/-- A gate acts on existing wires, and the two wires of a `CNOT` are distinct. -/
def QGate.Valid (m : ℕ) : QGate → Prop
  | .h i => i < m
  | .t i => i < m
  | .cx i j => i < m ∧ j < m ∧ i ≠ j

/-- A state of `n` qubits: one amplitude for each basis state. -/
abbrev QState (n : ℕ) := Cube n → ℂ

/-- The bit number `i`. -/
def atBit {n : ℕ} (x : Cube n) (i : ℕ) : Bool := if h : i < n then x ⟨i, h⟩ else false

/-- Change the bit number `i`. -/
def setBit {n : ℕ} (x : Cube n) (i : ℕ) (b : Bool) : Cube n :=
  fun j => if j.val = i then b else x j

/-- The action of a gate on a state. -/
noncomputable def qgate {n : ℕ} (v : QState n) (g : QGate) : QState n := fun x =>
  match g with
  | .h i => (v (setBit x i false) + (if atBit x i then -1 else 1) * v (setBit x i true)) /
      ((Real.sqrt 2 : ℝ) : ℂ)
  | .t i => if atBit x i then Complex.exp ((Real.pi : ℂ) * Complex.I / 4) * v x else v x
  | .cx i j => if atBit x i then v (setBit x j (!(atBit x j))) else v x

/-- A quantum circuit: the number of wires, the gates in order, and the output wire. -/
structure QC where
  wires : ℕ
  gates : List QGate
  out : ℕ

/-- All wire numbers of the circuit are legal. -/
def QC.Valid (c : QC) : Prop := c.out < c.wires ∧ ∀ g ∈ c.gates, g.Valid c.wires

/-- The code of a circuit. It determines the circuit. -/
def QC.code (c : QC) : Word :=
  encNat c.wires ++ encNat c.out ++ encNat c.gates.length ++ c.gates.flatMap QGate.code

/-- The probability that the output wire is measured as `1`, when the first `p` wires start in the
state `a` and all other wires start in the state `0`. -/
noncomputable def accept (c : QC) {p : ℕ} (a : QState p) : ℝ :=
  let start : QState c.wires := fun x =>
    if ∀ j : Fin c.wires, p ≤ j.val → x j = false then a (fun i => atBit x i.val) else 0
  let v := c.gates.foldl qgate start
  ∑ x : Cube c.wires, if atBit x c.out then Complex.normSq (v x) else 0

/-- The basis state `w`. -/
noncomputable def basis {n : ℕ} (w : Cube n) : QState n := fun x => if x = w then 1 else 0

/-- Languages. -/
abbrev Language := Word → Prop

/-- The class `BQP`: one polynomial-time machine prints, on the input `1^n`, a complete circuit of
polynomial size, which decides the words of length `n` with error at most `1/3`. -/
def InBQP (L : Language) : Prop :=
  ∃ (F : ℕ → QC) (G : Word → Word) (B k : ℕ), FP G ∧ (∀ n, G (unary n) = (F n).code) ∧
    ∀ n : ℕ, (F n).Valid ∧ n + 1 ≤ (F n).wires ∧ (F n).wires ≤ polyBound B k n ∧
      (F n).gates.length ≤ polyBound B k n ∧
      ∀ x : Cube n, (L (List.ofFn x) → 2 / 3 ≤ accept (F n) (basis x)) ∧
        (¬ L (List.ofFn x) → accept (F n) (basis x) ≤ 1 / 3)

/-- The adjacency matrix of a finite simple graph. -/
def IsGraph {r : ℕ} (A : Fin r → Fin r → Bool) : Prop :=
  (∀ u v, A u v = A v u) ∧ ∀ u, A u u = false

/-- The code of a graph: its order, then the matrix row by row. -/
def graphCode {r : ℕ} (A : Fin r → Fin r → Bool) : Word :=
  frame (if r = 0 then [false] else r.bits.reverse) ++
    (List.finRange r).flatMap fun u => (List.finRange r).map fun v => A u v

/-- Graph isomorphism: the codes of two isomorphic graphs. Graphs of different orders are not
isomorphic. -/
def GraphIso : Language := fun w =>
  ∃ (r : ℕ) (A B : Fin r → Fin r → Bool), IsGraph A ∧ IsGraph B ∧
    (∃ σ : Equiv.Perm (Fin r), ∀ u v, A u v = B (σ u) (σ v)) ∧ w = graphCode A ++ graphCode B

/-- **TCS-6522.** Graph isomorphism is in `BQP`. -/
theorem main : InBQP GraphIso := by sorry

end OMA.S_tcs500_6522_graph_isomorphism_in_bqp_c2
