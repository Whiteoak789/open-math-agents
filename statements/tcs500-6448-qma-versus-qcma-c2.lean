-- corrects: tcs500-6448-qma-versus-qcma
import Mathlib

/-!
# QMA versus QCMA

Source: TCS500 (Koucký and Rozhoň), problem TCS-6448, https://vaclavrozhon.github.io/TCS500/ (formal
statement and definitions there).

Question there: is `QMA = QCMA` for promise problems, without an oracle? As `QCMA ⊆ QMA` is known,
this is the inclusion `QMA ⊆ QCMA`.

**What was wrong.** The earlier quantum circuits were not those of the source, in two ways.
* A controlled not with its two wires equal was allowed, and acted by a map which is not unitary.
  It doubles the weight of some states, so the "probability" was not a probability.
* The machine printed only the last binary digits of the numbers in each gate, and it printed
  neither the number of qubits nor the length of the witness. So the verifiers were not determined
  by the machine, and could use advice that depends on the length of the input. The source forbids
  this.

**What changed.** The machine prints a complete code of the verifier, with the length of the witness, and every
gate must be legal. As in the source, the machine reads the input `x` itself.

Notes.
* A machine is a finite multitape Turing machine, with the input on its first tape and an output
  stream. A function is computed in polynomial time when one machine halts on every word within
  `B (|w| + 1)^k` steps.
* A circuit is a number of wires, a list of gates `H`, `T`, `CNOT` and an output wire. All wire
  numbers must be legal, and the two wires of a `CNOT` must be distinct, so each gate is unitary.
* For each word `x`, the machine prints the length `m` of the witness and a circuit, both of
  polynomial size. The first `m` wires hold the witness, and all others start at `0`. The circuit may
  depend on `x`, so the input needs no wires.
* A quantum witness is a unit vector. Mixed states give the same class, since the probability of
  acceptance is linear in the density matrix. A classical witness is a basis state.
* A promise problem is a pair of disjoint sets of words. Nothing is asked of the other words.
-/

namespace OMA.S_tcs500_6448_qma_versus_qcma_c2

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

/-- A uniform verifier: for each word, the length of the witness and a circuit, printed by one
polynomial-time machine. -/
def Uniform (m : Word → ℕ) (V : Word → QC) : Prop :=
  FP (fun x => encNat (m x) ++ (V x).code) ∧
    ∃ B k : ℕ, ∀ x : Word, (V x).Valid ∧ m x ≤ (V x).wires ∧
      (V x).wires ≤ polyBound B k x.length ∧ (V x).gates.length ≤ polyBound B k x.length

/-- Unit vectors. -/
def IsState {n : ℕ} (a : QState n) : Prop := ∑ x : Cube n, Complex.normSq (a x) = 1

/-- The promise problem `(Y, N)` is in `QMA`. -/
def InQMA (Y N : Word → Prop) : Prop :=
  ∃ (m : Word → ℕ) (V : Word → QC), Uniform m V ∧ ∀ x : Word,
    (Y x → ∃ a : QState (m x), IsState a ∧ 2 / 3 ≤ accept (V x) a) ∧
    (N x → ∀ a : QState (m x), IsState a → accept (V x) a ≤ 1 / 3)

/-- The promise problem `(Y, N)` is in `QCMA`: the witness is a word. -/
def InQCMA (Y N : Word → Prop) : Prop :=
  ∃ (m : Word → ℕ) (V : Word → QC), Uniform m V ∧ ∀ x : Word,
    (Y x → ∃ w : Cube (m x), 2 / 3 ≤ accept (V x) (basis w)) ∧
    (N x → ∀ w : Cube (m x), accept (V x) (basis w) ≤ 1 / 3)

/-- **TCS-6448.** Each promise problem in `QMA` is in `QCMA`. -/
theorem main : ∀ Y N : Word → Prop, (∀ x, ¬ (Y x ∧ N x)) → InQMA Y N → InQCMA Y N := by sorry

end OMA.S_tcs500_6448_qma_versus_qcma_c2
