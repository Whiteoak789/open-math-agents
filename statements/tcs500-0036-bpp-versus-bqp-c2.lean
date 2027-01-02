-- corrects: tcs500-0036-bpp-versus-bqp
import Mathlib

/-!
# BPP versus BQP

Source: TCS500 (Koucký and Rozhoň), problem TCS-0036, https://vaclavrozhon.github.io/TCS500/ (formal
statement and definitions there).

Question there: is `BPP` strictly contained in `BQP`, that is, is there a language in `BQP` which is
not in `BPP`?

**What was wrong.** The earlier class `BQP` was not the class of the source, in two ways.
* The machine printed only the last `w` binary digits of the kind and of the wires of each gate,
  and it did not print the number of qubits. A gate with a larger kind number, such as `2^w`, has
  the same code as a Hadamard gate, but acts trivially. So the circuits were not determined by the
  machine, and could hide any information on the length `n`. This puts uncountably many languages
  in the class, and the earlier statement then holds for a reason of counting.
* A controlled not with its two wires equal was allowed, and acted by a map which is not unitary.
  It doubles the weight of some states, so the "probability" was not a probability.

**What changed.** The machine prints a complete code, which determines the circuit, and every gate must be
legal. `main` is the question of the source.

Notes.
* A machine is a finite multitape Turing machine, with the input on its first tape and an output
  stream. A function is computed in polynomial time when one machine halts on every word within
  `B (|w| + 1)^k` steps.
* A circuit is a number of wires, a list of gates `H`, `T`, `CNOT` and an output wire. All wire
  numbers must be legal, and the two wires of a `CNOT` must be distinct, so each gate is unitary.
* `BPP` is defined with the same machines, which may read one fair coin at each step. On every word
  `w` and every sequence of coins, the machine prints one bit within `T = B (|w| + 1)^k` steps, and
  this bit is right for at least two thirds of the `2^T` sequences.
* The circuit depends on the length `n` only. Its first `n` wires start in the basis state given by
  the word.
* `BPP ⊆ BQP` is a known theorem, so that `main` says that the inclusion is strict. A proof of the
  negation of `main` gives `BPP = BQP`.
-/

namespace OMA.S_tcs500_0036_bpp_versus_bqp_c2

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

/-- The class `BPP`. -/
def InBPP (L : Language) : Prop :=
  ∃ (M : TM) (B k : ℕ), ∀ w : Word,
    let T := polyBound B k w.length
    let result : Cube T → Option Word := fun r => sim M T (atBit r) (initial M w)
    (∀ r : Cube T, ∃ b : Bool, result r = some [b]) ∧
      2 * 2 ^ T ≤ 3 * Nat.card {r : Cube T // ∃ b : Bool, result r = some [b] ∧ (b = true ↔ L w)}

/-- **TCS-0036.** Some language is in `BQP` and not in `BPP`. -/
theorem main : ∃ L : Language, InBQP L ∧ ¬ InBPP L := by sorry

end OMA.S_tcs500_0036_bpp_versus_bqp_c2
