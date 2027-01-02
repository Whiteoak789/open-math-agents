-- corrects: tcs500-7274-one-way-functions-in-nc-0-from-one-way-f
import Mathlib

/-!
# One-way functions in NC⁰ from one-way functions

Source: TCS500 (Koucký and Rozhoň), problem TCS-7274, https://vaclavrozhon.github.io/TCS500/ (formal
statement and definitions there), and https://lefttosolve.com/p/tcs500-7274-one-way-functions-in-nc-0-from-one-way-f

Question there: "Does the existence of a classical one-way function imply the existence of a
classical one-way function computed by a polynomial-time uniform NC⁰ circuit family?"

**What was wrong.** The earlier statement only contains easy partial facts. The implication between
the two existence statements was not in it.

**What changed.** The implication itself is stated, with the definitions of the source: evaluation in
polynomial time, security against nonuniform circuits of polynomial size, and circuits of constant
depth which one machine writes down in polynomial time.

Conventions.
* Algorithms are the multi-stack machines `Turing.TM2ComputableAux Bool Bool` of Mathlib, with finite
  stack alphabets. They are equivalent to multitape Turing machines up to a polynomial in the time.
* A circuit is a list of gates (constants, NOT, and AND and OR of two wires) in a topological order.
  Its wires are the input bits, then the gates. A wire number which is not the number of an earlier
  wire stands for the constant `false`, so every list of gates is a circuit. Its code gives the
  numbers of input bits, gates and output bits in unary, and then the gates and the output wires, with
  wire numbers in binary.
* A candidate is a map `f` on words. The length of `f x` is `m n` for every word `x` of length
  `n ≥ 1`. The value at the empty word plays no role.
* An inverter is a circuit for each `n`, of size at most `C (n + 1)^c`, where the size is the number of
  wires plus the number of output bits. It reads `n` ones, the value of `f`, and `r n` random bits,
  and it writes `n` bits. It succeeds if these bits are any preimage of the value. The probability is
  over the uniform word of length `n` and the random bits.
* `f` is one-way if it is computed in polynomial time and, for each inverter and each exponent `a`,
  the probability of success is at most `n ^ (-a)` for all large `n`.
* The depth of a wire is the largest number of gates NOT, AND, OR on a path that ends there. The depth
  of the circuits for `g` is at most `D` at all output bits, with the same `D` for all `n`. The size
  of these circuits is polynomial because the machine writes their code.
* `main` is the implication. A proof of its negation answers the question too.
-/

namespace OMA.S_tcs500_7274_one_way_functions_in_nc_0_from_one_way_f_c2

/-- The code of a number: length in unary, a `false`, the binary digits. -/
def encodeNat (x : ℕ) : List Bool :=
  List.replicate x.bits.length true ++ [false] ++ x.bits

/-- The gates of a circuit, with the numbers of the wires which they read. -/
inductive Gate where
  | const (b : Bool)
  | neg (i : ℕ)
  | conj (i j : ℕ)
  | disj (i j : ℕ)

/-- The value of a gate, when `w` is the list of the values of the earlier wires. -/
def Gate.val (w : List Bool) : Gate → Bool
  | .const b => b
  | .neg i => !(w.getD i false)
  | .conj i j => w.getD i false && w.getD j false
  | .disj i j => w.getD i false || w.getD j false

/-- The code of a gate. -/
def Gate.code : Gate → List Bool
  | .const b => [false, false, b]
  | .neg i => [false, true] ++ encodeNat i
  | .conj i j => [true, false] ++ encodeNat i ++ encodeNat j
  | .disj i j => [true, true] ++ encodeNat i ++ encodeNat j

/-- A Boolean circuit. Its wires are the input bits, then the gates in a topological order. The list
`outs` gives the wires of the output bits. -/
structure Circ where
  inputs : ℕ
  gates : List Gate
  outs : List ℕ

/-- The values of all the wires on the input `x`. -/
def Circ.wires (C : Circ) (x : List Bool) : List Bool :=
  C.gates.foldl (fun w g => w ++ [g.val w]) x

/-- The output of the circuit on the input `x`. -/
def Circ.eval (C : Circ) (x : List Bool) : List Bool :=
  C.outs.map fun i => (C.wires x).getD i false

/-- The code of a circuit. -/
def Circ.code (C : Circ) : List Bool :=
  List.replicate C.inputs true ++ [false] ++
    List.replicate C.gates.length true ++ [false] ++ C.gates.flatMap Gate.code ++
    List.replicate C.outs.length true ++ [false] ++ C.outs.flatMap encodeNat

/-- The number of wires plus the number of output bits. -/
def Circ.size (C : Circ) : ℕ := C.inputs + C.gates.length + C.outs.length

/-- The depth of a gate, when `d` is the list of the depths of the earlier wires. -/
def Gate.depth (d : List ℕ) : Gate → ℕ
  | .const _ => 0
  | .neg i => d.getD i 0 + 1
  | .conj i j => max (d.getD i 0) (d.getD j 0) + 1
  | .disj i j => max (d.getD i 0) (d.getD j 0) + 1

/-- The depths of all the wires. -/
def Circ.depths (C : Circ) : List ℕ :=
  C.gates.foldl (fun d g => d ++ [g.depth d]) (List.replicate C.inputs 0)

/-- On input `x` the machine halts within `t` steps with output `y`. -/
def Runs (M : Turing.TM2ComputableAux Bool Bool) (x y : List Bool) (t : ℕ) : Prop :=
  Nonempty (Turing.TM2OutputsInTime M.tm (x.map M.inputAlphabet.invFun)
    (some (y.map M.outputAlphabet.invFun)) t)

/-- `f` is computed by one machine in polynomial time. -/
def PolyEval (f : List Bool → List Bool) : Prop :=
  ∃ (M : Turing.TM2ComputableAux Bool Bool) (K a : ℕ), (∀ i, Finite (M.tm.Γ i)) ∧
    ∀ x : List Bool, 1 ≤ x.length → Runs M x (f x) (K * (x.length + 1) ^ a)

/-- The probability that the circuit `A`, with `r` random bits, finds a preimage of `f x` for a uniform
word `x` of length `n`. -/
noncomputable def success (f : List Bool → List Bool) (A : Circ) (r n : ℕ) : ℝ :=
  (Nat.card {p : (Fin n → Bool) × (Fin r → Bool) //
    f (A.eval (List.replicate n true ++ f (List.ofFn p.1) ++ List.ofFn p.2)) =
      f (List.ofFn p.1)} : ℝ) / 2 ^ (n + r)

/-- `f` is a one-way function, secure against nonuniform circuits of polynomial size. -/
def OneWay (f : List Bool → List Bool) : Prop :=
  PolyEval f ∧ ∃ m : ℕ → ℕ, (∀ x : List Bool, 1 ≤ x.length → (f x).length = m x.length) ∧
    ∀ (A : ℕ → Circ) (r : ℕ → ℕ) (C c : ℕ),
      (∀ n, 1 ≤ n → (A n).inputs = n + m n + r n ∧ (A n).outs.length = n ∧
        (A n).size ≤ C * (n + 1) ^ c) →
      ∀ a : ℕ, ∃ N : ℕ, ∀ n, N ≤ n → success f (A n) (r n) n ≤ 1 / (n : ℝ) ^ a

/-- `g` is computed by circuits of constant depth, written by one machine in polynomial time. -/
def UniformNC0 (g : List Bool → List Bool) : Prop :=
  ∃ (G : Turing.TM2ComputableAux Bool Bool) (K a D : ℕ), (∀ i, Finite (G.tm.Γ i)) ∧
    ∀ n, 1 ≤ n → ∃ C : Circ, Runs G (List.replicate n true) C.code (K * (n + 1) ^ a) ∧
      C.inputs = n ∧ (∀ i ∈ C.outs, C.depths.getD i 0 ≤ D) ∧
      ∀ x : List Bool, x.length = n → C.eval x = g x

/-- If a one-way function exists, then a one-way function in polynomial-time uniform NC⁰ exists. -/
theorem main : (∃ f, OneWay f) → ∃ g, OneWay g ∧ UniformNC0 g := by sorry

end OMA.S_tcs500_7274_one_way_functions_in_nc_0_from_one_way_f_c2
