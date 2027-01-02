-- corrects: tcs500-7272-noninteractive-szk-versus-szk
import Mathlib

/-!
# Does NISZK equal SZK?

Source: TCS500 (Koucký and Rozhoň), problem TCS-7272, https://vaclavrozhon.github.io/TCS500/ (formal
statement and definitions there), and https://lefttosolve.com/p/tcs500-7272-noninteractive-szk-versus-szk

Question there: "Does NISZK equal SZK? Equivalently, does there exist a uniform deterministic
polynomial-time reduction that maps every promised pair of sampling circuits X,Y to a sampling
circuit Z, preserving the near/far promises specified below?"

**What was wrong.** The earlier statement only contains easy facts about the distance of
distributions. There is no circuit, no reduction and no running time in it.

**What changed.** The question is stated in the form that the source fixes, a reduction from
Statistical Difference (complete for SZK) to Statistical Difference from Uniform (complete for
NISZK). These are theorems of Goldreich, Sahai and Vadhan (1999).

Conventions.
* Algorithms are the multi-stack machines `Turing.TM2ComputableAux Bool Bool` of Mathlib, with finite
  stack alphabets. They are equivalent to multitape Turing machines up to a polynomial in the time.
* A circuit is a list of gates (constants, NOT, and AND and OR of two wires) in a topological order.
  Its wires are the input bits, then the gates. A wire number which is not the number of an earlier
  wire stands for the constant `false`, so every list of gates is a circuit. Its code gives the
  numbers of input bits, gates and output bits in unary, and then the gates and the output wires, with
  wire numbers in binary.
* A sampling circuit reads independent uniform bits. The probability of an output is the proportion of
  the inputs which give it. `tv` is half the sum of the absolute differences over the words of length
  `m`.
* The pair `X, Y` has the same number of output bits, and may have different numbers of input bits. It
  is a YES instance if the distance is less than `1/3` and a NO instance if it is more than `2/3`.
  The machine halts in polynomial time on every pair, also outside the promise.
* `Z` has `m ≥ 3` output bits. Its distance from the uniform distribution must be less than `1/m` for
  a YES instance, and more than `1 - 1/m` for a NO instance.
* `main` says that the reduction exists, that is NISZK = SZK. A proof of its negation answers the
  question too.
-/

namespace OMA.S_tcs500_7272_noninteractive_szk_versus_szk_c2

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

/-- The probability that the circuit outputs `z`, for uniform input bits. -/
noncomputable def Circ.law (C : Circ) (z : List Bool) : ℝ :=
  (Nat.card {r : Fin C.inputs → Bool // C.eval (List.ofFn r) = z} : ℝ) / 2 ^ C.inputs

/-- The total variation distance of two distributions on the words of length `m`. -/
noncomputable def tv (m : ℕ) (P Q : List Bool → ℝ) : ℝ :=
  (1 / 2) * ∑ z : Fin m → Bool, |P (List.ofFn z) - Q (List.ofFn z)|

/-- The uniform distribution on the words of length `m`. -/
noncomputable def uniform (m : ℕ) (_ : List Bool) : ℝ := 1 / 2 ^ m

/-- On input `x` the machine halts within `t` steps with output `y`. -/
def Runs (M : Turing.TM2ComputableAux Bool Bool) (x y : List Bool) (t : ℕ) : Prop :=
  Nonempty (Turing.TM2OutputsInTime M.tm (x.map M.inputAlphabet.invFun)
    (some (y.map M.outputAlphabet.invFun)) t)

/-- There is a deterministic polynomial-time reduction from Statistical Difference to Statistical
Difference from Uniform. -/
theorem main : ∃ (M : Turing.TM2ComputableAux Bool Bool) (K a : ℕ), (∀ i, Finite (M.tm.Γ i)) ∧
    ∀ X Y : Circ, X.outs.length = Y.outs.length → ∃ Z : Circ,
      Runs M (X.code ++ Y.code) Z.code (K * ((X.code ++ Y.code).length + 1) ^ a) ∧
      3 ≤ Z.outs.length ∧
      (tv X.outs.length X.law Y.law < 1 / 3 →
        tv Z.outs.length Z.law (uniform Z.outs.length) < 1 / (Z.outs.length : ℝ)) ∧
      (2 / 3 < tv X.outs.length X.law Y.law →
        1 - 1 / (Z.outs.length : ℝ) <
          tv Z.outs.length Z.law (uniform Z.outs.length)) := by sorry

end OMA.S_tcs500_7272_noninteractive_szk_versus_szk_c2
