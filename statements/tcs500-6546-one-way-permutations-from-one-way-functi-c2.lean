-- corrects: tcs500-6546-one-way-permutations-from-one-way-functi
import Mathlib

/-!
# One-way permutations from one-way functions

Source: TCS500 (Koucký and Rozhoň), problem TCS-6546, https://vaclavrozhon.github.io/TCS500/ (formal
statement and definitions there).

Question there: does the existence of a one-way function, secure against nonuniform polynomial-size
adversaries, imply the existence of an efficiently generated public-key family of one-way permutations
of full cubes, with the same adversaries?

**What was wrong.** The earlier statement differs from the source in three ways.
* The length of the seed of the key generator was an arbitrary function of `n`, with no bound and no
  algorithm. The generator of the source runs in time polynomial in `n`.
* The adversary against the one-way function did not receive `1^n`, and its size was bounded by a
  polynomial in the length of the value `f(x)` only. So a function with very short values had to
  resist much weaker adversaries than in the source.
* The generator did not receive `n`, and the size of the cube was `n` exactly. The source allows a
  size `m(n) ≥ n`.

**What changed.** Both security experiments and the generator are those of the source.

Notes.
* A machine is a finite multitape Turing machine, with the input on its first tape and an output
  stream. A function is computed in polynomial time when one machine halts on every word within
  `B (|w| + 1)^k` steps.
* A randomized algorithm gets its coins as a second word, of length `B (|x| + 1)^k`.
* A nonuniform adversary of polynomial size is a randomized polynomial-time algorithm with an advice
  word of polynomial length, which depends on `n` only. This is the same as a family of Boolean
  circuits of polynomial size with random input bits.
* One-way function: `f` maps the words of length `n` to words of length `ℓ(n)`. The adversary gets
  `1^n`, `f(x)` and its advice, and must find a word of length `n` with the same value.
* The family: the generator prints a public key from `1^n`. For `n ≥ 1` and every key which it can
  print, the evaluation is a bijection of the words of length `m(n)`. The adversary gets `1^n`, the
  key, the value and its advice.
* `main` is the implication. A proof of its negation answers the question too.
-/

namespace OMA.S_tcs500_6546_one_way_permutations_from_one_way_functi_c2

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

/-- The function `m` is computed in polynomial time in unary. In particular it is polynomially
bounded. -/
def UnaryFP (m : ℕ → ℕ) : Prop := ∃ G : Word → Word, FP G ∧ ∀ n, G (unary n) = unary (m n)

/-- Negligible functions. -/
def Negligible (p : ℕ → ℝ) : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → p n ≤ 1 / (n : ℝ) ^ d

/-- The mean over the words of length `n`. -/
noncomputable def avg (n : ℕ) (g : Word → ℝ) : ℝ := (∑ x : Cube n, g (List.ofFn x)) / (2 : ℝ) ^ n

/-- A randomized algorithm: the bound on the number of coins, and the output. -/
structure Randomized where
  B : ℕ
  k : ℕ
  run : Word → Word → Word

/-- The number of coins on the input `x`. -/
def Randomized.coins (A : Randomized) (x : Word) : ℕ := polyBound A.B A.k x.length

/-- The algorithm runs in polynomial time. -/
def Randomized.Fast (A : Randomized) : Prop :=
  ∃ F : Word → Word, FP F ∧ ∀ x r : Word, r.length = A.coins x → F (tuple [x, r]) = A.run x r

/-- The probability that the output on the input `x` has the property `P`. -/
noncomputable def Randomized.prob (A : Randomized) (x : Word) (P : Word → Prop) : ℝ :=
  open Classical in avg (A.coins x) fun r => if P (A.run x r) then 1 else 0

/-- Advice of polynomial length. -/
def IsAdvice (a : ℕ → Word) : Prop := ∃ B k : ℕ, ∀ n, (a n).length ≤ polyBound B k n

/-- One-way functions. -/
def OneWay (f : Word → Word) : Prop :=
  FP f ∧ (∃ l : ℕ → ℕ, UnaryFP l ∧ ∀ x : Word, (f x).length = l x.length) ∧
    ∀ (A : Randomized) (a : ℕ → Word), A.Fast → IsAdvice a →
      Negligible fun n => avg n fun x =>
        A.prob (tuple [unary n, f x, a n]) fun z => z.length = n ∧ f z = f x

/-- Public-key families of one-way permutations of the words of length `m n`. -/
def OneWayPermutations (m : ℕ → ℕ) (gen : Randomized) (ev : ℕ → Word → Word → Word) : Prop :=
  UnaryFP m ∧ (∀ n, n ≤ m n) ∧ gen.Fast ∧
    (∃ E : Word → Word, FP E ∧ ∀ n pk x, E (tuple [unary n, pk, x]) = ev n pk x) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ s : Word, s.length = gen.coins (unary n) →
      Set.BijOn (ev n (gen.run (unary n) s)) {x | x.length = m n} {x | x.length = m n}) ∧
    ∀ (A : Randomized) (a : ℕ → Word), A.Fast → IsAdvice a →
      Negligible fun n => avg (gen.coins (unary n)) fun s => avg (m n) fun x =>
        let pk := gen.run (unary n) s
        A.prob (tuple [unary n, pk, ev n pk x, a n]) fun z =>
          z.length = m n ∧ ev n pk z = ev n pk x

/-- **TCS-6546.** One-way functions imply public-key families of one-way permutations. -/
theorem main : (∃ f : Word → Word, OneWay f) →
    ∃ (m : ℕ → ℕ) (gen : Randomized) (ev : ℕ → Word → Word → Word),
      OneWayPermutations m gen ev := by sorry

end OMA.S_tcs500_6546_one_way_permutations_from_one_way_functi_c2
