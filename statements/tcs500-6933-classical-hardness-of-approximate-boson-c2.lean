-- corrects: tcs500-6933-classical-hardness-of-approximate-boson
import Mathlib

/-!
# Classical hardness of approximate Boson Sampling

Source: TCS500 (Koucký and Rozhoň), problem TCS-6933, https://vaclavrozhon.github.io/TCS500/ (formal
statement and definitions there), and https://lefttosolve.com/p/tcs500-6933-classical-hardness-of-approximate-boson

Question there: is it true that "There is no single probabilistic classical Turing machine M and
polynomial p such that, for every valid ideal Boson Sampling input B defined below and every integer
k ≥ 2, the machine M(B,1^k) outputs an occupation vector with law Q_{B,k}, always halts in at most
p(|B|+k) steps, and satisfies" that the total variation distance of `Q_{B,k}` and the ideal
distribution `D_B` is at most `1/k`?

**What was wrong.** The earlier statement only contains easy partial facts. There is no sampler, no
running time and no approximation in it.

**What changed.** The impossibility statement itself is stated, for every valid input and every `k`.

Conventions.
* Algorithms are the multi-stack machines `Turing.TM2ComputableAux Bool Bool` of Mathlib, with finite
  stack alphabets. They are equivalent to multitape Turing machines up to a polynomial in the time.
* Randomness: the input is followed by `R = K (N + 1)^q` random bits, where `N` is the length of the
  input. The law of the output is given by the proportion of the strings of this length. A machine
  which tosses coins during its polynomial running time is the same thing. The number of steps is at
  most `L (N + 1)^s`.
* An input has `n ≥ 1` photons, `m ≥ n` modes and an `m × n` complex matrix `B`. The real and the
  imaginary parts of the entries are `a / 2^b`, with `a` an integer and `b` written in unary. It is
  valid if the operator norm of `Bᴴ B - 1` is at most `1/2`. Behaviour on other inputs is not
  restricted; a clock makes a machine halt on them too.
* `A` is the Gram-Schmidt orthonormalization of the columns of `B`. It is the only matrix with
  `Aᴴ A = 1` and `B = A T`, where `T` is upper triangular with positive real numbers on the diagonal.
* An occupation vector `s` of `n` photons in `m` modes is given here by the non-decreasing map
  `h : Fin n → Fin m` which takes each value `j` exactly `s j` times. Then `A_s` is the matrix with the
  rows `h 0, h 1, ...` of `A`, and `D_B(s) = |Per(A_s)|² / ∏ s_j!`. The machine writes the numbers
  `s j` in binary, each one with its length in unary before it.
* `main` says that there is no such sampler. A proof of its negation answers the question too.
-/

namespace OMA.S_tcs500_6933_classical_hardness_of_approximate_boson_c2

open scoped Matrix

/-- The code of a number: length in unary, a `false`, the binary digits. -/
def encodeNat (x : ℕ) : List Bool :=
  List.replicate x.bits.length true ++ [false] ++ x.bits

/-- A signed dyadic number `num / 2 ^ exp`. -/
structure Dyad where
  num : ℤ
  exp : ℕ

/-- The value of a dyadic number. -/
noncomputable def Dyad.val (x : Dyad) : ℝ := (x.num : ℝ) / 2 ^ x.exp

/-- The code of a dyadic number: sign, absolute value, exponent in unary. -/
def Dyad.code (x : Dyad) : List Bool :=
  [decide (x.num < 0)] ++ encodeNat x.num.natAbs ++ List.replicate x.exp true ++ [false]

/-- An input with `n` photons in `m` modes: the real and the imaginary parts of the entries. -/
structure Input (m n : ℕ) where
  re : Fin m → Fin n → Dyad
  im : Fin m → Fin n → Dyad

/-- The code of an input. -/
def Input.code {m n : ℕ} (B : Input m n) : List Bool :=
  List.replicate m true ++ [false] ++ List.replicate n true ++ [false] ++
    (List.finRange m).flatMap fun i =>
      (List.finRange n).flatMap fun j => (B.re i j).code ++ (B.im i j).code

/-- The complex matrix of an input. -/
noncomputable def Input.mat {m n : ℕ} (B : Input m n) : Matrix (Fin m) (Fin n) ℂ :=
  Matrix.of fun i j => ((B.re i j).val : ℂ) + ((B.im i j).val : ℂ) * Complex.I

/-- The operator norm of `Bᴴ B - 1` is at most `1/2`. -/
def Input.Valid {m n : ℕ} (B : Input m n) : Prop :=
  ∀ v : Fin n → ℂ, 4 * ∑ i, ‖((B.matᴴ * B.mat - 1).mulVec v) i‖ ^ 2 ≤ ∑ i, ‖v i‖ ^ 2

/-- `A` is the Gram-Schmidt orthonormalization of the columns of `B`. -/
def IsGramSchmidt {m n : ℕ} (B A : Matrix (Fin m) (Fin n) ℂ) : Prop :=
  Aᴴ * A = 1 ∧ ∃ T : Matrix (Fin n) (Fin n) ℂ,
    (∀ i j, j < i → T i j = 0) ∧ (∀ i, 0 < (T i i).re ∧ (T i i).im = 0) ∧ B = A * T

/-- The number of photons in the mode `j`. -/
def occupation {m n : ℕ} (h : Fin n → Fin m) (j : Fin m) : ℕ :=
  (Finset.univ.filter fun i => h i = j).card

/-- The probability `|Per(A_s)|² / ∏ s_j!` of the occupation vector of `h`. -/
noncomputable def ideal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (h : Fin n → Fin m) : ℝ :=
  ‖∑ σ : Equiv.Perm (Fin n), ∏ i, A (h i) (σ i)‖ ^ 2 / ∏ j, ((occupation h j).factorial : ℝ)

/-- On input `x` the machine halts within `t` steps with output `y`. -/
def Runs (M : Turing.TM2ComputableAux Bool Bool) (x y : List Bool) (t : ℕ) : Prop :=
  Nonempty (Turing.TM2OutputsInTime M.tm (x.map M.inputAlphabet.invFun)
    (some (y.map M.outputAlphabet.invFun)) t)

open Classical in
/-- The machine `M` samples the ideal distribution of `B` with error at most `1 / k`, with `R` random
bits and within `t` steps. -/
def Samples (M : Turing.TM2ComputableAux Bool Bool) {m n : ℕ} (B : Input m n) (k R t : ℕ) : Prop :=
  ∃ out : (Fin R → Bool) → Fin n → Fin m,
    (∀ r, Monotone (out r) ∧
      Runs M (B.code ++ List.replicate k true ++ [false] ++ List.ofFn r)
        ((List.finRange m).flatMap fun j => encodeNat (occupation (out r) j)) t) ∧
    ∃ A : Matrix (Fin m) (Fin n) ℂ, IsGramSchmidt B.mat A ∧
      (1 / 2) * ∑ h ∈ Finset.univ.filter (fun h : Fin n → Fin m => Monotone h),
        |(Nat.card {r : Fin R → Bool // out r = h} : ℝ) / 2 ^ R - ideal A h| ≤ 1 / (k : ℝ)

/-- No classical machine samples every Boson Sampling distribution with error `1 / k` in polynomial
time in the input and `k`. -/
theorem main : ¬ ∃ (M : Turing.TM2ComputableAux Bool Bool) (K q L s : ℕ),
    (∀ i, Finite (M.tm.Γ i)) ∧
    ∀ (m n : ℕ) (B : Input m n) (k : ℕ), 1 ≤ n → n ≤ m → 2 ≤ k → B.Valid →
      Samples M B k (K * (B.code.length + k + 1) ^ q) (L * (B.code.length + k + 1) ^ s) := by sorry

end OMA.S_tcs500_6933_classical_hardness_of_approximate_boson_c2
