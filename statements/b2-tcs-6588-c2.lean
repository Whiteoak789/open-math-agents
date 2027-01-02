-- corrects: b2-tcs-6588
import Mathlib

/-!
# Polylogarithmic approximation for Directed Steiner Tree

Source: TCS500 (Koucký and Rozhoň), problem TCS-6588, https://vaclavrozhon.github.io/TCS500/ and
https://lefttosolve.com/p/b2-tcs-6588

Question there: "Do there exist positive integers a, C, K, q and one uniform randomized classical algorithm A such that,
for every feasible Directed Steiner Tree instance I of encoding length N with k ≥ 1 terminals, every execution halts
within K(N+1)^q bit steps and outputs a feasible arc subset F, and Pr[c(F) ≤ a (log₂(k+2))^C OPT(I)] ≥ 2/3?"

What was wrong: the earlier statement only says that the union of one path for each terminal is feasible and costs at most
`k` times a given bound. There is no algorithm, no running time and no polylogarithmic factor in it.

What changed: the question itself is stated, with a machine, its running time and its probability of success.

Conventions.
* Algorithms are the multi-stack machines `Turing.TM2ComputableAux Bool Bool` of Mathlib, with finite stack alphabets.
  `Turing.TM2OutputsInTime` with bound `t` says that the machine halts within `t` steps with the given output.
* Randomness: the input is followed by `K (N+1)^q` random bits, and the probability is the proportion of the strings of
  this length. A machine which tosses coins during its polynomial running time is the same thing. The number of steps is
  bounded by a second polynomial `L (N+1)^s`, since these machines also have to empty their stacks.
* An instance has vertices `0, …, n-1`, a root, a set of terminals (not empty; the root may be in it, which is harmless) and
  `m` arcs, numbered, each with a cost `num / den`, `den > 0`. Parallel arcs and loops are allowed (harmless). It is
  feasible if the root reaches every terminal.
* The code of an instance is: `n` in unary and a `false`; the root; one bit for each vertex (terminal or not); `m` in unary and
  a `false`; then for each arc its two ends, `num` and `den`. A number in this list is written as its length in unary, a
  `false`, and its binary digits. No code is the beginning of another one, so the random bits can be told from it.
* An arc subset is output as `m` bits. That its cost is at most a factor times OPT is said as: at most that factor times the
  cost of every feasible arc subset.
* `main` says that such an algorithm exists. A proof of its negation answers the question too.
-/

namespace OMA.S_b2_tcs_6588_c2

/-- An instance of Directed Steiner Tree with `n` vertices and `m` arcs. -/
structure Instance (n m : ℕ) where
  root : Fin n
  terminals : Finset (Fin n)
  src : Fin m → Fin n
  dst : Fin m → Fin n
  num : Fin m → ℕ
  den : Fin m → ℕ
  den_pos : ∀ e, 0 < den e

/-- The root reaches every terminal by arcs of `F`. -/
def Feasible {n m : ℕ} (I : Instance n m) (F : Fin m → Bool) : Prop :=
  ∀ t ∈ I.terminals,
    Relation.ReflTransGen (fun u v => ∃ e, F e = true ∧ I.src e = u ∧ I.dst e = v) I.root t

/-- The total cost of the arcs of `F`. -/
noncomputable def cost {n m : ℕ} (I : Instance n m) (F : Fin m → Bool) : ℝ :=
  ∑ e, if F e = true then (I.num e : ℝ) / (I.den e : ℝ) else 0

/-- The code of a number: length in unary, a `false`, the binary digits. -/
def encodeNat (x : ℕ) : List Bool :=
  List.replicate x.bits.length true ++ [false] ++ x.bits

/-- The code of an instance. -/
def encode {n m : ℕ} (I : Instance n m) : List Bool :=
  List.replicate n true ++ [false] ++ encodeNat I.root.val ++
    ((List.finRange n).map fun v => decide (v ∈ I.terminals)) ++
    List.replicate m true ++ [false] ++
    (List.finRange m).flatMap fun e =>
      encodeNat (I.src e).val ++ encodeNat (I.dst e).val ++ encodeNat (I.num e) ++ encodeNat (I.den e)

/-- On input `x` the machine halts within `t` steps with output `y`. -/
def Runs (M : Turing.TM2ComputableAux Bool Bool) (x y : List Bool) (t : ℕ) : Prop :=
  Nonempty (Turing.TM2OutputsInTime M.tm (x.map M.inputAlphabet.invFun)
    (some (y.map M.outputAlphabet.invFun)) t)

/-- Directed Steiner Tree has a randomized polynomial-time polylogarithmic approximation. -/
theorem main : ∃ (M : Turing.TM2ComputableAux Bool Bool) (a C K q L s : ℕ),
    (∀ i, Finite (M.tm.Γ i)) ∧ 1 ≤ a ∧ 1 ≤ C ∧ 1 ≤ K ∧ 1 ≤ q ∧
    ∀ (n m : ℕ) (I : Instance n m), I.terminals.Nonempty → Feasible I (fun _ => true) →
      ∃ out : (Fin (K * ((encode I).length + 1) ^ q) → Bool) → (Fin m → Bool),
        (∀ r, Feasible I (out r) ∧
          Runs M (encode I ++ List.ofFn r) (List.ofFn (out r)) (L * ((encode I).length + 1) ^ s)) ∧
        2 * 2 ^ (K * ((encode I).length + 1) ^ q) ≤
          3 * Nat.card {r : Fin (K * ((encode I).length + 1) ^ q) → Bool //
            ∀ F, Feasible I F →
              cost I (out r) ≤
                (a : ℝ) * (Real.logb 2 ((I.terminals.card : ℝ) + 2)) ^ C * cost I F} := by sorry

end OMA.S_b2_tcs_6588_c2
