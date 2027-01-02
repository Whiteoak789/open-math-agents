-- corrects: tcs500-1012-explicit-binary-codes-with-efficient-lis
import Mathlib

/-!
# Explicit binary codes with efficient list decoding up to capacity

Source: TCS500 (Koucký and Rozhoň), problem TCS-1012, https://vaclavrozhon.github.io/TCS500/ (formal statement and
definitions of the card, edition 2026-12-08).

Question there: for every pair of rational constants δ, R with 0 < δ < 1/2 and 0 < R < 1 - H₂(δ), where
H₂(t) = -t log₂ t - (1-t) log₂ (1-t), are there uniform deterministic polynomial-time encoding and list-decoding algorithms
for binary codes E_m : {0,1}^m → {0,1}^N(m) (m ≥ 1) with m / N(m) ≥ R, such that every E_m is injective and the decoder, on
every received word y ∈ {0,1}^N(m), outputs exactly {x ∈ {0,1}^m : d_H(E_m(x), y) ≤ ⌊δ N(m)⌋}?

What was wrong: the earlier statement gives the Johnson bound, the list-decoding volume bound and the list decoding of
Hadamard codes. These are known facts and no algorithm is in them, so the question is not stated.

What changed: the question itself, with an encoding machine and a decoding machine and their running times.

Conventions.
* Algorithms are the multi-stack machines `Turing.TM2ComputableAux Bool Bool` of Mathlib with finite stack alphabets, as in
  the statement `b2-tcs-6592` on main; `Turing.TM2OutputsInTime` with bound `t` says that the machine halts within `t` steps
  with the given output. They simulate multitape Turing machines and are simulated by them with a polynomial loss.
* As in the card: on a message `x` of length `m` the encoder outputs `E_m(x)` within `K (m+1)^b` steps, and its length
  `N(m) ≥ m` depends only on `m`; on input `1^m 0 y`, `y` of length `N(m)`, the decoder halts within `K (N(m)+1)^b` steps.
  The constants, the machines and `N` may depend on `δ` and `R`.
* The decoder writes the qualifying messages one after the other, each once, in any order. All have length `m`, so the
  output determines the list.
* `main` says that such codes exist for every admissible pair. A proof of its negation answers the question too.
-/

namespace OMA.S_tcs500_1012_explicit_binary_codes_with_efficient_lis_c2

/-- Hamming distance of two words of the same length. -/
def dist (u v : List Bool) : ℕ := (List.zipWith (fun a b => a != b) u v).count true

/-- The binary entropy function `H₂`. -/
noncomputable def H2 (t : ℝ) : ℝ := -t * Real.logb 2 t - (1 - t) * Real.logb 2 (1 - t)

/-- On input `x` the machine halts within `t` steps with output `y`. -/
def Runs (M : Turing.TM2ComputableAux Bool Bool) (x y : List Bool) (t : ℕ) : Prop :=
  Nonempty (Turing.TM2OutputsInTime M.tm (x.map M.inputAlphabet.invFun)
    (some (y.map M.outputAlphabet.invFun)) t)

theorem main : ∀ δ R : ℚ, 0 < δ → δ < 1 / 2 → 0 < R → (R : ℝ) < 1 - H2 δ → ∃ (enc dec :
    Turing.TM2ComputableAux Bool Bool) (K : ℝ) (b : ℕ) (N : ℕ → ℕ) (code : List Bool → List Bool),
    (∀ s, Finite (enc.tm.Γ s)) ∧ (∀ s, Finite (dec.tm.Γ s)) ∧ 0 < K ∧ 1 ≤ b ∧ ∀ m : ℕ, 1 ≤ m → m ≤ N
    m ∧ (R : ℝ) * (N m : ℝ) ≤ (m : ℝ) ∧ (∀ x x' : List Bool, x.length = m → x'.length = m → code x =
    code x' → x = x') ∧ (∀ x : List Bool, x.length = m → (code x).length = N m ∧ Runs enc x (code x)
    ⌊K * ((m : ℝ) + 1) ^ b⌋₊) ∧ ∀ y : List Bool, y.length = N m → ∃ L : List (List Bool), L.Nodup ∧
    (∀ x, x ∈ L ↔ x.length = m ∧ dist (code x) y ≤ ⌊(δ : ℝ) * (N m : ℝ)⌋₊) ∧ Runs dec
    (List.replicate m true ++ [false] ++ y) L.flatten ⌊K * ((N m : ℝ) + 1) ^ b⌋₊ := by sorry

end OMA.S_tcs500_1012_explicit_binary_codes_with_efficient_lis_c2
