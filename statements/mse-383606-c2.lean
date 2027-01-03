-- corrects: mse-383606
import Mathlib

/-!
# Verification versus deterministic decision time

Source: https://math.stackexchange.com/questions/383606

Use the decision formulation in the answer, NTIME(n^s) ⊄ DTIME(n^(st))
for positive s,t. As in the original formalization by @eltociear, use
Mathlib's stack machines and a fresh separator between the two bit strings.
All stack alphabets are finite.

A halting configuration clears the input stack. Requiring that for arbitrarily
long witnesses in time depending only on the instance made even a constant
verifier impossible. Here both the correctness test and the existential
quantifier use the same O(n^s) certificate bound. The verifier's time
constant is independent of the certificate length constant.
-/

namespace OMA.S_mse_383606_c2

open Turing

abbrev Bits := List Bool

def encode (x y : Bits) : List (Option Bool) :=
  x.map some ++ (none :: y.map some)

def budget (k c : ℕ) (x : Bits) : ℕ := c * (x.length + 1) ^ k

def runs {α : Type} (M : TM2ComputableAux α Bool) (w : List α) (b : Bool) (t : ℕ) : Prop :=
  Nonempty (TM2OutputsInTime M.tm (w.map M.inputAlphabet.invFun)
    (some [M.outputAlphabet.invFun b]) t)

def verifiable (s : ℕ) (L : Bits → Bool) : Prop :=
  ∃ (M : TM2ComputableAux (Option Bool) Bool) (R : Bits → Bits → Bool) (b c : ℕ),
    (∀ i, Finite (M.tm.Γ i)) ∧ 0 < b ∧ 0 < c ∧
    (∀ x y : Bits, y.length ≤ budget s b x →
      runs M (encode x y) (R x y) (budget s c x)) ∧
    ∀ x : Bits, L x = true ↔ ∃ y : Bits, y.length ≤ budget s b x ∧ R x y = true

def decidableWithin (k : ℕ) (L : Bits → Bool) : Prop :=
  ∃ (M : TM2ComputableAux Bool Bool) (c : ℕ), (∀ i, Finite (M.tm.Γ i)) ∧
    0 < c ∧ ∀ x : Bits, runs M x (L x) (budget k c x)

theorem main :
    ∀ s t : ℕ, 0 < s → 0 < t →
      ∃ L : Bits → Bool, verifiable s L ∧ ¬ decidableWithin (s * t) L := by sorry

end OMA.S_mse_383606_c2
