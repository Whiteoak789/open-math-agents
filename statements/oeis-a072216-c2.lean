-- corrects: oeis-a072216
import Mathlib

/-!
# A072216 — Decimal reverse-and-add record holders

Source: https://oeis.org/A072216

The listed numbers are candidates. Each must reach a palindrome and win
against every convergent input of the same length, with ties going to the
smaller input. At least one addition is required, even for an initial palindrome.
There is no stopping cutoff in the statement.

Enumerating the 1–4 digit inputs with a 500-step search window gave 5, 89,
187, 1297. The eleven listed starts have first positive hitting times
2, 24, 23, 21, 55, 64, 96, 96, 98, 109, 149. The search leaves open whether
an unresolved trajectory could break a record. The entry calls n ≥ 3 conjectural.
-/

namespace OMA.S_oeis_a072216_c2

def rev (x : ℕ) : ℕ := Nat.ofDigits 10 (Nat.digits 10 x).reverse

def step (x : ℕ) : ℕ := x + rev x

def hit (x k : ℕ) : Prop :=
  0 < k ∧ rev (step^[k] x) = step^[k] x

def delay (x k : ℕ) : Prop :=
  hit x k ∧ ∀ j : ℕ, hit x j → k ≤ j

def record (n x : ℕ) : Prop :=
  (Nat.digits 10 x).length = n ∧
  ∃ k : ℕ, delay x k ∧
    ∀ y j : ℕ, (Nat.digits 10 y).length = n → delay y j →
      j < k ∨ (j = k ∧ x ≤ y)

def candidates : List ℕ :=
  [5, 89, 187, 1297, 10911, 150296, 9008299, 15002893, 140669390, 1005499526, 10087799570]

theorem main :
    ∀ i : Fin candidates.length, 3 ≤ i.val + 1 → record (i.val + 1) (candidates.get i) := by sorry

end OMA.S_oeis_a072216_c2
