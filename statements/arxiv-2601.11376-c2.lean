-- corrects: arxiv-2601.11376
import Mathlib

/-!
# Bounds for the approximation gain and for the power gain of abc-triples

Source: https://arxiv.org/abs/2601.11376 (version 3), Section 5.2, Conjecture 5.5: "For every triple
(a, b, c) of coprime positive integers with a + b = c and a < b < c, in de Weger's normalization of
the real gains," A(a, b, c) < 3/2 and P(a, b, c) < 3.

**What was wrong.** The old statement was for the convergents p/q of a cubic root only. Version 3 of
the source proves this case (Theorem 5.4).

**What changed.** The conjecture for all abc-triples is stated.

Notes.
* The source, before Conjecture 5.5: for d ≥ 2 write b = β^d b' and c = γ^d c' with β and γ as
  large as possible, and put rrad_d = a β b' γ c'. Then A_d = log c / log rrad_d and
  P_d = log rrad_d / log rad(a b c). Finally A is the maximum of the A_d, and P is the minimum of
  the P_d, over all d ≥ 2.
* A < 3/2 means c² < rrad_d³ for all d ≥ 2. P < 3 means rrad_d < rad(a b c)³ for some d ≥ 2. For
  large d the number rrad_d does not change any more, so the maximum and the minimum exist. All
  the logarithms are positive, because a < b gives a b c ≥ 6.
* The condition a < b excludes only the triple (1, 1, 2) and the choice of the order.
* A program checked all triples with c ≤ 2500 and d ≤ 11. For the triple (2, 3^10 · 109, 23^5) it
  gives A = 1.4628 and P = 1.1142, as in the source.
* A later preprint (arXiv:2612.26442, one author in common) says that it leaves the pointwise
  bound for A unresolved. An asymptotic abc theorem does not decide all triples.
-/

namespace OMA.S_arxiv_2601_11376_c2

/-- The largest t such that t^d divides m, for m ≥ 1. -/
def rootPart (d m : ℕ) : ℕ := Nat.findGreatest (fun t => t ^ d ∣ m) m

/-- The number β b', if m = β^d b' with β as large as possible. -/
def reduced (d m : ℕ) : ℕ := rootPart d m * (m / rootPart d m ^ d)

/-- The number rrad_d(a, b, c) = a β b' γ c' of the source. -/
def rrad (d a b c : ℕ) : ℕ := a * reduced d b * reduced d c

/-- The radical: the product of the primes that divide m. -/
def radical (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

/-- The approximation gain is less than 3/2 and the power gain is less than 3. -/
theorem main : ∀ a b c : ℕ, 0 < a → a < b → a + b = c → Nat.Coprime a b →
    (∀ d : ℕ, 2 ≤ d → c ^ 2 < rrad d a b c ^ 3) ∧
      ∃ d : ℕ, 2 ≤ d ∧ rrad d a b c < radical (a * b * c) ^ 3 := by
  sorry

end OMA.S_arxiv_2601_11376_c2
