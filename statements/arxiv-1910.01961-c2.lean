-- corrects: arxiv-1910.01961
import Mathlib

/-!
# On p-adic expansions of Ramanujan-like series

Source: https://arxiv.org/abs/1910.01961 (version 1): "we conjecture the p-adic expansion identity",
equations (1) and (5), and Examples 1 to 4, equations (9), (12), (13), (17) and (21).

**What was wrong.** In Example 2 the term with the L-value was -(35/216) L₅(4 - p) p³ modulo p⁴, as
printed in (13). That congruence is false, for example for p = 11. It contradicts the form (12) of
the same expansion in the source, r₂ (5/p) p² + r₄ L₅,ₚ(2) p⁴ + r₅ L₅,ₚ(3) p⁵ + ..., in which
L₅,ₚ(3) comes with p⁵. The exponents in (13) are a misprint.

**What changed.** Only the third congruence. It now has p⁵, as in (12), and holds modulo p⁶. The
coefficient -35/216 is unchanged.

Notes.
* The ellipses in the source leave the higher terms unspecified. The finite congruences are used, in
  which the p-adic zeta and L-values are replaced by the classical values that are congruent to them
  modulo p: ζ(4 - p), L₅(4 - p), L₋₄(5 - p) and L₋₂₃(3 - p).
* L₅,ₚ(2) = 0, so there is no term with p⁴ in Example 2.
* The ranges of p keep the parameters and the ratios p-integral where this is required.
-/

namespace OMA.S_arxiv_1910_01961_c2

open scoped BigOperators

/-- The rational numbers x and y agree modulo p to the given p-adic order. -/
def PadicCongruence (p order : ℕ) (x y : ℚ) : Prop :=
  p^order ∣ (x-y).num.natAbs ∧ ¬ p ∣ (x-y).den

def rising (a : ℚ) (n : ℕ) : ℚ :=
  ∏ j ∈ Finset.range n, (a+j)

def hyper (p : ℕ) (num den : List ℚ) (z : ℚ) (factor : ℕ → ℚ) : ℚ :=
  ∑ j ∈ Finset.range p,
    (num.map fun a => rising a j).prod / (den.map fun a => rising a j).prod *
      z^j * factor j

/-- Euler's criterion for the Legendre symbol at an odd prime. -/
def symbol (a : ℤ) (p : ℕ) : ℤ :=
  if a % (p : ℤ) = 0 then 0
  else if a^((p-1)/2) % (p : ℤ) = 1 then 1 else -1

def bernoulliAt (k : ℕ) (x : ℚ) : ℚ :=
  ∑ j ∈ Finset.range (k+1), ((k.choose j : ℕ) : ℚ) * bernoulli j * x^(k-j)

/-- The value L(1−k,χ) from the generalized Bernoulli number for conductor f. -/
def specialL (χ : ℕ → ℤ) (f k : ℕ) : ℚ :=
  -((f : ℚ)^(k-1)) / k *
    ∑ a ∈ Finset.range f, (χ (a+1) : ℚ) * bernoulliAt k ((a+1 : ℕ) / (f : ℚ))

def L5 (k : ℕ) : ℚ := specialL (fun a => symbol a 5) 5 k

def Lneg4 (k : ℕ) : ℚ :=
  specialL (fun a => if a % 2 = 0 then 0 else if a % 4 = 1 then 1 else -1) 4 k

def Lneg23 (k : ℕ) : ℚ := specialL (fun a => symbol a 23) 23 k

def zetaAtFourSub (p : ℕ) : ℚ := - bernoulli (p-3) / ((p-3 : ℕ) : ℚ)

def base (p : ℕ) : ℚ :=
  hyper p (List.replicate 5 (1/2)) (List.replicate 5 1) (-1/4)
    fun n => 20*(n : ℚ)^2 + 8*n + 1

def exampleOne (p : ℕ) : ℚ :=
  hyper p [1/2, 1/6, 5/6] (List.replicate 3 1) (27/64)
    fun n => (74*(n : ℚ)+7)/(2*n+1)

def exampleTwo (p : ℕ) : ℚ :=
  hyper p [1/2, 1/3, 2/3, 1/6, 5/6] (List.replicate 5 1) (-1 / 80^3)
    fun n => 5418*(n : ℚ)^2 + 693*n + 29

def exampleThree (p : ℕ) : ℚ :=
  hyper p (List.replicate 7 (1/2)) (List.replicate 7 1) (1/64)
    fun n => 168*(n : ℚ)^3 + 76*(n : ℚ)^2 + 14*n + 1

def exampleFour (p : ℕ) : ℚ :=
  hyper p [1/8, 3/8, 5/8, 7/8] [1/2, 1, 1, 1] (-(2:ℚ)^14 / 23^4)
    fun n => (6970*(n : ℚ)^2 + 4037*n + 280)/(2*n+1)

theorem main :
    ∀ p : ℕ, p.Prime → 3 < p →
      -- Equations (1) and (5).
      PadicCongruence p 6 (base p) ((p : ℚ)^2 - (7/2) * zetaAtFourSub p * (p : ℚ)^5) ∧
      -- Equations (8) and (9).
      PadicCongruence p 4 (exampleOne p) (7 - (105/2) * zetaAtFourSub p * (p : ℚ)^3) ∧
      -- Example 2, equation (13) with the exponents of equation (12).
      (p ≠ 5 → PadicCongruence p 6 (exampleTwo p)
        (29 * (symbol 5 p : ℚ) * (p : ℚ)^2 - (35/216) * L5 (p-3) * (p : ℚ)^5)) ∧
      -- Equations (16) and (17).
      (6 ≤ p → PadicCongruence p 8 (exampleThree p)
        ((symbol (-4) p : ℚ) * (p : ℚ)^3 - 6 * Lneg4 (p-4) * (p : ℚ)^7)) ∧
      -- Equations (20) and (21).
      (p ≠ 23 → PadicCongruence p 4 (exampleFour p)
        (280 * (symbol (-23) p : ℚ) * p + 280 * Lneg23 (p-2) * (p : ℚ)^3)) := by
  sorry

end OMA.S_arxiv_1910_01961_c2
