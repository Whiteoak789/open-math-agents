-- corrects: arxiv-2010.07521
import Mathlib

/-!
# Log-concavity for hyperelliptic Hodge integrals

Source: https://arxiv.org/abs/2010.07521 (v1), A. Afandi, Polynomiality of ℤ₂ Hurwitz-Hodge
Integrals, Section 6, Conjecture 2: "Let c_{i,k} and c̃_{i,k} be the integers defined in Equations
20 and 21. Then 1. The integers c_{i,k} and c̃_{i,k} are ≥ 0. 2. For fixed i, the sequences
{c_{i,k}}_{k≥0} and {c̃_{i,k}}_{k≥0} are log-concave."

**What was wrong.** The first statement was Lemma 4 of the source, a standard binomial identity,
which is proved there. It has no Hodge integral and no log-concavity.

**What changed.** Conjecture 2 is stated, for the numbers given by the recursions of the source.

Notes.
* For i = (i₁, ..., i_n), D i g is the integral of ψ^(2g-1-|i|) λ_{i₁} ⋯ λ_{i_n} over the space of
  hyperelliptic curves of genus g with 2g + 2 marked Weierstrass points, and d i g is the integral
  of ψ^(2g-|i|) λ_{i₁} ⋯ λ_{i_n} with two more conjugate marked points. In the source they are
  written D_{i,2g+2} and d_{i,2g+2}.
* Mathlib has no moduli spaces of curves. Theorem 1 of the source says that recursions determine all
  these numbers. `IsHodgeSystem` has these recursions: the initial values 1/2; the vanishing for
  reasons of dimension and rank; Theorem 5, equations (10) and (11), with k = 0; and, for
  |i| = 2g - 1, equation (12) with the contributions computed in Section 3.3, here multiplied out
  and for any place j with i_j > 0 in the role of the last place.
* Genus 0 is a convention of the recursions: D and d are 1/2 for i = 0, and 0 for i ≠ 0.
* By (20), 2^(|i|+1) D i g is the sum over k of c_{i,k} times the binomial coefficient (g over k).
  So c_{i,k} is the k-th finite difference at g = 0, which is `newton`.
* The formulas below were run on a computer. They give the values of the tables in the appendix of
  the source that were compared (for instance 27/8 for λ₁λ₂λ₄ and g = 4), and the conjecture holds
  for all i with |i| at most 9.
-/

namespace OMA.S_arxiv_2010_07521_c2

/-- The multi-indices `l` with `l ≤ i` at each place. -/
def below {n : ℕ} (i : Fin n → ℕ) : Finset (Fin n → ℕ) :=
  Fintype.piFinset fun x => Finset.range (i x + 1)

/-- The sum of the entries. -/
def size {n : ℕ} (i : Fin n → ℕ) : ℕ := ∑ x, i x

/-- The right side of (10) with `k = 0`. -/
def recD {n : ℕ} (D d : (Fin n → ℕ) → ℕ → ℚ) (i : Fin n → ℕ) (g : ℕ) : ℚ :=
  2 * ∑ h ∈ Finset.range g, ∑ l ∈ below i,
      (-1) ^ size l * ((2 * g - 1).choose (2 * h + 1) : ℚ) * d (i - l) (g - 1 - h) * d l h
    - 2 * ∑ h ∈ Finset.Ico 1 g, ∑ l ∈ below i,
      (-1) ^ size l * ((2 * g - 1).choose (2 * h) : ℚ) * D (i - l) (g - h) * D l h

/-- The right side of (11) with `k = 0`. -/
def recd {n : ℕ} (D d : (Fin n → ℕ) → ℕ → ℚ) (i : Fin n → ℕ) (g : ℕ) : ℚ :=
  2 * ∑ h ∈ Finset.range g, ∑ l ∈ below i,
      (-1) ^ size l * ((2 * g).choose (2 * h + 1) : ℚ) * D (i - l) (g - h) * D l h
    - 2 * ∑ h ∈ Finset.range g, ∑ l ∈ below i,
      (-1) ^ size l * ((2 * g).choose (2 * h + 2) : ℚ) * d (i - l) (g - 1 - h) * d l h

/-- The contributions to (12) of the graphs with one vertex of positive genus. -/
def pureOne {n : ℕ} (D d : (Fin n → ℕ) → ℕ → ℚ) (i : Fin n → ℕ) (g : ℕ) (j : Fin n) : ℚ :=
  ∑ r ∈ Finset.Icc 1 (i j),
    ((((g - i j + r).choose (r + 1) : ℚ) + ((g - i j + r).choose r : ℚ) / 2) *
        D (Function.update i j (i j - r)) g
      - (2 * (g : ℚ) + 1) * ((g - i j + r).choose (r + 1) : ℚ) *
        d (Function.update i j (i j - r)) (g - 1))

/-- The contributions to (12) of the graphs with two vertices of positive genus; `c` is the degree
at the place `j`, which is `i j` or `i j + 1`, and `w` is the weight. -/
def pureTwo {n : ℕ} (D d : (Fin n → ℕ) → ℕ → ℚ) (i : Fin n → ℕ) (g : ℕ) (j : Fin n) (c : ℕ)
    (w : ℚ) : ℚ :=
  ∑ l ∈ below (Function.update i j c), ∑ r ∈ Finset.range (c - l j + 1),
    (-1) ^ size l *
      (w * ∑ h ∈ Finset.Ico 1 g, ((2 * g + 1).choose (2 * h) : ℚ) *
          ((g - h + r - (c - l j)).choose r : ℚ) *
          D (Function.update (i - l) j (c - l j - r)) (g - h) * D l h
        - 2 * ∑ h ∈ Finset.Ico 1 (g - 1), ((2 * g + 1).choose (2 * h + 1) : ℚ) *
          ((g - 1 - h + r - (c - l j)).choose r : ℚ) *
          d (Function.update (i - l) j (c - l j - r)) (g - 1 - h) * d l h)

/-- The recursions of the source, which determine all the values `D i g` and `d i g`. -/
structure IsHodgeSystem {n : ℕ} (D d : (Fin n → ℕ) → ℕ → ℚ) : Prop where
  initial : ∀ g, D 0 g = 1 / 2 ∧ d 0 g = 1 / 2
  vanish : ∀ i g, i ≠ 0 → (2 * g ≤ size i ∨ ∃ x, g < i x) → D i g = 0 ∧ d i g = 0
  descendent : ∀ i g, i ≠ 0 → (∀ x, i x ≤ g) → size i + 2 ≤ 2 * g → D i g = recD D d i g
  descendent' : ∀ i g, i ≠ 0 → (∀ x, i x ≤ g) → size i + 1 ≤ 2 * g → d i g = recd D d i g
  noPsi : ∀ i g, (∀ x, i x ≤ g) → size i + 1 = 2 * g → ∀ j, 0 < i j →
    (i j : ℚ) * D i g =
      pureOne D d i g j + pureTwo D d i g j (i j) 1 + pureTwo D d i g j (i j + 1) 2

/-- The coefficient of the binomial polynomial `(g over k)` in the function `f` of `g`. -/
def newton (f : ℕ → ℚ) (k : ℕ) : ℚ :=
  ∑ m ∈ Finset.range (k + 1), (-1) ^ (k - m) * (k.choose m : ℚ) * f m

/-- The sequence has no negative term and is log-concave. -/
def LogConcave (c : ℕ → ℚ) : Prop :=
  (∀ k, 0 ≤ c k) ∧ ∀ k, c k * c (k + 2) ≤ c (k + 1) ^ 2

theorem main : ∀ (n : ℕ) (D d : (Fin n → ℕ) → ℕ → ℚ), IsHodgeSystem D d → ∀ i : Fin n → ℕ,
    LogConcave (newton fun g => 2 ^ (size i + 1) * D i g) ∧
    LogConcave (newton fun g => 2 ^ (size i + 1) * d i g) := by
  sorry

end OMA.S_arxiv_2010_07521_c2
