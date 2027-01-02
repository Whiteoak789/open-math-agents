-- corrects: arxiv-2609.31330
import Mathlib

/-!
# The reduced cubic-residue matrices of curves with a 3-torsion point are equidistributed

Source: https://arxiv.org/abs/2609.31330 (version 1), Section 4, Conjecture 4.1: "Fix integers t
and m with m ≥ 0 and m + t ≥ 0. Then for every matrix M" of size (m + t) × m over the field with 3
elements, the proportion of the curves E_{A,B} of height at most X in the family 𝓔^mat_{t,m} with
M'_{A,B} = M tends to 3^(-m(m+t)) as X → ∞.

**What was wrong.** The statement was Lemma 3.5 of the source, the classical criterion for cubic
residues. Neither the matrices nor their distribution appeared.

**What changed.** Conjecture 4.1 is stated, with the matrix M'_{A,B} of Definitions 3.6 and 3.8.

Notes.
* E_{A,B} is the curve y² + Axy + By = x³, with B > 0 and with no prime p such that p ∣ A and
  p³ ∣ B (Section 2.1). Its height is max(|A|³, B). So the curves are counted as pairs (A, B).
* The family 𝓔^mat_{t,m}: neither B nor A³ - 27B is a rational cube, 3 ∤ AB, ω(B) = m + 1, and the
  global Selmer ratio is 3^(t - 2). By Corollary 2.11 the last condition says that A³ - 27B has
  exactly m + t prime divisors that are 1 modulo 3. Here l is m + t, so l and m are any natural
  numbers. An integer is a rational cube if and only if it is the cube of an integer, and
  A³ - 27B ≠ 0 follows from the first condition.
* The columns of M_{A,B} belong to the primes p dividing B, and the rows to the primes q that are 1
  modulo 3 and divide A³ - 27B. In both orders the common ones come first (Section 3.3), and both
  parts are increasing.
* If q divides B, the entry is 2 log((B / q^v) / q)₃ for p = q and log(p^v / q)₃ for p ≠ q, where v
  is the exponent of q in B. If q does not divide B, it is log(p / q)₃.
* The symbol (a / q)₃ is a^((q - 1) / 3) in ZMod q. Its values are 1, ω, ω² with ω < ω² as elements
  of {1, ..., q - 1} (Remark 3.4), and log sends them to 0, 1, 2.
* M'_{A,B} is M_{A,B} without the column of the last p for which the exponent of p in B is not
  divisible by 3 (Definition 3.8).
* If l = 0 or m = 0 there is one matrix and the limit is 1.
* In a program with these definitions, M_{A,B} kills the vector of the exponents of B (Lemma 2.6 and
  Theorem 3.7) for 60000 random curves, among them 18654 with a common prime.
-/

namespace OMA.S_arxiv_2609_31330_c2

open Filter Topology

/-- The logarithm of the restricted cubic residue symbol of a modulo a prime q that is 1 modulo 3
and does not divide a. -/
def cubicLog (q a : ℕ) : ZMod 3 :=
  if (a : ZMod q) ^ ((q - 1) / 3) = 1 then 0
  else if ((a : ZMod q) ^ ((q - 1) / 3)).val < (((a : ZMod q) ^ ((q - 1) / 3)) ^ 2).val then 1
  else 2

/-- The primes that are 1 modulo 3 and divide A³ - 27B. -/
def rowPrimes (A : ℤ) (B : ℕ) : Finset ℕ :=
  (A ^ 3 - 27 * (B : ℤ)).natAbs.primeFactors.filter fun q => q % 3 = 1

/-- The primes that are 1 modulo 3 and divide both B and A³ - 27B. -/
def commonPrimes (A : ℤ) (B : ℕ) : Finset ℕ :=
  (rowPrimes A B).filter fun q => q ∣ B

/-- The primes q₁, ..., q_l of the rows, in the order of the source. -/
def rows (A : ℤ) (B : ℕ) : List ℕ :=
  (commonPrimes A B).sort (· ≤ ·) ++ (rowPrimes A B \ commonPrimes A B).sort (· ≤ ·)

/-- The primes p₁, ..., p_n of the columns, in the order of the source. -/
def cols (A : ℤ) (B : ℕ) : List ℕ :=
  (commonPrimes A B).sort (· ≤ ·) ++ (B.primeFactors \ commonPrimes A B).sort (· ≤ ·)

/-- The columns that are left when the last column whose exponent is not divisible by 3 is
deleted. -/
def reducedCols (A : ℤ) (B : ℕ) : List ℕ :=
  ((cols A B).reverse.eraseP fun p => decide (¬ 3 ∣ padicValNat p B)).reverse

/-- The entry of the cubic-residue matrix in the row of q and the column of p. -/
def entry (B q p : ℕ) : ZMod 3 :=
  if q ∣ B then
    if p = q then 2 * cubicLog q (B / q ^ padicValNat q B)
    else cubicLog q (p ^ padicValNat q B)
  else cubicLog q p

/-- The pairs (A, B) of the curves of the family with m + 1 primes dividing B and l rows. -/
def family (l m : ℕ) : Set (ℤ × ℕ) :=
  {c | 0 < c.2 ∧ (∀ p : ℕ, p.Prime → (p : ℤ) ∣ c.1 → ¬ p ^ 3 ∣ c.2) ∧
    (¬ ∃ b : ℤ, b ^ 3 = (c.2 : ℤ)) ∧ (¬ ∃ b : ℤ, b ^ 3 = c.1 ^ 3 - 27 * (c.2 : ℤ)) ∧
    ¬ (3 : ℤ) ∣ c.1 * (c.2 : ℤ) ∧
    c.2.primeFactors.card = m + 1 ∧ (rowPrimes c.1 c.2).card = l}

/-- The height max(|A|³, B). -/
def height (c : ℤ × ℕ) : ℕ := max (c.1.natAbs ^ 3) c.2

/-- The reduced cubic-residue matrix of (A, B) is M. -/
def HasReducedMatrix {l m : ℕ} (c : ℤ × ℕ) (M : Matrix (Fin l) (Fin m) (ZMod 3)) : Prop :=
  ∀ (i : Fin l) (j : Fin m),
    M i j = entry c.2 ((rows c.1 c.2).getD i 0) ((reducedCols c.1 c.2).getD j 0)

/-- Every l × m matrix over the field with 3 elements is the reduced matrix of the same proportion
of the curves of the family, in the limit. -/
theorem main : ∀ (l m : ℕ) (M : Matrix (Fin l) (Fin m) (ZMod 3)),
    Tendsto (fun X : ℕ =>
      (Set.ncard {c : ℤ × ℕ | c ∈ family l m ∧ height c ≤ X ∧ HasReducedMatrix c M} : ℝ) /
        (Set.ncard {c : ℤ × ℕ | c ∈ family l m ∧ height c ≤ X} : ℝ))
      atTop (𝓝 ((1 / 3 : ℝ) ^ (l * m))) := by
  sorry

end OMA.S_arxiv_2609_31330_c2
