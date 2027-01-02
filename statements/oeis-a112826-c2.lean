-- corrects: oeis-a112826
import Mathlib

/-!
# A112826: even numbers that are never a Goldbach gap

Source: https://oeis.org/A112826 (Robert G. Wilson v, 2005), comment: "It is conjectured that there does not
exist a Goldbach partition yielding a Goldbach "gap" of n as defined, for n=58,62,82,.... These are the
even numbers that do not appear in A112824."

**What was wrong.** The first edition asked for one pair p + q = N with q ≤ N/2 and took q - p in the natural
numbers. This forces p ≥ q, so the gap was always 0 and the claim was empty.

**What changed.** The gap is q - p, where p and q come from two different partitions of N, as in the program
of the source: p is the least prime with N - p prime, and q is the greatest prime with q ≤ N/2 and N - q
prime.

Notes.
* p ≤ q always holds, so the subtraction is exact. It is written as q = p + m.
* If N had no Goldbach partition it would have no gap. Goldbach's conjecture is not assumed.
* The list is the 52 terms of the source. A computer run over the even N from 4 to
  6 * 10^7 found none of them as a gap. Every other even number up to 412 is the gap of some N ≤ 872.
-/

namespace OMA.S_oeis_a112826_c2

/-- `m` is the Goldbach gap of `N`: the greatest prime `q ≤ N / 2` with `N - q` prime, minus the least
prime `p ≤ N / 2` with `N - p` prime. -/
def IsGoldbachGap (N m : ℕ) : Prop :=
  ∃ p q : ℕ,
    IsLeast {r : ℕ | r ≤ N / 2 ∧ r.Prime ∧ (N - r).Prime} p ∧
    IsGreatest {r : ℕ | r ≤ N / 2 ∧ r.Prime ∧ (N - r).Prime} q ∧
    q = p + m

/-- The 52 terms of A112826 listed in the source. -/
def terms : Finset ℕ :=
  {58, 62, 82, 88, 108, 112, 114, 116, 118, 122, 130, 140, 148, 152, 162, 182, 184, 196, 198, 200,
    202, 212, 214, 218, 240, 242, 244, 250, 254, 256, 258, 262, 272, 282, 284, 292, 296, 298, 316,
    320, 322, 332, 336, 340, 358, 362, 366, 382, 394, 400, 410, 412}

/-- No even number has one of these 52 values as its Goldbach gap. -/
theorem main :
    ∀ m ∈ terms, ∀ N : ℕ, Even N → 4 ≤ N → ¬ IsGoldbachGap N m := by sorry

end OMA.S_oeis_a112826_c2
