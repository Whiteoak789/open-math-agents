-- corrects: arxiv-2509.02319
import Mathlib

/-!
# Counting rational points of weighted projective space by the weighted height

Source: https://arxiv.org/abs/2509.02319 (version 4), Section 8, Conjecture 1: "Let n ≥ 1, let
q = (q_0, ..., q_n) with gcd(q_0, ..., q_n) = 1, and let k be a number field of degree m. Then there
exist c = c_q(k) > 0 and an integer β_k(q) ≥ 0 such that Z°_h(WPⁿ_q(k), X) ∼ c X^(m q a(q))
(log X)^(β_k(q)), where Z°_h counts the points with all coordinates nonzero and Z_h(WPⁿ_q(k), X)
counts points with h_k ≤ X^m."

**What was wrong.** The statement was the criterion for the surjectivity of the Veronese map on
rational points, an elementary fact of the source. No counting function appeared.

**What changed.** Conjecture 1 is stated for every number field k.

Notes.
* Notation of the source: q (without index) is the least common multiple of the weights, n_i is
  q / q_i, and the Veronese map sends [x_i] to [x_i^(n_i)]. The weighted height h_k of (6) is
  H(x_0^(n_0), ..., x_n^(n_n))^(1/q), with the multiplicative height H over k, normalised by the
  local degrees (formula (7) of the source). `Height.mulHeight` is this H.
  So h_k ≤ X^m is the same as H ≤ X^(m q), which is used below.
* A point of WPⁿ_q(k) with all coordinates nonzero is the class of a tuple of nonzero elements of k
  modulo λ ⋆ x = (λ^(q_i) x_i). The source allows λ in the algebraic closure. If two tuples over k
  with nonzero coordinates differ by λ, then λ^(q_i) is in k for all i, so λ is in k because the
  gcd of the weights is 1. So λ in k is enough. A point is given below as the set of its tuples.
* a(q) is the value of the linear program (15): maximise ∑ c_g over the finite set T_q of the
  minimal nonzero elements of M_q, with c_g ≥ 0 and ∑ c_g g_i ≤ 1 for all i. Here M_q is the set
  of t ∈
  ℕ^(n+1) with min t_i = 0 and t_i ≡ t_j mod gcd(n_i, n_j), formula (14).
* The values printed in the source were recomputed: q a(q) = 12 for the weights (2, 3, 5), 6 for
  (1, 2, 3), 11 for (1, 2, 3, 5) and 12 for (2, 2, 3, 3). For the weights (1, ..., 1) one gets
  a = n + 1, the exponent of Schanuel's theorem.
* Theorem 1 of the source is the case k = ℚ. The case of pairwise coprime n_i is known for every k.
-/

namespace OMA.S_arxiv_2509_02319_c2

open Filter Topology

/-- The least common multiple of the weights. -/
noncomputable def total {n : ℕ} (w : Fin (n + 1) → ℕ) : ℕ := Finset.univ.lcm w

/-- The exponents n_i of the Veronese map. -/
noncomputable def expo {n : ℕ} (w : Fin (n + 1) → ℕ) (i : Fin (n + 1)) : ℕ := total w / w i

/-- The lifting set M_q. -/
def liftingSet {n : ℕ} (w : Fin (n + 1) → ℕ) : Set (Fin (n + 1) → ℕ) :=
  {t | (∃ i, t i = 0) ∧ ∀ i j, Nat.ModEq (Nat.gcd (expo w i) (expo w j)) (t i) (t j)}

/-- The set T_q of the minimal nonzero elements of M_q. -/
def minimalSet {n : ℕ} (w : Fin (n + 1) → ℕ) : Set (Fin (n + 1) → ℕ) :=
  {t | t ∈ liftingSet w ∧ t ≠ 0 ∧ ∀ s ∈ liftingSet w, s ≠ 0 → s ≤ t → s = t}

/-- The value a(q) of the linear program. -/
noncomputable def lpValue {n : ℕ} (w : Fin (n + 1) → ℕ) : ℝ :=
  sSup {r : ℝ | ∃ (S : Finset (Fin (n + 1) → ℕ)) (c : (Fin (n + 1) → ℕ) → ℝ),
    (∀ g ∈ S, g ∈ minimalSet w ∧ 0 ≤ c g) ∧
    (∀ i, ∑ g ∈ S, c g * (g i : ℝ) ≤ 1) ∧ r = ∑ g ∈ S, c g}

/-- The points of the weighted projective space over K with all coordinates nonzero and weighted
height at most X^m, where m is the degree of K. Each point is the set of its tuples over K. -/
noncomputable def points (K : Type) [Field K] [NumberField K] {n : ℕ} (w : Fin (n + 1) → ℕ)
    (X : ℝ) : Set (Set (Fin (n + 1) → K)) :=
  {p | ∃ x : Fin (n + 1) → K, (∀ i, x i ≠ 0) ∧
    Height.mulHeight (fun i => x i ^ expo w i) ≤ X ^ (Module.finrank ℚ K * total w) ∧
    p = {y | ∃ l : K, l ≠ 0 ∧ ∀ i, y i = l ^ w i * x i}}

/-- The number of points grows like c X^(m q a(q)) (log X)^β. -/
theorem main : ∀ (n : ℕ), 1 ≤ n → ∀ w : Fin (n + 1) → ℕ, (∀ i, 0 < w i) →
    Finset.univ.gcd w = 1 → ∀ (K : Type) [Field K] [NumberField K],
    ∃ (c : ℝ) (β : ℕ), 0 < c ∧
      Tendsto (fun X : ℝ => (Set.ncard (points K w X) : ℝ) /
        (X ^ ((Module.finrank ℚ K : ℝ) * (total w : ℝ) * lpValue w) * Real.log X ^ β))
        atTop (𝓝 c) := by
  sorry

end OMA.S_arxiv_2509_02319_c2
