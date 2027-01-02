-- corrects: arxiv-2112.03567
import Mathlib

/-!
# Octant walks with rational first exponents and an irrational later one

Source: https://arxiv.org/abs/2112.03567 (version 1), Section 1, paragraph "Dimension 3": "does
there exist an octant walk model such that the associated excursion sequence admits the asymptotics
(1) with" α_1, ..., α_{p-1} rational and α_p irrational? Here (1) is
e(P, Q; n) = ρ^n (K_1 n^{α_1} + ... + K_p n^{α_p} + o(n^{α_p})) with nonzero constants K_i.

**What was wrong.** The statement said that j π / β + k is irrational if and only if π / β is. This
is a trivial fact on irrational numbers.

**What changed.** The existence of such an octant walk model is stated.

Notes.
* A model is a finite set S of steps in ℤ³. The number e(P, Q; n) counts the walks of n steps from
  P to Q with all steps in S and all points in the octant of the points with coordinates ≥ 0.
* `walks S Q n P` is this number. It is computed by the first step.
* The number of terms is p = m + 1 with m ≥ 1. For p = 1 the exponent would be the first one, and
  models with an irrational first exponent are known. The abstract asks for p = 2. Larger p are
  also allowed, as in the source.
* The exponents decrease strictly, as in an asymptotic expansion.
* The expansion is for all n that tend to infinity. So a model with e(P, Q; n) = 0 for all odd n is
  not an example.
* The source proves that the analogous claim holds for the heat kernel of some cone in dimension 3.
  It conjectures that there is no such model in dimension 2. It asks the question of the octant
  without giving the expected answer. The positive answer is stated.
-/

namespace OMA.S_arxiv_2112_03567_c2

open Filter Asymptotics

/-- The number of walks of n steps from P to Q, with steps in S, that stay in the octant (P itself
is supposed to be in the octant). -/
def walks (S : Finset (Fin 3 → ℤ)) (Q : Fin 3 → ℤ) : ℕ → (Fin 3 → ℤ) → ℕ
  | 0, P => if P = Q then 1 else 0
  | n + 1, P => ∑ s ∈ S, if ∀ i, 0 ≤ P i + s i then walks S Q n (P + s) else 0

/-- There is an octant walk model for which the number of excursions has an asymptotic expansion
with rational exponents, except for the last one, which is irrational and is not the first. -/
theorem main : ∃ (S : Finset (Fin 3 → ℤ)) (P Q : Fin 3 → ℤ), (∀ i, 0 ≤ P i) ∧ (∀ i, 0 ≤ Q i) ∧
    ∃ (m : ℕ) (ρ : ℝ) (K α : Fin (m + 1) → ℝ), 1 ≤ m ∧ 0 < ρ ∧ (∀ i, K i ≠ 0) ∧ StrictAnti α ∧
      (∀ i : Fin m, ∃ q : ℚ, α i.castSucc = (q : ℝ)) ∧ Irrational (α (Fin.last m)) ∧
      (fun n : ℕ => (walks S Q n P : ℝ) / ρ ^ n - ∑ i, K i * (n : ℝ) ^ α i)
        =o[atTop] fun n : ℕ => (n : ℝ) ^ α (Fin.last m) := by
  sorry

end OMA.S_arxiv_2112_03567_c2
