-- corrects: arxiv-2402.00648
import Mathlib

/-!
# Euclidean distance degrees of the resectioning varieties

Source: https://arxiv.org/abs/2402.00648 (v2), Section 7.3, Conjecture 7.6, parts 2 to 6, with
Definition 6.1: for n generic points X_i of P^N, the resectioning variety R_n^{N,h} is the closed
image of C ↦ (C X_1, ..., C X_n), where C is a matrix with h + 1 rows and N + 1 columns up to
scale. The conjecture gives the number of complex critical points of the squared distance from a
generic point of (R^h)^n to the affine part of this variety:
* 12 n^2 - 84 n + 147 for (N, h) = (2, 2) and n ≥ 5;
* 15/2 n^2 - 115/2 n + 108 for (N, h) = (2, 1) and n ≥ 6;
* 88/3 n^3 - 400 n^2 + 5456/3 n - 2756 for (N, h) = (3, 3) and n ≥ 6;
* 80/3 n^3 - 368 n^2 + 5068/3 n - 2580 for (N, h) = (3, 2) and n ≥ 6 (camera resectioning);
* 21/2 n^3 - 317/2 n^2 + 793 n - 1312 for (N, h) = (3, 1) and n ≥ 8.

**What was wrong.** Only part 1 of the conjecture, the smallest case (N, h) = (1, 1), was stated.

**What changed.** The five other parts of Conjecture 7.6 are stated.

Notes.
* The points X_i are taken in the affine chart with last coordinate 1, and the camera image
  C X_i is divided by its last coordinate. Generic means outside the zero set of a nonzero
  polynomial in the coordinates of the X_i and of the data points y_i.
* A critical point is a matrix C up to scale, of full rank h + 1, such that no C X_i has last
  coordinate 0 and the differential of the sum of the squares of C X_i - y_i is 0 at C. The
  differential is written with the quotient rule. The matrices of lower rank and the boundary
  points of the closure form a smaller set, which a generic data point avoids.
* The property does not change when C is multiplied by a nonzero number, so it can be tested on
  any representative.
-/

namespace OMA.S_arxiv_2402_00648_c2

/-- Coordinate `a` of the matrix `C` applied to the point with affine coordinates `x`. -/
noncomputable def img {N h : ℕ} (C : Matrix (Fin (h + 1)) (Fin (N + 1)) ℂ) (x : Fin N → ℝ)
    (a : Fin (h + 1)) : ℂ :=
  ∑ j : Fin N, C a j.castSucc * (x j : ℂ) + C a (Fin.last N)

/-- `C` is a critical point of the sum of the squared distances from the images of the points
`X i` to the data points `y i`. -/
def IsCritical {N h n : ℕ} (X : Fin n → Fin N → ℝ) (y : Fin n → Fin h → ℝ)
    (C : Matrix (Fin (h + 1)) (Fin (N + 1)) ℂ) : Prop :=
  C.rank = h + 1 ∧ (∀ i, img C (X i) (Fin.last h) ≠ 0) ∧
    ∀ V : Matrix (Fin (h + 1)) (Fin (N + 1)) ℂ,
      ∑ i : Fin n, ∑ a : Fin h,
        (img C (X i) a.castSucc / img C (X i) (Fin.last h) - (y i a : ℂ)) *
          ((img V (X i) a.castSucc * img C (X i) (Fin.last h) -
            img C (X i) a.castSucc * img V (X i) (Fin.last h)) /
              img C (X i) (Fin.last h) ^ 2) = 0

/-- For generic points and generic data, the number of critical points up to scale is `D`. -/
def HasEDDegree (N h n : ℕ) (D : ℚ) : Prop :=
  ∃ p : MvPolynomial ((Fin n × Fin N) ⊕ (Fin n × Fin h)) ℝ, p ≠ 0 ∧
    ∀ (X : Fin n → Fin N → ℝ) (y : Fin n → Fin h → ℝ),
      MvPolynomial.eval (Sum.elim (fun q : Fin n × Fin N => X q.1 q.2)
        (fun q : Fin n × Fin h => y q.1 q.2)) p ≠ 0 →
        {P : Projectivization ℂ (Matrix (Fin (h + 1)) (Fin (N + 1)) ℂ) |
          IsCritical X y P.rep}.Finite ∧
        ({P : Projectivization ℂ (Matrix (Fin (h + 1)) (Fin (N + 1)) ℂ) |
          IsCritical X y P.rep}.ncard : ℚ) = D

/-- Conjecture 7.6 of the source, parts 2 to 6. -/
theorem main :
    (∀ n : ℕ, 5 ≤ n → HasEDDegree 2 2 n (12 * n ^ 2 - 84 * n + 147)) ∧
    (∀ n : ℕ, 6 ≤ n → HasEDDegree 2 1 n (15 / 2 * n ^ 2 - 115 / 2 * n + 108)) ∧
    (∀ n : ℕ, 6 ≤ n → HasEDDegree 3 3 n (88 / 3 * n ^ 3 - 400 * n ^ 2 + 5456 / 3 * n - 2756)) ∧
    (∀ n : ℕ, 6 ≤ n → HasEDDegree 3 2 n (80 / 3 * n ^ 3 - 368 * n ^ 2 + 5068 / 3 * n - 2580)) ∧
    (∀ n : ℕ, 8 ≤ n → HasEDDegree 3 1 n
      (21 / 2 * n ^ 3 - 317 / 2 * n ^ 2 + 793 * n - 1312)) := by sorry

end OMA.S_arxiv_2402_00648_c2
