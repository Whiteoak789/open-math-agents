-- corrects: mo-451503-c2
import Mathlib

/-!
Asymptotic volume of intersection of n-ball and a cube,
https://mathoverflow.net/questions/451503

The previous edition `mo-451503-c2` only proved non-asymptotic two-sided volume bounds
for `S n c = [c/√n, 1]ⁿ ∩ B` without deriving an asymptotic formula as `n → ∞`.
This edition `mo-451503-c3` reuses the set definition `S` from `mo-451503-c2` and states
the exact asymptotic formula `V_n(c) ~ A_n(c)` as `n → ∞` for every `c ∈ (0, 1)`.

For each `c ∈ (0, 1)`, let `lam > 0` be the unique positive solution of the saddle-point
equation `∫_{y > c} (y² - 1) exp(-lam * y²) dy = 0`, equivalently the unique minimizer on
`(0, ∞)` of `Z(lam) * exp(lam)` where `Z(lam) = ∫_{y > c} exp(-lam * y²) dy` (with `t = √(2 * lam)`,
`Z(lam) * exp(lam) = √(2π) * Φ(c * t) * t⁻¹ * exp(t²/2)`). Writing
`σsq = (3 - c² - 2 * lam * (1 - c²)) / (2 * lam)` for the variance of `Y²` under the
tilted Gaussian density proportional to `exp(-lam * y²)` on `(c, ∞)`, the Lebesgue volume
of `S n c` satisfies
  `vol(S n c) ~ (Z * exp(lam))ⁿ / ((√n)ⁿ * lam * √(2π * σsq * n))`  as `n → ∞`.
-/

namespace OMA.S_mo_451503_c3

open MeasureTheory

/-- The intersection `[c/√n, 1]ⁿ ∩ B` in `ℝⁿ` (`Fin n → ℝ`), reused from `mo-451503-c2`. -/
def S (n : ℕ) (c : ℝ) : Set (Fin n → ℝ) :=
  {x | (∀ i, c / Real.sqrt n ≤ x i ∧ x i ≤ 1) ∧ ∑ i, x i ^ 2 ≤ 1}

theorem main :
    ∀ c : ℝ, 0 < c → c < 1 →
      ∃ lam : ℝ, 0 < lam ∧
        (∀ lam' : ℝ, 0 < lam' →
          ((∫ y in Set.Ioi c, (y ^ 2 - 1) * Real.exp (-lam' * y ^ 2)) = 0 ↔ lam' = lam)) ∧
        (∀ lam' : ℝ, 0 < lam' →
          (∫ y in Set.Ioi c, Real.exp (-lam * y ^ 2)) * Real.exp lam ≤
            (∫ y in Set.Ioi c, Real.exp (-lam' * y ^ 2)) * Real.exp lam') ∧
        let Z := ∫ y in Set.Ioi c, Real.exp (-lam * y ^ 2)
        let σsq := (3 - c ^ 2 - 2 * lam * (1 - c ^ 2)) / (2 * lam)
        0 < Z ∧ 0 < σsq ∧
        (∀ n : ℕ, volume (S n c) ≠ ⊤) ∧
        Filter.Tendsto
          (fun n : ℕ =>
            (volume (S n c)).toReal /
              ((Z * Real.exp lam) ^ n /
                (Real.sqrt n ^ n * lam * Real.sqrt (2 * Real.pi * σsq * n))))
          Filter.atTop (nhds 1) := by sorry

end OMA.S_mo_451503_c3
