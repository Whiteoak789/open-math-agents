-- corrects: oeis-a331814
import Mathlib

/-!
# A331814 — The Jungreis coefficient bound

Source: https://oeis.org/A331814

The previous table vanished past its last entry. Here b is specified by the
normalized Laurent expansion of the conformal map from |z| > 1 onto the
parameters whose critical orbit is unbounded. The coefficient of z is one.
HasSum requires actual convergence throughout that exterior domain.

Numerical check by formal inversion at infinity: put c = H(t)/t, H(0) = 1.
Starting at P = H, normalize each successive critical iterate by its leading
power of t. The update at doubled degree r is P ↦ P² + t^(r−1) H.
Setting the positive-degree coefficients below r to zero determines H
successively. Scaling [t^(n+1)]H by 2^(2n+1) gives all 28 listed integers,
beginning −1, 1, −8, 15, 0, −94, −512, 987.
-/

namespace OMA.S_oeis_a331814_c2

def exterior : Set ℂ := {z | 1 < ‖z‖}

def escaping : Set ℂ :=
  {c | ∀ R : ℝ, ∃ k : ℕ, R < ‖(fun w : ℂ => w ^ 2 + c)^[k] 0‖}

def jungreis (f : ℂ → ℂ) (b : ℕ → ℂ) : Prop :=
  Set.BijOn f exterior escaping ∧ DifferentiableOn ℂ f exterior ∧
  ∀ z ∈ exterior, HasSum (fun n : ℕ => b n / z ^ n) (f z - z)

theorem main :
    ∀ (f : ℂ → ℂ) (b : ℕ → ℂ), jungreis f b →
      ∀ n : ℕ, 1 ≤ n → ‖b n‖ ≤ 1 / (n : ℝ) := by sorry

end OMA.S_oeis_a331814_c2
