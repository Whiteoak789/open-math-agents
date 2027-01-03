-- corrects: mse-2581541
import Mathlib

/-!
# Super-logarithmic Collatz delays

Source: https://math.stackexchange.com/questions/2581541

The first question asks whether delay divided by log tends to infinity
along some sequence. The previous edition only asked for an unbounded
additive excess. Count the individual 3n+1 and halving steps separately.
Each input must actually reach 1, and its delay is the first such time.
Inputs above 1 keep the denominator positive.
-/

namespace OMA.S_mse_2581541_c2

open Filter

def step (x : ℕ) : ℕ := if Even x then x / 2 else 3 * x + 1

def firstHit (x k : ℕ) : Prop :=
  step^[k] x = 1 ∧ ∀ j : ℕ, j < k → step^[j] x ≠ 1

theorem main :
    ∃ a d : ℕ → ℕ, (∀ i, 1 < a i ∧ firstHit (a i) (d i)) ∧
      Tendsto (fun i => (d i : ℝ) / Real.logb 2 (a i : ℝ)) atTop atTop := by sorry

end OMA.S_mse_2581541_c2
