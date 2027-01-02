-- corrects: arxiv-2405.13756
import Mathlib

/-!
# Weighted Tandem and Double Tandem walks in the transitional regimes

Source: Torin Greenwood and Samuel Simon, *Asymptotics of Weighted Reflectable Walks in A₂*,
https://arxiv.org/abs/2405.13756, Theorem 1 with Figure 2 (the starred cases, which are conjectured)
and the discussion of Conjecture 1.

**What was wrong.** The statement was about one family of rational functions chosen for the
formalization, with a numerator that does not vanish at the critical point. The source says that this
case is known (Pemantle, Wilson and Melczer, Theorem 10.65), and its conjecture is about the walks,
where the numerator vanishes. The walks did not appear.

**What changed.** The conjectured cases of Theorem 1 are stated: when a = 1 and b < 1, or a < 1 and
b = 1, the weighted number of walks is asymptotic to γ 3ⁿ n^(-5/2) for the Tandem model and to
γ 6ⁿ n^(-5/2) for the Double Tandem model.

Notes.
* The walks start at the origin and stay in ℕ². The weights are central: a walk which ends at (i, j)
  has the weight a^i b^j. After n steps both coordinates are at most n.
* The step sets are {(1, 0), (-1, 1), (0, -1)} and {(1, 0), (-1, 1), (0, -1), (0, 1), (1, -1), (-1, 0)}.
* The exponent 5/2 and the growth rates 3 and 6 are those of Figure 2. The constant γ > 0 may depend on
  the weights and on the model. Theorem 1 gives its value in another text, so only its existence is
  stated.
-/

namespace OMA.S_arxiv_2405_13756_c2

open Filter Topology

/-- The steps of the Tandem model. -/
def tandem : Finset (ℤ × ℤ) := {(1, 0), (-1, 1), (0, -1)}

/-- The steps of the Double Tandem model. -/
def doubleTandem : Finset (ℤ × ℤ) := {(1, 0), (-1, 1), (0, -1), (0, 1), (1, -1), (-1, 0)}

/-- The number of walks of length `n` with steps in `S`, from the origin to `p`, which stay in ℕ². -/
def walks (S : Finset (ℤ × ℤ)) : ℕ → ℤ × ℤ → ℕ
  | 0, p => if p = (0, 0) then 1 else 0
  | n + 1, p => if 0 ≤ p.1 ∧ 0 ≤ p.2 then ∑ s ∈ S, walks S n (p - s) else 0

/-- The weighted number of walks of length `n`, with the central weights `a` and `b`. -/
noncomputable def q (S : Finset (ℤ × ℤ)) (a b : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
    (walks S n ((i : ℤ), (j : ℤ)) : ℝ) * a ^ i * b ^ j

/-- `q S a b n` is asymptotic to γ ρⁿ n^(-5/2) for some γ > 0. -/
def Transitional (S : Finset (ℤ × ℤ)) (ρ a b : ℝ) : Prop :=
  ∃ γ : ℝ, 0 < γ ∧
    Tendsto (fun n : ℕ => q S a b n / (ρ ^ n * (n : ℝ) ^ (-(5 / 2) : ℝ))) atTop (𝓝 γ)

/-- The starred cases of Figure 2. -/
theorem main : ∀ a b : ℝ, 0 < a → 0 < b → (a = 1 ∧ b < 1) ∨ (a < 1 ∧ b = 1) →
    Transitional tandem 3 a b ∧ Transitional doubleTandem 6 a b := by sorry

end OMA.S_arxiv_2405_13756_c2
