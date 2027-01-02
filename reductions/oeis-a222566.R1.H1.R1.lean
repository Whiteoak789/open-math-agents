import OMAReductions.R_oeis_a222566_R1
import Mathlib

/-!
For the cousin-prime branch of #253671 by @para1lel, separate
existence of a successor from a finite test on the upper half of
a cut. The latter allows zero successors. Given both properties,
a path starting below the cut cannot skip its endpoint.

This extends the finite-interval argument in the parent reduction.
The existence question is also related to A222566.R2.H1.

Source: https://oeis.org/A222566 (Zhi-Wei Sun).
Statement by @max-otc. Formalized with OpenAI Codex (GPT-6).
-/

namespace OMA.R_oeis_a222566_R1_H1_R1

open OMA.S_oeis_a222566

/-- A reflected prime is at most twice the starting point. -/
private lemma step {x : ℕ} (hx : x.Prime)
    (existsNext : ∃ y : ℕ, y.Prime ∧ x < y ∧ (2 * (x+1) - y).Prime) :
    (g x).Prime ∧ x < g x ∧ g x ≤ 2*x ∧ G.Adj x (g x) := by
  let S : Set ℕ := {y | y.Prime ∧ x < y ∧ (2 * (x+1) - y).Prime}
  have hg : g x ∈ S := Nat.sInf_mem (s := S) existsNext
  obtain ⟨hp, hlt, hr⟩ := hg
  have := hr.two_le
  exact ⟨hp, hlt, by omega, Nat.ne_of_lt hlt, Or.inl ⟨hx, hp, rfl⟩⟩

private lemma reach_cut (t : ℕ)
    (out : ∀ x : ℕ, 32687 ≤ x → x.Prime →
      ∃ y : ℕ, y.Prime ∧ x < y ∧ (2 * (x+1) - y).Prime)
    (upper : ∀ x : ℕ, 32687 ≤ x → x.Prime → x < t → t < 2*x → g x ≤ t)
    (p : ℕ) (lo : 32687 ≤ p) (hp : p.Prime) (hi : p ≤ t) : G.Reachable p t := by
  suffices walk : ∀ d x : ℕ, t - x = d → 32687 ≤ x → x.Prime → x ≤ t → G.Reachable x t from
    walk _ p rfl lo hp hi
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro x hd hx prime le
    rcases le.eq_or_lt with rfl | lt
    · exact SimpleGraph.Reachable.refl _
    obtain ⟨hy, hxy, bound, edge⟩ := step prime (out x hx prime)
    have hyt : g x ≤ t := by
      rcases le_or_gt (2*x) t with h | h
      · exact bound.trans h
      · exact upper x hx prime lt h
    exact edge.reachable.trans (ih (t - g x) (by omega) (g x) rfl (by omega) hy hyt)

/-- Existence only, with no bound specified on the least choice. -/
def H1 : Prop := ∀ x : ℕ, 32687 ≤ x → x.Prime →
    ∃ y : ℕ, y.Prime ∧ x < y ∧ (2 * (x+1) - y).Prime

/-- Arbitrarily large cuts with no overshoot from their upper half.
The test makes no assertion that g x is positive. -/
def H2 : Prop := ∀ B : ℕ, ∃ t : ℕ, B < t ∧
    ∀ x : ℕ, 32687 ≤ x → x.Prime → x < t → t < 2*x → g x ≤ t

theorem main : H1 → H2 → OMA.R_oeis_a222566_R1.H1 := by
  intro out cuts p q low pair _ _
  change 32687 ≤ p at low
  obtain ⟨hp, hq, lt, _⟩ := pair
  obtain ⟨t, ht, upper⟩ := cuts q
  exact (reach_cut t out upper p low hp (lt.trans ht).le).trans
    (reach_cut t out upper q (low.trans lt.le) hq ht.le).symm

end OMA.R_oeis_a222566_R1_H1_R1
