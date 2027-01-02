-- corrects: arxiv-2605.01093
import Mathlib

/-!
# The central limit theorem for subsequences in Banach spaces that are not of cotype 2

Source: https://arxiv.org/abs/2605.01093 (v1), D. Li and H.-Y. Liang, Some results on the central
limit theorem for subsequences in Banach spaces, last section:
"We conjecture that if B is not of cotype 2 space, then there exists a B-valued random variable X
such that EX = 0, E‖X‖² < ∞, X ∉ CLT, and X ∈ CLTSS."

**What was wrong.** The first statement left out two conditions of the conjecture: the mean of X is
zero and the second moment of ‖X‖ is finite. Without them the random variable may have a heavy tail,
which is a weaker claim.

**What changed.** The two conditions are in the statement.

Notes.
* B is a real separable Banach space with its Borel σ-algebra. X ∈ CLT means that S_n / √n converges
  weakly; X ∈ CLTSS means that S_(m_n) / √(m_n) converges weakly for some subsequence (m_n) of the
  positive integers. The variables are indexed from 0, so S_n = X_0 + ⋯ + X_(n-1).
* Weak convergence is to some probability measure on B, tested on bounded continuous functions.
* Cotype 2 is the Rademacher cotype, with squared averages over all signs.
* Known: for a space of cotype 2, CLT and CLTSS are the same (the paper). For c₀ there is an example
  with X ∈ CLTSS and X ∉ CLT (reference [14] of the paper).
-/

namespace OMA.S_arxiv_2605_01093_c2

open MeasureTheory ProbabilityTheory

/-- `B` has (Rademacher) cotype 2. Signs are encoded by `Bool` (`true ↦ 1`, `false ↦ -1`). -/
def HasCotype2 (B : Type) [NormedAddCommGroup B] [NormedSpace ℝ B] : Prop :=
  ∃ C : ℝ, ∀ (n : ℕ) (x : Fin n → B),
    ∑ i, ‖x i‖ ^ 2 ≤
      C * ((1 / 2 ^ n : ℝ) * ∑ ε : Fin n → Bool,
        ‖∑ i, (if ε i then (1 : ℝ) else -1) • x i‖ ^ 2)

/-- The laws of the random variables `Y k` converge weakly to some probability measure. -/
def ConvergesWeakly {Ω B : Type} [MeasurableSpace Ω] [TopologicalSpace B] [MeasurableSpace B]
    (P : Measure Ω) (Y : ℕ → Ω → B) : Prop :=
  ∃ μ : ProbabilityMeasure B, ∀ f : BoundedContinuousFunction B ℝ,
    Filter.Tendsto (fun k => ∫ ω, f (Y k ω) ∂P) Filter.atTop (nhds (∫ x, f x ∂(μ : Measure B)))

/-- The normalised partial sum `S_n / √n` with `S_n = X_0 + ⋯ + X_(n-1)`. -/
noncomputable def normSum {Ω B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (X : ℕ → Ω → B) (n : ℕ) (ω : Ω) : B :=
  (Real.sqrt n)⁻¹ • ∑ i ∈ Finset.range n, X i ω

theorem main :
    ∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
      [TopologicalSpace.SeparableSpace B] [MeasurableSpace B] [BorelSpace B],
      ¬ HasCotype2 B →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (X : ℕ → Ω → B) (m : ℕ → ℕ),
        (∀ i, Measurable (X i)) ∧ iIndepFun X P ∧ (∀ i, IdentDistrib (X i) (X 0) P P) ∧
        MemLp (X 0) 2 P ∧ ∫ ω, X 0 ω ∂P = 0 ∧
        StrictMono m ∧ 0 < m 0 ∧
        ConvergesWeakly P (fun k => normSum X (m k)) ∧
        ¬ ConvergesWeakly P (fun n => normSum X (n + 1)) := by sorry

end OMA.S_arxiv_2605_01093_c2
