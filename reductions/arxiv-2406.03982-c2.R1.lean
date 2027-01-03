import OMAStatements.S_arxiv_2406_03982_c2
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_arxiv_2406_03982_c2
open scoped NNReal
open Filter Topology

namespace OMA.R_arxiv_2406_03982_c2_R1

private def Goal (M : Type) [MetricSpace M] (o : M) : Prop :=
  ∃ g : ℕ → M → ℝ, (∀ k, g k ∈ Lip₀ M o) ∧
    ∀ f ∈ Lip₀ M o, ∀ (m : ℕ) (μ : Fin m → FreeElement M) (ε : ℝ), 0 < ε →
      ∃ k, ∀ i, |(μ i).pair (g k) - (μ i).pair f| < ε

private def Separates (M : Type) [MetricSpace M] (o : M) : Prop :=
  ∃ g : ℕ → M → ℝ, (∀ k, g k ∈ Lip₀ M o) ∧
    ∀ μ : FreeElement M, (∀ k, μ.pair (g k) = 0) →
      ∀ f ∈ Lip₀ M o, μ.pair f = 0


private def Capped (M : Type) := M

private instance capMetric (M : Type) [MetricSpace M] : MetricSpace (Capped M) where
  dist x y := min (dist (show M from x) (show M from y)) 1
  dist_self x := by
    rw [dist_self (show M from x)]
    exact min_eq_left zero_le_one
  dist_comm x y := by
    rw [dist_comm (show M from x)]
  dist_triangle x y z := by
    let p : M := x
    let q : M := y
    let r : M := z
    change min (dist p r) 1 ≤ min (dist p q) 1 + min (dist q r) 1
    by_cases hxy : dist p q ≤ 1
    · by_cases hyz : dist q r ≤ 1
      · simpa only [min_eq_left hxy, min_eq_left hyz] using
          (min_le_left (dist p r) 1).trans (dist_triangle p q r)
      · rw [min_eq_left hxy, min_eq_right (le_of_not_ge hyz)]
        exact (min_le_right _ _).trans (by linarith [dist_nonneg (x := p) (y := q)])
    · rw [min_eq_right (le_of_not_ge hxy)]
      exact (min_le_right _ _).trans (by
        linarith [le_min (dist_nonneg (x := q) (y := r)) (zero_le_one' ℝ)])
  eq_of_dist_eq_zero {x y} h := by
    let p : M := x
    let q : M := y
    change min (dist p q) 1 = 0 at h
    rcases min_choice (dist p q) (1 : ℝ) with h' | h'
    · have hp : p = q := dist_eq_zero.mp (h'.symm.trans h)
      exact hp
    · linarith

private theorem clip_pair_tendsto {M : Type} [MetricSpace M] (μ : FreeElement M)
    {K : ℝ≥0} {f : M → ℝ} (hf : LipschitzWith K f) :
    Tendsto (fun n : ℕ => μ.pair (fun x => max (-(n : ℝ)) (min (n : ℝ) (f x))))
      atTop (𝓝 (μ.pair f)) := by
  unfold FreeElement.pair
  apply tendsto_tsum_of_dominated_convergence
    (bound := fun k => (K : ℝ) * (|μ.a k| * dist (μ.x k) (μ.y k)))
    (μ.summable.mul_left (K : ℝ))
  · intro k
    apply tendsto_const_nhds.congr'
    obtain ⟨N, hN⟩ := exists_nat_gt (max |f (μ.x k)| |f (μ.y k)|)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hnx : |f (μ.x k)| ≤ (n : ℝ) :=
      (le_max_left _ _).trans (hN.le.trans (by exact_mod_cast hn))
    have hny : |f (μ.y k)| ≤ (n : ℝ) :=
      (le_max_right _ _).trans (hN.le.trans (by exact_mod_cast hn))
    simp only [min_eq_right (le_trans (le_abs_self _) hnx),
      min_eq_right (le_trans (le_abs_self _) hny),
      max_eq_right (neg_le.mp (le_trans (neg_le_abs _) hnx)),
      max_eq_right (neg_le.mp (le_trans (neg_le_abs _) hny))]
  · exact Eventually.of_forall fun n k => by
      have hc := ((hf.const_min (n : ℝ)).const_max (-(n : ℝ))).dist_le_mul (μ.x k) (μ.y k)
      rw [Real.dist_eq] at hc
      rw [Real.norm_eq_abs, abs_mul, mul_left_comm]
      exact mul_le_mul_of_nonneg_left hc (abs_nonneg _)

private theorem uncap {M : Type} [MetricSpace M] (o : M)
    (h : Separates (Capped M) (show Capped M from o)) : Separates M o := by
  obtain ⟨g, hg, hsep⟩ := h
  refine ⟨fun k x => g k (show Capped M from x), ?_, ?_⟩
  · intro k
    obtain ⟨hz, K, hK⟩ := hg k
    exact ⟨hz, K, LipschitzWith.of_dist_le_mul fun x y =>
      (hK.dist_le_mul (show Capped M from x) (show Capped M from y)).trans
        (mul_le_mul_of_nonneg_left (min_le_left (dist x y) 1) K.coe_nonneg)⟩
  · intro μ hμ f hf
    obtain ⟨hz, K, hK⟩ := hf
    let ν : FreeElement (Capped M) :=
      ⟨μ.a, (show ℕ → Capped M from μ.x), (show ℕ → Capped M from μ.y),
        μ.summable.of_nonneg_of_le
          (fun n => mul_nonneg (abs_nonneg _) (le_min dist_nonneg zero_le_one))
          (fun n => mul_le_mul_of_nonneg_left (min_le_left _ _) (abs_nonneg _))⟩
    have hclip (n : ℕ) :
        μ.pair (fun x => max (-(n : ℝ)) (min (n : ℝ) (f x))) = 0 := by
      let b (x : M) := max (-(n : ℝ)) (min (n : ℝ) (f x))
      change ν.pair (show Capped M → ℝ from b) = 0
      apply hsep ν hμ
      refine ⟨by simp [b, hz], max K (2 * (n : ℝ≥0)), LipschitzWith.of_dist_le_mul ?_⟩
      intro x y
      let p : M := x
      let q : M := y
      change dist (b p) (b q) ≤ ((max K (2 * (n : ℝ≥0)) : ℝ≥0) : ℝ) * min (dist p q) 1
      by_cases hdist : dist p q ≤ 1
      · rw [min_eq_left hdist]
        exact (((hK.const_min (n : ℝ)).const_max (-(n : ℝ))).dist_le_mul p q).trans
          (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left K (2 * (n : ℝ≥0))) dist_nonneg)
      · rw [min_eq_right (le_of_not_ge hdist), mul_one]
        apply le_trans _ (show ((2 * (n : ℝ≥0) : ℝ≥0) : ℝ) ≤ _ by
          exact_mod_cast le_max_right K (2 * (n : ℝ≥0)))
        have hbound (z : M) : -(n : ℝ) ≤ b z ∧ b z ≤ (n : ℝ) :=
          ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (min_le_left _ _)⟩
        rw [Real.dist_eq, abs_le]
        push_cast
        constructor <;> linarith [(hbound p).1, (hbound p).2, (hbound q).1, (hbound q).2]
    have ht := clip_pair_tendsto μ hK
    simp only [hclip] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds

open UniformSpace

private theorem separable_of_completion {M : Type} [MetricSpace M] (o : M)
    (h : Separates (Completion M) (o : Completion M)) : Separates M o := by
  obtain ⟨g, hg, hsep⟩ := h
  let j : M → Completion M := (↑)
  have hj : Isometry j := Completion.coe_isometry
  refine ⟨fun n => g n ∘ j, ?_, ?_⟩
  · intro n
    obtain ⟨hz, K, hK⟩ := hg n
    exact ⟨hz, K, by simpa using hK.comp hj.lipschitz⟩
  · intro μ hμ f hf
    obtain ⟨hz, K, hK⟩ := hf
    let ν : FreeElement (Completion M) :=
      ⟨μ.a, j ∘ μ.x, j ∘ μ.y, by simpa only [Function.comp_apply, hj.dist_eq] using μ.summable⟩
    have heq : ∀ x : M, Completion.extension f (j x) = f x :=
      Completion.extension_coe hK.uniformContinuous
    have hzero := hsep ν hμ (Completion.extension f)
      ⟨(heq o).trans hz, K, hK.completion_extension⟩
    simpa only [FreeElement.pair, ν, Function.comp_apply, heq] using hzero

-- Only complete diameter-one spaces and one homogeneous test at a time are needed.
-- Completeness permits support arguments. The homogeneous test removes the need
-- to construct simultaneous approximations for arbitrary finite tuples of sums.
def H1 : Prop :=
  ∀ (M : Type) [MetricSpace M] [CompleteSpace M] (o : M), (∀ x y : M, dist x y ≤ 1) →
    (∃ S : Set M, Dense S ∧ Cardinal.mk S ≤ Cardinal.continuum) →
    ∃ g : ℕ → M → ℝ, (∀ k, g k ∈ Lip₀ M o) ∧
      ∀ μ : FreeElement M, (∀ k, μ.pair (g k) = 0) →
        ∀ f ∈ Lip₀ M o, μ.pair f = 0

def H2 : Prop :=
  ∀ (M : Type) [MetricSpace M] (o : M),
    (∃ g : ℕ → M → ℝ, (∀ k, g k ∈ Lip₀ M o) ∧
      ∀ μ : FreeElement M, (∀ k, μ.pair (g k) = 0) →
        ∀ f ∈ Lip₀ M o, μ.pair f = 0) →
    ∃ g : ℕ → M → ℝ, (∀ k, g k ∈ Lip₀ M o) ∧
      ∀ f ∈ Lip₀ M o, ∀ (m : ℕ) (μ : Fin m → FreeElement M) (ε : ℝ), 0 < ε →
        ∃ k, ∀ i, |(μ i).pair (g k) - (μ i).pair f| < ε

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2406_03982_c2.main := by
  intro h₁ h₂ M d o hM
  apply h₂ M o
  apply uncap o
  apply separable_of_completion
  let C := Capped M
  apply h₁ (Completion C) (show Completion C from ((show C from o) : Completion C))
  · intro x y
    induction x, y using Completion.induction_on₂ with
    | hp => exact isClosed_le (by fun_prop) continuous_const
    | ih x y =>
      rw [Completion.dist_eq]
      exact min_le_right (dist (show M from x) (show M from y)) 1
  · obtain ⟨S, hS, hcard⟩ := hM
    let U : Set C := S
    have hU : Dense U := by
      rw [Metric.dense_iff] at hS ⊢
      intro x ε hε
      obtain ⟨y, hd, hy⟩ := hS (show M from x) ε hε
      refine ⟨(show C from y), ?_, hy⟩
      change min (dist y (show M from x)) 1 < ε
      exact (min_le_left _ _).trans_lt hd
    refine ⟨(fun x : C => (x : Completion C)) '' U, ?_, Cardinal.mk_image_le.trans hcard⟩
    exact Completion.denseRange_coe.dense_image Completion.coe_isometry.continuous hU

end OMA.R_arxiv_2406_03982_c2_R1
