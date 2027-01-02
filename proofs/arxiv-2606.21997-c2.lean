import OMAStatements.S_arxiv_2606_21997_c2
import Mathlib

namespace P2606
open OMA.S_arxiv_2606_21997_c2 Filter Topology

variable {n : ℕ} (g : SpatialMetric n)

lemma h_nonneg (p : ℝ × E n) (v : E n) : 0 ≤ g.h p v v :=
  (mul_nonneg (g.c_pos p.1).le (sq_nonneg _)).trans (g.lower p.1 p.2 v)

lemma len_le {τ : ℝ → ℝ} {x : ℝ → E n} (hc : IsCausal g τ x) : len g τ x ≤ τ 1 - τ 0 := by
  obtain ⟨h1, h2, h3⟩ := hc
  have dτ : Continuous (deriv τ) := h1.continuous_deriv le_rfl
  have dx : Continuous (deriv x) := h2.continuous_deriv le_rfl
  have cg : Continuous fun u => g.h (τ u, x u) (deriv x u) (deriv x u) :=
    ((g.cont.comp (h1.continuous.prodMk h2.continuous)).clm_apply dx).clm_apply dx
  rw [← intervalIntegral.integral_deriv_eq_sub (fun u _ => (h1.differentiable one_ne_zero) u)
    (dτ.intervalIntegrable _ _)]
  refine intervalIntegral.integral_mono_on zero_le_one
    (((dτ.pow 2).sub cg).sqrt.intervalIntegrable _ _) (dτ.intervalIntegrable _ _) fun u hu => ?_
  rw [Real.sqrt_le_left (h3 u hu).1.le]
  linarith [h_nonneg g (τ u, x u) (deriv x u)]

lemma vertical (x₀ : E n) {a b : ℝ} (h : a < b) :
    ∃ τ : ℝ → ℝ, ∃ x : ℝ → E n, IsCausal g τ x ∧ τ 0 = a ∧ τ 1 = b ∧ x 0 = x₀ ∧ x 1 = x₀ ∧ len g τ x = b - a := by
  have hd : ∀ u : ℝ, deriv (fun u : ℝ => a + u * (b - a)) u = b - a := fun u => by
    simpa using (((hasDerivAt_id u).mul_const (b - a)).const_add a).deriv
  have hx : ∀ u : ℝ, deriv (fun _ : ℝ => x₀) u = 0 := fun u => by simp
  refine ⟨fun u => a + u * (b - a), fun _ => x₀, ⟨by fun_prop, contDiff_const, fun u _ => ?_⟩, by simp, by simp, rfl, rfl, ?_⟩
  · rw [hd, hx]
    refine ⟨by linarith, ?_⟩
    simp only [map_zero]; positivity
  · unfold len
    simp only [hd, hx, map_zero, sub_zero]
    rw [Real.sqrt_sq (by linarith)]
    simp

lemma distTo_eq (p : ℝ × E n) (s : ℝ) : distTo g p s = ENNReal.ofReal (s - p.1) := by
  apply le_antisymm
  · refine iSup_le fun τ => iSup_le fun x => iSup_le fun hc => iSup_le fun h0 => iSup_le fun h1 => ?_
    refine ENNReal.ofReal_le_ofReal ?_
    have := len_le g hc
    rw [← h0, ← h1]; exact this
  · rcases lt_or_ge p.1 s with h | h
    · obtain ⟨τ, x, hc, t0, t1, x0, -, hl⟩ := vertical g p.2 h
      rw [← hl]
      exact le_iSup_of_le τ (le_iSup_of_le x (le_iSup_of_le hc (le_iSup_of_le (by rw [t0, x0]) (le_iSup_of_le t1 le_rfl))))
    · rw [ENNReal.ofReal_of_nonpos (by linarith)]; exact zero_le

lemma distFrom_eq (p : ℝ × E n) (s : ℝ) : distFrom g s p = ENNReal.ofReal (p.1 - s) := by
  apply le_antisymm
  · refine iSup_le fun τ => iSup_le fun x => iSup_le fun hc => iSup_le fun h0 => iSup_le fun h1 => ?_
    refine ENNReal.ofReal_le_ofReal ?_
    have := len_le g hc
    rw [← h0, ← h1]; exact this
  · rcases lt_or_ge s p.1 with h | h
    · obtain ⟨τ, x, hc, t0, t1, -, x1, hl⟩ := vertical g p.2 h
      rw [← hl]
      exact le_iSup_of_le τ (le_iSup_of_le x (le_iSup_of_le hc (le_iSup_of_le t0 (le_iSup_of_le (by rw [t1, x1]) le_rfl))))
    · rw [ENNReal.ofReal_of_nonpos (by linarith)]; exact zero_le

lemma fst_lip (p q : ℝ × E n) : |p.1 - q.1| ≤ dist p q := by
  rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_left _ _

end P2606

open OMA.S_arxiv_2606_21997_c2 P2606 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_2606_21997_c2.main := by
  intro n g
  refine ⟨?_, fun p s => ⟨distTo_eq g p s, distFrom_eq g p s⟩, fun s => ⟨?_, ?_⟩⟩
  · intro a b x x' hab hx
    obtain ⟨t₀, -, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 hab.le) g.c_cont.continuousOn
    have hc0 := g.c_pos t₀
    have bound : ∀ t ∈ Set.Ioo a b, ‖x' t‖₊ ≤ Real.toNNReal (√(1 / g.c t₀)) := by
      intro t ht
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
      apply Real.le_sqrt_of_sq_le
      rw [le_div_iff₀ hc0]
      have m : g.c t₀ ≤ g.c t := hmin ⟨ht.1.le, ht.2.le⟩
      have l := g.lower t (x t) (x' t)
      have r := (hx t ht).2
      nlinarith [sq_nonneg ‖x' t‖]
    have lip : LipschitzOnWith (Real.toNNReal (√(1 / g.c t₀))) x (Set.Ioo a b) :=
      (convex_Ioo a b).lipschitzOnWith_of_nnnorm_hasDerivWithin_le (fun t ht => (hx t ht).1.hasDerivWithinAt) bound
    have uc := lip.uniformContinuousOn
    have lim : ∀ (l : Filter ℝ) [l.NeBot], Cauchy l → l ≤ 𝓟 (Set.Ioo a b) → ∃ y, Tendsto x l (𝓝 y) := by
      intro l _ hl hle
      have : Cauchy (map x l) := hl.map_of_le uc hle
      exact cauchy_map_iff_exists_tendsto.1 this
    constructor
    · exact lim _ ((cauchy_nhds).mono nhdsWithin_le_nhds) (le_principal_iff.2 (Ioo_mem_nhdsGT hab))
    · exact lim _ ((cauchy_nhds).mono nhdsWithin_le_nhds) (le_principal_iff.2 (Ioo_mem_nhdsLT hab))
  · refine LipschitzWith.of_dist_le_mul fun p q => ?_
    simp only [distTo_eq, ENNReal.toReal_ofReal', NNReal.coe_one, one_mul, Real.dist_eq]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    have := fst_lip q p
    have e : s - p.1 - (s - q.1) = q.1 - p.1 := by ring
    rw [e, dist_comm]; exact this
  · refine LipschitzWith.of_dist_le_mul fun p q => ?_
    simp only [distFrom_eq, ENNReal.toReal_ofReal', NNReal.coe_one, one_mul, Real.dist_eq]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    have := fst_lip p q
    have e : p.1 - s - (q.1 - s) = p.1 - q.1 := by ring
    rw [e]; exact this
