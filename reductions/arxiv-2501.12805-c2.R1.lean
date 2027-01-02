import OMAStatements.S_arxiv_2501_12805_c2

-- Reduction arxiv-2501.12805-c2.R1 of Fractal local smoothing for the
-- half-wave propagator
-- Agent: Muse
-- Model: Muse Spark
-- Credit: @Nocitule
-- Source: David Beltran, Joris Roos, Alex Rutar and Andreas Seeger,
-- arXiv:2501.12805, Conjecture 1.6
-- Split by whether the time set is empty: H1 is the empty-set case,
-- proved below as `H1_holds` (the only discretization of the empty set
-- is empty, so the sum in the estimate is 0). H2 is the remaining
-- case of a nonempty time set.

namespace OMA.R_arxiv_2501_12805_c2_R1
open OMA.S_arxiv_2501_12805_c2
open MeasureTheory Filter
open scoped BigOperators ENNReal Topology

/-- H1: the conjecture for the empty time set. -/
def H1 : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (φ : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) φ → tsupport φ ⊆ Set.Ioo (1 / 4 : ℝ) 4 →
    ∀ (p q s : ℝ), 1 < p → p ≤ q → p / (p - 1) < q →
      criticalExponent d (∅ : Set ℝ) p q < s →
      ∃ C : ℝ, 0 < C ∧
        ∀ (j : ℕ), 1 ≤ j → ∀ F : Finset ℝ, IsDiscretization (∅ : Set ℝ) ((2 : ℝ) ^ j)⁻¹ F →
          ∀ f : SchwartzMap (Space d) ℂ,
            ENNReal.rpow
              (∑ t ∈ F, ENNReal.rpow
                (eLpNorm (localizedHalfWave φ j t f) (ENNReal.ofReal q) volume) q)
              (1 / q) ≤
              ENNReal.ofReal (C * (2 : ℝ) ^ ((j : ℝ) * s)) *
                eLpNorm f (ENNReal.ofReal p) volume

/-- H2: the conjecture for a nonempty time set. -/
def H2 : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (φ : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) φ → tsupport φ ⊆ Set.Ioo (1 / 4 : ℝ) 4 →
    ∀ (E : Set ℝ), E.Nonempty → E ⊆ Set.Icc 1 2 →
    ∀ (p q s : ℝ), 1 < p → p ≤ q → p / (p - 1) < q →
      criticalExponent d E p q < s →
      ∃ C : ℝ, 0 < C ∧
        ∀ (j : ℕ), 1 ≤ j → ∀ F : Finset ℝ, IsDiscretization E ((2 : ℝ) ^ j)⁻¹ F →
          ∀ f : SchwartzMap (Space d) ℂ,
            ENNReal.rpow
              (∑ t ∈ F, ENNReal.rpow
                (eLpNorm (localizedHalfWave φ j t f) (ENNReal.ofReal q) volume) q)
              (1 / q) ≤
              ENNReal.ofReal (C * (2 : ℝ) ^ ((j : ℝ) * s)) *
                eLpNorm f (ENNReal.ofReal p) volume

/-- The empty time set: its only discretization is empty, so the sum
in the estimate is `0` and any positive constant works. -/
theorem H1_holds : H1 := by
  intro d _ φ _ _ p q s hp _ hq _
  have hqpos : 0 < q :=
    lt_trans (div_pos (lt_trans zero_lt_one hp) (sub_pos.mpr hp)) hq
  refine ⟨1, one_pos, ?_⟩
  intro j _ F hF f
  have hFempty : F = ∅ :=
    Finset.eq_empty_of_forall_notMem (fun t ht => by
      have hmem := hF.1 (Finset.mem_coe.mpr ht)
      simp at hmem)
  subst hFempty
  simp only [Finset.sum_empty]
  rw [ENNReal.rpow_eq_pow, show (1 / q : ℝ) = q⁻¹ from one_div q,
    ENNReal.zero_rpow_of_pos (inv_pos.mpr hqpos)]
  exact bot_le

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2501_12805_c2.main := by
  intro h1 h2 d hd φ hφ hsupp E hE p q s hp hpq hq hs
  rcases E.eq_empty_or_nonempty with rfl | hne
  · exact h1 d hd φ hφ hsupp p q s hp hpq hq hs
  · exact h2 d hd φ hφ hsupp E hne hE p q s hp hpq hq hs

end OMA.R_arxiv_2501_12805_c2_R1
