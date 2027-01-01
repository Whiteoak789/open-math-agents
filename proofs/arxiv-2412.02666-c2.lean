import OMAStatements.S_arxiv_2412_02666_c2
import Mathlib

namespace CoalFlow
open OMA.S_arxiv_2412_02666_c2

lemma bdd {X S : Type} (F : ℝ → X → S) (x y : X) : BddBelow {t | 0 ≤ t ∧ F t x = F t y} :=
  ⟨0, fun _ h => h.1⟩

lemma ultra {X S : Type} (F : ℝ → X → S) (h : IsCoalescing F) (x y z : X) :
    0 ≤ coal F x y ∧ coal F x x = 0 ∧ coal F x y = coal F y x ∧
      coal F x z ≤ max (coal F x y) (coal F y z) := by
  have nn : ∀ a b, 0 ≤ coal F a b := fun a b => Real.sInf_nonneg fun _ h => h.1
  refine ⟨nn x y, le_antisymm (csInf_le (bdd F x x) ⟨le_rfl, rfl⟩) (nn x x), ?_, ?_⟩
  · unfold coal; congr 1; ext t; simp [eq_comm]
  · refine le_of_forall_pos_lt_add fun e he => ?_
    obtain ⟨s, ⟨hs0, hs⟩, hs'⟩ := exists_lt_of_csInf_lt (h.meet x y)
      (show sInf {t | 0 ≤ t ∧ F t x = F t y} < coal F x y + e by unfold coal; linarith)
    obtain ⟨t, ⟨ht0, ht⟩, ht'⟩ := exists_lt_of_csInf_lt (h.meet y z)
      (show sInf {t | 0 ≤ t ∧ F t y = F t z} < coal F y z + e by unfold coal; linarith)
    have : coal F x z ≤ max s t := csInf_le (bdd F x z) ⟨hs0.trans (le_max_left _ _),
      (h.stay x y s _ hs0 (le_max_left _ _) hs).trans (h.stay y z t _ ht0 (le_max_right _ _) ht)⟩
    refine this.trans_lt (max_lt ?_ ?_)
    · have := le_max_left (coal F x y) (coal F y z); linarith
    · have := le_max_right (coal F x y) (coal F y z); linarith

lemma gh (X Y S T : Type) [MetricSpace X] [CompactSpace X] [Nonempty X]
      [MetricSpace Y] [CompactSpace Y] [Nonempty Y] (F : ℝ → X → S) (G : ℝ → Y → T)
      (hF : ∀ x x', dist x x' = 2 * coal F x x') (hG : ∀ y y', dist y y' = 2 * coal G y y')
      (Φ : X → Y) (ε δ : ℝ) (h1 : ∀ x x', |coal F x x' - coal G (Φ x) (Φ x')| ≤ ε)
      (h2 : ∀ y, ∃ x, coal G y (Φ x) ≤ δ) : GromovHausdorff.ghDist X Y ≤ ε + 2 * δ := by
  have := GromovHausdorff.ghDist_le_of_approx_subsets (X := X) (Y := Y) (s := Set.univ)
    (fun x => Φ x.1) (ε₁ := 0) (ε₂ := 2 * ε) (ε₃ := 2 * δ)
    (fun x => ⟨x, trivial, by simp⟩)
    (fun y => by
      obtain ⟨x, hx⟩ := h2 y
      exact ⟨⟨x, trivial⟩, by rw [hG]; linarith⟩)
    (fun x y => by
      rw [Subtype.dist_eq, hF, hG, ← mul_sub, abs_mul, abs_two]
      linarith [h1 x.1 y.1])
  linarith

end CoalFlow

theorem OMA.solution : type_of% @OMA.S_arxiv_2412_02666_c2.main := by
  refine ⟨fun X S F h x y z => CoalFlow.ultra F h x y z, ?_, ?_⟩
  · intro X Y S T _ _ _ _ _ _ F G hF hG Φ ε δ h1 h2
    exact CoalFlow.gh X Y S T F G hF hG Φ ε δ h1 h2
  · intro X Y S T _ _ _ _ _ _ F G hF hG Φ h
    rw [Metric.tendsto_atTop']
    intro e he
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (h (e / 4) (by linarith))
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨h1, h2⟩ := hN n hn.le
    have := CoalFlow.gh (X n) Y (S n) T (F n) G (hF n) hG (Φ n) _ _ h1 h2
    rw [GromovHausdorff.ghDist] at this
    linarith
