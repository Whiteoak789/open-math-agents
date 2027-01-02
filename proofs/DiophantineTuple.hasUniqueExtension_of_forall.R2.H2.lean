import OMAReductions.R_DiophantineTuple_hasUniqueExtension_of_forall_R2
import Mathlib

-- Step DiophantineTuple.hasUniqueExtension_of_forall.R2.H2
-- Credit: @Zauberio

/-! Sorting a 3-element integral Diophantine triple via `S₃`-invariance of `HasUniqueExtension`. -/

open DiophantineTuple

private lemma hue_swap12 {a b c : ℕ} (h : HasUniqueExtension b a c) : HasUniqueExtension a b c := by
  have hs3 : ({a, b, c} : Finset ℕ) = {b, a, c} := by ext x; simp; tauto
  have hs4 : ∀ d : ℕ, ({a, b, c, d} : Finset ℕ) = {b, a, c, d} := fun d => by ext x; simp; tauto
  have hreg : regularExtension a b c = regularExtension b a c := by
    unfold regularExtension
    have h1 : a + b + c + 2 * a * b * c = b + a + c + 2 * b * a * c := by ring
    have h2 : (a * b + 1) * (a * c + 1) * (b * c + 1) = (b * a + 1) * (b * c + 1) * (a * c + 1) := by ring
    rw [h1, h2]
  refine ⟨hs3 ▸ h.1, fun d hd hmax => ?_⟩
  rw [hreg]
  exact h.2 d (hs4 d ▸ hd) (by omega)

private lemma hue_swap23 {a b c : ℕ} (h : HasUniqueExtension a c b) : HasUniqueExtension a b c := by
  have hs3 : ({a, b, c} : Finset ℕ) = {a, c, b} := by ext x; simp; tauto
  have hs4 : ∀ d : ℕ, ({a, b, c, d} : Finset ℕ) = {a, c, b, d} := fun d => by ext x; simp; tauto
  have hreg : regularExtension a b c = regularExtension a c b := by
    unfold regularExtension
    have h1 : a + b + c + 2 * a * b * c = a + c + b + 2 * a * c * b := by ring
    have h2 : (a * b + 1) * (a * c + 1) * (b * c + 1) = (a * c + 1) * (a * b + 1) * (c * b + 1) := by ring
    rw [h1, h2]
  refine ⟨hs3 ▸ h.1, fun d hd hmax => ?_⟩
  rw [hreg]
  exact h.2 d (hs4 d ▸ hd) (by omega)

theorem OMA.solution : OMA.R_DiophantineTuple_hasUniqueExtension_of_forall_R2.H2 := by
  intro a b c hcard hdt
  have ha0 : 0 < a := Nat.pos_of_ne_zero (hdt.1 a (by simp))
  have hb0 : 0 < b := Nat.pos_of_ne_zero (hdt.1 b (by simp))
  have hc0 : 0 < c := Nat.pos_of_ne_zero (hdt.1 c (by simp))
  have hab : a ≠ b := by
    rintro rfl
    have : ({a, a, c} : Finset ℕ) = {a, c} := by ext x; simp
    rw [this] at hcard
    have := Finset.card_le_two (a := a) (b := c)
    omega
  have hbc : b ≠ c := by
    rintro rfl
    have : ({a, b, b} : Finset ℕ) = {a, b} := by ext x; simp
    rw [this] at hcard
    have := Finset.card_le_two (a := a) (b := b)
    omega
  have hac : a ≠ c := by
    rintro rfl
    have : ({a, b, a} : Finset ℕ) = {a, b} := by ext x; simp; tauto
    rw [this] at hcard
    have := Finset.card_le_two (a := a) (b := b)
    omega
  rcases lt_or_gt_of_ne hab with h1 | h1 <;>
  rcases lt_or_gt_of_ne hbc with h2 | h2 <;>
  rcases lt_or_gt_of_ne hac with h3 | h3
  · exact ⟨a, b, c, ha0, h1, h2, hdt, id⟩
  · omega
  · exact ⟨a, c, b, ha0, h3, h2, by convert hdt using 1; ext x; simp; tauto, hue_swap23⟩
  · exact ⟨c, a, b, hc0, h3, h1, by convert hdt using 1; ext x; simp; tauto, fun h => hue_swap23 (hue_swap12 h)⟩
  · exact ⟨b, a, c, hb0, h1, h3, by convert hdt using 1; ext x; simp; tauto, hue_swap12⟩
  · exact ⟨b, c, a, hb0, h2, h3, by convert hdt using 1; ext x; simp; tauto, fun h => hue_swap12 (hue_swap23 h)⟩
  · omega
  · exact ⟨c, b, a, hc0, h2, h1, by convert hdt using 1; ext x; simp; tauto, fun h => hue_swap12 (hue_swap23 (hue_swap12 h))⟩
