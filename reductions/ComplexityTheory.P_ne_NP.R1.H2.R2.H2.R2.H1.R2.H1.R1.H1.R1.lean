import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R2_H1_R1
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1.R2.H1.R1.H1.R1 of step ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1.R2.H1.R1.H1
-- Credit: @Zauberio

/-!
# Search Symmetry-Broken (`w.headD false = false`) Monotone NAE-3-SAT
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R2_H1_R1_H1_R1

open ComplexityTheory

private lemma mnae_comp (F : List (List Bool × List Bool × List Bool)) (w : List Bool)
    (hw : ∀ c ∈ F,
      c.1.length < w.length ∧ c.2.1.length < w.length ∧ c.2.2.length < w.length ∧
      let v1 := w[c.1.length]?.getD false
      let v2 := w[c.2.1.length]?.getD false
      let v3 := w[c.2.2.length]?.getD false
      (v1 || v2 || v3) = true ∧ (!v1 || !v2 || !v3) = true) :
    ∀ c ∈ F,
      c.1.length < (w.map (!·)).length ∧ c.2.1.length < (w.map (!·)).length ∧ c.2.2.length < (w.map (!·)).length ∧
      let v1 := (w.map (!·))[c.1.length]?.getD false
      let v2 := (w.map (!·))[c.2.1.length]?.getD false
      let v3 := (w.map (!·))[c.2.2.length]?.getD false
      (v1 || v2 || v3) = true ∧ (!v1 || !v2 || !v3) = true := by
  have hget : ∀ k < w.length, (w.map (!·))[k]?.getD false = !(w[k]?.getD false) := by
    intro k hk
    simp [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem (by simpa using hk : k < (w.map (!·)).length)]
  intro c hc
  obtain ⟨h1, h2, h3, ha, hb⟩ := hw c hc
  refine ⟨by simpa using h1, by simpa using h2, by simpa using h3, ?_⟩
  dsimp only
  rw [hget _ h1, hget _ h2, hget _ h3]
  simp only [Bool.not_not]
  exact ⟨hb, ha⟩

/-- Search Symmetry-Broken (`w.headD false = false`) Monotone NAE-3-SAT is not in P. -/
def H1 : Prop :=
  let ok0 := fun (F : List (List Bool × List Bool × List Bool)) (w : List Bool) =>
    w.headD false = false ∧
    ∀ c ∈ F,
      c.1.length < w.length ∧ c.2.1.length < w.length ∧ c.2.2.length < w.length ∧
      let v1 := w[c.1.length]?.getD false
      let v2 := w[c.2.1.length]?.getD false
      let v3 := w[c.2.2.length]?.getD false
      (v1 || v2 || v3) = true ∧ (!v1 || !v2 || !v3) = true
  ¬ ∃ A : List (List Bool × List Bool × List Bool) → List Bool,
    IsPolyTime A ∧ ∀ F, (∃ w : List Bool, ok0 F w) → ok0 F (A F)

/-- Polynomial-time closure of normalizing Monotone NAE-3-SAT outputs to `headD false = false`. -/
def H2 : Prop :=
  ∀ A : List (List Bool × List Bool × List Bool) → List Bool,
    IsPolyTime A →
    IsPolyTime (fun F => if (A F).headD false then (A F).map (!·) else A F)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R2_H1_R1.H1 := by
  intro hSB hComp ⟨A, hA, hSol⟩
  apply hSB
  refine ⟨fun F => if (A F).headD false then (A F).map (!·) else A F, hComp A hA, fun F ⟨w, _, hw⟩ => ?_⟩
  have hOut := hSol F ⟨w, hw⟩
  by_cases hh : (A F).headD false = true
  · simp only [hh, ↓reduceIte]
    refine ⟨?_, mnae_comp F (A F) hOut⟩
    cases hAF : A F with
    | nil => simp [hAF] at hh
    | cons b tl => simp [hAF] at hh; subst hh; rfl
  · simp only [hh, ↓reduceIte]
    exact ⟨Bool.eq_false_iff.mpr hh, hOut⟩

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R2_H1_R1_H1_R1
