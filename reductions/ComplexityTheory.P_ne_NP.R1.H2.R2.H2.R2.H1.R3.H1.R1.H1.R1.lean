import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R3_H1_R1
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1.R3.H1.R1.H1.R1 of step ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1.R3.H1.R1.H1
-- Credit: @Zauberio

/-!
# Search Anchor-Fixed (`a.headD false = true`) Positive 2-in-3-SAT
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R3_H1_R1_H1_R1

open ComplexityTheory

/-- Search Anchor-Fixed (`a.headD false = true`) Positive 2-in-3-SAT is not in P. -/
def H1 : Prop :=
  let ok2T := fun (F : List (List Bool × List Bool × List Bool)) (a : List Bool) =>
    a.headD false = true ∧
    ∀ c ∈ F,
      c.1.length < a.length ∧ c.2.1.length < a.length ∧ c.2.2.length < a.length ∧
      let b1 := a[c.1.length]?.getD false
      let b2 := a[c.2.1.length]?.getD false
      let b3 := a[c.2.2.length]?.getD false
      (b1 = false ∧ b2 = true ∧ b3 = true) ∨
      (b1 = true ∧ b2 = false ∧ b3 = true) ∨
      (b1 = true ∧ b2 = true ∧ b3 = false)
  ¬ ∃ A : List (List Bool × List Bool × List Bool) → List Bool,
    IsPolyTime A ∧ ∀ F, (∃ a : List Bool, ok2T F a) → ok2T F (A F)

/-- Polynomial-time closure of prepending forcing clause `([false], [false], [])` and `.tail` decoding. -/
def H2 : Prop :=
  ∀ A : List (List Bool × List Bool × List Bool) → List Bool,
    IsPolyTime A →
    IsPolyTime (fun F : List (List Bool × List Bool × List Bool) =>
      (A (([false], [false], []) :: F.map fun c => (false :: c.1, false :: c.2.1, false :: c.2.2))).tail)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R3_H1_R1.H1 := by
  intro hFix hComp ⟨A, hA, hSol⟩
  apply hFix
  let enc : List (List Bool × List Bool × List Bool) → List (List Bool × List Bool × List Bool) := fun F =>
    ([false], [false], []) :: F.map fun c => (false :: c.1, false :: c.2.1, false :: c.2.2)
  refine ⟨fun F => (A (enc F)).tail, hComp A hA, fun F ⟨a, hhd, ha⟩ => ?_⟩
  cases ha_eq : a with
  | nil => simp [ha_eq] at hhd
  | cons b0 atl =>
    simp only [ha_eq, List.headD_cons] at hhd
    subst hhd
    have hEx : ∃ a' : List Bool, ∀ c ∈ enc F,
        c.1.length < a'.length ∧ c.2.1.length < a'.length ∧ c.2.2.length < a'.length ∧
        let b1 := a'[c.1.length]?.getD false
        let b2 := a'[c.2.1.length]?.getD false
        let b3 := a'[c.2.2.length]?.getD false
        (b1 = false ∧ b2 = true ∧ b3 = true) ∨
        (b1 = true ∧ b2 = false ∧ b3 = true) ∨
        (b1 = true ∧ b2 = true ∧ b3 = false) := by
      refine ⟨false :: true :: atl, fun c hc => ?_⟩
      rcases List.mem_cons.mp hc with rfl | hmem
      · simp
      · rcases List.mem_map.mp hmem with ⟨c0, hc0, rfl⟩
        obtain ⟨h1, h2, h3, hsat⟩ := ha c0 hc0
        simp only [ha_eq, List.length_cons, List.getElem?_cons_succ] at h1 h2 h3 hsat ⊢
        exact ⟨by omega, by omega, by omega, hsat⟩
    have hOut := hSol (enc F) hEx
    have hAnc := hOut ([false], [false], []) (List.mem_cons_self ..)
    cases hAF : A (enc F) with
    | nil => simp [hAF] at hAnc
    | cons x0 tl0 =>
      cases htl0 : tl0 with
      | nil => simp [hAF, htl0] at hAnc
      | cons x1 tl1 =>
        simp only [hAF, htl0, List.length_cons, List.length_nil, List.getElem?_cons_succ,
          List.getElem?_cons_zero, Option.getD_some] at hAnc
        have hx1 : x1 = true := by
          rcases hAnc.2.2.2 with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, _, _⟩
          · rw [h1] at h2; cases h2
          · rw [h1] at h2; cases h2
          · exact h1
        subst hx1
        dsimp only
        rw [hAF, htl0]
        refine ⟨rfl, fun c hc => ?_⟩
        have hmc := hOut (false :: c.1, false :: c.2.1, false :: c.2.2)
          (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨c, hc, rfl⟩))
        simp only [hAF, htl0, List.length_cons, List.getElem?_cons_succ, List.tail_cons] at hmc ⊢
        exact ⟨by omega, by omega, by omega, hmc.2.2.2⟩

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R3_H1_R1_H1_R1
