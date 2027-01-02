import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R3_H1_R1
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1.R3.H1.R1.H1.R2 of step ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1.R3.H1.R1.H1
-- Credit: @Zauberio

/-!
# Search Mixed 1-in-2 / 2-in-3 Positive SAT
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R3_H1_R1_H1_R2

open ComplexityTheory

/-- Search Mixed 1-in-2 / 2-in-3 Positive SAT is not solvable in polynomial time. -/
def H1 : Prop :=
  let okMix := fun (F : List (Bool × List Bool × List Bool × List Bool)) (a : List Bool) =>
    ∀ c ∈ F,
      if c.1 then
        c.2.1.length < a.length ∧ c.2.2.1.length < a.length ∧ c.2.2.2.length < a.length ∧
        let b1 := a[c.2.1.length]?.getD false
        let b2 := a[c.2.2.1.length]?.getD false
        let b3 := a[c.2.2.2.length]?.getD false
        (b1 = false ∧ b2 = true ∧ b3 = true) ∨
        (b1 = true ∧ b2 = false ∧ b3 = true) ∨
        (b1 = true ∧ b2 = true ∧ b3 = false)
      else
        c.2.1.length < a.length ∧ c.2.2.1.length < a.length ∧
        a[c.2.1.length]?.getD false ≠ a[c.2.2.1.length]?.getD false
  ¬ ∃ A : List (Bool × List Bool × List Bool × List Bool) → List Bool,
    IsPolyTime A ∧ ∀ F, (∃ a : List Bool, okMix F a) → okMix F (A F)

/-- Polynomial-time closure of 2-anchor mixed 1-in-2 / 2-in-3 encoding and `.tail.tail` decoding. -/
def H2 : Prop :=
  ∀ A : List (List Bool × List Bool × List Bool) → List Bool,
    IsPolyTime A →
    IsPolyTime (fun F : List (Bool × List Bool × List Bool × List Bool) =>
      (A (([], [], [false]) :: F.map fun c =>
        if c.1 then (false :: false :: c.2.1, false :: false :: c.2.2.1, false :: false :: c.2.2.2)
        else (false :: false :: c.2.1, false :: false :: c.2.2.1, []))).tail.tail)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R3_H1_R1.H1 := by
  intro hMix hComp ⟨A, hA, hSol⟩
  apply hMix
  let enc : List (Bool × List Bool × List Bool × List Bool) → List (List Bool × List Bool × List Bool) := fun F =>
    ([], [], [false]) :: F.map fun c =>
      if c.1 then (false :: false :: c.2.1, false :: false :: c.2.2.1, false :: false :: c.2.2.2)
      else (false :: false :: c.2.1, false :: false :: c.2.2.1, [])
  refine ⟨fun F => (A (enc F)).tail.tail, hComp A hA, fun F ⟨a, ha⟩ => ?_⟩
  have hEx : ∃ a' : List Bool, ∀ c ∈ enc F,
      c.1.length < a'.length ∧ c.2.1.length < a'.length ∧ c.2.2.length < a'.length ∧
      let b1 := a'[c.1.length]?.getD false
      let b2 := a'[c.2.1.length]?.getD false
      let b3 := a'[c.2.2.length]?.getD false
      (b1 = false ∧ b2 = true ∧ b3 = true) ∨
      (b1 = true ∧ b2 = false ∧ b3 = true) ∨
      (b1 = true ∧ b2 = true ∧ b3 = false) := by
    refine ⟨true :: false :: a, fun c hc => ?_⟩
    rcases List.mem_cons.mp hc with rfl | hmem
    · simp
    · rcases List.mem_map.mp hmem with ⟨c0, hc0, rfl⟩
      have h0 := ha c0 hc0
      cases hfl : c0.1
      · simp only [hfl, Bool.false_eq_true, ↓reduceIte] at h0 ⊢
        obtain ⟨h1, h2, hne⟩ := h0
        simp only [List.length_cons, List.length_nil, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
        refine ⟨by omega, by omega, by omega, ?_⟩
        cases hb1 : a[c0.2.1.length]?.getD false <;> cases hb2 : a[c0.2.2.1.length]?.getD false <;>
          simp only [hb1, hb2] at hne ⊢ <;> first | exact absurd rfl hne | decide
      · simp only [hfl, ↓reduceIte] at h0 ⊢
        obtain ⟨h1, h2, h3, hsat⟩ := h0
        simp only [List.length_cons, List.getElem?_cons_succ]
        exact ⟨by omega, by omega, by omega, hsat⟩
  have hOut := hSol (enc F) hEx
  have hAnc := hOut ([], [], [false]) (List.mem_cons_self ..)
  cases hAF : A (enc F) with
  | nil => simp [hAF] at hAnc
  | cons x0 tl0 =>
    cases htl0 : tl0 with
    | nil => simp [hAF, htl0] at hAnc
    | cons x1 tl1 =>
      simp only [hAF, htl0, List.length_cons, List.length_nil, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.getD_some] at hAnc
      have hx0 : x0 = true := by
        rcases hAnc.2.2.2 with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, _, _⟩
        · rw [h1] at h2; cases h2
        · rw [h1] at h2; cases h2
        · exact h1
      subst hx0
      dsimp only
      rw [hAF, htl0]; simp only [List.tail_cons]
      intro c hc
      have hmc := hOut (if c.1 then (false :: false :: c.2.1, false :: false :: c.2.2.1, false :: false :: c.2.2.2)
        else (false :: false :: c.2.1, false :: false :: c.2.2.1, []))
        (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨c, hc, rfl⟩))
      cases hfl : c.1
      · simp only [hfl, Bool.false_eq_true, ↓reduceIte, hAF, htl0, List.length_cons, List.length_nil,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some] at hmc ⊢
        refine ⟨by omega, by omega, ?_⟩
        rcases hmc.2.2.2 with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨_, _, h3⟩
        · rw [h1, h2]; decide
        · rw [h1, h2]; decide
        · cases h3
      · simp only [hfl, ↓reduceIte, hAF, htl0, List.length_cons, List.getElem?_cons_succ] at hmc ⊢
        exact ⟨by omega, by omega, by omega, hmc.2.2.2⟩

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R3_H1_R1_H1_R2
