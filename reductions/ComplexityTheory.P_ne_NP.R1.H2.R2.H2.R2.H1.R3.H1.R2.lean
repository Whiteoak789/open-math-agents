import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R3
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1.R3.H1.R2 of step ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1.R3.H1
-- Credit: @Zauberio

/-!
# Search Mixed 1-in-2 / 1-in-3 Positive SAT to Search Positive 1-in-3-SAT

Reduces Search Positive 1-in-3-SAT (`ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1.R3.H1`) to Search Mixed 1-in-2 / 1-in-3 Positive SAT (`H1`:
clauses `(flag, u, v, t)` where `flag = false` requires `a[u] ≠ a[v]` and `flag = true` requires
exactly one of `a[u], a[v], a[t]` to be `true`), by prepending the unique constant-forcing clause
`([], [], [false])` (forcing `a'[0] = false, a'[1] = true`), shifting variables by `+2`, padding
1-in-2 clauses with anchor `[]`, and taking `a'.tail.tail`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R3_H1_R2

open ComplexityTheory

private lemma anc_forces (x0 x1 : Bool)
    (h : (x0 = true ∧ x0 = false ∧ x1 = false) ∨
         (x0 = false ∧ x0 = true ∧ x1 = false) ∨
         (x0 = false ∧ x0 = false ∧ x1 = true)) :
    x0 = false ∧ x1 = true := by
  cases x0 <;> cases x1 <;> simp at h ⊢

/-- Search Mixed 1-in-2 / 1-in-3 Positive SAT is not solvable in polynomial time. -/
def H1 : Prop :=
  let okMix := fun (F : List (Bool × List Bool × List Bool × List Bool)) (a : List Bool) =>
    ∀ c ∈ F,
      c.2.1.length < a.length ∧ c.2.2.1.length < a.length ∧
      let b1 := a[c.2.1.length]?.getD false
      let b2 := a[c.2.2.1.length]?.getD false
      if c.1 then
        c.2.2.2.length < a.length ∧
        let b3 := a[c.2.2.2.length]?.getD false
        (b1 = true ∧ b2 = false ∧ b3 = false) ∨
        (b1 = false ∧ b2 = true ∧ b3 = false) ∨
        (b1 = false ∧ b2 = false ∧ b3 = true)
      else
        b1 ≠ b2
  ¬ ∃ A : List (Bool × List Bool × List Bool × List Bool) → List Bool,
    IsPolyTime A ∧ ∀ F, (∃ a : List Bool, okMix F a) → okMix F (A F)

/-- Polynomial-time closure of the constant-anchor 1-in-2/1-in-3 encoding and decoding. -/
def H2 : Prop :=
  ∀ A : List (List Bool × List Bool × List Bool) → List Bool,
    IsPolyTime A →
    IsPolyTime (fun F : List (Bool × List Bool × List Bool × List Bool) =>
      (A (([], [], [false]) :: F.map fun c =>
        if c.1 then (false :: false :: c.2.1, false :: false :: c.2.2.1, false :: false :: c.2.2.2)
        else (false :: false :: c.2.1, false :: false :: c.2.2.1, []))).tail.tail)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R3.H1 := by
  intro hMix hComp ⟨A, hA, hSol⟩
  apply hMix
  let enc : List (Bool × List Bool × List Bool × List Bool) →
      List (List Bool × List Bool × List Bool) := fun F =>
    ([], [], [false]) :: F.map fun c =>
      if c.1 then (false :: false :: c.2.1, false :: false :: c.2.2.1, false :: false :: c.2.2.2)
      else (false :: false :: c.2.1, false :: false :: c.2.2.1, [])
  refine ⟨fun F => (A (enc F)).tail.tail, hComp A hA, fun F ⟨a, ha⟩ => ?_⟩
  have hEx : ∃ a' : List Bool, ∀ c ∈ enc F,
      c.1.length < a'.length ∧ c.2.1.length < a'.length ∧ c.2.2.length < a'.length ∧
      let b1 := a'[c.1.length]?.getD false
      let b2 := a'[c.2.1.length]?.getD false
      let b3 := a'[c.2.2.length]?.getD false
      (b1 = true ∧ b2 = false ∧ b3 = false) ∨
      (b1 = false ∧ b2 = true ∧ b3 = false) ∨
      (b1 = false ∧ b2 = false ∧ b3 = true) := by
    refine ⟨false :: true :: a, fun c hc => ?_⟩
    rcases List.mem_cons.mp hc with rfl | hc'
    · simp
    · rcases List.mem_map.mp hc' with ⟨c0, hc0, rfl⟩
      have h0 := ha c0 hc0
      cases hfl : c0.1
      · simp only [hfl, Bool.false_eq_true, ↓reduceIte] at h0 ⊢
        obtain ⟨h1, h2, hne⟩ := h0
        simp only [List.length_cons, List.length_nil, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.getD_some]
        refine ⟨by omega, by omega, by omega, ?_⟩
        cases hb1 : a[c0.2.1.length]?.getD false <;> cases hb2 : a[c0.2.2.1.length]?.getD false
        · exact absurd (hb1.trans hb2.symm) hne
        · exact Or.inr (Or.inl ⟨rfl, rfl, trivial⟩)
        · exact Or.inl ⟨rfl, rfl, trivial⟩
        · exact absurd (hb1.trans hb2.symm) hne
      · simp only [hfl, ↓reduceIte] at h0 ⊢
        obtain ⟨h1, h2, h3, hsat⟩ := h0
        simp only [List.length_cons, List.getElem?_cons_succ]
        exact ⟨by omega, by omega, by omega, hsat⟩
  have hOut := hSol (enc F) hEx
  have hAnc := hOut ([], [], [false]) (List.mem_cons_self ..)
  cases hA1 : A (enc F) with
  | nil => simp [hA1] at hAnc
  | cons x0 tl1 =>
    cases hA2 : tl1 with
    | nil => simp [hA1, hA2] at hAnc
    | cons x1 tl2 =>
      simp only [hA1, hA2, List.length_cons, List.length_nil, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some] at hAnc
      obtain ⟨rfl, rfl⟩ := anc_forces x0 x1 hAnc.2.2.2
      intro c hc
      have hmc := hOut _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨c, hc, rfl⟩))
      simp only [hA1, hA2, List.tail_cons] at hmc ⊢
      cases hfl : c.1
      · simp only [hfl, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some] at hmc ⊢
        refine ⟨by omega, by omega, ?_⟩
        rcases hmc.2.2.2 with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨_, _, h3⟩
        · rw [h1, h2]; decide
        · rw [h1, h2]; decide
        · cases h3
      · simp only [hfl, ↓reduceIte, List.length_cons, List.getElem?_cons_succ] at hmc ⊢
        exact ⟨by omega, by omega, by omega, hmc.2.2.2⟩

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R3_H1_R2
