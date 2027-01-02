import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R3_H1_R1
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1.R3.H1.R1.H1.R3 of step ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1.R3.H1.R1.H1
-- Credit: @Zauberio

/-!
# Search Positive 2-in-3-SAT with Unit Assignments
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R3_H1_R1_H1_R3

open ComplexityTheory

/-- Search Positive 2-in-3-SAT with Unit Assignments is not solvable in polynomial time. -/
def H1 : Prop :=
  let okU := fun (p : List (List Bool × List Bool × List Bool) × List (Bool × List Bool)) (a : List Bool) =>
    (∀ c ∈ p.1,
      c.1.length < a.length ∧ c.2.1.length < a.length ∧ c.2.2.length < a.length ∧
      let b1 := a[c.1.length]?.getD false
      let b2 := a[c.2.1.length]?.getD false
      let b3 := a[c.2.2.length]?.getD false
      (b1 = false ∧ b2 = true ∧ b3 = true) ∨
      (b1 = true ∧ b2 = false ∧ b3 = true) ∨
      (b1 = true ∧ b2 = true ∧ b3 = false)) ∧
    (∀ u ∈ p.2, u.2.length < a.length ∧ a[u.2.length]?.getD false = u.1)
  ¬ ∃ A : List (List Bool × List Bool × List Bool) × List (Bool × List Bool) → List Bool,
    IsPolyTime A ∧ ∀ p, (∃ a : List Bool, okU p a) → okU p (A p)

/-- Polynomial-time closure of anchor unit-assignment encoding for Positive 2-in-3-SAT. -/
def H2 : Prop :=
  ∀ A : List (List Bool × List Bool × List Bool) → List Bool,
    IsPolyTime A →
    IsPolyTime (fun p : List (List Bool × List Bool × List Bool) × List (Bool × List Bool) =>
      (A (([], [], [false]) ::
        ((p.1.map fun c => (false :: false :: c.1, false :: false :: c.2.1, false :: false :: c.2.2)) ++
         (p.2.map fun u => if u.1 then (false :: false :: u.2, [], [false]) else (false :: false :: u.2, [], []))))).tail.tail)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R3_H1_R1.H1 := by
  intro hUnit hComp ⟨A, hA, hSol⟩
  apply hUnit
  let enc : List (List Bool × List Bool × List Bool) × List (Bool × List Bool) →
      List (List Bool × List Bool × List Bool) := fun p =>
    ([], [], [false]) ::
      ((p.1.map fun c => (false :: false :: c.1, false :: false :: c.2.1, false :: false :: c.2.2)) ++
       (p.2.map fun u => if u.1 then (false :: false :: u.2, [], [false]) else (false :: false :: u.2, [], [])))
  refine ⟨fun p => (A (enc p)).tail.tail, hComp A hA, fun p ⟨a, ha1, ha2⟩ => ?_⟩
  have hEx : ∃ a' : List Bool, ∀ c ∈ enc p,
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
    · rcases List.mem_append.mp hmem with hf | hu
      · rcases List.mem_map.mp hf with ⟨c0, hc0, rfl⟩
        obtain ⟨h1, h2, h3, hsat⟩ := ha1 c0 hc0
        simp only [List.length_cons, List.getElem?_cons_succ]
        exact ⟨by omega, by omega, by omega, hsat⟩
      · rcases List.mem_map.mp hu with ⟨u0, hu0, rfl⟩
        obtain ⟨hlen, hval⟩ := ha2 u0 hu0
        cases huf : u0.1
        · simp only [huf, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil,
            List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some] at hval ⊢
          exact ⟨by omega, by omega, by omega, Or.inl ⟨hval, trivial, trivial⟩⟩
        · simp only [huf, ↓reduceIte, List.length_cons, List.length_nil,
            List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some] at hval ⊢
          exact ⟨by omega, by omega, by omega, Or.inr (Or.inr ⟨hval, trivial, trivial⟩)⟩
  have hOut := hSol (enc p) hEx
  have hAnc := hOut ([], [], [false]) (List.mem_cons_self ..)
  cases hAF : A (enc p) with
  | nil => simp [hAF] at hAnc
  | cons x0 tl0 =>
    cases htl0 : tl0 with
    | nil => simp [hAF, htl0] at hAnc
    | cons x1 tl1 =>
      simp only [hAF, htl0, List.length_cons, List.length_nil, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.getD_some] at hAnc
      have hx01 : x0 = true ∧ x1 = false := by
        rcases hAnc.2.2.2 with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, _, h3⟩
        · rw [h1] at h2; cases h2
        · rw [h1] at h2; cases h2
        · exact ⟨h1, h3⟩
      rcases hx01 with ⟨rfl, rfl⟩
      dsimp only
      rw [hAF, htl0]; simp only [List.tail_cons]
      refine ⟨?_, ?_⟩
      · intro c hc
        have hmc := hOut (false :: false :: c.1, false :: false :: c.2.1, false :: false :: c.2.2)
          (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩)))
        simp only [hAF, htl0, List.length_cons, List.getElem?_cons_succ] at hmc ⊢
        exact ⟨by omega, by omega, by omega, hmc.2.2.2⟩
      · intro u hu
        have hmu := hOut (if u.1 then (false :: false :: u.2, [], [false]) else (false :: false :: u.2, [], []))
          (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr ⟨u, hu, rfl⟩)))
        cases huf : u.1
        · simp only [huf, Bool.false_eq_true, ↓reduceIte, hAF, htl0, List.length_cons, List.length_nil,
            List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some] at hmu ⊢
          refine ⟨by omega, ?_⟩
          rcases hmu.2.2.2 with ⟨h, _, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h⟩
          · exact h
          · cases h
          · cases h
        · simp only [huf, ↓reduceIte, hAF, htl0, List.length_cons, List.length_nil,
            List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some] at hmu ⊢
          refine ⟨by omega, ?_⟩
          rcases hmu.2.2.2 with ⟨_, _, h⟩ | ⟨_, h, _⟩ | ⟨h, _, _⟩
          · cases h
          · cases h
          · exact h

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R3_H1_R1_H1_R3
