import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R3
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1.R3.H1.R3 of step ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1.R3.H1
-- Credit: @Zauberio

/-!
# Search Positive 1-in-3-SAT with Unit Assignments to Search Positive 1-in-3-SAT

Reduces Search Positive 1-in-3-SAT (`ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1.R3.H1`) to Search Positive 1-in-3-SAT augmented with fixed
boolean unit assignments `(F, U)` (`H1`), by prepending `([], [], [false])` (forcing anchor `0 =
false` and `1 = true`), shifting variables by `+2`, encoding each unit constraint `(true, u)` as
`(u+2, 0, 0)` and `(false, u)` as `(u+2, 1, 0)`, and decoding via `a'.tail.tail`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R3_H1_R3

open ComplexityTheory

private lemma anc_forces (x0 x1 : Bool)
    (h : (x0 = true ∧ x0 = false ∧ x1 = false) ∨
         (x0 = false ∧ x0 = true ∧ x1 = false) ∨
         (x0 = false ∧ x0 = false ∧ x1 = true)) :
    x0 = false ∧ x1 = true := by
  cases x0 <;> cases x1 <;> simp at h ⊢

/-- Search Positive 1-in-3-SAT with unit assignments is not solvable in polynomial time. -/
def H1 : Prop :=
  let okU := fun (p : List (List Bool × List Bool × List Bool) × List (Bool × List Bool))
      (a : List Bool) =>
    (∀ c ∈ p.1,
      c.1.length < a.length ∧ c.2.1.length < a.length ∧ c.2.2.length < a.length ∧
      let b1 := a[c.1.length]?.getD false
      let b2 := a[c.2.1.length]?.getD false
      let b3 := a[c.2.2.length]?.getD false
      (b1 = true ∧ b2 = false ∧ b3 = false) ∨
      (b1 = false ∧ b2 = true ∧ b3 = false) ∨
      (b1 = false ∧ b2 = false ∧ b3 = true)) ∧
    (∀ u ∈ p.2, u.2.length < a.length ∧ a[u.2.length]?.getD false = u.1)
  ¬ ∃ A : List (List Bool × List Bool × List Bool) × List (Bool × List Bool) → List Bool,
    IsPolyTime A ∧ ∀ p, (∃ a : List Bool, okU p a) → okU p (A p)

/-- Polynomial-time closure of the unit-assignment anchor encoding and decoding. -/
def H2 : Prop :=
  ∀ A : List (List Bool × List Bool × List Bool) → List Bool,
    IsPolyTime A →
    IsPolyTime (fun p : List (List Bool × List Bool × List Bool) × List (Bool × List Bool) =>
      (A (([], [], [false]) ::
        (p.1.map (fun c => (false :: false :: c.1, false :: false :: c.2.1, false :: false :: c.2.2)) ++
         p.2.map (fun u => if u.1 then (false :: false :: u.2, [], [])
                           else (false :: false :: u.2, [false], []))))).tail.tail)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R3.H1 := by
  intro hUnit hComp ⟨A, hA, hSol⟩
  apply hUnit
  let enc : List (List Bool × List Bool × List Bool) × List (Bool × List Bool) →
      List (List Bool × List Bool × List Bool) := fun p =>
    ([], [], [false]) ::
      (p.1.map (fun c => (false :: false :: c.1, false :: false :: c.2.1, false :: false :: c.2.2)) ++
       p.2.map (fun u => if u.1 then (false :: false :: u.2, [], [])
                         else (false :: false :: u.2, [false], [])))
  refine ⟨fun p => (A (enc p)).tail.tail, hComp A hA, fun p ⟨a, ha1, ha2⟩ => ?_⟩
  have hEx : ∃ a' : List Bool, ∀ c ∈ enc p,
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
    · rcases List.mem_append.mp hc' with hcF | hcU
      · rcases List.mem_map.mp hcF with ⟨c0, hc0, rfl⟩
        obtain ⟨h1, h2, h3, hsat⟩ := ha1 c0 hc0
        simp only [List.length_cons, List.getElem?_cons_succ]
        exact ⟨by omega, by omega, by omega, hsat⟩
      · rcases List.mem_map.mp hcU with ⟨u0, hu0, rfl⟩
        obtain ⟨hlen, hval⟩ := ha2 u0 hu0
        cases hu : u0.1
        · rw [hu] at hval
          simp only [hu, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil,
            zero_add, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
          exact ⟨by omega, by omega, by omega, Or.inr (Or.inl ⟨hval, trivial, trivial⟩)⟩
        · rw [hu] at hval
          simp only [hu, ↓reduceIte, List.length_cons, List.length_nil,
            zero_add, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
          exact ⟨by omega, by omega, by omega, Or.inl ⟨hval, trivial, trivial⟩⟩
  have hOut := hSol (enc p) hEx
  have hAnc := hOut ([], [], [false]) (List.mem_cons_self ..)
  cases hA1 : A (enc p) with
  | nil => simp [hA1] at hAnc
  | cons x0 tl1 =>
    cases hA2 : tl1 with
    | nil => simp [hA1, hA2] at hAnc
    | cons x1 tl2 =>
      simp only [hA1, hA2, List.length_cons, List.length_nil, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some] at hAnc
      obtain ⟨rfl, rfl⟩ := anc_forces x0 x1 hAnc.2.2.2
      constructor
      · intro c hc
        have hmc := hOut _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩)))
        simp only [hA1, hA2, List.tail_cons, List.length_cons, List.getElem?_cons_succ] at hmc ⊢
        exact ⟨by omega, by omega, by omega, hmc.2.2.2⟩
      · intro u hu
        have hmu := hOut _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr ⟨u, hu, rfl⟩)))
        simp only [hA1, hA2, List.tail_cons] at hmu ⊢
        cases huf : u.1
        · simp only [huf, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil,
            List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some] at hmu ⊢
          refine ⟨by omega, ?_⟩
          rcases hmu.2.2.2 with ⟨_, h, _⟩ | ⟨h, _, _⟩ | ⟨_, _, h⟩
          · cases h
          · exact h
          · cases h
        · simp only [huf, ↓reduceIte, List.length_cons, List.length_nil,
            List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some] at hmu ⊢
          refine ⟨by omega, ?_⟩
          rcases hmu.2.2.2 with ⟨h, _, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h⟩
          · exact h
          · cases h
          · cases h

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R3_H1_R3
