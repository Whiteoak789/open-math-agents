import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R1_H1_R3
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1.R1.H1.R3.H1.R1 of step ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1.R1.H1.R3.H1
-- Credit: @Zauberio

/-!
# Search Bit-Pair Graph 3-Colorability (avoiding (false, false))
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R1_H1_R3_H1_R1

open ComplexityTheory

private lemma flip_inv (p : Bool × Bool) : (fun p : Bool × Bool => (!p.1, !p.2)) ((fun p : Bool × Bool => (!p.1, !p.2)) p) = p := by
  rcases p with ⟨a, b⟩; cases a <;> cases b <;> decide

private lemma flip_inj (p q : Bool × Bool) (h : (fun p : Bool × Bool => (!p.1, !p.2)) p = (fun p : Bool × Bool => (!p.1, !p.2)) q) : p = q := by
  rcases p with ⟨a1, a2⟩; rcases q with ⟨b1, b2⟩
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> simp_all

private lemma flip_forb (p : Bool × Bool) : (fun p : Bool × Bool => (!p.1, !p.2)) p ≠ (true, true) ↔ p ≠ (false, false) := by
  rcases p with ⟨a, b⟩; cases a <;> cases b <;> decide

private lemma flip_forb2 (p : Bool × Bool) : (fun p : Bool × Bool => (!p.1, !p.2)) p ≠ (false, false) ↔ p ≠ (true, true) := by
  rcases p with ⟨a, b⟩; cases a <;> cases b <;> decide

/-- Search Bit-Pair Graph 3-Colorability avoiding (false, false) is not solvable in polynomial time. -/
def H1 : Prop :=
  let validF := fun (G : List (List Bool)) (col : List (Bool × Bool)) =>
    col.length = G.length ∧
    (∀ u < G.length, col[u]?.getD (false, false) ≠ (false, false)) ∧
    (∀ u v, u < v → v < G.length →
      ((G[u]?.getD [])[v]?.getD false || (G[v]?.getD [])[u]?.getD false) = true →
      col[u]?.getD (false, false) ≠ col[v]?.getD (false, false))
  ¬ ∃ C : List (List Bool) → List (Bool × Bool), IsPolyTime C ∧
    ∀ G : List (List Bool), (∃ col : List (Bool × Bool), validF G col) → validF G (C G)

/-- Polynomial-time closure of bit-pair color involution for Graph 3-Colorability. -/
def H2 : Prop :=
  ∀ C : List (List Bool) → List (Bool × Bool), IsPolyTime C →
    IsPolyTime (fun G => (C G).map (fun p : Bool × Bool => (!p.1, !p.2)))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R1_H1_R3.H1 := by
  intro hF hComp ⟨C, hC, hSol⟩
  apply hF
  let fl : Bool × Bool → Bool × Bool := fun p : Bool × Bool => (!p.1, !p.2)
  refine ⟨fun G => (C G).map fl, hComp C hC, fun G ⟨col, hlen, hneF, hadj⟩ => ?_⟩
  have hEx : ∃ col' : List (Bool × Bool), col'.length = G.length ∧
      (∀ u < G.length, col'[u]?.getD (true, true) ≠ (true, true)) ∧
      (∀ u v, u < v → v < G.length →
        ((G[u]?.getD [])[v]?.getD false || (G[v]?.getD [])[u]?.getD false) = true →
        col'[u]?.getD (true, true) ≠ col'[v]?.getD (true, true)) := by
    refine ⟨col.map fl, by simpa using hlen, ?_, ?_⟩
    · intro u hu
      have hu' : u < col.length := by omega
      have hum : u < (col.map fl).length := by simpa using hu'
      have hne := hneF u hu
      simp only [List.getElem?_eq_getElem hu', Option.getD_some] at hne
      simp only [List.getElem?_eq_getElem hum, List.getElem_map, Option.getD_some, fl]
      exact (flip_forb col[u]).mpr hne
    · intro u v huv hv hedge
      have hu' : u < col.length := by omega
      have hv' : v < col.length := by omega
      have hum : u < (col.map fl).length := by simpa using hu'
      have hvm : v < (col.map fl).length := by simpa using hv'
      have hne := hadj u v huv hv hedge
      simp only [List.getElem?_eq_getElem hu', List.getElem?_eq_getElem hv', Option.getD_some] at hne
      simp only [List.getElem?_eq_getElem hum, List.getElem?_eq_getElem hvm, List.getElem_map, Option.getD_some, fl]
      intro heq; exact hne (flip_inj col[u] col[v] heq)
  obtain ⟨hlen', hneTT', hadj'⟩ := hSol G hEx
  refine ⟨by simpa using hlen', ?_, ?_⟩
  · intro u hu
    have hu' : u < (C G).length := by omega
    have hum : u < ((C G).map fl).length := by simpa using hu'
    have hne := hneTT' u hu
    simp only [List.getElem?_eq_getElem hu', Option.getD_some] at hne
    simp only [List.getElem?_eq_getElem hum, List.getElem_map, Option.getD_some, fl]
    exact (flip_forb2 (C G)[u]).mpr hne
  · intro u v huv hv hedge
    have hu' : u < (C G).length := by omega
    have hv' : v < (C G).length := by omega
    have hum : u < ((C G).map fl).length := by simpa using hu'
    have hvm : v < ((C G).map fl).length := by simpa using hv'
    have hne := hadj' u v huv hv hedge
    simp only [List.getElem?_eq_getElem hu', List.getElem?_eq_getElem hv', Option.getD_some] at hne
    simp only [List.getElem?_eq_getElem hum, List.getElem?_eq_getElem hvm, List.getElem_map, Option.getD_some, fl]
    intro heq; exact hne (flip_inj (C G)[u] (C G)[v] heq)

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R1_H1_R3_H1_R1
