import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R2_H1_R1
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1.R2.H1.R1.H1.R3 of step ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1.R2.H1.R1.H1
-- Credit: @Zauberio

/-!
# Schaefer Reduction: Search Positive 2-in-3-SAT to Search Monotone NAE-3-SAT
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R2_H1_R1_H1_R3

open ComplexityTheory

private lemma four_mnae_iff_2in3 (b1 b2 b3 : Bool) :
    ((b1 || b2 || b3) = true ∧ (!b1 || !b2 || !b3) = true) ∧
    ((b1 || b2) = true) ∧ ((b1 || b3) = true) ∧ ((b2 || b3) = true) ↔
    ((b1 = false ∧ b2 = true ∧ b3 = true) ∨
     (b1 = true ∧ b2 = false ∧ b3 = true) ∨
     (b1 = true ∧ b2 = true ∧ b3 = false)) := by
  cases b1 <;> cases b2 <;> cases b3 <;> decide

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

/-- Search Positive 2-in-3-SAT is not solvable in polynomial time. -/
def H1 : Prop :=
  let ok2 := fun (F : List (List Bool × List Bool × List Bool)) (a : List Bool) =>
    ∀ c ∈ F,
      c.1.length < a.length ∧ c.2.1.length < a.length ∧ c.2.2.length < a.length ∧
      let b1 := a[c.1.length]?.getD false
      let b2 := a[c.2.1.length]?.getD false
      let b3 := a[c.2.2.length]?.getD false
      (b1 = false ∧ b2 = true ∧ b3 = true) ∨
      (b1 = true ∧ b2 = false ∧ b3 = true) ∨
      (b1 = true ∧ b2 = true ∧ b3 = false)
  ¬ ∃ A : List (List Bool × List Bool × List Bool) → List Bool,
    IsPolyTime A ∧ ∀ F, (∃ a : List Bool, ok2 F a) → ok2 F (A F)

/-- Polynomial-time closure of 4-clause monotone NAE encoding and symmetry-broken `.tail` decoding. -/
def H2 : Prop :=
  ∀ A : List (List Bool × List Bool × List Bool) → List Bool,
    IsPolyTime A →
    IsPolyTime (fun F : List (List Bool × List Bool × List Bool) =>
      let w0 := A ((F.map fun c =>
        [(false :: c.1, false :: c.2.1, false :: c.2.2),
         (false :: c.1, false :: c.2.1, []),
         (false :: c.1, false :: c.2.2, []),
         (false :: c.2.1, false :: c.2.2, [])]).flatten)
      (if w0.headD false then w0.map (!·) else w0).tail)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R2_H1_R1.H1 := by
  intro h2in3 hComp ⟨A, hA, hSol⟩
  apply h2in3
  let enc : List (List Bool × List Bool × List Bool) → List (List Bool × List Bool × List Bool) := fun F =>
    (F.map fun c =>
      [(false :: c.1, false :: c.2.1, false :: c.2.2),
       (false :: c.1, false :: c.2.1, []),
       (false :: c.1, false :: c.2.2, []),
       (false :: c.2.1, false :: c.2.2, [])]).flatten
  refine ⟨fun F => let w0 := A (enc F); (if w0.headD false then w0.map (!·) else w0).tail,
    hComp A hA, fun F ⟨a, ha⟩ => ?_⟩
  have hEx : ∃ w : List Bool, ∀ c ∈ enc F,
      c.1.length < w.length ∧ c.2.1.length < w.length ∧ c.2.2.length < w.length ∧
      let v1 := w[c.1.length]?.getD false
      let v2 := w[c.2.1.length]?.getD false
      let v3 := w[c.2.2.length]?.getD false
      (v1 || v2 || v3) = true ∧ (!v1 || !v2 || !v3) = true := by
    refine ⟨false :: a, fun c hc => ?_⟩
    rcases List.mem_flatten.mp hc with ⟨ls, hls, hc_in⟩
    rcases List.mem_map.mp hls with ⟨c0, hc0, rfl⟩
    obtain ⟨h1, h2, h3, hsat⟩ := ha c0 hc0
    obtain ⟨⟨h1a, h1b⟩, h12, h13, h23⟩ := (four_mnae_iff_2in3 _ _ _).mpr hsat
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc_in
    rcases hc_in with rfl | rfl | rfl | rfl <;>
      simp only [List.length_cons, List.length_nil, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.getD_some, Bool.or_false, Bool.not_false, Bool.or_true]
    · exact ⟨by omega, by omega, by omega, h1a, h1b⟩
    · exact ⟨by omega, by omega, by omega, h12, trivial⟩
    · exact ⟨by omega, by omega, by omega, h13, trivial⟩
    · exact ⟨by omega, by omega, by omega, h23, trivial⟩
  have hOut0 := hSol (enc F) hEx
  set w0 := A (enc F)
  set w := if w0.headD false then w0.map (!·) else w0
  have hw_hd : w.headD false = false := by
    dsimp only [w]
    by_cases hh : w0.headD false = true
    · simp only [hh, ↓reduceIte]
      cases hw0 : w0 with
      | nil => simp [hw0] at hh
      | cons b tl => simp [hw0] at hh; subst hh; rfl
    · simp only [hh, ↓reduceIte]; exact Bool.eq_false_iff.mpr hh
  have hw_sat : ∀ c ∈ enc F,
      c.1.length < w.length ∧ c.2.1.length < w.length ∧ c.2.2.length < w.length ∧
      let v1 := w[c.1.length]?.getD false
      let v2 := w[c.2.1.length]?.getD false
      let v3 := w[c.2.2.length]?.getD false
      (v1 || v2 || v3) = true ∧ (!v1 || !v2 || !v3) = true := by
    dsimp only [w]; split_ifs
    · exact mnae_comp (enc F) w0 hOut0
    · exact hOut0
  intro c hc
  have hmem : ∀ q ∈
      [(false :: c.1, false :: c.2.1, false :: c.2.2),
       (false :: c.1, false :: c.2.1, []),
       (false :: c.1, false :: c.2.2, []),
       (false :: c.2.1, false :: c.2.2, [])], q ∈ enc F :=
    fun q hq => List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨c, hc, rfl⟩, hq⟩
  have hq1 := hw_sat (false :: c.1, false :: c.2.1, false :: c.2.2) (hmem _ (by simp))
  have hq2 := hw_sat (false :: c.1, false :: c.2.1, []) (hmem _ (by simp))
  have hq3 := hw_sat (false :: c.1, false :: c.2.2, []) (hmem _ (by simp))
  have hq4 := hw_sat (false :: c.2.1, false :: c.2.2, []) (hmem _ (by simp))
  cases hw_eq : w with
  | nil => simp [hw_eq] at hq1
  | cons b0 tl =>
    simp only [hw_eq, List.headD_cons] at hw_hd
    subst hw_hd
    simp only [hw_eq, List.length_cons, List.length_nil, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.getD_some, Bool.or_false, Bool.not_false, Bool.or_true] at hq1 hq2 hq3 hq4
    dsimp only
    have htail_eq : (if (A (enc F)).headD false = true then (A (enc F)).map (!·) else A (enc F)).tail = tl := by
      change w.tail = tl; rw [hw_eq]; rfl
    rw [htail_eq]
    refine ⟨by omega, by omega, by omega, ?_⟩
    exact (four_mnae_iff_2in3 _ _ _).mp ⟨hq1.2.2.2, hq2.2.2.2.1, hq3.2.2.2.1, hq4.2.2.2.1⟩

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R2_H1_R1_H1_R3
