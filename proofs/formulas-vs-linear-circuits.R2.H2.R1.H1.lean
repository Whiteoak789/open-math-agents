import OMAReductions.R_formulas_vs_linear_circuits_R2_H2_R1
import Mathlib

open OMA.S_formulas_vs_linear_circuits

-- Credit: @nlhoahiep
-- Credit: @TheBeems

/- The identity circuit on one bit, measured by whether both sides are inhabited. -/

private def idCircuit : Circuit := { gates := [], out := 0 }

private noncomputable def inhabitedMeasure :
    ((Fin 1 → Bool) → Prop) → ((Fin 1 → Bool) → Prop) → ℕ :=
  fun P Q =>
    @ite ℕ ((∃ x, P x) ∧ (∃ y, Q y)) (Classical.propDecidable _) 1 0

private lemma measure_eq (P Q : (Fin 1 → Bool) → Prop) :
    inhabitedMeasure P Q =
      @ite ℕ ((∃ x, P x) ∧ (∃ y, Q y)) (Classical.propDecidable _) 1 0 := rfl

private lemma measure_le_one (P Q : (Fin 1 → Bool) → Prop) :
    inhabitedMeasure P Q ≤ 1 := by
  by_cases h : (∃ x, P x) ∧ (∃ y, Q y)
  · rw [measure_eq, if_pos h]
  · rw [measure_eq, if_neg h]
    omega

private lemma row_split (P Q : (Fin 1 → Bool) → Prop) (b : (Fin 1 → Bool) → Bool) :
    inhabitedMeasure P Q ≤
      inhabitedMeasure (fun x => P x ∧ b x = true) Q +
        inhabitedMeasure (fun x => P x ∧ b x = false) Q := by
  by_cases hQ : ∃ y, Q y
  · by_cases hP : ∃ x, P x
    · rcases hP with ⟨x, hx⟩
      have hleft : (∃ z, P z) ∧ (∃ y, Q y) := ⟨⟨x, hx⟩, hQ⟩
      by_cases hb : b x = true
      · have hmid : (∃ z, P z ∧ b z = true) ∧ (∃ y, Q y) :=
          ⟨⟨x, hx, hb⟩, hQ⟩
        rw [measure_eq, measure_eq, measure_eq, if_pos hleft, if_pos hmid]
        omega
      · have hb' : b x = false := by
          cases hbx : b x
          · rfl
          · exact absurd hbx hb
        have hright : (∃ z, P z ∧ b z = false) ∧ (∃ y, Q y) :=
          ⟨⟨x, hx, hb'⟩, hQ⟩
        rw [measure_eq, measure_eq, measure_eq, if_pos hleft, if_pos hright]
        omega
    · have hneg : ¬ ((∃ x, P x) ∧ (∃ y, Q y)) := by
        intro h
        exact hP h.1
      rw [measure_eq, if_neg hneg]
      omega
  · have hneg : ¬ ((∃ x, P x) ∧ (∃ y, Q y)) := by
      intro h
      exact hQ h.2
    rw [measure_eq, if_neg hneg]
    omega

private lemma col_split (P Q : (Fin 1 → Bool) → Prop) (b : (Fin 1 → Bool) → Bool) :
    inhabitedMeasure P Q ≤
      inhabitedMeasure P (fun y => Q y ∧ b y = true) +
        inhabitedMeasure P (fun y => Q y ∧ b y = false) := by
  by_cases hP : ∃ x, P x
  · by_cases hQ : ∃ y, Q y
    · rcases hQ with ⟨y, hy⟩
      have hleft : (∃ x, P x) ∧ (∃ z, Q z) := ⟨hP, ⟨y, hy⟩⟩
      by_cases hb : b y = true
      · have hmid : (∃ x, P x) ∧ (∃ z, Q z ∧ b z = true) :=
          ⟨hP, ⟨y, hy, hb⟩⟩
        rw [measure_eq, measure_eq, measure_eq, if_pos hleft, if_pos hmid]
        omega
      · have hb' : b y = false := by
          cases hby : b y
          · rfl
          · exact absurd hby hb
        have hright : (∃ x, P x) ∧ (∃ z, Q z ∧ b z = false) :=
          ⟨hP, ⟨y, hy, hb'⟩⟩
        rw [measure_eq, measure_eq, measure_eq, if_pos hleft, if_pos hright]
        omega
    · have hneg : ¬ ((∃ x, P x) ∧ (∃ y, Q y)) := by
        intro h
        exact hQ h.2
      rw [measure_eq, if_neg hneg]
      omega
  · have hneg : ¬ ((∃ x, P x) ∧ (∃ y, Q y)) := by
      intro h
      exact hP h.1
    rw [measure_eq, if_neg hneg]
    omega

private lemma eval_bit (b : Bool) :
    idCircuit.eval (List.ofFn (fun _ : Fin 1 => b)) = b := by
  unfold Circuit.eval Circuit.wireValues idCircuit
  simp only [List.foldl_nil]
  rw [List.getD_append (List.ofFn (fun _ : Fin 1 => b)) [false, true] false 0 (by simp)]
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp

theorem OMA.solution : OMA.R_formulas_vs_linear_circuits_R2_H2_R1.H1 := by
  intro _k
  refine ⟨1, idCircuit, inhabitedMeasure, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · constructor
    · intro i _w _hw
      exact Fin.elim0 i
    · decide
  · decide
  · intro P Q _hsep
    exact measure_le_one P Q
  · intro P Q b
    exact row_split P Q b
  · intro P Q b
    exact col_split P Q b
  · have htrue : ∃ x : Fin 1 → Bool, idCircuit.eval (List.ofFn x) = true :=
      ⟨fun _ => true, eval_bit true⟩
    have hfalse : ∃ y : Fin 1 → Bool, idCircuit.eval (List.ofFn y) = false :=
      ⟨fun _ => false, eval_bit false⟩
    have hboth : (∃ x, idCircuit.eval (List.ofFn x) = true) ∧
        (∃ y, idCircuit.eval (List.ofFn y) = false) :=
      ⟨htrue, hfalse⟩
    rw [measure_eq, if_pos hboth]
    omega
