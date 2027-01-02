import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R4_H1_R3_H1_R3
import Mathlib

-- Step ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R3.H3.R4.H1.R3.H1.R3.H2
-- Credit: @Zauberio

/-! Output-alphabet equivalence closure for bitwise complement on `TM2ComputableInPolyTime`. -/

open Turing StateTransition in
theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R4_H1_R3_H1_R3.H2 := by
  intro fp ⟨cF⟩
  let notEquiv : Bool ≃ Bool := ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
  refine ⟨{ tm := cF.tm
            inputAlphabet := cF.inputAlphabet
            outputAlphabet := cF.outputAlphabet.trans notEquiv
            time := cF.time
            outputsFun := fun p => by
              have hmap : List.map (cF.outputAlphabet.trans notEquiv).invFun ((fp p).map (!·)) =
                  List.map cF.outputAlphabet.invFun (fp p) := by
                induction fp p with
                | nil => rfl
                | cons b t ih => simp [notEquiv, ih]
              change EvalsToInTime cF.tm.step _
                (Option.map (haltList cF.tm) (some (List.map (cF.outputAlphabet.trans notEquiv).invFun ((fp p).map (!·))))) _
              rw [hmap]
              exact cF.outputsFun p }⟩
