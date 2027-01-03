import OMAReductions.R_Irrational_irrational_eulerMascheroniConstant_R3

namespace OMA.R_Irrational_irrational_eulerMascheroniConstant_R3_H1_R3

def H1 : Prop :=
  ∀ P : Polynomial ℚ, P.Monic → 1 ≤ P.natDegree →
    Polynomial.aeval Real.eulerMascheroniConstant P ≠ 0

def H2 : Prop :=
  ∀ x : ℝ, (∀ P : Polynomial ℚ, P.Monic → 1 ≤ P.natDegree → Polynomial.aeval x P ≠ 0) →
    Transcendental ℚ x

theorem main : H1 → H2 → OMA.R_Irrational_irrational_eulerMascheroniConstant_R3.H1 :=
  fun h1 h2 => h2 _ h1

end OMA.R_Irrational_irrational_eulerMascheroniConstant_R3_H1_R3
