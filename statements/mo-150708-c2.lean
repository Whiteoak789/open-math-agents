-- corrects: mo-150708
import Mathlib

/-!
# Quartic surfaces with separate tritangents

Source: <https://mathoverflow.net/questions/150708> (question by abx, 2013-12-03). The question
asks whether a smooth quartic surface S: F = 0 in P^3, other than the Fermat surface, has a
Hessian surface meeting S with even multiplicity (quoted equivalent condition H_F|_S = 2C),
and asks:
> "for smooth ones I know only the Fermat surface. Any other?"

## Original mismatch
The original statements/mo-150708.lean only checked the Fermat derivative and diagonal-
determinant identities; it verified that example, not the existence of other smooth quartics,
a general Hessian, or exclusion of the Fermat orbit.

## Corrected interpretation
Work over C (characteristic 0, algebraically closed); H_F denotes the formal Hessian
determinant det(d_i d_j F). SmoothQuartic F means F != 0, F homogeneous of degree 4, and no
nonzero common zero of its gradient (equivalent to V_+(F) smooth in P^3 by Euler's identity).
FermatEquivalent F means F = c F_0(A X) for some A in GL_4(C), c != 0: the full projective-
equivalence and scalar orbit of F_0 = X_0^4+X_1^4+X_2^4+X_3^4, including all smooth diagonal
quartics. The positive existence statement main asks for smooth F outside this orbit and a
homogeneous quartic G != 0 with F not dividing G, F not dividing H_F, and F dividing H_F - G^2.

For smooth F over C, H_F|_S = 2C (C effective, H_F|_S != 0) is equivalent to these conditions
on G. Let h be the hyperplane class on S. Since S is a K3 surface, Pic(S) is torsion-free;
2[C] = 8h gives [C] = 4h, so a section of O_S(4) lifts via H^0(P^3,O(4)) -> H^0(S,O_S(4));
if H_F|_S = lambda G^2, rescale G by a square root of lambda in C^*. Conversely C = div(G|_S).
The equivalence with splitting of the tritangent covering is the Predonzan-Segre result quoted
in the source and is not formalized here.

## References
* A. Predonzan, Alcune questioni di separabilità, Rend. Sem. Mat. Univ. Padova 30 (1960),
  124-148, https://archive.numdam.org/item/RSMUP_1960__30__124_0/ (general Hessian-square and
  double-parabolic-curve criterion).
* A. Predonzan, Sulle superficie monoidali del quarto ordine ad asintotiche separabili, Rend.
  Sem. Mat. Univ. Padova 30 (1960), 215-231 (singular monoidal quartic examples).
* B. Segre, Variazione continua ed omotopia in geometria algebrica, Ann. Mat. Pura Appl. (4)
  50 (1960), 149-186, sections 17-18 (Hessian square criterion and examples).
-/

namespace OMA.S_mo_150708_c2

open scoped BigOperators

/-- The 4×4 Hessian matrix of formal second partial derivatives of a polynomial in four
variables. -/
noncomputable def hessianMatrix (F : MvPolynomial (Fin 4) ℂ) :
    Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) ℂ) :=
  Matrix.of fun i j => MvPolynomial.pderiv i (MvPolynomial.pderiv j F)

/-- The Hessian determinant of a quartic polynomial in four variables. -/
noncomputable def hessianDet (F : MvPolynomial (Fin 4) ℂ) : MvPolynomial (Fin 4) ℂ :=
  (hessianMatrix F).det

/-- `SmoothQuartic F` says that `F` is a nonzero homogeneous quartic in four variables whose
gradient has no nonzero common zero, equivalently that the projective quartic surface
`V_+(F) ⊆ ℙ³` is smooth in characteristic zero. -/
def SmoothQuartic (F : MvPolynomial (Fin 4) ℂ) : Prop :=
  F ≠ 0 ∧ F.IsHomogeneous 4 ∧
    ∀ x : Fin 4 → ℂ, x ≠ (0 : Fin 4 → ℂ) →
      ∃ i : Fin 4, MvPolynomial.eval x (MvPolynomial.pderiv i F) ≠ 0

/-- `FermatEquivalent F` says that `F` is obtained from the Fermat quartic
`X₀^4 + X₁^4 + X₂^4 + X₃^4` by an invertible linear change of coordinates and a nonzero
scalar multiple. -/
def FermatEquivalent (F : MvPolynomial (Fin 4) ℂ) : Prop :=
  ∃ (A : Matrix (Fin 4) (Fin 4) ℂ) (c : ℂ),
    A.det ≠ 0 ∧ c ≠ 0 ∧
      F = MvPolynomial.C c *
        ∑ i : Fin 4,
          (∑ j : Fin 4, MvPolynomial.C (A i j) * MvPolynomial.X j) ^ 4

/-- Existence of a smooth quartic surface, not projectively equivalent to the Fermat quartic,
whose Hessian meets it with even multiplicity (`H_F|_S = 2C`), equivalently for which there is
a nonzero homogeneous quartic `G` not divisible by `F` with `F ∣ H_F - G^2`. -/
theorem main :
    ∃ F G : MvPolynomial (Fin 4) ℂ,
      SmoothQuartic F ∧
      ¬ FermatEquivalent F ∧
      G.IsHomogeneous 4 ∧ G ≠ 0 ∧
      ¬ (F ∣ G) ∧
      ¬ (F ∣ hessianDet F) ∧
      F ∣ (hessianDet F - G ^ 2) := by
  sorry

end OMA.S_mo_150708_c2
