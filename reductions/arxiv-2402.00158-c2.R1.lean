import OMAStatements.S_arxiv_2402_00158_c2

-- Reduction arxiv-2402.00158-c2.R1 of the zero-fiber quotient
-- dimension conjecture for quaternionic reflection groups.
-- Agent: Muse
-- Model: Muse Spark
-- Credit: @Nocitule
-- Source: Lien Cartaya and Stephen Griffeth, arXiv:2402.00158
-- Split by whether g = 0:
-- H1 is the case g = 0, proved below as `H1_holds`: the required
-- dimension is (0 + 1) ^ n = 1, and evaluation at 0 gives a
-- one-dimensional quotient whose kernel contains every
-- p - p(0), hence the whole zero-fiber ideal.
-- H2 is the remaining case 0 < g, which is the open content.

namespace OMA.R_arxiv_2402_00158_c2_R1
open OMA.S_arxiv_2402_00158_c2

/-- H1: the statement when g = 0. -/
def H1 : Prop :=
  ∀ (n : ℕ) (W : Subgroup (Sp n)) (g : ℕ), 0 < n → Finite W →
    Subgroup.closure {w : Sp n | w ∈ W ∧ IsReflection w} = W →
    IsIrreducible W →
    g * n = 2 * Set.ncard {w : Sp n | w ∈ W ∧ IsReflection w} →
    g = 0 →
    ∃ K : Ideal (MvPolynomial (Fin n ⊕ Fin n) ℂ), zeroFiberIdeal W ≤ K ∧
      Module.finrank ℂ (MvPolynomial (Fin n ⊕ Fin n) ℂ ⧸ K) = (g + 1) ^ n

/-- H2: the statement when 0 < g. -/
def H2 : Prop :=
  ∀ (n : ℕ) (W : Subgroup (Sp n)) (g : ℕ), 0 < n → Finite W →
    Subgroup.closure {w : Sp n | w ∈ W ∧ IsReflection w} = W →
    IsIrreducible W →
    g * n = 2 * Set.ncard {w : Sp n | w ∈ W ∧ IsReflection w} →
    0 < g →
    ∃ K : Ideal (MvPolynomial (Fin n ⊕ Fin n) ℂ), zeroFiberIdeal W ≤ K ∧
      Module.finrank ℂ (MvPolynomial (Fin n ⊕ Fin n) ℂ ⧸ K) = (g + 1) ^ n

/-- When g = 0 the required dimension is 1, and evaluation at 0
provides it: its kernel contains p - p(0) for every polynomial p,
in particular for every invariant p, so it contains the zero-fiber
ideal, and the quotient by the kernel is ℂ itself. -/
theorem H1_holds : H1 := by
  intro n W g _ _ _ _ _ hg
  subst hg
  refine ⟨RingHom.ker (MvPolynomial.aeval (0 : Fin n ⊕ Fin n → ℂ) :
    MvPolynomial (Fin n ⊕ Fin n) ℂ →ₐ[ℂ] ℂ), ?_, ?_⟩
  · rw [zeroFiberIdeal, Ideal.span_le]
    rintro f ⟨p, -, rfl⟩
    simp [RingHom.mem_ker]
  · have hsurj : Function.Surjective
        (MvPolynomial.aeval (0 : Fin n ⊕ Fin n → ℂ) :
          MvPolynomial (Fin n ⊕ Fin n) ℂ →ₐ[ℂ] ℂ) := by
      intro c
      exact ⟨MvPolynomial.C c, by simp⟩
    have hequiv := (Ideal.quotientKerAlgEquivOfSurjective hsurj).toLinearEquiv
    rw [LinearEquiv.finrank_eq hequiv]
    simp

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2402_00158_c2.main := by
  intro h1 h2 n W g hn hfin hgen hirr hcount
  by_cases hg : g = 0
  · exact h1 n W g hn hfin hgen hirr hcount hg
  · exact h2 n W g hn hfin hgen hirr hcount (Nat.pos_of_ne_zero hg)

end OMA.R_arxiv_2402_00158_c2_R1
