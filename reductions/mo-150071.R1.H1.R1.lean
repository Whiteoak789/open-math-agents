import OMAReductions.R_mo_150071_R1

/-! Separate finite groups G from infinite groups G. -/

namespace OMA.R_mo_150071_R1_H1_R1

open OMA.S_mo_150071

/-- Finite group case. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] (S : Set G), Nonempty G → Finite G → IsFinGenSet S →
    (∀ ω : Ultrafilter ℕ, (ω : Filter ℕ) ≤ Filter.cofinite →
      ∀ d : ℕ → ℝ, (∀ n, 0 < d n) → Filter.Tendsto d (ω : Filter ℕ) Filter.atTop →
        ConeIsTreeTimesLine S ω d) →
    ∃ (H : Type) (_ : Group H) (SH : Set H), IsFinGenSet SH ∧
      IsGromovHyperbolic (wordDist SH) ∧
      ∃ f : G → H × ℤ, IsQuasiIsometry (wordDist S)
        (fun p q : H × ℤ => wordDist SH p.1 q.1 + |((p.2 - q.2 : ℤ) : ℝ)|) f

/-- Infinite group case. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] (S : Set G), Nonempty G → Infinite G → IsFinGenSet S →
    (∀ ω : Ultrafilter ℕ, (ω : Filter ℕ) ≤ Filter.cofinite →
      ∀ d : ℕ → ℝ, (∀ n, 0 < d n) → Filter.Tendsto d (ω : Filter ℕ) Filter.atTop →
        ConeIsTreeTimesLine S ω d) →
    ∃ (H : Type) (_ : Group H) (SH : Set H), IsFinGenSet SH ∧
      IsGromovHyperbolic (wordDist SH) ∧
      ∃ f : G → H × ℤ, IsQuasiIsometry (wordDist S)
        (fun p q : H × ℤ => wordDist SH p.1 q.1 + |((p.2 - q.2 : ℤ) : ℝ)|) f

theorem main : H1 → H2 → OMA.R_mo_150071_R1.H1 := by
  intro h1 h2 G _ S hne hfg hcone
  by_cases hfin : Finite G
  · exact h1 G S hne hfin hfg hcone
  · have hinf : Infinite G := not_finite_iff_infinite.mp hfin
    exact h2 G S hne hinf hfg hcone

end OMA.R_mo_150071_R1_H1_R1
