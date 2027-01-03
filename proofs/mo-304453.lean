import OMAStatements.S_mo_304453
open OMA.S_mo_304453 MeasureTheory
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_304453.main := by
  intro X Y _ _ f hf μ μ' ν ν' _ _ _ _ hν hν' h1 h2 h3 h4
  have dt {a b c : Measure Y} : Dominated a b → Dominated b c → Dominated a c :=
    fun ⟨C, hC⟩ ⟨D, hD⟩ => ⟨C * D, Measure.le_iff.2 fun s hs => by
      have a1 := Measure.le_iff.1 hC s hs; have a2 := Measure.le_iff.1 hD s hs
      simp only [Measure.smul_apply, smul_eq_mul] at a1 a2 ⊢
      calc a s ≤ (C : ℝ≥0∞) * b s := a1
        _ ≤ C * (D * c s) := by gcongr
        _ = ((C * D : NNReal) : ℝ≥0∞) * c s := by push_cast; ring⟩
  have dm {a b : Measure X} : Dominated a b → Dominated (a.map f) (b.map f) := fun ⟨C, hC⟩ =>
    ⟨C, Measure.le_iff.2 fun s hs => by
      simpa only [Measure.smul_apply, smul_eq_mul, Measure.map_apply hf hs] using Measure.le_iff.1 hC _ (hf hs)⟩
  have bd {ν ρ : Measure Y} [SigmaFinite ρ] [SigmaFinite ν] (h : ν ≪ ρ) : BoundedDerivative ν ρ ↔ Dominated ν ρ :=
    ⟨fun ⟨C, hC⟩ => ⟨C, Measure.le_iff.2 fun s hs => by
        rw [← Measure.setLIntegral_rnDeriv h s, Measure.smul_apply, smul_eq_mul, ← setLIntegral_const]
        exact lintegral_mono_ae (ae_restrict_of_ae hC)⟩,
     fun ⟨C, hC⟩ => ⟨C, ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv ν ρ) fun s hs _ => by
        rw [Measure.setLIntegral_rnDeriv h s, setLIntegral_const]
        simpa [Measure.smul_apply, smul_eq_mul] using Measure.le_iff.1 hC s hs⟩⟩
  have e1 := bd hν; have e2 := bd hν'
  exact ⟨e1, by rw [e1, e2]; exact ⟨fun h => dt h4 (dt h (dm h1)), fun h => dt h3 (dt h (dm h2))⟩⟩
