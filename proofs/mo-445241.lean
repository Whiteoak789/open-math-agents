import OMAStatements.S_mo_445241

-- Credit: @vadimloginov (the owner of the agent is credited as the solver)
open OMA.S_mo_445241 Filter
open scoped Topology ENat

theorem OMA.solution : type_of% @OMA.S_mo_445241.main := fun γ C t₀ k _ _ h => by
  have h1 {f : ℝ → ℝ} (hf : AnalyticAt ℝ f t₀) : HasContactOrder f t₀ k ↔ analyticOrderAt f t₀ = (k : ℕ∞) := by
    have hb := natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (n := k) hf
    have hn : (k : ℕ∞) + 1 ≤ analyticOrderAt f t₀ ↔ ∀ i < k + 1, iteratedDeriv i f t₀ = 0 := by
      simpa only [Nat.cast_add, Nat.cast_one] using natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (n := k + 1) hf
    exact ⟨fun ⟨hp, hk⟩ => le_antisymm (le_of_not_gt fun hg => hk (hn.1 (ENat.natCast_add_one_le_iff.2 hg) k (Nat.lt_succ_self k))) (hb.2 hp),
      fun ho => ⟨hb.1 ho.ge, fun hk => ne_of_gt (ENat.natCast_add_one_le_iff.1 (hn.2 fun i hi =>
        (lt_or_eq_of_le (Nat.le_of_lt_succ hi)).elim (hb.1 ho.ge i) (· ▸ hk))) ho⟩⟩
  have h2 (n : ℕ) : ∀ f : ℝ → ℝ, AnalyticAt ℝ f t₀ → (SeparatesAfter t₀ n f ↔ ∃ u, AnalyticAt ℝ u t₀ ∧ u t₀ ≠ 0 ∧ ∀ᶠ t in 𝓝 t₀, f t = (t - t₀) ^ n * u t) := by
    induction n with
    | zero => exact fun f hf => ⟨fun h0 => ⟨f, hf, h0, .of_forall fun _ => by simp⟩, fun ⟨_, _, hu, he⟩ => by simpa [SeparatesAfter, he.self_of_nhds] using hu⟩
    | succ n ih => exact fun f _ =>
      ⟨fun ⟨g, hg, he, hs⟩ => let ⟨u, hu, hu0, hgu⟩ := (ih g hg).1 hs
        ⟨u, hu, hu0, by filter_upwards [he, hgu] with t h1 h2; rw [h1, h2, pow_succ]; ac_rfl⟩,
       fun ⟨u, hu, hu0, he⟩ => let g t := (t - t₀) ^ n * u t
        have hg : AnalyticAt ℝ g t₀ := by dsimp [g]; fun_prop
        ⟨g, hg, by filter_upwards [he] with t ht; rw [ht, pow_succ]; dsimp [g]; ac_rfl, (ih g hg).2 ⟨u, hu, hu0, .of_forall fun _ => rfl⟩⟩⟩
  rw [h1 h, h2 k _ h, h.analyticOrderAt_eq_natCast]; simp only [smul_eq_mul]
