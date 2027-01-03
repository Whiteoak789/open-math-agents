import OMAReductions.R_mo_150071_R1_H1_R1

-- Step mo-150071.R1.H1.R1.H1: hypothesis H1 of reduction mo-150071.R1.H1.R1
-- Credit: @CainMinami

open OMA.S_mo_150071

theorem OMA.solution : OMA.R_mo_150071_R1_H1_R1.H1 := by
  intro G _ S _ hfin _ hcone
  let ω : Ultrafilter ℕ := Ultrafilter.of Filter.cofinite
  have hω : (ω : Filter ℕ) ≤ Filter.cofinite := Ultrafilter.of_le Filter.cofinite
  let d : ℕ → ℝ := fun n => (n : ℝ) + 1
  have hd_pos : ∀ n, 0 < d n := fun n => by positivity
  have hd_atTop_nat : Filter.Tendsto d Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun n => by dsimp [d]; linarith) tendsto_natCast_atTop_atTop
  have hd_top : Filter.Tendsto d (ω : Filter ℕ) Filter.atTop :=
    hd_atTop_nat.mono_left (hω.trans_eq Nat.cofinite_eq_atTop)
  rcases hcone ω hω d hd_pos hd_top with ⟨T, _, _, φ, K, _, hsurj, hbilip⟩
  have hbdd : ∃ M : ℝ, ∀ g h : G, wordDist S g h ≤ M := by
    have hfin_range : (Set.range (fun p : G × G => wordDist S p.1 p.2)).Finite :=
      Set.finite_range _
    rcases hfin_range.bddAbove with ⟨M, hM⟩
    exact ⟨M, fun g h => hM ⟨(g, h), rfl⟩⟩
  rcases hbdd with ⟨M, hM⟩
  have hx0 : IsConeSeq S ω d (fun _ => (1 : G)) := by
    refine ⟨max M 0, Filter.Eventually.of_forall fun n => ?_⟩
    have h1 : wordDist S (1 : G) 1 ≤ M := hM 1 1
    have h2 : (1 : ℝ) ≤ d n := by dsimp [d]; linarith
    have h3 : 0 ≤ max M 0 := le_max_right M 0
    nlinarith [le_max_left M 0]
  let t0 : T := (φ ⟨fun _ => 1, hx0⟩).1
  rcases hsurj (t0, (0 : ℝ)) with ⟨x1, hx1⟩
  rcases hsurj (t0, (1 : ℝ)) with ⟨x2, hx2⟩
  have hdist : dist (φ x1) (φ x2) = 1 := by
    rw [hx1, hx2, Prod.dist_eq]
    simp
  have hdiv_zero : Filter.Tendsto (fun n => M / d n) (ω : Filter ℕ) (nhds 0) :=
    tendsto_const_nhds.div_atTop hd_top
  have hseq_zero : Filter.Tendsto (fun n => wordDist S (x1.1 n) (x2.1 n) / d n)
      (ω : Filter ℕ) (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiv_zero ?_ ?_
    · intro n
      exact div_nonneg (by unfold wordDist; positivity) (hd_pos n).le
    · intro n
      exact div_le_div_of_nonneg_right (hM (x1.1 n) (x2.1 n)) (hd_pos n).le
  have hcone_zero : coneDist S ω d x1.1 x2.1 = 0 := hseq_zero.limsup_eq
  have hle := (hbilip x1 x2).2
  rw [hdist, hcone_zero, mul_zero] at hle
  exfalso
  linarith
