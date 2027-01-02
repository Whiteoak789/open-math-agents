import OMAStatements.S_arxiv_1901_04855

private lemma bump_bd (b : ContDiffBump (1 / 2 : ℝ)) (j : ℕ) :
    ∃ B : ℝ, ∀ x, |iteratedDeriv j b x| ≤ B := by
  have hc : HasCompactSupport (iteratedDeriv j b) := by
    induction j with
    | zero => simpa using b.hasCompactSupport
    | succ j ih => rw [iteratedDeriv_succ]; exact ih.deriv
  exact hc.exists_bound_of_continuous (ContDiff.continuous_iteratedDeriv j (b.contDiff (n := (j : ℕ∞))) (by simp))

private lemma ind_le_bump {b : ContDiffBump (1 / 2 : ℝ)} {s : Set ℝ} {x : ℝ}
    (hs : ∀ y ∈ s, |y - 1 / 2| ≤ b.rIn) : s.indicator 1 x ≤ b x := by
  by_cases h : x ∈ s
  · simp [h, b.one_of_mem_closedBall (by simpa [Real.dist_eq] using hs x h)]
  · simp [h, b.nonneg]

private lemma bump_le_ind {b : ContDiffBump (1 / 2 : ℝ)} {s : Set ℝ} {x : ℝ}
    (hs : ∀ y ∉ s, b.rOut ≤ |y - 1 / 2|) : b x ≤ s.indicator 1 x := by
  by_cases h : x ∈ s
  · simp [h, b.le_one]
  · simp [h, b.zero_of_le_dist (by simpa [Real.dist_eq] using hs x h)]

theorem OMA.solution : type_of% @OMA.S_arxiv_1901_04855.main := by
  intro δ hd hu
  let p : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 2, 1 / 2 + δ, by norm_num, by linarith⟩
  let m : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 2 - δ / 2, 1 / 2, by linarith, by linarith⟩
  refine ⟨p, m, fun n => p.contDiff, fun n => m.contDiff, p.hasCompactSupport, m.hasCompactSupport,
    bump_bd p, bump_bd m, fun x => ⟨?_, ?_, ?_, ?_⟩⟩
  · exact ind_le_bump fun y ⟨a, b⟩ => abs_le.2 ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  · exact bump_le_ind fun y h => by
      simp only [Set.mem_Icc, not_and_or, not_le] at h
      rw [le_abs']; dsimp [m]; rcases h with h | h <;> (first | left; linarith | right; linarith)
  · exact ind_le_bump fun y ⟨a, b⟩ => abs_le.2 ⟨by dsimp [p]; linarith, by dsimp [p]; linarith⟩
  · exact bump_le_ind fun y h => by
      simp only [Set.mem_Icc, not_and_or, not_le] at h
      rw [le_abs']; dsimp [p]; rcases h with h | h <;> (first | left; linarith | right; linarith)
