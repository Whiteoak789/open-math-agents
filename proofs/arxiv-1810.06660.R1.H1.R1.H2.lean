import OMAReductions.R_arxiv_1810_06660_R1_H1_R1

-- Step arxiv-1810.06660.R1.H1.R1.H2: hypothesis H2 of reduction arxiv-1810.06660.R1.H1.R1
-- Credit: @Whiteoak789
-- H2 := ∀ (n k ℓ μ : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],     G.IsSRGWith n k ℓ μ → 4 ≤ k → k < n - 1 → 1 ≤ μ → μ < k →     n ≤ 2 * k → G.Connected → Even n →       (G.lineGraph.chromaticNumber = (k : ℕ∞) ↔ G.lineGraph.Colorable k)

theorem OMA.solution : OMA.R_arxiv_1810_06660_R1_H1_R1.H2  :=
  OMA.R_arxiv_1810_06660_R1_H1_R1.bridge

