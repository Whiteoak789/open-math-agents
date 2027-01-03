import OMAReductions.R_Mandelbrot_MLC_R2
import Mathlib

-- Step Mandelbrot.MLC.R2.H2
-- Credit: @Zauberio

/-! Open connected neighborhood bases imply `LocallyConnectedSpace mandelbrotSet`. -/

open Mandelbrot

theorem OMA.solution : OMA.R_Mandelbrot_MLC_R2.H2 := by
  intro h
  rw [locallyConnectedSpace_iff_subsets_isOpen_isConnected]
  intro x U hU
  obtain ⟨W, hWU, hWopen, hxW⟩ := mem_nhds_iff.mp hU
  obtain ⟨V, hVW, hVopen, hxV, hVconn⟩ := h x W hWopen hxW
  exact ⟨V, hVW.trans hWU, hVopen, hxV, hVconn⟩
