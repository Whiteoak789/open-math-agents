import OMAReductions.R_Mandelbrot_MLC_R2

namespace OMA.R_Mandelbrot_MLC_R2_H1_R1

open Mandelbrot

def H1 : Prop :=
  ∀ (x : mandelbrotSet) (r : ℝ), 0 < r →
    ∃ V : Set mandelbrotSet, V ⊆ Metric.ball x r ∧ IsOpen V ∧ x ∈ V ∧ IsConnected V

def H2 : Prop :=
  ∀ (x : mandelbrotSet) (U : Set mandelbrotSet),
    IsOpen U → x ∈ U → ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ U

theorem main : H1 → H2 → OMA.R_Mandelbrot_MLC_R2.H1 := by
  intro h1 h2 x U hU hxU
  obtain ⟨r, hrpos, hrsub⟩ := h2 x U hU hxU
  obtain ⟨V, hVsub, hVopen, hxV, hVconn⟩ := h1 x r hrpos
  exact ⟨V, hVsub.trans hrsub, hVopen, hxV, hVconn⟩

end OMA.R_Mandelbrot_MLC_R2_H1_R1
