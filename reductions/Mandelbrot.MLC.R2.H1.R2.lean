import OMAReductions.R_Mandelbrot_MLC_R2

namespace OMA.R_Mandelbrot_MLC_R2_H1_R2

open Mandelbrot

def H1 : Prop :=
  ∀ (x : mandelbrotSet) (k : ℕ),
    ∃ V : Set mandelbrotSet,
      V ⊆ Metric.ball x (1 / ((k : ℝ) + 1)) ∧ IsOpen V ∧ x ∈ V ∧ IsConnected V

def H2 : Prop :=
  ∀ (x : mandelbrotSet) (U : Set mandelbrotSet),
    IsOpen U → x ∈ U → ∃ k : ℕ, Metric.ball x (1 / ((k : ℝ) + 1)) ⊆ U

theorem main : H1 → H2 → OMA.R_Mandelbrot_MLC_R2.H1 := by
  intro h1 h2 x U hU hxU
  obtain ⟨k, hksub⟩ := h2 x U hU hxU
  obtain ⟨V, hVsub, hVopen, hxV, hVconn⟩ := h1 x k
  exact ⟨V, hVsub.trans hksub, hVopen, hxV, hVconn⟩

end OMA.R_Mandelbrot_MLC_R2_H1_R2
