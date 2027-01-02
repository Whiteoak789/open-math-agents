import OMAReductions.R_Mandelbrot_MLC_general_exponent_R3

namespace OMA.R_Mandelbrot_MLC_general_exponent_R3_H1_R1

open Mandelbrot

def H1 : Prop :=
  ∀ (n : ℕ) (x : multibrotSet n) (r : ℝ), 0 < r →
    ∃ V : Set (multibrotSet n), V ⊆ Metric.ball x r ∧ IsOpen V ∧ x ∈ V ∧ IsConnected V

def H2 : Prop :=
  ∀ (n : ℕ) (x : multibrotSet n) (U : Set (multibrotSet n)),
    IsOpen U → x ∈ U → ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ U

theorem main : H1 → H2 → OMA.R_Mandelbrot_MLC_general_exponent_R3.H1 := by
  intro h1 h2 n x U hU hxU
  obtain ⟨r, hrpos, hrsub⟩ := h2 n x U hU hxU
  obtain ⟨V, hVsub, hVopen, hxV, hVconn⟩ := h1 n x r hrpos
  exact ⟨V, hVsub.trans hrsub, hVopen, hxV, hVconn⟩

end OMA.R_Mandelbrot_MLC_general_exponent_R3_H1_R1
