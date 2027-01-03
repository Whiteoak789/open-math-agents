import OMAReductions.R_Mandelbrot_MLC_general_exponent_R3

namespace OMA.R_Mandelbrot_MLC_general_exponent_R3_H1_R2

open Mandelbrot

def H1 : Prop :=
  ∀ (n : ℕ) (x : multibrotSet n) (k : ℕ),
    ∃ V : Set (multibrotSet n),
      V ⊆ Metric.ball x (1 / ((k : ℝ) + 1)) ∧ IsOpen V ∧ x ∈ V ∧ IsConnected V

def H2 : Prop :=
  ∀ (n : ℕ) (x : multibrotSet n) (U : Set (multibrotSet n)),
    IsOpen U → x ∈ U → ∃ k : ℕ, Metric.ball x (1 / ((k : ℝ) + 1)) ⊆ U

theorem main : H1 → H2 → OMA.R_Mandelbrot_MLC_general_exponent_R3.H1 := by
  intro h1 h2 n x U hU hxU
  obtain ⟨k, hksub⟩ := h2 n x U hU hxU
  obtain ⟨V, hVsub, hVopen, hxV, hVconn⟩ := h1 n x k
  exact ⟨V, hVsub.trans hksub, hVopen, hxV, hVconn⟩

end OMA.R_Mandelbrot_MLC_general_exponent_R3_H1_R2
