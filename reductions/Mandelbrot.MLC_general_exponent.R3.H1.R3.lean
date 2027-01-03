import OMAReductions.R_Mandelbrot_MLC_general_exponent_R3

namespace OMA.R_Mandelbrot_MLC_general_exponent_R3_H1_R3

open Mandelbrot

def H1 : Prop :=
  ∀ (n : ℕ) (x : multibrotSet n) (U : Set (multibrotSet n)),
    IsOpen U → x ∈ U →
    ∃ V : Set (multibrotSet n), V ⊆ U ∧ IsOpen V ∧ x ∈ V ∧ IsPreconnected V

def H2 : Prop :=
  ∀ (n : ℕ) (x : multibrotSet n) (V : Set (multibrotSet n)),
    x ∈ V → IsPreconnected V → IsConnected V

theorem main : H1 → H2 → OMA.R_Mandelbrot_MLC_general_exponent_R3.H1 := by
  intro h1 h2 n x U hU hxU
  obtain ⟨V, hVsub, hVopen, hxV, hVpre⟩ := h1 n x U hU hxU
  exact ⟨V, hVsub, hVopen, hxV, h2 n x V hxV hVpre⟩

end OMA.R_Mandelbrot_MLC_general_exponent_R3_H1_R3
