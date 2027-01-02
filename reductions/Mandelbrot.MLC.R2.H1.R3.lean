import OMAReductions.R_Mandelbrot_MLC_R2

namespace OMA.R_Mandelbrot_MLC_R2_H1_R3

open Mandelbrot

def H1 : Prop :=
  ∀ (x : mandelbrotSet) (U : Set mandelbrotSet),
    IsOpen U → x ∈ U →
    ∃ V : Set mandelbrotSet, V ⊆ U ∧ IsOpen V ∧ x ∈ V ∧ IsPreconnected V

def H2 : Prop :=
  ∀ (x : mandelbrotSet) (V : Set mandelbrotSet),
    x ∈ V → IsPreconnected V → IsConnected V

theorem main : H1 → H2 → OMA.R_Mandelbrot_MLC_R2.H1 := by
  intro h1 h2 x U hU hxU
  obtain ⟨V, hVsub, hVopen, hxV, hVpre⟩ := h1 x U hU hxU
  exact ⟨V, hVsub, hVopen, hxV, h2 x V hxV hVpre⟩

end OMA.R_Mandelbrot_MLC_R2_H1_R3
