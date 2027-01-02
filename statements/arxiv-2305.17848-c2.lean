-- corrects: arxiv-2305.17848
import Mathlib

/-!
# Is the Mandelbug (the degree 2 Mandelbulb of White and Nylander) connected?

Source: https://arxiv.org/abs/2305.17848 (version 2). Abstract: "It is an open problem of White
whether Mandelbulbs in higher dimensions are connected." Section 1, caption of Figure 1: "While it
is known that the Mandelbrot set is connected, it is not known whether the Mandelbug is
connected." The Mandelbug is the degree 2 Mandelbulb in ℝ³.

**What was wrong.** The statement was Lemma 1 of the source, a count of the elements of a finite
set in the ring of integers modulo p². The source proves it.

**What changed.** The connectedness of the Mandelbug is stated.

Notes.
* Section 1.1 of the source: the point with the spherical coordinates r, θ, φ is
  r (cos φ cos θ, cos φ sin θ, sin φ). Its square has the coordinates r², 2θ, 2φ. The Mandelbulb is
  the set of the c in ℝ³ for which the orbit of 0 under X ↦ X² + c stays bounded.
* Here r is the Euclidean norm, φ = arcsin (z / r) is in [-π/2, π/2] and θ is the argument of
  x + i y. On the axis x = y = 0 the angle θ is not determined, and the source makes no choice. The
  convention of Mathlib is used there, so θ = 0. The point 0 has r = 0 and its square is 0.
* The points c = (a, b, 0) of the set form the usual Mandelbrot set.
* The source asks a question. In Section 4.19 it says that the Mandelbulb is most likely connected.
  The positive answer is stated. Other degrees and other coordinates are not in this statement.
* The set contains 0, so it is not empty. Boundedness and connectedness do not depend on the choice
  of the norm on ℝ³.
-/

namespace OMA.S_arxiv_2305_17848_c2

/-- The square of a point of ℝ³ in spherical coordinates: the radius is squared and the two angles
are doubled. -/
noncomputable def square (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let r : ℝ := Real.sqrt (v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2)
  let θ : ℝ := Complex.arg (⟨v.1, v.2.1⟩ : ℂ)
  let φ : ℝ := Real.arcsin (v.2.2 / r)
  (r ^ 2 * (Real.cos (2 * φ) * Real.cos (2 * θ)),
    r ^ 2 * (Real.cos (2 * φ) * Real.sin (2 * θ)),
    r ^ 2 * Real.sin (2 * φ))

/-- The Mandelbug: the parameters c for which the orbit of 0 under X ↦ X² + c is bounded. -/
def mandelbug : Set (ℝ × ℝ × ℝ) :=
  {c | ∃ B : ℝ, ∀ n : ℕ, ‖(fun v : ℝ × ℝ × ℝ => square v + c)^[n] 0‖ ≤ B}

/-- The Mandelbug is connected. -/
theorem main : IsConnected mandelbug := by
  sorry

end OMA.S_arxiv_2305_17848_c2
