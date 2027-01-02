-- corrects: arxiv-2406.14032
import Mathlib

/-!
# Can the quadratrix truly square the circle?

Source: https://arxiv.org/abs/2406.14032 (v1), L. Cruz and S. Koshkin, Can the quadratrix truly
square the circle?, Question 1: "Can one square the circle with straightedge, compass, right
anglesector, and reverse right anglesector?" The paper says: "this question is still open today,
but the answer is likely negative".

**What was wrong.** The first statement had the Schanuel conjecture as a hypothesis. That
conditional answer is proved in the paper (Theorem 5). The paper's question, without this
hypothesis, was not stated.

**What changed.** The hypothesis is removed. Only the question on the circle is stated, with the
answer that the paper expects.

Notes.
* `Constructible` is the set SA of Definition 4 of the paper. By Theorem 2 of the paper it is the
  set of the real numbers constructible from a unit segment with these four tools. The two
  anglesectors give x ↦ sin(πx), and x ↦ arcsin(x)/π for |x| ≤ 1.
* To square the unit circle is to construct a segment of length √π. As the set is closed under
  squares and square roots, this is the same as to construct π.
* The inverse of 0 is 0 in Mathlib, so the rule for inverses adds nothing at 0.
* Known: the answer is negative if the Schanuel conjecture is true (Theorem 5 of the paper). The
  paper's Conjecture 1, that π is not algebraically based, implies it too.
-/

namespace OMA.S_arxiv_2406_14032_c2

/-- The real numbers constructible from a unit segment with straightedge, compass, right
anglesector and reverse right anglesector. -/
inductive Constructible : ℝ → Prop
  | rat (q : ℚ) : Constructible (q : ℝ)
  | add {x y : ℝ} : Constructible x → Constructible y → Constructible (x + y)
  | neg {x : ℝ} : Constructible x → Constructible (-x)
  | mul {x y : ℝ} : Constructible x → Constructible y → Constructible (x * y)
  | inv {x : ℝ} : Constructible x → Constructible x⁻¹
  | sqrt {x : ℝ} : Constructible x → 0 < x → Constructible (Real.sqrt x)
  | sinPi {x : ℝ} : Constructible x → Constructible (Real.sin (Real.pi * x))
  | arcsinDivPi {x : ℝ} : Constructible x → -1 ≤ x → x ≤ 1 →
      Constructible (Real.arcsin x / Real.pi)

/-- The circle cannot be squared with these tools. -/
theorem main :
    ¬ Constructible (Real.sqrt Real.pi) := by sorry

end OMA.S_arxiv_2406_14032_c2
