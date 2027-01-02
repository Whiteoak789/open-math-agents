import OMAStatements.S_arxiv_2409_17009_c2
import Mathlib

/-! The statement is false, over every field of characteristic 0 (we take the rational numbers). Let

    I = (y^2, x z, x^3 - y z, x^2 y, z^3).

The quotient has the basis 1, x, y, z, x^2, x y, z^2, y z.

* I is licci. With J = (x^2, x z, z^3, y - z^2) and the complete intersection L = (y - z^2, x, z^2),
  I is linked to J by (y^2, x z, x^3 - y z + z^3) and J to L by (y - z^2, x^2, z^3).
* I is smoothable: it is the limit at t = 0 of the eight points (0,0,0), (1,0,0), (-1,0,0), (1,1,0),
  (-2,1,0), (0,0,2), (0,0,-2), (0,1,2), where x, y, z are scaled by t^3, t^5, t^4.
* I has no broken Gorenstein structure. The socle of the quotient is spanned by x y, z^2, y z. If
  S/J is Gorenstein and J/I is cocyclic, two linear forms detect the socle, but it has dimension 3.
  If J = I + (f) with f not a unit mod I, then S/J is not Gorenstein, by linear algebra.

So for this I the two equivalences cannot both hold. -/

namespace BGor
open OMA.S_arxiv_2409_17009_c2 MvPolynomial
noncomputable section
abbrev P := OMA.S_arxiv_2409_17009_c2.Poly ℚ
abbrev x : P := X 0
abbrev y : P := X 1
abbrev z : P := X 2
def mm (a b c : ℕ) : Fin 3 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c
/-- coefficient of x^a y^b z^c -/
def co (a b c : ℕ) (g : P) : ℚ := coeff (mm a b c) g
def I0 : Ideal P := Ideal.span {y^2, x*z, x^3 - y*z, x^2*y, z^3}
/-- normal form with 8 coordinates -/
def nf (c0 c1 c2 c3 c4 c5 c6 c7 : ℚ) : P :=
  C c0 + C c1 * x + C c2 * y + C c3 * z + C c4 * x^2 + C c5 * (x*y) + C c6 * z^2 + C c7 * (y*z)

theorem mm_le (a b c i j k : ℕ) : mm a b c ≤ mm i j k ↔ (a ≤ i ∧ b ≤ j ∧ c ≤ k) := by
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    simp [mm, Finsupp.single_apply] at h0 h1 h2
    exact ⟨h0, h1, h2⟩
  · rintro ⟨h0, h1, h2⟩ t
    fin_cases t <;> simp [mm, Finsupp.single_apply, h0, h1, h2]

theorem mm_sub (a b c i j k : ℕ) : mm i j k - mm a b c = mm (i - a) (j - b) (k - c) := by
  ext t
  fin_cases t <;> simp [mm, Finsupp.single_apply]

theorem mono_eq (a b c : ℕ) : x^a * y^b * z^c = monomial (mm a b c) (1 : ℚ) := by
  simp only [x, y, z, X_pow_eq_monomial, monomial_mul, mm, mul_one]

/-- coefficients of g times a monomial -/
theorem cm (i j k a b c : ℕ) (g : P) : co i j k (g * (x^a * y^b * z^c)) =
    if a ≤ i ∧ b ≤ j ∧ c ≤ k then co (i - a) (j - b) (k - c) g else 0 := by
  rw [mono_eq]
  unfold co
  rw [coeff_mul_monomial']
  by_cases hh : a ≤ i ∧ b ≤ j ∧ c ≤ k
  · rw [if_pos hh, if_pos ((mm_le a b c i j k).mpr hh), mm_sub, mul_one]
  · rw [if_neg hh, if_neg (fun e => hh ((mm_le a b c i j k).mp e))]

theorem co_add (i j k : ℕ) (g h : P) : co i j k (g + h) = co i j k g + co i j k h := coeff_add _ _ _
theorem co_sub (i j k : ℕ) (g h : P) : co i j k (g - h) = co i j k g - co i j k h := by
  unfold co
  simp
theorem co_zero (i j k : ℕ) : co i j k 0 = 0 := coeff_zero _
theorem co_C (i j k : ℕ) (c : ℚ) : co i j k (C c) = if i = 0 ∧ j = 0 ∧ k = 0 then c else 0 := by
  have h : (mm i j k = 0) ↔ (i = 0 ∧ j = 0 ∧ k = 0) := by
    have := mm_le i j k 0 0 0
    have h0 : mm 0 0 0 = 0 := by simp [mm]
    rw [h0] at this
    simpa using this
  unfold co
  rw [coeff_C]
  by_cases hh : i = 0 ∧ j = 0 ∧ k = 0
  · rw [if_pos hh, if_pos (h.mpr hh).symm]
  · rw [if_neg hh, if_neg (fun e => hh (h.mp e.symm))]

theorem I0_form {g : P} (h : g ∈ I0) : ∃ a1 a2 a3 a4 a5 : P,
    g = a1 * (x^0 * y^2 * z^0) + a2 * (x^1 * y^0 * z^1) + a3 * (x^3 * y^0 * z^0)
      - a3 * (x^0 * y^1 * z^1) + a4 * (x^2 * y^1 * z^0) + a5 * (x^0 * y^0 * z^3) := by
  unfold I0 at h
  obtain ⟨a1, w1, hw1, e1⟩ := Ideal.mem_span_insert.mp h
  obtain ⟨a2, w2, hw2, e2⟩ := Ideal.mem_span_insert.mp hw1
  obtain ⟨a3, w3, hw3, e3⟩ := Ideal.mem_span_insert.mp hw2
  obtain ⟨a4, w4, hw4, e4⟩ := Ideal.mem_span_insert.mp hw3
  obtain ⟨a5, e5⟩ := Ideal.mem_span_singleton'.mp hw4
  refine ⟨a1, a2, a3, a4, a5, ?_⟩
  rw [e1, e2, e3, e4, ← e5]
  ring

theorem co_of_mem {g : P} (h : g ∈ I0) :
    co 0 0 0 g = 0 ∧ co 1 0 0 g = 0 ∧ co 0 1 0 g = 0 ∧ co 0 0 1 g = 0 ∧ co 2 0 0 g = 0 ∧
    co 1 1 0 g = 0 ∧ co 0 0 2 g = 0 ∧ co 0 1 1 g + co 3 0 0 g = 0 := by
  obtain ⟨a1, a2, a3, a4, a5, rfl⟩ := I0_form h
  simp only [co_add, co_sub, cm]
  norm_num

theorem g1 : y^2 ∈ I0 := Ideal.subset_span (by simp)
theorem g2 : x*z ∈ I0 := Ideal.subset_span (by simp)
theorem g3 : x^3 - y*z ∈ I0 := Ideal.subset_span (by simp)
theorem g4 : x^2*y ∈ I0 := Ideal.subset_span (by simp)
theorem g5 : z^3 ∈ I0 := Ideal.subset_span (by simp)

theorem red_x (g : P) (c0 c1 c2 c3 c4 c5 c6 c7 : ℚ) (h : g - nf c0 c1 c2 c3 c4 c5 c6 c7 ∈ I0) :
    g * x - nf 0 c0 0 0 c1 c2 0 c4 ∈ I0 := by
  have e : g * x - nf 0 c0 0 0 c1 c2 0 c4 = x * (g - nf c0 c1 c2 c3 c4 c5 c6 c7)
      + (C c3 + C c6 * z + C c7 * y) * (x*z) + C c4 * (x^3 - y*z) + C c5 * (x^2*y) := by
    simp only [nf, C_0]
    ring
  rw [e]
  exact add_mem (add_mem (add_mem (Ideal.mul_mem_left _ _ h) (Ideal.mul_mem_left _ _ g2))
    (Ideal.mul_mem_left _ _ g3)) (Ideal.mul_mem_left _ _ g4)

theorem red_y (g : P) (c0 c1 c2 c3 c4 c5 c6 c7 : ℚ) (h : g - nf c0 c1 c2 c3 c4 c5 c6 c7 ∈ I0) :
    g * y - nf 0 0 c0 0 0 c1 0 c3 ∈ I0 := by
  have e : g * y - nf 0 0 c0 0 0 c1 0 c3 = y * (g - nf c0 c1 c2 c3 c4 c5 c6 c7)
      + (C c2 + C c5 * x + C c7 * z) * y^2 + (C c6 * x^2) * (x*z) + (- C c6 * z) * (x^3 - y*z)
      + C c4 * (x^2*y) := by
    simp only [nf, C_0]
    ring
  rw [e]
  exact add_mem (add_mem (add_mem (add_mem (Ideal.mul_mem_left _ _ h) (Ideal.mul_mem_left _ _ g1))
    (Ideal.mul_mem_left _ _ g2)) (Ideal.mul_mem_left _ _ g3)) (Ideal.mul_mem_left _ _ g4)

theorem red_z (g : P) (c0 c1 c2 c3 c4 c5 c6 c7 : ℚ) (h : g - nf c0 c1 c2 c3 c4 c5 c6 c7 ∈ I0) :
    g * z - nf 0 0 0 c0 0 0 c3 c2 ∈ I0 := by
  have e : g * z - nf 0 0 0 c0 0 0 c3 c2 = z * (g - nf c0 c1 c2 c3 c4 c5 c6 c7)
      + (C c1 + C c4 * x + C c5 * y + C c7 * x^2) * (x*z) + (- C c7 * z) * (x^3 - y*z)
      + C c6 * z^3 := by
    simp only [nf, C_0]
    ring
  rw [e]
  exact add_mem (add_mem (add_mem (Ideal.mul_mem_left _ _ h) (Ideal.mul_mem_left _ _ g2))
    (Ideal.mul_mem_left _ _ g3)) (Ideal.mul_mem_left _ _ g5)

theorem red (g : P) : g - nf (co 0 0 0 g) (co 1 0 0 g) (co 0 1 0 g) (co 0 0 1 g) (co 2 0 0 g)
    (co 1 1 0 g) (co 0 0 2 g) (co 0 1 1 g + co 3 0 0 g) ∈ I0 := by
  induction g using MvPolynomial.induction_on with
  | C c =>
    simp only [co_C]
    have e : C c - nf c 0 0 0 0 0 0 0 = (0 : P) := by
      simp only [nf, C_0]
      ring
    norm_num
    rw [e]
    exact zero_mem _
  | add p q hp hq =>
    simp only [co_add]
    have := add_mem hp hq
    convert this using 1
    simp only [nf, C_add]
    ring
  | mul_X p i hp =>
    have hx : ∀ a b c, co a b c (p * x) = if 1 ≤ a then co (a - 1) b c p else 0 := by
      intro a b c
      have := cm a b c 1 0 0 p
      simpa using this
    have hy : ∀ a b c, co a b c (p * y) = if 1 ≤ b then co a (b - 1) c p else 0 := by
      intro a b c
      have := cm a b c 0 1 0 p
      simpa using this
    have hz : ∀ a b c, co a b c (p * z) = if 1 ≤ c then co a b (c - 1) p else 0 := by
      intro a b c
      have := cm a b c 0 0 1 p
      simpa using this
    fin_cases i
    · have := red_x p _ _ _ _ _ _ _ _ hp
      change p * x - nf (co 0 0 0 (p * x)) (co 1 0 0 (p * x)) (co 0 1 0 (p * x)) (co 0 0 1 (p * x))
        (co 2 0 0 (p * x)) (co 1 1 0 (p * x)) (co 0 0 2 (p * x))
        (co 0 1 1 (p * x) + co 3 0 0 (p * x)) ∈ I0
      simp only [hx]
      norm_num
      exact this
    · have := red_y p _ _ _ _ _ _ _ _ hp
      change p * y - nf (co 0 0 0 (p * y)) (co 1 0 0 (p * y)) (co 0 1 0 (p * y)) (co 0 0 1 (p * y))
        (co 2 0 0 (p * y)) (co 1 1 0 (p * y)) (co 0 0 2 (p * y))
        (co 0 1 1 (p * y) + co 3 0 0 (p * y)) ∈ I0
      simp only [hy]
      norm_num
      exact this
    · have := red_z p _ _ _ _ _ _ _ _ hp
      change p * z - nf (co 0 0 0 (p * z)) (co 1 0 0 (p * z)) (co 0 1 0 (p * z)) (co 0 0 1 (p * z))
        (co 2 0 0 (p * z)) (co 1 1 0 (p * z)) (co 0 0 2 (p * z))
        (co 0 1 1 (p * z) + co 3 0 0 (p * z)) ∈ I0
      simp only [hz]
      norm_num
      exact this

theorem nf_mem {c0 c1 c2 c3 c4 c5 c6 c7 : ℚ} (h : nf c0 c1 c2 c3 c4 c5 c6 c7 ∈ I0) :
    c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0 ∧ c5 = 0 ∧ c6 = 0 ∧ c7 = 0 := by
  have e : nf c0 c1 c2 c3 c4 c5 c6 c7 = C c0 * (x^0*y^0*z^0) + C c1 * (x^1*y^0*z^0)
      + C c2 * (x^0*y^1*z^0) + C c3 * (x^0*y^0*z^1) + C c4 * (x^2*y^0*z^0) + C c5 * (x^1*y^1*z^0)
      + C c6 * (x^0*y^0*z^2) + C c7 * (x^0*y^1*z^1) := by
    simp only [nf]
    ring
  rw [e] at h
  have := co_of_mem h
  simp only [co_add, cm, co_C] at this
  norm_num at this
  exact this

theorem finite_of_pow (a : Ideal P) (n : ℕ) (h : ∀ i, (X i : P)^n ∈ a) :
    Module.Finite ℚ (P ⧸ a) := by
  have hint : Algebra.IsIntegral ℚ (P ⧸ a) := by
    refine ⟨fun q => ?_⟩
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
    induction p using MvPolynomial.induction_on with
    | C c => exact isIntegral_algebraMap (R := ℚ) (A := P ⧸ a) (x := c)
    | add p q hp hq =>
      rw [map_add]
      exact hp.add hq
    | mul_X p i hp =>
      rw [map_mul]
      refine hp.mul (IsIntegral.of_pow (n := n + 1) (Nat.succ_pos n) ?_)
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem.mpr]
      · exact isIntegral_zero
      · rw [pow_succ]
        exact Ideal.mul_mem_right _ _ (h i)
  have hft : Algebra.FiniteType ℚ (P ⧸ a) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℚ a) (Ideal.Quotient.mkₐ_surjective ℚ a)
  exact Algebra.IsIntegral.finite

theorem I0_finite : Module.Finite ℚ (P ⧸ I0) := by
  apply finite_of_pow I0 5
  intro i
  fin_cases i
  · change x^5 ∈ I0
    rw [show x^5 = x^2 * (x^3 - y*z) + z * (x^2*y) by ring]
    exact add_mem (Ideal.mul_mem_left _ _ g3) (Ideal.mul_mem_left _ _ g4)
  · change y^5 ∈ I0
    rw [show y^5 = y^3 * y^2 by ring]
    exact Ideal.mul_mem_left _ _ g1
  · change z^5 ∈ I0
    rw [show z^5 = z^2 * z^3 by ring]
    exact Ideal.mul_mem_left _ _ g5

def aa : Ideal P := Ideal.span {y^2, x*z, x^3 - y*z + z^3}
def JJ : Ideal P := Ideal.span {x^2, x*z, z^3, y - z^2}
def bb : Ideal P := Ideal.span {y - z^2, x^2, z^3}
def LL : Ideal P := Ideal.span {y - z^2, x, z^2}

theorem aa_mem (v c1 c2 c3 : P) (e : v = c1 * y^2 + c2 * (x*z) + c3 * (x^3 - y*z + z^3)) :
    v ∈ aa := by
  rw [e]
  exact add_mem (add_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))))
    (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
theorem bb_mem (v c1 c2 c3 : P) (e : v = c1 * (y - z^2) + c2 * x^2 + c3 * z^3) :
    v ∈ bb := by
  rw [e]
  exact add_mem (add_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))))
    (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
theorem LL_mem (v c1 c2 c3 : P) (e : v = c1 * (y - z^2) + c2 * x + c3 * z^2) :
    v ∈ LL := by
  rw [e]
  exact add_mem (add_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))))
    (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
theorem JJ_mem (v c1 c2 c3 c4 : P)
    (e : v = c1 * x^2 + c2 * (x*z) + c3 * z^3 + c4 * (y - z^2)) : v ∈ JJ := by
  rw [e]
  exact add_mem (add_mem (add_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))))
    (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))))
    (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
theorem I0_mem (v c1 c2 c3 c4 c5 : P)
    (e : v = c1 * y^2 + c2 * (x*z) + c3 * (x^3 - y*z) + c4 * (x^2*y) + c5 * z^3) : v ∈ I0 := by
  rw [e]
  exact add_mem (add_mem (add_mem (add_mem (Ideal.mul_mem_left _ _ g1) (Ideal.mul_mem_left _ _ g2))
    (Ideal.mul_mem_left _ _ g3)) (Ideal.mul_mem_left _ _ g4)) (Ideal.mul_mem_left _ _ g5)

theorem sig {g : P} (h : g ∈ aa) : co 0 1 3 g + co 0 0 5 g - co 3 1 0 g = 0 := by
  unfold aa at h
  obtain ⟨a1, w1, hw1, e1⟩ := Ideal.mem_span_insert.mp h
  obtain ⟨a2, w2, hw2, e2⟩ := Ideal.mem_span_insert.mp hw1
  obtain ⟨a3, e3⟩ := Ideal.mem_span_singleton'.mp hw2
  have e : g = a1 * (x^0 * y^2 * z^0) + a2 * (x^1 * y^0 * z^1) + a3 * (x^3 * y^0 * z^0)
      - a3 * (x^0 * y^1 * z^1) + a3 * (x^0 * y^0 * z^3) := by
    rw [e1, e2, ← e3]
    ring
  rw [e]
  simp only [co_add, co_sub, cm]
  norm_num

theorem tau {g : P} (h : g ∈ bb) : co 1 0 2 g + co 1 1 0 g = 0 := by
  unfold bb at h
  obtain ⟨a1, w1, hw1, e1⟩ := Ideal.mem_span_insert.mp h
  obtain ⟨a2, w2, hw2, e2⟩ := Ideal.mem_span_insert.mp hw1
  obtain ⟨a3, e3⟩ := Ideal.mem_span_singleton'.mp hw2
  have e : g = a1 * (x^0 * y^1 * z^0) - a1 * (x^0 * y^0 * z^2) + a2 * (x^2 * y^0 * z^0)
      + a3 * (x^0 * y^0 * z^3) := by
    rw [e1, e2, ← e3]
    ring
  rw [e]
  simp only [co_add, co_sub, cm]
  norm_num

theorem mul_mem_of_gens {G H : Set P} {c : Ideal P} (h : ∀ p ∈ G, ∀ q ∈ H, p * q ∈ c)
    {s t : P} (hs : s ∈ Ideal.span G) (ht : t ∈ Ideal.span H) : s * t ∈ c := by
  have h1 : Ideal.span G * Ideal.span H ≤ c := by
    rw [Ideal.span_mul_span', Ideal.span_le]
    rintro _ ⟨p, hp, q, hq, rfl⟩
    exact h p hp q hq
  exact h1 (Ideal.mul_mem_mul hs ht)

theorem IJ_aa {s t : P} (hs : s ∈ I0) (ht : t ∈ JJ) : s * t ∈ aa := by
  refine mul_mem_of_gens (G := {y^2, x*z, x^3 - y*z, x^2*y, z^3})
    (H := {x^2, x*z, z^3, y - z^2}) ?_ hs ht
  intro p hp q hq
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact aa_mem _ q 0 0 (by ring)
  · exact aa_mem _ 0 q 0 (by ring)
  · rcases hq with rfl | rfl | rfl | rfl
    · exact aa_mem _ 0 (-(x*z^2)) (x^2) (by ring)
    · exact aa_mem _ 0 (x^3 - y*z) 0 (by ring)
    · exact aa_mem _ (-z^2) (x^2*z^2 + x^2*y) (-(y*z)) (by ring)
    · exact aa_mem _ 0 (-(x^2*z)) y (by ring)
  · rcases hq with rfl | rfl | rfl | rfl
    · exact aa_mem _ 0 (y^2 - y*z^2) (x*y) (by ring)
    · exact aa_mem _ 0 (x^2*y) 0 (by ring)
    · exact aa_mem _ 0 (x*y*z^2) 0 (by ring)
    · exact aa_mem _ (x^2) (-(x*y*z)) 0 (by ring)
  · rcases hq with rfl | rfl | rfl | rfl
    · exact aa_mem _ 0 (x*z^2) 0 (by ring)
    · exact aa_mem _ 0 (z^3) 0 (by ring)
    · exact aa_mem _ (z^2) (-(x^2*z^2 + x^2*y)) (z^3 + y*z) (by ring)
    · exact aa_mem _ 0 (x^2*z) (-z^2) (by ring)

theorem JL_bb {s t : P} (hs : s ∈ JJ) (ht : t ∈ LL) : s * t ∈ bb := by
  refine mul_mem_of_gens (G := {x^2, x*z, z^3, y - z^2})
    (H := {y - z^2, x, z^2}) ?_ hs ht
  intro p hp q hq
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
  rcases hp with rfl | rfl | rfl | rfl
  · exact bb_mem _ 0 q 0 (by ring)
  · rcases hq with rfl | rfl | rfl
    · exact bb_mem _ (x*z) 0 0 (by ring)
    · exact bb_mem _ 0 z 0 (by ring)
    · exact bb_mem _ 0 0 x (by ring)
  · exact bb_mem _ 0 0 q (by ring)
  · exact bb_mem _ q 0 0 (by ring)

theorem I0_le_JJ : I0 ≤ JJ := by
  unfold I0
  rw [Ideal.span_le]
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact JJ_mem _ 0 0 z (y + z^2) (by ring)
  · exact JJ_mem _ 0 1 0 0 (by ring)
  · exact JJ_mem _ x 0 (-1) (-z) (by ring)
  · exact JJ_mem _ y 0 0 0 (by ring)
  · exact JJ_mem _ 0 0 1 0 (by ring)

theorem JJ_le_LL : JJ ≤ LL := by
  unfold JJ
  rw [Ideal.span_le]
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact LL_mem _ 0 x 0 (by ring)
  · exact LL_mem _ 0 z 0 (by ring)
  · exact LL_mem _ 0 0 z (by ring)
  · exact LL_mem _ 1 0 0 (by ring)

theorem aa_le_I0 : aa ≤ I0 := by
  unfold aa
  rw [Ideal.span_le]
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · exact I0_mem _ 1 0 0 0 0 (by ring)
  · exact I0_mem _ 0 1 0 0 0 (by ring)
  · exact I0_mem _ 0 0 1 0 1 (by ring)

theorem bb_le_JJ : bb ≤ JJ := by
  unfold bb
  rw [Ideal.span_le]
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · exact JJ_mem _ 0 0 0 1 (by ring)
  · exact JJ_mem _ 1 0 0 0 (by ring)
  · exact JJ_mem _ 0 0 1 0 (by ring)

theorem mem_I0_of {s : P} (h0 : co 0 0 0 s = 0) (h1 : co 1 0 0 s = 0) (h2 : co 0 1 0 s = 0)
    (h3 : co 0 0 1 s = 0) (h4 : co 2 0 0 s = 0) (h5 : co 1 1 0 s = 0) (h6 : co 0 0 2 s = 0)
    (h7 : co 0 1 1 s + co 3 0 0 s = 0) : s ∈ I0 := by
  have h := red s
  rw [h0, h1, h2, h3, h4, h5, h6, h7] at h
  have e : s - nf 0 0 0 0 0 0 0 0 = s := by
    simp only [nf, C_0]
    ring
  rwa [e] at h

theorem mem_JJ_of {s : P} (h0 : co 0 0 0 s = 0) (h1 : co 1 0 0 s = 0) (h3 : co 0 0 1 s = 0)
    (h2 : co 0 1 0 s + co 0 0 2 s = 0) : s ∈ JJ := by
  have h := I0_le_JJ (red s)
  have h6 : co 0 0 2 s = - co 0 1 0 s := by linarith
  rw [h0, h1, h3, h6] at h
  generalize co 0 1 0 s = c2 at h
  generalize co 2 0 0 s = c4 at h
  generalize co 1 1 0 s = c5 at h
  generalize co 0 1 1 s + co 3 0 0 s = c7 at h
  have h' : nf 0 0 c2 0 c4 c5 (-c2) c7 ∈ JJ := by
    apply JJ_mem _ (C c4) (C c5 * z) (C c7) (C c2 + C c5 * x + C c7 * z)
    simp only [nf, C_0, C_neg]
    ring
  have := add_mem h h'
  rwa [sub_add_cancel] at this

theorem mem_LL_of {s : P} (h0 : co 0 0 0 s = 0) (h3 : co 0 0 1 s = 0) : s ∈ LL := by
  have h := JJ_le_LL (I0_le_JJ (red s))
  rw [h0, h3] at h
  generalize co 1 0 0 s = c1 at h
  generalize co 0 1 0 s = c2 at h
  generalize co 2 0 0 s = c4 at h
  generalize co 1 1 0 s = c5 at h
  generalize co 0 0 2 s = c6 at h
  generalize co 0 1 1 s + co 3 0 0 s = c7 at h
  have h' : nf 0 c1 c2 0 c4 c5 c6 c7 ∈ LL := by
    apply LL_mem _ (C c2 + C c7 * z) (C c1 + C c4 * x + C c5 * y) (C c2 + C c6 + C c7 * z)
    simp only [nf, C_0]
    ring
  have := add_mem h h'
  rwa [sub_add_cancel] at this

theorem linked1 : IsLinked I0 JJ := by
  refine ⟨aa, ⟨?_, _, _, _, rfl⟩, aa_le_I0, aa_le_I0.trans I0_le_JJ, ?_, ?_⟩
  · apply finite_of_pow aa 6
    intro i
    fin_cases i
    · exact aa_mem (x^6) 0 (x^2*y - x^2*z^2) (x^3) (by ring)
    · exact aa_mem (y^6) (y^4) 0 0 (by ring)
    · exact aa_mem (z^6) (z^2) (-(x^2*z^2 + x^2*y)) (z^3 + y*z) (by ring)
  · intro s
    constructor
    · intro hs t ht
      rw [mul_comm]
      exact IJ_aa ht hs
    · intro H
      have k0 := sig (H (x^0*y^1*z^3) (I0_mem _ 0 0 0 0 y (by ring)))
      have k1 := sig (H (x^2*y^1*z^0) (I0_mem _ 0 0 0 1 0 (by ring)))
      have k3 := sig (H (x^0*y^0*z^4) (I0_mem _ 0 0 0 0 z (by ring)))
      have k2 := sig (H (x^0*y^0*z^3) (I0_mem _ 0 0 0 0 1 (by ring)))
      simp only [cm] at k0 k1 k2 k3
      norm_num at k0 k1 k2 k3
      apply mem_JJ_of <;> linarith
  · intro s
    constructor
    · intro hs t ht
      exact IJ_aa hs ht
    · intro H
      have k0 := sig (H (x^0*y^1*z^3) (JJ_mem _ 0 0 y 0 (by ring)))
      have k1 := sig (H (x^2*y^1*z^0) (JJ_mem _ y 0 0 0 (by ring)))
      have k3 := sig (H (x^0*y^0*z^4) (JJ_mem _ 0 0 z 0 (by ring)))
      have k2 := sig (H (x^0*y^0*z^3) (JJ_mem _ 0 0 1 0 (by ring)))
      have k4 := sig (H (x^1*y^1*z^0) (JJ_mem _ 0 z 0 x (by ring)))
      have k5 := sig (H (x^2*y^0*z^0) (JJ_mem _ 1 0 0 0 (by ring)))
      have k6 := sig (H (x^0*y^1*z^1 - x^0*y^0*z^3) (JJ_mem _ 0 0 0 z (by ring)))
      have k7 := sig (H (x^0*y^1*z^0 - x^0*y^0*z^2) (JJ_mem _ 0 0 0 1 (by ring)))
      simp only [mul_sub, co_sub, cm] at k0 k1 k2 k3 k4 k5 k6 k7
      norm_num at k0 k1 k2 k3 k4 k5 k6 k7
      apply mem_I0_of <;> linarith

theorem linked2 : IsLinked JJ LL := by
  refine ⟨bb, ⟨?_, _, _, _, rfl⟩, bb_le_JJ, bb_le_JJ.trans JJ_le_LL, ?_, ?_⟩
  · apply finite_of_pow bb 3
    intro i
    fin_cases i
    · exact bb_mem (x^3) 0 x 0 (by ring)
    · exact bb_mem (y^3) (y^2 + y*z^2) 0 (y*z) (by ring)
    · exact bb_mem (z^3) 0 0 1 (by ring)
  · intro s
    constructor
    · intro hs t ht
      rw [mul_comm]
      exact JL_bb ht hs
    · intro H
      have k0 := tau (H (x^1*y^0*z^2) (JJ_mem _ 0 z 0 0 (by ring)))
      have k3 := tau (H (x^1*y^0*z^1) (JJ_mem _ 0 1 0 0 (by ring)))
      simp only [cm] at k0 k3
      norm_num at k0 k3
      apply mem_LL_of <;> linarith
  · intro s
    constructor
    · intro hs t ht
      exact JL_bb hs ht
    · intro H
      have k0 := tau (H (x^1*y^0*z^2) (LL_mem _ 0 (z^2) 0 (by ring)))
      have k3 := tau (H (x^1*y^0*z^1) (LL_mem _ 0 z 0 (by ring)))
      have k1 := tau (H (x^0*y^0*z^2) (LL_mem _ 0 0 1 (by ring)))
      have k2 := tau (H (x^1*y^0*z^0) (LL_mem _ 0 1 0 (by ring)))
      simp only [cm] at k0 k1 k2 k3
      norm_num at k0 k1 k2 k3
      apply mem_JJ_of <;> linarith

theorem licci : IsLicci I0 := by
  refine ⟨LL, ⟨?_, _, _, _, rfl⟩, Relation.ReflTransGen.head linked1 (Relation.ReflTransGen.single linked2)⟩
  apply finite_of_pow LL 2
  intro i
  fin_cases i
  · exact LL_mem (x^2) 0 x 0 (by ring)
  · exact LL_mem (y^2) (y + z^2) 0 (z^2) (by ring)
  · exact LL_mem (z^2) 0 0 1 (by ring)

theorem co_Cmul (i j k : ℕ) (c : ℚ) (g : P) : co i j k (C c * g) = c * co i j k g :=
  coeff_C_mul _ _ _

theorem nf_sum (c0 c1 c2 c3 c4 c5 c6 c7 : ℚ) :
    nf c0 c1 c2 c3 c4 c5 c6 c7 = C c0 * (x^0*y^0*z^0) + C c1 * (x^1*y^0*z^0)
      + C c2 * (x^0*y^1*z^0) + C c3 * (x^0*y^0*z^1) + C c4 * (x^2*y^0*z^0) + C c5 * (x^1*y^1*z^0)
      + C c6 * (x^0*y^0*z^2) + C c7 * (x^0*y^1*z^1) := by
  simp only [nf]
  ring

theorem nf_congr {a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : ℚ}
    (h : nf a0 a1 a2 a3 a4 a5 a6 a7 - nf b0 b1 b2 b3 b4 b5 b6 b7 ∈ I0) :
    a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4 ∧ a5 = b5 ∧ a6 = b6 ∧ a7 = b7 := by
  have e : nf a0 a1 a2 a3 a4 a5 a6 a7 - nf b0 b1 b2 b3 b4 b5 b6 b7
      = nf (a0-b0) (a1-b1) (a2-b2) (a3-b3) (a4-b4) (a5-b5) (a6-b6) (a7-b7) := by
    simp only [nf, C_sub]
    ring
  rw [e] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := nf_mem h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- multiplication table modulo I0 -/
theorem mnn (g0 g1 g2 g3 g4 g5 g6 g7 c0 c1 c2 c3 c4 c5 c6 c7 : ℚ) :
    nf g0 g1 g2 g3 g4 g5 g6 g7 * nf c0 c1 c2 c3 c4 c5 c6 c7
      - nf (g0*c0) (g0*c1+g1*c0) (g0*c2+g2*c0) (g0*c3+g3*c0) (g0*c4+g4*c0+g1*c1)
        (g0*c5+g5*c0+g1*c2+g2*c1) (g0*c6+g6*c0+g3*c3)
        (g0*c7+g7*c0+g1*c4+g4*c1+g2*c3+g3*c2) ∈ I0 := by
  have H := nf_sum g0 g1 g2 g3 g4 g5 g6 g7
  generalize nf g0 g1 g2 g3 g4 g5 g6 g7 = g at H ⊢
  have k0 : co 0 0 0 g = g0 := by rw [H]; simp only [co_add, cm, co_C]; norm_num
  have k1 : co 1 0 0 g = g1 := by rw [H]; simp only [co_add, cm, co_C]; norm_num
  have k2 : co 0 1 0 g = g2 := by rw [H]; simp only [co_add, cm, co_C]; norm_num
  have k3 : co 0 0 1 g = g3 := by rw [H]; simp only [co_add, cm, co_C]; norm_num
  have k4 : co 2 0 0 g = g4 := by rw [H]; simp only [co_add, cm, co_C]; norm_num
  have k5 : co 1 1 0 g = g5 := by rw [H]; simp only [co_add, cm, co_C]; norm_num
  have k6 : co 0 0 2 g = g6 := by rw [H]; simp only [co_add, cm, co_C]; norm_num
  have k7 : co 0 1 1 g = g7 := by rw [H]; simp only [co_add, cm, co_C]; norm_num
  have k8 : co 3 0 0 g = 0 := by rw [H]; simp only [co_add, cm, co_C]; norm_num
  have e : g * nf c0 c1 c2 c3 c4 c5 c6 c7 = (C c0 * g) * (x^0*y^0*z^0) + (C c1 * g) * (x^1*y^0*z^0)
      + (C c2 * g) * (x^0*y^1*z^0) + (C c3 * g) * (x^0*y^0*z^1) + (C c4 * g) * (x^2*y^0*z^0)
      + (C c5 * g) * (x^1*y^1*z^0)
      + (C c6 * g) * (x^0*y^0*z^2) + (C c7 * g) * (x^0*y^1*z^1) := by
    simp only [nf]
    ring
  have h := red (g * nf c0 c1 c2 c3 c4 c5 c6 c7)
  have j0 : co 0 0 0 (g * nf c0 c1 c2 c3 c4 c5 c6 c7) = g0*c0 := by
    rw [e]; simp only [co_add, cm, co_Cmul]; norm_num [k0]; try ring
  have j1 : co 1 0 0 (g * nf c0 c1 c2 c3 c4 c5 c6 c7) = g0*c1+g1*c0 := by
    rw [e]; simp only [co_add, cm, co_Cmul]; norm_num [k0, k1]; try ring
  have j2 : co 0 1 0 (g * nf c0 c1 c2 c3 c4 c5 c6 c7) = g0*c2+g2*c0 := by
    rw [e]; simp only [co_add, cm, co_Cmul]; norm_num [k0, k2]; try ring
  have j3 : co 0 0 1 (g * nf c0 c1 c2 c3 c4 c5 c6 c7) = g0*c3+g3*c0 := by
    rw [e]; simp only [co_add, cm, co_Cmul]; norm_num [k0, k3]; try ring
  have j4 : co 2 0 0 (g * nf c0 c1 c2 c3 c4 c5 c6 c7) = g0*c4+g4*c0+g1*c1 := by
    rw [e]; simp only [co_add, cm, co_Cmul]; norm_num [k0, k1, k4]; try ring
  have j5 : co 1 1 0 (g * nf c0 c1 c2 c3 c4 c5 c6 c7) = g0*c5+g5*c0+g1*c2+g2*c1 := by
    rw [e]; simp only [co_add, cm, co_Cmul]; norm_num [k0, k1, k2, k5]; try ring
  have j6 : co 0 0 2 (g * nf c0 c1 c2 c3 c4 c5 c6 c7) = g0*c6+g6*c0+g3*c3 := by
    rw [e]; simp only [co_add, cm, co_Cmul]; norm_num [k0, k3, k6]; try ring
  have j7 : co 0 1 1 (g * nf c0 c1 c2 c3 c4 c5 c6 c7) + co 3 0 0 (g * nf c0 c1 c2 c3 c4 c5 c6 c7)
      = g0*c7+g7*c0+g1*c4+g4*c1+g2*c3+g3*c2 := by
    rw [e]; simp only [co_add, cm, co_Cmul]; norm_num [k0, k1, k2, k3, k4, k7, k8]; try ring
  rw [j0, j1, j2, j3, j4, j5, j6, j7] at h
  exact h

theorem phi_nf (φ : P →ₗ[ℚ] ℚ) (c0 c1 c2 c3 c4 c5 c6 c7 : ℚ) :
    φ (nf c0 c1 c2 c3 c4 c5 c6 c7) = c0 * φ 1 + c1 * φ x + c2 * φ y + c3 * φ z + c4 * φ (x^2)
      + c5 * φ (x*y) + c6 * φ (z^2) + c7 * φ (y*z) := by
  have e : nf c0 c1 c2 c3 c4 c5 c6 c7 = c0 • (1 : P) + c1 • x + c2 • y + c3 • z + c4 • x^2
      + c5 • (x*y) + c6 • z^2 + c7 • (y*z) := by
    simp only [nf, smul_eq_C_mul, mul_one]
  rw [e]
  simp only [map_add, map_smul, smul_eq_mul]

theorem ex2 (p1 p2 p3 q1 q2 q3 : ℚ) : ∃ a b c : ℚ, ¬ (a = 0 ∧ b = 0 ∧ c = 0) ∧
    a * p1 + b * p2 + c * p3 = 0 ∧ a * q1 + b * q2 + c * q3 = 0 := by
  have hd : (!![p1, p2, p3; q1, q2, q3; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℚ).det = 0 := by
    simp [Matrix.det_fin_three]
  obtain ⟨v, hv, h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h1
  refine ⟨v 0, v 1, v 2, ?_, by linarith, by linarith⟩
  rintro ⟨e0, e1, e2⟩
  apply hv
  funext i
  fin_cases i
  · exact e0
  · exact e1
  · exact e2

/-- forms on S vanishing on J: value on s * nf c -/
theorem phi_mul (φ : P →ₗ[ℚ] ℚ) (hφ : ∀ w ∈ I0, φ w = 0) (s : P) (c0 c1 c2 c3 c4 c5 c6 c7 : ℚ) :
    ∃ g0 g1 g2 g3 g4 g5 g6 g7 : ℚ, φ (s * nf c0 c1 c2 c3 c4 c5 c6 c7) =
      φ (nf (g0*c0) (g0*c1+g1*c0) (g0*c2+g2*c0) (g0*c3+g3*c0) (g0*c4+g4*c0+g1*c1)
        (g0*c5+g5*c0+g1*c2+g2*c1) (g0*c6+g6*c0+g3*c3)
        (g0*c7+g7*c0+g1*c4+g4*c1+g2*c3+g3*c2)) := by
  refine ⟨co 0 0 0 s, co 1 0 0 s, co 0 1 0 s, co 0 0 1 s, co 2 0 0 s, co 1 1 0 s, co 0 0 2 s,
    co 0 1 1 s + co 3 0 0 s, ?_⟩
  have h1 := Ideal.mul_mem_right (nf c0 c1 c2 c3 c4 c5 c6 c7) I0 (red s)
  have h2 := mnn (co 0 0 0 s) (co 1 0 0 s) (co 0 1 0 s) (co 0 0 1 s) (co 2 0 0 s)
    (co 1 1 0 s) (co 0 0 2 s) (co 0 1 1 s + co 3 0 0 s) c0 c1 c2 c3 c4 c5 c6 c7
  have h3 := hφ _ (add_mem h1 h2)
  rw [← sub_eq_zero, ← map_sub]
  convert h3 using 2
  ring

theorem no_coc (J : Ideal P) (hIJ : I0 ≤ J) (hJ : IsCocyclic ⊤ J) (hK : IsCocyclic J I0) :
    False := by
  obtain ⟨φ, h1, h2⟩ := hJ
  obtain ⟨ψ, h3, h4⟩ := hK
  obtain ⟨a, b, c, hne, e1, e2⟩ := ex2 (φ (x*y)) (φ (z^2)) (φ (y*z)) (ψ (x*y)) (ψ (z^2)) (ψ (y*z))
  have k1 : ∀ s, φ (s * nf 0 0 0 0 0 a b c) = 0 := by
    intro s
    obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, e⟩ :=
      phi_mul φ (fun w hw => h1 w (hIJ hw)) s 0 0 0 0 0 a b c
    rw [e, phi_nf]
    linear_combination g0 * e1
  have k2 : ∀ s, ψ (s * nf 0 0 0 0 0 a b c) = 0 := by
    intro s
    obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, e⟩ := phi_mul ψ h3 s 0 0 0 0 0 a b c
    rw [e, phi_nf]
    linear_combination g0 * e2
  obtain ⟨_, _, _, _, _, r5, r6, r7⟩ := nf_mem (h4 _ (h2 _ Submodule.mem_top k1) k2)
  exact hne ⟨r5, r6, r7⟩

theorem dv {p : ℚ} (q : ℚ) (h : p ≠ 0) : p * (-q/p) = -q := by
  rw [mul_comm]
  exact div_mul_cancel₀ _ h

/-- linear algebra of the cyclic case -/
theorem core (c1 c2 c3 c4 c5 c6 c7 p1 p2 p3 p4 p5 p6 p7 : ℚ)
    (E1 : p4*c1 + p5*c2 + p7*c4 = 0) (Ey : p5*c1 + p7*c3 = 0) (Ez : p6*c3 + p7*c2 = 0)
    (Ex : p7*c1 = 0)
    (hJ : ∀ v1 v2 v3 v4 v5 v6 v7 : ℚ,
      p1*v1 + p2*v2 + p3*v3 + p4*v4 + p5*v5 + p6*v6 + p7*v7 = 0 →
      p4*v1 + p5*v2 + p7*v4 = 0 → p5*v1 + p7*v3 = 0 → p6*v3 + p7*v2 = 0 → p7*v1 = 0 →
      ∃ g0 g1 g2 g3 g4 : ℚ, v1 = g0*c1 ∧ v2 = g0*c2 ∧ v3 = g0*c3 ∧ v4 = g0*c4 + g1*c1 ∧
        v5 = g0*c5 + g1*c2 + g2*c1 ∧ v6 = g0*c6 + g3*c3 ∧
        v7 = g0*c7 + g1*c4 + g4*c1 + g2*c3 + g3*c2) : False := by
  have key : ∀ g a b : ℚ, 1 = g*a → 0 = g*b → b = 0 := by
    intro g a b h1 h2
    rcases mul_eq_zero.mp h2.symm with h | h
    · rw [h, zero_mul] at h1
      norm_num at h1
    · exact h
  by_cases h7 : p7 = 0
  swap
  · have c1z : c1 = 0 := by simpa [h7] using Ex
    subst c1z
    have c3z : c3 = 0 := by simpa [h7] using Ey
    subst c3z
    have c2z : c2 = 0 := by simpa [h7] using Ez
    subst c2z
    have c4z : c4 = 0 := by simpa [h7] using E1
    subst c4z
    obtain ⟨g0, g1, g2, g3, g4, _, _, _, _, r5, r6, _⟩ := hJ 0 0 0 0 1 0 (-p5/p7)
      (by linear_combination dv p5 h7) (by ring) (by ring) (by ring) (by ring)
    obtain ⟨l0, l1, l2, l3, l4, _, _, _, _, s5, s6, _⟩ := hJ 0 0 0 0 0 1 (-p6/p7)
      (by linear_combination dv p6 h7) (by ring) (by ring) (by ring) (by ring)
    have c6z : c6 = 0 := key g0 c5 c6 (by linarith) (by linarith)
    rw [c6z] at s6
    norm_num at s6
  subst h7
  by_cases h5 : p5 = 0
  · subst h5
    by_cases h6 : p6 = 0
    · subst h6
      by_cases h1 : c1 = 0
      · subst h1
        by_cases h2 : p2 = 0
        · subst h2
          obtain ⟨g0, g1, g2, g3, g4, _, r2, r3, r4, _, _, _⟩ := hJ 0 1 0 0 0 0 0
            (by ring) (by ring) (by ring) (by ring) (by ring)
          have c3z : c3 = 0 := key g0 c2 c3 r2 r3
          have c4z : c4 = 0 := key g0 c2 c4 r2 (by linarith)
          obtain ⟨l0, l1, l2, l3, l4, _, s2, s3, s4, _, _, _⟩ := hJ 0 0 p4 (-p3) 0 0 0
            (by ring) (by ring) (by ring) (by ring) (by ring)
          rw [c3z] at s3
          rw [c4z] at s4
          have p4z : p4 = 0 := by linarith
          have p3z : p3 = 0 := by linarith
          obtain ⟨m0, m1, m2, m3, m4, _, t2, t3, t4, _, _, _⟩ := hJ 0 0 1 0 0 0 0
            (by rw [p3z]; ring) (by ring) (by ring) (by ring) (by ring)
          rw [c3z] at t3
          norm_num at t3
        · obtain ⟨g0, g1, g2, g3, g4, _, r2, r3, r4, _, _, _⟩ := hJ 0 (-p3/p2) 1 0 0 0 0
            (by linear_combination dv p3 h2) (by ring) (by ring) (by ring) (by ring)
          obtain ⟨l0, l1, l2, l3, l4, _, s2, s3, s4, _, _, _⟩ := hJ 0 (-p4/p2) 0 1 0 0 0
            (by linear_combination dv p4 h2) (by ring) (by ring) (by ring) (by ring)
          have c4z : c4 = 0 := key g0 c3 c4 r3 (by linarith)
          rw [c4z] at s4
          norm_num at s4
      · have p4z : p4 = 0 := by
          have : p4 * c1 = 0 := by linarith
          exact (mul_eq_zero.mp this).resolve_right h1
        subst p4z
        obtain ⟨g0, g1, g2, g3, g4, r1, r2, r3, _, _, _, _⟩ := hJ 0 p3 (-p2) 0 0 0 0
          (by ring) (by ring) (by ring) (by ring) (by ring)
        have g0z : g0 = 0 := (mul_eq_zero.mp r1.symm).resolve_right h1
        rw [g0z] at r2 r3
        have p2z : p2 = 0 := by linarith
        obtain ⟨l0, l1, l2, l3, l4, s1, s2, _, _, _, _, _⟩ := hJ 0 1 0 0 0 0 0
          (by rw [p2z]; ring) (by ring) (by ring) (by ring) (by ring)
        have l0z : l0 = 0 := (mul_eq_zero.mp s1.symm).resolve_right h1
        rw [l0z] at s2
        norm_num at s2
    · have c3z : c3 = 0 := by simpa [h6] using Ez
      subst c3z
      obtain ⟨g0, g1, g2, g3, g4, r1, r2, _, r4, _, _, _⟩ := hJ 0 1 0 0 0 (-p2/p6) 0
        (by linear_combination dv p2 h6) (by ring) (by ring) (by ring) (by ring)
      have c1z : c1 = 0 := key g0 c2 c1 r2 r1
      subst c1z
      have c4z : c4 = 0 := key g0 c2 c4 r2 (by linarith)
      obtain ⟨l0, l1, l2, l3, l4, _, _, _, s4, _, _, _⟩ := hJ 0 0 0 1 0 (-p4/p6) 0
        (by linear_combination dv p4 h6) (by ring) (by ring) (by ring) (by ring)
      rw [c4z] at s4
      norm_num at s4
  · have c1z : c1 = 0 := by simpa [h5] using Ey
    subst c1z
    have c2z : c2 = 0 := by simpa [h5] using E1
    subst c2z
    by_cases h6 : p6 = 0
    · subst h6
      obtain ⟨g0, g1, g2, g3, g4, _, _, r3, r4, _, _, _⟩ := hJ 0 0 1 0 (-p3/p5) 0 0
        (by linear_combination dv p3 h5) (by ring) (by ring) (by ring) (by ring)
      have c4z : c4 = 0 := key g0 c3 c4 r3 (by linarith)
      obtain ⟨l0, l1, l2, l3, l4, _, _, _, s4, _, _, _⟩ := hJ 0 0 0 1 (-p4/p5) 0 0
        (by linear_combination dv p4 h5) (by ring) (by ring) (by ring) (by ring)
      rw [c4z] at s4
      norm_num at s4
    · have c3z : c3 = 0 := by simpa [h6] using Ez
      subst c3z
      obtain ⟨g0, g1, g2, g3, g4, _, _, _, r4, r5, r6, r7⟩ := hJ 0 0 0 0 0 0 1
        (by ring) (by ring) (by ring) (by ring) (by ring)
      obtain ⟨l0, l1, l2, l3, l4, _, _, _, s4, s5, s6, _⟩ := hJ 0 0 0 0 p6 (-p5) 0
        (by ring) (by ring) (by ring) (by ring) (by ring)
      have l0z : l0 ≠ 0 := by
        intro h
        rw [h] at s5
        exact h6 (by linarith)
      have c4z : c4 = 0 := by
        have : l0 * c4 = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left l0z
      rw [c4z] at r7
      have c5z : c5 = 0 := key g0 c7 c5 (by linarith) (by linarith)
      rw [c5z] at s5
      exact h6 (by linarith)

theorem no_cyc (J : Ideal P) (hJ : IsCocyclic ⊤ J) (f : P) (hf : J = I0 ⊔ Ideal.span {f})
    (hne : J ≠ ⊤) : False := by
  have hIJ : I0 ≤ J := by
    rw [hf]
    exact le_sup_left
  have hfJ : f ∈ J := by
    rw [hf]
    exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self f)
  obtain ⟨φ, h1, h2⟩ := hJ
  have hr := red f
  generalize co 0 0 0 f = c0 at hr
  generalize co 1 0 0 f = c1 at hr
  generalize co 0 1 0 f = c2 at hr
  generalize co 0 0 1 f = c3 at hr
  generalize co 2 0 0 f = c4 at hr
  generalize co 1 1 0 f = c5 at hr
  generalize co 0 0 2 f = c6 at hr
  generalize co 0 1 1 f + co 3 0 0 f = c7 at hr
  have hnJ : nf c0 c1 c2 c3 c4 c5 c6 c7 ∈ J := by
    have := sub_mem hfJ (hIJ hr)
    rwa [sub_sub_cancel] at this
  have hc0 : c0 = 0 := by
    by_contra hc
    obtain ⟨M, hM, hJM⟩ := Ideal.exists_le_maximal J hne
    have hp := hM.isPrime
    have my : y ∈ M := hp.mem_of_pow_mem 2 (hJM (hIJ g1))
    have mz : z ∈ M := hp.mem_of_pow_mem 3 (hJM (hIJ g5))
    have mx : x ∈ M := by
      apply hp.mem_of_pow_mem 3
      have := add_mem (hJM (hIJ g3)) (Ideal.mul_mem_right z M my)
      rwa [sub_add_cancel] at this
    have e : C c0 = nf c0 c1 c2 c3 c4 c5 c6 c7 - ((C c1 + C c4 * x + C c5 * y) * x
        + (C c2 + C c7 * z) * y + (C c3 + C c6 * z) * z) := by
      simp only [nf]
      ring
    have mc : (C c0 : P) ∈ M := by
      rw [e]
      exact sub_mem (hJM hnJ) (add_mem (add_mem (Ideal.mul_mem_left _ _ mx)
        (Ideal.mul_mem_left _ _ my)) (Ideal.mul_mem_left _ _ mz))
    apply hM.ne_top
    rw [Ideal.eq_top_iff_one]
    have := Ideal.mul_mem_left M (C c0⁻¹) mc
    rwa [← C_mul, inv_mul_cancel₀ hc, C_1] at this
  subst hc0
  have h1' : ∀ w ∈ I0, φ w = 0 := fun w hw => h1 w (hIJ hw)
  have hφ : ∀ g0 g1 g2 g3 g4 : ℚ, φ (nf (g0*0) (g0*c1+g1*0) (g0*c2+g2*0) (g0*c3+g3*0)
      (g0*c4+g4*0+g1*c1) (g0*c5+0*0+g1*c2+g2*c1) (g0*c6+0*0+g3*c3)
      (g0*c7+0*0+g1*c4+g4*c1+g2*c3+g3*c2)) = 0 := by
    intro g0 g1 g2 g3 g4
    have a1 := h1' _ (mnn g0 g1 g2 g3 g4 0 0 0 0 c1 c2 c3 c4 c5 c6 c7)
    have a2 := h1 _ (Ideal.mul_mem_left J (nf g0 g1 g2 g3 g4 0 0 0) hnJ)
    rw [map_sub, a2] at a1
    linarith
  have F1 := hφ 0 1 0 0 0
  have Fy := hφ 0 0 1 0 0
  have Fz := hφ 0 0 0 1 0
  have Fx := hφ 0 0 0 0 1
  rw [phi_nf] at F1 Fy Fz Fx
  refine core c1 c2 c3 c4 c5 c6 c7 (φ x) (φ y) (φ z) (φ (x^2)) (φ (x*y)) (φ (z^2)) (φ (y*z))
    (by linarith) (by linarith) (by linarith) (by linarith) ?_
  intro v1 v2 v3 v4 v5 v6 v7 w0 w1 w2 w3 w4
  have hv : nf 0 v1 v2 v3 v4 v5 v6 v7 ∈ J := by
    apply h2 _ Submodule.mem_top
    intro s
    obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, e⟩ := phi_mul φ h1' s 0 v1 v2 v3 v4 v5 v6 v7
    rw [e, phi_nf]
    linear_combination g0 * w0 + g1 * w1 + g2 * w2 + g3 * w3 + g4 * w4
  rw [hf] at hv
  obtain ⟨i, hi, q, hq, e⟩ := Submodule.mem_sup.mp hv
  obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.mp hq
  have b1 := Ideal.mul_mem_right (nf 0 c1 c2 c3 c4 c5 c6 c7) I0 (red g)
  have b2 := mnn (co 0 0 0 g) (co 1 0 0 g) (co 0 1 0 g) (co 0 0 1 g) (co 2 0 0 g)
    (co 1 1 0 g) (co 0 0 2 g) (co 0 1 1 g + co 3 0 0 g) 0 c1 c2 c3 c4 c5 c6 c7
  have b3 := add_mem (add_mem (add_mem hi (Ideal.mul_mem_left I0 g hr)) b1) b2
  have b4 : nf 0 v1 v2 v3 v4 v5 v6 v7 - nf (co 0 0 0 g*0) (co 0 0 0 g*c1+co 1 0 0 g*0)
      (co 0 0 0 g*c2+co 0 1 0 g*0) (co 0 0 0 g*c3+co 0 0 1 g*0)
      (co 0 0 0 g*c4+co 2 0 0 g*0+co 1 0 0 g*c1)
      (co 0 0 0 g*c5+co 1 1 0 g*0+co 1 0 0 g*c2+co 0 1 0 g*c1)
      (co 0 0 0 g*c6+co 0 0 2 g*0+co 0 0 1 g*c3)
      (co 0 0 0 g*c7+(co 0 1 1 g + co 3 0 0 g)*0+co 1 0 0 g*c4+co 2 0 0 g*c1+co 0 1 0 g*c3
        +co 0 0 1 g*c2) ∈ I0 := by
    rw [← e]
    convert b3 using 1
    ring
  obtain ⟨_, t1, t2, t3, t4, t5, t6, t7⟩ := nf_congr b4
  refine ⟨co 0 0 0 g, co 1 0 0 g, co 0 1 0 g, co 0 0 1 g, co 2 0 0 g, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    <;> linarith

theorem not_broken_aux (K : Ideal P) (h : IsBrokenGorenstein K) : K = I0 → False := by
  induction h with
  | gorenstein I h =>
    intro e
    subst e
    exact no_coc I0 le_rfl h ⟨0, fun _ _ => rfl, fun _ hx _ => hx⟩
  | step I J C hIJ hJ hK hC h ih =>
    intro e
    subst e
    rcases hK with ⟨f, hf⟩ | hK
    · by_cases ht : J = ⊤
      · apply ih
        ext s
        rw [hC s]
        constructor
        · intro H
          have := H 1 (by rw [ht]; exact Submodule.mem_top)
          rwa [mul_one] at this
        · intro hs t _
          exact Ideal.mul_mem_right _ _ hs
      · exact no_cyc J hJ f hf ht
    · exact no_coc J hIJ hJ hK

theorem not_broken : ¬ IsBrokenGorenstein I0 := fun h => not_broken_aux I0 h rfl

/-- deformation of S/I0: free of rank 8 over R with parameter t -/
structure AA (R : Type) (t : R) where
  (a0 a1 a2 a3 a4 a5 a6 a7 : R)
theorem AA.ext {R : Type} {t : R} {u v : AA R t} (h0 : u.a0 = v.a0) (h1 : u.a1 = v.a1)
    (h2 : u.a2 = v.a2) (h3 : u.a3 = v.a3) (h4 : u.a4 = v.a4) (h5 : u.a5 = v.a5)
    (h6 : u.a6 = v.a6) (h7 : u.a7 = v.a7) : u = v := by
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7⟩ := u
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7⟩ := v
  change u0 = v0 at h0
  change u1 = v1 at h1
  change u2 = v2 at h2
  change u3 = v3 at h3
  change u4 = v4 at h4
  change u5 = v5 at h5
  change u6 = v6 at h6
  change u7 = v7 at h7
  subst h0 h1 h2 h3 h4 h5 h6 h7
  rfl
namespace AA
variable {R : Type} [CommRing R] {t : R}
instance : Zero (AA R t) := ⟨⟨0,0,0,0,0,0,0,0⟩⟩
instance : One (AA R t) := ⟨⟨1,0,0,0,0,0,0,0⟩⟩
instance : Add (AA R t) := ⟨fun u v => ⟨u.a0+v.a0,u.a1+v.a1,u.a2+v.a2,u.a3+v.a3,u.a4+v.a4,u.a5+v.a5,u.a6+v.a6,u.a7+v.a7⟩⟩
instance : Neg (AA R t) := ⟨fun u => ⟨-u.a0,-u.a1,-u.a2,-u.a3,-u.a4,-u.a5,-u.a6,-u.a7⟩⟩
instance : Mul (AA R t) := ⟨fun u v => ⟨u.a0*v.a0,
  t^6*u.a1*v.a4 + t^6*u.a4*v.a1 + u.a0*v.a1 + u.a1*v.a0,
  2*t^11*u.a5*v.a5 - 2*t^9*u.a4*v.a5 - 2*t^9*u.a5*v.a4 + 4*t^7*u.a4*v.a4 + 2*t^6*u.a1*v.a5 + 2*t^6*u.a2*v.a4 + 2*t^6*u.a4*v.a2 + 2*t^6*u.a5*v.a1 + t^5*u.a2*v.a2 - 2*t^4*u.a1*v.a4 - 2*t^4*u.a4*v.a1 + u.a0*v.a2 + u.a2*v.a0,
  4*t^8*u.a3*v.a6 + 4*t^8*u.a6*v.a3 + u.a0*v.a3 + u.a3*v.a0,
  t^6*u.a4*v.a4 + u.a0*v.a4 + u.a1*v.a1 + u.a4*v.a0,
  -t^8*u.a5*v.a5 + 3*t^6*u.a4*v.a5 + 3*t^6*u.a5*v.a4 + t^5*u.a2*v.a5 + t^5*u.a5*v.a2 - 4*t^4*u.a4*v.a4 - t^3*u.a1*v.a5 - t^3*u.a2*v.a4 - t^3*u.a4*v.a2 - t^3*u.a5*v.a1 + 2*t*u.a1*v.a4 + 2*t*u.a4*v.a1 + u.a0*v.a5 + u.a1*v.a2 + u.a2*v.a1 + u.a5*v.a0,
  4*t^8*u.a6*v.a6 + u.a0*v.a6 + u.a3*v.a3 + u.a6*v.a0,
  2*t^9*u.a7*v.a7 + 4*t^8*u.a6*v.a7 + 4*t^8*u.a7*v.a6 - t^7*u.a5*v.a5 + t^5*u.a2*v.a7 + t^5*u.a4*v.a5 + t^5*u.a5*v.a4 + t^5*u.a7*v.a2 + 2*t^4*u.a2*v.a6 + 2*t^4*u.a3*v.a7 + 2*t^4*u.a6*v.a2 + 2*t^4*u.a7*v.a3 - 2*t^3*u.a4*v.a4 - t^2*u.a1*v.a5 - t^2*u.a2*v.a4 - t^2*u.a4*v.a2 - t^2*u.a5*v.a1 + u.a0*v.a7 + u.a1*v.a4 + u.a2*v.a3 + u.a3*v.a2 + u.a4*v.a1 + u.a7*v.a0⟩⟩
instance : SMul R (AA R t) := ⟨fun r u => ⟨r*u.a0,r*u.a1,r*u.a2,r*u.a3,r*u.a4,r*u.a5,r*u.a6,r*u.a7⟩⟩
theorem z0 : (0 : AA R t).a0 = 0 := rfl
theorem o0 : (1 : AA R t).a0 = 1 := rfl
theorem ad0 (u v : AA R t) : (u+v).a0 = u.a0+v.a0 := rfl
theorem ng0 (u : AA R t) : (-u).a0 = -u.a0 := rfl
theorem mu0 (u v : AA R t) : (u*v).a0 = u.a0*v.a0 := rfl
theorem sm0 (r : R) (u : AA R t) : (r • u).a0 = r*u.a0 := rfl
theorem z1 : (0 : AA R t).a1 = 0 := rfl
theorem o1 : (1 : AA R t).a1 = 0 := rfl
theorem ad1 (u v : AA R t) : (u+v).a1 = u.a1+v.a1 := rfl
theorem ng1 (u : AA R t) : (-u).a1 = -u.a1 := rfl
theorem mu1 (u v : AA R t) : (u*v).a1 = t^6*u.a1*v.a4 + t^6*u.a4*v.a1 + u.a0*v.a1 + u.a1*v.a0 := rfl
theorem sm1 (r : R) (u : AA R t) : (r • u).a1 = r*u.a1 := rfl
theorem z2 : (0 : AA R t).a2 = 0 := rfl
theorem o2 : (1 : AA R t).a2 = 0 := rfl
theorem ad2 (u v : AA R t) : (u+v).a2 = u.a2+v.a2 := rfl
theorem ng2 (u : AA R t) : (-u).a2 = -u.a2 := rfl
theorem mu2 (u v : AA R t) : (u*v).a2 = 2*t^11*u.a5*v.a5 - 2*t^9*u.a4*v.a5 - 2*t^9*u.a5*v.a4 + 4*t^7*u.a4*v.a4 + 2*t^6*u.a1*v.a5 + 2*t^6*u.a2*v.a4 + 2*t^6*u.a4*v.a2 + 2*t^6*u.a5*v.a1 + t^5*u.a2*v.a2 - 2*t^4*u.a1*v.a4 - 2*t^4*u.a4*v.a1 + u.a0*v.a2 + u.a2*v.a0 := rfl
theorem sm2 (r : R) (u : AA R t) : (r • u).a2 = r*u.a2 := rfl
theorem z3 : (0 : AA R t).a3 = 0 := rfl
theorem o3 : (1 : AA R t).a3 = 0 := rfl
theorem ad3 (u v : AA R t) : (u+v).a3 = u.a3+v.a3 := rfl
theorem ng3 (u : AA R t) : (-u).a3 = -u.a3 := rfl
theorem mu3 (u v : AA R t) : (u*v).a3 = 4*t^8*u.a3*v.a6 + 4*t^8*u.a6*v.a3 + u.a0*v.a3 + u.a3*v.a0 := rfl
theorem sm3 (r : R) (u : AA R t) : (r • u).a3 = r*u.a3 := rfl
theorem z4 : (0 : AA R t).a4 = 0 := rfl
theorem o4 : (1 : AA R t).a4 = 0 := rfl
theorem ad4 (u v : AA R t) : (u+v).a4 = u.a4+v.a4 := rfl
theorem ng4 (u : AA R t) : (-u).a4 = -u.a4 := rfl
theorem mu4 (u v : AA R t) : (u*v).a4 = t^6*u.a4*v.a4 + u.a0*v.a4 + u.a1*v.a1 + u.a4*v.a0 := rfl
theorem sm4 (r : R) (u : AA R t) : (r • u).a4 = r*u.a4 := rfl
theorem z5 : (0 : AA R t).a5 = 0 := rfl
theorem o5 : (1 : AA R t).a5 = 0 := rfl
theorem ad5 (u v : AA R t) : (u+v).a5 = u.a5+v.a5 := rfl
theorem ng5 (u : AA R t) : (-u).a5 = -u.a5 := rfl
theorem mu5 (u v : AA R t) : (u*v).a5 = -t^8*u.a5*v.a5 + 3*t^6*u.a4*v.a5 + 3*t^6*u.a5*v.a4 + t^5*u.a2*v.a5 + t^5*u.a5*v.a2 - 4*t^4*u.a4*v.a4 - t^3*u.a1*v.a5 - t^3*u.a2*v.a4 - t^3*u.a4*v.a2 - t^3*u.a5*v.a1 + 2*t*u.a1*v.a4 + 2*t*u.a4*v.a1 + u.a0*v.a5 + u.a1*v.a2 + u.a2*v.a1 + u.a5*v.a0 := rfl
theorem sm5 (r : R) (u : AA R t) : (r • u).a5 = r*u.a5 := rfl
theorem z6 : (0 : AA R t).a6 = 0 := rfl
theorem o6 : (1 : AA R t).a6 = 0 := rfl
theorem ad6 (u v : AA R t) : (u+v).a6 = u.a6+v.a6 := rfl
theorem ng6 (u : AA R t) : (-u).a6 = -u.a6 := rfl
theorem mu6 (u v : AA R t) : (u*v).a6 = 4*t^8*u.a6*v.a6 + u.a0*v.a6 + u.a3*v.a3 + u.a6*v.a0 := rfl
theorem sm6 (r : R) (u : AA R t) : (r • u).a6 = r*u.a6 := rfl
theorem z7 : (0 : AA R t).a7 = 0 := rfl
theorem o7 : (1 : AA R t).a7 = 0 := rfl
theorem ad7 (u v : AA R t) : (u+v).a7 = u.a7+v.a7 := rfl
theorem ng7 (u : AA R t) : (-u).a7 = -u.a7 := rfl
theorem mu7 (u v : AA R t) : (u*v).a7 = 2*t^9*u.a7*v.a7 + 4*t^8*u.a6*v.a7 + 4*t^8*u.a7*v.a6 - t^7*u.a5*v.a5 + t^5*u.a2*v.a7 + t^5*u.a4*v.a5 + t^5*u.a5*v.a4 + t^5*u.a7*v.a2 + 2*t^4*u.a2*v.a6 + 2*t^4*u.a3*v.a7 + 2*t^4*u.a6*v.a2 + 2*t^4*u.a7*v.a3 - 2*t^3*u.a4*v.a4 - t^2*u.a1*v.a5 - t^2*u.a2*v.a4 - t^2*u.a4*v.a2 - t^2*u.a5*v.a1 + u.a0*v.a7 + u.a1*v.a4 + u.a2*v.a3 + u.a3*v.a2 + u.a4*v.a1 + u.a7*v.a0 := rfl
theorem sm7 (r : R) (u : AA R t) : (r • u).a7 = r*u.a7 := rfl
instance : CommRing (AA R t) where
  add_assoc u v w := by
    refine AA.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [z0,z1,z2,z3,z4,z5,z6,z7,o0,o1,o2,o3,o4,o5,o6,o7,
      ad0,ad1,ad2,ad3,ad4,ad5,ad6,ad7,ng0,ng1,ng2,ng3,ng4,ng5,ng6,ng7,
      mu0,mu1,mu2,mu3,mu4,mu5,mu6,mu7,sm0,sm1,sm2,sm3,sm4,sm5,sm6,sm7] <;> ring
  zero_add u := by
    refine AA.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [z0,z1,z2,z3,z4,z5,z6,z7,o0,o1,o2,o3,o4,o5,o6,o7,
      ad0,ad1,ad2,ad3,ad4,ad5,ad6,ad7,ng0,ng1,ng2,ng3,ng4,ng5,ng6,ng7,
      mu0,mu1,mu2,mu3,mu4,mu5,mu6,mu7,sm0,sm1,sm2,sm3,sm4,sm5,sm6,sm7] <;> ring
  add_zero u := by
    refine AA.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [z0,z1,z2,z3,z4,z5,z6,z7,o0,o1,o2,o3,o4,o5,o6,o7,
      ad0,ad1,ad2,ad3,ad4,ad5,ad6,ad7,ng0,ng1,ng2,ng3,ng4,ng5,ng6,ng7,
      mu0,mu1,mu2,mu3,mu4,mu5,mu6,mu7,sm0,sm1,sm2,sm3,sm4,sm5,sm6,sm7] <;> ring
  add_comm u v := by
    refine AA.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [z0,z1,z2,z3,z4,z5,z6,z7,o0,o1,o2,o3,o4,o5,o6,o7,
      ad0,ad1,ad2,ad3,ad4,ad5,ad6,ad7,ng0,ng1,ng2,ng3,ng4,ng5,ng6,ng7,
      mu0,mu1,mu2,mu3,mu4,mu5,mu6,mu7,sm0,sm1,sm2,sm3,sm4,sm5,sm6,sm7] <;> ring
  neg_add_cancel u := by
    refine AA.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [z0,z1,z2,z3,z4,z5,z6,z7,o0,o1,o2,o3,o4,o5,o6,o7,
      ad0,ad1,ad2,ad3,ad4,ad5,ad6,ad7,ng0,ng1,ng2,ng3,ng4,ng5,ng6,ng7,
      mu0,mu1,mu2,mu3,mu4,mu5,mu6,mu7,sm0,sm1,sm2,sm3,sm4,sm5,sm6,sm7] <;> ring
  mul_assoc u v w := by
    refine AA.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [z0,z1,z2,z3,z4,z5,z6,z7,o0,o1,o2,o3,o4,o5,o6,o7,
      ad0,ad1,ad2,ad3,ad4,ad5,ad6,ad7,ng0,ng1,ng2,ng3,ng4,ng5,ng6,ng7,
      mu0,mu1,mu2,mu3,mu4,mu5,mu6,mu7,sm0,sm1,sm2,sm3,sm4,sm5,sm6,sm7] <;> ring
  one_mul u := by
    refine AA.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [z0,z1,z2,z3,z4,z5,z6,z7,o0,o1,o2,o3,o4,o5,o6,o7,
      ad0,ad1,ad2,ad3,ad4,ad5,ad6,ad7,ng0,ng1,ng2,ng3,ng4,ng5,ng6,ng7,
      mu0,mu1,mu2,mu3,mu4,mu5,mu6,mu7,sm0,sm1,sm2,sm3,sm4,sm5,sm6,sm7] <;> ring
  mul_one u := by
    refine AA.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [z0,z1,z2,z3,z4,z5,z6,z7,o0,o1,o2,o3,o4,o5,o6,o7,
      ad0,ad1,ad2,ad3,ad4,ad5,ad6,ad7,ng0,ng1,ng2,ng3,ng4,ng5,ng6,ng7,
      mu0,mu1,mu2,mu3,mu4,mu5,mu6,mu7,sm0,sm1,sm2,sm3,sm4,sm5,sm6,sm7] <;> ring
  left_distrib u v w := by
    refine AA.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [z0,z1,z2,z3,z4,z5,z6,z7,o0,o1,o2,o3,o4,o5,o6,o7,
      ad0,ad1,ad2,ad3,ad4,ad5,ad6,ad7,ng0,ng1,ng2,ng3,ng4,ng5,ng6,ng7,
      mu0,mu1,mu2,mu3,mu4,mu5,mu6,mu7,sm0,sm1,sm2,sm3,sm4,sm5,sm6,sm7] <;> ring
  right_distrib u v w := by
    refine AA.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [z0,z1,z2,z3,z4,z5,z6,z7,o0,o1,o2,o3,o4,o5,o6,o7,
      ad0,ad1,ad2,ad3,ad4,ad5,ad6,ad7,ng0,ng1,ng2,ng3,ng4,ng5,ng6,ng7,
      mu0,mu1,mu2,mu3,mu4,mu5,mu6,mu7,sm0,sm1,sm2,sm3,sm4,sm5,sm6,sm7] <;> ring
  zero_mul u := by
    refine AA.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [z0,z1,z2,z3,z4,z5,z6,z7,o0,o1,o2,o3,o4,o5,o6,o7,
      ad0,ad1,ad2,ad3,ad4,ad5,ad6,ad7,ng0,ng1,ng2,ng3,ng4,ng5,ng6,ng7,
      mu0,mu1,mu2,mu3,mu4,mu5,mu6,mu7,sm0,sm1,sm2,sm3,sm4,sm5,sm6,sm7] <;> ring
  mul_zero u := by
    refine AA.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [z0,z1,z2,z3,z4,z5,z6,z7,o0,o1,o2,o3,o4,o5,o6,o7,
      ad0,ad1,ad2,ad3,ad4,ad5,ad6,ad7,ng0,ng1,ng2,ng3,ng4,ng5,ng6,ng7,
      mu0,mu1,mu2,mu3,mu4,mu5,mu6,mu7,sm0,sm1,sm2,sm3,sm4,sm5,sm6,sm7] <;> ring
  mul_comm u v := by
    refine AA.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [z0,z1,z2,z3,z4,z5,z6,z7,o0,o1,o2,o3,o4,o5,o6,o7,
      ad0,ad1,ad2,ad3,ad4,ad5,ad6,ad7,ng0,ng1,ng2,ng3,ng4,ng5,ng6,ng7,
      mu0,mu1,mu2,mu3,mu4,mu5,mu6,mu7,sm0,sm1,sm2,sm3,sm4,sm5,sm6,sm7] <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec
instance : Algebra R (AA R t) where
  algebraMap :=
    { toFun := fun r => ⟨r,0,0,0,0,0,0,0⟩
      map_one' := rfl
      map_zero' := rfl
      map_add' := by
        intro r s
        refine AA.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp only [ad0,ad1,ad2,ad3,ad4,ad5,ad6,ad7] <;> ring
      map_mul' := by
        intro r s
        refine AA.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp only [mu0,mu1,mu2,mu3,mu4,mu5,mu6,mu7] <;> ring }
  commutes' r u := mul_comm _ _
  smul_def' r u := by
    change r • u = (⟨r,0,0,0,0,0,0,0⟩ : AA R t) * u
    refine AA.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp only [mu0,sm0,mu1,sm1,mu2,sm2,mu3,sm3,mu4,sm4,mu5,sm5,mu6,sm6,mu7,sm7] <;> ring
theorem algMap (r : R) : algebraMap R (AA R t) r = ⟨r,0,0,0,0,0,0,0⟩ := rfl
def toV (u : AA R t) : Fin 8 → R := ![u.a0,u.a1,u.a2,u.a3,u.a4,u.a5,u.a6,u.a7]
def ofV (v : Fin 8 → R) : AA R t := ⟨v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7⟩
theorem toV_ofV (v : Fin 8 → R) : toV (ofV v : AA R t) = v := by
  funext j
  fin_cases j <;> rfl
def eqv : AA R t ≃ₗ[R] (Fin 8 → R) where
  toFun := toV
  invFun := ofV
  map_add' u v := by
    funext j
    fin_cases j <;> rfl
  map_smul' r u := by
    funext j
    fin_cases j <;> rfl
  left_inv u := rfl
  right_inv v := toV_ofV v
def bas : Module.Basis (Fin 8) R (AA R t) := Module.Basis.ofEquivFun eqv
theorem bas_repr (u : AA R t) (i : Fin 8) : bas.repr u i = toV u i :=
  Module.Basis.ofEquivFun_repr_apply eqv u i
theorem bas_val (i : Fin 8) : (bas i : AA R t) = ofV (Pi.single i 1) := by
  apply bas.repr.injective
  ext j
  rw [Module.Basis.repr_self, bas_repr, toV_ofV, Finsupp.single_apply, Pi.single_apply]
  simp only [eq_comm]
theorem trace_eq (u : AA R t) : Algebra.trace R (AA R t) u = 2*t^9*u.a7 - t^8*u.a5 + 12*t^8*u.a6 + 7*t^6*u.a4 + 3*t^5*u.a2 + 2*t^4*u.a3 - t^3*u.a1 + 8*u.a0 := by
  rw [Algebra.trace_eq_matrix_trace bas, Matrix.trace, Fin.sum_univ_eight]
  simp only [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, bas_repr, bas_val]
  have h0 : toV (u * ofV (Pi.single 0 1)) 0 = u.a0 := by
    change (u * ofV (Pi.single 0 1)).a0 = _
    rw [show (ofV (Pi.single 0 1) : AA R t) = ⟨1,0,0,0,0,0,0,0⟩ from rfl]
    simp only [mu0]
    ring
  have h1 : toV (u * ofV (Pi.single 1 1)) 1 = t^6*u.a4 + u.a0 := by
    change (u * ofV (Pi.single 1 1)).a1 = _
    rw [show (ofV (Pi.single 1 1) : AA R t) = ⟨0,1,0,0,0,0,0,0⟩ from rfl]
    simp only [mu1]
    ring
  have h2 : toV (u * ofV (Pi.single 2 1)) 2 = 2*t^6*u.a4 + t^5*u.a2 + u.a0 := by
    change (u * ofV (Pi.single 2 1)).a2 = _
    rw [show (ofV (Pi.single 2 1) : AA R t) = ⟨0,0,1,0,0,0,0,0⟩ from rfl]
    simp only [mu2]
    ring
  have h3 : toV (u * ofV (Pi.single 3 1)) 3 = 4*t^8*u.a6 + u.a0 := by
    change (u * ofV (Pi.single 3 1)).a3 = _
    rw [show (ofV (Pi.single 3 1) : AA R t) = ⟨0,0,0,1,0,0,0,0⟩ from rfl]
    simp only [mu3]
    ring
  have h4 : toV (u * ofV (Pi.single 4 1)) 4 = t^6*u.a4 + u.a0 := by
    change (u * ofV (Pi.single 4 1)).a4 = _
    rw [show (ofV (Pi.single 4 1) : AA R t) = ⟨0,0,0,0,1,0,0,0⟩ from rfl]
    simp only [mu4]
    ring
  have h5 : toV (u * ofV (Pi.single 5 1)) 5 = -t^8*u.a5 + 3*t^6*u.a4 + t^5*u.a2 - t^3*u.a1 + u.a0 := by
    change (u * ofV (Pi.single 5 1)).a5 = _
    rw [show (ofV (Pi.single 5 1) : AA R t) = ⟨0,0,0,0,0,1,0,0⟩ from rfl]
    simp only [mu5]
    ring
  have h6 : toV (u * ofV (Pi.single 6 1)) 6 = 4*t^8*u.a6 + u.a0 := by
    change (u * ofV (Pi.single 6 1)).a6 = _
    rw [show (ofV (Pi.single 6 1) : AA R t) = ⟨0,0,0,0,0,0,1,0⟩ from rfl]
    simp only [mu6]
    ring
  have h7 : toV (u * ofV (Pi.single 7 1)) 7 = 2*t^9*u.a7 + 4*t^8*u.a6 + t^5*u.a2 + 2*t^4*u.a3 + u.a0 := by
    change (u * ofV (Pi.single 7 1)).a7 = _
    rw [show (ofV (Pi.single 7 1) : AA R t) = ⟨0,0,0,0,0,0,0,1⟩ from rfl]
    simp only [mu7]
    ring
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  ring
theorem discr_ne [IsDomain R] [CharZero R] (ht : t ≠ 0) :
    Algebra.discr R (bas : Module.Basis (Fin 8) R (AA R t)) ≠ 0 := by
  intro hd
  rw [Algebra.discr_def] at hd
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  have hV : ∑ j, v j • (bas j : AA R t) = ofV v := by
    apply bas.repr.injective
    rw [← Module.Basis.equivFun_symm_apply]
    ext i
    rw [bas_repr (ofV v), toV_ofV]
    exact congrFun (bas.equivFun.apply_symm_apply v) i
  have h1 : ∀ i, Algebra.trace R (AA R t) (bas i * ofV v) = 0 := by
    intro i
    have h := congrFun hv i
    rw [← hV, Finset.mul_sum, map_sum]
    simp only [Matrix.mulVec, dotProduct, Algebra.traceMatrix_apply, Algebra.traceForm_apply,
      Pi.zero_apply] at h
    rw [← h]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_smul_comm, map_smul, smul_eq_mul, mul_comm]
  have H : ∀ u : AA R t, Algebra.trace R (AA R t) (u * ofV v) = 0 := by
    intro u
    rw [← bas.sum_repr u, Finset.sum_mul, map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [smul_mul_assoc, map_smul, h1, smul_zero]
  apply hv0
  have k0 : v 0 = 0 := by
    have h := H ⟨4*t^9, 0, 4*t^4, 0, -4*t^3, -4*t, -t, -2⟩
    rw [trace_eq] at h
    simp only [mu0,mu1,mu2,mu3,mu4,mu5,mu6,mu7, ofV] at h
    have h' : (4 * t^9) * v 0 = 0 := by linear_combination h
    exact (mul_eq_zero.mp h').resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ ht))
  have k1 : v 1 = 0 := by
    have h := H ⟨0, t^6, 0, 0, 0, -t, 0, 0⟩
    rw [trace_eq] at h
    simp only [mu0,mu1,mu2,mu3,mu4,mu5,mu6,mu7, ofV] at h
    have h' : (2 * t^12) * v 1 = 0 := by linear_combination h
    exact (mul_eq_zero.mp h').resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ ht))
  have k2 : v 2 = 0 := by
    have h := H ⟨36*t^9, 0, 128*t^4, 0, -72*t^3, -68*t, -9*t, -64⟩
    rw [trace_eq] at h
    simp only [mu0,mu1,mu2,mu3,mu4,mu5,mu6,mu7, ofV] at h
    have h' : (36 * t^14) * v 2 = 0 := by linear_combination h
    exact (mul_eq_zero.mp h').resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ ht))
  have k3 : v 3 = 0 := by
    have h := H ⟨0, 0, 0, t^5, 0, 0, 0, -1⟩
    rw [trace_eq] at h
    simp only [mu0,mu1,mu2,mu3,mu4,mu5,mu6,mu7, ofV] at h
    have h' : (8 * t^13) * v 3 = 0 := by linear_combination h
    exact (mul_eq_zero.mp h').resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ ht))
  have k4 : v 4 = 0 := by
    have h := H ⟨-4*t^9, 0, -8*t^4, 0, 6*t^3, 6*t, t, 4⟩
    rw [trace_eq] at h
    simp only [mu0,mu1,mu2,mu3,mu4,mu5,mu6,mu7, ofV] at h
    have h' : (4 * t^15) * v 4 = 0 := by linear_combination h
    exact (mul_eq_zero.mp h').resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ ht))
  have k5 : v 5 = 0 := by
    have h := H ⟨-36*t^9, -18*t^6, -68*t^4, 0, 54*t^3, 80*t, 9*t, 34⟩
    rw [trace_eq] at h
    simp only [mu0,mu1,mu2,mu3,mu4,mu5,mu6,mu7, ofV] at h
    have h' : (36 * t^17) * v 5 = 0 := by linear_combination h
    exact (mul_eq_zero.mp h').resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ ht))
  have k6 : v 6 = 0 := by
    have h := H ⟨-8*t^9, 0, -8*t^4, 0, 8*t^3, 8*t, 3*t, 2⟩
    rw [trace_eq] at h
    simp only [mu0,mu1,mu2,mu3,mu4,mu5,mu6,mu7, ofV] at h
    have h' : (32 * t^17) * v 6 = 0 := by linear_combination h
    exact (mul_eq_zero.mp h').resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ ht))
  have k7 : v 7 = 0 := by
    have h := H ⟨-72*t^9, 0, -256*t^4, -18*t^5, 144*t^3, 136*t, 9*t, 200⟩
    rw [trace_eq] at h
    simp only [mu0,mu1,mu2,mu3,mu4,mu5,mu6,mu7, ofV] at h
    have h' : (144 * t^18) * v 7 = 0 := by linear_combination h
    exact (mul_eq_zero.mp h').resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ ht))
  funext j
  fin_cases j
  · exact k0
  · exact k1
  · exact k2
  · exact k3
  · exact k4
  · exact k5
  · exact k6
  · exact k7
end AA

/-- reduction at t = 0 into a ring with elements satisfying the relations of I0 -/
def red0 {R T : Type} [CommRing R] [CommRing T] {t : R} (ρ : R →+* T) (ht : ρ t = 0) (ξ η ζ : T)
    (r1 : η^2 = 0) (r2 : ξ*ζ = 0) (r3 : ξ^3 - η*ζ = 0) (r4 : ξ^2*η = 0) (r5 : ζ^3 = 0) :
    AA R t →+* T where
  toFun u := ρ u.a0 + ρ u.a1 * (ξ) + ρ u.a2 * (η) + ρ u.a3 * (ζ) + ρ u.a4 * (ξ^2) + ρ u.a5 * (η*ξ) + ρ u.a6 * (ζ^2) + ρ u.a7 * (ζ*η)
  map_one' := by
    simp only [AA.o0,AA.o1,AA.o2,AA.o3,AA.o4,AA.o5,AA.o6,AA.o7, map_one, map_zero]
    ring
  map_zero' := by
    simp only [AA.z0,AA.z1,AA.z2,AA.z3,AA.z4,AA.z5,AA.z6,AA.z7, map_zero]
    ring
  map_add' u v := by
    simp only [AA.ad0,AA.ad1,AA.ad2,AA.ad3,AA.ad4,AA.ad5,AA.ad6,AA.ad7, map_add]
    ring
  map_mul' u v := by
    simp only [AA.mu0,AA.mu1,AA.mu2,AA.mu3,AA.mu4,AA.mu5,AA.mu6,AA.mu7, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat, ht]
    linear_combination -(((ρ u.a2)*(ρ v.a2) + (ρ u.a2)*(ρ v.a5)*ξ + (ρ u.a2)*(ρ v.a7)*ζ + (ρ u.a5)*(ρ v.a2)*ξ + (ρ u.a5)*(ρ v.a5)*ξ^2 + (ρ u.a5)*(ρ v.a7)*ζ*ξ + (ρ u.a7)*(ρ v.a2)*ζ + (ρ u.a7)*(ρ v.a5)*ζ*ξ + (ρ u.a7)*(ρ v.a7)*ζ^2) * r1 + ((ρ u.a1)*(ρ v.a3) + (ρ u.a1)*(ρ v.a6)*ζ + (ρ u.a1)*(ρ v.a7)*η + (ρ u.a2)*(ρ v.a6)*ξ^2 + (ρ u.a3)*(ρ v.a1) + (ρ u.a3)*(ρ v.a4)*ξ + (ρ u.a3)*(ρ v.a5)*η + (ρ u.a3)*(ρ v.a7)*ξ^2 + (ρ u.a4)*(ρ v.a3)*ξ + (ρ u.a4)*(ρ v.a4)*η + (ρ u.a4)*(ρ v.a6)*ζ*ξ + (ρ u.a4)*(ρ v.a7)*η*ξ + (ρ u.a5)*(ρ v.a3)*η + (ρ u.a5)*(ρ v.a6)*ζ*η + (ρ u.a6)*(ρ v.a1)*ζ + (ρ u.a6)*(ρ v.a2)*ξ^2 + (ρ u.a6)*(ρ v.a4)*ζ*ξ + (ρ u.a6)*(ρ v.a5)*ζ*η + (ρ u.a7)*(ρ v.a1)*η + (ρ u.a7)*(ρ v.a3)*ξ^2 + (ρ u.a7)*(ρ v.a4)*η*ξ) * r2 + ((ρ u.a1)*(ρ v.a4) - (ρ u.a2)*(ρ v.a6)*ζ - (ρ u.a3)*(ρ v.a7)*ζ + (ρ u.a4)*(ρ v.a1) + (ρ u.a4)*(ρ v.a4)*ξ - (ρ u.a6)*(ρ v.a2)*ζ - (ρ u.a7)*(ρ v.a3)*ζ) * r3 + ((ρ u.a1)*(ρ v.a5) + (ρ u.a2)*(ρ v.a4) + (ρ u.a4)*(ρ v.a2) + (ρ u.a4)*(ρ v.a5)*ξ + (ρ u.a5)*(ρ v.a1) + (ρ u.a5)*(ρ v.a4)*ξ) * r4 + ((ρ u.a3)*(ρ v.a6) + (ρ u.a6)*(ρ v.a3) + (ρ u.a6)*(ρ v.a6)*ζ + (ρ u.a6)*(ρ v.a7)*η + (ρ u.a7)*(ρ v.a6)*η) * r5)

theorem smooth_core {K T : Type} [Field K] [CharZero K] [CommRing T] [Algebra K T]
    (bT : Module.Basis (Fin 8) K T) (X Y Z : T)
    (r1 : Y^2 = 0) (r2 : X*Z = 0) (r3 : X^3 - Y*Z = 0) (r4 : X^2*Y = 0) (r5 : Z^3 = 0)
    (b0 : bT 0 = 1) (b1 : bT 1 = X) (b2 : bT 2 = Y) (b3 : bT 3 = Z) (b4 : bT 4 = X^2)
    (b5 : bT 5 = X*Y) (b6 : bT 6 = Z^2) (b7 : bT 7 = Y*Z)
    (o : T) (ho : o = 0) (g : K → T) (hg : ∀ c, g c = algebraMap K T c)
    (S' : NonAssocSemiring T) (hS : S' = @Semiring.toNonAssocSemiring T _) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra (PowerSeries K) A) (d : ℕ)
      (b : Module.Basis (Fin d) (PowerSeries K) A) (π : @RingHom A T _ S'),
      Algebra.discr (PowerSeries K) b ≠ 0 ∧ Function.Surjective π ∧
      (∀ z : A, π z = o ↔ z ∈ Ideal.span {algebraMap (PowerSeries K) A PowerSeries.X}) ∧
      ∀ c : K, π (algebraMap (PowerSeries K) A (PowerSeries.C c)) = g c := by
  subst hS ho
  have c2 : CharZero (PowerSeries K) := by
    apply charZero_of_injective_ringHom (f := PowerSeries.C (R := K))
    intro a b h
    have := congrArg (PowerSeries.constantCoeff (R := K)) h
    simpa using this
  let cc : PowerSeries K →+* K := PowerSeries.constantCoeff
  let am : K →+* T := algebraMap K T
  let ρ : PowerSeries K →+* T := am.comp cc
  have ccX : cc PowerSeries.X = 0 := PowerSeries.constantCoeff_X
  have hρ : ρ PowerSeries.X = 0 := by
    change am (cc PowerSeries.X) = 0
    rw [ccX, map_zero]
  let π : AA (PowerSeries K) PowerSeries.X →+* T := red0 ρ hρ X Y Z r1 r2 r3 r4 r5
  have hπ : ∀ u, π u = ∑ i, cc (AA.toV u i) • bT i := by
    intro u
    rw [Fin.sum_univ_eight, b0, b1, b2, b3, b4, b5, b6, b7]
    simp only [Algebra.smul_def]
    change am (cc u.a0) + am (cc u.a1) * X + am (cc u.a2) * Y + am (cc u.a3) * Z
      + am (cc u.a4) * X^2 + am (cc u.a5) * (Y*X) + am (cc u.a6) * Z^2 + am (cc u.a7) * (Z*Y)
      = am (cc u.a0) * 1 + am (cc u.a1) * X + am (cc u.a2) * Y + am (cc u.a3) * Z
      + am (cc u.a4) * X^2 + am (cc u.a5) * (X*Y) + am (cc u.a6) * Z^2 + am (cc u.a7) * (Y*Z)
    ring
  have hπa : ∀ r : PowerSeries K, π (algebraMap (PowerSeries K) (AA (PowerSeries K) PowerSeries.X) r) = am (cc r) := by
    intro r
    change am (cc r) + am (cc 0) * X + am (cc 0) * Y + am (cc 0) * Z
      + am (cc 0) * X^2 + am (cc 0) * (Y*X) + am (cc 0) * Z^2 + am (cc 0) * (Z*Y) = am (cc r)
    rw [map_zero cc, map_zero am]
    ring
  refine ⟨AA (PowerSeries K) PowerSeries.X, inferInstance, inferInstance, 8,
    AA.bas, π, AA.discr_ne PowerSeries.X_ne_zero, ?_, ?_, ?_⟩
  · intro w
    refine ⟨AA.ofV (fun i => PowerSeries.C (bT.repr w i)), ?_⟩
    rw [hπ]
    have e : ∀ i, cc (AA.toV (AA.ofV (fun i => PowerSeries.C (bT.repr w i)) :
        AA (PowerSeries K) PowerSeries.X) i) = bT.repr w i := by
      intro i
      rw [AA.toV_ofV]
      exact PowerSeries.constantCoeff_C _
    simp only [e]
    exact bT.sum_repr w
  · intro u
    constructor
    · intro h
      rw [hπ] at h
      have h' := Fintype.linearIndependent_iff.mp bT.linearIndependent _ h
      have h'' : ∀ i, ∃ w, AA.toV u i = PowerSeries.X * w :=
        fun i => PowerSeries.X_dvd_iff.mpr (h' i)
      choose w hw using h''
      rw [Ideal.mem_span_singleton]
      refine ⟨AA.ofV w, ?_⟩
      rw [← Algebra.smul_def]
      exact AA.ext (hw 0) (hw 1) (hw 2) (hw 3) (hw 4) (hw 5) (hw 6) (hw 7)
    · intro h
      rw [Ideal.mem_span_singleton] at h
      obtain ⟨w, rfl⟩ := h
      rw [map_mul, hπa, ccX, map_zero, zero_mul]
  · intro c
    rw [hπa, hg]
    exact congrArg am (PowerSeries.constantCoeff_C c)

theorem smooth_fun {K T Q : Type} [Field K] [CharZero K] [CommRing T] [Algebra K T] [CommRing Q]
    (j : Q → T) (j1 : j 1 = 1) (j0 : j 0 = 0) (jm : ∀ a b, j (a*b) = j a * j b)
    (js : ∀ a b, j (a-b) = j a - j b) (bT : Module.Basis (Fin 8) K T) (X Y Z : Q)
    (r1 : Y^2 = 0) (r2 : X*Z = 0) (r3 : X^3 - Y*Z = 0) (r4 : X^2*Y = 0) (r5 : Z^3 = 0)
    (b0 : bT 0 = j 1) (b1 : bT 1 = j X) (b2 : bT 2 = j Y) (b3 : bT 3 = j Z) (b4 : bT 4 = j (X^2))
    (b5 : bT 5 = j (X*Y)) (b6 : bT 6 = j (Z^2)) (b7 : bT 7 = j (Y*Z))
    (o : T) (ho : o = 0) (g : K → T) (hg : ∀ c, g c = algebraMap K T c)
    (S' : NonAssocSemiring T) (hS : S' = @Semiring.toNonAssocSemiring T _) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra (PowerSeries K) A) (d : ℕ)
      (b : Module.Basis (Fin d) (PowerSeries K) A) (π : @RingHom A T _ S'),
      Algebra.discr (PowerSeries K) b ≠ 0 ∧ Function.Surjective π ∧
      (∀ z : A, π z = o ↔ z ∈ Ideal.span {algebraMap (PowerSeries K) A PowerSeries.X}) ∧
      ∀ c : K, π (algebraMap (PowerSeries K) A (PowerSeries.C c)) = g c := by
  have jp : ∀ a n, j (a^n) = (j a)^n := by
    intro a n
    induction n with
    | zero => rw [pow_zero, pow_zero, j1]
    | succ n ih => rw [pow_succ, pow_succ, jm, ih]
  exact smooth_core bT (j X) (j Y) (j Z)
    (by rw [← jp, r1, j0]) (by rw [← jm, r2, j0]) (by rw [← jp, ← jm, ← js, r3, j0])
    (by rw [← jp, ← jm, r4, j0]) (by rw [← jp, r5, j0])
    (by rw [b0, j1]) b1 b2 b3 (by rw [b4, jp]) (by rw [b5, jm])
    (by rw [b6, jp]) (by rw [b7, jm]) o ho g hg S' hS

open scoped TensorProduct in
theorem smooth_tensor {k B : Type} [Field k] [CharZero k] [CommRing B] [Algebra k B]
    (bQ : Module.Basis (Fin 8) k B) (X Y Z : B)
    (r1 : Y^2 = 0) (r2 : X*Z = 0) (r3 : X^3 - Y*Z = 0) (r4 : X^2*Y = 0) (r5 : Z^3 = 0)
    (h0 : bQ 0 = 1) (h1 : bQ 1 = X) (h2 : bQ 2 = Y) (h3 : bQ 3 = Z) (h4 : bQ 4 = X^2)
    (h5 : bQ 5 = X*Y) (h6 : bQ 6 = Z^2) (h7 : bQ 7 = Y*Z)
    (o : AlgebraicClosure k ⊗[k] B) (ho : o = 0)
    (g : AlgebraicClosure k → AlgebraicClosure k ⊗[k] B)
    (hg : ∀ c, g c = algebraMap (AlgebraicClosure k) (AlgebraicClosure k ⊗[k] B) c)
    (S' : NonAssocSemiring (AlgebraicClosure k ⊗[k] B))
    (hS : S' = @Semiring.toNonAssocSemiring (AlgebraicClosure k ⊗[k] B) _) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra (PowerSeries (AlgebraicClosure k)) A) (d : ℕ)
      (b : Module.Basis (Fin d) (PowerSeries (AlgebraicClosure k)) A) (π : @RingHom A (AlgebraicClosure k ⊗[k] B) _ S'),
      Algebra.discr (PowerSeries (AlgebraicClosure k)) b ≠ 0 ∧ Function.Surjective π ∧
      (∀ z : A, π z = o ↔ z ∈ Ideal.span {algebraMap (PowerSeries (AlgebraicClosure k)) A PowerSeries.X}) ∧
      ∀ c : AlgebraicClosure k, π (algebraMap (PowerSeries (AlgebraicClosure k)) A (PowerSeries.C c)) = g c := by
  have c1 : CharZero (AlgebraicClosure k) :=
    charZero_of_injective_algebraMap (algebraMap k (AlgebraicClosure k)).injective
  let ι : B →ₐ[k] AlgebraicClosure k ⊗[k] B := Algebra.TensorProduct.includeRight
  have bv : ∀ i, Algebra.TensorProduct.basis (AlgebraicClosure k) bQ i = ι (bQ i) :=
    fun i => Algebra.TensorProduct.basis_apply bQ i
  refine smooth_fun (fun b => ι b) ?_ ?_ ?_ ?_ (Algebra.TensorProduct.basis (AlgebraicClosure k) bQ) X Y Z
    r1 r2 r3 r4 r5
    ((bv 0).trans (congrArg ι h0)) ((bv 1).trans (congrArg ι h1)) ((bv 2).trans (congrArg ι h2))
    ((bv 3).trans (congrArg ι h3)) ((bv 4).trans (congrArg ι h4)) ((bv 5).trans (congrArg ι h5))
    ((bv 6).trans (congrArg ι h6)) ((bv 7).trans (congrArg ι h7)) o ho g hg S' hS
  · first
      | exact map_one ι
      | exact ι.map_one
      | rfl
      | exact Algebra.TensorProduct.one_def.symm
      | exact ι.toRingHom.map_one
  · first
      | exact map_zero ι
      | exact ι.map_zero
      | exact TensorProduct.tmul_zero _ _
  · intro a b
    first
      | exact map_mul ι a b
      | exact ι.map_mul a b
      | (have h := Algebra.TensorProduct.tmul_mul_tmul (R := k) (1 : AlgebraicClosure k) 1 a b
         rw [one_mul] at h
         exact h.symm)
  · intro a b
    first
      | exact map_sub ι a b
      | exact ι.map_sub a b
      | exact TensorProduct.tmul_sub _ _ _

open scoped TensorProduct in
theorem smooth_gen {k : Type} [Field k] [CharZero k] (I : Ideal (OMA.S_arxiv_2409_17009_c2.Poly k))
    (bQ : Module.Basis (Fin 8) k (OMA.S_arxiv_2409_17009_c2.Poly k ⧸ I)) (ξ0 η0 ζ0 : OMA.S_arxiv_2409_17009_c2.Poly k ⧸ I)
    (s1 : η0^2 = 0) (s2 : ξ0*ζ0 = 0) (s3 : ξ0^3 - η0*ζ0 = 0) (s4 : ξ0^2*η0 = 0) (s5 : ζ0^3 = 0)
    (h0 : bQ 0 = 1) (h1 : bQ 1 = ξ0) (h2 : bQ 2 = η0) (h3 : bQ 3 = ζ0) (h4 : bQ 4 = ξ0^2)
    (h5 : bQ 5 = ξ0*η0) (h6 : bQ 6 = ζ0^2) (h7 : bQ 7 = η0*ζ0) : IsSmoothable I := by
  unfold IsSmoothable
  refine smooth_tensor (k := k) (B := OMA.S_arxiv_2409_17009_c2.Poly k ⧸ I) bQ ξ0 η0 ζ0
    s1 s2 s3 s4 s5 h0 h1 h2 h3 h4 h5 h6 h7 _ ?_ _ ?_ _ ?_
  · rfl
  · intro c
    rfl
  · first
      | rfl
      | exact NonAssocSemiring.ext rfl rfl

def qm : Fin 8 → P := ![1, x, y, z, x^2, x*y, z^2, y*z]

theorem qm_sum (g : Fin 8 → ℚ) : ∑ i, g i • (Ideal.Quotient.mk I0 (qm i)) =
    Ideal.Quotient.mk I0 (nf (g 0) (g 1) (g 2) (g 3) (g 4) (g 5) (g 6) (g 7)) := by
  have e : ∀ (c : ℚ) (p : P), c • (Ideal.Quotient.mk I0 p) = Ideal.Quotient.mk I0 (C c * p) := by
    intro c p
    rw [← smul_eq_C_mul]
    rfl
  simp only [e, ← map_sum]
  congr 1
  rw [Fin.sum_univ_eight]
  simp only [nf]
  change C (g 0) * 1 + C (g 1) * x + C (g 2) * y + C (g 3) * z + C (g 4) * x^2 + C (g 5) * (x*y)
    + C (g 6) * z^2 + C (g 7) * (y*z) = _
  ring

theorem qm_li : LinearIndependent ℚ (fun i => Ideal.Quotient.mk I0 (qm i)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [qm_sum] at hg
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := nf_mem (Ideal.Quotient.eq_zero_iff_mem.mp hg)
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7

theorem qm_sp : ⊤ ≤ Submodule.span ℚ (Set.range (fun i => Ideal.Quotient.mk I0 (qm i))) := by
  intro q _
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
  have h := qm_sum ![co 0 0 0 p, co 1 0 0 p, co 0 1 0 p, co 0 0 1 p, co 2 0 0 p, co 1 1 0 p,
    co 0 0 2 p, co 0 1 1 p + co 3 0 0 p]
  have h' : Ideal.Quotient.mk I0 p = Ideal.Quotient.mk I0 (nf (co 0 0 0 p) (co 1 0 0 p)
      (co 0 1 0 p) (co 0 0 1 p) (co 2 0 0 p) (co 1 1 0 p) (co 0 0 2 p)
      (co 0 1 1 p + co 3 0 0 p)) := Ideal.Quotient.eq.mpr (red p)
  have h'' := h'.trans h.symm
  rw [h'']
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

def bQ0 : Module.Basis (Fin 8) ℚ (P ⧸ I0) := Module.Basis.mk qm_li qm_sp

theorem bQ0_val (i : Fin 8) : bQ0 i = Ideal.Quotient.mk I0 (qm i) := Module.Basis.mk_apply _ _ i

theorem smoothable : IsSmoothable I0 := by
  refine smooth_gen I0 bQ0 (Ideal.Quotient.mk I0 x) (Ideal.Quotient.mk I0 y)
    (Ideal.Quotient.mk I0 z) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr g1
  · rw [← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr g2
  · rw [← map_pow, ← map_mul, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr g3
  · rw [← map_pow, ← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr g4
  · rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr g5
  · rw [bQ0_val]
    exact map_one _
  · rw [bQ0_val]
    rfl
  · rw [bQ0_val]
    rfl
  · rw [bQ0_val]
    rfl
  · rw [bQ0_val]
    exact map_pow _ _ _
  · rw [bQ0_val]
    exact map_mul _ _ _
  · rw [bQ0_val]
    exact map_pow _ _ _
  · rw [bQ0_val]
    exact map_mul _ _ _

end
end BGor

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2409_17009_c2.main) := by
  intro h
  obtain ⟨h1, h2⟩ := h ℚ BGor.I0 BGor.I0_finite BGor.smoothable
  exact BGor.not_broken (h1.mpr (h2.mp BGor.licci))
