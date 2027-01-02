import OMAReductions.R_molecular_graph_global_rigidity_conjecture_R3
import Mathlib

-- Proof of molecular-graph-global-rigidity-conjecture.R3.H2
-- Necessity of highly 6/5-tree-connectedness for global rigidity of the square of a
-- molecular graph G in R^3 (minimum degree >= 2, n >= 5), proved from first principles:
-- Module 1: Generic realizations in open boxes, 3D cross product, rigid uniqueness.
-- Module 2: Asimow-Roth constant-rank infinitesimal flex theorem.
-- Module 3: 2-regular connected graphs (n = 5, C6^2 octahedron via integer witness + IFT, n >= 7).
-- Module 4: Piola-Stokes zero-degree theorem on the torus [-pi, pi]^d.
-- Module 5: BFS tree Rodrigues body-hinge motions and main necessity theorem.

namespace MolRigidityR3H2

open OMA.S_molecular_graph_global_rigidity_conjecture
open OMA.R_molecular_graph_global_rigidity_conjecture_R3
open scoped BigOperators RealInnerProductSpace Classical Matrix
open Finset Set Filter Topology

noncomputable section

abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev Coords (n : ℕ) := Fin n × Fin 3 → ℝ

def toCoords {n : ℕ} (p : Fin n → E3) : Coords n := fun c => p c.1 c.2
def ofCoords {n : ℕ} (x : Coords n) : Fin n → E3 := fun i => WithLp.toLp 2 (fun j => x (i, j))

@[simp] lemma toCoords_ofCoords {n : ℕ} (x : Coords n) : toCoords (ofCoords x) = x := rfl
@[simp] lemma ofCoords_toCoords {n : ℕ} (p : Fin n → E3) : ofCoords (toCoords p) = p := by
  ext i j; rfl

-- =========================================================================
-- MODULE 1: Generic Realizations in Open Boxes, Cross Product, Rigid Uniqueness
-- =========================================================================

def cross3 (x y : E3) : E3 :=
  WithLp.toLp 2 (fun i : Fin 3 =>
    match i with
    | ⟨0, _⟩ => x 1 * y 2 - x 2 * y 1
    | ⟨1, _⟩ => x 2 * y 0 - x 0 * y 2
    | ⟨2, _⟩ => x 0 * y 1 - x 1 * y 0)

lemma inner_cross3 (x y z : E3) :
    ⟪cross3 x y, z⟫ =
      (x 1 * y 2 - x 2 * y 1) * z 0 +
      (x 2 * y 0 - x 0 * y 2) * z 1 +
      (x 0 * y 1 - x 1 * y 0) * z 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Fin.sum_univ_three, star_trivial, cross3]
  ring

lemma inner_cross3_left (x y : E3) : ⟪cross3 x y, x⟫ = 0 := by rw [inner_cross3]; ring
lemma inner_cross3_right (x y : E3) : ⟪cross3 x y, y⟫ = 0 := by rw [inner_cross3]; ring

lemma cross3_anticomm (x y : E3) : cross3 x y = -cross3 y x := by
  ext i; fin_cases i <;> simp [cross3] <;> ring

lemma cross3_self (x : E3) : cross3 x x = 0 := by
  ext i; fin_cases i <;> simp [cross3] <;> ring

lemma norm_cross3_sq (x y : E3) :
    ‖cross3 x y‖ ^ 2 = ‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, dotProduct, star_trivial, cross3]
  ring

lemma cramer3 (v1 v2 v3 w : E3) :
    ⟪cross3 v1 v2, v3⟫ • w =
      ⟪w, v1⟫ • cross3 v2 v3 + ⟪w, v2⟫ • cross3 v3 v1 + ⟪w, v3⟫ • cross3 v1 v2 := by
  ext i
  rw [PiLp.smul_apply, PiLp.add_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, PiLp.smul_apply]
  simp only [smul_eq_mul]
  rw [inner_cross3, EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Fin.sum_univ_three, star_trivial]
  rcases ((by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) i) with rfl | rfl | rfl <;>
    simp only [cross3] <;> ring

lemma eq_zero_of_inner_three {v1 v2 v3 w : E3} (hdet : ⟪cross3 v1 v2, v3⟫ ≠ 0)
    (h1 : ⟪w, v1⟫ = 0) (h2 : ⟪w, v2⟫ = 0) (h3 : ⟪w, v3⟫ = 0) : w = 0 := by
  have hc := cramer3 v1 v2 v3 w
  rw [h1, h2, h3, zero_smul, zero_smul, zero_smul, add_zero, add_zero] at hc
  exact (smul_eq_zero.mp hc).resolve_left hdet

lemma eq_of_dist_eq_four {p0 p1 p2 p3 x y : E3}
    (hdet : ⟪cross3 (p1 - p0) (p2 - p0), p3 - p0⟫ ≠ 0)
    (h0 : dist y p0 = dist x p0) (h1 : dist y p1 = dist x p1)
    (h2 : dist y p2 = dist x p2) (h3 : dist y p3 = dist x p3) : y = x := by
  have hinner : ∀ a : E3, dist y a = dist x a → ⟪y - x, a - p0⟫ = 0 := fun a ha => by
    have ha2 : ‖y - a‖ ^ 2 = ‖x - a‖ ^ 2 := by rw [← dist_eq_norm, ← dist_eq_norm, ha]
    have h02 : ‖y - p0‖ ^ 2 = ‖x - p0‖ ^ 2 := by rw [← dist_eq_norm, ← dist_eq_norm, h0]
    rw [norm_sub_sq_real, norm_sub_sq_real] at ha2 h02
    have : ⟪y - x, a - p0⟫ = ⟪y, a⟫ - ⟪x, a⟫ - ⟪y, p0⟫ + ⟪x, p0⟫ := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right]; ring
    linarith
  exact sub_eq_zero.mp (eq_zero_of_inner_three hdet (hinner p1 h1) (hinner p2 h2) (hinner p3 h3))

lemma mat_mulVec_cross3 (R : Matrix (Fin 3) (Fin 3) ℝ)
    (hO : Rᵀ * R = 1) (hdet : R.det = 1) (a b : E3) :
    WithLp.toLp 2 (R.mulVec (cross3 a b).ofLp) =
      cross3 (WithLp.toLp 2 (R.mulVec a.ofLp)) (WithLp.toLp 2 (R.mulVec b.ofLp)) := by
  have hmul : ∀ i j : Fin 3, ∑ k : Fin 3, R k i * R k j = if i = j then 1 else 0 := fun i j => by
    have := congrFun (congrFun hO i) j
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using this
  have hO' : R * Rᵀ = 1 := mul_eq_one_comm.mp hO
  have hmul' : ∀ i j : Fin 3, ∑ k : Fin 3, R i k * R j k = if i = j then 1 else 0 := fun i j => by
    have := congrFun (congrFun hO' i) j
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using this
  have h00 := hmul' 0 0; have h11 := hmul' 1 1; have h22 := hmul' 2 2
  have h01 := hmul' 0 1; have h02 := hmul' 0 2; have h12 := hmul' 1 2
  simp only [Fin.sum_univ_three, ↓reduceIte, Fin.reduceEq] at h00 h11 h22 h01 h02 h12
  have hdet' : R 0 0 * (R 1 1 * R 2 2 - R 1 2 * R 2 1) -
      R 0 1 * (R 1 0 * R 2 2 - R 1 2 * R 2 0) +
      R 0 2 * (R 1 0 * R 2 1 - R 1 1 * R 2 0) = 1 := by
    rw [Matrix.det_fin_three] at hdet; linarith
  -- Verify R = adjugate Rᵀ = cofactor matrix of R, i.e., each row of R is the cross product of the other two
  have hr0 : WithLp.toLp 2 (fun j => R 0 j) =
      cross3 (WithLp.toLp 2 (fun j => R 1 j)) (WithLp.toLp 2 (fun j => R 2 j)) := by
    set u0 : E3 := WithLp.toLp 2 (fun j => R 0 j)
    set u1 : E3 := WithLp.toLp 2 (fun j => R 1 j)
    set u2 : E3 := WithLp.toLp 2 (fun j => R 2 j)
    have hu12 : ⟪cross3 u1 u2, u0⟫ = 1 := by rw [inner_cross3]; dsimp [u0, u1, u2]; linarith
    have hu01 : ⟪u0, u1⟫ = 0 := by rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_three, u0, u1]; linarith
    have hu02 : ⟪u0, u2⟫ = 0 := by rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_three, u0, u2]; linarith
    have hu00 : ‖u0‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, sq_abs, u0]; linarith
    have hu11 : ‖u1‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, sq_abs, u1]; linarith
    have hu22 : ‖u2‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, sq_abs, u2]; linarith
    have hu12_ip : ⟪u1, u2⟫ = 0 := by rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_three, u1, u2]; linarith
    have hnorm : ‖cross3 u1 u2‖ ^ 2 = 1 := by rw [norm_cross3_sq, hu11, hu22, hu12_ip]; ring
    have hdiff : ‖u0 - cross3 u1 u2‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hu00, hnorm, real_inner_comm (cross3 u1 u2) u0, hu12]; ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff))
  have hr1 : WithLp.toLp 2 (fun j => R 1 j) =
      cross3 (WithLp.toLp 2 (fun j => R 2 j)) (WithLp.toLp 2 (fun j => R 0 j)) := by
    set u0 : E3 := WithLp.toLp 2 (fun j => R 0 j)
    set u1 : E3 := WithLp.toLp 2 (fun j => R 1 j)
    set u2 : E3 := WithLp.toLp 2 (fun j => R 2 j)
    have hu20 : ⟪cross3 u2 u0, u1⟫ = 1 := by rw [inner_cross3]; dsimp [u0, u1, u2]; linarith
    have hu00 : ‖u0‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, sq_abs, u0]; linarith
    have hu11 : ‖u1‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, sq_abs, u1]; linarith
    have hu22 : ‖u2‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, sq_abs, u2]; linarith
    have hu20_ip : ⟪u2, u0⟫ = 0 := by rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_three, u0, u2]; linarith
    have hnorm : ‖cross3 u2 u0‖ ^ 2 = 1 := by rw [norm_cross3_sq, hu22, hu00, hu20_ip]; ring
    have hdiff : ‖u1 - cross3 u2 u0‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hu11, hnorm, real_inner_comm (cross3 u2 u0) u1, hu20]; ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff))
  have hr2 : WithLp.toLp 2 (fun j => R 2 j) =
      cross3 (WithLp.toLp 2 (fun j => R 0 j)) (WithLp.toLp 2 (fun j => R 1 j)) := by
    set u0 : E3 := WithLp.toLp 2 (fun j => R 0 j)
    set u1 : E3 := WithLp.toLp 2 (fun j => R 1 j)
    set u2 : E3 := WithLp.toLp 2 (fun j => R 2 j)
    have hu01 : ⟪cross3 u0 u1, u2⟫ = 1 := by rw [inner_cross3]; dsimp [u0, u1, u2]; linarith
    have hu00 : ‖u0‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, sq_abs, u0]; linarith
    have hu11 : ‖u1‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, sq_abs, u1]; linarith
    have hu22 : ‖u2‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, sq_abs, u2]; linarith
    have hu01_ip : ⟪u0, u1⟫ = 0 := by rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_three, u0, u1]; linarith
    have hnorm : ‖cross3 u0 u1‖ ^ 2 = 1 := by rw [norm_cross3_sq, hu00, hu11, hu01_ip]; ring
    have hdiff : ‖u2 - cross3 u0 u1‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hu22, hnorm, real_inner_comm (cross3 u0 u1) u2, hu01]; ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff))
  have c00 := congrFun (congrArg WithLp.ofLp hr0) 0
  have c01 := congrFun (congrArg WithLp.ofLp hr0) 1
  have c02 := congrFun (congrArg WithLp.ofLp hr0) 2
  have c10 := congrFun (congrArg WithLp.ofLp hr1) 0
  have c11 := congrFun (congrArg WithLp.ofLp hr1) 1
  have c12 := congrFun (congrArg WithLp.ofLp hr1) 2
  have c20 := congrFun (congrArg WithLp.ofLp hr2) 0
  have c21 := congrFun (congrArg WithLp.ofLp hr2) 1
  have c22 := congrFun (congrArg WithLp.ofLp hr2) 2
  simp only [cross3] at c00 c01 c02 c10 c11 c12 c20 c21 c22
  ext i
  rcases ((by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) i) with rfl | rfl | rfl <;>
    simp only [cross3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · rw [c00, c01, c02]; ring
  · rw [c10, c11, c12]; ring
  · rw [c20, c21, c22]; ring

lemma rot_eq_one_of_fixes_three {R : Matrix (Fin 3) (Fin 3) ℝ} {t u v w : E3}
    (hO : Rᵀ * R = 1) (hdet : R.det = 1)
    (hnc : cross3 (v - u) (w - u) ≠ 0)
    (hu : WithLp.toLp 2 (R.mulVec u.ofLp) + t = u)
    (hv : WithLp.toLp 2 (R.mulVec v.ofLp) + t = v)
    (hw : WithLp.toLp 2 (R.mulVec w.ofLp) + t = w) :
    R = 1 ∧ t = 0 := by
  set a := v - u
  set b := w - u
  set c := cross3 a b
  have hRa : WithLp.toLp 2 (R.mulVec a.ofLp) = a := by
    ext i; have h1 := congrFun (congrArg WithLp.ofLp hv) i; have h2 := congrFun (congrArg WithLp.ofLp hu) i
    simp only [PiLp.add_apply, PiLp.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, a] at h1 h2 ⊢
    linarith
  have hRb : WithLp.toLp 2 (R.mulVec b.ofLp) = b := by
    ext i; have h1 := congrFun (congrArg WithLp.ofLp hw) i; have h2 := congrFun (congrArg WithLp.ofLp hu) i
    simp only [PiLp.add_apply, PiLp.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, b] at h1 h2 ⊢
    linarith
  have hRc : WithLp.toLp 2 (R.mulVec c.ofLp) = c := by
    rw [mat_mulVec_cross3 R hO hdet a b, hRa, hRb]
  have hdet_abc : ⟪cross3 a b, c⟫ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hnc)
  have hR1 : R = 1 := by
    ext i j
    have hrow : WithLp.toLp 2 (fun k => (R - 1) i k) = 0 := by
      refine eq_zero_of_inner_three hdet_abc ?_ ?_ ?_
      · rw [EuclideanSpace.inner_eq_star_dotProduct]
        have := congrFun (congrArg WithLp.ofLp hRa) i
        simp only [dotProduct, Fin.sum_univ_three, star_trivial, Matrix.sub_apply, Matrix.one_apply,
          Matrix.mulVec] at this ⊢
        rcases ((by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) i) with rfl | rfl | rfl <;>
          simp at this ⊢ <;> linarith
      · rw [EuclideanSpace.inner_eq_star_dotProduct]
        have := congrFun (congrArg WithLp.ofLp hRb) i
        simp only [dotProduct, Fin.sum_univ_three, star_trivial, Matrix.sub_apply, Matrix.one_apply,
          Matrix.mulVec] at this ⊢
        rcases ((by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) i) with rfl | rfl | rfl <;>
          simp at this ⊢ <;> linarith
      · rw [EuclideanSpace.inner_eq_star_dotProduct]
        have := congrFun (congrArg WithLp.ofLp hRc) i
        simp only [dotProduct, Fin.sum_univ_three, star_trivial, Matrix.sub_apply, Matrix.one_apply,
          Matrix.mulVec] at this ⊢
        rcases ((by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) i) with rfl | rfl | rfl <;>
          simp at this ⊢ <;> linarith
    have := congrFun (congrArg WithLp.ofLp hrow) j
    simpa [Matrix.sub_apply, sub_eq_zero] using this
  refine ⟨hR1, ?_⟩
  subst hR1
  ext i; have := congrFun (congrArg WithLp.ofLp hu) i; simpa using this

-- Generic realizations inside any open box
private lemma aeval_cons_eq_eval_map {k : ℕ} (x : Fin k → ℝ) (r : ℝ)
    (P : MvPolynomial (Fin (k + 1)) ℚ) :
    MvPolynomial.aeval (Fin.cons r x) P =
      Polynomial.eval r ((MvPolynomial.finSuccEquiv ℚ k P).map (MvPolynomial.aeval x).toRingHom) := by
  induction P using MvPolynomial.induction_on with
  | C q =>
    have hC : MvPolynomial.finSuccEquiv ℚ k (MvPolynomial.C q) = Polynomial.C (MvPolynomial.C q) := by
      simp [MvPolynomial.finSuccEquiv_apply, MvPolynomial.eval₂Hom_C]
    simp [hC]
  | add p q hp hq => simp [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp]
    congr 1
    refine Fin.cases ?_ ?_ i
    · simp [MvPolynomial.finSuccEquiv_X_zero]
    · intro j; simp [MvPolynomial.finSuccEquiv_X_succ]

lemma exists_algIndep_near : ∀ {k : ℕ} (c : Fin k → ℝ) {ε : ℝ}, 0 < ε →
    ∃ x : Fin k → ℝ, AlgebraicIndependent ℚ x ∧ ∀ i, |x i - c i| < ε
  | 0, _, _, _ => ⟨Fin.elim0, algebraicIndependent_empty_type, fun i => i.elim0⟩
  | k + 1, c, ε, hε => by
    obtain ⟨x, hx, hnear⟩ := exists_algIndep_near (fun j : Fin k => c j.succ) hε
    have hinj : Function.Injective (MvPolynomial.aeval (R := ℚ) x) :=
      algebraicIndependent_iff_injective_aeval.mp hx
    have : Countable (MvPolynomial (Fin k) ℚ) :=
      Function.Injective.countable
        (f := fun p : MvPolynomial (Fin k) ℚ =>
          Finsupp.onFinset p.support p.coeff fun _ h => MvPolynomial.mem_support_iff.mpr h)
        fun p q h => by ext m; exact congrArg (fun f => f m) h
    have : Countable (Polynomial (MvPolynomial (Fin k) ℚ)) :=
      Function.Injective.countable
        (f := fun P : Polynomial (MvPolynomial (Fin k) ℚ) =>
          Finsupp.onFinset P.support P.coeff fun _ h => Polynomial.mem_support_iff.mpr h)
        fun P Q h => Polynomial.ext fun m => congrArg (fun f => f m) h
    let bad : Set ℝ :=
      ⋃ (Q : Polynomial (MvPolynomial (Fin k) ℚ)) (_ : Q ≠ 0),
        { r : ℝ | Polynomial.eval r (Q.map (MvPolynomial.aeval x).toRingHom) = 0 }
    have hbad_cnt : bad.Countable := by
      refine Set.countable_iUnion fun Q => Set.countable_iUnion fun hQ => ?_
      have hmap_ne : Q.map (MvPolynomial.aeval x).toRingHom ≠ 0 := by
        intro h0; apply hQ; refine Polynomial.ext fun m => ?_
        have hm := congrArg (fun p => p.coeff m) h0
        simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at hm
        exact hinj (hm.trans (map_zero _).symm)
      exact (Polynomial.finite_setOfPred_isRoot hmap_ne).countable
    have hex_r : ∃ r ∈ Set.Ioo (c 0 - ε) (c 0 + ε), r ∉ bad := by
      by_contra h; push Not at h
      have hcnt : (Set.Ioo (c 0 - ε) (c 0 + ε)).Countable := hbad_cnt.mono h
      have hle : Cardinal.mk (Set.Ioo (c 0 - ε) (c 0 + ε)) ≤ Cardinal.aleph0 :=
        Cardinal.le_aleph0_iff_set_countable.mpr hcnt
      rw [Cardinal.mk_Ioo_real (by linarith)] at hle
      exact not_le_of_gt Cardinal.aleph0_lt_continuum hle
    obtain ⟨r, hr_mem, hr⟩ := hex_r
    refine ⟨Fin.cons r x, algebraicIndependent_iff_injective_aeval.mpr ?_, fun i => ?_⟩
    · rw [injective_iff_map_eq_zero]
      intro P hP
      let Q := MvPolynomial.finSuccEquiv ℚ k P
      have hQ0 : Q = 0 := by
        by_contra hQne
        apply hr
        refine Set.mem_iUnion.mpr ⟨Q, Set.mem_iUnion.mpr ⟨hQne, ?_⟩⟩
        change Polynomial.eval r (Q.map (MvPolynomial.aeval x).toRingHom) = 0
        rw [← aeval_cons_eq_eval_map x r P]
        exact hP
      exact (MvPolynomial.finSuccEquiv ℚ k).injective (by simpa [Q] using hQ0)
    · refine Fin.cases ?_ ?_ i
      · simp only [Fin.cons_zero, abs_lt]; exact ⟨by linarith [hr_mem.1], by linarith [hr_mem.2]⟩
      · intro j; simpa using hnear j

lemma exists_generic_near {n : ℕ} (p₀ : Fin n → E3) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Fin n → E3, IsGeneric p ∧ ∀ i j, |p i j - p₀ i j| < ε := by
  let e : Fin n × Fin 3 ≃ Fin (n * 3) := finProdFinEquiv
  obtain ⟨x, hx, hnear⟩ := exists_algIndep_near (fun k => toCoords p₀ (e.symm k)) hε
  refine ⟨fun i => WithLp.toLp 2 (fun j => x (e (i, j))), ?_, fun i j => ?_⟩
  · have hcomp : (fun c : Fin n × Fin 3 => (WithLp.toLp 2 (fun j => x (e (c.1, j)))) c.2) = x ∘ e := rfl
    rw [IsGeneric, hcomp]
    exact AlgebraicIndependent.comp hx e e.injective
  · simpa [toCoords] using hnear (e (i, j))

lemma exists_generic (n : ℕ) : ∃ p : Fin n → E3, IsGeneric p := by
  obtain ⟨p, hp, _⟩ := exists_generic_near (fun _ : Fin n => (0 : E3)) zero_lt_one
  exact ⟨p, hp⟩

lemma generic_det3_ne_zero {n : ℕ} {p : Fin n → E3} (hp : IsGeneric p) {s0 s1 s2 w : Fin n}
    (h01 : s0 ≠ s1) (h02 : s0 ≠ s2) (h0w : s0 ≠ w)
    (h12 : s1 ≠ s2) (h1w : s1 ≠ w) (h2w : s2 ≠ w) :
    ⟪cross3 (p s1 - p s0) (p s2 - p s0), p w - p s0⟫ ≠ 0 := by
  let X (i : Fin n) (j : Fin 3) : MvPolynomial (Fin n × Fin 3) ℚ := MvPolynomial.X (i, j)
  let dx (i : Fin n) (j : Fin 3) : MvPolynomial (Fin n × Fin 3) ℚ := X i j - X s0 j
  let P : MvPolynomial (Fin n × Fin 3) ℚ :=
    (dx s1 1 * dx s2 2 - dx s1 2 * dx s2 1) * dx w 0 +
    (dx s1 2 * dx s2 0 - dx s1 0 * dx s2 2) * dx w 1 +
    (dx s1 0 * dx s2 1 - dx s1 1 * dx s2 0) * dx w 2
  have hP_ne : P ≠ 0 := by
    intro h0
    let val : Fin n × Fin 3 → ℚ := fun c =>
      if c.1 = s1 ∧ c.2 = 0 then 1
      else if c.1 = s2 ∧ c.2 = 1 then 1
      else if c.1 = w ∧ c.2 = 2 then 1
      else 0
    have hev := congrArg (MvPolynomial.eval val) h0
    simp only [P, dx, X, val, map_add, map_sub, map_mul, map_zero, MvPolynomial.eval_X,
      h01, h02, h0w, h12, h12.symm, h1w, h1w.symm, h2w, h2w.symm,
      and_true, and_false, ↓reduceIte, Fin.reduceEq] at hev
    norm_num at hev
  have haeval : MvPolynomial.aeval (fun c : Fin n × Fin 3 => p c.1 c.2) P =
      ⟪cross3 (p s1 - p s0) (p s2 - p s0), p w - p s0⟫ := by
    rw [inner_cross3]
    simp only [P, dx, X, map_add, map_sub, map_mul, MvPolynomial.aeval_X, PiLp.sub_apply]
  rw [← haeval]
  have hinj := algebraicIndependent_iff_injective_aeval.mp hp
  intro hzero
  exact hP_ne (hinj (by simpa using hzero))

lemma generic_cross_ne_zero {n : ℕ} (hn : 4 ≤ n) {p : Fin n → E3} (hp : IsGeneric p)
    {s0 s1 s2 : Fin n} (h01 : s0 ≠ s1) (h02 : s0 ≠ s2) (h12 : s1 ≠ s2) :
    cross3 (p s1 - p s0) (p s2 - p s0) ≠ 0 := by
  have hcard : ({s0, s1, s2} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
    have : ({s0, s1, s2} : Finset (Fin n)).card ≤ 3 := by
      exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
    simp only [Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
  intro h0
  have hdet := generic_det3_ne_zero hp h01 h02 (Ne.symm hw.1) h12 (Ne.symm hw.2.1) (Ne.symm hw.2.2)
  rw [h0, inner_zero_left] at hdet
  exact hdet rfl

lemma generic_ne {n : ℕ} (hn : 4 ≤ n) {p : Fin n → E3} (hp : IsGeneric p) {u v : Fin n} (huv : u ≠ v) :
    p u ≠ p v := by
  have hcard : ({u, v} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
    have : ({u, v} : Finset (Fin n)).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
    simp only [Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
  intro heq
  have hc := generic_cross_ne_zero hn hp huv (Ne.symm hw.1) (Ne.symm hw.2)
  rw [heq, sub_self] at hc
  exact hc (by ext i; fin_cases i <;> simp [cross3])

-- Infinitesimal isometry kernel of K_n has finrank <= 6
def infIsomSubspace {n : ℕ} (p : Fin n → E3) : Submodule ℝ (Coords n) where
  carrier := { dx | ∀ u v : Fin n, ⟪ofCoords dx u - ofCoords dx v, p u - p v⟫ = 0 }
  zero_mem' := fun u v => by simp [ofCoords]
  add_mem' := fun {x y} hx hy u v => by
    have : ofCoords (x + y) u - ofCoords (x + y) v =
        (ofCoords x u - ofCoords x v) + (ofCoords y u - ofCoords y v) := by
      ext j; simp [ofCoords]; ring
    rw [this, inner_add_left, hx u v, hy u v, add_zero]
  smul_mem' := fun c {x} hx u v => by
    have : ofCoords (c • x) u - ofCoords (c • x) v = c • (ofCoords x u - ofCoords x v) := by
      ext j; simp [ofCoords]; ring
    rw [this, inner_smul_left, hx u v, mul_zero]

lemma finrank_infIsomSubspace_le_six {n : ℕ} (hn : 4 ≤ n) {p : Fin n → E3} (hp : IsGeneric p) :
    Module.finrank ℝ (infIsomSubspace p) ≤ 6 := by
  let a0 : Fin n := ⟨0, by omega⟩
  let a1 : Fin n := ⟨1, by omega⟩
  let a2 : Fin n := ⟨2, by omega⟩
  let a3 : Fin n := ⟨3, by omega⟩
  have hdet : ⟪cross3 (p a1 - p a0) (p a2 - p a0), p a3 - p a0⟫ ≠ 0 :=
    generic_det3_ne_zero hp
      (by intro h; have := congrArg Fin.val h; dsimp [a0, a1] at this; omega)
      (by intro h; have := congrArg Fin.val h; dsimp [a0, a2] at this; omega)
      (by intro h; have := congrArg Fin.val h; dsimp [a0, a3] at this; omega)
      (by intro h; have := congrArg Fin.val h; dsimp [a1, a2] at this; omega)
      (by intro h; have := congrArg Fin.val h; dsimp [a1, a3] at this; omega)
      (by intro h; have := congrArg Fin.val h; dsimp [a2, a3] at this; omega)
  let φ : infIsomSubspace p →ₗ[ℝ] (Fin 6 → ℝ) :=
    { toFun := fun dx i =>
        match i with
        | ⟨0, _⟩ => dx.1 (a0, 0)
        | ⟨1, _⟩ => dx.1 (a0, 1)
        | ⟨2, _⟩ => dx.1 (a0, 2)
        | ⟨3, _⟩ => ⟪ofCoords dx.1 a1 - ofCoords dx.1 a0, p a2 - p a0⟫
        | ⟨4, _⟩ => ⟪ofCoords dx.1 a1 - ofCoords dx.1 a0, p a3 - p a0⟫
        | ⟨5, _⟩ => ⟪ofCoords dx.1 a2 - ofCoords dx.1 a0, p a3 - p a0⟫
      map_add' := fun x y => by
        ext i; fin_cases i
        · rfl
        · rfl
        · rfl
        · dsimp only [Submodule.coe_add, Pi.add_apply]
          have : ofCoords (x.1 + y.1) a1 - ofCoords (x.1 + y.1) a0 =
              (ofCoords x.1 a1 - ofCoords x.1 a0) + (ofCoords y.1 a1 - ofCoords y.1 a0) := by
            ext j; simp [ofCoords]; ring
          change ⟪ofCoords (x.1 + y.1) a1 - ofCoords (x.1 + y.1) a0, p a2 - p a0⟫ = _
          rw [this, inner_add_left]
        · dsimp only [Submodule.coe_add, Pi.add_apply]
          have : ofCoords (x.1 + y.1) a1 - ofCoords (x.1 + y.1) a0 =
              (ofCoords x.1 a1 - ofCoords x.1 a0) + (ofCoords y.1 a1 - ofCoords y.1 a0) := by
            ext j; simp [ofCoords]; ring
          change ⟪ofCoords (x.1 + y.1) a1 - ofCoords (x.1 + y.1) a0, p a3 - p a0⟫ = _
          rw [this, inner_add_left]
        · dsimp only [Submodule.coe_add, Pi.add_apply]
          have : ofCoords (x.1 + y.1) a2 - ofCoords (x.1 + y.1) a0 =
              (ofCoords x.1 a2 - ofCoords x.1 a0) + (ofCoords y.1 a2 - ofCoords y.1 a0) := by
            ext j; simp [ofCoords]; ring
          change ⟪ofCoords (x.1 + y.1) a2 - ofCoords (x.1 + y.1) a0, p a3 - p a0⟫ = _
          rw [this, inner_add_left]
      map_smul' := fun c x => by
        ext i; fin_cases i
        · rfl
        · rfl
        · rfl
        · dsimp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Submodule.coe_smul]
          have : ofCoords (c • x.1) a1 - ofCoords (c • x.1) a0 = c • (ofCoords x.1 a1 - ofCoords x.1 a0) := by
            ext j; simp [ofCoords]; ring
          change ⟪ofCoords (c • x.1) a1 - ofCoords (c • x.1) a0, p a2 - p a0⟫ = _
          rw [this, inner_smul_left]; simp
        · dsimp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Submodule.coe_smul]
          have : ofCoords (c • x.1) a1 - ofCoords (c • x.1) a0 = c • (ofCoords x.1 a1 - ofCoords x.1 a0) := by
            ext j; simp [ofCoords]; ring
          change ⟪ofCoords (c • x.1) a1 - ofCoords (c • x.1) a0, p a3 - p a0⟫ = _
          rw [this, inner_smul_left]; simp
        · dsimp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Submodule.coe_smul]
          have : ofCoords (c • x.1) a2 - ofCoords (c • x.1) a0 = c • (ofCoords x.1 a2 - ofCoords x.1 a0) := by
            ext j; simp [ofCoords]; ring
          change ⟪ofCoords (c • x.1) a2 - ofCoords (c • x.1) a0, p a3 - p a0⟫ = _
          rw [this, inner_smul_left]; simp }
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro ⟨dx, hdx⟩ h0
    have h00 : dx (a0, 0) = 0 := congrFun h0 ⟨0, by decide⟩
    have h01 : dx (a0, 1) = 0 := congrFun h0 ⟨1, by decide⟩
    have h02 : dx (a0, 2) = 0 := congrFun h0 ⟨2, by decide⟩
    have ha0 : ofCoords dx a0 = 0 := by ext j; fin_cases j <;> simp [ofCoords, h00, h01, h02]
    have h12 : ⟪ofCoords dx a1, p a2 - p a0⟫ = 0 := by
      have := congrFun h0 ⟨3, by decide⟩; simpa [φ, ha0] using this
    have h13 : ⟪ofCoords dx a1, p a3 - p a0⟫ = 0 := by
      have := congrFun h0 ⟨4, by decide⟩; simpa [φ, ha0] using this
    have h23 : ⟪ofCoords dx a2, p a3 - p a0⟫ = 0 := by
      have := congrFun h0 ⟨5, by decide⟩; simpa [φ, ha0] using this
    have hdiag : ∀ u, ⟪ofCoords dx u, p u - p a0⟫ = 0 := fun u => by
      have := hdx u a0; simpa [ha0] using this
    have hskew : ∀ u v, ⟪ofCoords dx u, p v - p a0⟫ + ⟪ofCoords dx v, p u - p a0⟫ = 0 := fun u v => by
      have huv := hdx u v
      have hu := hdiag u
      have hv := hdiag v
      have hsub : p u - p v = (p u - p a0) - (p v - p a0) := by abel
      rw [hsub, inner_sub_left, inner_sub_right (ofCoords dx u), inner_sub_right (ofCoords dx v)] at huv
      linarith
    have ha1 : ofCoords dx a1 = 0 := eq_zero_of_inner_three hdet (hdiag a1) h12 h13
    have ha2 : ofCoords dx a2 = 0 :=
      eq_zero_of_inner_three hdet (by linarith [hskew a1 a2, h12]) (hdiag a2) h23
    have ha3 : ofCoords dx a3 = 0 :=
      eq_zero_of_inner_three hdet (by linarith [hskew a1 a3, h13]) (by linarith [hskew a2 a3, h23]) (hdiag a3)
    apply Subtype.ext
    ext ⟨u, j⟩
    have hu : ofCoords dx u = 0 := by
      refine eq_zero_of_inner_three hdet ?_ ?_ ?_
      · linarith [hskew u a1, show ⟪ofCoords dx a1, p u - p a0⟫ = 0 by simp [ha1]]
      · linarith [hskew u a2, show ⟪ofCoords dx a2, p u - p a0⟫ = 0 by simp [ha2]]
      · linarith [hskew u a3, show ⟪ofCoords dx a3, p u - p a0⟫ = 0 by simp [ha3]]
    exact congrFun (congrArg WithLp.ofLp hu) j
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  simpa using hle

-- =========================================================================
-- MODULE 2: Asimow-Roth Constant-Rank Flex Theorem
-- =========================================================================

def rigEntry {n : ℕ} (H : SimpleGraph (Fin n)) (p : Fin n → E3)
    (e : H.edgeFinset) (c : Fin n × Fin 3) : ℝ :=
  (if c.1 = e.1.out.1 then 1 else 0) * (p e.1.out.1 c.2 - p e.1.out.2 c.2) +
  (if c.1 = e.1.out.2 then 1 else 0) * (p e.1.out.2 c.2 - p e.1.out.1 c.2)

def rigMat {n : ℕ} (H : SimpleGraph (Fin n)) (p : Fin n → E3) :
    Matrix H.edgeFinset (Fin n × Fin 3) ℝ :=
  Matrix.of (rigEntry H p)

def rigMap {n : ℕ} (H : SimpleGraph (Fin n)) (p : Fin n → E3) :
    Coords n →ₗ[ℝ] (H.edgeFinset → ℝ) :=
  (rigMat H p).mulVecLin

lemma rigMap_apply {n : ℕ} (H : SimpleGraph (Fin n)) (p : Fin n → E3)
    (dx : Coords n) (e : H.edgeFinset) :
    rigMap H p dx e =
      ⟪ofCoords dx e.1.out.1 - ofCoords dx e.1.out.2, p e.1.out.1 - p e.1.out.2⟫ := by
  have hne : e.1.out.1 ≠ e.1.out.2 := by
    have hadj : H.Adj e.1.out.1 e.1.out.2 := by
      have he : s(e.1.out.1, e.1.out.2) = e.1 := e.1.out_eq
      have hmem : s(e.1.out.1, e.1.out.2) ∈ H.edgeFinset := by rw [he]; exact e.2
      exact (SimpleGraph.mem_edgeFinset.trans H.mem_edgeSet).mp hmem
    exact H.ne_of_adj hadj
  rw [rigMap, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [rigMat, Matrix.of_apply, rigEntry, Fintype.sum_prod_type_right, dotProduct, star_trivial,
    ofCoords, PiLp.sub_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  ring

lemma mem_ker_rigMap_iff {n : ℕ} (H : SimpleGraph (Fin n)) (p : Fin n → E3) (dx : Coords n) :
    dx ∈ LinearMap.ker (rigMap H p) ↔
      ∀ u v : Fin n, H.Adj u v → ⟪ofCoords dx u - ofCoords dx v, p u - p v⟫ = 0 := by
  rw [LinearMap.mem_ker, funext_iff]
  constructor
  · intro h u v huv
    let e : H.edgeFinset := ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr huv⟩
    have he := h e
    rw [rigMap_apply] at he
    have hout : s(e.1.out.1, e.1.out.2) = s(u, v) := e.1.out_eq
    rw [Sym2.eq_iff] at hout
    rcases hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simpa [h1, h2] using he
    · rw [h1, h2] at he
      have : ⟪ofCoords dx u - ofCoords dx v, p u - p v⟫ =
          ⟪ofCoords dx v - ofCoords dx u, p v - p u⟫ := by
        rw [← neg_sub (ofCoords dx v), ← neg_sub (p v), inner_neg_left, inner_neg_right, neg_neg]
      rw [this]; exact he
  · intro h e
    rw [rigMap_apply]
    have hadj : H.Adj e.1.out.1 e.1.out.2 := by
      have he : s(e.1.out.1, e.1.out.2) = e.1 := e.1.out_eq
      exact (SimpleGraph.mem_edgeFinset.trans H.mem_edgeSet).mp (by rw [he]; exact e.2)
    exact h e.1.out.1 e.1.out.2 hadj

-- Any matrix of rank r has an r x r submatrix with nonzero determinant
lemma exists_submatrix_det_ne_zero {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι κ ℝ) :
    ∃ (r : ℕ) (rows : Fin r ↪ ι) (cols : Fin r ↪ κ),
      r = Module.finrank ℝ (LinearMap.range A.mulVecLin) ∧
      (A.submatrix rows cols).det ≠ 0 := by
  set r := Module.finrank ℝ (LinearMap.range A.mulVecLin)
  -- Pick r linearly independent columns of A
  have hspan_cols : Submodule.span ℝ (Set.range (fun j : κ => fun i : ι => A i j)) =
      LinearMap.range A.mulVecLin := by
    ext v; simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
    constructor
    · intro hv
      refine Submodule.span_induction (fun y hy => ?_) ⟨0, by simp⟩
        (fun x y _ _ ⟨cx, hx⟩ ⟨cy, hy⟩ => ⟨cx + cy, by rw [Matrix.mulVec_add, hx, hy]⟩)
        (fun c x _ ⟨cx, hx⟩ => ⟨c • cx, by rw [Matrix.mulVec_smul, hx]⟩) hv
      obtain ⟨j, rfl⟩ := hy
      exact ⟨Pi.single j 1, by ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]⟩
    · rintro ⟨x, rfl⟩
      have : A.mulVec x = ∑ j : κ, x j • (fun i => A i j) := by
        ext i; simp [Matrix.mulVec, dotProduct, mul_comm]
      rw [this]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨sC, hsC_sub, hsC_span, hsC_li⟩ :=
    exists_linearIndependent ℝ (Set.range (fun j : κ => fun i : ι => A i j))
  have hsC_fin : sC.Finite := (Set.finite_range _).subset hsC_sub
  let tC : Finset (ι → ℝ) := hsC_fin.toFinset
  have htC_card : tC.card = r := by
    have h1 : Module.finrank ℝ (Submodule.span ℝ (sC : Set (ι → ℝ))) = r := by
      rw [hsC_span, hspan_cols]
    let _ : Fintype sC := hsC_fin.fintype
    rw [← Subtype.range_val (s := sC), finrank_span_eq_card hsC_li] at h1
    simpa [tC] using h1
  have hcol_pick : ∀ v : tC, ∃ j : κ, (fun i => A i j) = v.1 := fun v =>
    hsC_sub (hsC_fin.mem_toFinset.mp v.2)
  choose fC hfC using hcol_pick
  let eC : Fin r ≃ tC := (Fintype.equivFinOfCardEq (by simp [htC_card])).symm
  have hfC_inj : Function.Injective (fun k : Fin r => fC (eC k)) := fun a b hab => by
    dsimp only at hab
    apply eC.injective; apply Subtype.ext
    rw [← hfC (eC a), ← hfC (eC b), hab]
  let cols : Fin r ↪ κ := ⟨fun k => fC (eC k), hfC_inj⟩
  -- The columns of A_sub : Matrix ι (Fin r) ℝ are linearly independent, so its row-rank = r
  let B : Matrix ι (Fin r) ℝ := A.submatrix id cols
  have hB_ker : LinearMap.ker B.mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
    have hcomb : ∑ k : Fin r, x k • (eC k).1 = 0 := by
      ext i
      have hi := congrFun hx i
      simp only [Matrix.mulVec, dotProduct, B, Matrix.submatrix_apply, id_eq, cols,
        Function.Embedding.coeFn_mk, Pi.zero_apply] at hi
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← hi]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hfk : A i (fC (eC k)) = (eC k).1 i := congrFun (hfC (eC k)) i
      rw [← hfk]; ring
    have hli_fin : LinearIndependent ℝ (fun k : Fin r => (eC k).1) :=
      hsC_li.comp (fun k => ⟨(eC k).1, hsC_fin.mem_toFinset.mp (eC k).2⟩)
        (fun a b hab => by
          dsimp only at hab
          exact eC.injective (Subtype.ext (congrArg (Subtype.val : sC → _) hab)))
    exact funext fun k => Fintype.linearIndependent_iff.mp hli_fin x hcomb k
  have hB_rank : Module.finrank ℝ (LinearMap.range Bᵀ.mulVecLin) = r := by
    have h1 := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    rw [hB_ker, finrank_bot, add_zero, Module.finrank_fin_fun] at h1
    have h2 : Module.finrank ℝ (LinearMap.range Bᵀ.mulVecLin) = Module.finrank ℝ (LinearMap.range B.mulVecLin) := by
      simpa [Matrix.rank] using Matrix.rank_transpose B
    omega
  -- Pick r linearly independent rows of B (columns of Bᵀ)
  have hspan_rows : Submodule.span ℝ (Set.range (fun i : ι => fun k : Fin r => B i k)) =
      LinearMap.range Bᵀ.mulVecLin := by
    ext v; simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
    constructor
    · intro hv
      refine Submodule.span_induction (fun y hy => ?_) ⟨0, by simp⟩
        (fun x y _ _ ⟨cx, hx⟩ ⟨cy, hy⟩ => ⟨cx + cy, by rw [Matrix.mulVec_add, hx, hy]⟩)
        (fun c x _ ⟨cx, hx⟩ => ⟨c • cx, by rw [Matrix.mulVec_smul, hx]⟩) hv
      obtain ⟨i, rfl⟩ := hy
      exact ⟨Pi.single i 1, by ext k; simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.single_apply]⟩
    · rintro ⟨x, rfl⟩
      have : Bᵀ.mulVec x = ∑ i : ι, x i • (fun k => B i k) := by
        ext k; simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]
      rw [this]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨sR, hsR_sub, hsR_span, hsR_li⟩ :=
    exists_linearIndependent ℝ (Set.range (fun i : ι => fun k : Fin r => B i k))
  have hsR_fin : sR.Finite := (Set.finite_range _).subset hsR_sub
  let tR : Finset (Fin r → ℝ) := hsR_fin.toFinset
  have htR_card : tR.card = r := by
    have h1 : Module.finrank ℝ (Submodule.span ℝ (sR : Set (Fin r → ℝ))) = r := by
      rw [hsR_span, hspan_rows, hB_rank]
    let _ : Fintype sR := hsR_fin.fintype
    rw [← Subtype.range_val (s := sR), finrank_span_eq_card hsR_li] at h1
    simpa [tR] using h1
  have hrow_pick : ∀ v : tR, ∃ i : ι, (fun k => B i k) = v.1 := fun v =>
    hsR_sub (hsR_fin.mem_toFinset.mp v.2)
  choose fR hfR using hrow_pick
  let eR : Fin r ≃ tR := (Fintype.equivFinOfCardEq (by simp [htR_card])).symm
  have hfR_inj : Function.Injective (fun k : Fin r => fR (eR k)) := fun a b hab => by
    dsimp only at hab
    apply eR.injective; apply Subtype.ext
    rw [← hfR (eR a), ← hfR (eR b), hab]
  let rows : Fin r ↪ ι := ⟨fun k => fR (eR k), hfR_inj⟩
  refine ⟨r, rows, cols, rfl, ?_⟩
  have hrows_li : LinearIndependent ℝ (fun a : Fin r => (A.submatrix rows cols) a) := by
    have hli_fin : LinearIndependent ℝ (fun a : Fin r => (eR a).1) :=
      hsR_li.comp (fun a => ⟨(eR a).1, hsR_fin.mem_toFinset.mp (eR a).2⟩)
        (fun a b hab => by
          dsimp only at hab
          exact eR.injective (Subtype.ext (congrArg (Subtype.val : sR → _) hab)))
    convert hli_fin using 1
    ext a b
    have := congrFun (hfR (eR a)) b
    simpa [B, rows, cols] using this
  exact (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp hrows_li) |>.ne_zero

lemma max_rigRank_achieved_at_generic {n : ℕ} (H : SimpleGraph (Fin n)) :
    ∃ (r : ℕ) (rows : Fin r ↪ H.edgeFinset) (cols : Fin r ↪ Fin n × Fin 3),
      (∀ q : Fin n → E3, Module.finrank ℝ (LinearMap.range (rigMap H q)) ≤ r) ∧
      (∀ p : Fin n → E3, IsGeneric p → ((rigMat H p).submatrix rows cols).det ≠ 0) := by
  let S : Set ℕ := Set.range fun q : Fin n → E3 => Module.finrank ℝ (LinearMap.range (rigMap H q))
  have hS_ne : S.Nonempty := ⟨_, 0, rfl⟩
  have hS_bdd : BddAbove S := ⟨n * 3, by
    rintro _ ⟨q, rfl⟩
    have h1 := LinearMap.finrank_range_add_finrank_ker (rigMap H q)
    have h2 : Module.finrank ℝ (Coords n) = n * 3 := by
      rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    dsimp only
    omega⟩
  have hS_max : sSup S ∈ S := Nat.sSup_mem hS_ne hS_bdd
  obtain ⟨q₀, hq₀⟩ := hS_max
  obtain ⟨r, rows, cols, hr, hdet0⟩ := exists_submatrix_det_ne_zero (rigMat H q₀)
  have hr_eq : r = sSup S := hr.trans hq₀
  refine ⟨r, rows, cols, fun q => ?_, fun p hp => ?_⟩
  · rw [hr_eq]; exact le_csSup hS_bdd ⟨q, rfl⟩
  · -- Express submatrix det as MvPolynomial over ℚ
    let Mpoly : Matrix (Fin r) (Fin r) (MvPolynomial (Fin n × Fin 3) ℚ) :=
      Matrix.of fun a b =>
        (if (cols b).1 = (rows a).1.out.1 then 1 else 0) *
          (MvPolynomial.X ((rows a).1.out.1, (cols b).2) - MvPolynomial.X ((rows a).1.out.2, (cols b).2)) +
        (if (cols b).1 = (rows a).1.out.2 then 1 else 0) *
          (MvPolynomial.X ((rows a).1.out.2, (cols b).2) - MvPolynomial.X ((rows a).1.out.1, (cols b).2))
    have haeval_det : ∀ q : Fin n → E3,
        MvPolynomial.aeval (toCoords q) Mpoly.det = ((rigMat H q).submatrix rows cols).det := fun q => by
      change (MvPolynomial.aeval (toCoords q)).toRingHom Mpoly.det = _
      rw [RingHom.map_det]
      congr 1; ext a b
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Mpoly, Matrix.of_apply,
        Matrix.submatrix_apply, rigMat, rigEntry, toCoords, map_add, map_mul, map_sub,
        MvPolynomial.aeval_X, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
      split_ifs <;> simp
    have hP_ne : Mpoly.det ≠ 0 := by
      intro h0
      have := haeval_det q₀
      rw [h0, map_zero] at this
      exact hdet0 this.symm
    rw [← haeval_det p]
    have hinj := algebraicIndependent_iff_injective_aeval.mp hp
    intro hzero
    exact hP_ne (hinj (hzero.trans (map_zero _).symm))

-- Derivative of squared edge distance on Coords n
lemma hasStrictFDerivAt_sq_dist {n : ℕ} (u v : Fin n) (x : Coords n) :
    HasStrictFDerivAt
      (fun y : Coords n => ∑ j : Fin 3, (y (u, j) - y (v, j)) ^ 2)
      ((2 : ℝ) • LinearMap.toContinuousLinearMap
        ({ toFun := fun dy : Coords n => ∑ j : Fin 3, (x (u, j) - x (v, j)) * (dy (u, j) - dy (v, j))
           map_add' := fun a b => by
             rw [← Finset.sum_add_distrib]
             refine Finset.sum_congr rfl fun j _ => by simp only [Pi.add_apply]; ring
           map_smul' := fun c a => by
             simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
             refine Finset.sum_congr rfl fun j _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring } : Coords n →ₗ[ℝ] ℝ)) x := by
  have hterm : ∀ j : Fin 3, HasStrictFDerivAt (fun y : Coords n => (y (u, j) - y (v, j)) ^ 2)
      ((2 * (x (u, j) - x (v, j))) •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n × Fin 3 => ℝ) (u, j) -
         ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n × Fin 3 => ℝ) (v, j))) x := fun j => by
    have h1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n × Fin 3 => ℝ) (u, j)).hasStrictFDerivAt (x := x)
    have h2 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n × Fin 3 => ℝ) (v, j)).hasStrictFDerivAt (x := x)
    have hsub := h1.sub h2
    have hmul := hsub.mul hsub
    have heq : (fun y : Coords n => (y (u, j) - y (v, j)) ^ 2) = fun y => (y (u, j) - y (v, j)) * (y (u, j) - y (v, j)) :=
      funext fun y => sq _
    rw [heq]
    have hder : (2 * (x (u, j) - x (v, j))) •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n × Fin 3 => ℝ) (u, j) -
         ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n × Fin 3 => ℝ) (v, j)) =
        (x (u, j) - x (v, j)) •
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n × Fin 3 => ℝ) (u, j) -
           ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n × Fin 3 => ℝ) (v, j)) +
        (x (u, j) - x (v, j)) •
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n × Fin 3 => ℝ) (u, j) -
           ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n × Fin 3 => ℝ) (v, j)) := by
      ext dy
      simp only [ContinuousLinearMap.coe_smul', ContinuousLinearMap.coe_add',
        ContinuousLinearMap.coe_sub', ContinuousLinearMap.proj_apply,
        Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
      ring
    rw [hder]
    exact hmul
  have hsum := HasStrictFDerivAt.fun_sum (u := Finset.univ) fun j _ => hterm j
  have hder_sum : (2 : ℝ) • LinearMap.toContinuousLinearMap
        ({ toFun := fun dy : Coords n => ∑ j : Fin 3, (x (u, j) - x (v, j)) * (dy (u, j) - dy (v, j))
           map_add' := fun a b => by
             rw [← Finset.sum_add_distrib]
             refine Finset.sum_congr rfl fun j _ => by simp only [Pi.add_apply]; ring
           map_smul' := fun c a => by
             simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
             refine Finset.sum_congr rfl fun j _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring } : Coords n →ₗ[ℝ] ℝ) =
      ∑ j : Fin 3, (2 * (x (u, j) - x (v, j))) •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n × Fin 3 => ℝ) (u, j) -
         ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n × Fin 3 => ℝ) (v, j)) := by
    ext dy
    simp only [ContinuousLinearMap.coe_smul', LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.coe_sum', Finset.sum_apply,
      ContinuousLinearMap.coe_sub', ContinuousLinearMap.proj_apply, Pi.smul_apply,
      Pi.sub_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hder_sum]
  exact hsum

lemma dist_sq_ofCoords {n : ℕ} (x : Coords n) (u v : Fin n) :
    dist (ofCoords x u) (ofCoords x v) ^ 2 = ∑ j : Fin 3, (x (u, j) - x (v, j)) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ => by
    simp only [PiLp.sub_apply, ofCoords, Real.norm_eq_abs, sq_abs]

-- Asimow-Roth: global rigidity implies infinitesimal rigidity at every generic realization
theorem finrank_ker_le_six_of_globallyRigid {n : ℕ} (hn : 5 ≤ n) {H : SimpleGraph (Fin n)}
    (hGR : IsGloballyRigid H) {p : Fin n → E3} (hp : IsGeneric p) :
    Module.finrank ℝ (LinearMap.ker (rigMap H p)) ≤ 6 := by
  obtain ⟨r, rows, cols, hrmax, hdet_gen⟩ := max_rigRank_achieved_at_generic H
  have hdet_p : ((rigMat H p).submatrix rows cols).det ≠ 0 := hdet_gen p hp
  have hrank_p : Module.finrank ℝ (LinearMap.range (rigMap H p)) = r := by
    refine le_antisymm (hrmax p) ?_
    -- Columns indexed by cols in rigMat H p are linearly independent
    have hli : LinearIndependent ℝ (fun b : Fin r => fun e : H.edgeFinset => rigMat H p e (cols b)) := by
      have hli_sub := Matrix.linearIndependent_cols_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet_p))
      rw [Fintype.linearIndependent_iff] at hli_sub ⊢
      intro c hc
      exact hli_sub c (funext fun a => by simpa [Matrix.submatrix_apply] using congrFun hc (rows a))
    have hsub : Submodule.span ℝ (Set.range (fun b : Fin r => fun e : H.edgeFinset => rigMat H p e (cols b))) ≤
        LinearMap.range (rigMap H p) := by
      rw [Submodule.span_le]
      rintro _ ⟨b, rfl⟩
      exact ⟨Pi.single (cols b) 1, by ext e; simp [rigMap, Matrix.mulVec, dotProduct, Pi.single_apply]⟩
    have hcard_r : Module.finrank ℝ (Submodule.span ℝ (Set.range (fun b : Fin r => fun e : H.edgeFinset => rigMat H p e (cols b)))) = r := by
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    calc r = Module.finrank ℝ (Submodule.span ℝ (Set.range (fun b : Fin r => fun e => rigMat H p e (cols b)))) :=
          hcard_r.symm
      _ ≤ Module.finrank ℝ (LinearMap.range (rigMap H p)) := Submodule.finrank_mono hsub
  have hrn := LinearMap.finrank_range_add_finrank_ker (rigMap H p)
  have hdim : Module.finrank ℝ (Coords n) = 3 * n := by
    rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; ring
  rw [hrank_p, hdim] at hrn
  by_contra hgt
  push Not at hgt
  -- So r < 3*n - 6, i.e., 7 ≤ 3*n - r
  let C0 : Finset (Fin n × Fin 3) := Finset.univ.image cols
  let C1 := { c : Fin n × Fin 3 // c ∉ C0 }
  have hC0_card : C0.card = r := by rw [Finset.card_image_of_injective _ cols.injective]; simp
  have hC1_card : Fintype.card C1 = 3 * n - r := by
    have h1 : Fintype.card C1 = Fintype.card (Fin n × Fin 3) - Fintype.card { c : Fin n × Fin 3 // c ∈ C0 } :=
      Fintype.card_subtype_compl (fun c : Fin n × Fin 3 => c ∈ C0)
    rw [h1, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe, hC0_card]
    omega
  -- Define F : Coords n → (Fin r → ℝ) × (C1 → ℝ)
  let fE0 : Coords n → (Fin r → ℝ) := fun x a =>
    ∑ j : Fin 3, (x ((rows a).1.out.1, j) - x ((rows a).1.out.2, j)) ^ 2
  let fC1 : Coords n → (C1 → ℝ) := fun x c => x c.1
  let F : Coords n → (Fin r → ℝ) × (C1 → ℝ) := fun x => (fE0 x, fC1 x)
  let dFE0 (x : Coords n) : Coords n →L[ℝ] (Fin r → ℝ) :=
    ContinuousLinearMap.pi fun a =>
      (2 : ℝ) • LinearMap.toContinuousLinearMap
        { toFun := fun dy => ∑ j : Fin 3, (x ((rows a).1.out.1, j) - x ((rows a).1.out.2, j)) *
            (dy ((rows a).1.out.1, j) - dy ((rows a).1.out.2, j))
          map_add' := fun u v => by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => by simp only [Pi.add_apply]; ring
          map_smul' := fun c u => by
            simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring }
  let dFC1 : Coords n →L[ℝ] (C1 → ℝ) :=
    ContinuousLinearMap.pi fun c => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n × Fin 3 => ℝ) c.1
  let dF (x : Coords n) : Coords n →L[ℝ] (Fin r → ℝ) × (C1 → ℝ) := (dFE0 x).prod dFC1
  have hF_deriv : ∀ x, HasStrictFDerivAt F (dF x) x := fun x =>
    (hasStrictFDerivAt_pi.mpr fun a => hasStrictFDerivAt_sq_dist (rows a).1.out.1 (rows a).1.out.2 x).prodMk
      (hasStrictFDerivAt_pi.mpr fun c =>
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n × Fin 3 => ℝ) c.1).hasStrictFDerivAt)
  -- dF (toCoords p) is injective (hence a ContinuousLinearEquiv by equal finranks!)
  have hdFp_inj : Function.Injective (dF (toCoords p)) := by
    rw [injective_iff_map_eq_zero]
    intro dy h0
    have h0_1 : dFE0 (toCoords p) dy = 0 := congrArg Prod.fst h0
    have h0_2 : dFC1 dy = 0 := congrArg Prod.snd h0
    have hdy_C1 : ∀ c : Fin n × Fin 3, c ∉ C0 → dy c = 0 := fun c hc => congrFun h0_2 ⟨c, hc⟩
    have hsub_mul : ((rigMat H p).submatrix rows cols).mulVec (fun b => dy (cols b)) = 0 := by
      ext a
      have ha : (dFE0 (toCoords p) dy) a = 0 := congrFun h0_1 a
      have hrig_eq : ∑ b : Fin r, ((rigMat H p).submatrix rows cols) a b * dy (cols b) =
          rigMap H p dy (rows a) := by
        rw [rigMap, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
        have hsum_C0 : ∑ c : Fin n × Fin 3, rigMat H p (rows a) c * dy c =
            ∑ c ∈ C0, rigMat H p (rows a) c * dy c := by
          symm; refine Finset.sum_subset (Finset.subset_univ C0) fun c _ hc => ?_
          rw [hdy_C1 c hc, mul_zero]
        rw [hsum_C0, Finset.sum_image (fun x _ y _ h => cols.injective h)]
        rfl
      rw [Matrix.mulVec, dotProduct, hrig_eq, rigMap_apply]
      have ha' : 2 * ⟪ofCoords dy (rows a).1.out.1 - ofCoords dy (rows a).1.out.2,
          p (rows a).1.out.1 - p (rows a).1.out.2⟫ = 0 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simpa [dFE0, dotProduct, toCoords, ofCoords] using ha
      simp only [Pi.zero_apply]
      linarith
    have hdy_C0 : ∀ b : Fin r, dy (cols b) = 0 := by
      have hinv := Matrix.mulVec_injective_of_isUnit
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet_p))
      have := hinv (hsub_mul.trans (Matrix.mulVec_zero _).symm)
      exact fun b => congrFun this b
    ext c
    by_cases hc : c ∈ C0
    · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hc; exact hdy_C0 b
    · exact hdy_C1 c hc
  have hdim_eq : Module.finrank ℝ (Coords n) = Module.finrank ℝ ((Fin r → ℝ) × (C1 → ℝ)) := by
    rw [hdim, Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_pi, hC1_card]
    omega
  have hdFp_bij : Function.Bijective (dF (toCoords p)).toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp hdFp_inj |> fun hsurj => ⟨hdFp_inj, hsurj⟩
  let eDF : Coords n ≃L[ℝ] (Fin r → ℝ) × (C1 → ℝ) :=
    (LinearEquiv.ofBijective (dF (toCoords p)).toLinearMap hdFp_bij).toContinuousLinearEquiv
  have hFp_strict : HasStrictFDerivAt F (eDF : Coords n →L[ℝ] (Fin r → ℝ) × (C1 → ℝ)) (toCoords p) :=
    hF_deriv (toCoords p)
  let loc := hFp_strict.toOpenPartialHomeomorph F
  -- Open neighborhood of toCoords p where det ((rigMat H (ofCoords x)).submatrix rows cols) ≠ 0
  let detFn : Coords n → ℝ := fun x => ((rigMat H (ofCoords x)).submatrix rows cols).det
  have hdet_cont : Continuous detFn := by
    unfold detFn
    apply Continuous.matrix_det
    refine continuous_pi fun a => continuous_pi fun b => ?_
    simp only [Matrix.submatrix_apply, rigMat, Matrix.of_apply, rigEntry, ofCoords]
    fun_prop
  let U : Set (Coords n) := loc.source ∩ detFn ⁻¹' {0}ᶜ
  have hU_open : IsOpen U := loc.open_source.inter (isOpen_ne.preimage hdet_cont)
  have hp_U : toCoords p ∈ U := ⟨hFp_strict.mem_toOpenPartialHomeomorph_source, by simpa [detFn] using hdet_p⟩
  have hFp_mem : F (toCoords p) ∈ loc.target ∩ loc.symm ⁻¹' U :=
    ⟨hFp_strict.image_mem_toOpenPartialHomeomorph_target, by
      show loc.symm (F (toCoords p)) ∈ U
      have hli : loc.symm (F (toCoords p)) = toCoords p := loc.left_inv hp_U.1
      rw [hli]; exact hp_U⟩
  have hV_open : IsOpen (loc.target ∩ loc.symm ⁻¹' U) :=
    loc.continuousOn_symm.isOpen_inter_preimage loc.open_target hU_open
  -- Pick δ > 0 so ball (fC1 (toCoords p)) δ maps into loc.target ∩ loc.symm ⁻¹' U under z ↦ (fE0 (toCoords p), z)
  let sliceMap : (C1 → ℝ) → (Fin r → ℝ) × (C1 → ℝ) := fun z => (fE0 (toCoords p), z)
  have hslice_open : IsOpen (sliceMap ⁻¹' (loc.target ∩ loc.symm ⁻¹' U)) :=
    hV_open.preimage (continuous_const.prodMk continuous_id)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hslice_open (fC1 (toCoords p)) hFp_mem
  let B : Set (C1 → ℝ) := Metric.ball (fC1 (toCoords p)) δ
  let qMap : (C1 → ℝ) → Coords n := fun z => loc.symm (sliceMap z)
  have hqMap_mem_U : ∀ z ∈ B, qMap z ∈ U := fun z hz => (hδ_sub hz).2
  have hqMap_target : ∀ z ∈ B, sliceMap z ∈ loc.target := fun z hz => (hδ_sub hz).1
  have hqMap_F : ∀ z ∈ B, F (qMap z) = sliceMap z := fun z hz => loc.right_inv (hqMap_target z hz)
  have hqMap_0 : qMap (fC1 (toCoords p)) = toCoords p := loc.left_inv hp_U.1
  -- Differentiability of qMap on B
  have hqMap_diff : ∀ z ∈ B, DifferentiableAt ℝ qMap z := fun z hz => by
    have hqz_U := hqMap_mem_U z hz
    have hdet_qz : ((rigMat H (ofCoords (qMap z))).submatrix rows cols).det ≠ 0 := hqz_U.2
    have hdFqz_inj : Function.Injective (dF (qMap z)) := by
      rw [injective_iff_map_eq_zero]
      intro dy h0
      have h0_1 : dFE0 (qMap z) dy = 0 := congrArg Prod.fst h0
      have h0_2 : dFC1 dy = 0 := congrArg Prod.snd h0
      have hdy_C1 : ∀ c : Fin n × Fin 3, c ∉ C0 → dy c = 0 := fun c hc => congrFun h0_2 ⟨c, hc⟩
      have hsub_mul : ((rigMat H (ofCoords (qMap z))).submatrix rows cols).mulVec (fun b => dy (cols b)) = 0 := by
        ext a
        have ha : (dFE0 (qMap z) dy) a = 0 := congrFun h0_1 a
        have hrig_eq : ∑ b : Fin r, ((rigMat H (ofCoords (qMap z))).submatrix rows cols) a b * dy (cols b) =
            rigMap H (ofCoords (qMap z)) dy (rows a) := by
          rw [rigMap, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
          have hsum_C0 : ∑ c : Fin n × Fin 3, rigMat H (ofCoords (qMap z)) (rows a) c * dy c =
              ∑ c ∈ C0, rigMat H (ofCoords (qMap z)) (rows a) c * dy c := by
            symm; refine Finset.sum_subset (Finset.subset_univ C0) fun c _ hc => ?_
            rw [hdy_C1 c hc, mul_zero]
          rw [hsum_C0, Finset.sum_image (fun x _ y _ h => cols.injective h)]
          rfl
        rw [Matrix.mulVec, dotProduct, hrig_eq, rigMap_apply]
        have ha' : 2 * ⟪ofCoords dy (rows a).1.out.1 - ofCoords dy (rows a).1.out.2,
            ofCoords (qMap z) (rows a).1.out.1 - ofCoords (qMap z) (rows a).1.out.2⟫ = 0 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          simpa [dFE0, dotProduct, ofCoords] using ha
        simp only [Pi.zero_apply]
        linarith
      have hdy_C0 : ∀ b : Fin r, dy (cols b) = 0 := by
        have hinv := Matrix.mulVec_injective_of_isUnit
          ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet_qz))
        exact fun b => congrFun (hinv (hsub_mul.trans (Matrix.mulVec_zero _).symm)) b
      ext c
      by_cases hc : c ∈ C0
      · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hc; exact hdy_C0 b
      · exact hdy_C1 c hc
    have hdFqz_bij : Function.Bijective (dF (qMap z)).toLinearMap :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp hdFqz_inj |> fun hs => ⟨hdFqz_inj, hs⟩
    let eQz : Coords n ≃L[ℝ] (Fin r → ℝ) × (C1 → ℝ) :=
      (LinearEquiv.ofBijective (dF (qMap z)).toLinearMap hdFqz_bij).toContinuousLinearEquiv
    have hinv_d : HasStrictFDerivAt loc.symm (eQz.symm : (Fin r → ℝ) × (C1 → ℝ) →L[ℝ] Coords n) (sliceMap z) :=
      loc.hasStrictFDerivAt_symm (hqMap_target z hz) (hF_deriv (qMap z))
    have hslice_d : DifferentiableAt ℝ sliceMap z := (differentiableAt_const _).prodMk differentiableAt_id
    exact hinv_d.differentiableAt.comp z hslice_d
  -- On B, every H-edge squared length is constant!
  have hH_const : ∀ u v : Fin n, H.Adj u v → ∀ z ∈ B,
      dist (ofCoords (qMap z) u) (ofCoords (qMap z) v) = dist (p u) (p v) := fun u v huv z hz => by
    let h_uv : (C1 → ℝ) → ℝ := fun w => ∑ j : Fin 3, (qMap w (u, j) - qMap w (v, j)) ^ 2
    have hh_diff : DifferentiableOn ℝ h_uv B := fun w hw =>
      ((hasStrictFDerivAt_sq_dist u v (qMap w)).differentiableAt.comp w (hqMap_diff w hw)).differentiableWithinAt
    have hh_zero : ∀ w ∈ B, fderivWithin ℝ h_uv B w = 0 := fun w hw => by
      rw [fderivWithin_of_isOpen Metric.isOpen_ball hw]
      ext ζ
      have hfd : HasFDerivAt h_uv
          (((2 : ℝ) • LinearMap.toContinuousLinearMap
            { toFun := fun dy => ∑ j : Fin 3, (qMap w (u, j) - qMap w (v, j)) * (dy (u, j) - dy (v, j))
              map_add' := fun a b => by
                simp only [Pi.add_apply, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
              map_smul' := fun c a => by
                simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => by ring }).comp (fderiv ℝ qMap w)) w :=
        (hasStrictFDerivAt_sq_dist u v (qMap w)).hasFDerivAt.comp w (hqMap_diff w hw).hasFDerivAt
      rw [hfd.fderiv]
      set dy := fderiv ℝ qMap w ζ
      -- dy ∈ ker (rigMap H (ofCoords (qMap w))) because fE0 ∘ qMap is constant on B and rank ≤ r
      have hdy_E0 : ∀ a : Fin r, rigMap H (ofCoords (qMap w)) dy (rows a) = 0 := fun a => by
        have hconst_a : ∀ᶠ w' in 𝓝 w, fE0 (qMap w') a = fE0 (toCoords p) a :=
          Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hw) fun w' hw' =>
            congrFun (congrArg Prod.fst (hqMap_F w' hw')) a
        have hd0 : fderiv ℝ (fun w' => fE0 (qMap w') a) w = 0 :=
          (HasFDerivAt.congr_of_eventuallyEq (hasFDerivAt_const _ w) hconst_a).fderiv
        have hcomp_d : HasFDerivAt (fun w' => fE0 (qMap w') a)
            (((2 : ℝ) • LinearMap.toContinuousLinearMap
              { toFun := fun d => ∑ j : Fin 3, (qMap w ((rows a).1.out.1, j) - qMap w ((rows a).1.out.2, j)) *
                  (d ((rows a).1.out.1, j) - d ((rows a).1.out.2, j))
                map_add' := fun a' b' => by
                  simp only [Pi.add_apply, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
                map_smul' := fun c a' => by
                  simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun j _ => by ring }).comp (fderiv ℝ qMap w)) w :=
          (hasStrictFDerivAt_sq_dist (rows a).1.out.1 (rows a).1.out.2 (qMap w)).hasFDerivAt.comp w (hqMap_diff w hw).hasFDerivAt
        have hval := congrArg (fun L : (C1 → ℝ) →L[ℝ] ℝ => L ζ) (hcomp_d.fderiv.symm.trans hd0)
        rw [rigMap_apply, EuclideanSpace.inner_eq_star_dotProduct]
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
          LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          ContinuousLinearMap.zero_apply, smul_eq_mul] at hval
        simpa [dotProduct, ofCoords, dy] using (mul_eq_zero.mp hval).resolve_left (by norm_num)
      -- Compare ker (proj_E0 ∘ rigMap) and ker (rigMap) at qMap w via rank ≤ r
      let projE0 : (H.edgeFinset → ℝ) →ₗ[ℝ] (Fin r → ℝ) :=
        { toFun := fun v a => v (rows a)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      let Rw := rigMap H (ofCoords (qMap w))
      have hker_le : LinearMap.ker Rw ≤ LinearMap.ker (projE0.comp Rw) := fun v hv => by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mem_ker.mp hv, map_zero]
      have hdet_w : ((rigMat H (ofCoords (qMap w))).submatrix rows cols).det ≠ 0 := (hqMap_mem_U w hw).2
      have hsurj : Function.Surjective (projE0.comp Rw) := by
        intro y
        let Mw := (rigMat H (ofCoords (qMap w))).submatrix rows cols
        let x : Fin r → ℝ := Mw⁻¹.mulVec y
        have hx : Mw.mulVec x = y := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet_w), Matrix.one_mulVec]
        let dx : Coords n := fun c => if hc : c ∈ C0 then x (Classical.choose (Finset.mem_image.mp hc)) else 0
        refine ⟨dx, funext fun a => ?_⟩
        rw [LinearMap.comp_apply]
        change rigMap H (ofCoords (qMap w)) dx (rows a) = y a
        rw [rigMap, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
        have hsum_C0 : ∑ c : Fin n × Fin 3, rigMat H (ofCoords (qMap w)) (rows a) c * dx c =
            ∑ c ∈ C0, rigMat H (ofCoords (qMap w)) (rows a) c * dx c := by
          symm; refine Finset.sum_subset (Finset.subset_univ C0) fun c _ hc => by simp [dx, hc]
        rw [hsum_C0, Finset.sum_image (fun i _ j _ h => cols.injective h)]
        have hx' : ∑ b : Fin r, rigMat H (ofCoords (qMap w)) (rows a) (cols b) * x b = y a := by
          simpa [Mw, Matrix.mulVec, dotProduct, Matrix.submatrix_apply] using congrFun hx a
        rw [← hx']
        refine Finset.sum_congr rfl fun b _ => ?_
        have hmem : cols b ∈ C0 := Finset.mem_image_of_mem cols (Finset.mem_univ b)
        have hch : Classical.choose (Finset.mem_image.mp hmem) = b :=
          cols.injective (Classical.choose_spec (Finset.mem_image.mp hmem)).2
        simp [dx, hmem, hch]
      have hker_eq : LinearMap.ker Rw = LinearMap.ker (projE0.comp Rw) := by
        refine Submodule.eq_of_le_of_finrank_eq hker_le (le_antisymm (Submodule.finrank_mono hker_le) ?_)
        have h1 := LinearMap.finrank_range_add_finrank_ker Rw
        have h2 := LinearMap.finrank_range_add_finrank_ker (projE0.comp Rw)
        have hr1 : Module.finrank ℝ (LinearMap.range Rw) ≤ r := hrmax (ofCoords (qMap w))
        have hr2 : Module.finrank ℝ (LinearMap.range (projE0.comp Rw)) = r := by
          rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun]
        omega
      have hdy_ker : dy ∈ LinearMap.ker Rw := by
        rw [hker_eq, LinearMap.mem_ker]; exact funext hdy_E0
      have huv_zero := (mem_ker_rigMap_iff H (ofCoords (qMap w)) dy).mp hdy_ker u v huv
      rw [EuclideanSpace.inner_eq_star_dotProduct] at huv_zero
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply,
        LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        ContinuousLinearMap.zero_apply, smul_eq_mul]
      have hsum_zero : ∑ j : Fin 3, (qMap w (u, j) - qMap w (v, j)) * (dy (u, j) - dy (v, j)) = 0 := by
        rw [← huv_zero]
        simp only [dotProduct, star_trivial, PiLp.sub_apply, ofCoords]
      rw [hsum_zero, mul_zero]
    have hconst := (convex_ball (fC1 (toCoords p)) δ).is_const_of_fderivWithin_eq_zero hh_diff hh_zero
      hz (Metric.mem_ball_self hδ_pos)
    have hsq : dist (ofCoords (qMap z) u) (ofCoords (qMap z) v) ^ 2 = dist (p u) (p v) ^ 2 := by
      have hp_sq : dist (p u) (p v) ^ 2 = ∑ j : Fin 3, (toCoords p (u, j) - toCoords p (v, j)) ^ 2 := by
        rw [← dist_sq_ofCoords (toCoords p) u v, ofCoords_toCoords]
      rw [dist_sq_ofCoords, hp_sq, ← hqMap_0]
      exact hconst
    nlinarith [dist_nonneg (x := ofCoords (qMap z) u) (y := ofCoords (qMap z) v),
      dist_nonneg (x := p u) (y := p v)]
  -- By IsGloballyRigid H, ALL pairwise distances are constant on B!
  have hall_const : ∀ u v : Fin n, ∀ z ∈ B,
      ∑ j : Fin 3, (qMap z (u, j) - qMap z (v, j)) ^ 2 = ∑ j : Fin 3, (toCoords p (u, j) - toCoords p (v, j)) ^ 2 := by
    intro u v z hz
    rw [← dist_sq_ofCoords, ← dist_sq_ofCoords, ofCoords_toCoords]
    rw [hGR p (ofCoords (qMap z)) hp (fun a b hab => hH_const a b hab z hz) u v]
  -- Differentiating at z0 = fC1 (toCoords p) injects C1 → ℝ into infIsomSubspace p!
  let z0 := fC1 (toCoords p)
  have hz0 : z0 ∈ B := Metric.mem_ball_self hδ_pos
  have hdz_mem : ∀ ζ : C1 → ℝ, fderiv ℝ qMap z0 ζ ∈ infIsomSubspace p := fun ζ u v => by
    have hev : ∀ᶠ w in 𝓝 z0,
        (∑ j : Fin 3, (qMap w (u, j) - qMap w (v, j)) ^ 2) =
          ∑ j : Fin 3, (toCoords p (u, j) - toCoords p (v, j)) ^ 2 :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz0) fun w hw => hall_const u v w hw
    have hd0 : fderiv ℝ (fun w => ∑ j : Fin 3, (qMap w (u, j) - qMap w (v, j)) ^ 2) z0 = 0 :=
      (HasFDerivAt.congr_of_eventuallyEq (hasFDerivAt_const _ z0) hev).fderiv
    have hcomp_d : HasFDerivAt (fun w => ∑ j : Fin 3, (qMap w (u, j) - qMap w (v, j)) ^ 2)
        (((2 : ℝ) • LinearMap.toContinuousLinearMap
          ({ toFun := fun d : Coords n => ∑ j : Fin 3, (toCoords p (u, j) - toCoords p (v, j)) * (d (u, j) - d (v, j))
             map_add' := fun a' b' => by
               simp only [Pi.add_apply, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
             map_smul' := fun c a' => by
               simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
               refine Finset.sum_congr rfl fun j _ => by ring } : Coords n →ₗ[ℝ] ℝ)).comp (fderiv ℝ qMap z0)) z0 := by
      have h1 := (hasStrictFDerivAt_sq_dist u v (qMap z0)).hasFDerivAt.comp z0 (hqMap_diff z0 hz0).hasFDerivAt
      rw [hqMap_0] at h1
      exact h1
    have hval := congrArg (fun L : (C1 → ℝ) →L[ℝ] ℝ => L ζ) (hcomp_d.fderiv.symm.trans hd0)
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      ContinuousLinearMap.zero_apply, smul_eq_mul] at hval
    have hsum0 := (mul_eq_zero.mp hval).resolve_left (by norm_num)
    rw [← hsum0]
    simp only [dotProduct, star_trivial, PiLp.sub_apply, ofCoords, toCoords]
  -- fderiv ℝ qMap z0 is injective because fC1 ∘ qMap = id on B
  have hdz_inj : Function.Injective (fderiv ℝ qMap z0) := by
    have hcomp_id : ∀ᶠ w in 𝓝 z0, fC1 (qMap w) = w :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz0) fun w hw =>
        congrArg Prod.snd (hqMap_F w hw)
    have h1 : HasFDerivAt (fun w => fC1 (qMap w)) (dFC1.comp (fderiv ℝ qMap z0)) z0 :=
      (hasStrictFDerivAt_pi.mpr fun c : C1 =>
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n × Fin 3 => ℝ) c.1).hasStrictFDerivAt).hasFDerivAt.comp
        z0 (hqMap_diff z0 hz0).hasFDerivAt
    have h2 : HasFDerivAt (fun w => fC1 (qMap w)) (ContinuousLinearMap.id ℝ (C1 → ℝ)) z0 :=
      (hasFDerivAt_id z0).congr_of_eventuallyEq hcomp_id
    have hcomp_eq : dFC1.comp (fderiv ℝ qMap z0) = ContinuousLinearMap.id ℝ (C1 → ℝ) :=
      h1.unique h2
    exact Function.LeftInverse.injective (g := dFC1) fun ζ => by
      have := congrArg (fun L : (C1 → ℝ) →L[ℝ] (C1 → ℝ) => L ζ) hcomp_eq
      simpa using this
  let emb : (C1 → ℝ) →ₗ[ℝ] infIsomSubspace p :=
    { toFun := fun ζ => ⟨fderiv ℝ qMap z0 ζ, hdz_mem ζ⟩
      map_add' := fun a b => Subtype.ext (map_add _ a b)
      map_smul' := fun c a => Subtype.ext (map_smul _ c a) }
  have hemb_inj : Function.Injective emb := fun a b hab =>
    hdz_inj (congrArg Subtype.val hab)
  have hle1 := LinearMap.finrank_le_finrank_of_injective hemb_inj
  have hle2 := finrank_infIsomSubspace_le_six (by omega) hp
  rw [Module.finrank_pi, hC1_card] at hle1
  omega

-- =========================================================================
-- MODULE 3: 2-Regular Connected Graphs (n = 5, n >= 7, and C6 Octahedron)
-- =========================================================================

-- Explicit non-global-rigidity of C6^2 (octahedron) via integer witness + IFT
private def c6Edges : Fin 12 → Fin 6 × Fin 6
  | ⟨0, _⟩ => (0, 1) | ⟨1, _⟩ => (0, 2) | ⟨2, _⟩ => (0, 4) | ⟨3, _⟩ => (0, 5)
  | ⟨4, _⟩ => (1, 2) | ⟨5, _⟩ => (1, 3) | ⟨6, _⟩ => (1, 5) | ⟨7, _⟩ => (2, 3)
  | ⟨8, _⟩ => (2, 4) | ⟨9, _⟩ => (3, 4) | ⟨10, _⟩ => (3, 5) | ⟨11, _⟩ => (4, 5)

private def c6Cols : Fin 12 → Fin 6 × Fin 3
  | ⟨0, _⟩ => (1, 0) | ⟨1, _⟩ => (2, 0) | ⟨2, _⟩ => (2, 1)
  | ⟨3, _⟩ => (3, 0) | ⟨4, _⟩ => (3, 1) | ⟨5, _⟩ => (3, 2)
  | ⟨6, _⟩ => (4, 0) | ⟨7, _⟩ => (4, 1) | ⟨8, _⟩ => (4, 2)
  | ⟨9, _⟩ => (5, 0) | ⟨10, _⟩ => (5, 1) | ⟨11, _⟩ => (5, 2)

private def c6P0Int : Fin 6 × Fin 3 → ℤ
  | (⟨0, _⟩, ⟨0, _⟩) => 0 | (⟨0, _⟩, ⟨1, _⟩) => 0 | (⟨0, _⟩, ⟨2, _⟩) => 2
  | (⟨1, _⟩, ⟨0, _⟩) => 2 | (⟨1, _⟩, ⟨1, _⟩) => 0 | (⟨1, _⟩, ⟨2, _⟩) => 0
  | (⟨2, _⟩, ⟨0, _⟩) => 0 | (⟨2, _⟩, ⟨1, _⟩) => 2 | (⟨2, _⟩, ⟨2, _⟩) => 0
  | (⟨3, _⟩, ⟨0, _⟩) => 1 | (⟨3, _⟩, ⟨1, _⟩) => 1 | (⟨3, _⟩, ⟨2, _⟩) => -1
  | (⟨4, _⟩, ⟨0, _⟩) => -2 | (⟨4, _⟩, ⟨1, _⟩) => 1 | (⟨4, _⟩, ⟨2, _⟩) => 0
  | (⟨5, _⟩, ⟨0, _⟩) => 1 | (⟨5, _⟩, ⟨1, _⟩) => -2 | (⟨5, _⟩, ⟨2, _⟩) => 0

private def c6Q0Int : Fin 6 × Fin 3 → ℤ
  | (⟨0, _⟩, ⟨0, _⟩) => 0 | (⟨0, _⟩, ⟨1, _⟩) => 0 | (⟨0, _⟩, ⟨2, _⟩) => 2
  | (⟨1, _⟩, ⟨0, _⟩) => 2 | (⟨1, _⟩, ⟨1, _⟩) => 0 | (⟨1, _⟩, ⟨2, _⟩) => 0
  | (⟨2, _⟩, ⟨0, _⟩) => 0 | (⟨2, _⟩, ⟨1, _⟩) => 2 | (⟨2, _⟩, ⟨2, _⟩) => 0
  | (⟨3, _⟩, ⟨0, _⟩) => 1 | (⟨3, _⟩, ⟨1, _⟩) => 1 | (⟨3, _⟩, ⟨2, _⟩) => 1
  | (⟨4, _⟩, ⟨0, _⟩) => -2 | (⟨4, _⟩, ⟨1, _⟩) => 1 | (⟨4, _⟩, ⟨2, _⟩) => 0
  | (⟨5, _⟩, ⟨0, _⟩) => 1 | (⟨5, _⟩, ⟨1, _⟩) => -2 | (⟨5, _⟩, ⟨2, _⟩) => 0

private def c6P0 : Coords 6 := fun c => (c6P0Int c : ℝ)
private def c6Q0 : Coords 6 := fun c => (c6Q0Int c : ℝ)

private lemma c6Cols_inj : Function.Injective c6Cols := by decide

private def c6SliceLin : (Fin 12 → ℝ) →ₗ[ℝ] Coords 6 where
  toFun z c := ∑ m : Fin 12, if c = c6Cols m then z m else 0
  map_add' x y := by
    ext c; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => by split_ifs <;> ring
  map_smul' r x := by
    ext c; simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => by split_ifs <;> ring

private def c6SliceBase : Coords 6 := fun c => if ∃ m : Fin 12, c = c6Cols m then 0 else c6Q0 c

private def c6Slice (z : Fin 12 → ℝ) : Coords 6 := c6SliceLin z + c6SliceBase

private def c6Z0 : Fin 12 → ℝ := fun k => c6Q0 (c6Cols k)

private def c6AInt : Matrix (Fin 12) (Fin 12) ℤ := Matrix.of fun k m =>
  (if (c6Cols m).1 = (c6Edges k).1 then 1 else 0) * (c6Q0Int ((c6Edges k).1, (c6Cols m).2) - c6Q0Int ((c6Edges k).2, (c6Cols m).2)) +
  (if (c6Cols m).1 = (c6Edges k).2 then 1 else 0) * (c6Q0Int ((c6Edges k).2, (c6Cols m).2) - c6Q0Int ((c6Edges k).1, (c6Cols m).2))

private def c6InvMatInt : Matrix (Fin 12) (Fin 12) ℤ :=
  Matrix.of
    ![ ![108, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
       ![108, 108, 0, 0, -108, 0, 0, 0, 0, 0, 0, 0],
       ![0, 108, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
       ![99, 45, -18, -18, -39, -90, -30, 18, -30, 36, 36, -4],
       ![-9, 45, -18, -18, 15, 18, -30, -90, -30, 36, 36, -4],
       ![0, 0, 0, 0, -54, 108, 0, 108, 0, 0, 0, 0],
       ![189, -27, 54, -54, -63, -162, -90, 162, 18, -108, 108, -12],
       ![-162, 378, -108, 108, -90, 324, 180, -324, -252, 216, -216, 24],
       ![-270, 216, -216, 108, 18, 324, 180, -324, -144, 216, -216, 24],
       ![270, -270, 108, -108, 18, -324, -252, 324, 180, -216, 216, 24],
       ![-81, 135, -54, 54, -9, 162, 18, -162, -90, 108, -108, -12],
       ![216, -270, 108, -216, 18, -324, -144, 324, 180, -216, 216, 24] ]

private lemma c6AB_int : c6AInt * c6InvMatInt = Matrix.diagonal (fun _ : Fin 12 => (216 : ℤ)) := by
  decide

private lemma c6Len_int_eq : ∀ k : Fin 12,
    (∑ j : Fin 3, (c6Q0Int ((c6Edges k).1, j) - c6Q0Int ((c6Edges k).2, j)) ^ 2) =
    ∑ j : Fin 3, (c6P0Int ((c6Edges k).1, j) - c6P0Int ((c6Edges k).2, j)) ^ 2 := by
  decide

private lemma c6Edges_ne : ∀ k : Fin 12, (c6Edges k).1 ≠ (c6Edges k).2 := by decide

private def c6InvMat : Matrix (Fin 12) (Fin 12) ℝ := c6InvMatInt.map (Int.cast : ℤ → ℝ)

private def c6LenMap (x : Coords 6) (k : Fin 12) : ℝ :=
  ∑ j : Fin 3, (x ((c6Edges k).1, j) - x ((c6Edges k).2, j)) ^ 2

private lemma c6_not_globallyRigid :
    ∀ H : SimpleGraph (Fin 6),
      (∀ u v : Fin 6, H.Adj u v ↔ u ≠ v ∧ (u.val + 3) % 6 ≠ v.val) →
      ¬ IsGloballyRigid H := by
  intro H hH hGR
  let L : (Fin 12 → ℝ) → (Fin 12 → ℝ) := fun z => c6LenMap (c6Slice z)
  have hslice_z0 : c6Slice c6Z0 = c6Q0 := by
    ext c
    simp only [c6Slice, Pi.add_apply, c6SliceLin, LinearMap.coe_mk, AddHom.coe_mk, c6SliceBase, c6Z0]
    by_cases h : ∃ m : Fin 12, c = c6Cols m
    · obtain ⟨m, rfl⟩ := h
      rw [if_pos ⟨m, rfl⟩, add_zero]
      rw [Finset.sum_eq_single m]
      · simp
      · intro m' _ hne; exact if_neg (fun heq => hne (c6Cols_inj heq.symm))
      · intro hm; exact (hm (Finset.mem_univ m)).elim
    · rw [if_neg h]
      have h0 : (∑ m : Fin 12, if c = c6Cols m then c6Q0 (c6Cols m) else 0) = 0 :=
        Finset.sum_eq_zero fun m _ => if_neg (fun heq => h ⟨m, heq⟩)
      rw [h0, zero_add]
  have hlen_eq : c6LenMap c6Q0 = c6LenMap c6P0 := by
    ext k
    have hk := congrArg (Int.cast : ℤ → ℝ) (c6Len_int_eq k)
    simpa [c6LenMap, c6Q0, c6P0] using hk
  -- Jacobian matrix of L at c6Z0 is 2 * A where A * c6InvMat = 216 * 1
  let A : Matrix (Fin 12) (Fin 12) ℝ := c6AInt.map (Int.cast : ℤ → ℝ)
  have hAB : A * c6InvMat = (216 : ℝ) • (1 : Matrix (Fin 12) (Fin 12) ℝ) := by
    have h := congrArg (fun M : Matrix (Fin 12) (Fin 12) ℤ => M.map (Int.cast : ℤ → ℝ)) c6AB_int
    ext i j
    have hij := congrFun (congrFun h i) j
    simp only [A, c6InvMat, Matrix.map_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul] at hij ⊢
    rw [hij]
    split_ifs <;> norm_num
  have hA_inj : Function.Injective ((2 : ℝ) • A).mulVecLin := by
    have hmul : ((2 : ℝ) • A) * ((1 / 432 : ℝ) • c6InvMat) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, hAB, smul_smul, smul_smul]
      norm_num
    have hdet_mul : (((2 : ℝ) • A) * ((1 / 432 : ℝ) • c6InvMat)).det = 1 := by
      rw [hmul, Matrix.det_one]
    rw [Matrix.det_mul] at hdet_mul
    have hunit : IsUnit ((2 : ℝ) • A) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdet_mul))
    exact Matrix.mulVec_injective_of_isUnit hunit
  have hA_bij : Function.Bijective ((2 : ℝ) • A).mulVecLin :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hA_inj |> fun hs => ⟨hA_inj, hs⟩
  let eL : (Fin 12 → ℝ) ≃L[ℝ] (Fin 12 → ℝ) :=
    (LinearEquiv.ofBijective ((2 : ℝ) • A).mulVecLin hA_bij).toContinuousLinearEquiv
  have hslice_deriv : HasStrictFDerivAt c6Slice c6SliceLin.toContinuousLinearMap c6Z0 :=
    c6SliceLin.toContinuousLinearMap.hasStrictFDerivAt.add_const c6SliceBase
  have hL_deriv : HasStrictFDerivAt L (eL : (Fin 12 → ℝ) →L[ℝ] (Fin 12 → ℝ)) c6Z0 := by
    let dLpi : (Fin 12 → ℝ) →L[ℝ] (Fin 12 → ℝ) :=
      ContinuousLinearMap.pi fun k =>
        ((2 : ℝ) • LinearMap.toContinuousLinearMap
          ({ toFun := fun dy : Coords 6 => ∑ j : Fin 3, (c6Q0 ((c6Edges k).1, j) - c6Q0 ((c6Edges k).2, j)) *
              (dy ((c6Edges k).1, j) - dy ((c6Edges k).2, j))
             map_add' := fun a b => by
               simp only [Pi.add_apply, ← Finset.sum_add_distrib]
               refine Finset.sum_congr rfl fun j _ => by ring
             map_smul' := fun c a => by
               simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
               refine Finset.sum_congr rfl fun j _ => by ring } : Coords 6 →ₗ[ℝ] ℝ)).comp
          c6SliceLin.toContinuousLinearMap
    have hpi : HasStrictFDerivAt L dLpi c6Z0 := by
      rw [hasStrictFDerivAt_pi]
      intro k
      have h1 := (hasStrictFDerivAt_sq_dist (c6Edges k).1 (c6Edges k).2 (c6Slice c6Z0)).comp c6Z0 hslice_deriv
      rw [hslice_z0] at h1
      exact h1
    have hdeq : (eL : (Fin 12 → ℝ) →L[ℝ] (Fin 12 → ℝ)) = dLpi := by
      ext dz k
      change ∑ m : Fin 12, (2 * A k m) * dz m =
        2 * ∑ j : Fin 3, (c6Q0 ((c6Edges k).1, j) - c6Q0 ((c6Edges k).2, j)) *
          ((∑ m : Fin 12, if ((c6Edges k).1, j) = c6Cols m then dz m else 0) -
           (∑ m : Fin 12, if ((c6Edges k).2, j) = c6Cols m then dz m else 0))
      have h2l : (∑ m : Fin 12, (2 * A k m) * dz m) = 2 * ∑ m : Fin 12, A k m * dz m := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring
      rw [h2l]
      congr 1
      have hrhs : (∑ j : Fin 3, (c6Q0 ((c6Edges k).1, j) - c6Q0 ((c6Edges k).2, j)) *
          ((∑ m : Fin 12, if ((c6Edges k).1, j) = c6Cols m then dz m else 0) -
           (∑ m : Fin 12, if ((c6Edges k).2, j) = c6Cols m then dz m else 0))) =
        ∑ m : Fin 12, (∑ j : Fin 3, (c6Q0 ((c6Edges k).1, j) - c6Q0 ((c6Edges k).2, j)) *
          ((if ((c6Edges k).1, j) = c6Cols m then (1 : ℝ) else 0) -
           (if ((c6Edges k).2, j) = c6Cols m then (1 : ℝ) else 0))) * dz m := by
        trans ∑ j : Fin 3, ∑ m : Fin 12,
            ((c6Q0 ((c6Edges k).1, j) - c6Q0 ((c6Edges k).2, j)) *
              ((if ((c6Edges k).1, j) = c6Cols m then (1 : ℝ) else 0) -
               (if ((c6Edges k).2, j) = c6Cols m then (1 : ℝ) else 0))) * dz m
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => by split_ifs <;> ring
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun m _ => (Finset.sum_mul _ _ _).symm
      rw [hrhs]
      refine Finset.sum_congr rfl fun m _ => ?_
      congr 1
      simp only [A, c6AInt, Matrix.map_apply, Matrix.of_apply, c6Q0,
        Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero]
      have hsplit : (∑ j : Fin 3, ((c6Q0Int ((c6Edges k).1, j) : ℝ) - (c6Q0Int ((c6Edges k).2, j) : ℝ)) *
          ((if ((c6Edges k).1, j) = c6Cols m then (1 : ℝ) else 0) -
           (if ((c6Edges k).2, j) = c6Cols m then (1 : ℝ) else 0))) =
        (∑ j : Fin 3, if j = (c6Cols m).2 then
          (if (c6Cols m).1 = (c6Edges k).1 then (1 : ℝ) else 0) * ((c6Q0Int ((c6Edges k).1, j) : ℝ) - (c6Q0Int ((c6Edges k).2, j) : ℝ)) +
          (if (c6Cols m).1 = (c6Edges k).2 then (1 : ℝ) else 0) * ((c6Q0Int ((c6Edges k).2, j) : ℝ) - (c6Q0Int ((c6Edges k).1, j) : ℝ))
         else 0) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hne := c6Edges_ne k
        by_cases hj : j = (c6Cols m).2
        · subst hj
          by_cases h1 : (c6Cols m).1 = (c6Edges k).1
          · have h2 : (c6Cols m).1 ≠ (c6Edges k).2 := by rwa [h1]
            have hp1 : ((c6Edges k).1, (c6Cols m).2) = c6Cols m := Prod.ext h1.symm rfl
            have hp2 : ((c6Edges k).2, (c6Cols m).2) ≠ c6Cols m := fun h => h2 (congrArg Prod.fst h).symm
            simp [hp1, hp2, h1, hne]
          · by_cases h2 : (c6Cols m).1 = (c6Edges k).2
            · have hp1 : ((c6Edges k).1, (c6Cols m).2) ≠ c6Cols m := fun h => h1 (congrArg Prod.fst h).symm
              have hp2 : ((c6Edges k).2, (c6Cols m).2) = c6Cols m := Prod.ext h2.symm rfl
              simp [hp1, hp2, h2, hne.symm]
            · have hp1 : ((c6Edges k).1, (c6Cols m).2) ≠ c6Cols m := fun h => h1 (congrArg Prod.fst h).symm
              have hp2 : ((c6Edges k).2, (c6Cols m).2) ≠ c6Cols m := fun h => h2 (congrArg Prod.fst h).symm
              simp [hp1, hp2, h1, h2]
        · have hp1 : ((c6Edges k).1, j) ≠ c6Cols m := fun h => hj (congrArg Prod.snd h)
          have hp2 : ((c6Edges k).2, j) ≠ c6Cols m := fun h => hj (congrArg Prod.snd h)
          simp [hp1, hp2, hj]
      rw [hsplit, Finset.sum_ite_eq']
      simp
    rw [hdeq]
    exact hpi
  let loc := hL_deriv.toOpenPartialHomeomorph L
  -- Open neighborhood of c6Z0 where dist^2(q 0, q 3) < 7
  let d03q : (Fin 12 → ℝ) → ℝ := fun z => ∑ j : Fin 3, (c6Slice z (0, j) - c6Slice z (3, j)) ^ 2
  have hd03q_0 : d03q c6Z0 = 3 := by
    simp [d03q, hslice_z0, c6Q0, c6Q0Int, Fin.sum_univ_three]; norm_num
  have hd03q_cont : Continuous d03q := by
    have hs_cont : Continuous c6Slice :=
      c6SliceLin.toContinuousLinearMap.continuous.add continuous_const
    exact continuous_finsetSum _ fun j _ =>
      Continuous.pow (((continuous_apply (0, j)).comp hs_cont).sub ((continuous_apply (3, j)).comp hs_cont)) 2
  let Uq : Set (Fin 12 → ℝ) := loc.source ∩ {z | d03q z < 7}
  have hUq_open : IsOpen Uq := loc.open_source.inter (isOpen_lt hd03q_cont continuous_const)
  have hz0_Uq : c6Z0 ∈ Uq := ⟨hL_deriv.mem_toOpenPartialHomeomorph_source, by show d03q c6Z0 < 7; rw [hd03q_0]; norm_num⟩
  have hV_open : IsOpen (loc.target ∩ loc.symm ⁻¹' Uq) :=
    loc.continuousOn_symm.isOpen_inter_preimage loc.open_target hUq_open
  have hLp0_mem : c6LenMap c6P0 ∈ loc.target ∩ loc.symm ⁻¹' Uq := by
    have hL0 : L c6Z0 = c6LenMap c6P0 := by simp [L, hslice_z0, hlen_eq]
    rw [← hL0]
    refine ⟨hL_deriv.image_mem_toOpenPartialHomeomorph_target, ?_⟩
    show loc.symm (L c6Z0) ∈ Uq
    have hli : loc.symm (L c6Z0) = c6Z0 := loc.left_inv hz0_Uq.1
    rw [hli]; exact hz0_Uq
  let d03p : Coords 6 → ℝ := fun x => ∑ j : Fin 3, (x (0, j) - x (3, j)) ^ 2
  have hd03p_0 : d03p c6P0 = 11 := by
    simp [d03p, c6P0, c6P0Int, Fin.sum_univ_three]; norm_num
  have hLen_cont : Continuous c6LenMap :=
    continuous_pi fun k => continuous_finsetSum _ fun j _ =>
      Continuous.pow ((continuous_apply ((c6Edges k).1, j)).sub (continuous_apply ((c6Edges k).2, j))) 2
  have hd03p_cont : Continuous d03p :=
    continuous_finsetSum _ fun j _ =>
      Continuous.pow ((continuous_apply (0, j)).sub (continuous_apply (3, j))) 2
  let Up : Set (Coords 6) := c6LenMap ⁻¹' (loc.target ∩ loc.symm ⁻¹' Uq) ∩ {x | 7 < d03p x}
  have hUp_open : IsOpen Up := (hV_open.preimage hLen_cont).inter (isOpen_lt continuous_const hd03p_cont)
  have hp0_Up : c6P0 ∈ Up := ⟨hLp0_mem, by show 7 < d03p c6P0; rw [hd03p_0]; norm_num⟩
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hUp_open c6P0 hp0_Up
  obtain ⟨p, hp_gen, hp_near⟩ := exists_generic_near (ofCoords c6P0) hε_pos
  have hp_in : toCoords p ∈ Up := by
    apply hε_sub
    rw [Metric.mem_ball, dist_pi_lt_iff hε_pos]
    intro ⟨i, j⟩
    rw [Real.dist_eq]
    exact hp_near i j
  let z := loc.symm (c6LenMap (toCoords p))
  have hz_Uq : z ∈ Uq := hp_in.1.2
  have hLz : L z = c6LenMap (toCoords p) := loc.right_inv hp_in.1.1
  let q := ofCoords (c6Slice z)
  have hdist_H : ∀ u v : Fin 6, H.Adj u v → dist (q u) (q v) = dist (p u) (p v) := fun u v huv => by
    have hspec := (hH u v).mp huv
    have hsq : dist (q u) (q v) ^ 2 = dist (p u) (p v) ^ 2 := by
      have hp_sq : dist (p u) (p v) ^ 2 = ∑ j : Fin 3, (toCoords p (u, j) - toCoords p (v, j)) ^ 2 := by
        rw [← dist_sq_ofCoords (toCoords p), ofCoords_toCoords]
      rw [dist_sq_ofCoords, hp_sq]
      have hcomm : ∀ a b : Fin 6,
          (∑ j : Fin 3, (c6Slice z (a, j) - c6Slice z (b, j)) ^ 2) =
            ∑ j : Fin 3, (toCoords p (a, j) - toCoords p (b, j)) ^ 2 →
          (∑ j : Fin 3, (c6Slice z (b, j) - c6Slice z (a, j)) ^ 2) =
            ∑ j : Fin 3, (toCoords p (b, j) - toCoords p (a, j)) ^ 2 := fun a b h => by
        convert h using 1 <;> refine Finset.sum_congr rfl fun j _ => by ring
      have he : ∀ k : Fin 12,
          (∑ j : Fin 3, (c6Slice z ((c6Edges k).1, j) - c6Slice z ((c6Edges k).2, j)) ^ 2) =
            ∑ j : Fin 3, (toCoords p ((c6Edges k).1, j) - toCoords p ((c6Edges k).2, j)) ^ 2 :=
        fun k => congrFun hLz k
      fin_cases u <;> fin_cases v <;> simp at hspec
      · exact he 0
      · exact he 1
      · exact he 2
      · exact he 3
      · exact hcomm 0 1 (he 0)
      · exact he 4
      · exact he 5
      · exact he 6
      · exact hcomm 0 2 (he 1)
      · exact hcomm 1 2 (he 4)
      · exact he 7
      · exact he 8
      · exact hcomm 1 3 (he 5)
      · exact hcomm 2 3 (he 7)
      · exact he 9
      · exact he 10
      · exact hcomm 0 4 (he 2)
      · exact hcomm 2 4 (he 8)
      · exact hcomm 3 4 (he 9)
      · exact he 11
      · exact hcomm 0 5 (he 3)
      · exact hcomm 1 5 (he 6)
      · exact hcomm 3 5 (he 10)
      · exact hcomm 4 5 (he 11)
    nlinarith [dist_nonneg (x := q u) (y := q v), dist_nonneg (x := p u) (y := p v)]
  have h03_eq := hGR p q hp_gen hdist_H 0 3
  have h03_sq : d03q z = d03p (toCoords p) := by
    change ∑ j : Fin 3, (c6Slice z (0, j) - c6Slice z (3, j)) ^ 2 =
      ∑ j : Fin 3, (toCoords p (0, j) - toCoords p (3, j)) ^ 2
    rw [← dist_sq_ofCoords, ← dist_sq_ofCoords, ofCoords_toCoords]
    exact congrArg (· ^ 2) h03_eq
  have hlt : d03q z < 7 := hz_Uq.2
  have hgt : 7 < d03p (toCoords p) := hp_in.2
  linarith

-- Connected 2-regular graph on Fin 6 has square isomorphic to C6^2 (complement of a perfect matching)
private lemma connected_two_regular_six_square {G : SimpleGraph (Fin 6)}
    (hconn : G.Connected) (hdeg : ∀ v : Fin 6, G.degree v = 2) :
    ∃ e : Fin 6 ≃ Fin 6, ∀ u v : Fin 6, (square G).Adj (e u) (e v) ↔ u ≠ v ∧ (u.val + 3) % 6 ≠ v.val := by
  -- Build a cyclic walk of length 6 visiting all 6 vertices
  have hnext : ∀ (a b : Fin 6), G.Adj a b → ∃ c : Fin 6, c ≠ a ∧ G.Adj b c := fun a b hab => by
    have hcard : (G.neighborFinset b).card = 2 := hdeg b
    have ha_mem : a ∈ G.neighborFinset b := (G.mem_neighborFinset b a).mpr hab.symm
    have hgt : 1 < (G.neighborFinset b).card := by omega
    obtain ⟨c, hc_mem, hca⟩ := Finset.exists_mem_ne hgt a
    exact ⟨c, hca, (G.mem_neighborFinset b c).mp hc_mem⟩
  have h0_ne : (G.neighborFinset (0 : Fin 6)).Nonempty :=
    Finset.card_pos.mp (by rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg 0]; omega)
  obtain ⟨v1, hv1_mem⟩ := h0_ne
  have h01 : G.Adj 0 v1 := (G.mem_neighborFinset 0 v1).mp hv1_mem
  obtain ⟨v2, hv20, h12⟩ := hnext 0 v1 h01
  obtain ⟨v3, hv31, h23⟩ := hnext v1 v2 h12
  obtain ⟨v4, hv42, h34⟩ := hnext v2 v3 h23
  obtain ⟨v5, hv53, h45⟩ := hnext v3 v4 h34
  -- Helper: any cycle of length m < 6 closed under neighbors contradicts connectivity!
  have hstep_uniq : ∀ {x y z : Fin 6}, G.Adj x y → G.Adj x z → y ≠ z →
      ∀ w, G.Adj x w → w = y ∨ w = z := fun {x y z} hxy hxz hyz w hxw => by
    have hsub : ({y, z} : Finset (Fin 6)) ⊆ G.neighborFinset x := by
      intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;> exact (G.mem_neighborFinset x _).mpr (by assumption)
    have hcard : ({y, z} : Finset (Fin 6)).card = (G.neighborFinset x).card := by
      rw [Finset.card_pair hyz, SimpleGraph.card_neighborFinset_eq_degree, hdeg x]
    have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
    have hw : w ∈ ({y, z} : Finset (Fin 6)) := by rw [heq]; exact (G.mem_neighborFinset x w).mpr hxw
    simpa using hw
  have hno_closed : ∀ S : Finset (Fin 6), S.Nonempty → S.card < 6 →
      (∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S) → False := fun S ⟨x0, hx0⟩ hlt hcl => by
    have hlt' : S.card < (Finset.univ : Finset (Fin 6)).card := by simpa using hlt
    obtain ⟨y0, _, hy0⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt'
    obtain ⟨p⟩ := hconn x0 y0
    have hmem : ∀ {a b : Fin 6}, G.Walk a b → a ∈ S → b ∈ S := by
      intro a b p; induction p with
      | nil => exact id
      | cons h _ ih => intro ha; exact ih (hcl _ ha _ h)
    exact hy0 (hmem p hx0)
  have hne01 : (0 : Fin 6) ≠ v1 := G.ne_of_adj h01
  have hne12 : v1 ≠ v2 := G.ne_of_adj h12
  have hne23 : v2 ≠ v3 := G.ne_of_adj h23
  have hne34 : v3 ≠ v4 := G.ne_of_adj h34
  have hne45 : v4 ≠ v5 := G.ne_of_adj h45
  have hne02 : (0 : Fin 6) ≠ v2 := hv20.symm
  have hne03 : (0 : Fin 6) ≠ v3 := by
    intro h; subst h
    refine hno_closed {0, v1, v2} ⟨0, by simp⟩ (by
      have := Finset.card_insert_le (0 : Fin 6) {v1, v2}
      have := Finset.card_insert_le v1 {v2}; simp at *; omega) fun x hx y hxy => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl
    · rcases hstep_uniq h01 h23.symm hne12 y hxy with rfl | rfl <;> simp
    · rcases hstep_uniq h01.symm h12 hne02 y hxy with rfl | rfl <;> simp
    · rcases hstep_uniq h12.symm h23 hne01.symm y hxy with rfl | rfl <;> simp
  have hne13 : v1 ≠ v3 := hv31.symm
  have hne04 : (0 : Fin 6) ≠ v4 := by
    intro h; subst h
    refine hno_closed {0, v1, v2, v3} ⟨0, by simp⟩ (by
      have := Finset.card_insert_le (0 : Fin 6) {v1, v2, v3}
      have := Finset.card_insert_le v1 {v2, v3}
      have := Finset.card_insert_le v2 {v3}; simp at *; omega) fun x hx y hxy => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl
    · rcases hstep_uniq h01 h34.symm hne13 y hxy with rfl | rfl <;> simp
    · rcases hstep_uniq h01.symm h12 hne02 y hxy with rfl | rfl <;> simp
    · rcases hstep_uniq h12.symm h23 hne13 y hxy with rfl | rfl <;> simp
    · rcases hstep_uniq h23.symm h34 hne02.symm y hxy with rfl | rfl <;> simp
  have hne14 : v1 ≠ v4 := by
    intro h; subst h
    have h0_eq : ∀ w, G.Adj v1 w → w = 0 ∨ w = v2 := hstep_uniq h01.symm h12 hne02
    rcases h0_eq v3 h34.symm with h | h
    · exact hne03 h.symm
    · exact hne23 h.symm
  have hne24 : v2 ≠ v4 := hv42.symm
  have hne05 : (0 : Fin 6) ≠ v5 := by
    intro h; subst h
    refine hno_closed {0, v1, v2, v3, v4} ⟨0, by simp⟩ (by
      have := Finset.card_insert_le (0 : Fin 6) {v1, v2, v3, v4}
      have := Finset.card_insert_le v1 {v2, v3, v4}
      have := Finset.card_insert_le v2 {v3, v4}
      have := Finset.card_insert_le v3 {v4}; simp at *; omega) fun x hx y hxy => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · rcases hstep_uniq h01 h45.symm hne14 y hxy with rfl | rfl <;> simp
    · rcases hstep_uniq h01.symm h12 hne02 y hxy with rfl | rfl <;> simp
    · rcases hstep_uniq h12.symm h23 hne13 y hxy with rfl | rfl <;> simp
    · rcases hstep_uniq h23.symm h34 hne24 y hxy with rfl | rfl <;> simp
    · rcases hstep_uniq h34.symm h45 hne03.symm y hxy with rfl | rfl <;> simp
  have hne15 : v1 ≠ v5 := by
    intro h; subst h
    rcases hstep_uniq h01.symm h12 hne02 v4 h45.symm with h | h
    · exact hne04 h.symm
    · exact hne24 h.symm
  have hne25 : v2 ≠ v5 := by
    intro h; subst h
    rcases hstep_uniq h12.symm h23 hne13 v4 h45.symm with h | h
    · exact hne14 h.symm
    · exact hne34 h.symm
  have hne35 : v3 ≠ v5 := hv53.symm
  let f : Fin 6 → Fin 6 := ![0, v1, v2, v3, v4, v5]
  have hf_inj : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [f] at hab ⊢ <;>
      first | exact (hne01 hab).elim | exact (hne01 hab.symm).elim
            | exact (hne02 hab).elim | exact (hne02 hab.symm).elim
            | exact (hne03 hab).elim | exact (hne03 hab.symm).elim
            | exact (hne04 hab).elim | exact (hne04 hab.symm).elim
            | exact (hne05 hab).elim | exact (hne05 hab.symm).elim
            | exact (hne12 hab).elim | exact (hne12 hab.symm).elim
            | exact (hne13 hab).elim | exact (hne13 hab.symm).elim
            | exact (hne14 hab).elim | exact (hne14 hab.symm).elim
            | exact (hne15 hab).elim | exact (hne15 hab.symm).elim
            | exact (hne23 hab).elim | exact (hne23 hab.symm).elim
            | exact (hne24 hab).elim | exact (hne24 hab.symm).elim
            | exact (hne25 hab).elim | exact (hne25 hab.symm).elim
            | exact (hne34 hab).elim | exact (hne34 hab.symm).elim
            | exact (hne35 hab).elim | exact (hne35 hab.symm).elim
            | exact (hne45 hab).elim | exact (hne45 hab.symm).elim
  let e : Fin 6 ≃ Fin 6 := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  -- Check that G.Adj v5 0 (since v5's other neighbor besides v4 must be 0!)
  obtain ⟨v6, hv64, h56⟩ := hnext v4 v5 h45
  have hv6_eq : v6 = 0 := by
    obtain ⟨k, hk⟩ := e.surjective v6
    fin_cases k
    · exact hk.symm
    · exfalso; rw [← hk] at h56; rcases hstep_uniq h01.symm h12 hne02 v5 h56.symm with h | h
      · exact hne05 h.symm
      · exact hne25 h.symm
    · exfalso; rw [← hk] at h56; rcases hstep_uniq h12.symm h23 hne13 v5 h56.symm with h | h
      · exact hne15 h.symm
      · exact hne35 h.symm
    · exfalso; rw [← hk] at h56; rcases hstep_uniq h23.symm h34 hne24 v5 h56.symm with h | h
      · exact hne25 h.symm
      · exact hne45 h.symm
    · exact (hv64 hk.symm).elim
    · exact (G.ne_of_adj h56 hk).elim
  have h50 : G.Adj v5 0 := hv6_eq ▸ h56
  have hG_adj : ∀ a b : Fin 6, G.Adj (e a) (e b) ↔ (a.val + 1) % 6 = b.val ∨ (b.val + 1) % 6 = a.val := by
    intro a b
    have hnbr : ∀ k : Fin 6, ∀ w : Fin 6, G.Adj (e k) (e w) →
        (k.val + 1) % 6 = w.val ∨ (w.val + 1) % 6 = k.val := fun k w hkw => by
      fin_cases k
      · rcases hstep_uniq h01 h50.symm hne15 (e w) hkw with h | h
        · have : w = 1 := e.injective h; subst this; decide
        · have : w = 5 := e.injective h; subst this; decide
      · rcases hstep_uniq h01.symm h12 hne02 (e w) hkw with h | h
        · have : w = 0 := e.injective h; subst this; decide
        · have : w = 2 := e.injective h; subst this; decide
      · rcases hstep_uniq h12.symm h23 hne13 (e w) hkw with h | h
        · have : w = 1 := e.injective h; subst this; decide
        · have : w = 3 := e.injective h; subst this; decide
      · rcases hstep_uniq h23.symm h34 hne24 (e w) hkw with h | h
        · have : w = 2 := e.injective h; subst this; decide
        · have : w = 4 := e.injective h; subst this; decide
      · rcases hstep_uniq h34.symm h45 hne35 (e w) hkw with h | h
        · have : w = 3 := e.injective h; subst this; decide
        · have : w = 5 := e.injective h; subst this; decide
      · rcases hstep_uniq h45.symm h50 hne04.symm (e w) hkw with h | h
        · have : w = 4 := e.injective h; subst this; decide
        · have : w = 0 := e.injective h; subst this; decide
    constructor
    · exact hnbr a b
    · intro h; fin_cases a <;> fin_cases b <;> simp at h <;>
        first | exact h01 | exact h01.symm | exact h12 | exact h12.symm | exact h23 | exact h23.symm
              | exact h34 | exact h34.symm | exact h45 | exact h45.symm | exact h50 | exact h50.symm
  refine ⟨e, fun u v => ?_⟩
  simp only [square, SimpleGraph.fromRel_adj, ne_eq, e.injective.eq_iff]
  constructor
  · rintro ⟨huv, h | h⟩
    · refine ⟨huv, ?_⟩
      rcases h with hadj | ⟨w, hw1, hw2⟩
      · have := (hG_adj u v).mp hadj; fin_cases u <;> fin_cases v <;> simp at this ⊢
      · obtain ⟨k, rfl⟩ := e.surjective w
        have h1 := (hG_adj u k).mp hw1; have h2 := (hG_adj k v).mp hw2
        fin_cases u <;> fin_cases v <;> fin_cases k <;> simp at h1 h2 ⊢
    · refine ⟨huv, ?_⟩
      rcases h with hadj | ⟨w, hw1, hw2⟩
      · have := (hG_adj v u).mp hadj; fin_cases u <;> fin_cases v <;> simp at this ⊢
      · obtain ⟨k, rfl⟩ := e.surjective w
        have h1 := (hG_adj v k).mp hw1; have h2 := (hG_adj k u).mp hw2
        fin_cases u <;> fin_cases v <;> fin_cases k <;> simp at h1 h2 ⊢
  · rintro ⟨huv, hnot3⟩
    refine ⟨huv, Or.inl ?_⟩
    fin_cases u <;> fin_cases v <;> simp at huv hnot3
    all_goals first
      | exact Or.inl ((hG_adj _ _).mpr (by decide))
      | (right; refine ⟨e 0, (hG_adj _ 0).mpr (by decide), (hG_adj 0 _).mpr (by decide)⟩)
      | (right; refine ⟨e 1, (hG_adj _ 1).mpr (by decide), (hG_adj 1 _).mpr (by decide)⟩)
      | (right; refine ⟨e 2, (hG_adj _ 2).mpr (by decide), (hG_adj 2 _).mpr (by decide)⟩)
      | (right; refine ⟨e 3, (hG_adj _ 3).mpr (by decide), (hG_adj 3 _).mpr (by decide)⟩)
      | (right; refine ⟨e 4, (hG_adj _ 4).mpr (by decide), (hG_adj 4 _).mpr (by decide)⟩)
      | (right; refine ⟨e 5, (hG_adj _ 5).mpr (by decide), (hG_adj 5 _).mpr (by decide)⟩)

-- Main Module 3 theorem: handles all connected 2-regular graphs on n >= 5 vertices
theorem two_regular_case {n : ℕ} (hn : 5 ≤ n) {G : SimpleGraph (Fin n)}
    (hconn : G.Connected) (hdeg : ∀ v : Fin n, G.degree v = 2)
    (hGR : IsGloballyRigid (square G))
    (P : Finpartition (Finset.univ : Finset (Fin n))) (hP : 2 ≤ P.parts.card) :
    6 * P.parts.card ≤ 5 * crossingEdges G P + 5 := by
  by_cases hn5 : n = 5
  · -- n = 5: every part X has even nonempty boundary >= 2, so 2 * crossingEdges >= 2 * |P|
    subst hn5
    have hP_le5 : P.parts.card ≤ 5 := by
      have h1 : ∑ X ∈ P.parts, 1 ≤ ∑ X ∈ P.parts, X.card :=
        Finset.sum_le_sum fun X hX => Finset.card_pos.mpr (P.nonempty_of_mem_parts hX)
      rw [Finset.sum_const, smul_eq_mul, mul_one, P.sum_card_parts] at h1
      simpa using h1
    have hcut_ge2 : ∀ X ∈ P.parts, 2 ≤ (G.edgeFinset.filter fun e => ∃ u ∈ X, ∃ v ∉ X, e = s(u, v)).card := by
      intro X hX
      set cut := G.edgeFinset.filter fun e => ∃ u ∈ X, ∃ v ∉ X, e = s(u, v)
      have hXne : X.Nonempty := P.nonempty_of_mem_parts hX
      have hXc_ne : (Finset.univ \ X).Nonempty := by
        obtain ⟨Y, hY, hYX⟩ := Finset.exists_mem_ne (by omega : 1 < P.parts.card) X
        obtain ⟨y, hy⟩ := P.nonempty_of_mem_parts hY
        refine ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, fun hyX => ?_⟩⟩
        exact Finset.disjoint_left.mp (P.disjoint hY hX hYX) hy hyX
      obtain ⟨x0, hx0⟩ := hXne
      obtain ⟨y0, hy0⟩ := hXc_ne
      have hy0' : y0 ∉ X := (Finset.mem_sdiff.mp hy0).2
      -- Connectedness gives at least 1 edge in cut
      have hcut_pos : 1 ≤ cut.card := by
        obtain ⟨w⟩ := hconn x0 y0
        have hex : ∀ {a b : Fin 5}, G.Walk a b → a ∈ X → b ∉ X → ∃ u ∈ X, ∃ v ∉ X, G.Adj u v := by
          intro a b w; induction w with
          | nil => intro ha hna; exact (hna ha).elim
          | @cons a c b hac _ ih =>
            intro ha hnb
            by_cases hc : c ∈ X
            · exact ih hc hnb
            · exact ⟨a, ha, c, hc, hac⟩
        obtain ⟨u, hu, v, hv, huv⟩ := hex w hx0 hy0'
        exact Finset.card_pos.mpr ⟨s(u, v), Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr huv, u, hu, v, hv, rfl⟩⟩
      -- Handshaking on X: sum_{u in X} deg(u) = 2 * |E(X)| + |cut|, so |cut| is even!
      let inE := G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ X
      have hshake : ∑ u ∈ X, G.degree u = 2 * inE.card + cut.card := by
        have hsum_deg : ∑ u ∈ X, G.degree u = ∑ u ∈ X, ∑ v : Fin 5, if G.Adj u v then 1 else 0 := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext v; simp [SimpleGraph.mem_neighborFinset]
        have hsplit : ∑ u ∈ X, ∑ v : Fin 5, (if G.Adj u v then 1 else 0) =
            (∑ u ∈ X, ∑ v ∈ X, if G.Adj u v then 1 else 0) +
            (∑ u ∈ X, ∑ v ∈ Finset.univ \ X, if G.Adj u v then 1 else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ X)]
        have hin : ∑ u ∈ X, ∑ v ∈ X, (if G.Adj u v then 1 else 0) = 2 * inE.card := by
          rw [← Finset.sum_product']
          have h1 : ∑ p ∈ X ×ˢ X, (if G.Adj p.1 p.2 then 1 else 0) =
              ((X ×ˢ X).filter fun p => G.Adj p.1 p.2).card := by
            rw [Finset.card_eq_sum_ones, Finset.sum_filter]
          rw [h1]
          have hfib : ((X ×ˢ X).filter fun p => G.Adj p.1 p.2).card =
              ∑ e ∈ inE, (((X ×ˢ X).filter fun p => G.Adj p.1 p.2).filter fun p => s(p.1, p.2) = e).card := by
            rw [← Finset.card_biUnion]
            · congr 1; ext ⟨u, v⟩
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, inE,
                SimpleGraph.mem_edgeFinset]
              constructor
              · rintro ⟨⟨hu, hv⟩, huv⟩
                exact ⟨s(u, v), ⟨huv, fun w hw => by rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption⟩,
                  ⟨⟨hu, hv⟩, huv⟩, rfl⟩
              · rintro ⟨_, _, h, _⟩; exact h
            · intro e1 _ e2 _ hne
              dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro p hp1 hp2
              exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
          rw [hfib]
          have h2 : ∀ e ∈ inE, (((X ×ˢ X).filter fun p => G.Adj p.1 p.2).filter fun p => s(p.1, p.2) = e).card = 2 := by
            intro e he
            have ⟨heG, heX⟩ := Finset.mem_filter.mp he
            have he' : s(e.out.1, e.out.2) = e := e.out_eq
            have hadj : G.Adj e.out.1 e.out.2 :=
              (SimpleGraph.mem_edgeFinset.trans G.mem_edgeSet).mp (by rwa [he'])
            have hne : e.out.1 ≠ e.out.2 := G.ne_of_adj hadj
            have h1X : e.out.1 ∈ X := heX e.out.1 (by have h := Sym2.mem_mk_left e.out.1 e.out.2; rwa [he'] at h)
            have h2X : e.out.2 ∈ X := heX e.out.2 (by have h := Sym2.mem_mk_right e.out.1 e.out.2; rwa [he'] at h)
            have hset : (((X ×ˢ X).filter fun p => G.Adj p.1 p.2).filter fun p => s(p.1, p.2) = e) =
                {(e.out.1, e.out.2), (e.out.2, e.out.1)} := by
              ext ⟨a, b⟩
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
                Prod.mk.injEq]
              constructor
              · rintro ⟨_, hs⟩
                rw [← e.out_eq, Sym2.eq_iff] at hs; exact hs
              · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                · exact ⟨⟨⟨h1X, h2X⟩, hadj⟩, e.out_eq⟩
                · exact ⟨⟨⟨h2X, h1X⟩, hadj.symm⟩, by rw [Sym2.eq_swap]; exact e.out_eq⟩
            rw [hset, Finset.card_pair (by intro h; exact hne (congrArg Prod.fst h))]
          rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
        have hout : ∑ u ∈ X, ∑ v ∈ Finset.univ \ X, (if G.Adj u v then 1 else 0) = cut.card := by
          rw [← Finset.sum_product']
          have h1 : ∑ p ∈ X ×ˢ (Finset.univ \ X), (if G.Adj p.1 p.2 then 1 else 0) =
              ((X ×ˢ (Finset.univ \ X)).filter fun p => G.Adj p.1 p.2).card := by
            rw [Finset.card_eq_sum_ones, Finset.sum_filter]
          rw [h1]
          refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
          · rintro ⟨u, v⟩ hp
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ, true_and] at hp
            exact Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hp.2, u, hp.1.1, v, hp.1.2, rfl⟩
          · rintro ⟨u1, v1⟩ hp1 ⟨u2, v2⟩ hp2 heq
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ, true_and] at hp1 hp2
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rfl
            · exact (hp1.1.2 hp2.1.1).elim
          · intro e he
            obtain ⟨heG, u, hu, v, hv, rfl⟩ := Finset.mem_filter.mp he
            exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩,
              SimpleGraph.mem_edgeFinset.mp heG⟩, rfl⟩
        rw [hsum_deg, hsplit, hin, hout]
      have hsum2 : ∑ u ∈ X, G.degree u = 2 * X.card := by
        rw [Finset.sum_congr rfl fun u _ => hdeg u, Finset.sum_const, smul_eq_mul, mul_comm]
      omega
    -- Double count crossing edges: 2 * crossingEdges G P = ∑ X ∈ P.parts, cut(X).card
    have hdouble : ∑ X ∈ P.parts, (G.edgeFinset.filter fun e => ∃ u ∈ X, ∃ v ∉ X, e = s(u, v)).card =
        2 * crossingEdges G P := by
      unfold crossingEdges
      set CE := G.edgeFinset.filter fun e => ¬ ∃ X ∈ P.parts, ∀ v ∈ e, v ∈ X
      have hfib : ∀ X ∈ P.parts,
          (G.edgeFinset.filter fun e => ∃ u ∈ X, ∃ v ∉ X, e = s(u, v)) =
            CE.filter fun e => ∃ u ∈ X, u ∈ e := fun X hX => by
        ext e; simp only [Finset.mem_filter, CE]
        constructor
        · rintro ⟨heG, u, hu, v, hv, rfl⟩
          refine ⟨⟨heG, ?_⟩, u, hu, Sym2.mem_mk_left u v⟩
          rintro ⟨Y, hY, hYuv⟩
          have huY := hYuv u (Sym2.mem_mk_left u v)
          have hvY := hYuv v (Sym2.mem_mk_right u v)
          have hXY : X = Y := by
            by_contra hne
            exact Finset.disjoint_left.mp (P.disjoint hX hY hne) hu huY
          exact hv (hXY ▸ hvY)
        · rintro ⟨⟨heG, hcross⟩, u, hu, hue⟩
          obtain ⟨v, rfl⟩ := Sym2.mem_iff_exists.mp hue
          refine ⟨heG, u, hu, v, fun hvX => hcross ⟨X, hX, fun w hw => ?_⟩, rfl⟩
          rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
      rw [Finset.sum_congr rfl fun X hX => by rw [hfib X hX, Finset.card_eq_sum_ones, Finset.sum_filter]]
      rw [Finset.sum_comm]
      have htwo : ∀ e ∈ CE, (∑ X ∈ P.parts, if ∃ u ∈ X, u ∈ e then 1 else 0) = 2 := fun e he => by
        obtain ⟨heG, hcross⟩ := Finset.mem_filter.mp he
        have he' : s(e.out.1, e.out.2) = e := e.out_eq
        have hadj : G.Adj e.out.1 e.out.2 :=
          (SimpleGraph.mem_edgeFinset.trans G.mem_edgeSet).mp (by rwa [he'])
        obtain ⟨X1, hX1, hu1⟩ := P.exists_mem (Finset.mem_univ e.out.1)
        obtain ⟨X2, hX2, hu2⟩ := P.exists_mem (Finset.mem_univ e.out.2)
        have hX12 : X1 ≠ X2 := by
          intro h; subst h
          refine hcross ⟨X1, hX1, fun w hw => ?_⟩
          rw [← he'] at hw
          rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
        have hset : (P.parts.filter fun X => ∃ u ∈ X, u ∈ e) = {X1, X2} := by
          ext X; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hX, u, huX, hue⟩
            rw [← he'] at hue
            rcases Sym2.mem_iff.mp hue with rfl | rfl
            · left; by_contra hne; exact Finset.disjoint_left.mp (P.disjoint hX hX1 hne) huX hu1
            · right; by_contra hne; exact Finset.disjoint_left.mp (P.disjoint hX hX2 hne) huX hu2
          · rintro (rfl | rfl)
            · exact ⟨hX1, e.out.1, hu1, by have h := Sym2.mem_mk_left e.out.1 e.out.2; rwa [he'] at h⟩
            · exact ⟨hX2, e.out.2, hu2, by have h := Sym2.mem_mk_right e.out.1 e.out.2; rwa [he'] at h⟩
        rw [← Finset.sum_filter, hset, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_pair hX12]
      rw [Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul, mul_comm]
    have hsum_ge : 2 * P.parts.card ≤ 2 * crossingEdges G P := by
      rw [← hdouble]
      calc 2 * P.parts.card = ∑ _X ∈ P.parts, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ _ := Finset.sum_le_sum hcut_ge2
    omega
  · by_cases hn6 : n = 6
    · -- n = 6: G^2 ≃ C6^2 (octahedron), which is NOT globally rigid!
      subst hn6
      exfalso
      obtain ⟨e, he⟩ := connected_two_regular_six_square hconn hdeg
      let H : SimpleGraph (Fin 6) := (square G).comap e
      have hH_adj : ∀ u v : Fin 6, H.Adj u v ↔ u ≠ v ∧ (u.val + 3) % 6 ≠ v.val := he
      have hH_GR : IsGloballyRigid H := by
        intro p q hp hlen u v
        have hp' : IsGeneric (p ∘ e.symm) := by
          have h1 : (fun c : Fin 6 × Fin 3 => (p ∘ e.symm) c.1 c.2) =
              (fun c : Fin 6 × Fin 3 => p c.1 c.2) ∘ (Equiv.prodCongr e.symm (Equiv.refl (Fin 3))) := rfl
          rw [IsGeneric, h1]
          exact hp.comp _ (Equiv.prodCongr e.symm (Equiv.refl (Fin 3))).injective
        have hlen' : ∀ a b, (square G).Adj a b → dist ((q ∘ e.symm) a) ((q ∘ e.symm) b) =
            dist ((p ∘ e.symm) a) ((p ∘ e.symm) b) := fun a b hab => by
          apply hlen (e.symm a) (e.symm b)
          simpa [H] using hab
        have hres := hGR (p ∘ e.symm) (q ∘ e.symm) hp' hlen' (e u) (e v)
        simpa using hres
      exact c6_not_globallyRigid H hH_adj hH_GR
    · -- n ≥ 7: |E(G^2)| ≤ 2n < 3n - 6, contradicting Asimow-Roth!
      exfalso
      have hn7 : 7 ≤ n := by omega
      obtain ⟨p, hp⟩ := exists_generic n
      have hker := finrank_ker_le_six_of_globallyRigid hn hGR hp
      have hrn := LinearMap.finrank_range_add_finrank_ker (rigMap (square G) p)
      have hdim : Module.finrank ℝ (Coords n) = 3 * n := by
        rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; ring
      have hrange_le : Module.finrank ℝ (LinearMap.range (rigMap (square G) p)) ≤ (square G).edgeFinset.card := by
        have hle := Submodule.finrank_le (LinearMap.range (rigMap (square G) p))
        rw [Module.finrank_pi, Fintype.card_coe] at hle
        exact hle
      have hdeg_sq : ∀ v : Fin n, (square G).degree v ≤ 4 := fun v => by
        have hsub : (square G).neighborFinset v ⊆
            G.neighborFinset v ∪ (G.neighborFinset v).biUnion (fun w => G.neighborFinset w \ {v}) := by
          intro u hu
          have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hu
          simp only [square, SimpleGraph.fromRel_adj] at hadj
          have hne : v ≠ u := hadj.1
          have hrel : G.Adj v u ∨ ∃ w, G.Adj v w ∧ G.Adj w u := by
            rcases hadj.2 with h | h
            · exact h
            · rcases h with h1 | ⟨w, hw1, hw2⟩
              · exact Or.inl h1.symm
              · exact Or.inr ⟨w, hw2.symm, hw1.symm⟩
          rw [Finset.mem_union, Finset.mem_biUnion]
          rcases hrel with h1 | ⟨w, hw1, hw2⟩
          · exact Or.inl ((G.mem_neighborFinset v u).mpr h1)
          · exact Or.inr ⟨w, (G.mem_neighborFinset v w).mpr hw1,
              Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset w u).mpr hw2, by simpa using hne.symm⟩⟩
        have h1 : (square G).degree v ≤ (G.neighborFinset v).card +
            ((G.neighborFinset v).biUnion fun w => G.neighborFinset w \ {v}).card :=
          (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have h2 : ((G.neighborFinset v).biUnion fun w => G.neighborFinset w \ {v}).card ≤
            ∑ w ∈ G.neighborFinset v, (G.neighborFinset w \ {v}).card := Finset.card_biUnion_le
        have h3 : ∀ w ∈ G.neighborFinset v, (G.neighborFinset w \ {v}).card ≤ 1 := fun w hw => by
          have hv_mem : v ∈ G.neighborFinset w := (G.mem_neighborFinset w v).mpr ((G.mem_neighborFinset v w).mp hw).symm
          have hcard : (G.neighborFinset w \ {v}).card = (G.neighborFinset w).card - 1 := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hv_mem), Finset.card_singleton]
          rw [hcard, SimpleGraph.card_neighborFinset_eq_degree, hdeg w]
        have h4 : (∑ w ∈ G.neighborFinset v, (G.neighborFinset w \ {v}).card) ≤ (G.neighborFinset v).card := by
          calc _ ≤ ∑ _w ∈ G.neighborFinset v, 1 := Finset.sum_le_sum h3
            _ = (G.neighborFinset v).card := by simp
        rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg v] at h1 h4
        omega
      have hedges : 2 * (square G).edgeFinset.card ≤ 4 * n := by
        rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
        calc ∑ v : Fin n, (square G).degree v ≤ ∑ _v : Fin n, 4 := Finset.sum_le_sum fun v _ => hdeg_sq v
          _ = 4 * n := by simp [mul_comm]
      omega

-- =========================================================================
-- MODULE 4: Piola-Stokes Zero-Degree Theorem on [-pi, pi]^d
-- =========================================================================

private lemma hasDerivAt_update {d : ℕ} (x : Fin d → ℝ) (j : Fin d) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Function.update x j s) (Pi.single (M := fun _ : Fin d => ℝ) j (1 : ℝ)) t := by
  have heq : (fun s : ℝ => Function.update x j s) = fun s => x + (s - x j) • Pi.single (M := fun _ : Fin d => ℝ) j (1 : ℝ) := by
    ext s k
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [hkj]
  rw [heq]
  have h1 : HasDerivAt (fun s : ℝ => s - x j) 1 t := (hasDerivAt_id t).sub_const (x j)
  have h2 := h1.smul_const (Pi.single (M := fun _ : Fin d => ℝ) j (1 : ℝ))
  have h3 := h2.const_add x
  simpa using h3

private lemma hasDerivAt_comp_update {d : ℕ} {g : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hg : DifferentiableAt ℝ g x) (j : Fin d) :
    HasDerivAt (fun s : ℝ => g (Function.update x j s)) (fderiv ℝ g x (Pi.single j 1)) (x j) := by
  have hg' : HasFDerivAt g (fderiv ℝ g x) (Function.update x j (x j)) := by
    simpa [Function.update_eq_self] using hg.hasFDerivAt
  exact hg'.comp_hasDerivAt (x j) (hasDerivAt_update x j (x j))

private lemma fderiv_update_periodic {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin d → ℝ) → E} (hf : Differentiable ℝ f)
    (hper : ∀ x (j : Fin d), f (Function.update x j (x j + 2 * Real.pi)) = f x)
    (x : Fin d → ℝ) (j : Fin d) :
    fderiv ℝ f (Function.update x j (x j + 2 * Real.pi)) = fderiv ℝ f x := by
  let T : (Fin d → ℝ) → (Fin d → ℝ) := fun y => y + (2 * Real.pi) • Pi.single j 1
  have hTeq : ∀ y, T y = Function.update y j (y j + 2 * Real.pi) := fun y => by
    ext k
    by_cases hkj : k = j
    · subst hkj; simp [T]
    · simp [T, hkj, Pi.single_eq_of_ne hkj]
  have hcomp : f ∘ T = f := funext fun y => by simp only [Function.comp_apply, hTeq, hper]
  have hT_d : HasFDerivAt T (ContinuousLinearMap.id ℝ (Fin d → ℝ)) x :=
    (hasFDerivAt_id x).add_const _
  have h1 : HasFDerivAt (f ∘ T) ((fderiv ℝ f (T x)).comp (ContinuousLinearMap.id ℝ (Fin d → ℝ))) x :=
    (hf (T x)).hasFDerivAt.comp x hT_d
  rw [hcomp] at h1
  have h2 := h1.unique (hf x).hasFDerivAt
  simpa [hTeq] using h2

private lemma clairaut_fderiv {d : ℕ} {g : (Fin d → ℝ) → ℝ} (hg : ContDiff ℝ 2 g)
    (x : Fin d → ℝ) (j k : Fin d) :
    fderiv ℝ (fun y => fderiv ℝ g y (Pi.single j 1)) x (Pi.single k 1) =
    fderiv ℝ (fun y => fderiv ℝ g y (Pi.single k 1)) x (Pi.single j 1) := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x
  let evJ : ((Fin d → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)
  let evK : ((Fin d → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single k 1)
  have h1 : HasFDerivAt (fun y => fderiv ℝ g y (Pi.single j 1)) (evJ.comp (fderiv ℝ (fderiv ℝ g) x)) x :=
    (evJ.hasFDerivAt (x := fderiv ℝ g x)).comp x hdf.hasFDerivAt
  have h2 : HasFDerivAt (fun y => fderiv ℝ g y (Pi.single k 1)) (evK.comp (fderiv ℝ (fderiv ℝ g) x)) x :=
    (evK.hasFDerivAt (x := fderiv ℝ g x)).comp x hdf.hasFDerivAt
  rw [h1.fderiv, h2.fderiv]
  simp only [ContinuousLinearMap.comp_apply, evJ, evK, ContinuousLinearMap.apply_apply]
  have hsymm := (hg.contDiffAt (x := x)).isSymmSndFDerivAt (by simp [minSmoothness])
  exact hsymm (Pi.single k 1) (Pi.single j 1)

private lemma setIntegral_pi_Ioo_prod : ∀ (k : ℕ) (a b : ℝ) (_ : a ≤ b) (g : ℝ → ℝ) (_ : Continuous g),
    ∫ x in Set.pi Set.univ (fun _ : Fin k => Set.Ioo a b), (∏ i : Fin k, g (x i)) =
      (∫ t in a..b, g t) ^ k
  | 0, a, b, _, g, _ => by
    have hset : Set.pi Set.univ (fun _ : Fin 0 => Set.Ioo a b) = Set.univ := by ext x; simp
    rw [hset]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, pow_zero]
    rw [MeasureTheory.setIntegral_const, MeasureTheory.Measure.real_def]
    have hvol : (MeasureTheory.volume : MeasureTheory.Measure (Fin 0 → ℝ)) Set.univ = 1 := by
      change (MeasureTheory.Measure.pi fun _ : Fin 0 => (MeasureTheory.volume : MeasureTheory.Measure ℝ)) Set.univ = 1
      rw [MeasureTheory.Measure.pi_univ]
      simp
    rw [hvol]
    simp
  | k + 1, a, b, hab, g, hg => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) (0 : Fin (k + 1))
    have hm := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) (0 : Fin (k + 1))
    let S1 : Set ℝ := Set.Ioo a b
    let Sk : Set (Fin k → ℝ) := Set.pi Set.univ (fun _ : Fin k => Set.Ioo a b)
    have hpre : e ⁻¹' (S1 ×ˢ Sk) = Set.pi Set.univ (fun _ : Fin (k + 1) => Set.Ioo a b) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_prod, S1, Sk, Set.mem_univ_pi, e,
        MeasurableEquiv.piFinSuccAbove_apply]
      constructor
      · rintro ⟨h0, hs⟩ i
        refine Fin.cases h0 (fun j => hs j) i
      · intro h
        exact ⟨h 0, fun j => h j.succ⟩
    rw [← hpre]
    have hmap : ∫ x in e ⁻¹' (S1 ×ˢ Sk), (∏ i : Fin (k + 1), g (x i)) =
        ∫ z in S1 ×ˢ Sk, (∏ i : Fin (k + 1), g ((e.symm z) i)) := by
      have h1 := MeasureTheory.setIntegral_map_equiv e
        (fun z => ∏ i : Fin (k + 1), g ((e.symm z) i)) (S1 ×ˢ Sk) (μ := MeasureTheory.volume)
      rw [hm.map_eq] at h1
      rw [h1]
      refine MeasureTheory.setIntegral_congr_fun (by
        rw [hpre]; exact MeasurableSet.univ_pi fun _ => measurableSet_Ioo) fun x _ => ?_
      simp
    rw [hmap]
    have hprod : (fun z : ℝ × (Fin k → ℝ) => ∏ i : Fin (k + 1), g ((e.symm z) i)) =
        fun z => g z.1 * ∏ j : Fin k, g (z.2 j) := by
      ext ⟨t, y⟩
      rw [Fin.prod_univ_succ]
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have hvol_prod : (MeasureTheory.volume : MeasureTheory.Measure (ℝ × (Fin k → ℝ))) =
        MeasureTheory.volume.prod MeasureTheory.volume := rfl
    rw [hprod, hvol_prod,
      MeasureTheory.setIntegral_prod_mul g (fun y : Fin k → ℝ => ∏ j : Fin k, g (y j)) S1 Sk,
      MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le hab,
      setIntegral_pi_Ioo_prod k a b hab g hg, pow_succ']

private lemma setIntegral_pderiv_box_eq_zero {m : ℕ} (j : Fin (m + 1))
    (F dF : (Fin (m + 1) → ℝ) → ℝ)
    (hderiv : ∀ x, HasDerivAt (fun t => F (Function.update x j t)) (dF x) (x j))
    (hdF_cont : Continuous dF)
    (hper : ∀ x, F (Function.update x j Real.pi) = F (Function.update x j (-Real.pi))) :
    ∫ x in Set.pi Set.univ (fun _ : Fin (m + 1) => Set.Icc (-Real.pi) Real.pi), dF x = 0 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j
  have hm := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j
  let I : Set ℝ := Set.Icc (-Real.pi) Real.pi
  let Qm : Set (Fin m → ℝ) := Set.pi Set.univ (fun _ : Fin m => I)
  let Q : Set (Fin (m + 1) → ℝ) := Set.pi Set.univ (fun _ : Fin (m + 1) => I)
  have hpre : e ⁻¹' (I ×ˢ Qm) = Q := by
    ext x
    simp only [Set.mem_preimage, Set.mem_prod, I, Qm, Q, Set.mem_univ_pi, e,
      MeasurableEquiv.piFinSuccAbove_apply]
    constructor
    · rintro ⟨hj, hs⟩ i
      by_cases hij : i = j
      · rw [hij]; exact hj
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
        exact hs k
    · intro h; exact ⟨h j, fun k => h (j.succAbove k)⟩
  have hmap : ∫ x in Q, dF x = ∫ z in I ×ˢ Qm, dF (e.symm z) := by
    rw [← hpre]
    have h1 := MeasureTheory.setIntegral_map_equiv e (fun z => dF (e.symm z)) (I ×ˢ Qm)
      (μ := MeasureTheory.volume)
    rw [hm.map_eq] at h1
    rw [h1]
    refine MeasureTheory.setIntegral_congr_fun (by
      rw [hpre]; exact MeasurableSet.univ_pi fun _ => measurableSet_Icc) fun x _ => by simp
  rw [hmap]
  have he_symm_cont : Continuous (fun z : ℝ × (Fin m → ℝ) => dF (e.symm z)) := by
    refine hdF_cont.comp (continuous_pi fun i => ?_)
    by_cases hij : i = j
    · rw [hij]
      have : (fun z : ℝ × (Fin m → ℝ) => e.symm z j) = Prod.fst := by
        ext ⟨t, y⟩; simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      rw [this]; exact continuous_fst
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
      have : (fun z : ℝ × (Fin m → ℝ) => e.symm z (j.succAbove k)) = fun z => z.2 k := by
        ext ⟨t, y⟩; simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      rw [this]; exact (continuous_apply k).comp continuous_snd
  have hint : MeasureTheory.Integrable (fun z : ℝ × (Fin m → ℝ) => dF (e.symm z))
      ((MeasureTheory.volume.restrict I).prod (MeasureTheory.volume.restrict Qm)) := by
    rw [MeasureTheory.Measure.prod_restrict]
    exact he_symm_cont.continuousOn.integrableOn_compact
      (isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc))
  have hvol_prod : (MeasureTheory.volume : MeasureTheory.Measure (ℝ × (Fin m → ℝ))) =
      MeasureTheory.volume.prod MeasureTheory.volume := rfl
  rw [hvol_prod, ← MeasureTheory.Measure.prod_restrict, MeasureTheory.integral_prod_symm _ hint]
  refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun y _ => ?_
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  let x0 : Fin (m + 1) → ℝ := e.symm (0, y)
  have hupd : ∀ t : ℝ, e.symm (t, y) = Function.update x0 j t := fun t => by
    ext i
    by_cases hij : i = j
    · rw [hij]; simp [e, x0, MeasurableEquiv.piFinSuccAbove_symm_apply]
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
      simp [e, x0, MeasurableEquiv.piFinSuccAbove_symm_apply]
  have hcont_line : Continuous (fun t : ℝ => dF (Function.update x0 j t)) :=
    (he_symm_cont.comp (continuous_id.prodMk continuous_const : Continuous fun t : ℝ => (t, y))).congr
      fun t => by dsimp only [Function.comp_apply, id_eq]; rw [hupd t]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => F (Function.update x0 j t))
    (f' := fun t => dF (Function.update x0 j t))
    (a := -Real.pi) (b := Real.pi)
    (fun t _ => by
      have hd := hderiv (Function.update x0 j t)
      have hupd2 : (fun s => F (Function.update (Function.update x0 j t) j s)) =
          fun s => F (Function.update x0 j s) := funext fun s => by simp
      rw [hupd2, Function.update_self] at hd
      exact hd)
    (hcont_line.intervalIntegrable _ _)
  have h1 : (∫ t in (-Real.pi)..Real.pi, dF (e.symm (t, y))) =
      ∫ t in (-Real.pi)..Real.pi, dF (Function.update x0 j t) := by
    refine intervalIntegral.integral_congr fun t _ => by rw [hupd t]
  rw [h1, hftc, hper x0, sub_self]

private def cofactorA {d : ℕ} (i0 : Fin d) (J : (Fin d → ℝ) → Fin d → Fin d → ℝ)
    (θ : Fin d → ℝ) (j : Fin d) : ℝ :=
  ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin d))).filter (fun σ => σ i0 = j),
    (Equiv.Perm.sign σ : ℝ) * ∏ i ∈ Finset.univ.erase i0, J θ i (σ i)

private lemma laplace_zero {d : ℕ} (i0 : Fin d) (J : (Fin d → ℝ) → Fin d → Fin d → ℝ)
    (θ : Fin d → ℝ) :
    ∑ j : Fin d, J θ i0 j * cofactorA i0 J θ j = (Matrix.of (J θ)).det := by
  have h1 : ∑ j : Fin d, J θ i0 j * cofactorA i0 J θ j =
      ∑ j : Fin d, ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin d) => σ i0 = j),
        (Equiv.Perm.sign σ : ℝ) * (J θ i0 (σ i0) * ∏ i ∈ Finset.univ.erase i0, J θ i (σ i)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [cofactorA, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    rw [(Finset.mem_filter.mp hσ).2]; ring
  rw [h1, Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
  rw [← Matrix.det_transpose, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.mul_prod_erase Finset.univ (fun i => J θ i (σ i)) (Finset.mem_univ i0)]
  simp [Units.smul_def, zsmul_eq_mul]

private lemma laplace_ne {d : ℕ} (i0 : Fin d) (J : (Fin d → ℝ) → Fin d → Fin d → ℝ)
    (θ : Fin d → ℝ) {m : Fin d} (hm : m ≠ i0) :
    ∑ j : Fin d, J θ m j * cofactorA i0 J θ j = 0 := by
  have h1 : ∑ j : Fin d, J θ m j * cofactorA i0 J θ j =
      ∑ j : Fin d, ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin d) => σ i0 = j),
        (Equiv.Perm.sign σ : ℝ) * (J θ m (σ i0) * ∏ i ∈ Finset.univ.erase i0, J θ i (σ i)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [cofactorA, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    rw [(Finset.mem_filter.mp hσ).2]; ring
  rw [h1, Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
  let M : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i k => if i = i0 then J θ m k else J θ i k
  have hdetM : M.det = 0 := Matrix.det_zero_of_row_eq hm (by ext k; simp [M, hm])
  rw [← hdetM, ← Matrix.det_transpose, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hprod : ∏ i : Fin d, Mᵀ (σ i) i = J θ m (σ i0) * ∏ i ∈ Finset.univ.erase i0, J θ i (σ i) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i => Mᵀ (σ i) i) (Finset.mem_univ i0)]
    simp only [M, Matrix.transpose_apply, Matrix.of_apply, ↓reduceIte]
    congr 1
    exact Finset.prod_congr rfl fun i hi => if_neg (Finset.mem_erase.mp hi).1
  rw [hprod]
  simp [Units.smul_def, zsmul_eq_mul]

private lemma piola_div_zero {d : ℕ} (i0 : Fin d)
    (f : (Fin d → ℝ) → (Fin d → ℝ)) (hf_smooth : ContDiff ℝ 2 f) (θ : Fin d → ℝ) :
    let J : (Fin d → ℝ) → Fin d → Fin d → ℝ := fun x i j => fderiv ℝ (fun y => f y i) x (Pi.single j 1)
    ∑ j : Fin d,
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin d) => σ i0 = j),
        (Equiv.Perm.sign σ : ℝ) *
          ∑ m ∈ Finset.univ.erase i0,
            (∏ i ∈ (Finset.univ.erase i0).erase m, J θ i (σ i)) *
              fderiv ℝ (fun x => J x m (σ m)) θ (Pi.single j 1) = 0 := by
  intro J
  have h1 : ∑ j : Fin d,
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin d) => σ i0 = j),
        (Equiv.Perm.sign σ : ℝ) *
          ∑ m ∈ Finset.univ.erase i0,
            (∏ i ∈ (Finset.univ.erase i0).erase m, J θ i (σ i)) *
              fderiv ℝ (fun x => J x m (σ m)) θ (Pi.single j 1) =
      ∑ σ : Equiv.Perm (Fin d), ∑ m ∈ Finset.univ.erase i0,
        (Equiv.Perm.sign σ : ℝ) *
          ((∏ i ∈ (Finset.univ.erase i0).erase m, J θ i (σ i)) *
            fderiv ℝ (fun x => J x m (σ m)) θ (Pi.single (σ i0) 1)) := by
    have hrewrite : ∑ j : Fin d,
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin d) => σ i0 = j),
          (Equiv.Perm.sign σ : ℝ) *
            ∑ m ∈ Finset.univ.erase i0,
              (∏ i ∈ (Finset.univ.erase i0).erase m, J θ i (σ i)) *
                fderiv ℝ (fun x => J x m (σ m)) θ (Pi.single j 1) =
        ∑ j : Fin d, ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin d) => σ i0 = j),
          ∑ m ∈ Finset.univ.erase i0,
            (Equiv.Perm.sign σ : ℝ) *
              ((∏ i ∈ (Finset.univ.erase i0).erase m, J θ i (σ i)) *
                fderiv ℝ (fun x => J x m (σ m)) θ (Pi.single (σ i0) 1)) := by
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun σ hσ => ?_
      rw [(Finset.mem_filter.mp hσ).2, Finset.mul_sum]
    rw [hrewrite, Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_eq_zero fun m hm => ?_
  have hmi0 : m ≠ i0 := (Finset.mem_erase.mp hm).1
  let g : Equiv.Perm (Fin d) → ℝ := fun σ =>
    (Equiv.Perm.sign σ : ℝ) *
      ((∏ i ∈ (Finset.univ.erase i0).erase m, J θ i (σ i)) *
        fderiv ℝ (fun x => J x m (σ m)) θ (Pi.single (σ i0) 1))
  have hneg : ∀ σ : Equiv.Perm (Fin d), g (σ * Equiv.swap i0 m) = - g σ := fun σ => by
    dsimp only [g]
    have hsign : (Equiv.Perm.sign (σ * Equiv.swap i0 m) : ℝ) = -(Equiv.Perm.sign σ : ℝ) := by
      rw [map_mul, Equiv.Perm.sign_swap hmi0.symm]; simp
    have h0 : (σ * Equiv.swap i0 m) i0 = σ m := by simp [Equiv.Perm.mul_apply]
    have hm' : (σ * Equiv.swap i0 m) m = σ i0 := by simp [Equiv.Perm.mul_apply]
    have hprod : ∏ i ∈ (Finset.univ.erase i0).erase m, J θ i ((σ * Equiv.swap i0 m) i) =
        ∏ i ∈ (Finset.univ.erase i0).erase m, J θ i (σ i) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have him : i ≠ m := (Finset.mem_erase.mp hi).1
      have hii0 : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hii0 him]
    have hfm : ContDiff ℝ 2 (fun x => f x m) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) m).contDiff.comp hf_smooth
    have hcl : fderiv ℝ (fun x => J x m (σ i0)) θ (Pi.single (σ m) 1) =
        fderiv ℝ (fun x => J x m (σ m)) θ (Pi.single (σ i0) 1) :=
      clairaut_fderiv hfm θ (σ i0) (σ m)
    rw [hsign, h0, hm', hprod, hcl]; ring
  have hsum_neg : ∑ σ : Equiv.Perm (Fin d), g σ = - ∑ σ : Equiv.Perm (Fin d), g σ := by
    have heq := Equiv.sum_comp (Equiv.mulRight (Equiv.swap i0 m)) g
    calc ∑ σ : Equiv.Perm (Fin d), g σ
        = ∑ σ : Equiv.Perm (Fin d), g (σ * Equiv.swap i0 m) := heq.symm
      _ = ∑ σ : Equiv.Perm (Fin d), - g σ := Finset.sum_congr rfl fun σ _ => hneg σ
      _ = - ∑ σ : Equiv.Perm (Fin d), g σ := Finset.sum_neg_distrib (f := g)
  linarith

private lemma hasDerivAt_torusG {c : ℕ}
    (f : (Fin (5 * (c + 1)) → ℝ) → (Fin (5 * (c + 1)) → ℝ))
    (h : (Fin (5 * (c + 1)) → ℝ) → (Fin (c + 1) → ℝ))
    (hf_diff : Differentiable ℝ f) (hh_diff : Differentiable ℝ h)
    (hunit : ∀ θ (r : Fin (c + 1)),
      (h θ r) ^ 2 + (f θ ⟨5 * r.val + 3, by omega⟩) ^ 2 + (f θ ⟨5 * r.val + 4, by omega⟩) ^ 2 = 1)
    {ε : ℝ} (hε_le : ε ≤ 1 / 8)
    (ψ α χ : ℝ → ℝ)
    (hψ_smooth : ContDiff ℝ 2 ψ) (hψ_zero : ∀ t, ε ≤ |t| → ψ t = 0)
    (hα_deriv : ∀ t, HasDerivAt α (ψ t) t)
    (hχ_smooth : ContDiff ℝ 2 χ)
    (hχ_deriv_near : ∀ t, |t - 1| < 1 / 2 → HasDerivAt χ 0 t)
    (hχ_deriv_far : ∀ t, 3 / 4 < |t - 1| → HasDerivAt χ 0 t)
    (θ : Fin (5 * (c + 1)) → ℝ) (j : Fin (5 * (c + 1))) :
    let d := 5 * (c + 1)
    let i0 : Fin d := ⟨0, by omega⟩
    let J : (Fin d → ℝ) → Fin d → Fin d → ℝ := fun x i k => fderiv ℝ (fun y => f y i) x (Pi.single k 1)
    let ω : (Fin d → ℝ) → ℝ := fun x => (∏ i : Fin d, ψ (f x i)) * (∏ r : Fin (c + 1), χ (h x r))
    let G : (Fin d → ℝ) → ℝ := fun x =>
      α (f x i0) * (∏ i ∈ Finset.univ.erase i0, ψ (f x i)) * (∏ r : Fin (c + 1), χ (h x r))
    HasDerivAt (fun t => G (Function.update θ j t))
      (ω θ * J θ i0 j +
        ∑ m ∈ Finset.univ.erase i0,
          (α (f θ i0) * ((∏ i ∈ (Finset.univ.erase i0).erase m, ψ (f θ i)) * deriv ψ (f θ m)) *
            (∏ r : Fin (c + 1), χ (h θ r))) * J θ m j) (θ j) := by
  intro d i0 J ω G
  have hf_d : ∀ i, HasDerivAt (fun t => f (Function.update θ j t) i) (J θ i j) (θ j) := fun i =>
    hasDerivAt_comp_update
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).differentiableAt.comp θ (hf_diff θ)) j
  have hh_d : ∀ r, HasDerivAt (fun t => h (Function.update θ j t) r)
      (fderiv ℝ (fun x => h x r) θ (Pi.single j 1)) (θ j) := fun r =>
    hasDerivAt_comp_update
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (c + 1) => ℝ) r).differentiableAt.comp θ (hh_diff θ)) j
  have h1 : HasDerivAt (fun t => α (f (Function.update θ j t) i0)) (ψ (f θ i0) * J θ i0 j) (θ j) := by
    have ha' : HasDerivAt α (ψ (f θ i0)) (f (Function.update θ j (θ j)) i0) := by
      simpa [Function.update_eq_self] using hα_deriv (f θ i0)
    exact ha'.comp (θ j) (hf_d i0)
  have h2 : HasDerivAt (fun t => ∏ i ∈ Finset.univ.erase i0, ψ (f (Function.update θ j t) i))
      (∑ m ∈ Finset.univ.erase i0, (∏ i ∈ (Finset.univ.erase i0).erase m, ψ (f θ i)) * (deriv ψ (f θ m) * J θ m j)) (θ j) := by
    have hp := HasDerivAt.fun_finsetProd (u := Finset.univ.erase i0) fun i _ => by
      have hψ' : HasDerivAt ψ (deriv ψ (f θ i)) (f (Function.update θ j (θ j)) i) := by
        simpa [Function.update_eq_self] using (hψ_smooth.differentiable (by norm_num) (f θ i)).hasDerivAt
      exact hψ'.comp (θ j) (hf_d i)
    simpa [smul_eq_mul, Function.update_eq_self] using hp
  have h3 : HasDerivAt (fun t => ∏ r : Fin (c + 1), χ (h (Function.update θ j t) r))
      (∑ r : Fin (c + 1), (∏ r' ∈ Finset.univ.erase r, χ (h θ r')) *
        (deriv χ (h θ r) * fderiv ℝ (fun x => h x r) θ (Pi.single j 1))) (θ j) := by
    have hp := HasDerivAt.fun_finsetProd (u := Finset.univ) fun r _ => by
      have hχ' : HasDerivAt χ (deriv χ (h θ r)) (h (Function.update θ j (θ j)) r) := by
        simpa [Function.update_eq_self] using (hχ_smooth.differentiable (by norm_num) (h θ r)).hasDerivAt
      exact hχ'.comp (θ j) (hh_d r)
    simpa [smul_eq_mul, Function.update_eq_self] using hp
  have hmul := (h1.fun_mul h2).fun_mul h3
  have hchi_term_zero :
      (α (f θ i0) * ∏ i ∈ Finset.univ.erase i0, ψ (f θ i)) *
        (∑ r : Fin (c + 1), (∏ r' ∈ Finset.univ.erase r, χ (h θ r')) *
          (deriv χ (h θ r) * fderiv ℝ (fun x => h x r) θ (Pi.single j 1))) = 0 := by
    by_cases hsmall : ∀ i ∈ Finset.univ.erase i0, |f θ i| < ε
    · suffices ∀ r : Fin (c + 1), deriv χ (h θ r) = 0 by simp [this]
      intro r
      have h3ne : (⟨5 * r.val + 3, by omega⟩ : Fin d) ≠ i0 := by
        intro heq; have := congrArg Fin.val heq; dsimp [i0] at this; omega
      have h4ne : (⟨5 * r.val + 4, by omega⟩ : Fin d) ≠ i0 := by
        intro heq; have := congrArg Fin.val heq; dsimp [i0] at this; omega
      have h3lt : |f θ ⟨5 * r.val + 3, by omega⟩| < ε := hsmall _ (Finset.mem_erase.mpr ⟨h3ne, Finset.mem_univ _⟩)
      have h4lt : |f θ ⟨5 * r.val + 4, by omega⟩| < ε := hsmall _ (Finset.mem_erase.mpr ⟨h4ne, Finset.mem_univ _⟩)
      have hu := hunit θ r
      have hsq3 : (f θ ⟨5 * r.val + 3, by omega⟩) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
        rw [← sq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg (f θ ⟨5 * r.val + 3, by omega⟩)]) (h3lt.le.trans hε_le)
      have hsq4 : (f θ ⟨5 * r.val + 4, by omega⟩) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
        rw [← sq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg (f θ ⟨5 * r.val + 4, by omega⟩)]) (h4lt.le.trans hε_le)
      have hsq_lb : (3 / 4 : ℝ) ^ 2 < (h θ r) ^ 2 := by linarith
      have hsq_ub : (h θ r) ^ 2 ≤ 1 := by
        nlinarith [sq_nonneg (f θ ⟨5 * r.val + 3, by omega⟩), sq_nonneg (f θ ⟨5 * r.val + 4, by omega⟩)]
      by_cases hpos : 0 ≤ h θ r
      · have hgt : 3 / 4 < h θ r := by nlinarith
        have hle : h θ r ≤ 1 := by nlinarith
        exact (hχ_deriv_near (h θ r) (by rw [abs_lt]; constructor <;> linarith)).deriv
      · have hlt : h θ r < -(3 / 4) := by nlinarith
        exact (hχ_deriv_far (h θ r) (by rw [lt_abs]; right; linarith)).deriv
    · push Not at hsmall
      obtain ⟨i, hi, hbig⟩ := hsmall
      have hprod0 : ∏ k ∈ Finset.univ.erase i0, ψ (f θ k) = 0 :=
        Finset.prod_eq_zero hi (hψ_zero _ hbig)
      simp [hprod0]
  have hder_eq :
      ω θ * J θ i0 j +
        ∑ m ∈ Finset.univ.erase i0,
          (α (f θ i0) * ((∏ i ∈ (Finset.univ.erase i0).erase m, ψ (f θ i)) * deriv ψ (f θ m)) *
            (∏ r : Fin (c + 1), χ (h θ r))) * J θ m j =
      (ψ (f θ i0) * J θ i0 j * (∏ i ∈ Finset.univ.erase i0, ψ (f θ i)) +
       α (f θ i0) * ∑ m ∈ Finset.univ.erase i0,
         (∏ i ∈ (Finset.univ.erase i0).erase m, ψ (f θ i)) * (deriv ψ (f θ m) * J θ m j)) *
      (∏ r : Fin (c + 1), χ (h θ r)) +
      (α (f θ i0) * ∏ i ∈ Finset.univ.erase i0, ψ (f θ i)) *
        (∑ r : Fin (c + 1), (∏ r' ∈ Finset.univ.erase r, χ (h θ r')) *
          (deriv χ (h θ r) * fderiv ℝ (fun x => h x r) θ (Pi.single j 1))) := by
    simp only [ω]
    have hprod_merge : ψ (f θ i0) * ∏ i ∈ Finset.univ.erase i0, ψ (f θ i) = ∏ i : Fin d, ψ (f θ i) :=
      Finset.mul_prod_erase Finset.univ (fun i => ψ (f θ i)) (Finset.mem_univ i0)
    have hsum_eq : (α (f θ i0) * ∑ m ∈ Finset.univ.erase i0,
        (∏ i ∈ (Finset.univ.erase i0).erase m, ψ (f θ i)) * (deriv ψ (f θ m) * J θ m j)) *
        (∏ r : Fin (c + 1), χ (h θ r)) =
      ∑ m ∈ Finset.univ.erase i0,
        (α (f θ i0) * ((∏ i ∈ (Finset.univ.erase i0).erase m, ψ (f θ i)) * deriv ψ (f θ m)) *
          (∏ r : Fin (c + 1), χ (h θ r))) * J θ m j := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [hchi_term_zero, add_zero, add_mul, hsum_eq]
    congr 1
    calc (∏ i : Fin d, ψ (f θ i)) * (∏ r : Fin (c + 1), χ (h θ r)) * J θ i0 j
        = (ψ (f θ i0) * ∏ i ∈ Finset.univ.erase i0, ψ (f θ i)) * (∏ r : Fin (c + 1), χ (h θ r)) * J θ i0 j := by
            rw [hprod_merge]
      _ = ψ (f θ i0) * J θ i0 j * (∏ i ∈ Finset.univ.erase i0, ψ (f θ i)) * (∏ r : Fin (c + 1), χ (h θ r)) := by ring
  rw [hder_eq]
  simpa only [Function.update_eq_self] using hmul

private lemma torus_pullback_integral_zero {c : ℕ}
    (f : (Fin (5 * (c + 1)) → ℝ) → (Fin (5 * (c + 1)) → ℝ))
    (h : (Fin (5 * (c + 1)) → ℝ) → (Fin (c + 1) → ℝ))
    (hf_smooth : ContDiff ℝ 2 f)
    (hh_smooth : ContDiff ℝ 2 h)
    (hf_per : ∀ θ (j : Fin (5 * (c + 1))), f (Function.update θ j (θ j + 2 * Real.pi)) = f θ)
    (hh_per : ∀ θ (j : Fin (5 * (c + 1))), h (Function.update θ j (θ j + 2 * Real.pi)) = h θ)
    (hunit : ∀ θ (r : Fin (c + 1)),
      (h θ r) ^ 2 + (f θ ⟨5 * r.val + 3, by omega⟩) ^ 2 + (f θ ⟨5 * r.val + 4, by omega⟩) ^ 2 = 1)
    {ε : ℝ} (hε_le : ε ≤ 1 / 8)
    (ψ α χ : ℝ → ℝ)
    (hψ_smooth : ContDiff ℝ 2 ψ) (hψ_zero : ∀ t, ε ≤ |t| → ψ t = 0)
    (hα_deriv : ∀ t, HasDerivAt α (ψ t) t)
    (hχ_smooth : ContDiff ℝ 2 χ)
    (hχ_deriv_near : ∀ t, |t - 1| < 1 / 2 → HasDerivAt χ 0 t)
    (hχ_deriv_far : ∀ t, 3 / 4 < |t - 1| → HasDerivAt χ 0 t) :
    let d := 5 * (c + 1)
    let J : (Fin d → ℝ) → Fin d → Fin d → ℝ := fun θ i j => fderiv ℝ (fun x => f x i) θ (Pi.single j 1)
    let ω : (Fin d → ℝ) → ℝ := fun θ => (∏ i : Fin d, ψ (f θ i)) * (∏ r : Fin (c + 1), χ (h θ r))
    ∫ θ in Set.pi Set.univ (fun _ : Fin d => Set.Icc (-Real.pi) Real.pi), ω θ * (Matrix.of (J θ)).det = 0 := by
  intro d J ω
  have hd_pos : 0 < d := by dsimp [d]; omega
  let i0 : Fin d := ⟨0, hd_pos⟩
  have hf_diff : Differentiable ℝ f := hf_smooth.differentiable (by norm_num)
  have hh_diff : Differentiable ℝ h := hh_smooth.differentiable (by norm_num)
  have hf_cont : Continuous f := hf_smooth.continuous
  have hh_cont : Continuous h := hh_smooth.continuous
  have hψ_cont : Continuous ψ := hψ_smooth.continuous
  have hχ_cont : Continuous χ := hχ_smooth.continuous
  have hα_cont : Continuous α := continuous_iff_continuousAt.mpr fun t => (hα_deriv t).continuousAt
  have hJ_eq_fderiv : ∀ θ i j, J θ i j = (fderiv ℝ f θ (Pi.single j 1)) i := fun θ i j => by
    have h1 : HasFDerivAt (fun x => f x i)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).comp (fderiv ℝ f θ)) θ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).hasFDerivAt.comp θ (hf_diff θ).hasFDerivAt
    rw [show J θ i j = fderiv ℝ (fun x => f x i) θ (Pi.single j 1) from rfl, h1.fderiv]
    rfl
  have hJ_c1 : ∀ i j, ContDiff ℝ 1 (fun θ => J θ i j) := fun i j => by
    have hfi : ContDiff ℝ 2 (fun x => f x i) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).contDiff.comp hf_smooth
    exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).contDiff.comp (hfi.fderiv_right (m := 1) (by norm_num))
  have hJ_cont : ∀ i j, Continuous (fun θ => J θ i j) := fun i j => (hJ_c1 i j).continuous
  let G : (Fin d → ℝ) → ℝ := fun θ =>
    α (f θ i0) * (∏ i ∈ Finset.univ.erase i0, ψ (f θ i)) * (∏ r : Fin (c + 1), χ (h θ r))
  let A : (Fin d → ℝ) → Fin d → ℝ := cofactorA i0 J
  let dA : (Fin d → ℝ) → Fin d → ℝ := fun θ j =>
    ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin d) => σ i0 = j),
      (Equiv.Perm.sign σ : ℝ) *
        ∑ m ∈ Finset.univ.erase i0,
          (∏ i ∈ (Finset.univ.erase i0).erase m, J θ i (σ i)) *
            fderiv ℝ (fun x => J x m (σ m)) θ (Pi.single j 1)
  have hdA_deriv : ∀ θ j, HasDerivAt (fun t => A (Function.update θ j t) j) (dA θ j) (θ j) := fun θ j => by
    refine HasDerivAt.fun_sum fun σ _ => ?_
    have hp := (HasDerivAt.fun_finsetProd (u := Finset.univ.erase i0) fun i _ =>
      hasDerivAt_comp_update ((hJ_c1 i (σ i)).differentiable (by norm_num) θ) j).const_mul (Equiv.Perm.sign σ : ℝ)
    simpa only [smul_eq_mul, Function.update_eq_self] using hp
  have hdA_cont : ∀ j, Continuous (fun θ => dA θ j) := fun j => by
    refine continuous_finsetSum _ fun σ _ => continuous_const.mul (continuous_finsetSum _ fun m _ =>
      (continuous_finsetProd _ fun i _ => hJ_cont i (σ i)).mul ?_)
    exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).continuous.comp ((hJ_c1 m (σ m)).continuous_fderiv (by norm_num))
  let dG : (Fin d → ℝ) → Fin d → ℝ := fun θ j =>
    ω θ * J θ i0 j +
    ∑ m ∈ Finset.univ.erase i0,
      (α (f θ i0) * ((∏ i ∈ (Finset.univ.erase i0).erase m, ψ (f θ i)) * deriv ψ (f θ m)) *
        (∏ r : Fin (c + 1), χ (h θ r))) * J θ m j
  have hdG_deriv : ∀ θ j, HasDerivAt (fun t => G (Function.update θ j t)) (dG θ j) (θ j) :=
    fun θ j => hasDerivAt_torusG f h hf_diff hh_diff hunit hε_le ψ α χ hψ_smooth hψ_zero hα_deriv
      hχ_smooth hχ_deriv_near hχ_deriv_far θ j
  have hdiv_eq : ∀ θ, ∑ j : Fin d, (dG θ j * A θ j + G θ * dA θ j) = ω θ * (Matrix.of (J θ)).det := fun θ => by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, piola_div_zero i0 f hf_smooth θ, mul_zero, add_zero]
    have hsplit : ∑ j : Fin d, dG θ j * A θ j =
        ω θ * (∑ j : Fin d, J θ i0 j * A θ j) +
        ∑ m ∈ Finset.univ.erase i0,
          (α (f θ i0) * ((∏ i ∈ (Finset.univ.erase i0).erase m, ψ (f θ i)) * deriv ψ (f θ m)) *
            (∏ r : Fin (c + 1), χ (h θ r))) * (∑ j : Fin d, J θ m j * A θ j) := by
      simp only [dG, add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => by ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit, laplace_zero i0 J θ]
    have hzero : ∑ m ∈ Finset.univ.erase i0,
        (α (f θ i0) * ((∏ i ∈ (Finset.univ.erase i0).erase m, ψ (f θ i)) * deriv ψ (f θ m)) *
          (∏ r : Fin (c + 1), χ (h θ r))) * (∑ j : Fin d, J θ m j * A θ j) = 0 :=
      Finset.sum_eq_zero fun m hm => by rw [laplace_ne i0 J θ (Finset.mem_erase.mp hm).1, mul_zero]
    rw [hzero, add_zero]
  have hG_cont : Continuous G :=
    ((hα_cont.comp ((continuous_apply i0).comp hf_cont)).mul
      (continuous_finsetProd _ fun i _ => hψ_cont.comp ((continuous_apply i).comp hf_cont))).mul
      (continuous_finsetProd _ fun r _ => hχ_cont.comp ((continuous_apply r).comp hh_cont))
  have hω_cont : Continuous ω :=
    (continuous_finsetProd _ fun i _ => hψ_cont.comp ((continuous_apply i).comp hf_cont)).mul
      (continuous_finsetProd _ fun r _ => hχ_cont.comp ((continuous_apply r).comp hh_cont))
  have hA_cont : ∀ j, Continuous (fun θ => A θ j) := fun j =>
    continuous_finsetSum _ fun σ _ => continuous_const.mul (continuous_finsetProd _ fun i _ => hJ_cont i (σ i))
  have hdG_cont : ∀ j, Continuous (fun θ => dG θ j) := fun j =>
    (hω_cont.mul (hJ_cont i0 j)).add (continuous_finsetSum _ fun m _ =>
      (((hα_cont.comp ((continuous_apply i0).comp hf_cont)).mul
        ((continuous_finsetProd _ fun i _ => hψ_cont.comp ((continuous_apply i).comp hf_cont)).mul
          ((hψ_smooth.continuous_deriv (by norm_num)).comp ((continuous_apply m).comp hf_cont)))).mul
        (continuous_finsetProd _ fun r _ => hχ_cont.comp ((continuous_apply r).comp hh_cont))).mul (hJ_cont m j))
  have hJ_per : ∀ x j i k, J (Function.update x j (x j + 2 * Real.pi)) i k = J x i k := fun x j i k => by
    rw [hJ_eq_fderiv, hJ_eq_fderiv, fderiv_update_periodic hf_diff hf_per x j]
  have hGA_per : ∀ x j,
      G (Function.update x j Real.pi) * A (Function.update x j Real.pi) j =
      G (Function.update x j (-Real.pi)) * A (Function.update x j (-Real.pi)) j := fun x j => by
    let x0 := Function.update x j (-Real.pi)
    have hupd : Function.update x j Real.pi = Function.update x0 j (x0 j + 2 * Real.pi) := by
      ext k
      rcases eq_or_ne k j with rfl | hkj
      · simp [x0]; ring
      · simp [x0, Function.update_of_ne hkj]
    rw [hupd]
    simp only [G, A, cofactorA, hf_per x0 j, hh_per x0 j, hJ_per x0 j]
    rfl
  let Q : Set (Fin d → ℝ) := Set.pi Set.univ (fun _ : Fin d => Set.Icc (-Real.pi) Real.pi)
  have hcongr : ∫ θ in Q, ω θ * (Matrix.of (J θ)).det =
      ∫ θ in Q, ∑ j : Fin d, (dG θ j * A θ j + G θ * dA θ j) :=
    MeasureTheory.setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Icc)
      fun θ _ => (hdiv_eq θ).symm
  rw [hcongr]
  have hQ_comp : IsCompact Q := isCompact_univ_pi fun _ => isCompact_Icc
  have hdiv_cont : ∀ j, Continuous (fun θ => dG θ j * A θ j + G θ * dA θ j) := fun j =>
    ((hdG_cont j).mul (hA_cont j)).add (hG_cont.mul (hdA_cont j))
  rw [MeasureTheory.integral_finsetSum Finset.univ fun j _ =>
    (hdiv_cont j).continuousOn.integrableOn_compact hQ_comp]
  refine Finset.sum_eq_zero fun j _ => ?_
  exact setIntegral_pderiv_box_eq_zero (m := 5 * c + 4) j
    (fun θ => G θ * A θ j) (fun θ => dG θ j * A θ j + G θ * dA θ j)
    (fun θ => by simpa only [Function.update_eq_self] using (hdG_deriv θ j).fun_mul (hdA_deriv θ j))
    (hdiv_cont j)
    (fun x => hGA_per x j)

theorem exists_second_zero_torus {c : ℕ}
    (f : (Fin (5 * (c + 1)) → ℝ) → (Fin (5 * (c + 1)) → ℝ))
    (h : (Fin (5 * (c + 1)) → ℝ) → (Fin (c + 1) → ℝ))
    (hf_smooth : ContDiff ℝ 2 f)
    (hh_smooth : ContDiff ℝ 2 h)
    (hf_per : ∀ θ (j : Fin (5 * (c + 1))), f (Function.update θ j (θ j + 2 * Real.pi)) = f θ)
    (hh_per : ∀ θ (j : Fin (5 * (c + 1))), h (Function.update θ j (θ j + 2 * Real.pi)) = h θ)
    (hf0 : f 0 = 0)
    (hh0 : ∀ r : Fin (c + 1), h 0 r = 1)
    (hunit : ∀ θ (r : Fin (c + 1)),
      (h θ r) ^ 2 + (f θ ⟨5 * r.val + 3, by omega⟩) ^ 2 + (f θ ⟨5 * r.val + 4, by omega⟩) ^ 2 = 1)
    (hJ0 : Function.Injective (fderiv ℝ f 0)) :
    ∃ θ : Fin (5 * (c + 1)) → ℝ, (∀ j, θ j ∈ Set.Ico (-Real.pi) Real.pi) ∧ θ ≠ 0 ∧
      f θ = 0 ∧ ∀ r : Fin (c + 1), h θ r = 1 := by
  by_contra hno
  push Not at hno
  have huniq : ∀ θ : Fin (5 * (c + 1)) → ℝ, (∀ j, θ j ∈ Set.Ico (-Real.pi) Real.pi) →
      f θ = 0 → (∀ r, h θ r = 1) → θ = 0 := by
    intro θ hI hfθ hhθ
    by_contra hne
    obtain ⟨r, hr⟩ := hno θ hI hne hfθ
    exact hr (hhθ r)
  let d := 5 * (c + 1)
  have hf_diff : Differentiable ℝ f := hf_smooth.differentiable (by norm_num)
  have hf_cont : Continuous f := hf_smooth.continuous
  have hh_cont : Continuous h := hh_smooth.continuous
  let J : (Fin d → ℝ) → Fin d → Fin d → ℝ := fun θ i j =>
    fderiv ℝ (fun x => f x i) θ (Pi.single j 1)
  have hJ_eq_fderiv : ∀ θ i j, J θ i j = (fderiv ℝ f θ (Pi.single j 1)) i := fun θ i j => by
    have h1 : HasFDerivAt (fun x => f x i)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).comp (fderiv ℝ f θ)) θ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).hasFDerivAt.comp θ (hf_diff θ).hasFDerivAt
    rw [show J θ i j = fderiv ℝ (fun x => f x i) θ (Pi.single j 1) from rfl, h1.fderiv]
    rfl
  have hJ_mat_eq : ∀ θ, Matrix.of (J θ) = LinearMap.toMatrix' (fderiv ℝ f θ).toLinearMap := fun θ => by
    ext i j
    simp [Matrix.of_apply, LinearMap.toMatrix'_apply, hJ_eq_fderiv]
  have hdet_eq : ∀ θ, (Matrix.of (J θ)).det = LinearMap.det (fderiv ℝ f θ).toLinearMap := fun θ => by
    rw [hJ_mat_eq, LinearMap.det_toMatrix']
  have hJ_c1 : ∀ i j, ContDiff ℝ 1 (fun θ => J θ i j) := fun i j => by
    have hfi : ContDiff ℝ 2 (fun x => f x i) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).contDiff.comp hf_smooth
    exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).contDiff.comp (hfi.fderiv_right (m := 1) (by norm_num))
  have hdet_cont : Continuous (fun θ => (Matrix.of (J θ)).det) :=
    Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => (hJ_c1 i j).continuous)
  have hJ0_bij : Function.Bijective (fderiv ℝ f 0).toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hJ0 |> fun hs => ⟨hJ0, hs⟩
  let eJ0 : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ) :=
    (LinearEquiv.ofBijective (fderiv ℝ f 0).toLinearMap hJ0_bij).toContinuousLinearEquiv
  have hstrict0 : HasStrictFDerivAt f (eJ0 : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) 0 :=
    hf_smooth.contDiffAt.hasStrictFDerivAt (by norm_num)
  let loc := hstrict0.toOpenPartialHomeomorph f
  have hdet0_ne : (Matrix.of (J 0)).det ≠ 0 := by
    rw [hdet_eq 0]
    have hmul : eJ0.symm.toLinearMap.comp (fderiv ℝ f 0).toLinearMap = LinearMap.id :=
      LinearMap.ext fun v => eJ0.symm_apply_apply v
    have hdet1 : LinearMap.det eJ0.symm.toLinearMap * LinearMap.det (fderiv ℝ f 0).toLinearMap = 1 := by
      rw [← LinearMap.det_comp, hmul, LinearMap.det_id]
    exact right_ne_zero_of_mul_eq_one hdet1
  let sign0 : ℝ := if 0 < (Matrix.of (J 0)).det then 1 else -1
  have hsign0_det0 : 0 < sign0 * (Matrix.of (J 0)).det := by
    dsimp [sign0]; split_ifs with hpos
    · linarith
    · have hneg : (Matrix.of (J 0)).det < 0 := lt_of_le_of_ne (not_lt.mp hpos) hdet0_ne
      linarith
  let Q : Set (Fin d → ℝ) := Set.pi Set.univ (fun _ : Fin d => Set.Icc (-Real.pi) Real.pi)
  let Qopen : Set (Fin d → ℝ) := Set.pi Set.univ (fun _ : Fin d => Set.Ioo (-Real.pi) Real.pi)
  let W : Set (Fin d → ℝ) :=
    loc.source ∩ Qopen ∩ {θ | 0 < sign0 * (Matrix.of (J θ)).det} ∩ {θ | ∀ r : Fin (c + 1), (1 / 2 : ℝ) < h θ r}
  have hW_open : IsOpen W := by
    refine ((loc.open_source.inter (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo)).inter
      (isOpen_lt continuous_const (continuous_const.mul hdet_cont))).inter ?_
    have heq : {θ : Fin d → ℝ | ∀ r : Fin (c + 1), (1 / 2 : ℝ) < h θ r} =
        ⋂ r : Fin (c + 1), {θ | (1 / 2 : ℝ) < h θ r} := by
      ext θ; simp only [Set.mem_iInter]; rfl
    rw [heq]
    exact isOpen_iInter_of_finite fun r => isOpen_lt continuous_const ((continuous_apply r).comp hh_cont)
  have h0_W : (0 : Fin d → ℝ) ∈ W := by
    refine ⟨⟨⟨hstrict0.mem_toOpenPartialHomeomorph_source, ?_⟩, hsign0_det0⟩, ?_⟩
    · intro j _; simp only [Pi.zero_apply, Set.mem_Ioo]; exact ⟨by linarith [Real.pi_pos], Real.pi_pos⟩
    · intro r; show (1 / 2 : ℝ) < h 0 r; rw [hh0 r]; norm_num
  have hW_sub_source : W ⊆ loc.source := fun θ hθ => hθ.1.1.1
  have hW_sub_Q : W ⊆ Q := fun θ hθ j _ => Set.Ioo_subset_Icc_self (hθ.1.1.2 j (Set.mem_univ j))
  have huniq_Q : ∀ θ ∈ Q, f θ = 0 → (∀ r, (1 / 4 : ℝ) ≤ h θ r) → θ ∈ W := by
    intro θ hθQ hfθ hh_ge
    have hh1 : ∀ r, h θ r = 1 := fun r => by
      have hu := hunit θ r
      have h3 : f θ ⟨5 * r.val + 3, by omega⟩ = 0 := congrFun hfθ _
      have h4 : f θ ⟨5 * r.val + 4, by omega⟩ = 0 := congrFun hfθ _
      rw [h3, h4] at hu
      have hge := hh_ge r
      nlinarith
    let S : Finset (Fin d) := Finset.univ.filter fun j => θ j = Real.pi
    have hshift : ∀ (T : Finset (Fin d)) (x : Fin d → ℝ),
        (∀ j ∈ T, x j = Real.pi) →
        let x' : Fin d → ℝ := fun j => if j ∈ T then -Real.pi else x j
        f x' = f x ∧ h x' = h x := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro x _; simp
      | @insert a s ha ih =>
        intro x hx
        let x1 : Fin d → ℝ := fun j => if j ∈ s then -Real.pi else x j
        have hx1 := ih x (fun j hj => hx j (Finset.mem_insert_of_mem hj))
        let x2 : Fin d → ℝ := fun j => if j ∈ insert a s then -Real.pi else x j
        have hx2_upd : Function.update x2 a (x2 a + 2 * Real.pi) = x1 := by
          ext k
          rcases eq_or_ne k a with rfl | hka
          · have hxa : x k = Real.pi := hx k (Finset.mem_insert_self k s)
            simp only [Function.update_self, x2, x1, Finset.mem_insert_self, ↓reduceIte, ha, hxa]
            ring
          · simp [x2, x1, hka]
        have hf2 : f x2 = f x1 := by rw [← hx2_upd, hf_per]
        have hh2 : h x2 = h x1 := by rw [← hx2_upd, hh_per]
        exact ⟨hf2.trans hx1.1, hh2.trans hx1.2⟩
    let θ' : Fin d → ℝ := fun j => if j ∈ S then -Real.pi else θ j
    have hsh := hshift S θ (fun j hj => (Finset.mem_filter.mp hj).2)
    have hθ'_Ico : ∀ j, θ' j ∈ Set.Ico (-Real.pi) Real.pi := fun j => by
      dsimp [θ']
      split_ifs with hjs
      · exact ⟨le_rfl, by linarith [Real.pi_pos]⟩
      · have hmem := hθQ j (Set.mem_univ j)
        have hne : θ j ≠ Real.pi := fun heq => hjs (Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq⟩)
        exact ⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩
    have hθ'_zero : θ' = 0 := huniq θ' hθ'_Ico (hsh.1.trans hfθ) (fun r => by rw [congrFun hsh.2 r, hh1 r])
    have hθ_zero : θ = 0 := by
      ext j
      have hj := congrFun hθ'_zero j
      dsimp [θ'] at hj
      split_ifs at hj with hjs
      · linarith [Real.pi_pos]
      · exact hj
    rw [hθ_zero]; exact h0_W
  let K1 : Set (Fin d → ℝ) := (Q \ W) ∩ {θ | ∀ r : Fin (c + 1), (1 / 4 : ℝ) ≤ h θ r}
  have hK1_compact : IsCompact K1 := by
    have hQ_comp : IsCompact Q := isCompact_univ_pi fun _ => isCompact_Icc
    have hcl1 : IsClosed (Q \ W) := hQ_comp.isClosed.sdiff hW_open
    have hcl2 : IsClosed {θ : Fin d → ℝ | ∀ r : Fin (c + 1), (1 / 4 : ℝ) ≤ h θ r} := by
      have heq : {θ : Fin d → ℝ | ∀ r : Fin (c + 1), (1 / 4 : ℝ) ≤ h θ r} =
          ⋂ r : Fin (c + 1), {θ | (1 / 4 : ℝ) ≤ h θ r} := by
        ext θ; simp only [Set.mem_iInter]; rfl
      rw [heq]
      exact isClosed_iInter fun r => isClosed_le continuous_const ((continuous_apply r).comp hh_cont)
    exact hQ_comp.of_isClosed_subset (hcl1.inter hcl2) (fun θ hθ => hθ.1.1)
  have hε1 : ∃ ε1 > 0, ∀ θ ∈ K1, ε1 ≤ ‖f θ‖ := by
    by_cases hne : K1.Nonempty
    · obtain ⟨θm, hθm_K1, hmin⟩ := hK1_compact.exists_isMinOn hne (continuous_norm.comp hf_cont).continuousOn
      have hpos : 0 < ‖f θm‖ := by
        rw [norm_pos_iff]
        intro hf0m
        exact hθm_K1.1.2 (huniq_Q θm hθm_K1.1.1 hf0m hθm_K1.2)
      exact ⟨‖f θm‖, hpos, fun θ hθ => hmin hθ⟩
    · exact ⟨1 / 8, by norm_num, fun θ hθ => (hne ⟨θ, hθ⟩).elim⟩
  obtain ⟨ε1, hε1_pos, hK1_lb⟩ := hε1
  have hV_open : IsOpen (loc.target ∩ loc.symm ⁻¹' W) :=
    loc.continuousOn_symm.isOpen_inter_preimage loc.open_target hW_open
  have h0_V : (0 : Fin d → ℝ) ∈ loc.target ∩ loc.symm ⁻¹' W := by
    rw [← hf0]
    refine ⟨hstrict0.image_mem_toOpenPartialHomeomorph_target, ?_⟩
    show loc.symm (f 0) ∈ W
    have hli : loc.symm (f 0) = 0 := loc.left_inv (hW_sub_source h0_W)
    rw [hli]; exact h0_W
  obtain ⟨ε2, hε2_pos, hε2_sub⟩ := Metric.isOpen_iff.mp hV_open 0 h0_V
  let ε : ℝ := min (1 / 8) (min (ε1 / 2) (ε2 / 2))
  have hε_pos : 0 < ε := lt_min (by norm_num) (lt_min (by linarith) (by linarith))
  have hε_le_eighth : ε ≤ 1 / 8 := min_le_left _ _
  have hε_lt_ε1 : ε < ε1 := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
  have hε_lt_ε2 : ε < ε2 := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by linarith)
  let b0 : ContDiffBump (0 : ℝ) := ⟨ε / 2, ε, by linarith, by linarith⟩
  let I0 : ℝ := ∫ t in (-ε)..ε, b0 t
  have hI0_pos : 0 < I0 := by
    have h1 : ∫ t in (-ε / 2)..(ε / 2), (1 : ℝ) ≤ ∫ t in (-ε / 2)..(ε / 2), b0 t :=
      intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        (b0.continuous.intervalIntegrable _ _) fun t ht => by
          rw [b0.one_of_mem_closedBall (by
            simp only [Metric.mem_closedBall, b0, Real.dist_eq, sub_zero, abs_le]
            exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)]
    have h2 : ∫ t in (-ε / 2)..(ε / 2), b0 t ≤ ∫ t in (-ε)..ε, b0 t := by
      have ha : ∫ t in (-ε)..(-ε / 2), b0 t ≥ 0 :=
        intervalIntegral.integral_nonneg (by linarith) fun t _ => b0.nonneg
      have hb : ∫ t in (ε / 2)..ε, b0 t ≥ 0 :=
        intervalIntegral.integral_nonneg (by linarith) fun t _ => b0.nonneg
      have hs1 := intervalIntegral.integral_add_adjacent_intervals
        (b0.continuous.intervalIntegrable (μ := MeasureTheory.volume) (-ε) (-ε / 2))
        (b0.continuous.intervalIntegrable (μ := MeasureTheory.volume) (-ε / 2) (ε / 2))
      have hs2 := intervalIntegral.integral_add_adjacent_intervals
        (b0.continuous.intervalIntegrable (μ := MeasureTheory.volume) (-ε) (ε / 2))
        (b0.continuous.intervalIntegrable (μ := MeasureTheory.volume) (ε / 2) ε)
      linarith
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h1
    linarith
  let ψ : ℝ → ℝ := fun t => b0 t / I0
  have hψ_smooth : ContDiff ℝ 2 ψ := b0.contDiff.div_const I0
  have hψ_cont : Continuous ψ := hψ_smooth.continuous
  have hψ_zero : ∀ t, ε ≤ |t| → ψ t = 0 := fun t ht => by
    have : b0 t = 0 := b0.zero_of_le_dist (by simpa [b0, Real.dist_eq] using ht)
    simp [ψ, this]
  have hψ_int : ∫ t in (-ε)..ε, ψ t = 1 := by
    simp only [ψ, intervalIntegral.integral_div]
    exact div_self hI0_pos.ne'
  let α : ℝ → ℝ := fun t => ∫ s in (-ε)..t, ψ s
  have hα_deriv : ∀ t, HasDerivAt α (ψ t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hψ_cont.intervalIntegrable _ _)
      (hψ_cont.stronglyMeasurableAtFilter _ _) hψ_cont.continuousAt
  let χ : ContDiffBump (1 : ℝ) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩
  have hχ_smooth : ContDiff ℝ 2 (fun t => χ t) := χ.contDiff
  have hχ_one : ∀ t, |t - 1| ≤ 1 / 2 → χ t = 1 := fun t ht =>
    χ.one_of_mem_closedBall (by simpa [χ, Real.dist_eq] using ht)
  have hχ_zero : ∀ t, 3 / 4 ≤ |t - 1| → χ t = 0 := fun t ht =>
    χ.zero_of_le_dist (by simpa [χ, Real.dist_eq] using ht)
  have hχ_deriv_near : ∀ t, |t - 1| < 1 / 2 → HasDerivAt (fun s => χ s) 0 t := fun t ht => by
    have hev : (fun s => χ s) =ᶠ[𝓝 t] fun _ => (1 : ℝ) :=
      χ.eventuallyEq_one_of_mem_ball (by simpa [χ, Real.dist_eq] using ht)
    exact (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hev
  have hχ_deriv_far : ∀ t, 3 / 4 < |t - 1| → HasDerivAt (fun s => χ s) 0 t := fun t ht => by
    have hopen : IsOpen {s : ℝ | (3 / 4 : ℝ) < |s - 1|} :=
      isOpen_lt continuous_const (continuous_abs.comp (continuous_id.sub continuous_const))
    have hev : (fun s => χ s) =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (hopen.mem_nhds ht) fun s hs => hχ_zero s hs.le
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  let ω : (Fin d → ℝ) → ℝ := fun θ => (∏ i : Fin d, ψ (f θ i)) * (∏ r : Fin (c + 1), χ (h θ r))
  have hint_zero : ∫ θ in Q, ω θ * (Matrix.of (J θ)).det = 0 :=
    torus_pullback_integral_zero f h hf_smooth hh_smooth hf_per hh_per hunit hε_le_eighth
      ψ α (fun t => χ t) hψ_smooth hψ_zero hα_deriv hχ_smooth hχ_deriv_near hχ_deriv_far
  have hint_one : sign0 * ∫ θ in Q, ω θ * (Matrix.of (J θ)).det = 1 := by
    rw [← MeasureTheory.integral_const_mul]
    have hsupp : ∀ θ ∈ Q, θ ∉ W → sign0 * (ω θ * (Matrix.of (J θ)).det) = 0 := fun θ hθQ hθW => by
      suffices ω θ = 0 by simp [this]
      by_contra hω0
      have hψ_ne : ∀ i : Fin d, ψ (f θ i) ≠ 0 := fun i hi =>
        hω0 (mul_eq_zero.mpr (Or.inl (Finset.prod_eq_zero (Finset.mem_univ i) hi)))
      have hχ_ne : ∀ r : Fin (c + 1), χ (h θ r) ≠ 0 := fun r hr =>
        hω0 (mul_eq_zero.mpr (Or.inr (Finset.prod_eq_zero (Finset.mem_univ r) hr)))
      have hf_small : ∀ i : Fin d, |f θ i| < ε := fun i =>
        lt_of_not_ge fun hge => hψ_ne i (hψ_zero _ hge)
      have hh_ge : ∀ r : Fin (c + 1), (1 / 4 : ℝ) ≤ h θ r := fun r => by
        have hlt : |h θ r - 1| < 3 / 4 := lt_of_not_ge fun hge => hχ_ne r (hχ_zero _ hge)
        linarith [(abs_lt.mp hlt).1]
      have hθ_K1 : θ ∈ K1 := ⟨⟨hθQ, hθW⟩, hh_ge⟩
      have hlb := hK1_lb θ hθ_K1
      have hub : ‖f θ‖ ≤ ε := by
        rw [pi_norm_le_iff_of_nonneg hε_pos.le]
        intro i; exact (hf_small i).le
      linarith
    have hQ_eq_W : ∫ θ in Q, sign0 * (ω θ * (Matrix.of (J θ)).det) =
        ∫ θ in W, |(fderiv ℝ f θ).det| • (∏ i : Fin d, ψ (f θ i)) := by
      rw [MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
        (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet hW_sub_Q
        (Filter.Eventually.of_forall fun θ hθ => hsupp θ hθ.1 hθ.2)]
      refine MeasureTheory.setIntegral_congr_fun hW_open.measurableSet fun θ hθW => ?_
      have hχ1 : ∏ r : Fin (c + 1), χ (h θ r) = 1 :=
        Finset.prod_eq_one fun r _ => by
          have hgt : 1 / 2 < h θ r := hθW.2 r
          have hle : h θ r ≤ 1 := by
            have hu := hunit θ r
            nlinarith [sq_nonneg (f θ ⟨5 * r.val + 3, by omega⟩), sq_nonneg (f θ ⟨5 * r.val + 4, by omega⟩)]
          exact hχ_one (h θ r) (by rw [abs_le]; constructor <;> linarith)
      have hdet_pos : 0 < sign0 * (Matrix.of (J θ)).det := hθW.1.2
      have habs : |(fderiv ℝ f θ).det| = sign0 * (Matrix.of (J θ)).det := by
        change |LinearMap.det (fderiv ℝ f θ).toLinearMap| = sign0 * (Matrix.of (J θ)).det
        rw [← hdet_eq θ]
        have h1 : |sign0 * (Matrix.of (J θ)).det| = sign0 * (Matrix.of (J θ)).det := abs_of_pos hdet_pos
        rw [abs_mul] at h1
        have hs1 : |sign0| = 1 := by dsimp [sign0]; split_ifs <;> norm_num
        rwa [hs1, one_mul] at h1
      simp only [ω, hχ1, mul_one, smul_eq_mul, habs]
      ring
    rw [hQ_eq_W]
    have hcov := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
      (μ := MeasureTheory.volume) hW_open.measurableSet
      (fun θ _ => (hf_diff θ).hasFDerivAt.hasFDerivWithinAt)
      (loc.injOn.mono hW_sub_source)
      (fun y : Fin d → ℝ => ∏ i : Fin d, ψ (y i))
    rw [← hcov]
    let Bε : Set (Fin d → ℝ) := Set.pi Set.univ (fun _ : Fin d => Set.Ioo (-ε) ε)
    have hBε_sub : Bε ⊆ f '' W := fun y hy => by
      have hy_ball : y ∈ Metric.ball (0 : Fin d → ℝ) ε2 := by
        rw [Metric.mem_ball, dist_zero_right]
        have hle : ‖y‖ ≤ ε := (pi_norm_le_iff_of_nonneg hε_pos.le).mpr fun i => by
          have hi := hy i (Set.mem_univ i)
          rw [Real.norm_eq_abs, abs_le]; exact ⟨hi.1.le, hi.2.le⟩
        linarith
      have hy_V := hε2_sub hy_ball
      exact ⟨loc.symm y, hy_V.2, loc.right_inv hy_V.1⟩
    have hBε_supp : ∀ y ∈ f '' W, y ∉ Bε → (∏ i : Fin d, ψ (y i)) = 0 := fun y _ hyB => by
      simp only [Bε, Set.mem_univ_pi, Set.mem_Ioo, not_forall] at hyB
      obtain ⟨i, hi⟩ := hyB
      have hge : ε ≤ |y i| := by
        by_contra hlt; push Not at hlt
        exact hi (abs_lt.mp hlt)
      exact Finset.prod_eq_zero (Finset.mem_univ i) (hψ_zero _ hge)
    have himg_meas : MeasurableSet (f '' W) :=
      (loc.isOpen_image_of_subset_source hW_open hW_sub_source).measurableSet
    rw [MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero himg_meas.nullMeasurableSet hBε_sub
      (Filter.Eventually.of_forall fun y hy => hBε_supp y hy.1 hy.2)]
    rw [setIntegral_pi_Ioo_prod d (-ε) ε (by linarith) ψ hψ_cont, hψ_int, one_pow]
  rw [hint_zero, mul_zero] at hint_one
  norm_num at hint_one

-- =========================================================================
-- MODULE 5: Rodrigues Body-Hinge Realization & Main Necessity Theorem
-- =========================================================================

private lemma eq_zero_of_cross3_eq_zero {ω a b : E3}
    (ha : cross3 ω a = 0) (hb : cross3 ω b = 0) (hab : cross3 a b ≠ 0) : ω = 0 := by
  have ha0 : ω.ofLp 1 * a.ofLp 2 - ω.ofLp 2 * a.ofLp 1 = 0 := congrFun (congrArg WithLp.ofLp ha) 0
  have ha1 : ω.ofLp 2 * a.ofLp 0 - ω.ofLp 0 * a.ofLp 2 = 0 := congrFun (congrArg WithLp.ofLp ha) 1
  have ha2 : ω.ofLp 0 * a.ofLp 1 - ω.ofLp 1 * a.ofLp 0 = 0 := congrFun (congrArg WithLp.ofLp ha) 2
  have hb0 : ω.ofLp 1 * b.ofLp 2 - ω.ofLp 2 * b.ofLp 1 = 0 := congrFun (congrArg WithLp.ofLp hb) 0
  have hb1 : ω.ofLp 2 * b.ofLp 0 - ω.ofLp 0 * b.ofLp 2 = 0 := congrFun (congrArg WithLp.ofLp hb) 1
  have hb2 : ω.ofLp 0 * b.ofLp 1 - ω.ofLp 1 * b.ofLp 0 = 0 := congrFun (congrArg WithLp.ofLp hb) 2
  have hmul : ∀ i j : Fin 3, ω.ofLp i * (cross3 a b).ofLp j = 0 := fun i j => by
    rcases ((by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) i) with rfl | rfl | rfl <;>
    rcases ((by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) j) with rfl | rfl | rfl <;>
      simp only [cross3]
    · linear_combination a.ofLp 0 * hb0 + b.ofLp 2 * ha2 + b.ofLp 1 * ha1
    · linear_combination a.ofLp 0 * hb1 - b.ofLp 0 * ha1
    · linear_combination a.ofLp 0 * hb2 - b.ofLp 0 * ha2
    · linear_combination a.ofLp 1 * hb0 - b.ofLp 1 * ha0
    · linear_combination a.ofLp 1 * hb1 + b.ofLp 0 * ha0 + b.ofLp 2 * ha2
    · linear_combination a.ofLp 1 * hb2 - b.ofLp 1 * ha2
    · linear_combination a.ofLp 2 * hb0 - b.ofLp 2 * ha0
    · linear_combination a.ofLp 2 * hb1 - b.ofLp 2 * ha1
    · linear_combination a.ofLp 2 * hb2 + b.ofLp 1 * ha1 + b.ofLp 0 * ha0
  have hne : ∃ j : Fin 3, (cross3 a b).ofLp j ≠ 0 := by
    by_contra hall; push Not at hall
    exact hab (by ext j; exact hall j)
  obtain ⟨j, hj⟩ := hne
  ext i
  exact (mul_eq_zero.mp (hmul i j)).resolve_right hj

private lemma finrank_infIsomSubspace_eq_six {n : ℕ} (hn : 4 ≤ n) {p : Fin n → E3} (hp : IsGeneric p) :
    Module.finrank ℝ (infIsomSubspace p) = 6 := by
  refine le_antisymm (finrank_infIsomSubspace_le_six hn hp) ?_
  let φ : (E3 × E3) →ₗ[ℝ] infIsomSubspace p :=
    { toFun := fun q => ⟨toCoords fun w => cross3 q.1 (p w) + q.2, fun u v => by
        rw [ofCoords_toCoords]
        have hsub : (cross3 q.1 (p u) + q.2) - (cross3 q.1 (p v) + q.2) = cross3 q.1 (p u - p v) := by
          ext j; rcases ((by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) j) with rfl | rfl | rfl <;>
            simp [cross3] <;> ring
        rw [hsub, inner_cross3]
        simp only [cross3]; ring⟩
      map_add' := fun a b => by
        apply Subtype.ext; ext ⟨w, j⟩
        rcases ((by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) j) with rfl | rfl | rfl <;>
          simp [toCoords, cross3] <;> ring
      map_smul' := fun c a => by
        apply Subtype.ext; ext ⟨w, j⟩
        rcases ((by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) j) with rfl | rfl | rfl <;>
          simp [toCoords, cross3] <;> ring }
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro ⟨ω, v⟩ h0
    have hall : ∀ w : Fin n, cross3 ω (p w) + v = 0 := fun w => by
      ext j
      have := congrFun (congrArg Subtype.val h0) (w, j)
      simpa [φ, toCoords] using this
    let a0 : Fin n := ⟨0, by omega⟩
    let a1 : Fin n := ⟨1, by omega⟩
    let a2 : Fin n := ⟨2, by omega⟩
    have h01 : a0 ≠ a1 := by intro h; have := congrArg Fin.val h; dsimp [a0, a1] at this; omega
    have h02 : a0 ≠ a2 := by intro h; have := congrArg Fin.val h; dsimp [a0, a2] at this; omega
    have h12 : a1 ≠ a2 := by intro h; have := congrArg Fin.val h; dsimp [a1, a2] at this; omega
    have hc1 : cross3 ω (p a1 - p a0) = 0 := by
      ext j
      have h1 := congrFun (congrArg WithLp.ofLp (hall a1)) j
      have h2 := congrFun (congrArg WithLp.ofLp (hall a0)) j
      rcases ((by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) j) with rfl | rfl | rfl <;>
        simp [cross3] at h1 h2 ⊢ <;> linarith
    have hc2 : cross3 ω (p a2 - p a0) = 0 := by
      ext j
      have h1 := congrFun (congrArg WithLp.ofLp (hall a2)) j
      have h2 := congrFun (congrArg WithLp.ofLp (hall a0)) j
      rcases ((by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) j) with rfl | rfl | rfl <;>
        simp [cross3] at h1 h2 ⊢ <;> linarith
    have hω : ω = 0 := eq_zero_of_cross3_eq_zero hc1 hc2 (generic_cross_ne_zero hn hp h01 h02 h12)
    have hv : v = 0 := by
      have := hall a0
      rw [hω] at this
      have hcz : cross3 0 (p a0) = 0 := by
        ext j; rcases ((by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) j) with rfl | rfl | rfl <;> simp [cross3]
      simpa [hcz] using this
    exact Prod.ext hω hv
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  have hdim : Module.finrank ℝ (E3 × E3) = 6 := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin]
  omega

private lemma ker_rigMap_eq_infIsomSubspace {n : ℕ} (hn : 5 ≤ n) {H : SimpleGraph (Fin n)}
    (hGR : IsGloballyRigid H) {p : Fin n → E3} (hp : IsGeneric p) :
    LinearMap.ker (rigMap H p) = infIsomSubspace p := by
  have hle : infIsomSubspace p ≤ LinearMap.ker (rigMap H p) := fun dx hdx =>
    (mem_ker_rigMap_iff H p dx).mpr fun u v _ => hdx u v
  have hfr_ker := finrank_ker_le_six_of_globallyRigid hn hGR hp
  have hfr_iso := finrank_infIsomSubspace_eq_six (by omega) hp
  exact (Submodule.eq_of_le_of_finrank_eq hle
    (le_antisymm (Submodule.finrank_mono hle) (by omega))).symm

-- Skew-symmetric matrix and Rodrigues rotation matrix
private def skewMat (d : E3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![ ![0, -d.ofLp 2, d.ofLp 1],
               ![d.ofLp 2, 0, -d.ofLp 0],
               ![-d.ofLp 1, d.ofLp 0, 0] ]

private lemma skewMat_mulVec (d v : E3) :
    WithLp.toLp 2 ((skewMat d).mulVec v.ofLp) = cross3 d v := by
  ext j
  rcases ((by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) j) with rfl | rfl | rfl <;>
    simp [skewMat, cross3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

private lemma skewMat_transpose (d : E3) : (skewMat d)ᵀ = -skewMat d := by
  ext i j
  rcases ((by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) i) with rfl | rfl | rfl <;>
  rcases ((by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) j) with rfl | rfl | rfl <;>
    simp [skewMat]

private lemma skewMat_add (a b : E3) : skewMat (a + b) = skewMat a + skewMat b := by
  ext i j
  rcases ((by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) i) with rfl | rfl | rfl <;>
  rcases ((by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) j) with rfl | rfl | rfl <;>
    simp [skewMat] <;> ring

private lemma skewMat_smul (c : ℝ) (a : E3) : skewMat (c • a) = c • skewMat a := by
  ext i j
  rcases ((by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) i) with rfl | rfl | rfl <;>
  rcases ((by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) j) with rfl | rfl | rfl <;>
    simp [skewMat] <;> ring

private def rodriguesMat (d : E3) (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  1 + Real.sin θ • skewMat d + (1 - Real.cos θ) • (skewMat d * skewMat d)

private lemma rodriguesMat_zero (d : E3) : rodriguesMat d 0 = 1 := by
  simp [rodriguesMat]

private lemma rodriguesMat_periodic (d : E3) (θ : ℝ) :
    rodriguesMat d (θ + 2 * Real.pi) = rodriguesMat d θ := by
  simp [rodriguesMat, Real.sin_add_two_pi, Real.cos_add_two_pi]

private lemma rodriguesMat_entry_contDiff (d : E3) (a b : Fin 3) :
    ContDiff ℝ 2 (fun θ => rodriguesMat d θ a b) := by
  simp only [rodriguesMat, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact (contDiff_const.add (Real.contDiff_sin.mul contDiff_const)).add
    ((contDiff_const.sub Real.contDiff_cos).mul contDiff_const)

private lemma rodriguesMat_entry_hasDerivAt_zero (d : E3) (a b : Fin 3) :
    HasDerivAt (fun θ => rodriguesMat d θ a b) (skewMat d a b) 0 := by
  simp only [rodriguesMat, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have h1 : HasDerivAt (fun θ => (1 : Matrix (Fin 3) (Fin 3) ℝ) a b + Real.sin θ * skewMat d a b)
      (Real.cos 0 * skewMat d a b) 0 :=
    ((Real.hasDerivAt_sin 0).mul_const (skewMat d a b)).const_add _
  have h2 : HasDerivAt (fun θ => (1 - Real.cos θ) * (skewMat d * skewMat d) a b)
      ((0 - (-Real.sin 0)) * (skewMat d * skewMat d) a b) 0 :=
    (((hasDerivAt_const 0 (1 : ℝ)).sub (Real.hasDerivAt_cos 0)).mul_const _)
  simpa using h1.fun_add h2

private lemma e3_norm_sq_eq (d : E3) (hd : ‖d‖ = 1) :
    d.ofLp 0 ^ 2 + d.ofLp 1 ^ 2 + d.ofLp 2 ^ 2 = 1 := by
  have h1 : ‖d‖ ^ 2 = 1 := by rw [hd]; norm_num
  rw [EuclideanSpace.norm_sq_eq] at h1
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at h1
  linarith

private lemma rodriguesMat_mulVec_axis (d : E3) (θ : ℝ) :
    (rodriguesMat d θ).mulVec d.ofLp = d.ofLp := by
  ext i
  rcases ((by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) i) with rfl | rfl | rfl <;>
    simp [rodriguesMat, skewMat, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

private lemma rodriguesMat_ortho (d : E3) (hd : ‖d‖ = 1) (θ : ℝ) :
    (rodriguesMat d θ)ᵀ * rodriguesMat d θ = 1 := by
  have hdn := e3_norm_sq_eq d hd
  have hsc := Real.sin_sq_add_cos_sq θ
  set s := Real.sin θ
  set c := Real.cos θ
  set x := d.ofLp 0
  set y := d.ofLp 1
  set z := d.ofLp 2
  ext i j
  rcases ((by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) i) with rfl | rfl | rfl <;>
  rcases ((by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) j) with rfl | rfl | rfl <;>
    simp only [rodriguesMat, skewMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ↓reduceIte, Fin.reduceEq] <;>
    (try change _ = 1) <;> (try change _ = 0)
  · linear_combination (1 - c) ^ 2 * (y ^ 2 + z ^ 2) * hdn + (y ^ 2 + z ^ 2) * hsc -
      (1 - c) ^ 2 * (y ^ 2 + z ^ 2) * 0
  · linear_combination -(1 - c) ^ 2 * x * y * hdn - x * y * hsc + x * y * 0
  · linear_combination -(1 - c) ^ 2 * x * z * hdn - x * z * hsc
  · linear_combination -(1 - c) ^ 2 * x * y * hdn - x * y * hsc
  · linear_combination (1 - c) ^ 2 * (x ^ 2 + z ^ 2) * hdn + (x ^ 2 + z ^ 2) * hsc
  · linear_combination -(1 - c) ^ 2 * y * z * hdn - y * z * hsc
  · linear_combination -(1 - c) ^ 2 * x * z * hdn - x * z * hsc
  · linear_combination -(1 - c) ^ 2 * y * z * hdn - y * z * hsc
  · linear_combination (1 - c) ^ 2 * (x ^ 2 + y ^ 2) * hdn + (x ^ 2 + y ^ 2) * hsc

private lemma rodriguesMat_det (d : E3) (hd : ‖d‖ = 1) (θ : ℝ) :
    (rodriguesMat d θ).det = 1 := by
  have hsq : ∀ t : ℝ, (rodriguesMat d t).det ^ 2 = 1 := fun t => by
    have h := congrArg Matrix.det (rodriguesMat_ortho d hd t)
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    linarith
  have hcont : Continuous (fun t => (rodriguesMat d t).det) :=
    Continuous.matrix_det (continuous_pi fun a => continuous_pi fun b =>
      (rodriguesMat_entry_contDiff d a b).continuous)
  have h0 : (rodriguesMat d 0).det = 1 := by rw [rodriguesMat_zero, Matrix.det_one]
  by_contra hne
  have hneg : (rodriguesMat d θ).det = -1 := by
    rcases sq_eq_one_iff.mp (hsq θ) with h1 | h2
    · exact (hne h1).elim
    · exact h2
  have hzero_mem : (0 : ℝ) ∈ Set.uIcc (rodriguesMat d 0).det (rodriguesMat d θ).det := by
    rw [h0, hneg, Set.uIcc_of_ge (by norm_num)]; exact ⟨by norm_num, by norm_num⟩
  obtain ⟨t, _, ht⟩ := intermediate_value_uIcc hcont.continuousOn hzero_mem
  dsimp only at ht
  have := hsq t
  rw [ht] at this
  norm_num at this

private lemma rodriguesMat_eq_one_iff (d : E3) (hd : ‖d‖ = 1) {θ : ℝ}
    (hθ : θ ∈ Set.Ico (-Real.pi) Real.pi) (hR : rodriguesMat d θ = 1) : θ = 0 := by
  have h00 := congrFun (congrFun hR 0) 0
  have h11 := congrFun (congrFun hR 1) 1
  have h22 := congrFun (congrFun hR 2) 2
  simp only [rodriguesMat, skewMat, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.one_apply, Matrix.of_apply, smul_eq_mul, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ↓reduceIte] at h00 h11 h22
  have hdn := e3_norm_sq_eq d hd
  have hcos : Real.cos θ = 1 := by
    have htr : (1 + Real.sin θ * 0 + (1 - Real.cos θ) * (-(d.ofLp 2 * d.ofLp 2) + -(d.ofLp 1 * d.ofLp 1))) +
        (1 + Real.sin θ * 0 + (1 - Real.cos θ) * (-(d.ofLp 2 * d.ofLp 2) + -(d.ofLp 0 * d.ofLp 0))) +
        (1 + Real.sin θ * 0 + (1 - Real.cos θ) * (-(d.ofLp 1 * d.ofLp 1) + -(d.ofLp 0 * d.ofLp 0))) = 3 := by
      linarith
    have hsimp : 3 - 2 * (1 - Real.cos θ) * (d.ofLp 0 ^ 2 + d.ofLp 1 ^ 2 + d.ofLp 2 ^ 2) = 3 := by linarith
    rw [hdn, mul_one] at hsimp
    linarith
  exact (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [hθ.1, Real.pi_pos]) (by linarith [hθ.2, Real.pi_pos])).mp hcos

-- Orthonormal frame (d, a, b) with b = cross3 d a
private lemma exists_ortho_frame (d : E3) (hd : ‖d‖ = 1) :
    ∃ a b : E3, ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ ⟪d, a⟫ = 0 ∧ ⟪d, b⟫ = 0 ∧ ⟪a, b⟫ = 0 ∧ b = cross3 d a := by
  have hdn := e3_norm_sq_eq d hd
  have he : ∃ e : E3, ‖e‖ = 1 ∧ |⟪d, e⟫| ≤ 3 / 4 := by
    by_cases h0 : |d.ofLp 0| ≤ 3 / 4
    · refine ⟨WithLp.toLp 2 ![1, 0, 0], ?_, ?_⟩
      · rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three]
      · rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_three, h0]
    · push Not at h0
      by_cases h1 : |d.ofLp 1| ≤ 3 / 4
      · refine ⟨WithLp.toLp 2 ![0, 1, 0], ?_, ?_⟩
        · rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three]
        · rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_three, h1]
      · push Not at h1
        by_cases h2 : |d.ofLp 2| ≤ 3 / 4
        · refine ⟨WithLp.toLp 2 ![0, 0, 1], ?_, ?_⟩
          · rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three]
          · rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_three, h2]
        · exfalso; push Not at h2
          have h0s : (3 / 4 : ℝ) ^ 2 < d.ofLp 0 ^ 2 := by
            rw [← sq_abs (d.ofLp 0)]; nlinarith [abs_nonneg (d.ofLp 0)]
          have h1s : (3 / 4 : ℝ) ^ 2 < d.ofLp 1 ^ 2 := by
            rw [← sq_abs (d.ofLp 1)]; nlinarith [abs_nonneg (d.ofLp 1)]
          have h2s : (3 / 4 : ℝ) ^ 2 < d.ofLp 2 ^ 2 := by
            rw [← sq_abs (d.ofLp 2)]; nlinarith [abs_nonneg (d.ofLp 2)]
          linarith
  obtain ⟨e, he_norm, he_ip⟩ := he
  set u := cross3 d e
  have hu_ne : ‖u‖ ≠ 0 := by
    have hns := norm_cross3_sq d e
    have h1 : ‖d‖ ^ 2 = 1 := by rw [hd]; norm_num
    have h2 : ‖e‖ ^ 2 = 1 := by rw [he_norm]; norm_num
    have hip : ⟪d, e⟫ ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by
      rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg ⟪d, e⟫]) he_ip
    have hpos : 0 < ‖u‖ ^ 2 := by rw [hns, h1, h2]; linarith
    exact fun h0 => by rw [h0] at hpos; norm_num at hpos
  let a : E3 := (‖u‖)⁻¹ • u
  let b : E3 := cross3 d a
  have ha_norm : ‖a‖ = 1 := by
    simp only [a, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ hu_ne
  have hda : ⟪d, a⟫ = 0 := by
    simp only [a, inner_smul_right, u]
    rw [real_inner_comm, inner_cross3]
    simp only [cross3]; ring
  have hdb : ⟪d, b⟫ = 0 := by
    simp only [b]; rw [real_inner_comm, inner_cross3]; simp only [cross3]; ring
  have hab : ⟪a, b⟫ = 0 := by
    simp only [b]; rw [real_inner_comm, inner_cross3]; simp only [cross3]; ring
  have hb_norm : ‖b‖ = 1 := by
    have hsq : ‖b‖ ^ 2 = 1 := by
      rw [show b = cross3 d a from rfl, norm_cross3_sq, hd, ha_norm, hda]; ring
    nlinarith [norm_nonneg b]
  exact ⟨a, b, ha_norm, hb_norm, hda, hdb, hab, rfl⟩

private lemma parseval_ortho_frame {d a b : E3}
    (hd : ‖d‖ = 1) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hda : ⟪d, a⟫ = 0) (hdb : ⟪d, b⟫ = 0) (hab : ⟪a, b⟫ = 0) (hb_eq : b = cross3 d a)
    (v : E3) :
    ⟪v, d⟫ ^ 2 + ⟪v, a⟫ ^ 2 + ⟪v, b⟫ ^ 2 = ‖v‖ ^ 2 := by
  let w : E3 := v - ⟪v, d⟫ • d - ⟪v, a⟫ • a - ⟪v, b⟫ • b
  have hdd : ⟪d, d⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hd]; norm_num
  have haa : ⟪a, a⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ha]; norm_num
  have hbb : ⟪b, b⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hb]; norm_num
  have hdet : ⟪cross3 d a, b⟫ ≠ 0 := by rw [← hb_eq, hbb]; norm_num
  have hw0 : w = 0 := by
    refine eq_zero_of_inner_three hdet ?_ ?_ ?_
    · simp only [w, inner_sub_left, inner_smul_left, RCLike.conj_to_real, hdd,
        real_inner_comm d a, hda, real_inner_comm d b, hdb]; ring
    · simp only [w, inner_sub_left, inner_smul_left, RCLike.conj_to_real, haa, hda,
        real_inner_comm a b, hab]; ring
    · simp only [w, inner_sub_left, inner_smul_left, RCLike.conj_to_real, hbb, hdb, hab]; ring
  have hv_eq : v = ⟪v, d⟫ • d + ⟪v, a⟫ • a + ⟪v, b⟫ • b := by
    have : v - (⟪v, d⟫ • d + ⟪v, a⟫ • a + ⟪v, b⟫ • b) = 0 := by
      rw [← hw0]; dsimp only [w]; abel
    exact sub_eq_zero.mp this
  conv_rhs => rw [hv_eq, ← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, hdd, haa, hbb, hda, hdb, hab,
    real_inner_comm d a, real_inner_comm d b, real_inner_comm a b]
  ring

private lemma connected_of_globallyRigid_square {n : ℕ} (hn : 4 ≤ n) {G : SimpleGraph (Fin n)}
    (hGR : IsGloballyRigid (square G)) : G.Connected := by
  have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine ⟨fun a b => ?_⟩
  by_contra hnr
  obtain ⟨p, hp⟩ := exists_generic n
  let q : Fin n → E3 := fun v => if G.Reachable a v then p v + (p b - p a) else p v
  have hlen : ∀ u v : Fin n, (square G).Adj u v → dist (q u) (q v) = dist (p u) (p v) := fun u v huv => by
    have hreach : G.Reachable u v := by
      rcases huv.2 with (h | ⟨w, h1, h2⟩) | (h | ⟨w, h1, h2⟩)
      · exact h.reachable
      · exact h1.reachable.trans h2.reachable
      · exact h.symm.reachable
      · exact h2.symm.reachable.trans h1.symm.reachable
    have hiff : G.Reachable a u ↔ G.Reachable a v :=
      ⟨fun h => h.trans hreach, fun h => h.trans hreach.symm⟩
    dsimp only [q]
    by_cases hu : G.Reachable a u
    · have hv : G.Reachable a v := hiff.mp hu
      simp only [hu, hv, ↓reduceIte, dist_eq_norm]
      congr 1; abel
    · have hv : ¬ G.Reachable a v := mt hiff.mpr hu
      simp only [hu, hv, ↓reduceIte]
  have hab_dist := hGR p q hp hlen a b
  have hqa : q a = p b := by simp [q]
  have hqb : q b = p b := by simp [q, hnr]
  rw [hqa, hqb, dist_self] at hab_dist
  have hne : a ≠ b := fun h => hnr (h ▸ SimpleGraph.Reachable.refl a)
  exact generic_ne hn hp hne (dist_eq_zero.mp hab_dist.symm)

-- =========================================================================
-- BFS Tree Body-Hinge Motions (Finite & Infinitesimal)
-- =========================================================================

private structure TreeData (k : ℕ) where
  hk : 2 ≤ k
  par : Fin k → Fin k
  dist0 : Fin k → ℕ
  dist0_par_lt : ∀ i : Fin k, i.val ≠ 0 → dist0 (par i) < dist0 i
  uT : Fin k → E3
  dT : Fin k → E3
  dT_norm : ∀ i : Fin k, ‖dT i‖ = 1

private noncomputable def bodyR {k : ℕ} (T : TreeData k) (i : Fin k) (θ : Fin (k - 1) → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  if hi : i.val = 0 then 1
  else bodyR T (T.par i) θ * rodriguesMat (T.dT i) (θ ⟨i.val - 1, by have := T.hk; omega⟩)
termination_by T.dist0 i
decreasing_by exact T.dist0_par_lt i hi

private noncomputable def bodyT {k : ℕ} (T : TreeData k) (i : Fin k) (θ : Fin (k - 1) → ℝ) :
    Fin 3 → ℝ :=
  if hi : i.val = 0 then 0
  else bodyT T (T.par i) θ + (bodyR T (T.par i) θ).mulVec (T.uT i).ofLp - (bodyR T i θ).mulVec (T.uT i).ofLp
termination_by T.dist0 i
decreasing_by exact T.dist0_par_lt i hi

private noncomputable def bodyOmega {k : ℕ} (T : TreeData k) (i : Fin k) (η : Fin (k - 1) → ℝ) : E3 :=
  if hi : i.val = 0 then 0
  else bodyOmega T (T.par i) η + η ⟨i.val - 1, by have := T.hk; omega⟩ • T.dT i
termination_by T.dist0 i
decreasing_by exact T.dist0_par_lt i hi

private noncomputable def bodyVel {k : ℕ} (T : TreeData k) (i : Fin k) (η : Fin (k - 1) → ℝ) : E3 :=
  if hi : i.val = 0 then 0
  else bodyVel T (T.par i) η - η ⟨i.val - 1, by have := T.hk; omega⟩ • cross3 (T.dT i) (T.uT i)
termination_by T.dist0 i
decreasing_by exact T.dist0_par_lt i hi

private lemma bodyR_zero {k : ℕ} (T : TreeData k) (i : Fin k) : bodyR T i 0 = 1 := by
  unfold bodyR
  split_ifs with hi
  · rfl
  · have ih := bodyR_zero T (T.par i)
    simp [ih, rodriguesMat_zero]
termination_by T.dist0 i
decreasing_by exact T.dist0_par_lt i hi

private lemma bodyT_zero {k : ℕ} (T : TreeData k) (i : Fin k) : bodyT T i 0 = 0 := by
  unfold bodyT
  split_ifs with hi
  · rfl
  · have ih := bodyT_zero T (T.par i)
    simp [ih, bodyR_zero]
termination_by T.dist0 i
decreasing_by exact T.dist0_par_lt i hi

private lemma bodyR_ortho {k : ℕ} (T : TreeData k) (i : Fin k) (θ : Fin (k - 1) → ℝ) :
    (bodyR T i θ)ᵀ * bodyR T i θ = 1 := by
  unfold bodyR
  split_ifs with hi
  · simp
  · have ih := bodyR_ortho T (T.par i) θ
    have hrod := rodriguesMat_ortho (T.dT i) (T.dT_norm i) (θ ⟨i.val - 1, by have := T.hk; omega⟩)
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (bodyR T (T.par i) θ)ᵀ,
      ih, Matrix.one_mul, hrod]
termination_by T.dist0 i
decreasing_by exact T.dist0_par_lt i hi

private lemma bodyR_det {k : ℕ} (T : TreeData k) (i : Fin k) (θ : Fin (k - 1) → ℝ) :
    (bodyR T i θ).det = 1 := by
  unfold bodyR
  split_ifs with hi
  · simp
  · have ih := bodyR_det T (T.par i) θ
    have hrod := rodriguesMat_det (T.dT i) (T.dT_norm i) (θ ⟨i.val - 1, by have := T.hk; omega⟩)
    rw [Matrix.det_mul, ih, hrod, mul_one]
termination_by T.dist0 i
decreasing_by exact T.dist0_par_lt i hi

private lemma bodyR_periodic {k : ℕ} (T : TreeData k) (i : Fin k) (θ : Fin (k - 1) → ℝ)
    (j : Fin (k - 1)) :
    bodyR T i (Function.update θ j (θ j + 2 * Real.pi)) = bodyR T i θ := by
  unfold bodyR
  split_ifs with hi
  · rfl
  · have ih := bodyR_periodic T (T.par i) θ j
    rw [ih]
    congr 1
    set idx : Fin (k - 1) := ⟨i.val - 1, by have := T.hk; omega⟩
    by_cases h : idx = j
    · rw [h, Function.update_self, rodriguesMat_periodic]
    · rw [Function.update_of_ne h]
termination_by T.dist0 i
decreasing_by exact T.dist0_par_lt i hi

private lemma bodyT_periodic {k : ℕ} (T : TreeData k) (i : Fin k) (θ : Fin (k - 1) → ℝ)
    (j : Fin (k - 1)) :
    bodyT T i (Function.update θ j (θ j + 2 * Real.pi)) = bodyT T i θ := by
  unfold bodyT
  split_ifs with hi
  · rfl
  · have ih := bodyT_periodic T (T.par i) θ j
    rw [ih, bodyR_periodic, bodyR_periodic]
termination_by T.dist0 i
decreasing_by exact T.dist0_par_lt i hi

private lemma bodyR_entry_contDiff {k : ℕ} (T : TreeData k) (i : Fin k) (a b : Fin 3) :
    ContDiff ℝ 2 (fun θ => bodyR T i θ a b) := by
  have heq : (fun θ => bodyR T i θ a b) =
      if hi : i.val = 0 then fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ) a b
      else fun θ => ∑ s : Fin 3, bodyR T (T.par i) θ a s *
        rodriguesMat (T.dT i) (θ ⟨i.val - 1, by have := T.hk; omega⟩) s b := by
    ext θ; conv_lhs => unfold bodyR
    split_ifs <;> simp [Matrix.mul_apply]
  rw [heq]
  split_ifs with hi
  · exact contDiff_const
  · refine ContDiff.sum fun s _ => (bodyR_entry_contDiff T (T.par i) a s).mul ?_
    exact (rodriguesMat_entry_contDiff (T.dT i) s b).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k - 1) => ℝ)
        ⟨i.val - 1, by have := T.hk; omega⟩).contDiff
termination_by T.dist0 i
decreasing_by exact T.dist0_par_lt i hi

private lemma bodyT_entry_contDiff {k : ℕ} (T : TreeData k) (i : Fin k) (a : Fin 3) :
    ContDiff ℝ 2 (fun θ => bodyT T i θ a) := by
  have heq : (fun θ => bodyT T i θ a) =
      if hi : i.val = 0 then fun _ => (0 : ℝ)
      else fun θ => bodyT T (T.par i) θ a +
        (∑ s : Fin 3, bodyR T (T.par i) θ a s * (T.uT i).ofLp s) -
        (∑ s : Fin 3, bodyR T i θ a s * (T.uT i).ofLp s) := by
    ext θ; conv_lhs => unfold bodyT
    split_ifs <;> simp [Matrix.mulVec, dotProduct]
  rw [heq]
  split_ifs with hi
  · exact contDiff_const
  · exact ((bodyT_entry_contDiff T (T.par i) a).add
      (ContDiff.sum fun s _ => (bodyR_entry_contDiff T (T.par i) a s).mul contDiff_const)).sub
      (ContDiff.sum fun s _ => (bodyR_entry_contDiff T i a s).mul contDiff_const)
termination_by T.dist0 i
decreasing_by exact T.dist0_par_lt i hi

private lemma bodyOmega_add {k : ℕ} (T : TreeData k) (i : Fin k) (η1 η2 : Fin (k - 1) → ℝ) :
    bodyOmega T i (η1 + η2) = bodyOmega T i η1 + bodyOmega T i η2 := by
  unfold bodyOmega
  split_ifs with hi
  · simp
  · rw [bodyOmega_add T (T.par i) η1 η2, Pi.add_apply, add_smul]; abel
termination_by T.dist0 i
decreasing_by exact T.dist0_par_lt i hi

private lemma bodyOmega_smul {k : ℕ} (T : TreeData k) (i : Fin k) (c : ℝ) (η : Fin (k - 1) → ℝ) :
    bodyOmega T i (c • η) = c • bodyOmega T i η := by
  unfold bodyOmega
  split_ifs with hi
  · simp
  · rw [bodyOmega_smul T (T.par i) c η, Pi.smul_apply, smul_eq_mul, smul_add, mul_smul]
termination_by T.dist0 i
decreasing_by exact T.dist0_par_lt i hi

private lemma bodyVel_add {k : ℕ} (T : TreeData k) (i : Fin k) (η1 η2 : Fin (k - 1) → ℝ) :
    bodyVel T i (η1 + η2) = bodyVel T i η1 + bodyVel T i η2 := by
  unfold bodyVel
  split_ifs with hi
  · simp
  · rw [bodyVel_add T (T.par i) η1 η2, Pi.add_apply, add_smul]; abel
termination_by T.dist0 i
decreasing_by exact T.dist0_par_lt i hi

private lemma bodyVel_smul {k : ℕ} (T : TreeData k) (i : Fin k) (c : ℝ) (η : Fin (k - 1) → ℝ) :
    bodyVel T i (c • η) = c • bodyVel T i η := by
  unfold bodyVel
  split_ifs with hi
  · simp
  · rw [bodyVel_smul T (T.par i) c η, Pi.smul_apply, smul_eq_mul, smul_sub, mul_smul]
termination_by T.dist0 i
decreasing_by exact T.dist0_par_lt i hi

private noncomputable def bodyRDerivCLM {k : ℕ} (T : TreeData k) (i : Fin k) (a b : Fin 3) :
    (Fin (k - 1) → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun η => skewMat (bodyOmega T i η) a b
      map_add' := fun x y => by rw [bodyOmega_add, skewMat_add, Matrix.add_apply]
      map_smul' := fun c x => by rw [bodyOmega_smul, skewMat_smul, Matrix.smul_apply]; rfl }

private noncomputable def bodyTDerivCLM {k : ℕ} (T : TreeData k) (i : Fin k) (a : Fin 3) :
    (Fin (k - 1) → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun η => (bodyVel T i η).ofLp a
      map_add' := fun x y => by rw [bodyVel_add]; rfl
      map_smul' := fun c x => by rw [bodyVel_smul]; rfl }

private lemma bodyR_entry_hasFDerivAt_zero {k : ℕ} (T : TreeData k) (i : Fin k) (a b : Fin 3) :
    HasFDerivAt (fun θ => bodyR T i θ a b) (bodyRDerivCLM T i a b) 0 := by
  have heq : (fun θ => bodyR T i θ a b) =
      if hi : i.val = 0 then fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ) a b
      else fun θ => ∑ s : Fin 3, bodyR T (T.par i) θ a s *
        rodriguesMat (T.dT i) (θ ⟨i.val - 1, by have := T.hk; omega⟩) s b := by
    ext θ; conv_lhs => unfold bodyR
    split_ifs <;> simp [Matrix.mul_apply]
  rw [heq]
  split_ifs with hi
  · have hzero : bodyRDerivCLM T i a b = 0 := by
      ext η
      rcases ((by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) a) with rfl | rfl | rfl <;>
      rcases ((by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) b) with rfl | rfl | rfl <;>
        simp [bodyRDerivCLM, bodyOmega, hi, skewMat]
    rw [hzero]
    exact hasFDerivAt_const _ 0
  · let idx : Fin (k - 1) := ⟨i.val - 1, by have := T.hk; omega⟩
    have hterm : ∀ s : Fin 3, HasFDerivAt
        (fun θ => bodyR T (T.par i) θ a s * rodriguesMat (T.dT i) (θ idx) s b)
        (bodyR T (T.par i) 0 a s •
            (skewMat (T.dT i) s b • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k - 1) => ℝ) idx) +
          rodriguesMat (T.dT i) ((0 : Fin (k - 1) → ℝ) idx) s b • bodyRDerivCLM T (T.par i) a s) 0 := fun s => by
      have h1 := bodyR_entry_hasFDerivAt_zero T (T.par i) a s
      have h2 : HasFDerivAt (fun θ : Fin (k - 1) → ℝ => rodriguesMat (T.dT i) (θ idx) s b)
          (skewMat (T.dT i) s b • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k - 1) => ℝ) idx) 0 := by
        have hrod := (rodriguesMat_entry_hasDerivAt_zero (T.dT i) s b).hasFDerivAt
        have hproj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k - 1) => ℝ) idx).hasFDerivAt (x := (0 : Fin (k - 1) → ℝ))
        have hcomp := hrod.comp (0 : Fin (k - 1) → ℝ) hproj
        have hclm : (ContinuousLinearMap.toSpanSingleton ℝ (skewMat (T.dT i) s b)).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k - 1) => ℝ) idx) =
            skewMat (T.dT i) s b • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k - 1) => ℝ) idx := by
          ext η; simp [mul_comm]
        rwa [hclm] at hcomp
      exact h1.fun_mul h2
    have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun s _ => hterm s
    have hclm_eq : bodyRDerivCLM T i a b = ∑ s : Fin 3,
        (bodyR T (T.par i) 0 a s •
            (skewMat (T.dT i) s b • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k - 1) => ℝ) idx) +
          rodriguesMat (T.dT i) ((0 : Fin (k - 1) → ℝ) idx) s b • bodyRDerivCLM T (T.par i) a s) := by
      ext η
      simp only [bodyRDerivCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        bodyR_zero, Pi.zero_apply, rodriguesMat_zero, ContinuousLinearMap.coe_sum', Finset.sum_apply,
        ContinuousLinearMap.coe_add', ContinuousLinearMap.coe_smul', ContinuousLinearMap.proj_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib]
      have h1 : (∑ s : Fin 3, (1 : Matrix (Fin 3) (Fin 3) ℝ) a s * (skewMat (T.dT i) s b * η idx)) =
          η idx * skewMat (T.dT i) a b := by
        simp [Matrix.one_apply, mul_comm]
      have h2 : (∑ s : Fin 3, (1 : Matrix (Fin 3) (Fin 3) ℝ) s b * skewMat (bodyOmega T (T.par i) η) a s) =
          skewMat (bodyOmega T (T.par i) η) a b := by
        simp [Matrix.one_apply]
      rw [h1, h2]
      conv_lhs => unfold bodyOmega
      rw [dif_neg hi, skewMat_add, skewMat_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hclm_eq]
    exact hsum
termination_by T.dist0 i
decreasing_by exact T.dist0_par_lt i hi

private lemma bodyT_entry_hasFDerivAt_zero {k : ℕ} (T : TreeData k) (i : Fin k) (a : Fin 3) :
    HasFDerivAt (fun θ => bodyT T i θ a) (bodyTDerivCLM T i a) 0 := by
  have heq : (fun θ => bodyT T i θ a) =
      if hi : i.val = 0 then fun _ => (0 : ℝ)
      else fun θ => bodyT T (T.par i) θ a +
        (∑ s : Fin 3, bodyR T (T.par i) θ a s * (T.uT i).ofLp s) -
        (∑ s : Fin 3, bodyR T i θ a s * (T.uT i).ofLp s) := by
    ext θ; conv_lhs => unfold bodyT
    split_ifs <;> simp [Matrix.mulVec, dotProduct]
  rw [heq]
  split_ifs with hi
  · have hzero : bodyTDerivCLM T i a = 0 := by
      ext η; simp [bodyTDerivCLM, bodyVel, hi]
    rw [hzero]
    exact hasFDerivAt_const _ 0
  · have h1 := bodyT_entry_hasFDerivAt_zero T (T.par i) a
    have h2 := HasFDerivAt.fun_sum (u := Finset.univ) fun s _ =>
      (bodyR_entry_hasFDerivAt_zero T (T.par i) a s).mul_const ((T.uT i).ofLp s)
    have h3 := HasFDerivAt.fun_sum (u := Finset.univ) fun s _ =>
      (bodyR_entry_hasFDerivAt_zero T i a s).mul_const ((T.uT i).ofLp s)
    have hsub := (h1.fun_add h2).fun_sub h3
    have hclm_eq : bodyTDerivCLM T i a =
        bodyTDerivCLM T (T.par i) a +
          (∑ s : Fin 3, ((T.uT i).ofLp s) • bodyRDerivCLM T (T.par i) a s) -
          (∑ s : Fin 3, ((T.uT i).ofLp s) • bodyRDerivCLM T i a s) := by
      ext η
      simp only [bodyTDerivCLM, bodyRDerivCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk, ContinuousLinearMap.coe_sub', ContinuousLinearMap.coe_add',
        ContinuousLinearMap.coe_sum', ContinuousLinearMap.coe_smul', Finset.sum_apply,
        Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hdiff : (∑ s : Fin 3, (T.uT i).ofLp s * skewMat (bodyOmega T (T.par i) η) a s) -
          (∑ s : Fin 3, (T.uT i).ofLp s * skewMat (bodyOmega T i η) a s) =
          -(η ⟨i.val - 1, by have := T.hk; omega⟩ * (cross3 (T.dT i) (T.uT i)).ofLp a) := by
        have hstep : ∀ s : Fin 3, skewMat (bodyOmega T i η) a s =
            skewMat (bodyOmega T (T.par i) η) a s +
              η ⟨i.val - 1, by have := T.hk; omega⟩ * skewMat (T.dT i) a s := fun s => by
          conv_lhs => unfold bodyOmega
          rw [dif_neg hi, skewMat_add, skewMat_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        have hsum_d : ∑ s : Fin 3, (T.uT i).ofLp s * skewMat (T.dT i) a s = (cross3 (T.dT i) (T.uT i)).ofLp a := by
          have := congrFun (congrArg WithLp.ofLp (skewMat_mulVec (T.dT i) (T.uT i))) a
          rw [← this]
          simp only [Matrix.mulVec, dotProduct]
          exact Finset.sum_congr rfl fun s _ => mul_comm _ _
        simp_rw [hstep]
        rw [← hsum_d, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun s _ => by ring
      conv_lhs => unfold bodyVel
      rw [dif_neg hi]
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      linarith
    rw [hclm_eq]
    simpa [smul_eq_mul] using hsub
termination_by T.dist0 i
decreasing_by exact T.dist0_par_lt i hi

private lemma body_tree_agree_finite {k : ℕ} (T : TreeData k) {i : Fin k} (hi : i.val ≠ 0)
    (θ : Fin (k - 1) → ℝ) (s : ℝ) :
    (bodyR T i θ).mulVec (T.uT i + s • T.dT i).ofLp + bodyT T i θ =
    (bodyR T (T.par i) θ).mulVec (T.uT i + s • T.dT i).ofLp + bodyT T (T.par i) θ := by
  have hR : bodyR T i θ = bodyR T (T.par i) θ * rodriguesMat (T.dT i) (θ ⟨i.val - 1, by have := T.hk; omega⟩) := by
    conv_lhs => unfold bodyR
    exact dif_neg hi
  have hT : bodyT T i θ = bodyT T (T.par i) θ + (bodyR T (T.par i) θ).mulVec (T.uT i).ofLp -
      (bodyR T i θ).mulVec (T.uT i).ofLp := by
    conv_lhs => unfold bodyT
    exact dif_neg hi
  have hRd : (bodyR T i θ).mulVec (T.dT i).ofLp = (bodyR T (T.par i) θ).mulVec (T.dT i).ofLp := by
    rw [hR, ← Matrix.mulVec_mulVec, rodriguesMat_mulVec_axis]
  have hadd : (T.uT i + s • T.dT i).ofLp = (T.uT i).ofLp + s • (T.dT i).ofLp := rfl
  rw [hadd, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hRd, hT]
  abel

private lemma body_tree_agree_inf {k : ℕ} (T : TreeData k) {i : Fin k} (hi : i.val ≠ 0)
    (η : Fin (k - 1) → ℝ) (s : ℝ) :
    cross3 (bodyOmega T i η) (T.uT i + s • T.dT i) + bodyVel T i η =
    cross3 (bodyOmega T (T.par i) η) (T.uT i + s • T.dT i) + bodyVel T (T.par i) η := by
  have hO : bodyOmega T i η = bodyOmega T (T.par i) η + η ⟨i.val - 1, by have := T.hk; omega⟩ • T.dT i := by
    conv_lhs => unfold bodyOmega; exact dif_neg hi
  have hV : bodyVel T i η = bodyVel T (T.par i) η - η ⟨i.val - 1, by have := T.hk; omega⟩ • cross3 (T.dT i) (T.uT i) := by
    conv_lhs => unfold bodyVel; exact dif_neg hi
  rw [hO, hV]
  ext j
  rcases ((by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) j) with rfl | rfl | rfl <;>
    simp [cross3] <;> ring

-- Closure map entry derivatives at θ = 0
private lemma closurePosErr_hasFDerivAt_zero {k : ℕ} (T : TreeData k) (i j : Fin k) (u : E3) (a : Fin 3) :
    ∃ L : (Fin (k - 1) → ℝ) →L[ℝ] ℝ,
      HasFDerivAt (fun θ => ((bodyR T i θ).mulVec u.ofLp + bodyT T i θ) a -
          ((bodyR T j θ).mulVec u.ofLp + bodyT T j θ) a) L 0 ∧
      ∀ η, L η = (cross3 (bodyOmega T i η) u + bodyVel T i η).ofLp a -
        (cross3 (bodyOmega T j η) u + bodyVel T j η).ofLp a := by
  have h1 : ∀ idx : Fin k, HasFDerivAt
      (fun θ => ((bodyR T idx θ).mulVec u.ofLp + bodyT T idx θ) a)
      ((∑ s : Fin 3, (u.ofLp s) • bodyRDerivCLM T idx a s) + bodyTDerivCLM T idx a) 0 := fun idx => by
    have hr := HasFDerivAt.fun_sum (u := Finset.univ) fun s _ =>
      (bodyR_entry_hasFDerivAt_zero T idx a s).mul_const (u.ofLp s)
    have ht := bodyT_entry_hasFDerivAt_zero T idx a
    have hsum := hr.fun_add ht
    simpa only [Pi.add_apply, Matrix.mulVec, dotProduct, smul_eq_mul] using hsum
  refine ⟨((∑ s : Fin 3, (u.ofLp s) • bodyRDerivCLM T i a s) + bodyTDerivCLM T i a) -
      ((∑ s : Fin 3, (u.ofLp s) • bodyRDerivCLM T j a s) + bodyTDerivCLM T j a),
    (h1 i).fun_sub (h1 j), fun η => ?_⟩
  have hval : ∀ idx : Fin k,
      (((∑ s : Fin 3, (u.ofLp s) • bodyRDerivCLM T idx a s) + bodyTDerivCLM T idx a) η) =
      (cross3 (bodyOmega T idx η) u + bodyVel T idx η).ofLp a := fun idx => by
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_sum', Finset.sum_apply,
      ContinuousLinearMap.coe_smul', Pi.smul_apply, smul_eq_mul, bodyRDerivCLM, bodyTDerivCLM,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, PiLp.add_apply]
    congr 1
    have := congrFun (congrArg WithLp.ofLp (skewMat_mulVec (bodyOmega T idx η) u)) a
    rw [← this]
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun s _ => mul_comm _ _
  simp only [ContinuousLinearMap.sub_apply, hval i, hval j]

private lemma closureDirDot_hasFDerivAt_zero {k : ℕ} (T : TreeData k) (i j : Fin k) (d w : E3) :
    ∃ L : (Fin (k - 1) → ℝ) →L[ℝ] ℝ,
      HasFDerivAt (fun θ => ∑ s : Fin 3,
          ((bodyR T i θ)ᵀ.mulVec ((bodyR T j θ).mulVec d.ofLp)) s * w.ofLp s) L 0 ∧
      ∀ η, L η = ⟪cross3 (bodyOmega T j η - bodyOmega T i η) d, w⟫ := by
  have hfun : (fun θ => ∑ s : Fin 3,
        ((bodyR T i θ)ᵀ.mulVec ((bodyR T j θ).mulVec d.ofLp)) s * w.ofLp s) =
      fun θ => ∑ s : Fin 3, ∑ t : Fin 3, ∑ l : Fin 3,
        (bodyR T i θ t s * bodyR T j θ t l) * (d.ofLp l * w.ofLp s) := by
    ext θ
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun l _ => by ring
  rw [hfun]
  have hterm : ∀ s t l : Fin 3, HasFDerivAt
      (fun θ => (bodyR T i θ t s * bodyR T j θ t l) * (d.ofLp l * w.ofLp s))
      ((d.ofLp l * w.ofLp s) •
        (bodyR T i 0 t s • bodyRDerivCLM T j t l + bodyR T j 0 t l • bodyRDerivCLM T i t s)) 0 := fun s t l => by
    have h1 := bodyR_entry_hasFDerivAt_zero T i t s
    have h2 := bodyR_entry_hasFDerivAt_zero T j t l
    simpa [smul_eq_mul] using (h1.fun_mul h2).mul_const (d.ofLp l * w.ofLp s)
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun s _ =>
    HasFDerivAt.fun_sum (u := Finset.univ) fun t _ =>
      HasFDerivAt.fun_sum (u := Finset.univ) fun l _ => hterm s t l
  refine ⟨_, hsum, fun η => ?_⟩
  simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.coe_smul',
    ContinuousLinearMap.coe_add', Pi.smul_apply, Pi.add_apply, smul_eq_mul, bodyR_zero,
    bodyRDerivCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial, Fin.sum_univ_three, Matrix.one_apply, ↓reduceIte, Fin.reduceEq]
  have hsub_o : ∀ a : Fin 3, (bodyOmega T j η - bodyOmega T i η).ofLp a =
      (bodyOmega T j η).ofLp a - (bodyOmega T i η).ofLp a := fun _ => rfl
  simp only [skewMat, cross3, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hsub_o]
  ring

private lemma closure_posErr_contDiff {k : ℕ} (T : TreeData k) (i j : Fin k) (u : E3) (a : Fin 3) :
    ContDiff ℝ 2 (fun θ => ((bodyR T i θ).mulVec u.ofLp + bodyT T i θ) a -
      ((bodyR T j θ).mulVec u.ofLp + bodyT T j θ) a) := by
  have h1 : ∀ idx : Fin k, ContDiff ℝ 2 (fun θ => ((bodyR T idx θ).mulVec u.ofLp + bodyT T idx θ) a) := fun idx => by
    have heq : (fun θ => ((bodyR T idx θ).mulVec u.ofLp + bodyT T idx θ) a) =
        fun θ => (∑ s : Fin 3, bodyR T idx θ a s * u.ofLp s) + bodyT T idx θ a := by
      ext θ; simp [Matrix.mulVec, dotProduct]
    rw [heq]
    exact (ContDiff.sum fun s _ => (bodyR_entry_contDiff T idx a s).mul contDiff_const).add
      (bodyT_entry_contDiff T idx a)
  exact (h1 i).sub (h1 j)

private lemma closure_dirDot_contDiff {k : ℕ} (T : TreeData k) (i j : Fin k) (d w : E3) :
    ContDiff ℝ 2 (fun θ => ∑ s : Fin 3,
      ((bodyR T i θ)ᵀ.mulVec ((bodyR T j θ).mulVec d.ofLp)) s * w.ofLp s) := by
  have hfun : (fun θ => ∑ s : Fin 3,
        ((bodyR T i θ)ᵀ.mulVec ((bodyR T j θ).mulVec d.ofLp)) s * w.ofLp s) =
      fun θ => ∑ s : Fin 3, ∑ t : Fin 3, ∑ l : Fin 3,
        (bodyR T i θ t s * bodyR T j θ t l) * (d.ofLp l * w.ofLp s) := by
    ext θ
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun l _ => by ring
  rw [hfun]
  exact ContDiff.sum fun s _ => ContDiff.sum fun t _ => ContDiff.sum fun l _ =>
    ((bodyR_entry_contDiff T i t s).mul (bodyR_entry_contDiff T j t l)).mul contDiff_const

-- Helper: orthogonal matrix preserves norm and Euclidean distance
private lemma ortho_mulVec_norm {R : Matrix (Fin 3) (Fin 3) ℝ} (hO : Rᵀ * R = 1) (x : E3) :
    ‖WithLp.toLp 2 (R.mulVec x.ofLp)‖ = ‖x‖ := by
  have hsq : ‖WithLp.toLp 2 (R.mulVec x.ofLp)‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hO, Matrix.one_mulVec]
  nlinarith [norm_nonneg (WithLp.toLp 2 (R.mulVec x.ofLp)), norm_nonneg x]

private lemma rigid_motion_dist {R : Matrix (Fin 3) (Fin 3) ℝ} (hO : Rᵀ * R = 1)
    (t : Fin 3 → ℝ) (x y : E3) :
    dist (WithLp.toLp 2 (R.mulVec x.ofLp + t)) (WithLp.toLp 2 (R.mulVec y.ofLp + t)) = dist x y := by
  rw [dist_eq_norm, dist_eq_norm]
  have hsub : WithLp.toLp 2 (R.mulVec x.ofLp + t) - WithLp.toLp 2 (R.mulVec y.ofLp + t) =
      WithLp.toLp 2 (R.mulVec (x - y).ofLp) := by
    ext j
    have hm : (R.mulVec (x - y).ofLp) j = (R.mulVec x.ofLp) j - (R.mulVec y.ofLp) j := by
      have : (x - y).ofLp = x.ofLp - y.ofLp := rfl
      rw [this, Matrix.mulVec_sub]; rfl
    simp only [PiLp.sub_apply, Pi.add_apply]
    linarith
  rw [hsub, ortho_mulVec_norm hO]

private lemma ortho_mul_transpose {R : Matrix (Fin 3) (Fin 3) ℝ} (hO : Rᵀ * R = 1) :
    R * Rᵀ = 1 := by
  have hdet_sq : R.det ^ 2 = 1 := by
    have h := congrArg Matrix.det hO
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    linarith
  have hdet_ne : R.det ≠ 0 := fun h0 => by rw [h0] at hdet_sq; norm_num at hdet_sq
  have hinv : R⁻¹ = Rᵀ := Matrix.inv_eq_left_inv hO
  rw [← hinv]
  exact Matrix.mul_nonsing_inv R (isUnit_iff_ne_zero.mpr hdet_ne)

private noncomputable def closurePosErr {k : ℕ} (T : TreeData k) (i j : Fin k) (u : E3)
    (θ : Fin (k - 1) → ℝ) (a : Fin 3) : ℝ :=
  ((bodyR T i θ).mulVec u.ofLp + bodyT T i θ) a -
  ((bodyR T j θ).mulVec u.ofLp + bodyT T j θ) a

private noncomputable def closureDirDot {k : ℕ} (T : TreeData k) (i j : Fin k) (d w : E3)
    (θ : Fin (k - 1) → ℝ) : ℝ :=
  ∑ s : Fin 3, ((bodyR T i θ)ᵀ.mulVec ((bodyR T j θ).mulVec d.ofLp)) s * w.ofLp s

private noncomputable def closureF {k c : ℕ} (T : TreeData k) (ntI ntJ : Fin c → Fin k)
    (ntP dNT aNT bNT : Fin c → E3) (θ : Fin (k - 1) → ℝ) (idx : Fin (5 * c)) : ℝ :=
  let r : Fin c := ⟨idx.val / 5, by omega⟩
  match idx.val % 5 with
  | 0 => closurePosErr T (ntI r) (ntJ r) (ntP r) θ 0
  | 1 => closurePosErr T (ntI r) (ntJ r) (ntP r) θ 1
  | 2 => closurePosErr T (ntI r) (ntJ r) (ntP r) θ 2
  | 3 => closureDirDot T (ntI r) (ntJ r) (dNT r) (aNT r) θ
  | _ => closureDirDot T (ntI r) (ntJ r) (dNT r) (bNT r) θ

private noncomputable def closureH {k c : ℕ} (T : TreeData k) (ntI ntJ : Fin c → Fin k)
    (dNT : Fin c → E3) (θ : Fin (k - 1) → ℝ) (r : Fin c) : ℝ :=
  closureDirDot T (ntI r) (ntJ r) (dNT r) (dNT r) θ

private lemma closure_exists_second_zero {k c : ℕ} (T : TreeData k)
    (ntI ntJ : Fin c → Fin k) (ntP dNT aNT bNT : Fin c → E3)
    (hd_norm : ∀ r, ‖dNT r‖ = 1)
    (hfr_spec : ∀ r : Fin c, ‖aNT r‖ = 1 ∧ ‖bNT r‖ = 1 ∧
      ⟪dNT r, aNT r⟫ = 0 ∧ ⟪dNT r, bNT r⟫ = 0 ∧ ⟪aNT r, bNT r⟫ = 0 ∧ bNT r = cross3 (dNT r) (aNT r))
    (hkm_eq : k - 1 = 5 * c) (hc_pos : 1 ≤ c)
    (hDF0_inj : Function.Injective (fderiv ℝ (closureF T ntI ntJ ntP dNT aNT bNT) 0)) :
    ∃ θs : Fin (k - 1) → ℝ, (∀ j, θs j ∈ Set.Ico (-Real.pi) Real.pi) ∧ θs ≠ 0 ∧
      (∀ r : Fin c,
        ((bodyR T (ntI r) θs).mulVec (ntP r).ofLp + bodyT T (ntI r) θs =
          (bodyR T (ntJ r) θs).mulVec (ntP r).ofLp + bodyT T (ntJ r) θs) ∧
        (bodyR T (ntJ r) θs).mulVec (dNT r).ofLp = (bodyR T (ntI r) θs).mulVec (dNT r).ofLp) := by
  let F := closureF T ntI ntJ ntP dNT aNT bNT
  let H := closureH T ntI ntJ dNT
  have hF_smooth : ContDiff ℝ 2 F := by
    rw [contDiff_pi]; intro idx; dsimp only [F, closureF]
    split <;> first | exact closure_posErr_contDiff T _ _ _ _ | exact closure_dirDot_contDiff T _ _ _ _
  have hH_smooth : ContDiff ℝ 2 H := by
    rw [contDiff_pi]; intro r; exact closure_dirDot_contDiff T _ _ _ _
  set c' := c - 1
  have hc_succ : c = c' + 1 := by omega
  have hd_eq : k - 1 = 5 * (c' + 1) := by omega
  have h5c_eq : 5 * c = 5 * (c' + 1) := by omega
  let eDom : Fin (5 * (c' + 1)) ≃ Fin (k - 1) := finCongr hd_eq.symm
  let eCod : Fin (5 * c) ≃ Fin (5 * (c' + 1)) := finCongr h5c_eq
  let eC : Fin (c' + 1) ≃ Fin c := finCongr hc_succ.symm
  let fT : (Fin (5 * (c' + 1)) → ℝ) → (Fin (5 * (c' + 1)) → ℝ) :=
    fun θ i => F (θ ∘ eDom.symm) (eCod.symm i)
  let hT : (Fin (5 * (c' + 1)) → ℝ) → (Fin (c' + 1) → ℝ) :=
    fun θ r => H (θ ∘ eDom.symm) (eC r)
  let linDom : (Fin (5 * (c' + 1)) → ℝ) ≃L[ℝ] (Fin (k - 1) → ℝ) :=
    (LinearEquiv.funCongrLeft ℝ ℝ eDom.symm).toContinuousLinearEquiv
  let linCod : (Fin (5 * c) → ℝ) ≃L[ℝ] (Fin (5 * (c' + 1)) → ℝ) :=
    (LinearEquiv.funCongrLeft ℝ ℝ eCod.symm).toContinuousLinearEquiv
  let linC : (Fin c → ℝ) ≃L[ℝ] (Fin (c' + 1) → ℝ) :=
    (LinearEquiv.funCongrLeft ℝ ℝ eC).toContinuousLinearEquiv
  have hfT_eq : fT = fun θ => linCod (F (linDom θ)) := by ext θ i; rfl
  have hhT_eq : hT = fun θ => linC (H (linDom θ)) := by ext θ r; rfl
  have hfT_smooth : ContDiff ℝ 2 fT := by
    rw [hfT_eq]; exact linCod.contDiff.comp (hF_smooth.comp linDom.contDiff)
  have hhT_smooth : ContDiff ℝ 2 hT := by
    rw [hhT_eq]; exact linC.contDiff.comp (hH_smooth.comp linDom.contDiff)
  have hupd_dom : ∀ (θ : Fin (5 * (c' + 1)) → ℝ) j,
      (Function.update θ j (θ j + 2 * Real.pi)) ∘ eDom.symm =
        Function.update (θ ∘ eDom.symm) (eDom j) ((θ ∘ eDom.symm) (eDom j) + 2 * Real.pi) := fun θ j => by
    ext l
    rcases eq_or_ne l (eDom j) with rfl | hne
    · simp
    · have hne' : eDom.symm l ≠ j := fun h => hne (by rw [← h, Equiv.apply_symm_apply])
      simp [Function.update_of_ne hne, Function.update_of_ne hne']
  have hfT_per : ∀ θ j, fT (Function.update θ j (θ j + 2 * Real.pi)) = fT θ := fun θ j => by
    ext idx
    simp only [fT, hupd_dom]
    dsimp only [F, closureF, closurePosErr, closureDirDot]
    split <;> simp only [bodyR_periodic, bodyT_periodic]
  have hhT_per : ∀ θ j, hT (Function.update θ j (θ j + 2 * Real.pi)) = hT θ := fun θ j => by
    ext r
    simp only [hT, hupd_dom, H, closureH, closureDirDot, bodyR_periodic]
  have hfT0 : fT 0 = 0 := by
    ext idx
    simp only [fT, Pi.zero_apply]
    have h0comp : (0 : Fin (5 * (c' + 1)) → ℝ) ∘ eDom.symm = 0 := rfl
    rw [h0comp]
    dsimp only [F, closureF, closurePosErr, closureDirDot]
    split
    · simp [bodyR_zero, bodyT_zero]
    · simp [bodyR_zero, bodyT_zero]
    · simp [bodyR_zero, bodyT_zero]
    · simp only [bodyR_zero, Matrix.transpose_one, Matrix.one_mulVec]
      have h := (hfr_spec ⟨(eCod.symm idx).val / 5, by omega⟩).2.2.1
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h
      rw [← h]; simp only [dotProduct, star_trivial]
      exact Finset.sum_congr rfl fun s _ => mul_comm _ _
    · simp only [bodyR_zero, Matrix.transpose_one, Matrix.one_mulVec]
      have h := (hfr_spec ⟨(eCod.symm idx).val / 5, by omega⟩).2.2.2.1
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h
      rw [← h]; simp only [dotProduct, star_trivial]
      exact Finset.sum_congr rfl fun s _ => mul_comm _ _
  have hhT0 : ∀ r : Fin (c' + 1), hT 0 r = 1 := fun r => by
    simp only [hT, H, closureH, closureDirDot]
    have h0comp : (0 : Fin (5 * (c' + 1)) → ℝ) ∘ eDom.symm = 0 := rfl
    rw [h0comp]
    simp only [bodyR_zero, Matrix.transpose_one, Matrix.one_mulVec]
    have h := e3_norm_sq_eq (dNT (eC r)) (hd_norm _)
    simp only [Fin.sum_univ_three]
    linarith
  have hunitT : ∀ θ (r : Fin (c' + 1)),
      (hT θ r) ^ 2 + (fT θ ⟨5 * r.val + 3, by omega⟩) ^ 2 + (fT θ ⟨5 * r.val + 4, by omega⟩) ^ 2 = 1 := fun θ r => by
    let θ' := θ ∘ eDom.symm
    let rc := eC r
    let v : E3 := WithLp.toLp 2 ((bodyR T (ntI rc) θ')ᵀ.mulVec ((bodyR T (ntJ rc) θ').mulVec (dNT rc).ofLp))
    have hv_norm : ‖v‖ = 1 := by
      have hO1 : ((bodyR T (ntI rc) θ')ᵀ)ᵀ * (bodyR T (ntI rc) θ')ᵀ = 1 := by
        rw [Matrix.transpose_transpose]
        exact ortho_mul_transpose (bodyR_ortho T (ntI rc) θ')
      have h1 := ortho_mulVec_norm hO1 (WithLp.toLp 2 ((bodyR T (ntJ rc) θ').mulVec (dNT rc).ofLp))
      have h2 := ortho_mulVec_norm (bodyR_ortho T (ntJ rc) θ') (dNT rc)
      rw [h1, h2, hd_norm]
    have hfr := hfr_spec rc
    have hpars := parseval_ortho_frame (hd_norm rc) hfr.1 hfr.2.1
      hfr.2.2.1 hfr.2.2.2.1 hfr.2.2.2.2.1 hfr.2.2.2.2.2 v
    have hvd : hT θ r = ⟪v, dNT rc⟫ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [hT, H, closureH, closureDirDot, dotProduct, star_trivial, v, θ', rc]
      exact Finset.sum_congr rfl fun s _ => mul_comm _ _
    have hva : fT θ ⟨5 * r.val + 3, by omega⟩ = ⟪v, aNT rc⟫ := by
      have hval : (eCod.symm ⟨5 * r.val + 3, by omega⟩).val = 5 * r.val + 3 := by simp [eCod]
      have hdiv : (⟨(eCod.symm ⟨5 * r.val + 3, by omega⟩).val / 5, by omega⟩ : Fin c) = rc :=
        Fin.ext (by simp [rc, eC, hval]; omega)
      have hmod : (eCod.symm ⟨5 * r.val + 3, by omega⟩).val % 5 = 3 := by rw [hval]; omega
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      dsimp only [fT, F, closureF]
      rw [hmod]
      simp only [hdiv, closureDirDot, dotProduct, star_trivial, v, θ']
      exact Finset.sum_congr rfl fun s _ => mul_comm _ _
    have hvb : fT θ ⟨5 * r.val + 4, by omega⟩ = ⟪v, bNT rc⟫ := by
      have hval : (eCod.symm ⟨5 * r.val + 4, by omega⟩).val = 5 * r.val + 4 := by simp [eCod]
      have hdiv : (⟨(eCod.symm ⟨5 * r.val + 4, by omega⟩).val / 5, by omega⟩ : Fin c) = rc :=
        Fin.ext (by simp [rc, eC, hval]; omega)
      have hmod : (eCod.symm ⟨5 * r.val + 4, by omega⟩).val % 5 = 4 := by rw [hval]; omega
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      dsimp only [fT, F, closureF]
      rw [hmod]
      simp only [hdiv, closureDirDot, dotProduct, star_trivial, v, θ']
      exact Finset.sum_congr rfl fun s _ => mul_comm _ _
    rw [hvd, hva, hvb, hpars, hv_norm]; norm_num
  have hJfT0 : Function.Injective (fderiv ℝ fT 0) := by
    have hder : HasFDerivAt fT
        (((linCod : (Fin (5 * c) → ℝ) →L[ℝ] (Fin (5 * (c' + 1)) → ℝ)).comp (fderiv ℝ F 0)).comp
          (linDom : (Fin (5 * (c' + 1)) → ℝ) →L[ℝ] (Fin (k - 1) → ℝ))) 0 := by
      rw [hfT_eq]
      have h1 : HasFDerivAt (fun θ => F (linDom θ))
          ((fderiv ℝ F 0).comp (linDom : (Fin (5 * (c' + 1)) → ℝ) →L[ℝ] (Fin (k - 1) → ℝ))) 0 := by
        have hF0 : HasFDerivAt F (fderiv ℝ F 0) (linDom 0) := by
          simpa using (hF_smooth.differentiable (by norm_num) 0).hasFDerivAt
        exact hF0.comp 0 (linDom : (Fin (5 * (c' + 1)) → ℝ) →L[ℝ] (Fin (k - 1) → ℝ)).hasFDerivAt
      exact ((linCod : (Fin (5 * c) → ℝ) →L[ℝ] (Fin (5 * (c' + 1)) → ℝ)).hasFDerivAt).comp 0 h1
    rw [hder.fderiv]
    exact (linCod.injective.comp hDF0_inj).comp linDom.injective
  obtain ⟨θsT, hθsT_Ico, hθsT_ne, hfT_s, hhT_s⟩ :=
    exists_second_zero_torus fT hT hfT_smooth hhT_smooth hfT_per hhT_per hfT0 hhT0 hunitT hJfT0
  let θs : Fin (k - 1) → ℝ := θsT ∘ eDom.symm
  refine ⟨θs, fun j => hθsT_Ico (eDom.symm j), fun h0 => hθsT_ne (funext fun j => by
      have := congrFun h0 (eDom j); simpa [θs] using this), fun rc => ?_⟩
  let r' : Fin (c' + 1) := eC.symm rc
  have hrc : eC r' = rc := Equiv.apply_symm_apply eC rc
  constructor
  · ext a
    let idx : Fin (5 * (c' + 1)) := ⟨5 * r'.val + a.val, by omega⟩
    have hf0 := congrFun hfT_s idx
    have hval : (eCod.symm idx).val = 5 * r'.val + a.val := by simp [eCod, idx]
    have hrc_val : rc.val = r'.val := by rw [← hrc]; simp [eC]
    have hdiv : (⟨(eCod.symm idx).val / 5, by omega⟩ : Fin c) = rc :=
      Fin.ext (by simp [hval, hrc_val]; omega)
    have hmod : (eCod.symm idx).val % 5 = a.val := by rw [hval]; omega
    dsimp only [fT, F, closureF] at hf0
    rw [hmod] at hf0
    have hpa : closurePosErr T (ntI rc) (ntJ rc) (ntP rc) θs a = 0 := by
      rcases ((by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) a) with rfl | rfl | rfl <;>
        simpa [hdiv, θs] using hf0
    exact sub_eq_zero.mp hpa
  · let v : E3 := WithLp.toLp 2 ((bodyR T (ntI rc) θs)ᵀ.mulVec ((bodyR T (ntJ rc) θs).mulVec (dNT rc).ofLp))
    have hv_norm : ‖v‖ = 1 := by
      have hO1 : ((bodyR T (ntI rc) θs)ᵀ)ᵀ * (bodyR T (ntI rc) θs)ᵀ = 1 := by
        rw [Matrix.transpose_transpose]
        exact ortho_mul_transpose (bodyR_ortho T (ntI rc) θs)
      rw [ortho_mulVec_norm hO1, ortho_mulVec_norm (bodyR_ortho T (ntJ rc) θs), hd_norm]
    have hvd1 : ⟪v, dNT rc⟫ = 1 := by
      have h1 := hhT_s r'
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [hT, H, closureH, closureDirDot, hrc] at h1
      rw [← h1]
      simp only [dotProduct, star_trivial, v, θs]
      exact Finset.sum_congr rfl fun s _ => mul_comm _ _
    have hv_eq_d : v = dNT rc := by
      have hsq : ‖v - dNT rc‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, hv_norm, hd_norm, hvd1]; ring
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
    have hmul := congrArg (fun x : E3 => (bodyR T (ntI rc) θs).mulVec x.ofLp) hv_eq_d
    dsimp only [v] at hmul
    rwa [Matrix.mulVec_mulVec, ortho_mul_transpose (bodyR_ortho T (ntI rc) θs), Matrix.one_mulVec] at hmul

-- Main body-hinge closure step when ∃ w0 with G.degree w0 ≥ 3
private lemma molecular_closure_step {n : ℕ} (hn : 5 ≤ n) {G : SimpleGraph (Fin n)}
    (hconn : G.Connected) (hdeg : ∀ v : Fin n, 2 ≤ G.degree v)
    (hGR : IsGloballyRigid (square G))
    (P : Finpartition (Finset.univ : Finset (Fin n))) (hP : 2 ≤ P.parts.card)
    {w0 : Fin n} (hw0 : 3 ≤ G.degree w0) :
    6 * P.parts.card ≤ 5 * crossingEdges G P + 5 := by
  set k := P.parts.card
  have hk : 2 ≤ k := hP
  obtain ⟨X0, hX0, hw0_X0⟩ := P.exists_mem (Finset.mem_univ w0)
  -- Enumerate P.parts as Fin k with part 0 = X0
  let e0 : Fin k ≃ P.parts := (Fintype.equivFinOfCardEq (by simp [k])).symm
  let r0 : Fin k := ⟨0, by omega⟩
  let ePart : Fin k ≃ P.parts := (Equiv.swap r0 (e0.symm ⟨X0, hX0⟩)).trans e0
  have hePart0 : (ePart r0).1 = X0 := by simp [ePart]
  have hmem_ex : ∀ v : Fin n, ∃ X ∈ P.parts, v ∈ X := fun v => P.exists_mem (Finset.mem_univ v)
  let partOf : Fin n → Fin k := fun v =>
    ePart.symm ⟨Classical.choose (hmem_ex v), (Classical.choose_spec (hmem_ex v)).1⟩
  have hmem_partOf : ∀ v : Fin n, v ∈ (ePart (partOf v)).1 := fun v => by
    simpa [partOf] using (Classical.choose_spec (hmem_ex v)).2
  have hpartOf_iff : ∀ (v : Fin n) (i : Fin k), v ∈ (ePart i).1 ↔ partOf v = i := fun v i => by
    constructor
    · intro hv
      by_contra hne
      have hdisj := P.disjoint (ePart (partOf v)).2 (ePart i).2 (fun h => hne (ePart.injective (Subtype.ext h)))
      exact Finset.disjoint_left.mp hdisj (hmem_partOf v) hv
    · rintro rfl; exact hmem_partOf v
  have hpartOf_w0 : partOf w0 = r0 := (hpartOf_iff w0 r0).mp (hePart0.symm ▸ hw0_X0)
  -- Quotient graph Q on Fin k
  let Q : SimpleGraph (Fin k) :=
    { Adj := fun i j => i ≠ j ∧ ∃ u ∈ (ePart i).1, ∃ v ∈ (ePart j).1, G.Adj u v
      symm := ⟨fun _ _ h => ⟨h.1.symm, let ⟨u, hu, v, hv, huv⟩ := h.2; ⟨v, hv, u, hu, huv.symm⟩⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  have hQ_conn : Q.Connected := by
    have _ : Nonempty (Fin k) := ⟨r0⟩
    refine ⟨fun i j => ?_⟩
    obtain ⟨u, hu⟩ := P.nonempty_of_mem_parts (ePart i).2
    obtain ⟨v, hv⟩ := P.nonempty_of_mem_parts (ePart j).2
    have hlift : ∀ {a b : Fin n}, G.Walk a b → Q.Reachable (partOf a) (partOf b) := by
      intro a b w
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a b c hab _ ih =>
        by_cases hEq : partOf a = partOf b
        · rwa [hEq]
        · exact (SimpleGraph.Adj.reachable (show Q.Adj (partOf a) (partOf b) from
            ⟨hEq, a, hmem_partOf a, b, hmem_partOf b, hab⟩)).trans ih
    obtain ⟨w⟩ := hconn u v
    have hi : partOf u = i := (hpartOf_iff u i).mp hu
    have hj : partOf v = j := (hpartOf_iff v j).mp hv
    simpa [hi, hj] using hlift w
  -- BFS parent on Q rooted at r0
  let dist0 : Fin k → ℕ := fun i => Q.dist r0 i
  have hpar_ex : ∀ i : Fin k, i.val ≠ 0 → ∃ b : Fin k, Q.Adj b i ∧ dist0 b < dist0 i := fun i hi => by
    have hne : r0 ≠ i := fun h => hi (by rw [← h])
    obtain ⟨w, hw⟩ := hQ_conn.exists_walk_length_eq_dist r0 i
    have hpos : 0 < dist0 i := Nat.pos_of_ne_zero fun h0 => hne (hQ_conn.dist_eq_zero_iff.mp h0)
    have hwr_len : w.reverse.length = dist0 i := by rw [SimpleGraph.Walk.length_reverse, hw]
    cases hwr : w.reverse with
    | nil => rw [hwr] at hwr_len; simp at hwr_len; omega
    | @cons _ b _ hadj rest =>
      rw [hwr] at hwr_len
      simp only [SimpleGraph.Walk.length_cons] at hwr_len
      refine ⟨b, hadj.symm, ?_⟩
      have hle : dist0 b ≤ rest.length := by
        simpa [dist0, SimpleGraph.Walk.length_reverse] using Q.dist_le rest.reverse
      omega
  let par : Fin k → Fin k := fun i => if hi : i.val = 0 then r0 else Classical.choose (hpar_ex i hi)
  have hpar_adj : ∀ i : Fin k, i.val ≠ 0 → Q.Adj (par i) i := fun i hi => by
    simp only [par, dif_neg hi]; exact (Classical.choose_spec (hpar_ex i hi)).1
  have hpar_dist : ∀ i : Fin k, i.val ≠ 0 → dist0 (par i) < dist0 i := fun i hi => by
    simp only [par, dif_neg hi]; exact (Classical.choose_spec (hpar_ex i hi)).2
  -- Tree crossing edges (k - 1 of them) and non-tree crossing edges (c = m - (k - 1))
  let CE : Finset (Sym2 (Fin n)) := G.edgeFinset.filter fun e => ¬ ∃ X ∈ P.parts, ∀ v ∈ e, v ∈ X
  have hCE_card : CE.card = crossingEdges G P := rfl
  have hCE_mem : ∀ u v : Fin n, s(u, v) ∈ CE ↔ G.Adj u v ∧ partOf u ≠ partOf v := fun u v => by
    simp only [CE, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
    constructor
    · rintro ⟨huv, hnc⟩
      refine ⟨huv, fun heq => hnc ⟨(ePart (partOf u)).1, (ePart (partOf u)).2, fun x hx => ?_⟩⟩
      rcases Sym2.mem_iff.mp hx with hxu | hxv
      · rw [hxu]; exact hmem_partOf u
      · rw [hxv, heq]; exact hmem_partOf v
    · rintro ⟨huv, hne⟩
      refine ⟨huv, fun ⟨X, hX, hXuv⟩ => hne ?_⟩
      have hu : partOf u = ePart.symm ⟨X, hX⟩ := (hpartOf_iff u _).mp (by simpa using hXuv u (Sym2.mem_mk_left u v))
      have hv : partOf v = ePart.symm ⟨X, hX⟩ := (hpartOf_iff v _).mp (by simpa using hXuv v (Sym2.mem_mk_right u v))
      rw [hu, hv]
  have hte_ex : ∀ i : Fin k, i.val ≠ 0 → ∃ uv : Fin n × Fin n,
      partOf uv.1 = par i ∧ partOf uv.2 = i ∧ G.Adj uv.1 uv.2 := fun i hi => by
    obtain ⟨_, u, hu, v, hv, huv⟩ := hpar_adj i hi
    exact ⟨(u, v), (hpartOf_iff u _).mp hu, (hpartOf_iff v _).mp hv, huv⟩
  let treeU : Fin k → Fin n := fun i => if hi : i.val = 0 then w0 else (Classical.choose (hte_ex i hi)).1
  let treeV : Fin k → Fin n := fun i => if hi : i.val = 0 then w0 else (Classical.choose (hte_ex i hi)).2
  have htreeU_part : ∀ i : Fin k, i.val ≠ 0 → partOf (treeU i) = par i := fun i hi => by
    simp only [treeU, dif_neg hi]; exact (Classical.choose_spec (hte_ex i hi)).1
  have htreeV_part : ∀ i : Fin k, i.val ≠ 0 → partOf (treeV i) = i := fun i hi => by
    simp only [treeV, dif_neg hi]; exact (Classical.choose_spec (hte_ex i hi)).2.1
  have htree_adj : ∀ i : Fin k, i.val ≠ 0 → G.Adj (treeU i) (treeV i) := fun i hi => by
    simp only [treeU, treeV, dif_neg hi]; exact (Classical.choose_spec (hte_ex i hi)).2.2
  let treeEdge : Fin k → Sym2 (Fin n) := fun i => s(treeU i, treeV i)
  let nonZero : Finset (Fin k) := Finset.univ.filter fun i : Fin k => i.val ≠ 0
  have hnonZero_card : nonZero.card = k - 1 := by
    have hcomp : nonZero = Finset.univ.erase r0 := by
      ext i; simp [nonZero, Fin.ext_iff, r0]
    rw [hcomp, Finset.card_erase_of_mem (Finset.mem_univ r0), Finset.card_univ, Fintype.card_fin]
  have htreeEdge_inj : Set.InjOn treeEdge nonZero := fun i hi j hj heq => by
    have hi0 : i.val ≠ 0 := (Finset.mem_filter.mp hi).2
    have hj0 : j.val ≠ 0 := (Finset.mem_filter.mp hj).2
    have hdi := hpar_dist i hi0
    have hdj := hpar_dist j hj0
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := congrArg partOf h2; rwa [htreeV_part i hi0, htreeV_part j hj0] at this
    · have hpi : par i = j := by have := congrArg partOf h1; rwa [htreeU_part i hi0, htreeV_part j hj0] at this
      have hpj : i = par j := by have := congrArg partOf h2; rwa [htreeV_part i hi0, htreeU_part j hj0] at this
      rw [hpi] at hdi; rw [← hpj] at hdj; omega
  let TE : Finset (Sym2 (Fin n)) := nonZero.image treeEdge
  have hTE_sub : TE ⊆ CE := fun e he => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
    have hi0 : i.val ≠ 0 := (Finset.mem_filter.mp hi).2
    exact (hCE_mem _ _).mpr ⟨htree_adj i hi0, by
      rw [htreeU_part i hi0, htreeV_part i hi0]; exact (hpar_adj i hi0).1⟩
  have hTE_card : TE.card = k - 1 := by
    rw [Finset.card_image_of_injOn htreeEdge_inj, hnonZero_card]
  have hkm_le : k - 1 ≤ crossingEdges G P := by
    rw [← hTE_card, ← hCE_card]; exact Finset.card_le_card hTE_sub
  let NTE : Finset (Sym2 (Fin n)) := CE \ TE
  set c := NTE.card
  have hc_eq : c = crossingEdges G P - (k - 1) := by
    rw [show c = NTE.card from rfl, Finset.card_sdiff, Finset.inter_eq_left.mpr hTE_sub, hCE_card, hTE_card]
  let eNTE : Fin c ≃ NTE := (Fintype.equivFinOfCardEq (by simp [c])).symm
  let ntU : Fin c → Fin n := fun r => (eNTE r).1.out.1
  let ntV : Fin c → Fin n := fun r => (eNTE r).1.out.2
  have hnt_mem : ∀ r : Fin c, s(ntU r, ntV r) ∈ CE := fun r => by
    have h1 : (eNTE r).1 ∈ CE := (Finset.mem_sdiff.mp (eNTE r).2).1
    have hout : s(ntU r, ntV r) = (eNTE r).1 := (eNTE r).1.out_eq
    rwa [hout]
  have hnt_adj : ∀ r : Fin c, G.Adj (ntU r) (ntV r) := fun r => ((hCE_mem _ _).mp (hnt_mem r)).1
  have hnt_ne_part : ∀ r : Fin c, partOf (ntU r) ≠ partOf (ntV r) := fun r => ((hCE_mem _ _).mp (hnt_mem r)).2
  -- Pick a generic realization p : Fin n → E3
  obtain ⟨p, hp⟩ := exists_generic n
  -- Unit axes along tree edges and TreeData T
  let unitAxis : Fin n → Fin n → E3 := fun u v =>
    if u = v then WithLp.toLp 2 ![1, 0, 0] else (‖p v - p u‖)⁻¹ • (p v - p u)
  have hunitAxis_norm : ∀ u v : Fin n, ‖unitAxis u v‖ = 1 := fun u v => by
    dsimp only [unitAxis]
    split_ifs with huv
    · rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three]
    · have hne : p v - p u ≠ 0 := sub_ne_zero.mpr (generic_ne (by omega) hp (Ne.symm huv))
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
  have hunitAxis_eq : ∀ u v : Fin n, u ≠ v → p v = p u + ‖p v - p u‖ • unitAxis u v := fun u v huv => by
    have hne : p v - p u ≠ 0 := sub_ne_zero.mpr (generic_ne (by omega) hp (Ne.symm huv))
    simp only [unitAxis, if_neg huv, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hne), one_smul]
    abel
  let T : TreeData k :=
    { hk := hk
      par := par
      dist0 := dist0
      dist0_par_lt := hpar_dist
      uT := fun i => p (treeU i)
      dT := fun i => unitAxis (treeU i) (treeV i)
      dT_norm := fun i => hunitAxis_norm (treeU i) (treeV i) }
  -- Orthonormal frames (dNT r, aNT r, bNT r) on each non-tree crossing edge
  let dNT : Fin c → E3 := fun r => unitAxis (ntU r) (ntV r)
  have hfr_ex : ∀ r : Fin c, ∃ ab : E3 × E3, ‖ab.1‖ = 1 ∧ ‖ab.2‖ = 1 ∧
      ⟪dNT r, ab.1⟫ = 0 ∧ ⟪dNT r, ab.2⟫ = 0 ∧ ⟪ab.1, ab.2⟫ = 0 ∧ ab.2 = cross3 (dNT r) ab.1 := fun r => by
    obtain ⟨a, b, h1, h2, h3, h4, h5, h6⟩ := exists_ortho_frame (dNT r) (hunitAxis_norm _ _)
    exact ⟨(a, b), h1, h2, h3, h4, h5, h6⟩
  let aNT : Fin c → E3 := fun r => (Classical.choose (hfr_ex r)).1
  let bNT : Fin c → E3 := fun r => (Classical.choose (hfr_ex r)).2
  have hfr_spec : ∀ r : Fin c, ‖aNT r‖ = 1 ∧ ‖bNT r‖ = 1 ∧
      ⟪dNT r, aNT r⟫ = 0 ∧ ⟪dNT r, bNT r⟫ = 0 ∧ ⟪aNT r, bNT r⟫ = 0 ∧ bNT r = cross3 (dNT r) (aNT r) :=
    fun r => Classical.choose_spec (hfr_ex r)
  -- Define closure map F : (Fin (k - 1) → ℝ) → (Fin (5 * c) → ℝ)
  let F := closureF T (fun r => partOf (ntU r)) (fun r => partOf (ntV r)) (fun r => p (ntU r)) dNT aNT bNT
  have hF_smooth : ContDiff ℝ 2 F := by
    rw [contDiff_pi]
    intro idx
    dsimp only [F, closureF]
    split <;> first | exact closure_posErr_contDiff T _ _ _ _ | exact closure_dirDot_contDiff T _ _ _ _
  -- Compute exact FDeriv of F at 0 via closurePosErr_hasFDerivAt_zero and closureDirDot_hasFDerivAt_zero
  have hF_fderiv0 : ∀ η : Fin (k - 1) → ℝ, fderiv ℝ F 0 η = 0 →
      ∀ r : Fin c,
        (cross3 (bodyOmega T (partOf (ntU r)) η) (p (ntU r)) + bodyVel T (partOf (ntU r)) η =
          cross3 (bodyOmega T (partOf (ntV r)) η) (p (ntU r)) + bodyVel T (partOf (ntV r)) η) ∧
        cross3 (bodyOmega T (partOf (ntV r)) η - bodyOmega T (partOf (ntU r)) η) (dNT r) = 0 := by
    intro η hη0 r
    have hcomp : ∀ idx : Fin (5 * c), fderiv ℝ (fun θ => F θ idx) 0 η = 0 := fun idx => by
      have h1 : HasFDerivAt (fun θ => F θ idx)
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (5 * c) => ℝ) idx).comp (fderiv ℝ F 0)) 0 :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (5 * c) => ℝ) idx).hasFDerivAt.comp 0
          (hF_smooth.differentiable (by norm_num) 0).hasFDerivAt
      rw [h1.fderiv, ContinuousLinearMap.comp_apply, hη0, map_zero]
    have hpos_a : ∀ (m : ℕ) (hm : m < 3),
        (cross3 (bodyOmega T (partOf (ntU r)) η) (p (ntU r)) + bodyVel T (partOf (ntU r)) η).ofLp ⟨m, hm⟩ =
        (cross3 (bodyOmega T (partOf (ntV r)) η) (p (ntU r)) + bodyVel T (partOf (ntV r)) η).ofLp ⟨m, hm⟩ := fun m hm => by
      let idx : Fin (5 * c) := ⟨5 * r.val + m, by omega⟩
      have hr_div : idx.val / 5 = r.val := by dsimp [idx]; omega
      have hr_mod : idx.val % 5 = m := by dsimp [idx]; omega
      have heq_fn : (fun θ => F θ idx) = fun θ => closurePosErr T (partOf (ntU r)) (partOf (ntV r)) (p (ntU r)) θ ⟨m, hm⟩ := by
        ext θ; dsimp only [F, closureF]
        have hfin : (⟨idx.val / 5, by omega⟩ : Fin c) = r := Fin.ext hr_div
        rw [hr_mod]
        rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl <;> simp [hfin]
      obtain ⟨L, hL, hLval⟩ := closurePosErr_hasFDerivAt_zero T (partOf (ntU r)) (partOf (ntV r)) (p (ntU r)) ⟨m, hm⟩
      have h0 := hcomp idx
      rw [heq_fn] at h0
      change fderiv ℝ (fun θ => ((bodyR T (partOf (ntU r)) θ).mulVec (p (ntU r)).ofLp + bodyT T (partOf (ntU r)) θ) ⟨m, hm⟩ -
        ((bodyR T (partOf (ntV r)) θ).mulVec (p (ntU r)).ofLp + bodyT T (partOf (ntV r)) θ) ⟨m, hm⟩) 0 η = 0 at h0
      rw [hL.fderiv, hLval η] at h0
      linarith
    have hdir_a : ⟪cross3 (bodyOmega T (partOf (ntV r)) η - bodyOmega T (partOf (ntU r)) η) (dNT r), aNT r⟫ = 0 := by
      let idx : Fin (5 * c) := ⟨5 * r.val + 3, by omega⟩
      have hr_div : idx.val / 5 = r.val := by dsimp [idx]; omega
      have hr_mod : idx.val % 5 = 3 := by dsimp [idx]; omega
      have heq_fn : (fun θ => F θ idx) = closureDirDot T (partOf (ntU r)) (partOf (ntV r)) (dNT r) (aNT r) := by
        ext θ; dsimp only [F, closureF]
        have hfin : (⟨idx.val / 5, by omega⟩ : Fin c) = r := Fin.ext hr_div
        rw [hr_mod]; simp [hfin]
      obtain ⟨L, hL, hLval⟩ := closureDirDot_hasFDerivAt_zero T (partOf (ntU r)) (partOf (ntV r)) (dNT r) (aNT r)
      have h0 := hcomp idx
      rw [heq_fn] at h0
      change fderiv ℝ (fun θ => ∑ s : Fin 3,
        ((bodyR T (partOf (ntU r)) θ)ᵀ.mulVec ((bodyR T (partOf (ntV r)) θ).mulVec (dNT r).ofLp)) s * (aNT r).ofLp s) 0 η = 0 at h0
      rw [hL.fderiv, hLval η] at h0
      exact h0
    have hdir_b : ⟪cross3 (bodyOmega T (partOf (ntV r)) η - bodyOmega T (partOf (ntU r)) η) (dNT r), bNT r⟫ = 0 := by
      let idx : Fin (5 * c) := ⟨5 * r.val + 4, by omega⟩
      have hr_div : idx.val / 5 = r.val := by dsimp [idx]; omega
      have hr_mod : idx.val % 5 = 4 := by dsimp [idx]; omega
      have heq_fn : (fun θ => F θ idx) = closureDirDot T (partOf (ntU r)) (partOf (ntV r)) (dNT r) (bNT r) := by
        ext θ; dsimp only [F, closureF]
        have hfin : (⟨idx.val / 5, by omega⟩ : Fin c) = r := Fin.ext hr_div
        rw [hr_mod]; simp [hfin]
      obtain ⟨L, hL, hLval⟩ := closureDirDot_hasFDerivAt_zero T (partOf (ntU r)) (partOf (ntV r)) (dNT r) (bNT r)
      have h0 := hcomp idx
      rw [heq_fn] at h0
      change fderiv ℝ (fun θ => ∑ s : Fin 3,
        ((bodyR T (partOf (ntU r)) θ)ᵀ.mulVec ((bodyR T (partOf (ntV r)) θ).mulVec (dNT r).ofLp)) s * (bNT r).ofLp s) 0 η = 0 at h0
      rw [hL.fderiv, hLval η] at h0
      exact h0
    have hdir_d : ⟪cross3 (bodyOmega T (partOf (ntV r)) η - bodyOmega T (partOf (ntU r)) η) (dNT r), dNT r⟫ = 0 := by
      rw [inner_cross3]; simp only [cross3]; ring
    have hfr := hfr_spec r
    have hdet_fr : ⟪cross3 (dNT r) (aNT r), bNT r⟫ ≠ 0 := by
      rw [← hfr.2.2.2.2.2, real_inner_self_eq_norm_sq, hfr.2.1]; norm_num
    refine ⟨?_, eq_zero_of_inner_three hdet_fr hdir_d hdir_a hdir_b⟩
    ext j
    exact hpos_a j.val j.isLt
  -- Pick 3 distinct neighbors of w0 (since G.degree w0 ≥ 3)
  have hnb3 : ∃ w1 w2 w3 : Fin n, G.Adj w0 w1 ∧ G.Adj w0 w2 ∧ G.Adj w0 w3 ∧
      w1 ≠ w2 ∧ w1 ≠ w3 ∧ w2 ≠ w3 := by
    have hc3 : 3 ≤ (G.neighborFinset w0).card := by rwa [SimpleGraph.card_neighborFinset_eq_degree]
    obtain ⟨w1, hw1⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset w0).card)
    have hc2 : 0 < ((G.neighborFinset w0).erase w1).card := by
      rw [Finset.card_erase_of_mem hw1]; omega
    obtain ⟨w2, hw2⟩ := Finset.card_pos.mp hc2
    have hw2_mem : w2 ∈ G.neighborFinset w0 := Finset.mem_of_mem_erase hw2
    have h12 : w1 ≠ w2 := (Finset.ne_of_mem_erase hw2).symm
    have hc1 : 0 < (((G.neighborFinset w0).erase w1).erase w2).card := by
      rw [Finset.card_erase_of_mem hw2, Finset.card_erase_of_mem hw1]; omega
    obtain ⟨w3, hw3⟩ := Finset.card_pos.mp hc1
    have hw3_e1 : w3 ∈ (G.neighborFinset w0).erase w1 := Finset.mem_of_mem_erase hw3
    have hw3_mem : w3 ∈ G.neighborFinset w0 := Finset.mem_of_mem_erase hw3_e1
    exact ⟨w1, w2, w3, (G.mem_neighborFinset _ _).mp hw1, (G.mem_neighborFinset _ _).mp hw2_mem,
      (G.mem_neighborFinset _ _).mp hw3_mem, h12, (Finset.ne_of_mem_erase hw3_e1).symm,
      (Finset.ne_of_mem_erase hw3).symm⟩
  obtain ⟨w1, w2, w3, hw01, hw02, hw03, hw12, hw13, hw23⟩ := hnb3
  have hw0_1 : w0 ≠ w1 := G.ne_of_adj hw01
  have hw0_2 : w0 ≠ w2 := G.ne_of_adj hw02
  have hw0_3 : w0 ≠ w3 := G.ne_of_adj hw03
  have hdet_w0 : ⟪cross3 (p w1 - p w0) (p w2 - p w0), p w3 - p w0⟫ ≠ 0 :=
    generic_det3_ne_zero hp hw0_1 hw0_2 hw0_3 hw12 hw13 hw23
  -- Helper: every vertex u has 2 distinct G-neighbors (from G.degree u ≥ 2)
  have hnb2 : ∀ u : Fin n, ∃ v1 v2 : Fin n, G.Adj u v1 ∧ G.Adj u v2 ∧ v1 ≠ v2 := fun u => by
    have hc2 : 2 ≤ (G.neighborFinset u).card := by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg u
    obtain ⟨v1, hv1⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset u).card)
    obtain ⟨v2, hv2⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hv1]; omega :
      0 < ((G.neighborFinset u).erase v1).card)
    exact ⟨v1, v2, (G.mem_neighborFinset _ _).mp hv1, (G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase hv2),
      (Finset.ne_of_mem_erase hv2).symm⟩
  -- Key Step 1: fderiv ℝ F 0 is INJECTIVE!
  have hDF0_inj : Function.Injective (fderiv ℝ F 0) := by
    rw [injective_iff_map_eq_zero]
    intro η hη0
    have hnt_inf := hF_fderiv0 η hη0
    -- Every G-edge (u, v) agrees infinitesimally at both endpoints
    let pdot : Fin n → E3 := fun u => cross3 (bodyOmega T (partOf u) η) (p u) + bodyVel T (partOf u) η
    have hagree_inf : ∀ u v : Fin n, G.Adj u v →
        pdot v = cross3 (bodyOmega T (partOf u) η) (p v) + bodyVel T (partOf u) η := fun u v huv => by
      by_cases hsame : partOf u = partOf v
      · simp [pdot, hsame]
      · have hce : s(u, v) ∈ CE := (hCE_mem u v).mpr ⟨huv, hsame⟩
        by_cases hte : s(u, v) ∈ TE
        · obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hte
          have hi0 : i.val ≠ 0 := (Finset.mem_filter.mp hi).2
          have htu_p := htreeU_part i hi0
          have htv_p := htreeV_part i hi0
          have hne_tv : treeU i ≠ treeV i := G.ne_of_adj (htree_adj i hi0)
          rcases Sym2.eq_iff.mp heq with ⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩
          · rw [← hu_eq, ← hv_eq, htu_p]
            have hpv := hunitAxis_eq (treeU i) (treeV i) hne_tv
            simpa [pdot, htv_p, T, ← hpv] using body_tree_agree_inf T hi0 η ‖p (treeV i) - p (treeU i)‖
          · rw [← hu_eq, ← hv_eq, htv_p]
            simpa [pdot, htu_p, T] using (body_tree_agree_inf T hi0 η 0).symm
        · have hnte : s(u, v) ∈ NTE := Finset.mem_sdiff.mpr ⟨hce, hte⟩
          let r : Fin c := eNTE.symm ⟨s(u, v), hnte⟩
          have heq : s(ntU r, ntV r) = s(u, v) :=
            (eNTE r).1.out_eq.trans (congrArg Subtype.val (eNTE.apply_symm_apply ⟨s(u, v), hnte⟩))
          obtain ⟨hpos, hdir⟩ := hnt_inf r
          have hne_nt : ntU r ≠ ntV r := G.ne_of_adj (hnt_adj r)
          have hpos_v : cross3 (bodyOmega T (partOf (ntU r)) η) (p (ntV r)) + bodyVel T (partOf (ntU r)) η =
              cross3 (bodyOmega T (partOf (ntV r)) η) (p (ntV r)) + bodyVel T (partOf (ntV r)) η := by
            have hpv := hunitAxis_eq (ntU r) (ntV r) hne_nt
            rw [hpv]
            ext j
            have h1 := congrFun (congrArg WithLp.ofLp hpos) j
            have h2 := congrFun (congrArg WithLp.ofLp hdir) j
            rcases ((by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) j) with rfl | rfl | rfl <;>
              simp [cross3, dNT] at h1 h2 ⊢ <;> linear_combination h1 - ‖p (ntV r) - p (ntU r)‖ * h2
          rcases Sym2.eq_iff.mp heq with ⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩
          · rw [← hu_eq, ← hv_eq]; exact hpos_v.symm
          · rw [← hu_eq, ← hv_eq]; exact hpos
    -- toCoords pdot ∈ ker (rigMap (square G) p)
    have hpdot_ker : toCoords pdot ∈ LinearMap.ker (rigMap (square G) p) := by
      rw [mem_ker_rigMap_iff]
      intro a b hab
      rw [ofCoords_toCoords]
      have hcommon : ∃ idx : Fin k,
          pdot a = cross3 (bodyOmega T idx η) (p a) + bodyVel T idx η ∧
          pdot b = cross3 (bodyOmega T idx η) (p b) + bodyVel T idx η := by
        have hrel : G.Adj a b ∨ ∃ w, G.Adj a w ∧ G.Adj w b := by
          rcases hab.2 with h | (h1 | ⟨w, hw1, hw2⟩)
          · exact h
          · exact Or.inl h1.symm
          · exact Or.inr ⟨w, hw2.symm, hw1.symm⟩
        rcases hrel with h | ⟨w, h1, h2⟩
        · exact ⟨partOf a, rfl, hagree_inf a b h⟩
        · exact ⟨partOf w, hagree_inf w a h1.symm, hagree_inf w b h2⟩
      obtain ⟨idx, ha, hb⟩ := hcommon
      rw [ha, hb]
      have hsub : (cross3 (bodyOmega T idx η) (p a) + bodyVel T idx η) -
          (cross3 (bodyOmega T idx η) (p b) + bodyVel T idx η) = cross3 (bodyOmega T idx η) (p a - p b) := by
        ext j; rcases ((by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) j) with rfl | rfl | rfl <;>
          simp [cross3] <;> ring
      rw [hsub, inner_cross3]; simp only [cross3]; ring
    -- By ker_rigMap_eq_infIsomSubspace, toCoords pdot ∈ infIsomSubspace p!
    have hpdot_iso : toCoords pdot ∈ infIsomSubspace p := by
      rwa [← ker_rigMap_eq_infIsomSubspace hn hGR hp]
    -- pdot vanishes on w0, w1, w2, w3
    have hO0 : bodyOmega T r0 η = 0 := by unfold bodyOmega; simp [r0]
    have hV0 : bodyVel T r0 η = 0 := by unfold bodyVel; simp [r0]
    have hc0 : ∀ x : E3, cross3 0 x = 0 := fun x => by
      ext j; rcases ((by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) j) with rfl | rfl | rfl <;> simp [cross3]
    have hpdot_w0 : pdot w0 = 0 := by simp [pdot, hpartOf_w0, hO0, hV0, hc0]
    have hpdot_w1 : pdot w1 = 0 := by
      rw [hagree_inf w0 w1 hw01, hpartOf_w0, hO0, hV0, hc0, add_zero]
    have hpdot_w2 : pdot w2 = 0 := by
      rw [hagree_inf w0 w2 hw02, hpartOf_w0, hO0, hV0, hc0, add_zero]
    have hpdot_w3 : pdot w3 = 0 := by
      rw [hagree_inf w0 w3 hw03, hpartOf_w0, hO0, hV0, hc0, add_zero]
    -- Hence pdot vanishes on EVERY vertex u : Fin n!
    have hpdot_all : ∀ u : Fin n, pdot u = 0 := fun u => by
      have h0 : ⟪pdot u, p u - p w0⟫ = 0 := by
        have := hpdot_iso u w0; simpa [ofCoords_toCoords, hpdot_w0] using this
      have h1 : ⟪pdot u, p u - p w1⟫ = 0 := by
        have := hpdot_iso u w1; simpa [ofCoords_toCoords, hpdot_w1] using this
      have h2 : ⟪pdot u, p u - p w2⟫ = 0 := by
        have := hpdot_iso u w2; simpa [ofCoords_toCoords, hpdot_w2] using this
      have h3 : ⟪pdot u, p u - p w3⟫ = 0 := by
        have := hpdot_iso u w3; simpa [ofCoords_toCoords, hpdot_w3] using this
      refine eq_zero_of_inner_three hdet_w0 ?_ ?_ ?_
      · have : p w1 - p w0 = (p u - p w0) - (p u - p w1) := by abel
        rw [this, inner_sub_right, h0, h1, sub_self]
      · have : p w2 - p w0 = (p u - p w0) - (p u - p w2) := by abel
        rw [this, inner_sub_right, h0, h2, sub_self]
      · have : p w3 - p w0 = (p u - p w0) - (p u - p w3) := by abel
        rw [this, inner_sub_right, h0, h3, sub_self]
    -- Therefore bodyOmega T i η = 0 for EVERY part i : Fin k!
    have hO_all : ∀ i : Fin k, bodyOmega T i η = 0 := fun i => by
      obtain ⟨u, hu⟩ := P.nonempty_of_mem_parts (ePart i).2
      have hpi : partOf u = i := (hpartOf_iff u i).mp hu
      obtain ⟨v1, v2, hv1, hv2, hv12⟩ := hnb2 u
      have hu0 : cross3 (bodyOmega T i η) (p u) + bodyVel T i η = 0 := by
        have := hpdot_all u; simpa [pdot, hpi] using this
      have hv10 : cross3 (bodyOmega T i η) (p v1) + bodyVel T i η = 0 := by
        have := (hagree_inf u v1 hv1).symm.trans (hpdot_all v1); simpa [hpi] using this
      have hv20 : cross3 (bodyOmega T i η) (p v2) + bodyVel T i η = 0 := by
        have := (hagree_inf u v2 hv2).symm.trans (hpdot_all v2); simpa [hpi] using this
      have hc1 : cross3 (bodyOmega T i η) (p v1 - p u) = 0 := by
        ext j
        have a := congrFun (congrArg WithLp.ofLp hv10) j
        have b := congrFun (congrArg WithLp.ofLp hu0) j
        rcases ((by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) j) with rfl | rfl | rfl <;>
          simp [cross3] at a b ⊢ <;> linarith
      have hc2 : cross3 (bodyOmega T i η) (p v2 - p u) = 0 := by
        ext j
        have a := congrFun (congrArg WithLp.ofLp hv20) j
        have b := congrFun (congrArg WithLp.ofLp hu0) j
        rcases ((by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) j) with rfl | rfl | rfl <;>
          simp [cross3] at a b ⊢ <;> linarith
      exact eq_zero_of_cross3_eq_zero hc1 hc2
        (generic_cross_ne_zero (by omega) hp (G.ne_of_adj hv1) (G.ne_of_adj hv2) hv12)
    -- Therefore η = 0!
    ext j
    let i : Fin k := ⟨j.val + 1, by omega⟩
    have hi0 : i.val ≠ 0 := by dsimp [i]; omega
    have hstep : bodyOmega T i η = bodyOmega T (T.par i) η + η j • T.dT i := by
      conv_lhs => unfold bodyOmega
      rw [dif_neg hi0]
      have hj_eq : (⟨i.val - 1, by have := T.hk; omega⟩ : Fin (k - 1)) = j := Fin.ext (Nat.add_sub_cancel j.val 1)
      rw [hj_eq]
    rw [hO_all i, hO_all (T.par i), zero_add] at hstep
    have hnorm : |η j| * 1 = 0 := by
      have h := congrArg norm hstep.symm
      simpa [norm_smul, T.dT_norm i] using h
    exact abs_eq_zero.mp (by linarith)
  -- Immediately: k - 1 ≤ 5 * c, hence 6 * k - 6 ≤ 5 * m!
  have hdim_le : k - 1 ≤ 5 * c := by
    have hle := LinearMap.finrank_le_finrank_of_injective (f := (fderiv ℝ F 0).toLinearMap) hDF0_inj
    simpa [Module.finrank_fin_fun] using hle
  -- Now prove 6 * k ≤ 5 * m + 5 by contradiction!
  by_contra hgt
  push Not at hgt
  have hkm_eq : k - 1 = 5 * c := by omega
  have hc_pos : 1 ≤ c := by omega
  -- Apply Module 4 (via closure_exists_second_zero) to get a second zero θs ≠ 0!
  obtain ⟨θs, hθs_Ico, hθs_ne, hθs_nt⟩ :=
    closure_exists_second_zero T (fun r => partOf (ntU r)) (fun r => partOf (ntV r))
      (fun r => p (ntU r)) dNT aNT bNT (fun r => hunitAxis_norm _ _) hfr_spec hkm_eq hc_pos hDF0_inj
  -- Construct non-congruent realization q : Fin n → E3 with all square G edge lengths preserved!
  let q : Fin n → E3 := fun u =>
    WithLp.toLp 2 ((bodyR T (partOf u) θs).mulVec (p u).ofLp + bodyT T (partOf u) θs)
  have hagree_fin : ∀ u v : Fin n, G.Adj u v →
      q v = WithLp.toLp 2 ((bodyR T (partOf u) θs).mulVec (p v).ofLp + bodyT T (partOf u) θs) := fun u v huv => by
    by_cases hsame : partOf u = partOf v
    · simp [q, hsame]
    · have hce : s(u, v) ∈ CE := (hCE_mem u v).mpr ⟨huv, hsame⟩
      by_cases hte : s(u, v) ∈ TE
      · obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hte
        have hi0 : i.val ≠ 0 := (Finset.mem_filter.mp hi).2
        have htu_p := htreeU_part i hi0
        have htv_p := htreeV_part i hi0
        have hne_tv : treeU i ≠ treeV i := G.ne_of_adj (htree_adj i hi0)
        rcases Sym2.eq_iff.mp heq with ⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩
        · rw [← hu_eq, ← hv_eq]
          have hpv := hunitAxis_eq (treeU i) (treeV i) hne_tv
          have h := body_tree_agree_finite T hi0 θs ‖p (treeV i) - p (treeU i)‖
          simpa [q, htu_p, htv_p, T, ← hpv] using congrArg (WithLp.toLp 2) h
        · rw [← hu_eq, ← hv_eq]
          have h := (body_tree_agree_finite T hi0 θs 0).symm
          simpa [q, htu_p, htv_p, T] using congrArg (WithLp.toLp 2) h
      · have hnte : s(u, v) ∈ NTE := Finset.mem_sdiff.mpr ⟨hce, hte⟩
        let rc : Fin c := eNTE.symm ⟨s(u, v), hnte⟩
        have heq : s(ntU rc, ntV rc) = s(u, v) :=
          (eNTE rc).1.out_eq.trans (congrArg Subtype.val (eNTE.apply_symm_apply ⟨s(u, v), hnte⟩))
        obtain ⟨hpos_u, hdir_eq⟩ := hθs_nt rc
        have hpos_v : (bodyR T (partOf (ntU rc)) θs).mulVec (p (ntV rc)).ofLp + bodyT T (partOf (ntU rc)) θs =
            (bodyR T (partOf (ntV rc)) θs).mulVec (p (ntV rc)).ofLp + bodyT T (partOf (ntV rc)) θs := by
          have hpv := hunitAxis_eq (ntU rc) (ntV rc) (G.ne_of_adj (hnt_adj rc))
          have hadd : (p (ntV rc)).ofLp = (p (ntU rc)).ofLp + ‖p (ntV rc) - p (ntU rc)‖ • (dNT rc).ofLp :=
            congrArg WithLp.ofLp hpv
          rw [hadd, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hdir_eq]
          rw [add_right_comm _ (‖p (ntV rc) - p (ntU rc)‖ • _),
              add_right_comm _ (‖p (ntV rc) - p (ntU rc)‖ • _), hpos_u]
        rcases Sym2.eq_iff.mp heq with ⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩
        · rw [← hu_eq, ← hv_eq]; exact congrArg (WithLp.toLp 2) hpos_v.symm
        · rw [← hu_eq, ← hv_eq]; exact congrArg (WithLp.toLp 2) hpos_u
  -- q preserves all square G distances!
  have hq_dist_sq : ∀ a b : Fin n, (square G).Adj a b → dist (q a) (q b) = dist (p a) (p b) := fun a b hab => by
    have hcommon : ∃ idx : Fin k,
        q a = WithLp.toLp 2 ((bodyR T idx θs).mulVec (p a).ofLp + bodyT T idx θs) ∧
        q b = WithLp.toLp 2 ((bodyR T idx θs).mulVec (p b).ofLp + bodyT T idx θs) := by
      have hrel : G.Adj a b ∨ ∃ w, G.Adj a w ∧ G.Adj w b := by
        rcases hab.2 with h | (h1 | ⟨w, hw1, hw2⟩)
        · exact h
        · exact Or.inl h1.symm
        · exact Or.inr ⟨w, hw2.symm, hw1.symm⟩
      rcases hrel with h | ⟨w, h1, h2⟩
      · exact ⟨partOf a, rfl, hagree_fin a b h⟩
      · exact ⟨partOf w, hagree_fin w a h1.symm, hagree_fin w b h2⟩
    obtain ⟨idx, ha, hb⟩ := hcommon
    rw [ha, hb]
    exact rigid_motion_dist (bodyR_ortho T idx θs) (bodyT T idx θs) (p a) (p b)
  -- By global rigidity of square G, ALL pairwise distances match!
  have hq_all_dist := hGR p q hp hq_dist_sq
  -- On {w0, w1, w2, w3}, q = p!
  have hR0 : bodyR T r0 θs = 1 := by unfold bodyR; simp [r0]
  have hT0 : bodyT T r0 θs = 0 := by unfold bodyT; simp [r0]
  have hqw0 : q w0 = p w0 := by simp [q, hpartOf_w0, hR0, hT0]
  have hqw1 : q w1 = p w1 := by rw [hagree_fin w0 w1 hw01, hpartOf_w0, hR0, hT0]; simp
  have hqw2 : q w2 = p w2 := by rw [hagree_fin w0 w2 hw02, hpartOf_w0, hR0, hT0]; simp
  have hqw3 : q w3 = p w3 := by rw [hagree_fin w0 w3 hw03, hpartOf_w0, hR0, hT0]; simp
  -- By eq_of_dist_eq_four, q = p everywhere!
  have hq_eq_p : ∀ u : Fin n, q u = p u := fun u =>
    eq_of_dist_eq_four hdet_w0
      (by have h := hq_all_dist u w0; rwa [hqw0] at h)
      (by have h := hq_all_dist u w1; rwa [hqw1] at h)
      (by have h := hq_all_dist u w2; rwa [hqw2] at h)
      (by have h := hq_all_dist u w3; rwa [hqw3] at h)
  -- On each part i, pick u ∈ part i and 2 neighbors -> bodyR T i θs = 1!
  have hR_all : ∀ i : Fin k, bodyR T i θs = 1 := fun i => by
    obtain ⟨u, hu⟩ := P.nonempty_of_mem_parts (ePart i).2
    have hpi : partOf u = i := (hpartOf_iff u i).mp hu
    obtain ⟨v1, v2, hv1, hv2, hv12⟩ := hnb2 u
    have hfix : ∀ x : Fin n, (x = u ∨ G.Adj u x) →
        WithLp.toLp 2 ((bodyR T i θs).mulVec (p x).ofLp) + WithLp.toLp 2 (bodyT T i θs) = p x := fun x hx => by
      have hqx : q x = WithLp.toLp 2 ((bodyR T i θs).mulVec (p x).ofLp + bodyT T i θs) := by
        rcases hx with rfl | hux
        · simp [q, hpi]
        · simpa [hpi] using hagree_fin u x hux
      have hqx' : WithLp.toLp 2 ((bodyR T i θs).mulVec (p x).ofLp) + WithLp.toLp 2 (bodyT T i θs) = q x := by
        rw [hqx]; rfl
      exact hqx'.trans (hq_eq_p x)
    exact (rot_eq_one_of_fixes_three (bodyR_ortho T i θs) (bodyR_det T i θs)
      (generic_cross_ne_zero (by omega) hp (G.ne_of_adj hv1) (G.ne_of_adj hv2) hv12)
      (hfix u (Or.inl rfl)) (hfix v1 (Or.inr hv1)) (hfix v2 (Or.inr hv2))).1
  -- Therefore θs = 0, contradicting hθs_ne!
  apply hθs_ne
  ext j
  let i : Fin k := ⟨j.val + 1, by omega⟩
  have hi0 : i.val ≠ 0 := by dsimp [i]; omega
  have hstep : bodyR T i θs = bodyR T (T.par i) θs * rodriguesMat (T.dT i) (θs j) := by
    conv_lhs => unfold bodyR
    rw [dif_neg hi0]
    have hj_eq : (⟨i.val - 1, by have := T.hk; omega⟩ : Fin (k - 1)) = j := Fin.ext (Nat.add_sub_cancel j.val 1)
    rw [hj_eq]
  rw [hR_all i, hR_all (T.par i), Matrix.one_mul] at hstep
  exact rodriguesMat_eq_one_iff (T.dT i) (T.dT_norm i) (hθs_Ico j) hstep.symm

-- =========================================================================
-- MAIN THEOREM: molecular-graph-global-rigidity-conjecture.R3.H2
-- =========================================================================

theorem molecular_necessity_R3_H2 :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 5 ≤ n → (∀ v, 2 ≤ G.degree v) →
      IsGloballyRigid (square G) →
      ∀ P : Finpartition (Finset.univ : Finset (Fin n)), 2 ≤ P.parts.card →
        (∀ X ∈ P.parts, ∀ u ∈ X, ∀ v ∈ X, u ≠ v → G.Adj u v) →
        6 * P.parts.card ≤ 5 * crossingEdges G P + 5 := by
  intro n G hn hdeg hGR P hP _hclique
  have hconn := connected_of_globallyRigid_square (by omega) hGR
  by_cases hall2 : ∀ v : Fin n, G.degree v = 2
  · exact two_regular_case hn hconn hall2 hGR P hP
  · push Not at hall2
    obtain ⟨w0, hw0⟩ := hall2
    have hw03 : 3 ≤ G.degree w0 := by have := hdeg w0; omega
    exact molecular_closure_step hn hconn hdeg hGR P hP hw03

end
end MolRigidityR3H2

theorem OMA.solution : OMA.R_molecular_graph_global_rigidity_conjecture_R3.H2 :=
  MolRigidityR3H2.molecular_necessity_R3_H2
