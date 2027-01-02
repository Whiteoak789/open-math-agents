import OMAReductions.R_molecular_graph_global_rigidity_conjecture_R3
import Mathlib

/-!
Problem: molecular-graph-global-rigidity-conjecture.R3.H1
Hendrickson's necessary condition in R^3: every globally rigid graph on n >= 5
vertices is 4-connected.

Proof: construct an algebraically independent realization p : Fin n -> R^3
(via uncountability of R and MvPolynomial.finSuccEquiv). If a vertex cut S of
size <= 3 separates a and b into distinct components of G \ S, pad S to a
3-element set S' avoiding {a, b}. Generic non-coplanarity implies the affine
plane through p(S') misses both p(a) and p(b). Reflecting the component of a
across that plane preserves all edge lengths of G while strictly changing
dist(p(a), p(b)), contradicting IsGloballyRigid G.
-/

open OMA.S_molecular_graph_global_rigidity_conjecture
open OMA.R_molecular_graph_global_rigidity_conjecture_R3
open scoped BigOperators RealInnerProductSpace

section MolecularRigidityR3H1

private lemma aeval_cons_eq_eval_map {k : ℕ} (x : Fin k → ℝ) (r : ℝ)
    (P : MvPolynomial (Fin (k + 1)) ℚ) :
    MvPolynomial.aeval (Fin.cons r x) P =
      Polynomial.eval r ((MvPolynomial.finSuccEquiv ℚ k P).map (MvPolynomial.aeval x).toRingHom) := by
  induction P using MvPolynomial.induction_on with
  | C q =>
    have hC : MvPolynomial.finSuccEquiv ℚ k (MvPolynomial.C q) = Polynomial.C (MvPolynomial.C q) := by
      simp [MvPolynomial.finSuccEquiv_apply, MvPolynomial.eval₂Hom_C]
    simp [hC]
  | add p q hp hq =>
    simp [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp]
    congr 1
    refine Fin.cases ?_ ?_ i
    · simp [MvPolynomial.finSuccEquiv_X_zero]
    · intro j
      simp [MvPolynomial.finSuccEquiv_X_succ]

private lemma exists_algIndep_fin : ∀ k : ℕ, ∃ x : Fin k → ℝ, AlgebraicIndependent ℚ x
  | 0 => ⟨Fin.elim0, algebraicIndependent_empty_type⟩
  | k + 1 => by
    obtain ⟨x, hx⟩ := exists_algIndep_fin k
    have hinj : Function.Injective (MvPolynomial.aeval (R := ℚ) x) :=
      algebraicIndependent_iff_injective_aeval.mp hx
    have : Countable (MvPolynomial (Fin k) ℚ) :=
      Function.Injective.countable
        (f := fun p : MvPolynomial (Fin k) ℚ =>
          Finsupp.onFinset p.support p.coeff fun _ h => MvPolynomial.mem_support_iff.mpr h)
        fun p q h => by
          ext m
          exact congrArg (fun f => f m) h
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
        intro h0
        apply hQ
        refine Polynomial.ext fun m => ?_
        have hm := congrArg (fun p => p.coeff m) h0
        simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at hm
        exact hinj (hm.trans (map_zero _).symm)
      exact (Polynomial.finite_setOfPred_isRoot hmap_ne).countable
    have hex_r : ∃ r : ℝ, r ∉ bad := by
      by_contra h
      push Not at h
      have huniv : (Set.univ : Set ℝ).Countable := hbad_cnt.mono fun r _ => h r
      exact not_countable (Set.countable_univ_iff.mp huniv)
    obtain ⟨r, hr⟩ := hex_r
    refine ⟨Fin.cons r x, algebraicIndependent_iff_injective_aeval.mpr ?_⟩
    rw [injective_iff_map_eq_zero]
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

private lemma exists_generic (n : ℕ) :
    ∃ p : Fin n → EuclideanSpace ℝ (Fin 3), IsGeneric p := by
  obtain ⟨x, hx⟩ := exists_algIndep_fin (n * 3)
  let e : Fin n × Fin 3 ≃ Fin (n * 3) := finProdFinEquiv
  refine ⟨fun i => WithLp.toLp 2 (fun j => x (e (i, j))), ?_⟩
  have hcomp : (fun c : Fin n × Fin 3 => (WithLp.toLp 2 (fun j => x (e (c.1, j)))) c.2) =
      x ∘ e := rfl
  rw [IsGeneric, hcomp]
  exact AlgebraicIndependent.comp hx e e.injective

private def cross3 (x y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0]

private lemma inner_cross3 (x y z : EuclideanSpace ℝ (Fin 3)) :
    ⟪cross3 x y, z⟫ =
      (x 1 * y 2 - x 2 * y 1) * z 0 +
      (x 2 * y 0 - x 0 * y 2) * z 1 +
      (x 0 * y 1 - x 1 * y 0) * z 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Fin.sum_univ_three, star_trivial, cross3, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

private lemma inner_cross3_left (x y : EuclideanSpace ℝ (Fin 3)) : ⟪cross3 x y, x⟫ = 0 := by
  rw [inner_cross3]; ring

private lemma inner_cross3_right (x y : EuclideanSpace ℝ (Fin 3)) : ⟪cross3 x y, y⟫ = 0 := by
  rw [inner_cross3]; ring

private lemma generic_det3_ne_zero {n : ℕ} {p : Fin n → EuclideanSpace ℝ (Fin 3)}
    (hp : IsGeneric p) {s0 s1 s2 w : Fin n}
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

private lemma reflect_dist_same {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ = 1) (c : ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) :
    dist (x - (2 * (⟪v, x⟫ - c)) • v) (y - (2 * (⟪v, y⟫ - c)) • v) = dist x y := by
  rw [dist_eq_norm, dist_eq_norm]
  have hsq : ‖(x - (2 * (⟪v, x⟫ - c)) • v) - (y - (2 * (⟪v, y⟫ - c)) • v)‖ ^ 2 = ‖x - y‖ ^ 2 := by
    have hrearr : (x - (2 * (⟪v, x⟫ - c)) • v) - (y - (2 * (⟪v, y⟫ - c)) • v) =
        (x - y) - (2 * ⟪v, x - y⟫) • v := by
      rw [inner_sub_right]
      module
    rw [hrearr, norm_sub_sq_real, norm_smul, hv, mul_one, Real.norm_eq_abs, sq_abs,
      inner_smul_right, real_inner_comm (x - y) v]
    ring
  nlinarith [norm_nonneg ((x - (2 * (⟪v, x⟫ - c)) • v) - (y - (2 * (⟪v, y⟫ - c)) • v)),
    norm_nonneg (x - y)]

private lemma reflect_dist_sq_mixed {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ = 1) (c : ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) :
    dist (x - (2 * (⟪v, x⟫ - c)) • v) y ^ 2 =
      dist x y ^ 2 + 4 * (⟪v, x⟫ - c) * (⟪v, y⟫ - c) := by
  rw [dist_eq_norm, dist_eq_norm]
  have hrearr : (x - (2 * (⟪v, x⟫ - c)) • v) - y = (x - y) - (2 * (⟪v, x⟫ - c)) • v := by
    module
  rw [hrearr, norm_sub_sq_real, norm_smul, hv, mul_one, Real.norm_eq_abs, sq_abs,
    inner_smul_right, real_inner_comm v (x - y), inner_sub_right]
  ring

theorem OMA.solution :
    OMA.R_molecular_graph_global_rigidity_conjecture_R3.H1 := by
  classical
  intro n G hn hrigid
  refine ⟨hn, fun S hS => ?_⟩
  by_contra hnotconn
  let U : Set (Fin n) := (↑S : Set (Fin n))ᶜ
  have hU_card : 2 ≤ (Finset.univ \ S).card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
    omega
  have hU_ne : Nonempty U := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ \ S).card)
    exact ⟨⟨x, (Finset.mem_sdiff.mp hx).2⟩⟩
  have hex_unreach : ∃ a b : U, ¬ (G.induce U).Reachable a b := by
    by_contra hall
    push Not at hall
    exact hnotconn ⟨hall⟩
  obtain ⟨au, bu, hunreach⟩ := hex_unreach
  let a : Fin n := au.1
  let b : Fin n := bu.1
  have haS : a ∉ S := au.2
  have hbS : b ∉ S := bu.2
  have hab : a ≠ b := by
    intro h
    apply hunreach
    have hsub : au = bu := Subtype.ext h
    rw [hsub]
  -- Pad S to a 3-element set S' disjoint from {a, b}
  let Avail : Finset (Fin n) := (Finset.univ.erase a).erase b \ S
  have hSsub : S ⊆ (Finset.univ.erase a).erase b := by
    intro s hs
    refine Finset.mem_erase.mpr ⟨fun h => hbS (h ▸ hs),
      Finset.mem_erase.mpr ⟨fun h => haS (h ▸ hs), Finset.mem_univ s⟩⟩
  have hAvail_card : 3 - S.card ≤ Avail.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSsub,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hAvail_card
  let S' : Finset (Fin n) := S ∪ T
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_right]
    intro x hx
    exact (Finset.mem_sdiff.mp (hTsub hx)).2
  have hS'card : S'.card = 3 := by
    rw [Finset.card_union_of_disjoint hdisj, hTcard]
    omega
  have haS' : a ∉ S' := by
    intro h
    rcases Finset.mem_union.mp h with h1 | h2
    · exact haS h1
    · have := (Finset.mem_sdiff.mp (hTsub h2)).1
      exact (Finset.mem_erase.mp (Finset.mem_erase.mp this).2).1 rfl
  have hbS' : b ∉ S' := by
    intro h
    rcases Finset.mem_union.mp h with h1 | h2
    · exact hbS h1
    · have := (Finset.mem_sdiff.mp (hTsub h2)).1
      exact (Finset.mem_erase.mp this).1 rfl
  obtain ⟨s0, s1, s2, h01, h02, h12, hS'eq⟩ := Finset.card_eq_three.mp hS'card
  have h0a : s0 ≠ a := fun h => haS' (hS'eq ▸ by simp [h])
  have h1a : s1 ≠ a := fun h => haS' (hS'eq ▸ by simp [h])
  have h2a : s2 ≠ a := fun h => haS' (hS'eq ▸ by simp [h])
  have h0b : s0 ≠ b := fun h => hbS' (hS'eq ▸ by simp [h])
  have h1b : s1 ≠ b := fun h => hbS' (hS'eq ▸ by simp [h])
  have h2b : s2 ≠ b := fun h => hbS' (hS'eq ▸ by simp [h])
  -- Pick a generic realization p and form the normal vector v to the plane through p(S')
  obtain ⟨p, hp⟩ := exists_generic n
  let n0 : EuclideanSpace ℝ (Fin 3) := cross3 (p s1 - p s0) (p s2 - p s0)
  have hda : ⟪n0, p a - p s0⟫ ≠ 0 := generic_det3_ne_zero hp h01 h02 h0a h12 h1a h2a
  have hdb : ⟪n0, p b - p s0⟫ ≠ 0 := generic_det3_ne_zero hp h01 h02 h0b h12 h1b h2b
  have hn0_ne : n0 ≠ 0 := by
    intro h
    apply hda
    rw [h, inner_zero_left]
  let v : EuclideanSpace ℝ (Fin 3) := ‖n0‖⁻¹ • n0
  have hv_norm : ‖v‖ = 1 := by
    dsimp only [v]
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn0_ne)]
  let c : ℝ := ⟪v, p s0⟫
  have hv_S' : ∀ s ∈ S', ⟪v, p s⟫ = c := by
    intro s hs
    rw [hS'eq] at hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · rfl
    · have h0 : ⟪v, p s - p s0⟫ = 0 := by
        dsimp only [v, n0]
        rw [inner_smul_left, inner_cross3_left, mul_zero]
      rw [inner_sub_right] at h0
      linarith
    · have h0 : ⟪v, p s - p s0⟫ = 0 := by
        dsimp only [v, n0]
        rw [inner_smul_left, inner_cross3_right, mul_zero]
      rw [inner_sub_right] at h0
      linarith
  have hv_S : ∀ s ∈ S, ⟪v, p s⟫ = c := fun s hs => hv_S' s (Finset.mem_union_left T hs)
  have hva : ⟪v, p a⟫ - c ≠ 0 := by
    have h1 : ⟪v, p a⟫ - c = ‖n0‖⁻¹ * ⟪n0, p a - p s0⟫ := by
      dsimp only [v, c]
      rw [← inner_sub_right, inner_smul_left]
      simp
    rw [h1]
    exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hn0_ne)) hda
  have hvb : ⟪v, p b⟫ - c ≠ 0 := by
    have h1 : ⟪v, p b⟫ - c = ‖n0‖⁻¹ * ⟪n0, p b - p s0⟫ := by
      dsimp only [v, c]
      rw [← inner_sub_right, inner_smul_left]
      simp
    rw [h1]
    exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hn0_ne)) hdb
  -- Reflect the connected component A of au in G \ S across the plane {⟪v, x⟫ = c}
  let A : Set (Fin n) := { x | ∃ hx : x ∈ U, (G.induce U).Reachable au ⟨x, hx⟩ }
  have haA : a ∈ A := ⟨au.2, SimpleGraph.Reachable.refl au⟩
  have hbA : b ∉ A := by
    rintro ⟨_, hreach⟩
    exact hunreach hreach
  have hno_cross : ∀ x y : Fin n, x ∈ A → y ∉ A → G.Adj x y → y ∈ S := by
    intro x y hx hy hadj
    by_contra hyS
    apply hy
    rcases hx with ⟨hxU, hreach⟩
    have hyU : y ∈ U := hyS
    refine ⟨hyU, hreach.trans (SimpleGraph.Adj.reachable ?_)⟩
    exact hadj
  let q : Fin n → EuclideanSpace ℝ (Fin 3) :=
    fun x => if x ∈ A then p x - (2 * (⟪v, p x⟫ - c)) • v else p x
  have hadj_dist : ∀ x y : Fin n, G.Adj x y → dist (q x) (q y) = dist (p x) (p y) := by
    intro x y hadj
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · simp only [q, hx, hy, ↓reduceIte]
      exact reflect_dist_same hv_norm c (p x) (p y)
    · have hyS : y ∈ S := hno_cross x y hx hy hadj
      simp only [q, hx, hy, ↓reduceIte]
      have hsq := reflect_dist_sq_mixed hv_norm c (p x) (p y)
      rw [hv_S y hyS, sub_self, mul_zero, add_zero] at hsq
      nlinarith [dist_nonneg (x := p x - (2 * (⟪v, p x⟫ - c)) • v) (y := p y),
        dist_nonneg (x := p x) (y := p y)]
    · have hxS : x ∈ S := hno_cross y x hy hx hadj.symm
      simp only [q, hx, hy, ↓reduceIte]
      rw [dist_comm, dist_comm (p x) (p y)]
      have hsq := reflect_dist_sq_mixed hv_norm c (p y) (p x)
      rw [hv_S x hxS, sub_self, mul_zero, add_zero] at hsq
      nlinarith [dist_nonneg (x := p y - (2 * (⟪v, p y⟫ - c)) • v) (y := p x),
        dist_nonneg (x := p y) (y := p x)]
    · simp only [q, hx, hy, ↓reduceIte]
  have heq_ab : dist (q a) (q b) = dist (p a) (p b) := hrigid p q hp hadj_dist a b
  have hsq_ab : dist (q a) (q b) ^ 2 = dist (p a) (p b) ^ 2 := by rw [heq_ab]
  simp only [q, haA, hbA, ↓reduceIte] at hsq_ab
  rw [reflect_dist_sq_mixed hv_norm c (p a) (p b)] at hsq_ab
  have hprod0 : 4 * (⟪v, p a⟫ - c) * (⟪v, p b⟫ - c) = 0 := by linarith
  have hprod_ne : 4 * (⟪v, p a⟫ - c) * (⟪v, p b⟫ - c) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hva) hvb
  exact hprod_ne hprod0

end MolecularRigidityR3H1
