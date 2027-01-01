import OMAStatements.S_mo_292654_c2
import Mathlib

namespace DrinfeldChart
open Polynomial OMA.S_mo_292654_c2

lemma additive_eval {R : Type} [CommRing R] {f : R[X]} (hf : IsAdditive f) (g h : R[X][X]) :
    f.eval₂ ((C : R[X] →+* R[X][X]).comp C) (g + h) =
      f.eval₂ ((C : R[X] →+* R[X][X]).comp C) g + f.eval₂ ((C : R[X] →+* R[X][X]).comp C) h := by
  let Φ : R[X] →+* R[X][X] := eval₂RingHom (C.comp C) h
  let Ψ : R[X][X] →+* R[X][X] := eval₂RingHom Φ g
  have hΦ : Φ.comp C = (C : R[X] →+* R[X][X]).comp C := by
    ext a <;> simp [Φ]
  have hΨ : Ψ.comp C = Φ := by
    ext a <;> simp [Ψ, Φ]
  have e := congrArg Ψ hf
  have l : Ψ ((f.map C).comp (X + C X)) = f.eval₂ ((C : R[X] →+* R[X][X]).comp C) (g + h) := by
    rw [comp, eval₂_map, hom_eval₂, ← RingHom.comp_assoc, hΨ, hΦ]
    simp [Ψ, Φ]
  have r1 : Ψ (f.map C) = f.eval₂ ((C : R[X] →+* R[X][X]).comp C) g := by
    change eval₂ Φ g (f.map C) = _
    rw [eval₂_map, hΦ]
  have r2 : Ψ (C f) = f.eval₂ ((C : R[X] →+* R[X][X]).comp C) h := by
    change eval₂ Φ g (C f) = _
    rw [eval₂_C]; rfl
  rw [l, _root_.map_add, r1, r2] at e
  exact e

lemma additive_scale {R : Type} [CommRing R] {f : R[X]} (hf : IsAdditive f) (u v : R) :
    IsAdditive (C u * f.comp (C v * X)) := by
  have e := additive_eval hf (C (C v) * X) (C (C v * X))
  have a : ∀ q : R[X][X], ((f.comp (C v * X)).map C).comp q =
      f.eval₂ ((C : R[X] →+* R[X][X]).comp C) (C (C v) * q) := by
    intro q
    rw [map_comp, comp_assoc, comp, eval₂_map]
    simp
  have b : C (f.comp (C v * X)) = f.eval₂ ((C : R[X] →+* R[X][X]).comp C) (C (C v * X)) := by
    rw [comp, hom_eval₂]
  have c := a X
  rw [comp_X] at c
  unfold IsAdditive
  rw [Polynomial.map_mul, mul_comp, a, map_C, C_comp, c, C_mul, b, ← mul_add, ← e]
  congr 2
  rw [C_mul]; ring

lemma linear_form {R : Type} [CommRing R] [IsDomain R] {σ τ : R[X]}
    (h1 : σ.comp τ = X) : ∃ (u : Rˣ) (b : R), σ = C (u : R) * X + C b := by
  have d : σ.natDegree * τ.natDegree = 1 := by rw [← natDegree_comp, h1, natDegree_X]
  have ds := Nat.eq_one_of_mul_eq_one_right d
  have dt := Nat.eq_one_of_mul_eq_one_left d
  have l := leadingCoeff_comp (p := σ) (q := τ) (by omega)
  rw [h1, leadingCoeff_X, ds, pow_one] at l
  refine ⟨Units.mkOfMulEqOne _ _ l.symm, σ.coeff 0, ?_⟩
  have := eq_X_add_C_of_natDegree_le_one (p := σ) (by omega)
  rw [Units.val_mkOfMulEqOne, leadingCoeff, ds]
  exact this

lemma ds_zero {A R : Type} [CommRing A] [CommRing R] [Algebra A R] {φ : A → R[X]}
    (h : DrinfeldStructure A R φ) : φ 0 = 0 := by
  have := h.map_add 0 0
  rw [add_zero] at this
  exact left_eq_add.mp this

lemma ds_iff {A R : Type} [CommRing A] [CommRing R] [IsDomain R] [Algebra A R]
    {φ : A → R[X]} (h : DrinfeldStructure A R φ) {σ τ : R[X]}
    (h1 : σ.comp τ = X) (h2 : τ.comp σ = X) :
    DrinfeldStructure A R (fun a => (σ.comp (φ a)).comp τ) ↔ ∃ u : Rˣ, σ = C (u : R) * X := by
  constructor
  · intro h'
    obtain ⟨u, b, hs⟩ := linear_form h1
    have z := ds_zero h'
    simp only [ds_zero h, hs] at z
    refine ⟨u, ?_⟩
    have hb : b = 0 := by simpa using z
    rw [hs, hb]; simp
  · rintro ⟨u, hs⟩
    have ht : τ = C ((u⁻¹ : Rˣ) : R) * X := by
      have e : C (u : R) * τ = X := by rw [← h1, hs]; simp
      rw [← e, ← mul_assoc, ← C_mul]; simp
    have form : ∀ a, (σ.comp (φ a)).comp τ =
        C (u : R) * (φ a).comp (C ((u⁻¹ : Rˣ) : R) * X) := by
      intro a; rw [hs, ht]; simp
    have dt : (C ((u⁻¹ : Rˣ) : R) * X).natDegree = 1 := natDegree_C_mul_X _ (Units.ne_zero _)
    constructor
    · intro a
      simp only [form]
      exact additive_scale (h.additive a) _ _
    · intro a b
      simp only [form]
      rw [h.map_add, add_comp, mul_add]
    · intro a b
      simp only [h.map_mul]
      have : ((σ.comp (φ a)).comp τ).comp ((σ.comp (φ b)).comp τ) =
          ((σ.comp (φ a)).comp (τ.comp σ)).comp ((φ b).comp τ) := by
        simp only [comp_assoc]
      rw [this, h2, comp_X]
      simp only [comp_assoc]
    · simp only [h.map_one, comp_X, h1]
    · intro a
      simp only [form]
      rw [coeff_C_mul, comp_C_mul_X_coeff, h.tangent, pow_one, mul_comm, mul_assoc]
      simp
    · obtain ⟨a, ha, hl⟩ := h.nontrivial
      refine ⟨a, ?_, ?_⟩
      · simp only [form]
        rw [natDegree_C_mul (Units.ne_zero u), natDegree_comp, dt, mul_one]
        exact ha
      · simp only [form]
        rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_comp (by omega)]
        refine u.isUnit.mul (hl.mul (IsUnit.pow _ ?_))
        rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X, mul_one]
        exact Units.isUnit _

end DrinfeldChart

open DrinfeldChart Polynomial OMA.S_mo_292654_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_292654_c2.main := by
  intro A R _ _ _ _ p _ _ φ h σ τ h1 h2
  refine ⟨ds_iff h h1 h2, ⟨fun e => ?_, ?_⟩, fun b hs hb h' => hb ?_⟩
  · obtain ⟨u, b, hs⟩ := linear_form h1
    have hu : (u : R) = 1 := by
      have e0 := congrArg (fun q => (q.coeff 0).coeff 1) e
      rw [hs] at e0
      simpa [mul_add, coeff_X, coeff_C] using e0
    exact ⟨b, by rw [hs, hu]; simp⟩
  · rintro ⟨b, rfl⟩
    simp; ring
  · obtain ⟨u, hu⟩ := (ds_iff h h1 h2).mp h'
    have := congrArg (fun q => q.coeff 0) (hs.symm.trans hu)
    simpa using this
