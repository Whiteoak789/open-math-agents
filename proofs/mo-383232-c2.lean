import OMAStatements.S_mo_383232_c2
import Mathlib

namespace W9_383232
open CategoryTheory CategoryTheory.Limits OMA.S_mo_383232_c2

theorem sigma_surj {K : Type} (F : K → Type) (x : ∐ F) : ∃ k y, Sigma.ι F k y = x := by
  obtain ⟨k, y, h⟩ := Cofan.inj_jointly_surjective_of_isColimit (coproductIsCoproduct F) x
  exact ⟨k, y, h⟩

theorem sigma_eq {K : Type} (F : K → Type) {k l : K} (y : F k) (z : F l)
    (h : Sigma.ι F k y = Sigma.ι F l z) : ∃ hkl : k = l, z = cast (by rw [hkl]) y :=
  (Cofan.inj_apply_eq_iff_of_isColimit (coproductIsCoproduct F) y z).mp h

theorem pi_ext' {K : Type} (F : K → Type) (x y : ∏ᶜ F) (h : ∀ k, Pi.π F k x = Pi.π F k y) :
    x = y := by
  apply Types.limit_ext
  rintro ⟨k⟩
  exact h k

theorem distrib_apply (I : Type) (J : I → Type) (X : ∀ i, J i → Type) (f : ∀ i, J i)
    (p : ∏ᶜ fun i => X i (f i)) (i : I) :
    Pi.π (fun i => ∐ fun j => X i j) i (distrib I J X (Sigma.ι (fun f : (∀ i, J i) => ∏ᶜ fun i => X i (f i)) f p)) =
      Sigma.ι (X i) (f i) (Pi.π (fun i => X i (f i)) i p) := by
  unfold distrib
  have h1 : (Sigma.ι (fun f : (∀ i, J i) => ∏ᶜ fun i => X i (f i)) f ≫
      Sigma.desc fun f => Pi.lift fun i => Pi.π (fun i => X i (f i)) i ≫ Sigma.ι (X i) (f i)) =
      Pi.lift fun i => Pi.π (fun i => X i (f i)) i ≫ Sigma.ι (X i) (f i) := Sigma.ι_desc _ _
  have h2 := ConcreteCategory.congr_hom h1 p
  simp only [types_comp_apply] at h2
  rw [h2, Types.pi_lift_π_apply]
  rfl

theorem bij (I : Type) (J : I → Type) (X : ∀ i, J i → Type) :
    Function.Bijective (distrib I J X) := by
  constructor
  · intro x y hxy
    obtain ⟨f, p, rfl⟩ := sigma_surj _ x
    obtain ⟨f', p', rfl⟩ := sigma_surj _ y
    have hi : ∀ i, Sigma.ι (X i) (f i) (Pi.π (fun i => X i (f i)) i p) =
        Sigma.ι (X i) (f' i) (Pi.π (fun i => X i (f' i)) i p') := by
      intro i
      rw [← distrib_apply, ← distrib_apply, hxy]
    have hf : f = f' := funext fun i => (sigma_eq _ _ _ (hi i)).1
    subst hf
    congr 1
    apply pi_ext'
    intro i
    obtain ⟨_, h⟩ := sigma_eq _ _ _ (hi i)
    rw [h]; rfl
  · intro z
    have hz : ∀ i, ∃ j y, Sigma.ι (X i) j y = Pi.π (fun i => ∐ fun j => X i j) i z := fun i => sigma_surj _ _
    choose f y hy using hz
    let p : ∏ᶜ fun i => X i (f i) := Pi.lift (f := fun i => X i (f i)) (P := PUnit)
      (fun i => TypeCat.ofHom (fun _ : PUnit => y i)) PUnit.unit
    refine ⟨Sigma.ι (fun f : (∀ i, J i) => ∏ᶜ fun i => X i (f i)) f p, ?_⟩
    apply pi_ext'
    intro i
    rw [distrib_apply, ← hy i]
    simp [p]

end W9_383232

theorem OMA.solution : type_of% @OMA.S_mo_383232_c2.main := by
  intro I J X
  exact (CategoryTheory.isIso_iff_bijective _).mpr (W9_383232.bij I J X)
