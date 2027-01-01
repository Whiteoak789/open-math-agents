import OMAStatements.S_mo_387210_c2
import Mathlib

open CategoryTheory Bicategory OMA.S_mo_387210_c2

namespace TwoAdj

universe w v u
variable {B : Type u} [Bicategory.{w, v} B] {a b : B} {l : a ⟶ b} {r : b ⟶ a}

/-- the postcomposition bijections of an adjunction -/
private def post (adj : l ⊣ r) : PostAdj l r where
  e _ _ := adj.homEquiv₂
  nat_left {k f f' g} x y := by
    simp only [Adjunction.homEquiv₂_apply]
    calc (ρ_ f').inv ≫ f' ◁ adj.unit ≫ (α_ f' l r).inv ≫ (x ▷ l ≫ y) ▷ r
        = (ρ_ f').inv ≫ (f' ◁ adj.unit ≫ x ▷ (l ≫ r)) ≫ (α_ f l r).inv ≫ y ▷ r := by simp
      _ = _ := by rw [whisker_exchange]; simp
  nat_right y z := by simp [Adjunction.homEquiv₂_apply]
  nat_obj h y := by simp [Adjunction.homEquiv₂_apply]

/-- the precomposition bijections of an adjunction -/
private def pre (adj : l ⊣ r) : PreAdj l r where
  e _ _ := adj.homEquiv₁
  nat_left x y := by simp [Adjunction.homEquiv₁_apply]
  nat_right {c f g g'} y z := by
    simp only [Adjunction.homEquiv₁_apply]
    calc r ◁ (y ≫ l ◁ z) ≫ (α_ r l g').inv ≫ adj.counit ▷ g' ≫ (λ_ g').hom
        = r ◁ y ≫ (α_ r l g).inv ≫ ((r ≫ l) ◁ z ≫ adj.counit ▷ g') ≫ (λ_ g').hom := by simp
      _ = _ := by rw [whisker_exchange]; simp
  nat_obj h y := by simp [Adjunction.homEquiv₁_apply]

private lemma post_formula (E : PostAdj l r) {k : B} (f : k ⟶ a) (g : k ⟶ b) (y : f ≫ l ⟶ g) :
    E.e f g y = (ρ_ f).inv ≫ f ◁ E.e (𝟙 a) l (λ_ l).hom ≫ (α_ f l r).inv ≫ y ▷ r := by
  have h : y = (ρ_ f).inv ▷ l ≫ ((α_ f (𝟙 a) l).hom ≫ f ◁ (λ_ l).hom) ≫ y := by simp
  conv_lhs => rw [h, E.nat_left, E.nat_right, E.nat_obj]
  simp

private lemma pre_formula (E : PreAdj l r) {c : B} (f : a ⟶ c) (g : b ⟶ c) (y : f ⟶ l ≫ g) :
    E.e f g y = r ◁ y ≫ (α_ r l g).inv ≫ E.e l (𝟙 b) (ρ_ l).inv ▷ g ≫ (λ_ g).hom := by
  have h : y = y ≫ ((ρ_ l).inv ▷ g ≫ (α_ l (𝟙 b) g).hom) ≫ l ◁ (λ_ g).hom := by simp
  conv_lhs => rw [h, E.nat_left, E.nat_right, E.nat_obj]
  simp

/-- unit and counit from the postcomposition bijections -/
private def ofPost (E : PostAdj l r) : l ⊣ r where
  unit := E.e (𝟙 a) l (λ_ l).hom
  counit := (E.e r (𝟙 b)).symm (λ_ r).inv
  left_triangle := by
    apply (E.e _ _).injective
    have h1 : leftZigzag (E.e (𝟙 a) l (λ_ l).hom) ((E.e r (𝟙 b)).symm (λ_ r).inv) =
        E.e (𝟙 a) l (λ_ l).hom ▷ l ≫ ((α_ l r l).hom ≫ l ◁ (E.e r (𝟙 b)).symm (λ_ r).inv) := by
      simp [leftZigzag, bicategoricalComp]
    rw [h1, E.nat_left, E.nat_obj, Equiv.apply_symm_apply, E.nat_right]
    simp
  right_triangle := by
    have h := post_formula E r (𝟙 b) ((E.e r (𝟙 b)).symm (λ_ r).inv)
    rw [Equiv.apply_symm_apply] at h
    refine Eq.trans ?_ (congrArg ((ρ_ r).hom ≫ ·) h.symm)
    simp [rightZigzag, bicategoricalComp]

/-- unit and counit from the precomposition bijections -/
private def ofPre (E : PreAdj l r) : l ⊣ r where
  unit := (E.e (𝟙 a) r).symm (ρ_ r).hom
  counit := E.e l (𝟙 b) (ρ_ l).inv
  left_triangle := by
    apply (E.e _ _).injective
    have h1 : leftZigzag ((E.e (𝟙 a) r).symm (ρ_ r).hom) (E.e l (𝟙 b) (ρ_ l).inv) =
        ((E.e (𝟙 a) r).symm (ρ_ r).hom ▷ l ≫ (α_ l r l).hom) ≫ l ◁ E.e l (𝟙 b) (ρ_ l).inv := by
      simp [leftZigzag, bicategoricalComp]
    rw [h1, E.nat_right, E.nat_obj, Equiv.apply_symm_apply, E.nat_left]
    simp
  right_triangle := by
    have h := pre_formula E (𝟙 a) r ((E.e (𝟙 a) r).symm (ρ_ r).hom)
    rw [Equiv.apply_symm_apply] at h
    refine Eq.trans ?_ (congrArg (· ≫ (λ_ r).inv) h.symm)
    simp [rightZigzag, bicategoricalComp]

private lemma PostAdj.ext' {E E' : PostAdj l r}
    (h : ∀ (k : B) (f : k ⟶ a) (g : k ⟶ b) (y : f ≫ l ⟶ g), E.e f g y = E'.e f g y) : E = E' := by
  have : @PostAdj.e _ _ _ _ _ _ E = @PostAdj.e _ _ _ _ _ _ E' := by
    funext k f g
    exact Equiv.ext (h k f g)
  cases E; cases E'
  cases this
  rfl

private lemma PreAdj.ext' {E E' : PreAdj l r}
    (h : ∀ (c : B) (f : a ⟶ c) (g : b ⟶ c) (y : f ⟶ l ≫ g), E.e f g y = E'.e f g y) : E = E' := by
  have : @PreAdj.e _ _ _ _ _ _ E = @PreAdj.e _ _ _ _ _ _ E' := by
    funext k f g
    exact Equiv.ext (h k f g)
  cases E; cases E'
  cases this
  rfl

private def postEquiv : (l ⊣ r) ≃ PostAdj l r where
  toFun := post
  invFun := ofPost
  left_inv adj := by
    apply Bicategory.Adjunction.ext
    · change adj.homEquiv₂ (λ_ l).hom = _
      rw [Adjunction.homEquiv₂_apply]
      bicategory
    · change adj.homEquiv₂.symm (λ_ r).inv = _
      rw [Adjunction.homEquiv₂_symm_apply]
      bicategory
  right_inv E := PostAdj.ext' fun k f g y => by
    rw [post_formula E]
    exact Adjunction.homEquiv₂_apply _ _

private def preEquiv : (l ⊣ r) ≃ PreAdj l r where
  toFun := pre
  invFun := ofPre
  left_inv adj := by
    apply Bicategory.Adjunction.ext
    · change adj.homEquiv₁.symm (ρ_ r).hom = _
      rw [Adjunction.homEquiv₁_symm_apply]
      bicategory
    · change adj.homEquiv₁ (ρ_ l).inv = _
      rw [Adjunction.homEquiv₁_apply]
      bicategory
  right_inv E := PreAdj.ext' fun k f g y => by
    rw [pre_formula E]
    exact Adjunction.homEquiv₁_apply _ _

private theorem corr (l : a ⟶ b) (r : b ⟶ a) : Correspond l r :=
  ⟨⟨postEquiv, fun adj _ _ _ y => adj.homEquiv₂_apply y⟩,
    ⟨preEquiv, fun adj _ _ _ y => adj.homEquiv₁_apply y⟩⟩

end TwoAdj

theorem OMA.solution : type_of% @OMA.S_mo_387210_c2.main :=
  ⟨fun _ _ _ _ l r => TwoAdj.corr l r, fun _ _ L R => TwoAdj.corr L R⟩
