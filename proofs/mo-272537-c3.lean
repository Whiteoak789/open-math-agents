import OMAStatements.S_mo_272537_c3

/-!
Proof of `OMA.S_mo_272537_c3.main` (MathOverflow 272537).

The positive part (existence of pullbacks along strong epimorphisms and existence of regular
epi-mono factorizations in every Palamodov semi-abelian category) is adapted from `mo-272537-c2`
to arbitrary universes `Type u`, `Category.{v}`.

For the negative part (failure of pullback stability of regular epimorphisms), we construct a
universe-polymorphic model `RumpObj.{u}` with hom-types in `Type v` equivalent to the category of
finitely generated projective representations of the six-element poset in Rump's counterexample
to Raikov's conjecture: finite-dimensional rational vector spaces equipped with three subspaces
`v2`, `v4`, `v6` satisfying `v4 ⊓ v6 = ⊥` and `(v4 ⊔ v6) ⊓ v2 ≤ (v2 ⊓ v4) ⊔ (v2 ⊓ v6)`.
We show directly that `RumpObj` is additive with kernels, cokernels, and Palamodov semi-abelian,
deduce by duality that `RumpObjᵒᵖ` is Palamodov semi-abelian, and exhibit an explicit pushout of
a regular monomorphism in `RumpObj` whose pushout is not a regular monomorphism, giving a
pullback of a regular epimorphism in `RumpObjᵒᵖ` that is not a regular epimorphism.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace OMA.P_mo_272537_c3

universe v u

/-! ### Objects and morphisms of the counterexample category -/

/-- Finite-dimensional rational vector spaces equipped with three subspaces `v2`, `v4`, `v6`
satisfying `v4 ⊓ v6 = ⊥` and `(v4 ⊔ v6) ⊓ v2 ≤ (v2 ⊓ v4) ⊔ (v2 ⊓ v6)`. -/
structure RumpObj : Type u where
  n : ULift.{u} ℕ
  v2 : Submodule ℚ (Fin n.down → ℚ)
  v4 : Submodule ℚ (Fin n.down → ℚ)
  v6 : Submodule ℚ (Fin n.down → ℚ)
  h46 : v4 ⊓ v6 = ⊥
  hmod : (v4 ⊔ v6) ⊓ v2 ≤ (v2 ⊓ v4) ⊔ (v2 ⊓ v6)

structure RumpHom (X Y : RumpObj.{u}) : Type v where
  f : ULift.{v} ((Fin X.n.down → ℚ) →ₗ[ℚ] (Fin Y.n.down → ℚ))
  map2 : Submodule.map f.down X.v2 ≤ Y.v2
  map4 : Submodule.map f.down X.v4 ≤ Y.v4
  map6 : Submodule.map f.down X.v6 ≤ Y.v6

lemma RumpHom.ext {X Y : RumpObj.{u}} {g h : RumpHom.{v, u} X Y}
    (w : g.f.down = h.f.down) : g = h := by
  cases g with | mk fg _ _ _ =>
  cases h with | mk fh _ _ _ =>
  cases fg; cases fh
  dsimp at w
  subst w
  rfl

lemma RumpHom.ext_apply {X Y : RumpObj.{u}} {g h : RumpHom.{v, u} X Y}
    (w : ∀ x, g.f.down x = h.f.down x) : g = h :=
  RumpHom.ext (LinearMap.ext w)

lemma RumpObj.eq_zero_of_mem_v4_v6 (X : RumpObj.{u}) {x : Fin X.n.down → ℚ}
    (h4 : x ∈ X.v4) (h6 : x ∈ X.v6) : x = 0 := by
  have : x ∈ X.v4 ⊓ X.v6 := ⟨h4, h6⟩
  rw [X.h46] at this
  exact (Submodule.mem_bot ℚ).mp this

lemma RumpObj.split_mem (X : RumpObj.{u}) {a b : Fin X.n.down → ℚ}
    (ha : a ∈ X.v4) (hb : b ∈ X.v6) (hab : a + b ∈ X.v2) :
    a ∈ X.v2 ∧ b ∈ X.v2 := by
  have h1 : a + b ∈ (X.v4 ⊔ X.v6) ⊓ X.v2 :=
    ⟨Submodule.add_mem_sup ha hb, hab⟩
  have h2 : a + b ∈ (X.v2 ⊓ X.v4) ⊔ (X.v2 ⊓ X.v6) := X.hmod h1
  rcases Submodule.mem_sup.mp h2 with ⟨a', ha', b', hb', hsum⟩
  have hdiff : a - a' = b' - b := by
    have : a + b = a' + b' := hsum.symm
    ext i
    have hi := congrFun this i
    dsimp at hi ⊢
    linarith
  have hmem4 : a - a' ∈ X.v4 := X.v4.sub_mem ha ha'.2
  have hmem6 : a - a' ∈ X.v6 := by
    rw [hdiff]
    exact X.v6.sub_mem hb'.2 hb
  have hzero : a - a' = 0 := X.eq_zero_of_mem_v4_v6 hmem4 hmem6
  have haeq : a = a' := sub_eq_zero.mp hzero
  have hbeq : b = b' := by
    rw [hzero] at hdiff
    exact (sub_eq_zero.mp hdiff.symm).symm
  exact ⟨haeq ▸ ha'.1, hbeq ▸ hb'.1⟩

/-! ### Category and preadditive structure -/

instance instCategoryRumpObj : Category.{v} RumpObj.{u} where
  Hom X Y := RumpHom.{v, u} X Y
  id X :=
    { f := ULift.up LinearMap.id
      map2 := by simp
      map4 := by simp
      map6 := by simp }
  comp g h :=
    { f := ULift.up (h.f.down.comp g.f.down)
      map2 := by
        dsimp only
        rw [Submodule.map_comp]
        exact le_trans (Submodule.map_mono g.map2) h.map2
      map4 := by
        dsimp only
        rw [Submodule.map_comp]
        exact le_trans (Submodule.map_mono g.map4) h.map4
      map6 := by
        dsimp only
        rw [Submodule.map_comp]
        exact le_trans (Submodule.map_mono g.map6) h.map6 }
  id_comp g := RumpHom.ext (LinearMap.comp_id _)
  comp_id g := RumpHom.ext (LinearMap.id_comp _)
  assoc f g h := RumpHom.ext (LinearMap.comp_assoc _ _ _)

lemma comp_f_down {X Y Z : RumpObj.{u}} (g : X ⟶ Y) (h : Y ⟶ Z) :
    (g ≫ h).f.down = h.f.down.comp g.f.down := rfl

lemma id_f_down (X : RumpObj.{u}) :
    (𝟙 X : RumpHom.{v, u} X X).f.down = LinearMap.id := rfl

instance instAddCommGroupRumpHom (X Y : RumpObj.{u}) : AddCommGroup (X ⟶ Y) where
  zero :=
    { f := ULift.up 0
      map2 := by intro y hy; rcases hy with ⟨x, _, rfl⟩; exact Y.v2.zero_mem
      map4 := by intro y hy; rcases hy with ⟨x, _, rfl⟩; exact Y.v4.zero_mem
      map6 := by intro y hy; rcases hy with ⟨x, _, rfl⟩; exact Y.v6.zero_mem }
  add g h :=
    { f := ULift.up (g.f.down + h.f.down)
      map2 := by
        intro y hy
        rcases hy with ⟨x, hx, rfl⟩
        exact Y.v2.add_mem (g.map2 ⟨x, hx, rfl⟩) (h.map2 ⟨x, hx, rfl⟩)
      map4 := by
        intro y hy
        rcases hy with ⟨x, hx, rfl⟩
        exact Y.v4.add_mem (g.map4 ⟨x, hx, rfl⟩) (h.map4 ⟨x, hx, rfl⟩)
      map6 := by
        intro y hy
        rcases hy with ⟨x, hx, rfl⟩
        exact Y.v6.add_mem (g.map6 ⟨x, hx, rfl⟩) (h.map6 ⟨x, hx, rfl⟩) }
  neg g :=
    { f := ULift.up (-g.f.down)
      map2 := by
        intro y hy
        rcases hy with ⟨x, hx, rfl⟩
        exact Y.v2.neg_mem (g.map2 ⟨x, hx, rfl⟩)
      map4 := by
        intro y hy
        rcases hy with ⟨x, hx, rfl⟩
        exact Y.v4.neg_mem (g.map4 ⟨x, hx, rfl⟩)
      map6 := by
        intro y hy
        rcases hy with ⟨x, hx, rfl⟩
        exact Y.v6.neg_mem (g.map6 ⟨x, hx, rfl⟩) }
  sub g h :=
    { f := ULift.up (g.f.down - h.f.down)
      map2 := by
        intro y hy
        rcases hy with ⟨x, hx, rfl⟩
        exact Y.v2.sub_mem (g.map2 ⟨x, hx, rfl⟩) (h.map2 ⟨x, hx, rfl⟩)
      map4 := by
        intro y hy
        rcases hy with ⟨x, hx, rfl⟩
        exact Y.v4.sub_mem (g.map4 ⟨x, hx, rfl⟩) (h.map4 ⟨x, hx, rfl⟩)
      map6 := by
        intro y hy
        rcases hy with ⟨x, hx, rfl⟩
        exact Y.v6.sub_mem (g.map6 ⟨x, hx, rfl⟩) (h.map6 ⟨x, hx, rfl⟩) }
  nsmul n g :=
    { f := ULift.up (n • g.f.down)
      map2 := by
        rintro _ ⟨x, hx, rfl⟩
        exact Y.v2.smul_mem (n : ℚ) (g.map2 ⟨x, hx, rfl⟩)
      map4 := by
        rintro _ ⟨x, hx, rfl⟩
        exact Y.v4.smul_mem (n : ℚ) (g.map4 ⟨x, hx, rfl⟩)
      map6 := by
        rintro _ ⟨x, hx, rfl⟩
        exact Y.v6.smul_mem (n : ℚ) (g.map6 ⟨x, hx, rfl⟩) }
  zsmul n g :=
    { f := ULift.up (n • g.f.down)
      map2 := by
        rintro _ ⟨x, hx, rfl⟩
        exact Y.v2.smul_mem (n : ℚ) (g.map2 ⟨x, hx, rfl⟩)
      map4 := by
        rintro _ ⟨x, hx, rfl⟩
        exact Y.v4.smul_mem (n : ℚ) (g.map4 ⟨x, hx, rfl⟩)
      map6 := by
        rintro _ ⟨x, hx, rfl⟩
        exact Y.v6.smul_mem (n : ℚ) (g.map6 ⟨x, hx, rfl⟩) }
  nsmul_zero a := RumpHom.ext (zero_nsmul _)
  nsmul_succ n a := RumpHom.ext (succ_nsmul _ _)
  zsmul_zero' a := RumpHom.ext (zero_zsmul _)
  zsmul_succ' n a := RumpHom.ext (SubNegMonoid.zsmul_succ' n a.f.down)
  zsmul_neg' n a := RumpHom.ext (SubNegMonoid.zsmul_neg' n a.f.down)
  add_assoc a b c := RumpHom.ext (add_assoc _ _ _)
  zero_add a := RumpHom.ext (zero_add _)
  add_zero a := RumpHom.ext (add_zero _)
  neg_add_cancel a := RumpHom.ext (neg_add_cancel _)
  add_comm a b := RumpHom.ext (add_comm _ _)
  sub_eq_add_neg a b := RumpHom.ext (sub_eq_add_neg _ _)

instance instPreadditiveRumpObj : Preadditive RumpObj.{u} where
  homGroup := instAddCommGroupRumpHom
  add_comp _ _ _ _ _ _ := RumpHom.ext (LinearMap.comp_add _ _ _)
  comp_add _ _ _ _ _ _ := RumpHom.ext (LinearMap.add_comp _ _ _)

lemma zero_f_down (X Y : RumpObj.{u}) :
    (0 : X ⟶ Y).f.down = 0 := rfl

/-! ### Finite biproducts (zero object and binary products) -/

def zeroObj : RumpObj.{u} where
  n := ULift.up 0
  v2 := ⊥
  v4 := ⊥
  v6 := ⊥
  h46 := by simp
  hmod := by simp

lemma isZero_zeroObj : IsZero (zeroObj.{u} : RumpObj.{u}) := by
  refine ⟨fun Y => ⟨⟨⟨0⟩, fun g => RumpHom.ext_apply fun x => ?_⟩⟩,
    fun X => ⟨⟨⟨0⟩, fun g => RumpHom.ext_apply fun x => ?_⟩⟩⟩
  · have hx : x = 0 := by ext i; exact Fin.elim0 i
    rw [hx, map_zero]
    rfl
  · ext i; exact Fin.elim0 i

instance instHasZeroObjectRumpObj : HasZeroObject RumpObj.{u} :=
  ⟨⟨zeroObj.{u}, isZero_zeroObj⟩⟩

def prodEquiv (m k : ℕ) : ((Fin m → ℚ) × (Fin k → ℚ)) ≃ₗ[ℚ] (Fin (m + k) → ℚ) where
  toFun p := Fin.append p.1 p.2
  invFun v := (fun i => v (Fin.castAdd k i), fun j => v (Fin.natAdd m j))
  map_add' p q := by
    ext i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · simp [Fin.append_left]
    · simp [Fin.append_right]
  map_smul' c p := by
    ext i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · simp [Fin.append_left]
    · simp [Fin.append_right]
  left_inv p := by
    ext i
    · simp [Fin.append_left]
    · simp [Fin.append_right]
  right_inv v := by
    ext i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · simp [Fin.append_left]
    · simp [Fin.append_right]

def prodObj (X Y : RumpObj.{u}) : RumpObj.{u} where
  n := ULift.up (X.n.down + Y.n.down)
  v2 := (X.v2.prod Y.v2).map (prodEquiv X.n.down Y.n.down).toLinearMap
  v4 := (X.v4.prod Y.v4).map (prodEquiv X.n.down Y.n.down).toLinearMap
  v6 := (X.v6.prod Y.v6).map (prodEquiv X.n.down Y.n.down).toLinearMap
  h46 := by
    ext z
    simp only [Submodule.mem_inf, Submodule.mem_map, Submodule.mem_prod, Submodule.mem_bot]
    constructor
    · rintro ⟨⟨⟨a1, b1⟩, ⟨ha1, hb1⟩, h1⟩, ⟨⟨a2, b2⟩, ⟨ha2, hb2⟩, h2⟩⟩
      have heq : (a1, b1) = (a2, b2) := (prodEquiv X.n.down Y.n.down).injective (h1.trans h2.symm)
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      have ha : a1 = 0 := X.eq_zero_of_mem_v4_v6 ha1 ha2
      have hb : b1 = 0 := Y.eq_zero_of_mem_v4_v6 hb1 hb2
      rw [← h1, ha, hb]
      exact map_zero _
    · rintro rfl
      exact ⟨⟨(0, 0), ⟨X.v4.zero_mem, Y.v4.zero_mem⟩, map_zero _⟩,
             ⟨(0, 0), ⟨X.v6.zero_mem, Y.v6.zero_mem⟩, map_zero _⟩⟩
  hmod := by
    intro z hz
    rcases hz with ⟨h46, h2⟩
    rcases Submodule.mem_sup.mp h46 with ⟨u, hu, w, hw, rfl⟩
    rcases hu with ⟨⟨a4, b4⟩, ⟨ha4, hb4⟩, rfl⟩
    rcases hw with ⟨⟨a6, b6⟩, ⟨ha6, hb6⟩, rfl⟩
    rcases h2 with ⟨⟨a2, b2⟩, ⟨ha2, hb2⟩, h2eq⟩
    have hsum : (a4 + a6, b4 + b6) = (a2, b2) := by
      apply (prodEquiv X.n.down Y.n.down).injective
      change prodEquiv X.n.down Y.n.down ((a4, b4) + (a6, b6)) =
        prodEquiv X.n.down Y.n.down (a2, b2)
      rw [map_add]
      exact h2eq.symm
    rcases Prod.mk.inj hsum with ⟨ha, hb⟩
    have ⟨ha42, ha62⟩ := X.split_mem ha4 ha6 (ha.symm ▸ ha2)
    have ⟨hb42, hb62⟩ := Y.split_mem hb4 hb6 (hb.symm ▸ hb2)
    refine Submodule.mem_sup.mpr ⟨prodEquiv X.n.down Y.n.down (a4, b4), ?_,
      prodEquiv X.n.down Y.n.down (a6, b6), ?_, rfl⟩
    · exact ⟨⟨(a4, b4), ⟨ha42, hb42⟩, rfl⟩, ⟨(a4, b4), ⟨ha4, hb4⟩, rfl⟩⟩
    · exact ⟨⟨(a6, b6), ⟨ha62, hb62⟩, rfl⟩, ⟨(a6, b6), ⟨ha6, hb6⟩, rfl⟩⟩

def prodFst (X Y : RumpObj.{u}) : prodObj.{u} X Y ⟶ X where
  f := ULift.up ((LinearMap.fst ℚ (Fin X.n.down → ℚ) (Fin Y.n.down → ℚ)).comp
    (prodEquiv X.n.down Y.n.down).symm.toLinearMap)
  map2 := by
    rintro _ ⟨_, ⟨⟨a, b⟩, ⟨ha, _⟩, rfl⟩, rfl⟩
    change ((prodEquiv X.n.down Y.n.down).symm (prodEquiv X.n.down Y.n.down (a, b))).1 ∈ X.v2
    rw [LinearEquiv.symm_apply_apply]
    exact ha
  map4 := by
    rintro _ ⟨_, ⟨⟨a, b⟩, ⟨ha, _⟩, rfl⟩, rfl⟩
    change ((prodEquiv X.n.down Y.n.down).symm (prodEquiv X.n.down Y.n.down (a, b))).1 ∈ X.v4
    rw [LinearEquiv.symm_apply_apply]
    exact ha
  map6 := by
    rintro _ ⟨_, ⟨⟨a, b⟩, ⟨ha, _⟩, rfl⟩, rfl⟩
    change ((prodEquiv X.n.down Y.n.down).symm (prodEquiv X.n.down Y.n.down (a, b))).1 ∈ X.v6
    rw [LinearEquiv.symm_apply_apply]
    exact ha

def prodSnd (X Y : RumpObj.{u}) : prodObj.{u} X Y ⟶ Y where
  f := ULift.up ((LinearMap.snd ℚ (Fin X.n.down → ℚ) (Fin Y.n.down → ℚ)).comp
    (prodEquiv X.n.down Y.n.down).symm.toLinearMap)
  map2 := by
    rintro _ ⟨_, ⟨⟨a, b⟩, ⟨_, hb⟩, rfl⟩, rfl⟩
    change ((prodEquiv X.n.down Y.n.down).symm (prodEquiv X.n.down Y.n.down (a, b))).2 ∈ Y.v2
    rw [LinearEquiv.symm_apply_apply]
    exact hb
  map4 := by
    rintro _ ⟨_, ⟨⟨a, b⟩, ⟨_, hb⟩, rfl⟩, rfl⟩
    change ((prodEquiv X.n.down Y.n.down).symm (prodEquiv X.n.down Y.n.down (a, b))).2 ∈ Y.v4
    rw [LinearEquiv.symm_apply_apply]
    exact hb
  map6 := by
    rintro _ ⟨_, ⟨⟨a, b⟩, ⟨_, hb⟩, rfl⟩, rfl⟩
    change ((prodEquiv X.n.down Y.n.down).symm (prodEquiv X.n.down Y.n.down (a, b))).2 ∈ Y.v6
    rw [LinearEquiv.symm_apply_apply]
    exact hb

def prodLift {W X Y : RumpObj.{u}} (g : W ⟶ X) (h : W ⟶ Y) : W ⟶ prodObj.{u} X Y where
  f := ULift.up ((prodEquiv X.n.down Y.n.down).toLinearMap.comp (g.f.down.prod h.f.down))
  map2 := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨(g.f.down w, h.f.down w), ⟨g.map2 ⟨w, hw, rfl⟩, h.map2 ⟨w, hw, rfl⟩⟩, rfl⟩
  map4 := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨(g.f.down w, h.f.down w), ⟨g.map4 ⟨w, hw, rfl⟩, h.map4 ⟨w, hw, rfl⟩⟩, rfl⟩
  map6 := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨(g.f.down w, h.f.down w), ⟨g.map6 ⟨w, hw, rfl⟩, h.map6 ⟨w, hw, rfl⟩⟩, rfl⟩

instance instHasBinaryProductsRumpObj : HasBinaryProducts RumpObj.{u} := by
  have : ∀ X Y : RumpObj.{u}, HasLimit (pair X Y) := fun X Y => by
    refine ⟨⟨BinaryFan.mk (prodFst X Y) (prodSnd X Y), ?_⟩⟩
    refine BinaryFan.IsLimit.mk _ (fun g h => prodLift g h) ?_ ?_ ?_
    · intro W g h
      apply RumpHom.ext_apply
      intro w
      change ((prodEquiv X.n.down Y.n.down).symm
        (prodEquiv X.n.down Y.n.down (g.f.down w, h.f.down w))).1 = g.f.down w
      simp
    · intro W g h
      apply RumpHom.ext_apply
      intro w
      change ((prodEquiv X.n.down Y.n.down).symm
        (prodEquiv X.n.down Y.n.down (g.f.down w, h.f.down w))).2 = h.f.down w
      simp
    · intro W g h m hm1 hm2
      apply RumpHom.ext_apply
      intro w
      apply (prodEquiv X.n.down Y.n.down).symm.injective
      have h1 : ((prodEquiv X.n.down Y.n.down).symm (m.f.down w)).1 = g.f.down w :=
        congrArg (fun k : W ⟶ X => k.f.down w) hm1
      have h2 : ((prodEquiv X.n.down Y.n.down).symm (m.f.down w)).2 = h.f.down w :=
        congrArg (fun k : W ⟶ Y => k.f.down w) hm2
      change (prodEquiv X.n.down Y.n.down).symm (m.f.down w) =
        (prodEquiv X.n.down Y.n.down).symm (prodEquiv X.n.down Y.n.down (g.f.down w, h.f.down w))
      rw [LinearEquiv.symm_apply_apply]
      exact Prod.ext h1 h2
  exact hasBinaryProducts_of_hasLimit_pair RumpObj.{u}

instance instHasFiniteProductsRumpObj : HasFiniteProducts RumpObj.{u} := by
  have : HasTerminal RumpObj.{u} :=
    ⟨fun F => ⟨⟨⟨zeroObj.{u}, { app := fun j => j.as.elim }⟩,
      { lift := fun _ => 0
        fac := fun _ j => j.as.elim
        uniq := fun _ _ _ => isZero_zeroObj.eq_of_tgt _ _ }⟩⟩⟩
  exact hasFiniteProducts_of_has_binary_and_terminal

instance instHasFiniteBiproductsRumpObj : HasFiniteBiproducts RumpObj.{u} :=
  HasFiniteBiproducts.of_hasFiniteProducts

/-! ### Kernels in `RumpObj` -/

noncomputable def kerEquiv {X Y : RumpObj.{u}} (φ : X ⟶ Y) :
    (Fin (Module.finrank ℚ (LinearMap.ker φ.f.down)) → ℚ) ≃ₗ[ℚ] LinearMap.ker φ.f.down :=
  (Module.finBasis ℚ (LinearMap.ker φ.f.down)).equivFun.symm

noncomputable def kerInc {X Y : RumpObj.{u}} (φ : X ⟶ Y) :
    (Fin (Module.finrank ℚ (LinearMap.ker φ.f.down)) → ℚ) →ₗ[ℚ] (Fin X.n.down → ℚ) :=
  (LinearMap.ker φ.f.down).subtype.comp (kerEquiv φ).toLinearMap

lemma kerInc_injective {X Y : RumpObj.{u}} (φ : X ⟶ Y) :
    Function.Injective (kerInc φ) :=
  (LinearMap.ker φ.f.down).subtype_injective.comp (kerEquiv φ).injective

lemma kerInc_range {X Y : RumpObj.{u}} (φ : X ⟶ Y) :
    LinearMap.range (kerInc φ) = LinearMap.ker φ.f.down := by
  ext x
  simp only [LinearMap.mem_range, kerInc, LinearMap.comp_apply, Submodule.coe_subtype]
  constructor
  · rintro ⟨z, rfl⟩
    exact ((kerEquiv φ) z).2
  · intro hx
    exact ⟨(kerEquiv φ).symm ⟨x, hx⟩, by simp⟩

noncomputable def kerObj {X Y : RumpObj.{u}} (φ : X ⟶ Y) : RumpObj.{u} where
  n := ULift.up (Module.finrank ℚ (LinearMap.ker φ.f.down))
  v2 := X.v2.comap (kerInc φ)
  v4 := X.v4.comap (kerInc φ)
  v6 := X.v6.comap (kerInc φ)
  h46 := by
    ext x
    simp only [Submodule.mem_inf, Submodule.mem_comap, Submodule.mem_bot]
    constructor
    · rintro ⟨h4, h6⟩
      exact kerInc_injective φ (by rw [map_zero]; exact X.eq_zero_of_mem_v4_v6 h4 h6)
    · rintro rfl
      exact ⟨by simp, by simp⟩
  hmod := by
    intro x hx
    rcases hx with ⟨h46, h2⟩
    rcases Submodule.mem_sup.mp h46 with ⟨a, ha, b, hb, rfl⟩
    have ha4 : kerInc φ a ∈ X.v4 := ha
    have hb6 : kerInc φ b ∈ X.v6 := hb
    have hab2 : kerInc φ a + kerInc φ b ∈ X.v2 := by
      rw [← map_add]
      exact h2
    have ⟨ha2, hb2⟩ := X.split_mem ha4 hb6 hab2
    exact Submodule.add_mem_sup ⟨ha2, ha⟩ ⟨hb2, hb⟩

noncomputable def kerι {X Y : RumpObj.{u}} (φ : X ⟶ Y) : kerObj.{u} φ ⟶ X where
  f := ULift.up (kerInc φ)
  map2 := by rintro _ ⟨z, hz, rfl⟩; exact hz
  map4 := by rintro _ ⟨z, hz, rfl⟩; exact hz
  map6 := by rintro _ ⟨z, hz, rfl⟩; exact hz

lemma kerι_comp {X Y : RumpObj.{u}} (φ : X ⟶ Y) : kerι φ ≫ φ = 0 := by
  apply RumpHom.ext_apply
  intro z
  exact ((kerEquiv φ) z).2

noncomputable def kerIsLimit {X Y : RumpObj.{u}} (φ : X ⟶ Y) :
    IsLimit (KernelFork.ofι (kerι φ) (kerι_comp φ)) := by
  let liftFun : ∀ {W : RumpObj.{u}} (g : W ⟶ X) (_ : g ≫ φ = 0), W ⟶ kerObj.{u} φ :=
    fun {W} g hg => by
      have hmem : ∀ w, g.f.down w ∈ LinearMap.ker φ.f.down := fun w =>
        congrArg (fun k : W ⟶ Y => k.f.down w) hg
      let l : (Fin W.n.down → ℚ) →ₗ[ℚ] (Fin (Module.finrank ℚ (LinearMap.ker φ.f.down)) → ℚ) :=
        (kerEquiv φ).symm.toLinearMap.comp
          (LinearMap.codRestrict (LinearMap.ker φ.f.down) g.f.down hmem)
      have hl : ∀ w, kerInc φ (l w) = g.f.down w := by
        intro w
        change ((kerEquiv φ) ((kerEquiv φ).symm ⟨g.f.down w, hmem w⟩)).val = g.f.down w
        rw [LinearEquiv.apply_symm_apply]
      exact
        { f := ULift.up l
          map2 := by
            rintro _ ⟨w, hw, rfl⟩
            change kerInc φ (l w) ∈ X.v2
            rw [hl]
            exact g.map2 ⟨w, hw, rfl⟩
          map4 := by
            rintro _ ⟨w, hw, rfl⟩
            change kerInc φ (l w) ∈ X.v4
            rw [hl]
            exact g.map4 ⟨w, hw, rfl⟩
          map6 := by
            rintro _ ⟨w, hw, rfl⟩
            change kerInc φ (l w) ∈ X.v6
            rw [hl]
            exact g.map6 ⟨w, hw, rfl⟩ }
  refine KernelFork.IsLimit.ofι (kerι φ) (kerι_comp φ) liftFun ?_ ?_
  · intro W g hg
    apply RumpHom.ext_apply
    intro w
    change ((kerEquiv φ) ((kerEquiv φ).symm ⟨g.f.down w, _⟩)).val = g.f.down w
    rw [LinearEquiv.apply_symm_apply]
  · intro W g hg m hm
    apply RumpHom.ext_apply
    intro w
    apply kerInc_injective φ
    have h1 : kerInc φ (m.f.down w) = g.f.down w := congrArg (fun k : W ⟶ X => k.f.down w) hm
    have h2 : kerInc φ ((liftFun g hg).f.down w) = g.f.down w := by
      change ((kerEquiv φ) ((kerEquiv φ).symm ⟨g.f.down w, _⟩)).val = g.f.down w
      rw [LinearEquiv.apply_symm_apply]
    exact h1.trans h2.symm

instance instHasKernelsRumpObj : HasKernels RumpObj.{u} :=
  ⟨fun φ => ⟨⟨_, kerIsLimit φ⟩⟩⟩

/-! ### Cokernels in `RumpObj` -/

def cokerSub {X Y : RumpObj.{u}} (φ : X ⟶ Y) : Submodule ℚ (Fin Y.n.down → ℚ) :=
  (Y.v4 ⊔ LinearMap.range φ.f.down) ⊓ (Y.v6 ⊔ LinearMap.range φ.f.down)

noncomputable def cokerEquiv {X Y : RumpObj.{u}} (φ : X ⟶ Y) :
    ((Fin Y.n.down → ℚ) ⧸ cokerSub φ) ≃ₗ[ℚ]
      (Fin (Module.finrank ℚ ((Fin Y.n.down → ℚ) ⧸ cokerSub φ)) → ℚ) :=
  (Module.finBasis ℚ ((Fin Y.n.down → ℚ) ⧸ cokerSub φ)).equivFun

noncomputable def cokerProj {X Y : RumpObj.{u}} (φ : X ⟶ Y) :
    (Fin Y.n.down → ℚ) →ₗ[ℚ]
      (Fin (Module.finrank ℚ ((Fin Y.n.down → ℚ) ⧸ cokerSub φ)) → ℚ) :=
  (cokerEquiv φ).toLinearMap.comp (cokerSub φ).mkQ

lemma cokerProj_surjective {X Y : RumpObj.{u}} (φ : X ⟶ Y) :
    Function.Surjective (cokerProj φ) :=
  (cokerEquiv φ).surjective.comp (cokerSub φ).mkQ_surjective

lemma cokerProj_ker {X Y : RumpObj.{u}} (φ : X ⟶ Y) :
    LinearMap.ker (cokerProj φ) = cokerSub φ := by
  ext y
  simp only [LinearMap.mem_ker, cokerProj, LinearMap.comp_apply, LinearEquiv.coe_coe,
    map_eq_zero_iff _ (cokerEquiv φ).injective, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

noncomputable abbrev cokerObj {X Y : RumpObj.{u}} (φ : X ⟶ Y) : RumpObj.{u} :=
  let π := cokerProj φ
  let p2 := Y.v2.map π
  let q4 := Y.v4.map π
  let q6 := Y.v6.map π
  let q2 := p2 ⊔ (q4 ⊓ (p2 ⊔ q6)) ⊔ (q6 ⊓ (p2 ⊔ q4))
  { n := ULift.up (Module.finrank ℚ ((Fin Y.n.down → ℚ) ⧸ cokerSub φ))
    v2 := q2
    v4 := q4
    v6 := q6
    h46 := by
      ext z
      simp only [Submodule.mem_inf, Submodule.mem_bot]
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, hba⟩⟩
        have hdiff : a - b ∈ cokerSub φ := by
          rw [← cokerProj_ker φ, LinearMap.mem_ker, map_sub, hba, sub_self]
        have ha_in_6 : a ∈ Y.v6 ⊔ LinearMap.range φ.f.down := by
          have h1 : a - b ∈ Y.v6 ⊔ LinearMap.range φ.f.down := hdiff.2
          have h2 : b ∈ Y.v6 ⊔ LinearMap.range φ.f.down := Submodule.mem_sup_left hb
          have := Submodule.add_mem _ h1 h2
          simpa using this
        have ha_in_4 : a ∈ Y.v4 ⊔ LinearMap.range φ.f.down := Submodule.mem_sup_left ha
        have ha_in_N : a ∈ cokerSub φ := ⟨ha_in_4, ha_in_6⟩
        rw [← cokerProj_ker φ] at ha_in_N
        exact ha_in_N
      · rintro rfl
        exact ⟨⟨0, Y.v4.zero_mem, map_zero _⟩, ⟨0, Y.v6.zero_mem, map_zero _⟩⟩
    hmod := by
      intro z hz
      rcases hz with ⟨h46, h2⟩
      rcases Submodule.mem_sup.mp h46 with ⟨a, ha, b, hb, rfl⟩
      rcases Submodule.mem_sup.mp h2 with ⟨w1, hw1, b', hb', hsum1⟩
      rcases Submodule.mem_sup.mp hw1 with ⟨u2, hu2, a', ha', hsum2⟩
      have htot : a + b = u2 + a' + b' := by rw [← hsum1, ← hsum2]
      have ha_mem : a ∈ p2 ⊔ q6 := by
        have h1 : a' ∈ p2 ⊔ q6 := ha'.2
        have h2' : b' ∈ p2 ⊔ q6 := Submodule.mem_sup_right hb'.1
        have h3 : b ∈ p2 ⊔ q6 := Submodule.mem_sup_right hb
        have h4 : u2 ∈ p2 ⊔ q6 := Submodule.mem_sup_left hu2
        have heq : a = u2 + a' + b' - b := by
          ext i; have hi := congrFun htot i; dsimp at hi ⊢; linarith
        rw [heq]
        exact Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.add_mem _ h4 h1) h2') h3
      have hb_mem : b ∈ p2 ⊔ q4 := by
        have h1 : b' ∈ p2 ⊔ q4 := hb'.2
        have h2' : a' ∈ p2 ⊔ q4 := Submodule.mem_sup_right ha'.1
        have h3 : a ∈ p2 ⊔ q4 := Submodule.mem_sup_right ha
        have h4 : u2 ∈ p2 ⊔ q4 := Submodule.mem_sup_left hu2
        have heq : b = u2 + a' + b' - a := by
          ext i; have hi := congrFun htot i; dsimp at hi ⊢; linarith
        rw [heq]
        exact Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.add_mem _ h4 h2') h1) h3
      have ha_in_q2 : a ∈ q2 :=
        Submodule.mem_sup_left (Submodule.mem_sup_right ⟨ha, ha_mem⟩)
      have hb_in_q2 : b ∈ q2 :=
        Submodule.mem_sup_right ⟨hb, hb_mem⟩
      exact Submodule.add_mem_sup ⟨ha_in_q2, ha⟩ ⟨hb_in_q2, hb⟩ }

noncomputable def cokerπ {X Y : RumpObj.{u}} (φ : X ⟶ Y) : Y ⟶ cokerObj.{u} φ where
  f := ULift.up (cokerProj φ)
  map2 := by
    intro z hz
    exact Submodule.mem_sup_left (Submodule.mem_sup_left hz)
  map4 := le_rfl
  map6 := le_rfl

lemma comp_cokerπ {X Y : RumpObj.{u}} (φ : X ⟶ Y) : φ ≫ cokerπ φ = 0 := by
  apply RumpHom.ext_apply
  intro x
  change cokerProj φ (φ.f.down x) = 0
  rw [← LinearMap.mem_ker, cokerProj_ker φ]
  exact ⟨Submodule.mem_sup_right ⟨x, rfl⟩, Submodule.mem_sup_right ⟨x, rfl⟩⟩

lemma cokerSub_le_ker {X Y Z : RumpObj.{u}} (φ : X ⟶ Y) (g : Y ⟶ Z) (hg : φ ≫ g = 0) :
    cokerSub φ ≤ LinearMap.ker g.f.down := by
  have hkerI : LinearMap.range φ.f.down ≤ LinearMap.ker g.f.down := by
    rintro _ ⟨x, rfl⟩
    exact congrArg (fun k : X ⟶ Z => k.f.down x) hg
  intro y hy
  rcases Submodule.mem_sup.mp hy.1 with ⟨v4, hv4, i1, hi1, h1⟩
  rcases Submodule.mem_sup.mp hy.2 with ⟨v6, hv6, i2, hi2, h2⟩
  have hg4 : g.f.down y ∈ Z.v4 := by
    rw [← h1, map_add, hkerI hi1, add_zero]
    exact g.map4 ⟨v4, hv4, rfl⟩
  have hg6 : g.f.down y ∈ Z.v6 := by
    rw [← h2, map_add, hkerI hi2, add_zero]
    exact g.map6 ⟨v6, hv6, rfl⟩
  exact Z.eq_zero_of_mem_v4_v6 hg4 hg6

noncomputable def cokerIsColimit {X Y : RumpObj.{u}} (φ : X ⟶ Y) :
    IsColimit (CokernelCofork.ofπ (cokerπ φ) (comp_cokerπ φ)) := by
  let descFun : ∀ {Z : RumpObj.{u}} (g : Y ⟶ Z) (_ : φ ≫ g = 0), cokerObj.{u} φ ⟶ Z :=
    fun {Z} g hg => by
      let hkerN := cokerSub_le_ker φ g hg
      let l : (Fin (Module.finrank ℚ ((Fin Y.n.down → ℚ) ⧸ cokerSub φ)) → ℚ) →ₗ[ℚ]
          (Fin Z.n.down → ℚ) :=
        ((cokerSub φ).liftQ g.f.down hkerN).comp (cokerEquiv φ).symm.toLinearMap
      have hl : ∀ y, l (cokerProj φ y) = g.f.down y := by
        intro y
        change (cokerSub φ).liftQ g.f.down hkerN
          ((cokerEquiv φ).symm ((cokerEquiv φ) (Submodule.Quotient.mk y))) = g.f.down y
        rw [LinearEquiv.symm_apply_apply]
        rfl
      refine
        { f := ULift.up l
          map2 := by
            rintro _ ⟨z, hz, rfl⟩
            change l z ∈ Z.v2
            rcases Submodule.mem_sup.mp hz with ⟨w1, hw1, b, hb, rfl⟩
            rw [map_add]
            apply Z.v2.add_mem
            · rcases Submodule.mem_sup.mp hw1 with ⟨u2, hu2, a, ha, rfl⟩
              rw [map_add]
              apply Z.v2.add_mem
              · rcases hu2 with ⟨y, hy, rfl⟩
                rw [hl]; exact g.map2 ⟨y, hy, rfl⟩
              · rcases ha.1 with ⟨y4, hy4, rfl⟩
                rcases Submodule.mem_sup.mp ha.2 with ⟨u2', hu2', q6', hq6', hsum⟩
                rcases hu2' with ⟨y2, hy2, rfl⟩
                rcases hq6' with ⟨y6, hy6, rfl⟩
                have hga : l (cokerProj φ y4) ∈ Z.v4 := by rw [hl]; exact g.map4 ⟨y4, hy4, rfl⟩
                have hgb : -l (cokerProj φ y6) ∈ Z.v6 :=
                  Z.v6.neg_mem (by rw [hl]; exact g.map6 ⟨y6, hy6, rfl⟩)
                have hgab : l (cokerProj φ y4) + (-l (cokerProj φ y6)) ∈ Z.v2 := by
                  have heq : cokerProj φ y4 - cokerProj φ y6 = cokerProj φ y2 := by
                    ext i; have hi := congrFun hsum i; dsimp at hi ⊢; linarith
                  rw [← sub_eq_add_neg, ← map_sub, heq, hl]
                  exact g.map2 ⟨y2, hy2, rfl⟩
                exact (Z.split_mem hga hgb hgab).1
            · rcases hb.1 with ⟨y6, hy6, rfl⟩
              rcases Submodule.mem_sup.mp hb.2 with ⟨u2', hu2', q4', hq4', hsum⟩
              rcases hu2' with ⟨y2, hy2, rfl⟩
              rcases hq4' with ⟨y4, hy4, rfl⟩
              have hga : -l (cokerProj φ y4) ∈ Z.v4 :=
                Z.v4.neg_mem (by rw [hl]; exact g.map4 ⟨y4, hy4, rfl⟩)
              have hgb : l (cokerProj φ y6) ∈ Z.v6 := by rw [hl]; exact g.map6 ⟨y6, hy6, rfl⟩
              have hgab : (-l (cokerProj φ y4)) + l (cokerProj φ y6) ∈ Z.v2 := by
                have heq : cokerProj φ y6 - cokerProj φ y4 = cokerProj φ y2 := by
                  ext i; have hi := congrFun hsum i; dsimp at hi ⊢; linarith
                rw [add_comm, ← sub_eq_add_neg, ← map_sub, heq, hl]
                exact g.map2 ⟨y2, hy2, rfl⟩
              exact (Z.split_mem hga hgb hgab).2
          map4 := by
            rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
            change l (cokerProj φ y) ∈ Z.v4
            rw [hl]; exact g.map4 ⟨y, hy, rfl⟩
          map6 := by
            rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
            change l (cokerProj φ y) ∈ Z.v6
            rw [hl]; exact g.map6 ⟨y, hy, rfl⟩ }
  refine CokernelCofork.IsColimit.ofπ (cokerπ φ) (comp_cokerπ φ) descFun ?_ ?_
  · intro Z g hg
    apply RumpHom.ext_apply
    intro y
    change (cokerSub φ).liftQ g.f.down (cokerSub_le_ker φ g hg)
      ((cokerEquiv φ).symm ((cokerEquiv φ) (Submodule.Quotient.mk y))) = g.f.down y
    rw [LinearEquiv.symm_apply_apply]
    rfl
  · intro Z g hg m hm
    apply RumpHom.ext_apply
    intro z
    rcases cokerProj_surjective φ z with ⟨y, rfl⟩
    have h1 : m.f.down (cokerProj φ y) = g.f.down y := congrArg (fun k : Y ⟶ Z => k.f.down y) hm
    have h2 : (descFun g hg).f.down (cokerProj φ y) = g.f.down y := by
      change (cokerSub φ).liftQ g.f.down (cokerSub_le_ker φ g hg)
        ((cokerEquiv φ).symm ((cokerEquiv φ) (Submodule.Quotient.mk y))) = g.f.down y
      rw [LinearEquiv.symm_apply_apply]
      rfl
    exact h1.trans h2.symm

instance instHasCokernelsRumpObj : HasCokernels RumpObj.{u} :=
  ⟨fun φ => ⟨⟨_, cokerIsColimit φ⟩⟩⟩

/-! ### `RumpObj` is Palamodov semi-abelian -/

lemma mono_of_injective {X Y : RumpObj.{u}} (φ : X ⟶ Y)
    (hinj : Function.Injective φ.f.down) : Mono φ := by
  refine ⟨fun {Z} g h hgh => RumpHom.ext_apply fun z => hinj ?_⟩
  exact congrArg (fun k : Z ⟶ Y => k.f.down z) hgh

lemma isPalamodovSemiAbelian_rumpObj :
    OMA.S_mo_272537_c3.IsPalamodovSemiAbelian RumpObj.{u} := by
  intro X Y φ
  let eKer : kernel φ ≅ kerObj φ :=
    IsLimit.conePointUniqueUpToIso (limit.isLimit _) (kerIsLimit φ)
  have heKer : eKer.hom ≫ kerι φ = kernel.ι φ :=
    IsLimit.conePointUniqueUpToIso_hom_comp (limit.isLimit _) (kerIsLimit φ) WalkingParallelPair.zero
  have hker_range : LinearMap.range (kernel.ι φ).f.down = LinearMap.ker φ.f.down := by
    rw [← heKer, comp_f_down]
    have hsurj : Function.Surjective eKer.hom.f.down := by
      intro z
      refine ⟨eKer.inv.f.down z, ?_⟩
      exact congrArg (fun k : kerObj φ ⟶ kerObj φ => k.f.down z) eKer.inv_hom_id
    rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr hsurj, Submodule.map_top]
    exact kerInc_range φ
  let eCoim : Abelian.coimage φ ≅ cokerObj (kernel.ι φ) :=
    IsColimit.coconePointUniqueUpToIso (colimit.isColimit _) (cokerIsColimit (kernel.ι φ))
  have heCoim : Abelian.coimage.π φ ≫ eCoim.hom = cokerπ (kernel.ι φ) :=
    IsColimit.comp_coconePointUniqueUpToIso_hom (colimit.isColimit _) (cokerIsColimit (kernel.ι φ))
      WalkingParallelPair.one
  have heCoim_inj : Function.Injective eCoim.hom.f.down := by
    intro a b hab
    have ha : eCoim.inv.f.down (eCoim.hom.f.down a) = a :=
      congrArg (fun k : Abelian.coimage φ ⟶ Abelian.coimage φ => k.f.down a) eCoim.hom_inv_id
    have hb : eCoim.inv.f.down (eCoim.hom.f.down b) = b :=
      congrArg (fun k : Abelian.coimage φ ⟶ Abelian.coimage φ => k.f.down b) eCoim.hom_inv_id
    rw [← ha, ← hb, hab]
  have hcoim_surj : Function.Surjective (Abelian.coimage.π φ).f.down := by
    have h1 : Function.Surjective (Abelian.coimage.π φ ≫ eCoim.hom).f.down := by
      rw [heCoim]
      exact cokerProj_surjective (kernel.ι φ)
    intro y
    rcases h1 (eCoim.hom.f.down y) with ⟨x, hx⟩
    exact ⟨x, heCoim_inj hx⟩
  have hcoim_ker : LinearMap.ker (Abelian.coimage.π φ).f.down = LinearMap.ker φ.f.down := by
    ext x
    have hmem : x ∈ LinearMap.ker (Abelian.coimage.π φ).f.down ↔ x ∈ cokerSub (kernel.ι φ) := by
      rw [← cokerProj_ker (kernel.ι φ), LinearMap.mem_ker, LinearMap.mem_ker]
      have hfac : eCoim.hom.f.down ((Abelian.coimage.π φ).f.down x) = cokerProj (kernel.ι φ) x :=
        congrArg (fun k : X ⟶ cokerObj (kernel.ι φ) => k.f.down x) heCoim
      rw [← hfac]
      exact (map_eq_zero_iff eCoim.hom.f.down heCoim_inj).symm
    rw [hmem]
    unfold cokerSub
    rw [hker_range]
    constructor
    · rintro ⟨h4, h6⟩
      rcases Submodule.mem_sup.mp h4 with ⟨u4, hu4, k1, hk1, h1⟩
      rcases Submodule.mem_sup.mp h6 with ⟨u6, hu6, k2, hk2, h2⟩
      have hf4 : φ.f.down x ∈ Y.v4 := by
        rw [← h1, map_add, LinearMap.mem_ker.mp hk1, add_zero]
        exact φ.map4 ⟨u4, hu4, rfl⟩
      have hf6 : φ.f.down x ∈ Y.v6 := by
        rw [← h2, map_add, LinearMap.mem_ker.mp hk2, add_zero]
        exact φ.map6 ⟨u6, hu6, rfl⟩
      exact Y.eq_zero_of_mem_v4_v6 hf4 hf6
    · intro hx
      exact ⟨Submodule.mem_sup_right hx, Submodule.mem_sup_right hx⟩
  let eCoker : cokernel φ ≅ cokerObj φ :=
    IsColimit.coconePointUniqueUpToIso (colimit.isColimit _) (cokerIsColimit φ)
  have heCoker : cokernel.π φ ≫ eCoker.hom = cokerπ φ :=
    IsColimit.comp_coconePointUniqueUpToIso_hom (colimit.isColimit _) (cokerIsColimit φ)
      WalkingParallelPair.one
  have hcoker_ker : LinearMap.ker (cokernel.π φ).f.down = cokerSub φ := by
    ext y
    have hinj : Function.Injective eCoker.hom.f.down := by
      intro a b hab
      have ha : eCoker.inv.f.down (eCoker.hom.f.down a) = a :=
        congrArg (fun k : cokernel φ ⟶ cokernel φ => k.f.down a) eCoker.hom_inv_id
      have hb : eCoker.inv.f.down (eCoker.hom.f.down b) = b :=
        congrArg (fun k : cokernel φ ⟶ cokernel φ => k.f.down b) eCoker.hom_inv_id
      rw [← ha, ← hb, hab]
    rw [← cokerProj_ker φ, LinearMap.mem_ker, LinearMap.mem_ker]
    have hfac : eCoker.hom.f.down ((cokernel.π φ).f.down y) = cokerProj φ y :=
      congrArg (fun k : Y ⟶ cokerObj φ => k.f.down y) heCoker
    rw [← hfac]
    exact (map_eq_zero_iff eCoker.hom.f.down hinj).symm
  let eIm : Abelian.image φ ≅ kerObj (cokernel.π φ) :=
    IsLimit.conePointUniqueUpToIso (limit.isLimit _) (kerIsLimit (cokernel.π φ))
  have heIm : eIm.hom ≫ kerι (cokernel.π φ) = Abelian.image.ι φ :=
    IsLimit.conePointUniqueUpToIso_hom_comp (limit.isLimit _) (kerIsLimit (cokernel.π φ))
      WalkingParallelPair.zero
  have him_v4 : ∀ z, (Abelian.image.ι φ).f.down z ∈ Y.v4 → z ∈ (Abelian.image φ).v4 := by
    intro z hz
    have h1 : eIm.hom.f.down z ∈ (kerObj (cokernel.π φ)).v4 := by
      change kerInc (cokernel.π φ) (eIm.hom.f.down z) ∈ Y.v4
      have hfac : kerInc (cokernel.π φ) (eIm.hom.f.down z) = (Abelian.image.ι φ).f.down z :=
        congrArg (fun k : Abelian.image φ ⟶ Y => k.f.down z) heIm
      rw [hfac]
      exact hz
    have h2 : eIm.inv.f.down (eIm.hom.f.down z) ∈ (Abelian.image φ).v4 :=
      eIm.inv.map4 ⟨eIm.hom.f.down z, h1, rfl⟩
    have hid : eIm.inv.f.down (eIm.hom.f.down z) = z :=
      congrArg (fun k : Abelian.image φ ⟶ Abelian.image φ => k.f.down z) eIm.hom_inv_id
    rw [← hid]
    exact h2
  have him_v6 : ∀ z, (Abelian.image.ι φ).f.down z ∈ Y.v6 → z ∈ (Abelian.image φ).v6 := by
    intro z hz
    have h1 : eIm.hom.f.down z ∈ (kerObj (cokernel.π φ)).v6 := by
      change kerInc (cokernel.π φ) (eIm.hom.f.down z) ∈ Y.v6
      have hfac : kerInc (cokernel.π φ) (eIm.hom.f.down z) = (Abelian.image.ι φ).f.down z :=
        congrArg (fun k : Abelian.image φ ⟶ Y => k.f.down z) heIm
      rw [hfac]
      exact hz
    have h2 : eIm.inv.f.down (eIm.hom.f.down z) ∈ (Abelian.image φ).v6 :=
      eIm.inv.map6 ⟨eIm.hom.f.down z, h1, rfl⟩
    have hid : eIm.inv.f.down (eIm.hom.f.down z) = z :=
      congrArg (fun k : Abelian.image φ ⟶ Abelian.image φ => k.f.down z) eIm.hom_inv_id
    rw [← hid]
    exact h2
  have him_range : ∀ z, (Abelian.image.ι φ).f.down z ∈ cokerSub φ := by
    intro z
    rw [← hcoker_ker, LinearMap.mem_ker]
    exact congrArg (fun k : Abelian.image φ ⟶ cokernel φ => k.f.down z)
      (kernel.condition (cokernel.π φ))
  have hfac_eq : ∀ x,
      (Abelian.image.ι φ).f.down ((coimageImageComparison φ).f.down ((Abelian.coimage.π φ).f.down x)) =
        φ.f.down x := fun x =>
    congrArg (fun k : X ⟶ Y => k.f.down x) (coimage_image_factorisation φ)
  constructor
  · apply mono_of_injective
    intro a b hab
    rcases hcoim_surj a with ⟨x, rfl⟩
    rcases hcoim_surj b with ⟨x', rfl⟩
    have hdiff_ker : x - x' ∈ LinearMap.ker φ.f.down := by
      rw [LinearMap.mem_ker, map_sub, ← hfac_eq x, ← hfac_eq x', hab, sub_self]
    rw [← hcoim_ker, LinearMap.mem_ker, map_sub] at hdiff_ker
    exact sub_eq_zero.mp hdiff_ker
  · refine ⟨fun {W} g h hgh => ?_⟩
    suffices h0 : g - h = 0 from sub_eq_zero.mp h0
    let r : Abelian.image φ ⟶ W := g - h
    have hr : coimageImageComparison φ ≫ r = 0 := by
      simp [r, Preadditive.comp_sub, hgh]
    apply RumpHom.ext_apply
    intro z
    have hzN : (Abelian.image.ι φ).f.down z ∈ cokerSub φ := him_range z
    rcases Submodule.mem_sup.mp hzN.1 with ⟨v4, hv4, i1, ⟨x1, rfl⟩, h1⟩
    rcases Submodule.mem_sup.mp hzN.2 with ⟨v6, hv6, i2, ⟨x2, rfl⟩, h2⟩
    let z1 := (coimageImageComparison φ).f.down ((Abelian.coimage.π φ).f.down x1)
    let z2 := (coimageImageComparison φ).f.down ((Abelian.coimage.π φ).f.down x2)
    have hz1_mem : z - z1 ∈ (Abelian.image φ).v4 := by
      apply him_v4
      rw [map_sub, hfac_eq x1]
      have : (Abelian.image.ι φ).f.down z - φ.f.down x1 = v4 := by
        rw [← h1]; abel
      rw [this]; exact hv4
    have hz2_mem : z - z2 ∈ (Abelian.image φ).v6 := by
      apply him_v6
      rw [map_sub, hfac_eq x2]
      have : (Abelian.image.ι φ).f.down z - φ.f.down x2 = v6 := by
        rw [← h2]; abel
      rw [this]; exact hv6
    have hr1 : r.f.down z1 = 0 :=
      congrArg (fun k : Abelian.coimage φ ⟶ W => k.f.down ((Abelian.coimage.π φ).f.down x1)) hr
    have hr2 : r.f.down z2 = 0 :=
      congrArg (fun k : Abelian.coimage φ ⟶ W => k.f.down ((Abelian.coimage.π φ).f.down x2)) hr
    have hrz4 : r.f.down z ∈ W.v4 := by
      have := r.map4 ⟨z - z1, hz1_mem, rfl⟩
      rw [map_sub, hr1, sub_zero] at this
      exact this
    have hrz6 : r.f.down z ∈ W.v6 := by
      have := r.map6 ⟨z - z2, hz2_mem, rfl⟩
      rw [map_sub, hr2, sub_zero] at this
      exact this
    exact W.eq_zero_of_mem_v4_v6 hrz4 hrz6

/-! ### Self-duality of Palamodov semi-abelian categories -/

section OpDuality

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasFiniteBiproducts C] [HasKernels C] [HasCokernels C]

instance instHasKernelsOp : HasKernels Cᵒᵖ := by
  refine ⟨fun {X Y} f => ?_⟩
  have hcolim : IsColimit (CokernelCofork.ofπ (cokernel.π f.unop) (cokernel.condition f.unop)) :=
    cokernelIsCokernel f.unop
  exact ⟨⟨_, CokernelCofork.IsColimit.ofπOp (cokernel.π f.unop) (cokernel.condition f.unop) hcolim⟩⟩

instance instHasCokernelsOp : HasCokernels Cᵒᵖ := by
  refine ⟨fun {X Y} f => ?_⟩
  have hlim : IsLimit (KernelFork.ofι (kernel.ι f.unop) (kernel.condition f.unop)) :=
    kernelIsKernel f.unop
  exact ⟨⟨_, KernelFork.IsLimit.ofιOp (kernel.ι f.unop) (kernel.condition f.unop) hlim⟩⟩

instance instHasFiniteBiproductsOp : HasFiniteBiproducts Cᵒᵖ := by
  have : HasFiniteCoproducts C := hasFiniteCoproducts_of_hasFiniteBiproducts C
  have : HasFiniteProducts Cᵒᵖ := ⟨fun n => by
    have : HasColimitsOfShape (Discrete (Fin n))ᵒᵖ C :=
      hasColimitsOfShape_of_equivalence (Discrete.opposite (Fin n)).symm
    exact hasLimitsOfShape_op_of_hasColimitsOfShape⟩
  exact HasFiniteBiproducts.of_hasFiniteProducts

lemma isPalamodovSemiAbelian_op (hC : OMA.S_mo_272537_c3.IsPalamodovSemiAbelian C) :
    OMA.S_mo_272537_c3.IsPalamodovSemiAbelian Cᵒᵖ := by
  intro X Y f
  let g : Y.unop ⟶ X.unop := f.unop
  have hker_unop_colim :
      IsColimit (CokernelCofork.ofπ (kernel.ι f).unop (show g ≫ (kernel.ι f).unop = 0 by
        change (kernel.ι f ≫ f).unop = 0; rw [kernel.condition]; rfl)) :=
    KernelFork.IsLimit.ofιUnop (kernel.ι f) (kernel.condition f) (kernelIsKernel f)
  let e1 : (kernel f).unop ≅ cokernel g :=
    IsColimit.coconePointUniqueUpToIso hker_unop_colim (colimit.isColimit (parallelPair g 0))
  have he1 : (kernel.ι f).unop ≫ e1.hom = cokernel.π g :=
    IsColimit.comp_coconePointUniqueUpToIso_hom hker_unop_colim
      (colimit.isColimit (parallelPair g 0)) WalkingParallelPair.one
  have hcoim_unop_lim0 :
      IsLimit (KernelFork.ofι (Abelian.coimage.π f).unop
        (show (Abelian.coimage.π f).unop ≫ (kernel.ι f).unop = 0 by
          change (kernel.ι f ≫ Abelian.coimage.π f).unop = 0
          rw [cokernel.condition]; rfl)) :=
    CokernelCofork.IsColimit.ofπUnop (Abelian.coimage.π f) (cokernel.condition (kernel.ι f))
      (cokernelIsCokernel (kernel.ι f))
  have hcoim_unop_lim :
      IsLimit (KernelFork.ofι (Abelian.coimage.π f).unop
        (show (Abelian.coimage.π f).unop ≫ cokernel.π g = 0 by
          rw [← he1, ← Category.assoc]
          have : (Abelian.coimage.π f).unop ≫ (kernel.ι f).unop = 0 := by
            change (kernel.ι f ≫ Abelian.coimage.π f).unop = 0
            rw [cokernel.condition]; rfl
          rw [this, zero_comp])) :=
    isKernelCompMono hcoim_unop_lim0 e1.hom he1.symm
  let e2 : (Abelian.coimage f).unop ≅ Abelian.image g :=
    IsLimit.conePointUniqueUpToIso hcoim_unop_lim (limit.isLimit (parallelPair (cokernel.π g) 0))
  have he2 : e2.hom ≫ Abelian.image.ι g = (Abelian.coimage.π f).unop :=
    IsLimit.conePointUniqueUpToIso_hom_comp hcoim_unop_lim
      (limit.isLimit (parallelPair (cokernel.π g) 0)) WalkingParallelPair.zero
  have hcoker_unop_lim :
      IsLimit (KernelFork.ofι (cokernel.π f).unop (show (cokernel.π f).unop ≫ g = 0 by
        change (f ≫ cokernel.π f).unop = 0; rw [cokernel.condition]; rfl)) :=
    CokernelCofork.IsColimit.ofπUnop (cokernel.π f) (cokernel.condition f) (cokernelIsCokernel f)
  let e3 : (cokernel f).unop ≅ kernel g :=
    IsLimit.conePointUniqueUpToIso hcoker_unop_lim (limit.isLimit (parallelPair g 0))
  have he3 : e3.hom ≫ kernel.ι g = (cokernel.π f).unop :=
    IsLimit.conePointUniqueUpToIso_hom_comp hcoker_unop_lim
      (limit.isLimit (parallelPair g 0)) WalkingParallelPair.zero
  have him_unop_colim0 :
      IsColimit (CokernelCofork.ofπ (Abelian.image.ι f).unop
        (show (cokernel.π f).unop ≫ (Abelian.image.ι f).unop = 0 by
          change (Abelian.image.ι f ≫ cokernel.π f).unop = 0
          rw [kernel.condition]; rfl)) :=
    KernelFork.IsLimit.ofιUnop (Abelian.image.ι f) (kernel.condition (cokernel.π f))
      (kernelIsKernel (cokernel.π f))
  have him_unop_colim :
      IsColimit (CokernelCofork.ofπ (Abelian.image.ι f).unop
        (show kernel.ι g ≫ (Abelian.image.ι f).unop = 0 by
          have : kernel.ι g = e3.inv ≫ (cokernel.π f).unop := by rw [← he3, Iso.inv_hom_id_assoc]
          rw [this, Category.assoc]
          have h0 : (cokernel.π f).unop ≫ (Abelian.image.ι f).unop = 0 := by
            change (Abelian.image.ι f ≫ cokernel.π f).unop = 0
            rw [kernel.condition]; rfl
          rw [h0, comp_zero])) :=
    isCokernelEpiComp him_unop_colim0 e3.inv (by rw [← he3, Iso.inv_hom_id_assoc])
  let e4 : Abelian.coimage g ≅ (Abelian.image f).unop :=
    IsColimit.coconePointUniqueUpToIso (colimit.isColimit (parallelPair (kernel.ι g) 0)) him_unop_colim
  have he4 : Abelian.coimage.π g ≫ e4.hom = (Abelian.image.ι f).unop :=
    IsColimit.comp_coconePointUniqueUpToIso_hom (colimit.isColimit (parallelPair (kernel.ι g) 0))
      him_unop_colim WalkingParallelPair.one
  have hcomp :
      e4.hom ≫ (coimageImageComparison f).unop ≫ e2.hom = coimageImageComparison g := by
    rw [← cancel_epi (Abelian.coimage.π g), ← cancel_mono (Abelian.image.ι g)]
    simp only [Category.assoc]
    calc
      Abelian.coimage.π g ≫ e4.hom ≫ (coimageImageComparison f).unop ≫ e2.hom ≫ Abelian.image.ι g
        = (Abelian.coimage.π g ≫ e4.hom) ≫ (coimageImageComparison f).unop ≫ (e2.hom ≫ Abelian.image.ι g) := by
          simp only [Category.assoc]
      _ = (Abelian.image.ι f).unop ≫ (coimageImageComparison f).unop ≫ (Abelian.coimage.π f).unop := by
          rw [he4, he2]
      _ = (Abelian.coimage.π f ≫ coimageImageComparison f ≫ Abelian.image.ι f).unop := by
          simp only [unop_comp, Category.assoc]
      _ = g := by rw [coimage_image_factorisation f]
      _ = Abelian.coimage.π g ≫ coimageImageComparison g ≫ Abelian.image.ι g :=
          (coimage_image_factorisation g).symm
  have hunop_eq :
      (coimageImageComparison f).unop = e4.inv ≫ coimageImageComparison g ≫ e2.inv := by
    rw [← hcomp]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc]
  have : Mono (coimageImageComparison g) := (hC g).1
  have : Epi (coimageImageComparison g) := (hC g).2
  have hmono_unop : Mono (coimageImageComparison f).unop := by rw [hunop_eq]; infer_instance
  have hepi_unop : Epi (coimageImageComparison f).unop := by rw [hunop_eq]; infer_instance
  constructor
  · refine ⟨fun {Z} a b hab => Quiver.Hom.unop_inj ?_⟩
    rw [← cancel_epi (coimageImageComparison f).unop]
    have := congrArg Quiver.Hom.unop hab
    simpa only [unop_comp] using this
  · refine ⟨fun {Z} a b hab => Quiver.Hom.unop_inj ?_⟩
    rw [← cancel_mono (coimageImageComparison f).unop]
    have := congrArg Quiver.Hom.unop hab
    simpa only [unop_comp] using this

end OpDuality

/-! ### Explicit pushout of a regular mono in `RumpObj` that is not a regular mono -/

def spanE0 : Submodule ℚ (Fin 2 → ℚ) :=
  Submodule.span ℚ {fun i : Fin 2 => if i = 0 then (1 : ℚ) else 0}

def spanE1 : Submodule ℚ (Fin 2 → ℚ) :=
  Submodule.span ℚ {fun i : Fin 2 => if i = 1 then (1 : ℚ) else 0}

lemma mem_spanE0_iff (x : Fin 2 → ℚ) : x ∈ spanE0 ↔ x 1 = 0 := by
  simp only [spanE0, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    simp
  · intro hx
    refine ⟨x 0, ?_⟩
    ext i
    fin_cases i <;> simp [hx]

lemma mem_spanE1_iff (x : Fin 2 → ℚ) : x ∈ spanE1 ↔ x 0 = 0 := by
  simp only [spanE1, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    simp
  · intro hx
    refine ⟨x 1, ?_⟩
    ext i
    fin_cases i <;> simp [hx]

abbrev objK : RumpObj.{u} where
  n := ULift.up 1
  v2 := ⊥
  v4 := ⊥
  v6 := ⊥
  h46 := by simp
  hmod := by simp

abbrev objX : RumpObj.{u} where
  n := ULift.up 2
  v2 := spanE0
  v4 := spanE1
  v6 := ⊥
  h46 := by simp
  hmod := by
    intro x hx
    have h4 : x ∈ spanE1 := by simpa using hx.1
    have h2 : x ∈ spanE0 := hx.2
    have hx0 : x = 0 := by
      ext i
      fin_cases i
      · exact (mem_spanE1_iff x).mp h4
      · exact (mem_spanE0_iff x).mp h2
    rw [hx0]
    exact Submodule.zero_mem _

abbrev objK' : RumpObj.{u} where
  n := ULift.up 1
  v2 := ⊥
  v4 := ⊥
  v6 := ⊤
  h46 := by simp
  hmod := by simp

abbrev objY : RumpObj.{u} where
  n := ULift.up 2
  v2 := ⊤
  v4 := spanE0
  v6 := spanE1
  h46 := by
    ext x
    simp only [Submodule.mem_inf, mem_spanE0_iff, mem_spanE1_iff, Submodule.mem_bot]
    constructor
    · rintro ⟨h1, h0⟩
      ext i
      fin_cases i <;> assumption
    · rintro rfl
      exact ⟨rfl, rfl⟩
  hmod := by
    simp

abbrev objP1 : RumpObj.{u} where
  n := ULift.up 1
  v2 := ⊤
  v4 := ⊤
  v6 := ⊥
  h46 := by simp
  hmod := by simp

abbrev objP3 : RumpObj.{u} where
  n := ULift.up 1
  v2 := ⊤
  v4 := ⊥
  v6 := ⊤
  h46 := by simp
  hmod := by simp

def morI : objK.{u} ⟶ objX.{u} where
  f := ULift.up
    { toFun := fun (x : Fin 1 → ℚ) (_ : Fin 2) => x 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map2 := by simp
  map4 := by simp
  map6 := by simp

def morH : objX.{u} ⟶ objP1.{u} where
  f := ULift.up
    { toFun := fun (x : Fin 2 → ℚ) (_ : Fin 1) => x 0 - x 1
      map_add' := fun a b => by ext _; dsimp; ring
      map_smul' := fun c a => by ext _; dsimp; ring }
  map2 := le_top
  map4 := le_top
  map6 := by simp

def morAlpha : objK.{u} ⟶ objK'.{u} where
  f := ULift.up (LinearMap.id : (Fin 1 → ℚ) →ₗ[ℚ] (Fin 1 → ℚ))
  map2 := by simp
  map4 := by simp
  map6 := by simp

def morJ : objK'.{u} ⟶ objY.{u} where
  f := ULift.up
    { toFun := fun (x : Fin 1 → ℚ) (i : Fin 2) => if i = 1 then x 0 else 0
      map_add' := fun a b => by ext i; fin_cases i <;> simp
      map_smul' := fun c a => by ext i; fin_cases i <;> simp }
  map2 := by simp
  map4 := by simp
  map6 := by
    rintro _ ⟨x, _, rfl⟩
    change (fun i : Fin 2 => if i = 1 then x 0 else 0) ∈ spanE1
    rw [mem_spanE1_iff]
    simp

def morBeta : objX.{u} ⟶ objY.{u} where
  f := ULift.up
    { toFun := fun (x : Fin 2 → ℚ) (i : Fin 2) => if i = 0 then x 0 - x 1 else x 0
      map_add' := fun a b => by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c a => by ext i; fin_cases i <;> simp; ring }
  map2 := le_top
  map4 := by
    rintro _ ⟨x, hx, rfl⟩
    change (fun i : Fin 2 => if i = 0 then x 0 - x 1 else x 0) ∈ spanE0
    rw [mem_spanE0_iff]
    have hx0 : x 0 = 0 := (mem_spanE1_iff x).mp hx
    simp [hx0]
  map6 := by simp

lemma morI_isRegularMono : IsRegularMono (morI.{u, v}) := by
  have hw : morI.{u, v} ≫ morH.{u, v} = morI.{u, v} ≫ (0 : objX.{u} ⟶ objP1.{u}) := by
    apply RumpHom.ext_apply
    intro x
    ext i
    simp [morI, morH, comp_f_down, zero_f_down]
  refine isRegularMono_of_regularMono
    { Z := objP1.{u}
      left := morH.{u, v}
      right := 0
      w := hw
      isLimit := Fork.IsLimit.mk _ ?_ ?_ ?_ }
  · intro s
    have hs : ∀ w, s.ι.f.down w 0 = s.ι.f.down w 1 := by
      intro w
      have h := congrFun (congrArg (fun k : s.pt ⟶ objP1.{u} => k.f.down w) s.condition) 0
      simp only [comp_f_down, zero_f_down, morH, LinearMap.comp_apply, LinearMap.zero_apply,
        LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at h
      exact sub_eq_zero.mp h
    refine
      { f := ULift.up
          { toFun := fun w (_ : Fin 1) => s.ι.f.down w 0
            map_add' := fun a b => by ext _; simp
            map_smul' := fun c a => by ext _; simp }
        map2 := by
          rintro _ ⟨w, hw, rfl⟩
          have h1 : s.ι.f.down w ∈ spanE0 := s.ι.map2 ⟨w, hw, rfl⟩
          have h0 : s.ι.f.down w 1 = 0 := (mem_spanE0_iff _).mp h1
          have h00 : s.ι.f.down w 0 = 0 := (hs w).trans h0
          change (fun _ : Fin 1 => s.ι.f.down w 0) ∈ (⊥ : Submodule ℚ (Fin 1 → ℚ))
          rw [Submodule.mem_bot]
          ext _; exact h00
        map4 := by
          rintro _ ⟨w, hw, rfl⟩
          have h1 : s.ι.f.down w ∈ spanE1 := s.ι.map4 ⟨w, hw, rfl⟩
          have h0 : s.ι.f.down w 0 = 0 := (mem_spanE1_iff _).mp h1
          change (fun _ : Fin 1 => s.ι.f.down w 0) ∈ (⊥ : Submodule ℚ (Fin 1 → ℚ))
          rw [Submodule.mem_bot]
          ext _; exact h0
        map6 := by
          rintro _ ⟨w, hw, rfl⟩
          have h1 : s.ι.f.down w ∈ (⊥ : Submodule ℚ (Fin 2 → ℚ)) := s.ι.map6 ⟨w, hw, rfl⟩
          have h0 : s.ι.f.down w = 0 := (Submodule.mem_bot ℚ).mp h1
          change (fun _ : Fin 1 => s.ι.f.down w 0) ∈ (⊥ : Submodule ℚ (Fin 1 → ℚ))
          rw [Submodule.mem_bot]
          ext _; simp [h0] }
  · intro s
    have hs : ∀ w, s.ι.f.down w 0 = s.ι.f.down w 1 := by
      intro w
      have h := congrFun (congrArg (fun k : s.pt ⟶ objP1.{u} => k.f.down w) s.condition) 0
      simp only [comp_f_down, zero_f_down, morH, LinearMap.comp_apply, LinearMap.zero_apply,
        LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at h
      exact sub_eq_zero.mp h
    apply RumpHom.ext_apply
    intro w
    ext i
    fin_cases i
    · rfl
    · exact hs w
  · intro s m hm
    apply RumpHom.ext_apply
    intro w
    ext i
    fin_cases i
    have h := congrFun (congrArg (fun k : s.pt ⟶ objX.{u} => k.f.down w) hm) 0
    exact h

def vecE0 : Fin 2 → ℚ := fun i => if i = 0 then 1 else 0
def vecE1 : Fin 2 → ℚ := fun i => if i = 1 then 1 else 0
def vecOne1 : Fin 1 → ℚ := fun _ => 1

def pushoutDesc (s : PushoutCocone (morI.{u, v}) (morAlpha.{u, v})) : objY.{u} ⟶ s.pt := by
  let w1 := s.inl.f.down vecE0
  let w2 := s.inl.f.down vecE1
  let w3 := s.inr.f.down vecOne1
  have hw1 : w1 ∈ s.pt.v2 := s.inl.map2 ⟨vecE0, (mem_spanE0_iff vecE0).mpr rfl, rfl⟩
  have hw2 : w2 ∈ s.pt.v4 := s.inl.map4 ⟨vecE1, (mem_spanE1_iff vecE1).mpr rfl, rfl⟩
  have hw3 : w3 ∈ s.pt.v6 := s.inr.map6 ⟨vecOne1, trivial, rfl⟩
  have hcond : w1 + w2 = w3 := by
    have h := congrArg (fun k : objK.{u} ⟶ s.pt => k.f.down vecOne1) s.condition
    have he : vecE0 + vecE1 = morI.{u, v}.f.down vecOne1 := by
      ext i; fin_cases i <;> simp [vecE0, vecE1, vecOne1, morI]
    have hlhs : (morI.{u, v} ≫ s.inl).f.down vecOne1 = w1 + w2 := by
      change s.inl.f.down (morI.{u, v}.f.down vecOne1) = _
      rw [← he, map_add]
    have hrhs : (morAlpha.{u, v} ≫ s.inr).f.down vecOne1 = w3 := rfl
    rw [← hlhs, ← hrhs]
    exact h
  have hneg_w2_v4 : -w2 ∈ s.pt.v4 := s.pt.v4.neg_mem hw2
  have hsum_v2 : (-w2) + w3 ∈ s.pt.v2 := by
    have : (-w2) + w3 = w1 := by rw [← hcond]; abel
    rw [this]; exact hw1
  have hsplit := s.pt.split_mem hneg_w2_v4 hw3 hsum_v2
  exact
    { f := ULift.up
        { toFun := fun (y : Fin 2 → ℚ) => y 0 • (-w2) + y 1 • w3
          map_add' := fun a b => by
            simp only [Pi.add_apply, add_smul]
            abel
          map_smul' := fun c a => by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, mul_smul] }
      map2 := by
        rintro _ ⟨y, _, rfl⟩
        exact s.pt.v2.add_mem (s.pt.v2.smul_mem (y 0) hsplit.1) (s.pt.v2.smul_mem (y 1) hsplit.2)
      map4 := by
        rintro _ ⟨y, hy, rfl⟩
        have hy1 : y 1 = 0 := (mem_spanE0_iff y).mp hy
        simp only [LinearMap.coe_mk, AddHom.coe_mk, hy1, zero_smul, add_zero]
        exact s.pt.v4.smul_mem (y 0) hneg_w2_v4
      map6 := by
        rintro _ ⟨y, hy, rfl⟩
        have hy0 : y 0 = 0 := (mem_spanE1_iff y).mp hy
        simp only [LinearMap.coe_mk, AddHom.coe_mk, hy0, zero_smul, zero_add]
        exact s.pt.v6.smul_mem (y 1) hw3 }

lemma pushoutDesc_apply (s : PushoutCocone (morI.{u, v}) (morAlpha.{u, v})) (y : Fin 2 → ℚ) :
    (pushoutDesc s).f.down y = y 0 • (-s.inl.f.down vecE1) + y 1 • s.inr.f.down vecOne1 := rfl

lemma square_isPushout :
    IsPushout (morI.{u, v}) (morAlpha.{u, v}) (morBeta.{u, v}) (morJ.{u, v}) := by
  have hcomm : morI.{u, v} ≫ morBeta.{u, v} = morAlpha.{u, v} ≫ morJ.{u, v} := by
    apply RumpHom.ext_apply
    intro x
    ext i
    fin_cases i <;> simp [morI, morBeta, morAlpha, morJ, comp_f_down]
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk hcomm pushoutDesc ?_ ?_ ?_)
  · intro s
    have hcond : s.inl.f.down vecE0 + s.inl.f.down vecE1 = s.inr.f.down vecOne1 := by
      have h := congrArg (fun k : objK.{u} ⟶ s.pt => k.f.down vecOne1) s.condition
      have he : vecE0 + vecE1 = morI.{u, v}.f.down vecOne1 := by
        ext i; fin_cases i <;> simp [vecE0, vecE1, vecOne1, morI]
      have hlhs : (morI.{u, v} ≫ s.inl).f.down vecOne1 = s.inl.f.down vecE0 + s.inl.f.down vecE1 := by
        change s.inl.f.down (morI.{u, v}.f.down vecOne1) = _
        rw [← he, map_add]
      have hrhs : (morAlpha.{u, v} ≫ s.inr).f.down vecOne1 = s.inr.f.down vecOne1 := rfl
      rw [← hlhs, ← hrhs]
      exact h
    apply RumpHom.ext_apply
    intro x
    have hx : x = x 0 • vecE0 + x 1 • vecE1 := by
      ext i; fin_cases i <;> simp [vecE0, vecE1]
    rw [comp_f_down, LinearMap.comp_apply, pushoutDesc_apply]
    change (x 0 - x 1) • (-s.inl.f.down vecE1) + x 0 • s.inr.f.down vecOne1 = s.inl.f.down x
    conv_rhs => rw [hx, map_add, map_smul, map_smul]
    rw [← hcond, smul_add, sub_smul, smul_neg, smul_neg]
    abel
  · intro s
    apply RumpHom.ext_apply
    intro x
    have hx : x = x 0 • vecOne1 := by
      ext i; fin_cases i; simp [vecOne1]
    rw [comp_f_down, LinearMap.comp_apply, pushoutDesc_apply]
    change (0 : ℚ) • (-s.inl.f.down vecE1) + x 0 • s.inr.f.down vecOne1 = s.inr.f.down x
    rw [zero_smul, zero_add]
    conv_rhs => rw [hx, map_smul]
  · intro s m hm1 hm2
    have h0 : m.f.down vecE0 = -s.inl.f.down vecE1 := by
      have h := congrArg (fun k : objX.{u} ⟶ s.pt => k.f.down vecE1) hm1
      have hbe1 : morBeta.{u, v}.f.down vecE1 = -vecE0 := by
        ext i; fin_cases i <;> simp [morBeta, vecE0, vecE1]
      change m.f.down (morBeta.{u, v}.f.down vecE1) = s.inl.f.down vecE1 at h
      rw [hbe1, map_neg] at h
      exact neg_eq_iff_eq_neg.mp h
    have h1 : m.f.down vecE1 = s.inr.f.down vecOne1 := by
      have h := congrArg (fun k : objK'.{u} ⟶ s.pt => k.f.down vecOne1) hm2
      have hje : morJ.{u, v}.f.down vecOne1 = vecE1 := by
        ext i; fin_cases i <;> simp [morJ, vecE1, vecOne1]
      change m.f.down (morJ.{u, v}.f.down vecOne1) = s.inr.f.down vecOne1 at h
      rw [hje] at h
      exact h
    apply RumpHom.ext_apply
    intro y
    have hy : y = y 0 • vecE0 + y 1 • vecE1 := by
      ext i; fin_cases i <;> simp [vecE0, vecE1]
    rw [pushoutDesc_apply]
    conv_lhs => rw [hy, map_add, map_smul, map_smul, h0, h1]

def morS : objP3.{u} ⟶ objY.{u} where
  f := ULift.up
    { toFun := fun (x : Fin 1 → ℚ) (i : Fin 2) => if i = 1 then x 0 else 0
      map_add' := fun a b => by ext i; fin_cases i <;> simp
      map_smul' := fun c a => by ext i; fin_cases i <;> simp }
  map2 := le_top
  map4 := by simp
  map6 := by
    rintro _ ⟨x, _, rfl⟩
    change (fun i : Fin 2 => if i = 1 then x 0 else 0) ∈ spanE1
    rw [mem_spanE1_iff]
    simp

lemma morJ_not_isRegularMono : ¬ IsRegularMono (morJ.{u, v}) := by
  intro hreg
  have hrm : RegularMono (morJ.{u, v}) := IsRegularMono.getStruct morJ
  have heq : morS.{u, v} ≫ hrm.left = morS.{u, v} ≫ hrm.right := by
    apply RumpHom.ext_apply
    intro x
    have hw := congrArg (fun k : objK'.{u} ⟶ hrm.Z => k.f.down x) hrm.w
    simpa [morS, morJ, comp_f_down] using hw
  let u : objP3.{u} ⟶ objK'.{u} := hrm.isLimit.lift (Fork.ofι morS heq)
  have hfac : u ≫ morJ.{u, v} = morS.{u, v} :=
    hrm.isLimit.fac (Fork.ofι morS heq) WalkingParallelPair.zero
  have hu0 : u.f.down vecOne1 = 0 := by
    have hmem : u.f.down vecOne1 ∈ objK'.{u}.v2 := u.map2 ⟨vecOne1, trivial, rfl⟩
    exact (Submodule.mem_bot ℚ).mp hmem
  have h1 := congrFun (congrArg (fun k : objP3.{u} ⟶ objY.{u} => k.f.down vecOne1) hfac) 1
  simp only [comp_f_down, LinearMap.comp_apply, hu0, map_zero, Pi.zero_apply, morS,
    LinearMap.coe_mk, AddHom.coe_mk, ite_true, vecOne1] at h1
  exact zero_ne_one h1

lemma not_isWeaklyRegular_rumpObjOp :
    ¬ @OMA.S_mo_272537_c3.IsWeaklyRegular.{v, u} RumpObj.{u}ᵒᵖ inferInstance := by
  intro hreg
  have hpb : IsPullback (morJ.{u, v}).op (morBeta.{u, v}).op (morAlpha.{u, v}).op (morI.{u, v}).op :=
    square_isPushout.op
  have hi : IsRegularEpi (morI.{u, v}).op :=
    (isRegularEpi_op_iff_isRegularMono morI).mpr morI_isRegularMono
  have hj_prop : (MorphismProperty.regularEpi RumpObj.{u}ᵒᵖ) (morJ.{u, v}).op :=
    @MorphismProperty.IsStableUnderBaseChange.of_isPullback _ _ _ hreg.2.2 _ _ _ _ _ _ _ _ hpb.flip
      ((MorphismProperty.regularEpi_iff _).mpr hi)
  have hj : IsRegularEpi (morJ.{u, v}).op :=
    (MorphismProperty.regularEpi_iff _).mp hj_prop
  exact morJ_not_isRegularMono ((isRegularEpi_op_iff_isRegularMono morJ).mp hj)

end OMA.P_mo_272537_c3

theorem OMA.solution : type_of% @OMA.S_mo_272537_c3.main := by
  constructor
  · intro h
    exact OMA.P_mo_272537_c3.not_isWeaklyRegular_rumpObjOp
      (h OMA.P_mo_272537_c3.RumpObjᵒᵖ
        (OMA.P_mo_272537_c3.isPalamodovSemiAbelian_op
          OMA.P_mo_272537_c3.isPalamodovSemiAbelian_rumpObj))
  · intro C _ _ _ _ _ h
    constructor
    · intro X Y Z f g _
      have : HasEqualizers C := Preadditive.hasEqualizers_of_hasKernels
      have : HasFiniteLimits C :=
        Limits.hasFiniteLimits_of_hasEqualizers_and_finite_products
      infer_instance
    · intro X Y f
      have : Mono (coimageImageComparison f) := (h f).1
      refine ⟨Abelian.coimage f, Abelian.coimage.π f,
        coimageImageComparison f ≫ Abelian.image.ι f, ?_, inferInstance,
        coimage_image_factorisation f⟩
      change IsRegularEpi (coequalizer.π (kernel.ι f) 0)
      infer_instance
