import OMAStatements.S_mo_338374

open OMA.S_mo_338374 SemidirectProduct

private lemma peel_semi {K : GrpCat.{0}} (hK : HasSplitSeries K) :
    ∀ {H : GrpCat.{0}}, HasSplitSeries H → ∀ φ : K →* MulAut H,
      HasSplitSeries (GrpCat.of (H ⋊[φ] K)) := by
  induction hK with
  | simple K hf hs =>
    intro H hH φ
    exact HasSplitSeries.peel (G := GrpCat.of (H ⋊[φ] K)) (S := K) rightHom inr rightHom_inr hf hs <|
      HasSplitSeries.iso (G := H)
        ((MonoidHom.ofInjective (inl_injective (φ := φ))).trans (MulEquiv.subgroupCongr range_inl_eq_ker_rightHom)) hH
  | @iso K1 K2 e _ ih =>
    intro H hH φ
    exact HasSplitSeries.iso (G := GrpCat.of (H ⋊[φ.comp e.toMonoidHom] K1))
      (SemidirectProduct.congr (φ₁ := φ.comp e.toMonoidHom) (φ₂ := φ) (MulEquiv.refl H) e fun _ => by ext; rfl) (ih hH _)
  | @peel K S p s hs hf hsimp _ ih =>
    intro H hH φ
    exact HasSplitSeries.peel (G := GrpCat.of (H ⋊[φ] K)) (S := S) (p.comp rightHom) (inr.comp s) hs hf hsimp <|
      HasSplitSeries.iso (G := GrpCat.of (H ⋊[φ.comp p.ker.subtype] p.ker))
        { toFun := fun x => ⟨⟨x.left, x.right⟩, x.right.2⟩
          invFun := fun y => ⟨(y.1 : H ⋊[φ] K).left, ⟨(y.1 : H ⋊[φ] K).right, y.2⟩⟩
          left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_mul' := fun _ _ => rfl } (ih hH _)

theorem OMA.solution : type_of% @OMA.S_mo_338374.main := fun G => ⟨fun h => by
  induction h with
  | simple G hf hs => exact .simple G hf hs
  | iso e _ ih => exact .iso e ih
  | semidirect φ _ _ ih1 ih2 => exact peel_semi ih2 ih1 φ, fun h => by
  induction h with
  | simple G hf hs => exact .simple G hf hs
  | iso e _ ih => exact .iso e ih
  | @peel G S p s hs hf hsimp _ ih =>
    let N := p.ker
    let φ : S →* MulAut N := (MulAut.conjNormal (H := N)).comp s
    let f : N ⋊[φ] S →* G := SemidirectProduct.lift N.subtype s fun _ => by ext; simp [φ]
    have hf1 (x : N ⋊[φ] S) : f x = (x.left : G) * s x.right := rfl
    refine .iso (G := GrpCat.of (N ⋊[φ] S)) (MulEquiv.ofBijective f ⟨(injective_iff_map_eq_one f).2 fun x hx => ?_,
      fun g => ⟨⟨⟨g * (s (p g))⁻¹, by change p _ = 1; rw [map_mul, map_inv, hs, mul_inv_cancel]⟩, p g⟩, inv_mul_cancel_right ..⟩⟩)
      (.semidirect (H := GrpCat.of N) φ ih (.simple S hf hsimp))
    have h1 : x.right = 1 := by
      have := congrArg p hx; rw [hf1, map_mul, x.left.2, one_mul, hs, map_one] at this; exact this
    rw [hf1, h1, map_one, mul_one] at hx
    exact SemidirectProduct.ext (Subtype.ext hx) h1⟩
