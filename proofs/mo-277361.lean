import OMAStatements.S_mo_277361
open NumberField

theorem OMA.solution : type_of% @OMA.S_mo_277361.main := by
  intro E _ _ h2
  haveI : Algebra.IsQuadraticExtension ℚ E := ⟨h2⟩
  let Q := (Units.map (algebraMap ℚ E).toMonoidHom).range
  let ψ : Eˣ →* ((E ≃ₐ[ℚ] E) → Eˣ) :=
    { toFun := fun x σ => Units.map (σ : E →* E) x / x
      map_one' := funext fun _ => by simp
      map_mul' := fun _ _ => funext fun _ => by simp only [map_mul, Pi.mul_apply]; exact mul_div_mul_comm .. }
  have hker (x : Eˣ) : ψ x = 1 ↔ x ∈ Q := by
    refine ⟨fun h => ?_, fun ⟨u, hu⟩ => hu ▸ funext fun σ => by simp only [ψ, MonoidHom.coe_mk, OneHom.coe_mk, Pi.one_apply]; rw [div_eq_one]; ext; simp⟩
    have hfix (σ : E ≃ₐ[ℚ] E) : σ (x : E) = x := by simpa using congrArg Units.val (div_eq_one.1 (congrFun h σ))
    obtain ⟨q, hq⟩ := IntermediateField.mem_bot.1 ((IsGalois.mem_bot_iff_fixed (x : E)).2 hfix)
    exact ⟨Units.mk0 q (by rintro rfl; simp at hq; exact x.ne_zero hq.symm), Units.ext (by simp [hq])⟩
  let ψbar := QuotientGroup.lift Q ψ fun x hx => MonoidHom.mem_ker.2 ((hker x).2 hx)
  have hinj : Function.Injective ψbar := (injective_iff_map_eq_one _).2 fun a ha =>
    QuotientGroup.induction_on a (fun x h => (QuotientGroup.eq_one_iff x).2 ((hker x).1 (by rwa [QuotientGroup.lift_mk] at h))) ha
  let S : Set Eˣ := Set.range fun t : Units.torsion E => Units.map (algebraMap (𝓞 E) E).toMonoidHom t.1
  have hsub : (CommGroup.torsion (Eˣ ⧸ Q) : Set (Eˣ ⧸ Q)) ⊆ ψbar ⁻¹' (Set.univ.pi fun _ => S) := fun a ha σ _ => by
    have hζ : IsOfFinOrder (ψbar a σ) := (Pi.evalMonoidHom (fun _ => Eˣ) σ).isOfFinOrder (ψbar.isOfFinOrder ((CommGroup.mem_torsion _).1 ha))
    let ζ := ψbar a σ
    have hi1 : IsIntegral ℤ (ζ : E) := (IsPrimitiveRoot.orderOf (ζ : E)).isIntegral (by rw [orderOf_units]; exact hζ.orderOf_pos)
    have hi2 : IsIntegral ℤ ((ζ⁻¹ : Eˣ) : E) := (IsPrimitiveRoot.orderOf ((ζ⁻¹ : Eˣ) : E)).isIntegral (by rw [orderOf_units]; exact hζ.inv.orderOf_pos)
    let a' : 𝓞 E := ⟨ζ, hi1⟩; let b' : 𝓞 E := ⟨(ζ⁻¹ : Eˣ), hi2⟩
    have hab : a' * b' = 1 := Subtype.ext ζ.mul_inv
    let u : (𝓞 E)ˣ := ⟨a', b', hab, (mul_comm ..).trans hab⟩
    obtain ⟨n, hn, hn1⟩ := isOfFinOrder_iff_pow_eq_one.1 hζ
    exact ⟨⟨u, isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, Units.ext <| Subtype.ext <| by
      rw [Units.val_pow_eq_pow_val]; change (algebraMap (𝓞 E) E) (a' ^ n) = 1
      rw [map_pow]; change (ζ : E) ^ n = 1; exact by simpa [ζ] using congrArg Units.val hn1⟩⟩, by ext; rfl⟩
  exact (((Set.Finite.pi fun _ => Set.finite_range _).preimage hinj.injOn).subset hsub).to_subtype
