import OMAStatements.S_mo_241807_c2

open scoped TensorProduct

private lemma finrank_detLine (I : Type) [Fintype I] :
    Module.finrank ℂ (OMA.S_mo_241807_c2.DetLine I) = 1 := by
  rw [OMA.S_mo_241807_c2.DetLine, exteriorPower.finrank_eq, Module.finrank_pi, Nat.choose_self]

theorem OMA.solution : type_of% @OMA.S_mo_241807_c2.main := by
  intro n
  have hrank1 : Module.finrank ℂ (OMA.S_mo_241807_c2.DetLine (Fin n)) = 1 :=
    finrank_detLine (Fin n)
  have hrankT :
      Module.finrank ℂ
          (OMA.S_mo_241807_c2.DetLine (Fin n) ⊗[ℂ] OMA.S_mo_241807_c2.DetLine (Fin n)) =
        Module.finrank ℂ (OMA.S_mo_241807_c2.DetLine (Fin 2 × Fin n)) := by
    rw [Module.finrank_tensorProduct, hrank1, finrank_detLine, mul_one]
  let μ :
      OMA.S_mo_241807_c2.DetLine (Fin n) ⊗[ℂ] OMA.S_mo_241807_c2.DetLine (Fin n) ≃ₗ[ℂ]
        OMA.S_mo_241807_c2.DetLine (Fin 2 × Fin n) :=
    LinearEquiv.ofFinrankEq _ _ hrankT
  refine ⟨μ, fun x y => ?_⟩
  have hxy : x ⊗ₜ[ℂ] y = y ⊗ₜ[ℂ] x := by
    obtain ⟨v, _, hv⟩ := finrank_eq_one_iff'.mp hrank1
    obtain ⟨a, rfl⟩ := hv x
    obtain ⟨b, rfl⟩ := hv y
    simp only [TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_smul, mul_comm a b]
  rw [← hxy]
  set m := Fintype.card (Fin 2 × Fin n)
  let e : Fin m ≃ Fin 2 × Fin n := (Fintype.equivFin (Fin 2 × Fin n)).symm
  let v₀ : OMA.S_mo_241807_c2.DetLine (Fin 2 × Fin n) :=
    exteriorPower.ιMulti ℂ m (fun i => Pi.single (e i) (1 : ℂ))
  have hv₀_ne : v₀ ≠ 0 := by
    intro h0
    let f : Fin m → Module.Dual ℂ ((Fin 2 × Fin n) → ℂ) := fun j => LinearMap.proj (e j)
    have h1 :
        exteriorPower.pairingDual ℂ ((Fin 2 × Fin n) → ℂ) m (exteriorPower.ιMulti ℂ m f) v₀ = 1 := by
      rw [exteriorPower.pairingDual_ιMulti_ιMulti]
      have hmat :
          Matrix.of (fun i j => f j (Pi.single (e i) (1 : ℂ))) = 1 := by
        ext i j
        simp only [f, LinearMap.proj_apply, Matrix.of_apply, Matrix.one_apply, Pi.single_apply,
          e.apply_eq_iff_eq, eq_comm]
      rw [hmat, Matrix.det_one]
    rw [h0, map_zero] at h1
    exact zero_ne_one h1
  have hdet_v₀ :
      OMA.S_mo_241807_c2.detSwap n v₀ = (-1 : ℂ) ^ (n * n) • v₀ := by
    rw [OMA.S_mo_241807_c2.detSwap, exteriorPower.map_apply_ιMulti]
    set σ := OMA.S_mo_241807_c2.swapComponents n
    have hfun :
        (LinearMap.funLeft ℂ ℂ σ ∘ fun i => Pi.single (e i) (1 : ℂ)) =
          fun i => Pi.single (σ⁻¹ (e i)) (1 : ℂ) := by
      ext i k
      simp only [Function.comp_apply, LinearMap.funLeft_apply, Pi.single_apply]
      congr 1
      exact propext (σ.eq_symm_apply).symm
    rw [hfun]
    let τ : Equiv.Perm (Fin m) := e.trans (σ⁻¹.trans e.symm)
    have heτ : ∀ i, e (τ i) = σ⁻¹ (e i) := fun i => by simp [τ]
    have hι :
        exteriorPower.ιMulti ℂ m (fun i => Pi.single (σ⁻¹ (e i)) (1 : ℂ)) =
          (Equiv.Perm.sign τ : ℤ) • v₀ := by
      have harg :
          (fun i => Pi.single (σ⁻¹ (e i)) (1 : ℂ)) =
            (fun i => Pi.single (e i) (1 : ℂ)) ∘ τ := by
        funext i
        simp only [Function.comp_apply, heτ i]
      rw [harg]
      exact (exteriorPower.ιMulti ℂ m).map_perm _ τ
    rw [hι]
    have hsign_τ : Equiv.Perm.sign τ = (-1 : ℤˣ) ^ n := by
      have h1 : Equiv.Perm.sign τ = Equiv.Perm.sign σ⁻¹ := by
        refine Equiv.Perm.sign_eq_sign_of_equiv τ σ⁻¹ e fun i => ?_
        simp [τ]
      rw [h1, Equiv.Perm.sign_inv]
      dsimp [σ, OMA.S_mo_241807_c2.swapComponents]
      rw [Equiv.Perm.sign_prodCongrLeft]
      have hswap : Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) = -1 :=
        Equiv.Perm.sign_swap (by decide)
      simp [hswap]
    rw [hsign_τ]
    have hpow : (-1 : ℂ) ^ (n * n) = (-1 : ℂ) ^ n := by
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have h2 : (k + k) * (k + k) = 2 * (2 * k * k) := by ring
        rw [h2, ← two_mul, pow_mul, pow_mul]
        norm_num
      · have h2 : (2 * k + 1) * (2 * k + 1) = 2 * (2 * k * k + 2 * k) + 1 := by ring
        rw [h2, pow_add, pow_add, pow_mul, pow_mul]
        norm_num
    rw [hpow]
    have hz : ((((-1 : ℤˣ) ^ n : ℤˣ) : ℤ) : ℂ) = (-1 : ℂ) ^ n := by
      push_cast
      rfl
    rw [← Int.cast_smul_eq_zsmul ℂ, hz]
  obtain ⟨v, _, hv⟩ := finrank_eq_one_iff'.mp (finrank_detLine (Fin 2 × Fin n))
  obtain ⟨c₀, hc₀⟩ := hv v₀
  have hc₀_ne : c₀ ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hc₀
    exact hv₀_ne hc₀.symm
  have hdet_v : OMA.S_mo_241807_c2.detSwap n v = (-1 : ℂ) ^ (n * n) • v := by
    apply smul_right_injective _ hc₀_ne
    calc
      c₀ • OMA.S_mo_241807_c2.detSwap n v
          = OMA.S_mo_241807_c2.detSwap n (c₀ • v) := (map_smul _ _ _).symm
      _ = OMA.S_mo_241807_c2.detSwap n v₀ := by rw [hc₀]
      _ = (-1 : ℂ) ^ (n * n) • v₀ := hdet_v₀
      _ = (-1 : ℂ) ^ (n * n) • (c₀ • v) := by rw [hc₀]
      _ = c₀ • ((-1 : ℂ) ^ (n * n) • v) := smul_comm _ _ _
  obtain ⟨c, hc⟩ := hv (μ (x ⊗ₜ[ℂ] y))
  rw [← hc, map_smul, hdet_v, smul_comm]
