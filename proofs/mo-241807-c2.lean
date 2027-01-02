import OMAStatements.S_mo_241807_c2

open scoped TensorProduct
open OMA.S_mo_241807_c2

namespace Proof_mo_241807_c2

private def swapPair {n : ℕ} (j : Fin n) : Equiv.Perm (Fin 2 × Fin n) :=
  Equiv.swap (0, j) (1, j)

private def swapOn {n : ℕ} (s : Finset (Fin n)) : Equiv.Perm (Fin 2 × Fin n) where
  toFun p := if p.2 ∈ s then (Equiv.swap 0 1 p.1, p.2) else p
  invFun p := if p.2 ∈ s then (Equiv.swap 0 1 p.1, p.2) else p
  left_inv p := by by_cases h : p.2 ∈ s <;> simp [h]
  right_inv p := by by_cases h : p.2 ∈ s <;> simp [h]

private lemma swapOn_empty {n : ℕ} : swapOn (∅ : Finset (Fin n)) = 1 := by
  ext ⟨b, j⟩ <;> simp [swapOn]

private lemma swapOn_insert {n : ℕ} {a : Fin n} {s : Finset (Fin n)} (ha : a ∉ s) :
    swapOn (insert a s) = swapPair a * swapOn s := by
  apply Equiv.ext
  rintro ⟨b, j⟩
  by_cases hj : j = a
  · subst hj
    fin_cases b <;> simp [swapOn, swapPair, Equiv.Perm.mul_apply, ha]
  · by_cases hjs : j ∈ s
    · fin_cases b <;>
        simp [swapOn, swapPair, Equiv.Perm.mul_apply, hj, hjs, Equiv.swap_apply_of_ne_of_ne]
    · simp [swapOn, swapPair, Equiv.Perm.mul_apply, hj, hjs, Equiv.swap_apply_of_ne_of_ne]

private lemma sign_swapOn {n : ℕ} (s : Finset (Fin n)) :
    Equiv.Perm.sign (swapOn s) = (-1 : ℤˣ) ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [swapOn_empty]
  | @insert a s ha ih =>
    rw [swapOn_insert ha, map_mul, ih, Finset.card_insert_of_notMem ha, pow_succ']
    congr 1
    exact Equiv.Perm.sign_swap (by intro h; have := congrArg Prod.fst h; simp at this)

private lemma sign_swapComponents (n : ℕ) :
    Equiv.Perm.sign (swapComponents n) = (-1 : ℤˣ) ^ n := by
  have heq : swapComponents n = swapOn Finset.univ := by
    ext ⟨b, j⟩ <;> simp [swapComponents, swapOn]
  rw [heq, sign_swapOn, Finset.card_univ, Fintype.card_fin]

private lemma neg_one_pow_mul_self (n : ℕ) : (-1 : ℂ) ^ n = (-1 : ℂ) ^ (n * n) := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h1 : Even (k + k) := ⟨k, rfl⟩
    have h2 : Even ((k + k) * (k + k)) := h1.mul_right _
    rw [h1.neg_one_pow, h2.neg_one_pow]
  · have h1 : Odd (2 * k + 1) := ⟨k, rfl⟩
    have h2 : Odd ((2 * k + 1) * (2 * k + 1)) := h1.mul h1
    rw [h1.neg_one_pow, h2.neg_one_pow]

private noncomputable def detLineBasis (I : Type) [Fintype I] [LinearOrder I] :
    Module.Basis (Set.powersetCard I (Fintype.card I)) ℂ (DetLine I) :=
  (Pi.basisFun ℂ I).exteriorPower (Fintype.card I)

private def topElem (I : Type) [Fintype I] : Set.powersetCard I (Fintype.card I) :=
  ⟨Finset.univ, by simp [Set.powersetCard]⟩

private instance uniquePowersetCard (I : Type) [Fintype I] :
    Unique (Set.powersetCard I (Fintype.card I)) where
  default := topElem I
  uniq s := by
    apply Subtype.ext
    have h := s.property
    simp only [Set.powersetCard, Set.mem_ofPred_eq] at h
    exact Finset.eq_univ_of_card s.val h

private noncomputable def detLineEquiv (I : Type) [Fintype I] [LinearOrder I] :
    DetLine I ≃ₗ[ℂ] ℂ :=
  (detLineBasis I).repr.trans (Finsupp.uniqueLinearEquiv ℂ ℂ (topElem I))

private lemma detSwap_apply_eq (n : ℕ) :
    letI : LinearOrder (Fin 2 × Fin n) :=
      LinearOrder.lift' (finProdFinEquiv (m := 2) (n := n)) finProdFinEquiv.injective
    ∀ z : DetLine (Fin 2 × Fin n),
      detSwap n z = (-1 : ℂ) ^ (n * n) • z := by
  let _ : LinearOrder (Fin 2 × Fin n) :=
    LinearOrder.lift' (finProdFinEquiv (m := 2) (n := n)) finProdFinEquiv.injective
  let B := detLineBasis (Fin 2 × Fin n)
  let ω : DetLine (Fin 2 × Fin n) := B (topElem (Fin 2 × Fin n))
  have hω : detSwap n ω = (-1 : ℂ) ^ (n * n) • ω := by
    let k := Fintype.card (Fin 2 × Fin n)
    let f := Set.powersetCard.ofFinEmbEquiv.symm (topElem (Fin 2 × Fin n))
    let e : Fin k ≃ Fin 2 × Fin n :=
      Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, by simp⟩)
    have hω_eq : ω = exteriorPower.ιMulti ℂ k (fun j => Pi.basisFun ℂ (Fin 2 × Fin n) (e j)) := by
      change (Pi.basisFun ℂ (Fin 2 × Fin n)).exteriorPower k (topElem (Fin 2 × Fin n)) = _
      rw [exteriorPower.basis_apply]
      simp [exteriorPower.ιMulti_family, e, f, Function.comp_def]
    rw [hω_eq, detSwap, exteriorPower.map_apply_ιMulti]
    let σ : Equiv.Perm (Fin k) := e.trans ((swapComponents n).trans e.symm)
    have hcomp : (⇑(LinearMap.funLeft ℂ ℂ (swapComponents n)) ∘
        fun j => Pi.basisFun ℂ (Fin 2 × Fin n) (e j)) =
        (fun j => Pi.basisFun ℂ (Fin 2 × Fin n) (e (σ j))) := by
      funext j
      ext y
      have hinv : swapComponents n (swapComponents n y) = y := by
        obtain ⟨b, r⟩ := y; fin_cases b <;> rfl
      have hiff : swapComponents n y = e j ↔ y = swapComponents n (e j) :=
        ⟨fun h => by rw [← h, hinv], fun h => by rw [h]; obtain ⟨b, r⟩ := e j; fin_cases b <;> rfl⟩
      simp [Function.comp_apply, LinearMap.funLeft_apply, Pi.basisFun_apply, σ,
        Pi.single_apply, hiff]
    rw [hcomp]
    have hperm := (exteriorPower.ιMulti ℂ k (M := (Fin 2 × Fin n) → ℂ)).map_perm
      (fun j => Pi.basisFun ℂ (Fin 2 × Fin n) (e j)) σ
    change exteriorPower.ιMulti ℂ k ((fun j => Pi.basisFun ℂ (Fin 2 × Fin n) (e j)) ∘ ⇑σ) =
      (-1 : ℂ) ^ (n * n) • exteriorPower.ιMulti ℂ k (fun j => Pi.basisFun ℂ (Fin 2 × Fin n) (e j))
    rw [hperm]
    have hsign : Equiv.Perm.sign σ = (-1 : ℤˣ) ^ n := by
      have hconj : Equiv.Perm.sign σ = Equiv.Perm.sign (swapComponents n) := by
        change Equiv.Perm.sign (e.symm.permCongr (swapComponents n)) = _
        exact Equiv.Perm.sign_permCongr e.symm (swapComponents n)
      rw [hconj, sign_swapComponents]
    rw [hsign]
    have h1 : ∀ (u : ℤˣ) (v : DetLine (Fin 2 × Fin n)), u • v = ((u : ℤ) : ℂ) • v := by
      intro u v
      rcases Int.units_eq_one_or u with rfl | rfl
      · simp
      · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
          Units.neg_smul, one_smul]
        exact (neg_one_smul ℂ v).symm
    have hscalar : ((((-1 : ℤˣ) ^ n : ℤˣ) : ℤ) : ℂ) = (-1 : ℂ) ^ (n * n) := by
      rw [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_pow, Int.cast_neg,
        Int.cast_one, neg_one_pow_mul_self]
    rw [h1, hscalar]
  intro z
  have hz : z = B.repr z (topElem (Fin 2 × Fin n)) • ω := by
    have := B.sum_repr z
    rw [Fintype.sum_unique] at this
    simpa [ω, show (default : Set.powersetCard (Fin 2 × Fin n) (Fintype.card (Fin 2 × Fin n))) =
      topElem (Fin 2 × Fin n) from rfl] using this.symm
  rw [hz, map_smul, hω, smul_comm]

end Proof_mo_241807_c2

open Proof_mo_241807_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_241807_c2.main := by
  intro n
  let _ : LinearOrder (Fin 2 × Fin n) :=
    LinearOrder.lift' (finProdFinEquiv (m := 2) (n := n)) finProdFinEquiv.injective
  let φ₁ : DetLine (Fin n) ≃ₗ[ℂ] ℂ := detLineEquiv (Fin n)
  let φ₂ : DetLine (Fin 2 × Fin n) ≃ₗ[ℂ] ℂ := detLineEquiv (Fin 2 × Fin n)
  let μ : DetLine (Fin n) ⊗[ℂ] DetLine (Fin n) ≃ₗ[ℂ] DetLine (Fin 2 × Fin n) :=
    (TensorProduct.congr φ₁ φ₁).trans ((TensorProduct.lid ℂ ℂ).trans φ₂.symm)
  refine ⟨μ, fun x y => ?_⟩
  rw [detSwap_apply_eq n]
  congr 1
  simp [μ, mul_comm]
