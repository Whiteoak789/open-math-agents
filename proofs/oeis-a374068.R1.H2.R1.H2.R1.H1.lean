import OMAReductions.R_oeis_a374068_R1_H2_R1_H2_R1
import Mathlib

open Finset BigOperators

namespace OEISA374068H1

private def distNat {N : ℕ} (i j : Fin N) : ℕ :=
  Int.natAbs ((i : ℤ) - (j : ℤ))

private lemma distNat_comm {N : ℕ} (i j : Fin N) : distNat i j = distNat j i := by
  unfold distNat
  rw [← Int.natAbs_neg, neg_sub]

private lemma distNat_eq_zero_iff {N : ℕ} (i j : Fin N) : distNat i j = 0 ↔ i = j := by
  unfold distNat
  rw [Int.natAbs_eq_zero, sub_eq_zero, Int.ofNat_inj, Fin.ext_iff]

private lemma distNat_lt {N : ℕ} (i j : Fin N) : distNat i j < N := by
  unfold distNat
  have hi : i.val < N := i.isLt
  have hj : j.val < N := j.isLt
  omega

private def minor1 {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (r c : Fin N) : ℝ :=
  ∑ π ∈ univ.filter (fun π : Equiv.Perm (Fin N) => π c = r),
    ∏ j ∈ univ.erase c, A (π j) j

private def minor2 {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (r₁ r₂ c₁ c₂ : Fin N) : ℝ :=
  ∑ π ∈ univ.filter (fun π : Equiv.Perm (Fin N) => π c₁ = r₁ ∧ π c₂ = r₂),
    ∏ j ∈ (univ.erase c₁).erase c₂, A (π j) j

private lemma minor1_symm {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : ∀ i j, A i j = A j i) (r c : Fin N) :
    minor1 A r c = minor1 A c r := by
  unfold minor1
  refine Finset.sum_bij (fun π _ => π⁻¹) ?_ ?_ ?_ ?_
  · intro π hπ
    simp only [mem_filter, mem_univ, true_and] at hπ ⊢
    rw [← hπ]; exact Equiv.symm_apply_apply π c
  · intro π₁ _ π₂ _ h
    exact inv_injective h
  · intro π hπ
    simp only [mem_filter, mem_univ, true_and] at hπ
    refine ⟨π⁻¹, ?_, inv_inv π⟩
    simp only [mem_filter, mem_univ, true_and]
    rw [← hπ]; exact Equiv.symm_apply_apply π r
  · intro π hπ
    simp only [mem_filter, mem_univ, true_and] at hπ
    refine Finset.prod_bij (fun j _ => π j) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [mem_erase, mem_univ, and_true] at hj ⊢
      intro h
      exact hj (π.injective (h.trans hπ.symm))
    · intro j₁ _ j₂ _ h
      exact π.injective h
    · intro k hk
      simp only [mem_erase, mem_univ, and_true] at hk
      refine ⟨π⁻¹ k, ?_, Equiv.apply_symm_apply π k⟩
      simp only [mem_erase, mem_univ, and_true]
      intro h
      apply hk
      rw [← hπ, ← h]; exact (Equiv.apply_symm_apply π k).symm
    · intro j _
      change A (π j) j = A (π.symm (π j)) (π j); rw [Equiv.symm_apply_apply, hA]

private lemma minor1_expand_col {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (r c₁ c₂ : Fin N) (hc : c₁ ≠ c₂) :
    minor1 A r c₁ = ∑ r' ∈ univ.erase r, A r' c₂ * minor2 A r r' c₁ c₂ := by
  unfold minor1 minor2
  have hmaps : ∀ π ∈ univ.filter (fun π : Equiv.Perm (Fin N) => π c₁ = r),
      π c₂ ∈ univ.erase r := by
    intro π hπ
    simp only [mem_filter, mem_univ, true_and] at hπ
    simp only [mem_erase, mem_univ, and_true]
    intro h
    exact hc (π.injective (hπ.trans h.symm))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun r' _ => ?_
  rw [Finset.mul_sum]
  have hfilt :
      (univ.filter (fun π : Equiv.Perm (Fin N) => π c₁ = r)).filter (fun π => π c₂ = r') =
      univ.filter (fun π : Equiv.Perm (Fin N) => π c₁ = r ∧ π c₂ = r') := by
    ext π; simp [and_comm]
  rw [hfilt]
  refine Finset.sum_congr rfl fun π hπ => ?_
  simp only [mem_filter, mem_univ, true_and] at hπ
  have hmem : c₂ ∈ univ.erase c₁ := by simp [hc.symm]
  rw [← Finset.mul_prod_erase (univ.erase c₁) (fun j => A (π j) j) hmem, hπ.2]

private lemma minor1_expand_row {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : ∀ i j, A i j = A j i) (r₁ r₂ c : Fin N) (hr : r₁ ≠ r₂) :
    minor1 A r₁ c = ∑ c' ∈ univ.erase c, A r₂ c' * minor2 A r₁ r₂ c c' := by
  rw [minor1_symm hA r₁ c, minor1_expand_col A c r₁ r₂ hr]
  refine Finset.sum_congr rfl fun c' _ => ?_
  rw [hA c' r₂]
  congr 1
  unfold minor2
  refine Finset.sum_bij (fun π _ => π⁻¹) ?_ ?_ ?_ ?_
  · intro π hπ
    simp only [mem_filter, mem_univ, true_and] at hπ ⊢
    exact ⟨by rw [← hπ.1]; exact Equiv.symm_apply_apply π _, by rw [← hπ.2]; exact Equiv.symm_apply_apply π _⟩
  · intro π₁ _ π₂ _ h
    exact inv_injective h
  · intro π hπ
    simp only [mem_filter, mem_univ, true_and] at hπ
    refine ⟨π⁻¹, ?_, inv_inv π⟩
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨by rw [← hπ.1]; exact Equiv.symm_apply_apply π _, by rw [← hπ.2]; exact Equiv.symm_apply_apply π _⟩
  · intro π hπ
    simp only [mem_filter, mem_univ, true_and] at hπ
    refine Finset.prod_bij (fun j _ => π j) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [mem_erase, mem_univ, and_true] at hj ⊢
      refine ⟨?_, ?_⟩
      · intro h; exact hj.1 (π.injective (h.trans hπ.2.symm))
      · intro h; exact hj.2 (π.injective (h.trans hπ.1.symm))
    · intro j₁ _ j₂ _ h
      exact π.injective h
    · intro k hk
      simp only [mem_erase, mem_univ, and_true] at hk
      refine ⟨π⁻¹ k, ?_, Equiv.apply_symm_apply π k⟩
      simp only [mem_erase, mem_univ, and_true]
      refine ⟨?_, ?_⟩
      · intro h; apply hk.1; rw [← hπ.2, ← h]; exact (Equiv.apply_symm_apply π k).symm
      · intro h; apply hk.2; rw [← hπ.1, ← h]; exact (Equiv.apply_symm_apply π k).symm
    · intro j _
      change A (π j) j = A (π.symm (π j)) (π j); rw [Equiv.symm_apply_apply, hA]

private lemma card_distNat_eq_le_two {N : ℕ} (c : Fin N) (k : ℕ) :
    (univ.filter (fun u : Fin N => distNat c u = k)).card ≤ 2 := by
  have hsub : univ.filter (fun u : Fin N => distNat c u = k) ⊆
      ({⟨(c.val + k) % N, Nat.mod_lt _ (Fin.pos c)⟩,
        ⟨(c.val + N - k % N) % N, Nat.mod_lt _ (Fin.pos c)⟩} : Finset (Fin N)) := by
    intro u hu
    rw [Finset.mem_filter] at hu
    have h1 : Int.natAbs ((c.val : ℤ) - (u.val : ℤ)) = k := hu.2
    simp only [mem_insert, mem_singleton]
    have hc := c.isLt
    have hu' := u.isLt
    have hcases : u.val = c.val + k ∨ c.val = u.val + k := by omega
    rcases hcases with h | h
    · left
      ext
      dsimp only
      rw [← h]
      exact (Nat.mod_eq_of_lt hu').symm
    · right
      ext
      dsimp only
      have hk : k < N := by omega
      have hkm : k % N = k := Nat.mod_eq_of_lt hk
      rw [hkm]
      have h1 : c.val + N - k = N + u.val := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt hu']
  exact (Finset.card_le_card hsub).trans (Finset.card_le_two)

private lemma surgery_bound {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} {M P : ℝ} {q t : ℕ}
    (hA0 : ∀ i j, 0 ≤ A i j)
    (hAM : ∀ i j, A i j ≤ M)
    (hP0 : 0 ≤ P)
    (hbad : ∀ c : Fin N, (univ.filter (fun u : Fin N => A c u < P)).card ≤ 2 * t + 3)
    (hbadT : ∀ c : Fin N, (univ.filter (fun u : Fin N => A u c < P)).card ≤ 2 * t + 3)
    (hN : q + 4 * t + 8 ≤ N)
    (r₁ r₂ c₁ c₂ : Fin N) (hr : r₁ ≠ r₂) (hc : c₁ ≠ c₂) :
    (q : ℝ) * (P * P) * minor2 A r₁ r₂ c₁ c₂ ≤ M * minor1 A r₁ c₁ := by
  let S2 := univ.filter (fun π : Equiv.Perm (Fin N) => π c₁ = r₁ ∧ π c₂ = r₂)
  let S1 := univ.filter (fun π : Equiv.Perm (Fin N) => π c₁ = r₁)
  let good (π : Equiv.Perm (Fin N)) : Finset (Fin N) :=
    ((univ.erase c₁).erase c₂).filter (fun u => P ≤ A r₂ u ∧ P ≤ A (π u) c₂)
  have hgood_card : ∀ π ∈ S2, q ≤ (good π).card := by
    intro π _
    let B1 := univ.filter (fun u : Fin N => A r₂ u < P)
    let B2 := univ.filter (fun u : Fin N => A (π u) c₂ < P)
    have hB1 : B1.card ≤ 2 * t + 3 := hbad r₂
    have hB2 : B2.card ≤ 2 * t + 3 := by
      have hcard : B2.card = (univ.filter (fun v : Fin N => A v c₂ < P)).card := by
        refine Finset.card_bij (fun u _ => π u) ?_ ?_ ?_
        · intro u hu; simp only [B2, mem_filter, mem_univ, true_and] at hu ⊢; exact hu
        · intro u₁ _ u₂ _ h; exact π.injective h
        · intro v hv
          refine ⟨π⁻¹ v, ?_, Equiv.apply_symm_apply π v⟩
          simp only [B2, mem_filter, mem_univ, true_and] at hv ⊢
          change A (π (π.symm v)) c₂ < P; rwa [Equiv.apply_symm_apply]
      rw [hcard]
      exact hbadT c₂
    have hsub : ((univ.erase c₁).erase c₂) ⊆ good π ∪ (B1 ∪ B2) := by
      intro u hu
      simp only [mem_union, good, B1, B2, mem_filter, mem_univ, true_and]
      by_cases h1 : P ≤ A r₂ u
      · by_cases h2 : P ≤ A (π u) c₂
        · exact Or.inl ⟨hu, h1, h2⟩
        · exact Or.inr (Or.inr (lt_of_not_ge h2))
      · exact Or.inr (Or.inl (lt_of_not_ge h1))
    have hcard_base : ((univ.erase c₁).erase c₂).card = N - 2 := by
      rw [Finset.card_erase_of_mem (by simp [hc.symm]), Finset.card_erase_of_mem (mem_univ c₁),
        Finset.card_univ, Fintype.card_fin]
      omega
    have hle := Finset.card_le_card hsub
    have hunion := Finset.card_union_le (good π) (B1 ∪ B2)
    have hunion2 := Finset.card_union_le B1 B2
    omega
  -- Sum over pairs (π, u) with π ∈ S2 and u ∈ good π
  have hstep1 : (q : ℝ) * (P * P) * minor2 A r₁ r₂ c₁ c₂ ≤
      ∑ x ∈ S2.sigma good, M * ∏ j ∈ univ.erase c₁, A ((x.1 * Equiv.swap x.2 c₂) j) j := by
    unfold minor2
    rw [Finset.mul_sum, Finset.sum_sigma]
    refine Finset.sum_le_sum fun π hπ => ?_
    have hprod0 : 0 ≤ ∏ j ∈ (univ.erase c₁).erase c₂, A (π j) j :=
      Finset.prod_nonneg fun j _ => hA0 _ _
    have hqle : (q : ℝ) ≤ ((good π).card : ℝ) := Nat.cast_le.mpr (hgood_card π hπ)
    calc (q : ℝ) * (P * P) * ∏ j ∈ (univ.erase c₁).erase c₂, A (π j) j
        ≤ ((good π).card : ℝ) * (P * P * ∏ j ∈ (univ.erase c₁).erase c₂, A (π j) j) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right hqle (mul_nonneg (mul_nonneg hP0 hP0) hprod0)
      _ = ∑ _u ∈ good π, (P * P * ∏ j ∈ (univ.erase c₁).erase c₂, A (π j) j) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ u ∈ good π, M * ∏ j ∈ univ.erase c₁, A ((π * Equiv.swap u c₂) j) j := by
          refine Finset.sum_le_sum fun u hu => ?_
          simp only [good, mem_filter, mem_erase, mem_univ, and_true] at hu
          obtain ⟨⟨hu2, hu1⟩, hP1, hP2⟩ := hu
          simp only [S2, mem_filter, mem_univ, true_and] at hπ
          -- Compare products
          have hmem_c2 : c₂ ∈ univ.erase c₁ := by simp [hc.symm]
          have hmem_u : u ∈ (univ.erase c₁).erase c₂ := by simp [hu2, hu1]
          let π' := π * Equiv.swap u c₂
          have hprod_eq :
              ∏ j ∈ univ.erase c₁, A (π' j) j =
              A (π u) c₂ * (A r₂ u * ∏ j ∈ ((univ.erase c₁).erase c₂).erase u, A (π j) j) := by
            rw [← Finset.mul_prod_erase (univ.erase c₁) (fun j => A (π' j) j) hmem_c2]
            rw [← Finset.mul_prod_erase ((univ.erase c₁).erase c₂) (fun j => A (π' j) j) hmem_u]
            have h1 : π' c₂ = π u := by simp [π', Equiv.Perm.mul_apply, Equiv.swap_apply_right]
            have h2 : π' u = r₂ := by simp [π', Equiv.Perm.mul_apply, Equiv.swap_apply_left, hπ.2]
            rw [h1, h2]
            congr 2
            refine Finset.prod_congr rfl fun j hj => ?_
            simp only [mem_erase] at hj
            have hsw : Equiv.swap u c₂ j = j := Equiv.swap_apply_of_ne_of_ne hj.1 hj.2.1
            simp [π', Equiv.Perm.mul_apply, hsw]
          have hprod_old :
              ∏ j ∈ (univ.erase c₁).erase c₂, A (π j) j =
              A (π u) u * ∏ j ∈ ((univ.erase c₁).erase c₂).erase u, A (π j) j := by
            rw [← Finset.mul_prod_erase ((univ.erase c₁).erase c₂) (fun j => A (π j) j) hmem_u]
          rw [hprod_eq, hprod_old]
          have hrest0 : 0 ≤ ∏ j ∈ ((univ.erase c₁).erase c₂).erase u, A (π j) j :=
            Finset.prod_nonneg fun j _ => hA0 _ _
          have h1 : P * P ≤ A (π u) c₂ * A r₂ u :=
            mul_le_mul hP2 hP1 hP0 (hA0 _ _)
          have h2 : A (π u) u ≤ M := hAM _ _
          have h3 : P * P * A (π u) u ≤ M * (A (π u) c₂ * A r₂ u) := by
            calc P * P * A (π u) u
                ≤ (A (π u) c₂ * A r₂ u) * A (π u) u := mul_le_mul_of_nonneg_right h1 (hA0 _ _)
              _ ≤ (A (π u) c₂ * A r₂ u) * M :=
                  mul_le_mul_of_nonneg_left h2 (mul_nonneg (hA0 _ _) (hA0 _ _))
              _ = M * (A (π u) c₂ * A r₂ u) := mul_comm _ _
          calc P * P * (A (π u) u * ∏ j ∈ ((univ.erase c₁).erase c₂).erase u, A (π j) j)
              = (P * P * A (π u) u) * ∏ j ∈ ((univ.erase c₁).erase c₂).erase u, A (π j) j := by ring
            _ ≤ (M * (A (π u) c₂ * A r₂ u)) * ∏ j ∈ ((univ.erase c₁).erase c₂).erase u, A (π j) j :=
                mul_le_mul_of_nonneg_right h3 hrest0
            _ = M * (A (π u) c₂ * (A r₂ u * ∏ j ∈ ((univ.erase c₁).erase c₂).erase u, A (π j) j)) := by ring
  -- Inject S2.sigma good into S1 via (π, u) ↦ π * swap u c₂

  have hM0 : 0 ≤ M := (hA0 r₁ c₁).trans (hAM r₁ c₁)
  have hstep2 :
      ∑ x ∈ S2.sigma good, M * ∏ j ∈ univ.erase c₁, A ((x.1 * Equiv.swap x.2 c₂) j) j ≤
      M * minor1 A r₁ c₁ := by
    unfold minor1
    rw [Finset.mul_sum]
    let f : (Σ _ : Equiv.Perm (Fin N), Fin N) → Equiv.Perm (Fin N) :=
      fun x => x.1 * Equiv.swap x.2 c₂
    have hinj : Set.InjOn f (S2.sigma good) := by
      intro x hx y hy hxy
      simp only [mem_coe, mem_sigma, S2, good, mem_filter, mem_erase, mem_univ, true_and, and_true] at hx hy
      have hx2 : f x x.2 = r₂ := by
        simp [f, Equiv.Perm.mul_apply, Equiv.swap_apply_left, hx.1.2]
      have hy2 : f y y.2 = r₂ := by
        simp [f, Equiv.Perm.mul_apply, Equiv.swap_apply_left, hy.1.2]
      have hu : x.2 = y.2 := (f y).injective (by rw [hy2, ← hx2, ← hxy])
      have hπ : x.1 = y.1 := by
        have := congrArg (fun τ => τ * Equiv.swap x.2 c₂) hxy
        simp only [f, mul_assoc, Equiv.swap_mul_self, mul_one, hu] at this
        simpa [hu] using this
      exact Sigma.ext hπ (heq_of_eq hu)
    have hsub : (S2.sigma good).image f ⊆ S1 := by
      intro τ hτ
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hτ
      simp only [mem_sigma, S2, good, mem_filter, mem_erase, mem_univ, true_and, and_true] at hx
      simp only [S1, mem_filter, mem_univ, true_and]
      have hsw : Equiv.swap x.2 c₂ c₁ = c₁ :=
        Equiv.swap_apply_of_ne_of_ne hx.2.1.2.symm hc
      simp [f, Equiv.Perm.mul_apply, hsw, hx.1.1]
    rw [← Finset.sum_image (f := fun τ => M * ∏ j ∈ univ.erase c₁, A (τ j) j)
      (g := f) (fun x hx y hy h => hinj hx hy h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun τ _ _ =>
      mul_nonneg hM0 (Finset.prod_nonneg fun j _ => hA0 _ _)
  exact hstep1.trans hstep2

private lemma minor1_pos {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hN : 5 ≤ N) (hA0 : ∀ i j, 0 ≤ A i j) (hApos : ∀ i j, i ≠ j → 0 < A i j)
    (r c : Fin N) : 0 < minor1 A r c := by
  haveI : NeZero N := ⟨by omega⟩
  -- Construct a permutation π with π c = r and ∀ j ≠ c, π j ≠ j
  have hex : ∃ π : Equiv.Perm (Fin N), π c = r ∧ ∀ j ≠ c, π j ≠ j := by
    let shift1 : Equiv.Perm (Fin N) := Equiv.addRight (1 : Fin N)
    let shift2 : Equiv.Perm (Fin N) := Equiv.addRight (2 : Fin N)
    have h1ne : (1 : Fin N) ≠ 0 := by
      intro h; have := congrArg Fin.val h
      rw [show (1 : Fin N).val = 1 % N by rfl, Nat.mod_eq_of_lt (by omega)] at this
      simp at this
    have h2ne : (2 : Fin N) ≠ 0 := by
      intro h; have := congrArg Fin.val h
      rw [show (2 : Fin N).val = 2 % N by rfl, Nat.mod_eq_of_lt (by omega)] at this
      simp at this
    by_cases hrc : r = c + 2
    · refine ⟨shift2, ?_, ?_⟩
      · simp [shift2, hrc]
      · intro j _ hj
        simp only [shift2, Equiv.coe_addRight] at hj
        exact h2ne (add_left_cancel (hj.trans (add_zero j).symm))
    · refine ⟨Equiv.swap (c + 1) r * shift1, ?_, ?_⟩
      · simp [shift1, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
      · intro j hjc hj
        simp only [shift1, Equiv.Perm.mul_apply, Equiv.coe_addRight] at hj
        by_cases h1 : j + 1 = c + 1
        · exact hjc (add_right_cancel h1)
        · by_cases h2 : j + 1 = r
          · rw [h2, Equiv.swap_apply_right] at hj
            apply hrc
            have h11 : (1 : Fin N) + 1 = 2 := by
              ext
              rw [Fin.val_add]
              have h1v : (1 : Fin N).val = 1 := by
                change 1 % N = 1; exact Nat.mod_eq_of_lt (by omega)
              have h2v : (2 : Fin N).val = 2 := by
                change 2 % N = 2; exact Nat.mod_eq_of_lt (by omega)
              rw [h1v, h2v, Nat.mod_eq_of_lt (by omega)]
            rw [← h2, ← hj, add_assoc, h11]
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2] at hj
            exact h1ne (add_left_cancel (hj.trans (add_zero j).symm))
  obtain ⟨π, hπc, hπne⟩ := hex
  unfold minor1
  have hmem : π ∈ univ.filter (fun τ : Equiv.Perm (Fin N) => τ c = r) := by simp [hπc]
  have hpos : 0 < ∏ j ∈ univ.erase c, A (π j) j :=
    Finset.prod_pos fun j hj => hApos _ _ (hπne j (mem_erase.mp hj).1)
  exact lt_of_lt_of_le hpos (Finset.single_le_sum (f := fun τ => ∏ j ∈ univ.erase c, A (τ j) j)
    (fun τ _ => Finset.prod_nonneg fun j _ => hA0 _ _) hmem)


private lemma hasDerivAt_permanent {N : ℕ} (W : ℝ → Matrix (Fin N) (Fin N) ℝ)
    (dW : Matrix (Fin N) (Fin N) ℝ) (s : ℝ)
    (hd : ∀ i j, HasDerivAt (fun x => W x i j) (dW i j) s) :
    HasDerivAt (fun x => (W x).permanent)
      (∑ r : Fin N, ∑ c : Fin N, dW r c * minor1 (W s) r c) s := by
  have h1 : HasDerivAt (fun x : ℝ => ∑ π : Equiv.Perm (Fin N), ∏ j : Fin N, W x (π j) j)
      (∑ π : Equiv.Perm (Fin N), ∑ j : Fin N,
        (∏ k ∈ univ.erase j, W s (π k) k) * dW (π j) j) s := by
    refine HasDerivAt.fun_sum (u := (univ : Finset (Equiv.Perm (Fin N)))) fun π _ => ?_
    have hp := HasDerivAt.fun_finsetProd (u := (univ : Finset (Fin N)))
      (f := fun j (x : ℝ) => W x (π j) j) (f' := fun j => dW (π j) j) (x := s)
      (fun j _ => hd (π j) j)
    exact hp
  have heq : (∑ π : Equiv.Perm (Fin N), ∑ j : Fin N,
      (∏ k ∈ univ.erase j, W s (π k) k) * dW (π j) j) =
      ∑ r : Fin N, ∑ c : Fin N, dW r c * minor1 (W s) r c := by
    rw [Finset.sum_comm]
    rw [Finset.sum_comm (s := (univ : Finset (Fin N))) (t := (univ : Finset (Fin N)))]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_fiberwise (s := (univ : Finset (Equiv.Perm (Fin N)))) (g := fun π => π c)]
    refine Finset.sum_congr rfl fun r _ => ?_
    unfold minor1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun π hπ => ?_
    simp only [mem_filter, mem_univ, true_and] at hπ
    rw [hπ, mul_comm]
  simpa [Matrix.permanent, heq] using h1

private lemma sum_max_sub_le_diff {N : ℕ} (n d L : ℕ) (σ : Equiv.Perm (Fin n))
    (a b : Fin n) (hab : a.val + 1 = b.val) (hd : d = b.val) (hL : L = n - b.val)
    (hN : N = n + 1) (s : ℝ) (hs0 : 0 ≤ s)
    (hsy : s ≤ (Nat.nth Nat.Prime (σ a).val : ℝ) - (Nat.nth Nat.Prime (σ b).val : ℝ))
    (w : ℕ → ℝ)
    (hw_d : w d = (Nat.nth Nat.Prime (σ b).val : ℝ) + s)
    (hw_d1 : w (d + 1) = (Nat.nth Nat.Prime (σ a).val : ℝ) - s)
    (hw_other : ∀ k : ℕ, (hk1 : 1 ≤ k) → (hkn : k ≤ n) → k ≠ d → k ≠ d + 1 →
      w k = (Nat.nth Nat.Prime (σ ⟨k - 1, by omega⟩).val : ℝ))
    (hw0 : ∀ k, 0 ≤ w k)
    (hwM : ∀ k, w k ≤ (Nat.nth Nat.Prime (n - 1) : ℝ))
    (W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hW : ∀ i j, W i j = if i = j then 0 else w (distNat i j)) :
    let p : ℕ → ℕ := Nat.nth Nat.Prime
    let M : ℕ := p (n - 1)
    let drops := univ.filter (fun k : Fin n => ∃ j : Fin n, k.val + 1 = j.val ∧ σ j < σ k)
    let V := ∑ k ∈ drops.erase a,
      if h : k.val + 1 < n then p (σ k).val - p (σ ⟨k.val + 1, h⟩).val else 0
    (∀ i : Fin L,
      ∑ r : Fin (n + 1), max (W r ⟨i.val + d, by omega⟩ - W r ⟨i.val + d + 1, by omega⟩) 0 ≤
        (((L + 4) * M + V : ℕ) : ℝ)) ∧
    (∀ i : Fin L,
      ∑ j : Fin (n + 1), max (W ⟨i.val + 1, by omega⟩ j - W ⟨i.val, by omega⟩ j) 0 ≤
        (((L + 4) * M + V : ℕ) : ℝ)) := by
  intro p M drops V
  have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hpmono : StrictMono p := Nat.nth_strictMono Nat.infinite_setOf_prime
  -- Common helper: bound sum over k ∈ S ⊆ Icc 1 (n - 1) of max (w k - w (k + 1)) 0 ≤ 3 * M + V
  have hcore : ∀ S : Finset ℕ, (∀ k ∈ S, 1 ≤ k ∧ k + 1 ≤ n) →
      ∑ k ∈ S, max (w k - w (k + 1)) 0 ≤ 3 * (M : ℝ) + (V : ℝ) := by
    intro S hS
    let Sbad := S.filter (fun k => k = d - 1 ∨ k = d ∨ k = d + 1)
    let Sgood := S.filter (fun k => ¬ (k = d - 1 ∨ k = d ∨ k = d + 1))
    have hsplit : ∑ k ∈ S, max (w k - w (k + 1)) 0 =
        (∑ k ∈ Sbad, max (w k - w (k + 1)) 0) + ∑ k ∈ Sgood, max (w k - w (k + 1)) 0 := by
      rw [← Finset.sum_filter_add_sum_filter_not S (fun k => k = d - 1 ∨ k = d ∨ k = d + 1)]
    rw [hsplit]
    have hbad_card : Sbad.card ≤ 3 := by
      have hsub : Sbad ⊆ ({d - 1, d, d + 1} : Finset ℕ) := by
        intro k hk; simp only [Sbad, mem_filter] at hk; simp [hk.2]
      exact (Finset.card_le_card hsub).trans (by
        calc ({d - 1, d, d + 1} : Finset ℕ).card ≤ ({d, d + 1} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
          _ ≤ 2 + 1 := Nat.add_le_add_right Finset.card_le_two 1
          _ = 3 := rfl)
    have hbad_le : ∑ k ∈ Sbad, max (w k - w (k + 1)) 0 ≤ 3 * (M : ℝ) := by
      calc ∑ k ∈ Sbad, max (w k - w (k + 1)) 0
          ≤ ∑ _k ∈ Sbad, (M : ℝ) := by
            refine Finset.sum_le_sum fun k _ => max_le ?_ hM0
            linarith [hwM k, hw0 (k + 1)]
        _ = (Sbad.card : ℝ) * (M : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 3 * (M : ℝ) := mul_le_mul_of_nonneg_right (by exact_mod_cast hbad_card) hM0
    have hgood_le : ∑ k ∈ Sgood, max (w k - w (k + 1)) 0 ≤ (V : ℝ) := by
      -- Only k with σ ⟨k, _⟩ < σ ⟨k - 1, _⟩ contribute, and they inject into drops.erase a
      let Spos := Sgood.filter (fun k => ∃ h : k < n, σ ⟨k, h⟩ < σ ⟨k - 1, by omega⟩)
      have hzero : ∀ k ∈ Sgood, k ∉ Spos → max (w k - w (k + 1)) 0 = 0 := by
        intro k hk hkn
        simp only [Sgood, mem_filter] at hk
        obtain ⟨hk1, hkn'⟩ := hS k hk.1
        have h1 : w k = (p (σ ⟨k - 1, by omega⟩).val : ℝ) := hw_other k hk1 (by omega) (by omega) (by omega)
        have h2 : w (k + 1) = (p (σ ⟨k, by omega⟩).val : ℝ) := hw_other (k + 1) (by omega) hkn' (by omega) (by omega)
        have hkn2 : ¬ ∃ h : k < n, σ ⟨k, h⟩ < σ ⟨k - 1, by omega⟩ :=
          fun h => hkn (mem_filter.mpr ⟨mem_filter.mpr hk, h⟩)
        push_neg at hkn2
        have hle : σ ⟨k - 1, by omega⟩ ≤ σ ⟨k, by omega⟩ := hkn2 (by omega)
        have hple : (p (σ ⟨k - 1, by omega⟩).val : ℝ) ≤ (p (σ ⟨k, by omega⟩).val : ℝ) :=
          Nat.cast_le.mpr (hpmono.monotone hle)
        rw [h1, h2]
        exact max_eq_right (by linarith)
      rw [← Finset.sum_subset (Finset.filter_subset _ Sgood) hzero]
      -- Now map k ∈ Spos to ⟨k - 1, _⟩ ∈ drops.erase a
      let g : ℕ → Fin n := fun k => if h : k - 1 < n then ⟨k - 1, h⟩ else a
      have hinj : Set.InjOn g Spos := by
        intro k₁ hk₁ k₂ hk₂ heq
        simp only [Finset.mem_coe, Spos, Sgood, mem_filter] at hk₁ hk₂
        have h1 := hS k₁ hk₁.1.1
        have h2 := hS k₂ hk₂.1.1
        have h1' : k₁ - 1 < n := by omega
        have h2' : k₂ - 1 < n := by omega
        simp only [g, dif_pos h1', dif_pos h2', Fin.mk.injEq] at heq
        omega
      have hmaps : Spos.image g ⊆ drops.erase a := by
        intro x hx
        obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
        simp only [Spos, Sgood, mem_filter] at hk
        obtain ⟨hk1, hkn'⟩ := hS k hk.1.1
        have hkn1 : k - 1 < n := by omega
        simp only [g, dif_pos hkn1, mem_erase, drops, mem_filter, mem_univ, true_and]
        refine ⟨?_, ⟨⟨k, by omega⟩, by simp; omega, hk.2.choose_spec⟩⟩
        intro heq
        have : k - 1 = a.val := congrArg Fin.val heq
        omega
      have hterm : ∀ k ∈ Spos, max (w k - w (k + 1)) 0 =
          ((if h : (g k).val + 1 < n then p (σ (g k)).val - p (σ ⟨(g k).val + 1, h⟩).val else 0 : ℕ) : ℝ) := by
        intro k hk
        simp only [Spos, Sgood, mem_filter] at hk
        obtain ⟨hk1, hkn'⟩ := hS k hk.1.1
        have hkn1 : k - 1 < n := by omega
        have h1 : w k = (p (σ ⟨k - 1, hkn1⟩).val : ℝ) := hw_other k hk1 (by omega) (by omega) (by omega)
        have h2 : w (k + 1) = (p (σ ⟨k, by omega⟩).val : ℝ) := hw_other (k + 1) (by omega) hkn' (by omega) (by omega)
        have hlt : σ ⟨k, by omega⟩ < σ ⟨k - 1, hkn1⟩ := hk.2.choose_spec
        have hplt : p (σ ⟨k, by omega⟩).val < p (σ ⟨k - 1, hkn1⟩).val := hpmono hlt
        have hg : g k = ⟨k - 1, hkn1⟩ := dif_pos hkn1
        rw [hg]
        have hkn2 : (⟨k - 1, hkn1⟩ : Fin n).val + 1 < n := by simp; omega
        rw [dif_pos hkn2, h1, h2]
        have hfin : (⟨(⟨k - 1, hkn1⟩ : Fin n).val + 1, hkn2⟩ : Fin n) = ⟨k, by omega⟩ := by
          ext; simp; omega
        rw [hfin, Nat.cast_sub (le_of_lt hplt)]
        have hpltR : (p (σ ⟨k, by omega⟩).val : ℝ) < (p (σ ⟨k - 1, hkn1⟩).val : ℝ) := Nat.cast_lt.mpr hplt
        exact max_eq_left (by linarith)
      calc ∑ k ∈ Spos, max (w k - w (k + 1)) 0
          = ∑ k ∈ Spos, ((if h : (g k).val + 1 < n then p (σ (g k)).val - p (σ ⟨(g k).val + 1, h⟩).val else 0 : ℕ) : ℝ) :=
            Finset.sum_congr rfl hterm
        _ = ∑ x ∈ Spos.image g, ((if h : x.val + 1 < n then p (σ x).val - p (σ ⟨x.val + 1, h⟩).val else 0 : ℕ) : ℝ) := by
            rw [Finset.sum_image (fun x hx y hy h => hinj hx hy h)]
        _ ≤ ∑ x ∈ drops.erase a, ((if h : x.val + 1 < n then p (σ x).val - p (σ ⟨x.val + 1, h⟩).val else 0 : ℕ) : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hmaps (fun _ _ _ => Nat.cast_nonneg _)
        _ = (V : ℝ) := by simp [V]
    linarith
  constructor
  · intro i
    let c : Fin (n + 1) := ⟨i.val + d, by omega⟩
    let c1 : Fin (n + 1) := ⟨i.val + d + 1, by omega⟩
    have hc_val : c.val = i.val + d := rfl
    have hc1_val : c1.val = i.val + d + 1 := rfl
    let Rhi := univ.filter (fun r : Fin (n + 1) => c.val < r.val)
    let Rlo := univ.filter (fun r : Fin (n + 1) => r.val < c.val)
    have hsum_split : ∑ r : Fin (n + 1), max (W r c - W r c1) 0 =
        (∑ r ∈ Rhi, max (W r c - W r c1) 0) + (∑ r ∈ Rlo, max (W r c - W r c1) 0) := by
      have h1 := (Finset.sum_filter_add_sum_filter_not (univ : Finset (Fin (n + 1))) (fun r => c.val < r.val)
        (fun r => max (W r c - W r c1) 0)).symm
      rw [h1]
      congr 1
      have h2 := (Finset.sum_filter_add_sum_filter_not (univ.filter (fun r : Fin (n + 1) => ¬ c.val < r.val))
        (fun r => r.val < c.val) (fun r => max (W r c - W r c1) 0)).symm
      have hf1 : (univ.filter (fun r : Fin (n + 1) => ¬ c.val < r.val)).filter (fun r => r.val < c.val) = Rlo := by
        ext r; simp [Rlo]; omega
      have hf2 : (univ.filter (fun r : Fin (n + 1) => ¬ c.val < r.val)).filter (fun r => ¬ r.val < c.val) = {c} := by
        ext r; simp [Fin.ext_iff]; omega
      rw [h2, hf1, hf2, Finset.sum_singleton]
      have hcc : W c c = 0 := by simp [hW]
      have hcc1 : 0 ≤ W c c1 := by
        rw [hW]; split_ifs; exact le_rfl; exact hw0 _
      have hz : max (W c c - W c c1) 0 = 0 := max_eq_right (by linarith)
      rw [hz, add_zero]
    rw [hsum_split]
    have hRhi_card : Rhi.card ≤ L := by
      have hsub : Rhi.image Fin.val ⊆ Finset.Ico (c.val + 1) (n + 1) := by
        intro x hx; obtain ⟨r, hr, rfl⟩ := mem_image.mp hx
        simp only [Rhi, mem_filter, mem_univ, true_and] at hr
        simp only [mem_Ico]; exact ⟨by omega, r.isLt⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ Fin.val_injective, Nat.card_Ico] at hcard
      omega
    have hRhi_le : ∑ r ∈ Rhi, max (W r c - W r c1) 0 ≤ (L : ℝ) * (M : ℝ) := by
      calc ∑ r ∈ Rhi, max (W r c - W r c1) 0
          ≤ ∑ _r ∈ Rhi, (M : ℝ) := by
            refine Finset.sum_le_sum fun r _ => max_le ?_ hM0
            have h1 : W r c ≤ (M : ℝ) := by rw [hW]; split_ifs; exact hM0; exact hwM _
            have h2 : 0 ≤ W r c1 := by rw [hW]; split_ifs; exact le_rfl; exact hw0 _
            linarith
        _ = (Rhi.card : ℝ) * (M : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (L : ℝ) * (M : ℝ) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hRhi_card) hM0
    have hRlo_le : ∑ r ∈ Rlo, max (W r c - W r c1) 0 ≤ 3 * (M : ℝ) + (V : ℝ) := by
      let f : Fin (n + 1) → ℕ := fun r => c.val - r.val
      have hinj : Set.InjOn f Rlo := by
        intro r₁ hr₁ r₂ hr₂ heq
        simp only [Finset.mem_coe, Rlo, mem_filter, mem_univ, true_and] at hr₁ hr₂
        ext; simp only [f] at heq; omega
      have hterm : ∀ r ∈ Rlo, max (W r c - W r c1) 0 = max (w (f r) - w (f r + 1)) 0 := by
        intro r hr
        simp only [Rlo, mem_filter, mem_univ, true_and] at hr
        have hrc : r ≠ c := fun h => by subst h; omega
        have hrc1 : r ≠ c1 := fun h => by have := congrArg Fin.val h; simp [c, c1] at this; omega
        have hd1 : distNat r c = f r := by unfold distNat f; omega
        have hd2 : distNat r c1 = f r + 1 := by unfold distNat f; simp only [c, c1]; omega
        rw [hW r c, if_neg hrc, hW r c1, if_neg hrc1, hd1, hd2]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_image (f := fun k => max (w k - w (k + 1)) 0)
        (g := f) (fun x hx y hy h => hinj hx hy h)]
      apply hcore
      intro k hk
      obtain ⟨r, hr, rfl⟩ := mem_image.mp hk
      simp only [Rlo, mem_filter, mem_univ, true_and] at hr
      simp only [f, c]; omega
    push_cast
    linarith
  · intro i
    let r0 : Fin (n + 1) := ⟨i.val, by omega⟩
    let r1 : Fin (n + 1) := ⟨i.val + 1, by omega⟩
    have hr0_val : r0.val = i.val := rfl
    have hr1_val : r1.val = i.val + 1 := rfl
    let Jlo := univ.filter (fun j : Fin (n + 1) => j.val ≤ i.val)
    let Jhi := univ.filter (fun j : Fin (n + 1) => i.val + 1 < j.val)
    have hsum_split : ∑ j : Fin (n + 1), max (W r1 j - W r0 j) 0 =
        (∑ j ∈ Jlo, max (W r1 j - W r0 j) 0) + (∑ j ∈ Jhi, max (W r1 j - W r0 j) 0) := by
      have h1 := (Finset.sum_filter_add_sum_filter_not (univ : Finset (Fin (n + 1))) (fun j => j.val ≤ i.val)
        (fun j => max (W r1 j - W r0 j) 0)).symm
      rw [h1]
      congr 1
      have h2 := (Finset.sum_filter_add_sum_filter_not (univ.filter (fun j : Fin (n + 1) => ¬ j.val ≤ i.val))
        (fun j => i.val + 1 < j.val) (fun j => max (W r1 j - W r0 j) 0)).symm
      have hf1 : (univ.filter (fun j : Fin (n + 1) => ¬ j.val ≤ i.val)).filter (fun j => i.val + 1 < j.val) = Jhi := by
        ext j; simp [Jhi]; omega
      have hf2 : (univ.filter (fun j : Fin (n + 1) => ¬ j.val ≤ i.val)).filter (fun j => ¬ i.val + 1 < j.val) = {r1} := by
        ext j; simp [r1, Fin.ext_iff]; omega
      rw [h2, hf1, hf2, Finset.sum_singleton]
      have hrr : W r1 r1 = 0 := by simp [hW]
      have hr01 : 0 ≤ W r0 r1 := by rw [hW]; split_ifs; exact le_rfl; exact hw0 _
      have hz : max (W r1 r1 - W r0 r1) 0 = 0 := max_eq_right (by linarith)
      rw [hz, add_zero]
    rw [hsum_split]
    have hJlo_card : Jlo.card ≤ L := by
      have hsub : Jlo.image Fin.val ⊆ Finset.range (i.val + 1) := by
        intro x hx; obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
        simp only [Jlo, mem_filter, mem_univ, true_and] at hj
        simp only [mem_range]; omega
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_range] at hcard
      omega
    have hJlo_le : ∑ j ∈ Jlo, max (W r1 j - W r0 j) 0 ≤ (L : ℝ) * (M : ℝ) := by
      calc ∑ j ∈ Jlo, max (W r1 j - W r0 j) 0
          ≤ ∑ _j ∈ Jlo, (M : ℝ) := by
            refine Finset.sum_le_sum fun j _ => max_le ?_ hM0
            have h1 : W r1 j ≤ (M : ℝ) := by rw [hW]; split_ifs; exact hM0; exact hwM _
            have h2 : 0 ≤ W r0 j := by rw [hW]; split_ifs; exact le_rfl; exact hw0 _
            linarith
        _ = (Jlo.card : ℝ) * (M : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (L : ℝ) * (M : ℝ) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hJlo_card) hM0
    have hJhi_le : ∑ j ∈ Jhi, max (W r1 j - W r0 j) 0 ≤ 3 * (M : ℝ) + (V : ℝ) := by
      let f : Fin (n + 1) → ℕ := fun j => j.val - (i.val + 1)
      have hinj : Set.InjOn f Jhi := by
        intro j₁ hj₁ j₂ hj₂ heq
        simp only [Finset.mem_coe, Jhi, mem_filter, mem_univ, true_and] at hj₁ hj₂
        ext; simp only [f] at heq; omega
      have hterm : ∀ j ∈ Jhi, max (W r1 j - W r0 j) 0 = max (w (f j) - w (f j + 1)) 0 := by
        intro j hj
        simp only [Jhi, mem_filter, mem_univ, true_and] at hj
        have hr1j : r1 ≠ j := fun h => by have := congrArg Fin.val h; simp [r1] at this; omega
        have hr0j : r0 ≠ j := fun h => by have := congrArg Fin.val h; simp [r0] at this; omega
        have hd1 : distNat r1 j = f j := by unfold distNat f; simp only [r1]; omega
        have hd2 : distNat r0 j = f j + 1 := by unfold distNat f; simp only [r0]; omega
        rw [hW r1 j, if_neg hr1j, hW r0 j, if_neg hr0j, hd1, hd2]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_image (f := fun k => max (w k - w (k + 1)) 0)
        (g := f) (fun x hx y hy h => hinj hx hy h)]
      apply hcore
      intro k hk
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
      simp only [Jhi, mem_filter, mem_univ, true_and] at hj
      have := j.isLt
      simp only [f]; omega
    push_cast
    linarith


private lemma deriv_eq_two_mul_sum_sub {n d L : ℕ} (hd : 1 ≤ d) (hL : L = n - d) (hdlt : d < n)
    (A dW : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hAsymm : ∀ i j, A i j = A j i)
    (hdW : ∀ i j, dW i j =
      if i = j then 0 else if distNat i j = d then 1 else if distNat i j = d + 1 then -1 else 0) :
    (∑ r : Fin (n + 1), ∑ c : Fin (n + 1), dW r c * minor1 A r c) =
      2 * ((∑ i : Fin (L + 1), minor1 A ⟨i.val, by omega⟩ ⟨i.val + d, by omega⟩) -
           ∑ i : Fin L, minor1 A ⟨i.val, by omega⟩ ⟨i.val + d + 1, by omega⟩) := by
  let P1 := (univ : Finset (Fin (n + 1) × Fin (n + 1))).filter (fun x => distNat x.1 x.2 = d)
  let P2 := (univ : Finset (Fin (n + 1) × Fin (n + 1))).filter (fun x => distNat x.1 x.2 = d + 1)
  have hF'prod : (∑ r : Fin (n + 1), ∑ c : Fin (n + 1), dW r c * minor1 A r c) =
      (∑ x ∈ P1, minor1 A x.1 x.2) - ∑ x ∈ P2, minor1 A x.1 x.2 := by
    rw [← Fintype.sum_prod_type (fun x : Fin (n + 1) × Fin (n + 1) => dW x.1 x.2 * minor1 A x.1 x.2)]
    have hdisj : Disjoint P1 P2 := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [P1, P2, mem_filter] at hx1 hx2
      omega
    have hzero : ∀ x ∈ (univ : Finset (Fin (n + 1) × Fin (n + 1))), x ∉ P1 ∪ P2 →
        dW x.1 x.2 * minor1 A x.1 x.2 = 0 := by
      intro x _ hx
      simp only [mem_union, P1, P2, mem_filter, mem_univ, true_and, not_or] at hx
      rw [hdW x.1 x.2]
      split_ifs with h0 h1 h2
      · simp
      · exact absurd h1 hx.1
      · exact absurd h2 hx.2
      · simp
    rw [← Finset.sum_subset (Finset.subset_univ (P1 ∪ P2)) hzero, Finset.sum_union hdisj]
    have h1 : ∑ x ∈ P1, dW x.1 x.2 * minor1 A x.1 x.2 = ∑ x ∈ P1, minor1 A x.1 x.2 := by
      refine Finset.sum_congr rfl fun x hx => ?_
      simp only [P1, mem_filter, mem_univ, true_and] at hx
      have hne : x.1 ≠ x.2 := (distNat_eq_zero_iff x.1 x.2).not.mp (by omega)
      rw [hdW x.1 x.2, if_neg hne, if_pos hx, one_mul]
    have h2 : ∑ x ∈ P2, dW x.1 x.2 * minor1 A x.1 x.2 = - ∑ x ∈ P2, minor1 A x.1 x.2 := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      simp only [P2, mem_filter, mem_univ, true_and] at hx
      have hne : x.1 ≠ x.2 := (distNat_eq_zero_iff x.1 x.2).not.mp (by omega)
      have hnd : distNat x.1 x.2 ≠ d := by omega
      rw [hdW x.1 x.2, if_neg hne, if_neg hnd, if_pos hx, neg_one_mul]
    rw [h1, h2, sub_eq_add_neg]
  have hP1 : ∑ x ∈ P1, minor1 A x.1 x.2 =
      2 * ∑ i : Fin (L + 1), minor1 A ⟨i.val, by omega⟩ ⟨i.val + d, by omega⟩ := by
    let P1a := P1.filter (fun x => x.1.val < x.2.val)
    let P1b := P1.filter (fun x => ¬ x.1.val < x.2.val)
    rw [← Finset.sum_filter_add_sum_filter_not P1 (fun x => x.1.val < x.2.val)]
    have ha : ∑ x ∈ P1a, minor1 A x.1 x.2 =
        ∑ i : Fin (L + 1), minor1 A ⟨i.val, by omega⟩ ⟨i.val + d, by omega⟩ := by
      refine (Finset.sum_bij (fun i _ => (⟨i.val, by omega⟩, ⟨i.val + d, by omega⟩)) ?_ ?_ ?_ ?_).symm
      · intro i _
        simp only [P1a, P1, mem_filter, mem_univ, true_and]
        have hi := i.isLt
        exact ⟨by unfold distNat; dsimp only; omega, by omega⟩
      · intro i₁ _ i₂ _ h
        ext; have := congrArg (fun p : Fin (n + 1) × Fin (n + 1) => p.1.val) h; simpa using this
      · intro x hx
        simp only [P1a, P1, mem_filter, mem_univ, true_and] at hx
        have h1 : Int.natAbs ((x.1.val : ℤ) - (x.2.val : ℤ)) = d := hx.1
        have hlt : x.1.val < L + 1 := by have := x.2.isLt; omega
        refine ⟨⟨x.1.val, hlt⟩, mem_univ _, ?_⟩
        ext <;> simp <;> omega
      · intro _ _; rfl
    have hb : ∑ x ∈ P1b, minor1 A x.1 x.2 = ∑ x ∈ P1a, minor1 A x.1 x.2 := by
      refine Finset.sum_bij (fun x _ => (x.2, x.1)) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [P1b, P1a, P1, mem_filter, mem_univ, true_and] at hx ⊢
        have hne : x.1 ≠ x.2 := (distNat_eq_zero_iff x.1 x.2).not.mp (by omega)
        exact ⟨by rw [distNat_comm]; exact hx.1, by have := Fin.ext_iff.not.mp hne; omega⟩
      · intro x₁ _ x₂ _ h
        exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro x hx
        simp only [P1a, P1b, P1, mem_filter, mem_univ, true_and] at hx
        refine ⟨(x.2, x.1), ?_, rfl⟩
        simp only [P1b, P1, mem_filter, mem_univ, true_and]
        exact ⟨by rw [distNat_comm]; exact hx.1, by omega⟩
      · intro x _; exact minor1_symm hAsymm x.1 x.2
    rw [hb, ha, two_mul]
  have hP2 : ∑ x ∈ P2, minor1 A x.1 x.2 =
      2 * ∑ i : Fin L, minor1 A ⟨i.val, by omega⟩ ⟨i.val + d + 1, by omega⟩ := by
    let P2a := P2.filter (fun x => x.1.val < x.2.val)
    let P2b := P2.filter (fun x => ¬ x.1.val < x.2.val)
    rw [← Finset.sum_filter_add_sum_filter_not P2 (fun x => x.1.val < x.2.val)]
    have ha : ∑ x ∈ P2a, minor1 A x.1 x.2 =
        ∑ i : Fin L, minor1 A ⟨i.val, by omega⟩ ⟨i.val + d + 1, by omega⟩ := by
      refine (Finset.sum_bij (fun i _ => (⟨i.val, by omega⟩, ⟨i.val + d + 1, by omega⟩)) ?_ ?_ ?_ ?_).symm
      · intro i _
        simp only [P2a, P2, mem_filter, mem_univ, true_and]
        have hi := i.isLt
        exact ⟨by unfold distNat; dsimp only; omega, by omega⟩
      · intro i₁ _ i₂ _ h
        ext; have := congrArg (fun p : Fin (n + 1) × Fin (n + 1) => p.1.val) h; simpa using this
      · intro x hx
        simp only [P2a, P2, mem_filter, mem_univ, true_and] at hx
        have h1 : Int.natAbs ((x.1.val : ℤ) - (x.2.val : ℤ)) = d + 1 := hx.1
        have hlt : x.1.val < L := by have := x.2.isLt; omega
        refine ⟨⟨x.1.val, hlt⟩, mem_univ _, ?_⟩
        ext <;> simp <;> omega
      · intro _ _; rfl
    have hb : ∑ x ∈ P2b, minor1 A x.1 x.2 = ∑ x ∈ P2a, minor1 A x.1 x.2 := by
      refine Finset.sum_bij (fun x _ => (x.2, x.1)) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [P2b, P2a, P2, mem_filter, mem_univ, true_and] at hx ⊢
        have hne : x.1 ≠ x.2 := (distNat_eq_zero_iff x.1 x.2).not.mp (by omega)
        exact ⟨by rw [distNat_comm]; exact hx.1, by have := Fin.ext_iff.not.mp hne; omega⟩
      · intro x₁ _ x₂ _ h
        exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro x hx
        simp only [P2a, P2b, P2, mem_filter, mem_univ, true_and] at hx
        refine ⟨(x.2, x.1), ?_, rfl⟩
        simp only [P2b, P2, mem_filter, mem_univ, true_and]
        exact ⟨by rw [distNat_comm]; exact hx.1, by omega⟩
      · intro x _; exact minor1_symm hAsymm x.1 x.2
    rw [hb, ha, two_mul]
  rw [hF'prod, hP1, hP2, mul_sub]

end OEISA374068H1

theorem OMA.solution : OMA.R_oeis_a374068_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a374068_R1_H2_R1_H2_R1.H1
  intro n σ
  dsimp only
  intro a b hab hσ ⟨t, q, hnq, hineq⟩
  set p : ℕ → ℕ := Nat.nth Nat.Prime
  set M : ℕ := p (n - 1)
  set drops := univ.filter (fun k : Fin n => ∃ j : Fin n, k.val + 1 = j.val ∧ σ j < σ k)
  set V : ℕ := ∑ k ∈ drops.erase a,
    if h : k.val + 1 < n then p (σ k).val - p (σ ⟨k.val + 1, h⟩).val else 0
  set L : ℕ := n - b.val
  set d : ℕ := b.val
  have hd_pos : 1 ≤ d := by omega
  have hd_lt : d < n := b.isLt
  have hL_pos : 1 ≤ L := by omega
  have hn11 : 11 ≤ n := by omega
  have hpmono : StrictMono p := Nat.nth_strictMono Nat.infinite_setOf_prime
  have hp_pos : ∀ k, 0 < p k := fun k => (Nat.nth_mem_of_infinite Nat.infinite_setOf_prime k).pos
  have hxlt : p (σ b).val < p (σ a).val := hpmono hσ
  set Δ : ℝ := (p (σ a).val : ℝ) - (p (σ b).val : ℝ)
  have hΔ : 0 < Δ := by
    have : (p (σ b).val : ℝ) < (p (σ a).val : ℝ) := Nat.cast_lt.mpr hxlt
    linarith
  have hq_pos : 0 < q := by
    by_contra hq0
    have hq0' : q = 0 := by omega
    rw [hq0', zero_mul] at hineq
    omega
  have hP_pos : 0 < (p t : ℝ) := Nat.cast_pos.mpr (hp_pos t)
  -- Interpolating weight function w and matrix W
  let w (s : ℝ) (k : ℕ) : ℝ :=
    if k = d then (p (σ b).val : ℝ) + s
    else if k = d + 1 then (p (σ a).val : ℝ) - s
    else if h : 1 ≤ k ∧ k ≤ n then (p (σ ⟨k - 1, by omega⟩).val : ℝ)
    else 0
  let W (s : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    fun i j => if i = j then 0 else w s (OEISA374068H1.distNat i j)
  let dW : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    fun i j =>
      if i = j then 0
      else if OEISA374068H1.distNat i j = d then 1
      else if OEISA374068H1.distNat i j = d + 1 then -1
      else 0
  -- Endpoints of W
  have hW0 : (W 0).permanent = ((OMA.S_oeis_a374068.toeplitz n (σ * Equiv.swap a b)).permanent : ℝ) := by
    rw [Matrix.permanent, Matrix.permanent, Nat.cast_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [W, OMA.S_oeis_a374068.toeplitz, OEISA374068H1.distNat]
    by_cases hij : π j = j
    · simp [hij]
    · rw [if_neg hij, if_neg hij]
      have hd1 : 1 ≤ Int.natAbs ((π j : ℤ) - (j : ℤ)) := by
        have := (OEISA374068H1.distNat_eq_zero_iff (π j) j).not.mpr hij
        unfold OEISA374068H1.distNat at this; omega
      have hd2 : Int.natAbs ((π j : ℤ) - (j : ℤ)) ≤ n := by
        have := OEISA374068H1.distNat_lt (π j) j
        unfold OEISA374068H1.distNat at this; omega
      have hlt : Int.natAbs ((π j : ℤ) - (j : ℤ)) - 1 < n := by omega
      rw [dif_pos hlt]
      simp only [w]
      by_cases hk1 : Int.natAbs ((π j : ℤ) - (j : ℤ)) = d
      · rw [if_pos hk1, add_zero]
        have hfin : (⟨Int.natAbs ((π j : ℤ) - (j : ℤ)) - 1, hlt⟩ : Fin n) = a := by
          ext; simp [hk1, d]; omega
        rw [hfin, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
      · rw [if_neg hk1]
        by_cases hk2 : Int.natAbs ((π j : ℤ) - (j : ℤ)) = d + 1
        · rw [if_pos hk2, sub_zero]
          have hfin : (⟨Int.natAbs ((π j : ℤ) - (j : ℤ)) - 1, hlt⟩ : Fin n) = b := by
            ext; simp [hk2, d]
          rw [hfin, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
        · rw [if_neg hk2, dif_pos ⟨hd1, hd2⟩]
          have hnea : (⟨Int.natAbs ((π j : ℤ) - (j : ℤ)) - 1, hlt⟩ : Fin n) ≠ a := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          have hneb : (⟨Int.natAbs ((π j : ℤ) - (j : ℤ)) - 1, hlt⟩ : Fin n) ≠ b := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hnea hneb]
  have hWΔ : (W Δ).permanent = ((OMA.S_oeis_a374068.toeplitz n σ).permanent : ℝ) := by
    rw [Matrix.permanent, Matrix.permanent, Nat.cast_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [W, OMA.S_oeis_a374068.toeplitz, OEISA374068H1.distNat]
    by_cases hij : π j = j
    · simp [hij]
    · rw [if_neg hij, if_neg hij]
      have hd1 : 1 ≤ Int.natAbs ((π j : ℤ) - (j : ℤ)) := by
        have := (OEISA374068H1.distNat_eq_zero_iff (π j) j).not.mpr hij
        unfold OEISA374068H1.distNat at this; omega
      have hd2 : Int.natAbs ((π j : ℤ) - (j : ℤ)) ≤ n := by
        have := OEISA374068H1.distNat_lt (π j) j
        unfold OEISA374068H1.distNat at this; omega
      have hlt : Int.natAbs ((π j : ℤ) - (j : ℤ)) - 1 < n := by omega
      rw [dif_pos hlt]
      simp only [w]
      by_cases hk1 : Int.natAbs ((π j : ℤ) - (j : ℤ)) = d
      · rw [if_pos hk1]
        have hfin : (⟨Int.natAbs ((π j : ℤ) - (j : ℤ)) - 1, hlt⟩ : Fin n) = a := by
          ext; simp [hk1, d]; omega
        rw [hfin]; simp only [Δ, add_sub_cancel]; rfl
      · rw [if_neg hk1]
        by_cases hk2 : Int.natAbs ((π j : ℤ) - (j : ℤ)) = d + 1
        · rw [if_pos hk2]
          have hfin : (⟨Int.natAbs ((π j : ℤ) - (j : ℤ)) - 1, hlt⟩ : Fin n) = b := by
            ext; simp [hk2, d]
          rw [hfin]; simp only [Δ, sub_sub_cancel]; rfl
        · rw [if_neg hk2, dif_pos ⟨hd1, hd2⟩]
  -- Derivative formula and positivity on [0, Δ]
  let F (s : ℝ) : ℝ := (W s).permanent
  let F' (s : ℝ) : ℝ := ∑ r : Fin (n + 1), ∑ c : Fin (n + 1), dW r c * OEISA374068H1.minor1 (W s) r c
  have hderiv : ∀ s, HasDerivAt F (F' s) s := by
    intro s
    refine OEISA374068H1.hasDerivAt_permanent W dW s fun i j => ?_
    simp only [W, dW]
    by_cases hij : i = j
    · simp [hij, hasDerivAt_const]
    · rw [if_neg hij]
      simp only [if_neg hij, w]
      by_cases h1 : OEISA374068H1.distNat i j = d
      · simp only [if_pos h1]
        exact ((hasDerivAt_const s (p (σ b).val : ℝ)).add (hasDerivAt_id s)).congr_deriv (zero_add 1)
      · simp only [if_neg h1]
        by_cases h2 : OEISA374068H1.distNat i j = d + 1
        · simp only [if_pos h2]
          exact ((hasDerivAt_const s (p (σ a).val : ℝ)).sub (hasDerivAt_id s)).congr_deriv (zero_sub 1)
        · simp only [if_neg h2]
          exact hasDerivAt_const s _
  have hF'pos : ∀ s ∈ Set.Icc (0 : ℝ) Δ, 0 < F' s := by
    intro s ⟨hs0, hsΔ⟩
    -- Symmetry, positivity, upper bound, and bad-entry count for W s
    have hWsymm : ∀ i j, W s i j = W s j i := by
      intro i j; simp only [W, OEISA374068H1.distNat_comm i j]
      by_cases hij : i = j
      · subst hij; simp
      · rw [if_neg hij, if_neg (Ne.symm hij)]
    have hw_pos : ∀ k, 1 ≤ k → k ≤ n → 0 < w s k := by
      intro k hk1 hkn
      simp only [w]
      by_cases h1 : k = d
      · rw [if_pos h1]; linarith [Nat.cast_pos (α := ℝ).mpr (hp_pos (σ b).val)]
      · rw [if_neg h1]
        by_cases h2 : k = d + 1
        · rw [if_pos h2]; linarith [Nat.cast_pos (α := ℝ).mpr (hp_pos (σ b).val)]
        · rw [if_neg h2, dif_pos ⟨hk1, hkn⟩]; exact Nat.cast_pos.mpr (hp_pos _)
    have hw0 : ∀ k, 0 ≤ w s k := by
      intro k
      by_cases hk : 1 ≤ k ∧ k ≤ n
      · exact le_of_lt (hw_pos k hk.1 hk.2)
      · simp only [w]
        by_cases h1 : k = d
        · rw [if_pos h1]; linarith [Nat.cast_pos (α := ℝ).mpr (hp_pos (σ b).val)]
        · rw [if_neg h1]
          by_cases h2 : k = d + 1
          · rw [if_pos h2]; linarith [Nat.cast_pos (α := ℝ).mpr (hp_pos (σ b).val)]
          · rw [if_neg h2, dif_neg hk]
    have hwM : ∀ k, w s k ≤ (M : ℝ) := by
      intro k
      simp only [w]
      split_ifs with h1 h2 h3
      · have : p (σ a).val ≤ M := hpmono.monotone (by have := (σ a).isLt; omega)
        linarith [Nat.cast_le (α := ℝ).mpr this]
      · have : p (σ a).val ≤ M := hpmono.monotone (by have := (σ a).isLt; omega)
        linarith [Nat.cast_le (α := ℝ).mpr this]
      · exact Nat.cast_le.mpr (hpmono.monotone (by have := (σ ⟨k - 1, by omega⟩).isLt; omega))
      · exact Nat.cast_nonneg M
    have hW0' : ∀ i j, 0 ≤ W s i j := by
      intro i j; simp only [W]; split_ifs; exact le_rfl; exact hw0 _
    have hWpos : ∀ i j, i ≠ j → 0 < W s i j := by
      intro i j hij
      simp only [W, if_neg hij]
      have hd1 : 1 ≤ OEISA374068H1.distNat i j := by
        have := (OEISA374068H1.distNat_eq_zero_iff i j).not.mpr hij; omega
      have hd2 : OEISA374068H1.distNat i j ≤ n := by
        have := OEISA374068H1.distNat_lt i j; omega
      exact hw_pos _ hd1 hd2
    have hWM : ∀ i j, W s i j ≤ (M : ℝ) := by
      intro i j; simp only [W]; split_ifs; exact Nat.cast_nonneg M; exact hwM _
    -- Bad entries per row/col
    have hbad : ∀ c : Fin (n + 1),
        (univ.filter (fun u : Fin (n + 1) => W s c u < (p t : ℝ))).card ≤ 2 * t + 3 := by
      intro c
      let badK := (Finset.Icc 1 n).filter (fun k => w s k < (p t : ℝ))
      have hbadK_card : badK.card ≤ t + 1 := by
        -- Any k ∈ badK \ {d} has k ∈ {1..n} and (if k = d + 1 then σ b < t else σ (k-1) < t)
        let f : ℕ → ℕ := fun k =>
          if h : 1 ≤ k ∧ k ≤ n then (σ ⟨k - 1, by omega⟩).val else 0
        have hsub : badK \ {d} ⊆ (Finset.Icc 1 n).filter (fun k => f k < t) := by
          intro k hk
          simp only [mem_sdiff, badK, mem_filter, mem_Icc, mem_singleton] at hk
          obtain ⟨⟨⟨hk1, hkn⟩, hlt⟩, hkd⟩ := hk
          simp only [mem_filter, mem_Icc]
          refine ⟨⟨hk1, hkn⟩, ?_⟩
          dsimp only [f]
          rw [dif_pos ⟨hk1, hkn⟩]
          simp only [w, if_neg hkd] at hlt
          by_cases hkd1 : k = d + 1
          · rw [if_pos hkd1] at hlt
            have hlt2 : (p (σ b).val : ℝ) < (p t : ℝ) := by linarith
            have hfin : (⟨k - 1, by omega⟩ : Fin n) = b := by ext; simp [hkd1, d]
            rw [hfin]
            exact hpmono.lt_iff_lt.mp (Nat.cast_lt.mp hlt2)
          · rw [if_neg hkd1, dif_pos ⟨hk1, hkn⟩] at hlt
            exact hpmono.lt_iff_lt.mp (Nat.cast_lt.mp hlt)
        have hinj : Set.InjOn f ((Finset.Icc 1 n).filter (fun k => f k < t)) := by
          intro k₁ hk₁ k₂ hk₂ heq
          simp only [mem_coe, mem_filter, mem_Icc] at hk₁ hk₂
          simp only [f, dif_pos hk₁.1, dif_pos hk₂.1] at heq
          have : (⟨k₁ - 1, by omega⟩ : Fin n) = ⟨k₂ - 1, by omega⟩ :=
            σ.injective (Fin.ext heq)
          have := congrArg Fin.val this
          simp at this; omega
        have hcard1 : ((Finset.Icc 1 n).filter (fun k => f k < t)).card ≤ t := by
          have himg : ((Finset.Icc 1 n).filter (fun k => f k < t)).image f ⊆ Finset.range t := by
            intro y hy; obtain ⟨k, hk, rfl⟩ := mem_image.mp hy
            simp only [mem_filter] at hk; exact mem_range.mpr hk.2
          have := Finset.card_le_card himg
          rw [Finset.card_image_of_injOn hinj, Finset.card_range] at this
          exact this
        have hcard2 := Finset.card_le_card hsub
        have hcard3 : badK.card ≤ (badK \ {d}).card + 1 := by
          have := Finset.card_sdiff_add_card_inter badK ({d} : Finset ℕ)
          have hle : (badK ∩ {d}).card ≤ 1 := (Finset.card_le_card Finset.inter_subset_right).trans (by simp)
          omega
        omega
      have hsub : univ.filter (fun u : Fin (n + 1) => W s c u < (p t : ℝ)) ⊆
          {c} ∪ badK.biUnion (fun k => univ.filter (fun u : Fin (n + 1) => OEISA374068H1.distNat c u = k)) := by
        intro u hu
        simp only [mem_filter, mem_univ, true_and] at hu
        simp only [mem_union, mem_singleton, mem_biUnion, mem_filter, mem_univ, true_and]
        by_cases hcu : c = u
        · exact Or.inl hcu.symm
        · right
          refine ⟨OEISA374068H1.distNat c u, ?_, rfl⟩
          simp only [badK, mem_filter, mem_Icc]
          have hd1 : 1 ≤ OEISA374068H1.distNat c u := by
            have := (OEISA374068H1.distNat_eq_zero_iff c u).not.mpr hcu; omega
          have hd2 : OEISA374068H1.distNat c u ≤ n := by
            have := OEISA374068H1.distNat_lt c u; omega
          simp only [W, if_neg hcu] at hu
          exact ⟨⟨hd1, hd2⟩, hu⟩
      calc (univ.filter (fun u : Fin (n + 1) => W s c u < (p t : ℝ))).card
          ≤ ({c} ∪ badK.biUnion (fun k => univ.filter (fun u : Fin (n + 1) => OEISA374068H1.distNat c u = k))).card :=
            Finset.card_le_card hsub
        _ ≤ ({c} : Finset (Fin (n + 1))).card +
            (badK.biUnion (fun k => univ.filter (fun u : Fin (n + 1) => OEISA374068H1.distNat c u = k))).card :=
            Finset.card_union_le _ _
        _ ≤ 1 + ∑ k ∈ badK, (univ.filter (fun u : Fin (n + 1) => OEISA374068H1.distNat c u = k)).card := by
            simp only [card_singleton]
            exact Nat.add_le_add_left Finset.card_biUnion_le 1
        _ ≤ 1 + ∑ _k ∈ badK, 2 := by
            exact Nat.add_le_add_left (Finset.sum_le_sum fun k _ => OEISA374068H1.card_distNat_eq_le_two c k) 1
        _ = 1 + badK.card * 2 := by simp [Finset.sum_const, smul_eq_mul]
        _ ≤ 2 * t + 3 := by omega
    have hbadT : ∀ c : Fin (n + 1),
        (univ.filter (fun u : Fin (n + 1) => W s u c < (p t : ℝ))).card ≤ 2 * t + 3 := by
      intro c
      have hsym : ∀ u, W s u c = W s c u := fun u => hWsymm u c
      simp_rw [hsym]
      exact hbad c
    -- Express F' s in terms of S_i and T_i
    let S (i : Fin (L + 1)) : ℝ := OEISA374068H1.minor1 (W s) ⟨i.val, by omega⟩ ⟨i.val + d, by omega⟩
    let T (i : Fin L) : ℝ := OEISA374068H1.minor1 (W s) ⟨i.val, by omega⟩ ⟨i.val + d + 1, by omega⟩
    have hF'eq : F' s = 2 * ((∑ i : Fin (L + 1), S i) - ∑ i : Fin L, T i) :=
      OEISA374068H1.deriv_eq_two_mul_sum_sub hd_pos rfl hd_lt (W s) dW hWsymm (fun _ _ => rfl)
    let Q : ℝ := (q : ℝ) * ((p t : ℝ) * (p t : ℝ))
    have hQpos : 0 < Q := mul_pos (Nat.cast_pos.mpr hq_pos) (mul_pos hP_pos hP_pos)
    let B : ℝ := (((L + 4) * M + V : ℕ) : ℝ) * (M : ℝ)
    have hdiff_bounds := OEISA374068H1.sum_max_sub_le_diff (N := n + 1) n d L σ a b hab rfl rfl rfl s hs0 hsΔ
      (w s) (by simp [w]; rfl) (by simp [w]; rfl) (fun k hk1 hkn h1 h2 => by simp [w, h1, h2, hk1, hkn]; rfl)
      hw0 hwM (W s) (fun _ _ => rfl)
    have hTi_Si : ∀ i : Fin L, Q * (T i - S ⟨i.val, by omega⟩) ≤ B * S ⟨i.val, by omega⟩ := by
      intro i
      let r0 : Fin (n + 1) := ⟨i.val, by omega⟩
      let c0 : Fin (n + 1) := ⟨i.val + d, by omega⟩
      let c1 : Fin (n + 1) := ⟨i.val + d + 1, by omega⟩
      have hcne : c0 ≠ c1 := by intro h; have := congrArg Fin.val h; simp [c0, c1] at this
      have hT : T i = ∑ r ∈ univ.erase r0, W s r c0 * OEISA374068H1.minor2 (W s) r0 r c1 c0 :=
        OEISA374068H1.minor1_expand_col (W s) r0 c1 c0 hcne.symm
      have hS : S ⟨i.val, by omega⟩ = ∑ r ∈ univ.erase r0, W s r c1 * OEISA374068H1.minor2 (W s) r0 r c0 c1 :=
        OEISA374068H1.minor1_expand_col (W s) r0 c0 c1 hcne
      have hminor2_sym : ∀ r, OEISA374068H1.minor2 (W s) r0 r c1 c0 = OEISA374068H1.minor2 (W s) r0 r c0 c1 := by
        intro r
        unfold OEISA374068H1.minor2
        refine Finset.sum_bij (fun π _ => π * Equiv.swap c0 c1) ?_ ?_ ?_ ?_
        · intro π hπ
          simp only [mem_filter, mem_univ, true_and] at hπ ⊢
          simp [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, hπ.1, hπ.2]
        · intro π₁ _ π₂ _ h
          exact mul_right_cancel h
        · intro π hπ
          simp only [mem_filter, mem_univ, true_and] at hπ
          refine ⟨π * Equiv.swap c0 c1, ?_, by simp [mul_assoc]⟩
          simp only [mem_filter, mem_univ, true_and]
          simp [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, hπ.1, hπ.2]
        · intro π _
          have herase : (univ.erase c1).erase c0 = (univ.erase c0).erase c1 := Finset.erase_right_comm
          rw [herase]
          refine Finset.prod_congr rfl fun j hj => ?_
          simp only [mem_erase, mem_univ, and_true] at hj
          rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hj.2 hj.1]
      have hdiff : T i - S ⟨i.val, by omega⟩ =
          ∑ r ∈ univ.erase r0, (W s r c0 - W s r c1) * OEISA374068H1.minor2 (W s) r0 r c0 c1 := by
        rw [hT, hS, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [hminor2_sym r]; ring
      rw [hdiff, Finset.mul_sum]
      calc ∑ r ∈ univ.erase r0, Q * ((W s r c0 - W s r c1) * OEISA374068H1.minor2 (W s) r0 r c0 c1)
          ≤ ∑ r ∈ univ.erase r0, max (W s r c0 - W s r c1) 0 * ((M : ℝ) * S ⟨i.val, by omega⟩) := by
            refine Finset.sum_le_sum fun r hr => ?_
            have hrne : r0 ≠ r := (mem_erase.mp hr).1.symm
            have hm2_nonneg : 0 ≤ OEISA374068H1.minor2 (W s) r0 r c0 c1 :=
              Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hW0' _ _
            have hsurg : Q * OEISA374068H1.minor2 (W s) r0 r c0 c1 ≤ (M : ℝ) * S ⟨i.val, by omega⟩ :=
              OEISA374068H1.surgery_bound hW0' hWM (le_of_lt hP_pos) hbad hbadT (by omega) r0 r c0 c1 hrne hcne
            calc Q * ((W s r c0 - W s r c1) * OEISA374068H1.minor2 (W s) r0 r c0 c1)
                = (W s r c0 - W s r c1) * (Q * OEISA374068H1.minor2 (W s) r0 r c0 c1) := by ring
              _ ≤ max (W s r c0 - W s r c1) 0 * (Q * OEISA374068H1.minor2 (W s) r0 r c0 c1) :=
                  mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg (le_of_lt hQpos) hm2_nonneg)
              _ ≤ max (W s r c0 - W s r c1) 0 * ((M : ℝ) * S ⟨i.val, by omega⟩) :=
                  mul_le_mul_of_nonneg_left hsurg (le_max_right _ _)
        _ = (∑ r ∈ univ.erase r0, max (W s r c0 - W s r c1) 0) * ((M : ℝ) * S ⟨i.val, by omega⟩) := by
            rw [Finset.sum_mul]
        _ ≤ (((L + 4) * M + V : ℕ) : ℝ) * ((M : ℝ) * S ⟨i.val, by omega⟩) := by
            have hSnonneg : 0 ≤ (M : ℝ) * S ⟨i.val, by omega⟩ :=
              mul_nonneg (Nat.cast_nonneg M) (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hW0' _ _)
            have hsub : ∑ r ∈ univ.erase r0, max (W s r c0 - W s r c1) 0 ≤
                ∑ r : Fin (n + 1), max (W s r c0 - W s r c1) 0 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => le_max_right _ _
            exact mul_le_mul_of_nonneg_right (hsub.trans (hdiff_bounds.1 i)) hSnonneg
        _ = B * S ⟨i.val, by omega⟩ := by ring
    have hTi_Si1 : ∀ i : Fin L, Q * (T i - S ⟨i.val + 1, by omega⟩) ≤ B * S ⟨i.val + 1, by omega⟩ := by
      intro i
      let r0 : Fin (n + 1) := ⟨i.val, by omega⟩
      let r1 : Fin (n + 1) := ⟨i.val + 1, by omega⟩
      let c1 : Fin (n + 1) := ⟨i.val + d + 1, by omega⟩
      have hrne : r0 ≠ r1 := by intro h; have := congrArg Fin.val h; simp [r0, r1] at this
      have hT : T i = ∑ c ∈ univ.erase c1, W s r1 c * OEISA374068H1.minor2 (W s) r0 r1 c1 c :=
        OEISA374068H1.minor1_expand_row hWsymm r0 r1 c1 hrne
      have hS1 : S ⟨i.val + 1, by omega⟩ = ∑ c ∈ univ.erase c1, W s r0 c * OEISA374068H1.minor2 (W s) r1 r0 c1 c := by
        have hc1_eq : (⟨(⟨i.val + 1, by omega⟩ : Fin (L + 1)).val + d, by omega⟩ : Fin (n + 1)) = c1 := by
          ext; simp [c1]; omega
        simpa [S, r1, hc1_eq] using OEISA374068H1.minor1_expand_row hWsymm r1 r0 c1 hrne.symm
      have hminor2_sym : ∀ c, OEISA374068H1.minor2 (W s) r0 r1 c1 c = OEISA374068H1.minor2 (W s) r1 r0 c1 c := by
        intro c
        unfold OEISA374068H1.minor2
        refine Finset.sum_bij (fun π _ => Equiv.swap r0 r1 * π) ?_ ?_ ?_ ?_
        · intro π hπ
          simp only [mem_filter, mem_univ, true_and] at hπ ⊢
          simp [Equiv.Perm.mul_apply, hπ.1, hπ.2, Equiv.swap_apply_left, Equiv.swap_apply_right]
        · intro π₁ _ π₂ _ h
          exact mul_left_cancel h
        · intro π hπ
          simp only [mem_filter, mem_univ, true_and] at hπ
          refine ⟨Equiv.swap r0 r1 * π, ?_, by simp [← mul_assoc]⟩
          simp only [mem_filter, mem_univ, true_and]
          simp [Equiv.Perm.mul_apply, hπ.1, hπ.2, Equiv.swap_apply_left, Equiv.swap_apply_right]
        · intro π hπ
          simp only [mem_filter, mem_univ, true_and] at hπ
          refine Finset.prod_congr rfl fun j hj => ?_
          simp only [mem_erase, mem_univ, and_true] at hj
          have h1 : π j ≠ r0 := fun h => hj.2 (π.injective (h.trans hπ.1.symm))
          have h2 : π j ≠ r1 := fun h => hj.1 (π.injective (h.trans hπ.2.symm))
          rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]
      have hdiff : T i - S ⟨i.val + 1, by omega⟩ =
          ∑ c ∈ univ.erase c1, (W s r1 c - W s r0 c) * OEISA374068H1.minor2 (W s) r1 r0 c1 c := by
        rw [hT, hS1, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [hminor2_sym c]; ring
      rw [hdiff, Finset.mul_sum]
      calc ∑ c ∈ univ.erase c1, Q * ((W s r1 c - W s r0 c) * OEISA374068H1.minor2 (W s) r1 r0 c1 c)
          ≤ ∑ c ∈ univ.erase c1, max (W s r1 c - W s r0 c) 0 * ((M : ℝ) * S ⟨i.val + 1, by omega⟩) := by
            refine Finset.sum_le_sum fun c hc => ?_
            have hcne : c1 ≠ c := (mem_erase.mp hc).1.symm
            have hm2_nonneg : 0 ≤ OEISA374068H1.minor2 (W s) r1 r0 c1 c :=
              Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hW0' _ _
            have hsurg : Q * OEISA374068H1.minor2 (W s) r1 r0 c1 c ≤ (M : ℝ) * S ⟨i.val + 1, by omega⟩ := by
              have hc1_eq : (⟨(⟨i.val + 1, by omega⟩ : Fin (L + 1)).val + d, by omega⟩ : Fin (n + 1)) = c1 := by
                ext; simp [c1]; omega
              simpa [S, r1, hc1_eq] using
                OEISA374068H1.surgery_bound hW0' hWM (le_of_lt hP_pos) hbad hbadT (by omega) r1 r0 c1 c hrne.symm hcne
            calc Q * ((W s r1 c - W s r0 c) * OEISA374068H1.minor2 (W s) r1 r0 c1 c)
                = (W s r1 c - W s r0 c) * (Q * OEISA374068H1.minor2 (W s) r1 r0 c1 c) := by ring
              _ ≤ max (W s r1 c - W s r0 c) 0 * (Q * OEISA374068H1.minor2 (W s) r1 r0 c1 c) :=
                  mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg (le_of_lt hQpos) hm2_nonneg)
              _ ≤ max (W s r1 c - W s r0 c) 0 * ((M : ℝ) * S ⟨i.val + 1, by omega⟩) :=
                  mul_le_mul_of_nonneg_left hsurg (le_max_right _ _)
        _ = (∑ c ∈ univ.erase c1, max (W s r1 c - W s r0 c) 0) * ((M : ℝ) * S ⟨i.val + 1, by omega⟩) := by
            rw [Finset.sum_mul]
        _ ≤ (((L + 4) * M + V : ℕ) : ℝ) * ((M : ℝ) * S ⟨i.val + 1, by omega⟩) := by
            have hSnonneg : 0 ≤ (M : ℝ) * S ⟨i.val + 1, by omega⟩ :=
              mul_nonneg (Nat.cast_nonneg M) (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hW0' _ _)
            have hsub : ∑ c ∈ univ.erase c1, max (W s r1 c - W s r0 c) 0 ≤
                ∑ c : Fin (n + 1), max (W s r1 c - W s r0 c) 0 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => le_max_right _ _
            exact mul_le_mul_of_nonneg_right (hsub.trans (hdiff_bounds.2 i)) hSnonneg
        _ = B * S ⟨i.val + 1, by omega⟩ := by ring
    -- Pick k maximizing S k over Fin (L + 1)
    obtain ⟨k, _, hkmax⟩ := Finset.exists_max_image (univ : Finset (Fin (L + 1))) S Finset.univ_nonempty
    have hSk_pos : 0 < S k := OEISA374068H1.minor1_pos (by omega) hW0' hWpos _ _
    have hB_nonneg : 0 ≤ B := by positivity
    -- Pair T i with S i for i < k and with S (i+1) for i ≥ k, leaving S k unpaired!
    have hpair : ∑ i : Fin L, (T i - if i.val < k.val then S ⟨i.val, by omega⟩ else S ⟨i.val + 1, by omega⟩) =
        (∑ i : Fin L, T i) - ((∑ j : Fin (L + 1), S j) - S k) := by
      rw [Finset.sum_sub_distrib]
      congr 1
      have hS_split : ∑ j : Fin (L + 1), S j = S k + ∑ j ∈ univ.erase k, S j :=
        (Finset.add_sum_erase univ S (mem_univ k)).symm
      rw [hS_split, add_sub_cancel_left]
      refine Finset.sum_bij (fun i _ => if i.val < k.val then (⟨i.val, by omega⟩ : Fin (L + 1)) else ⟨i.val + 1, by omega⟩)
        ?_ ?_ ?_ ?_
      · intro i _
        simp only [mem_erase, mem_univ, and_true]
        split_ifs with h
        · intro heq; have := congrArg Fin.val heq; simp at this; omega
        · intro heq; have := congrArg Fin.val heq; simp at this; omega
      · intro i₁ _ i₂ _ h
        ext
        split_ifs at h with h1 h2 h2
        · have := congrArg Fin.val h; simp at this; omega
        · have := congrArg Fin.val h; simp at this; omega
        · have := congrArg Fin.val h; simp at this; omega
        · have := congrArg Fin.val h; simp at this; omega
      · intro j hj
        simp only [mem_erase, mem_univ, and_true] at hj
        have hjk_ne : j.val ≠ k.val := fun h => hj (Fin.ext h)
        by_cases hjk : j.val < k.val
        · refine ⟨⟨j.val, by omega⟩, mem_univ _, ?_⟩
          ext; simp [hjk]
        · refine ⟨⟨j.val - 1, by omega⟩, mem_univ _, ?_⟩
          have hnot : ¬ j.val - 1 < k.val := by omega
          ext; simp [hnot]; omega
      · intro i _; split_ifs <;> rfl
    have hsum_bound : Q * ((∑ i : Fin L, T i) - ((∑ j : Fin (L + 1), S j) - S k)) ≤ (L : ℝ) * B * S k := by
      rw [← hpair, Finset.mul_sum]
      calc ∑ i : Fin L, Q * (T i - if i.val < k.val then S ⟨i.val, by omega⟩ else S ⟨i.val + 1, by omega⟩)
          ≤ ∑ _i : Fin L, B * S k := by
            refine Finset.sum_le_sum fun i _ => ?_
            split_ifs with h
            · exact (hTi_Si i).trans (mul_le_mul_of_nonneg_left (hkmax _ (mem_univ _)) hB_nonneg)
            · exact (hTi_Si1 i).trans (mul_le_mul_of_nonneg_left (hkmax _ (mem_univ _)) hB_nonneg)
        _ = (L : ℝ) * (B * S k) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = (L : ℝ) * B * S k := by ring
    have hLB_lt_Q : (L : ℝ) * B < Q := by
      have h1 : (L + 1) * ((L + 4) * M + V) * M < q * (p t * p t) := hineq
      have h2 : L * ((L + 4) * M + V) * M < q * (p t * p t) := by
        have hle : L * ((L + 4) * M + V) * M ≤ (L + 1) * ((L + 4) * M + V) * M := by gcongr; omega
        exact lt_of_le_of_lt hle h1
      have h3 : ((L * ((L + 4) * M + V) * M : ℕ) : ℝ) < ((q * (p t * p t) : ℕ) : ℝ) := Nat.cast_lt.mpr h2
      simpa [B, Q, mul_assoc] using h3
    have hmain_lt : Q * (∑ i : Fin L, T i) < Q * (∑ j : Fin (L + 1), S j) := by
      have hstrict : (L : ℝ) * B * S k < Q * S k := mul_lt_mul_of_pos_right hLB_lt_Q hSk_pos
      linarith
    have hdiff_pos : 0 < (∑ j : Fin (L + 1), S j) - ∑ i : Fin L, T i := by
      nlinarith
    linarith
  -- Mean Value Theorem
  obtain ⟨c, ⟨hc0, hcΔ⟩, hslope⟩ := exists_hasDerivAt_eq_slope F F' hΔ
    (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
    (fun x _ => hderiv x)
  have hpos : 0 < F' c := hF'pos c ⟨le_of_lt hc0, le_of_lt hcΔ⟩
  have hlt : F 0 < F Δ := by
    rw [hslope, sub_zero] at hpos
    have := (div_pos_iff_of_pos_right hΔ).mp hpos
    linarith
  have hnat : ((OMA.S_oeis_a374068.toeplitz n (σ * Equiv.swap a b)).permanent : ℝ) <
      ((OMA.S_oeis_a374068.toeplitz n σ).permanent : ℝ) := by
    simpa [F, hW0, hWΔ] using hlt
  exact Nat.cast_lt.mp hnat

