import OMAStatements.S_mo_397494_c2

open OMA.S_mo_397494_c2

theorem OMA.solution : type_of% @OMA.S_mo_397494_c2.main := by
  classical
  have lip (n : ℕ) (hn : 0 < n) (k : ℕ) (σ τ : Equiv.Perm (Fin n))
      (h : ReachableIn k σ τ) :
      posZero hn σ ≤ posZero hn τ + k ∧ posZero hn τ ≤ posZero hn σ + k := by
    obtain ⟨w, hw, hg, rfl⟩ := h
    have walk (w : List (Equiv.Perm (Fin n))) (σ : Equiv.Perm (Fin n))
        (hg : ∀ g ∈ w, IsAdjSwapProd g) :
        posZero hn σ ≤ posZero hn (σ * w.prod) + w.length ∧
        posZero hn (σ * w.prod) ≤ posZero hn σ + w.length := by
      induction w generalizing σ with
      | nil => simp
      | cons g w ih =>
        have hgen := hg g (by simp)
        have hinv (i : Fin n) : g⁻¹ i = g i := by
          apply g.injective
          simpa using (hgen.1 i).symm
        have hstep :
            posZero hn σ ≤ posZero hn (σ * g) + 1 ∧
            posZero hn (σ * g) ≤ posZero hn σ + 1 := by
          rw [posZero, posZero, mul_inv_rev]
          change (σ⁻¹ ⟨0, hn⟩).val ≤ (g⁻¹ (σ⁻¹ ⟨0, hn⟩)).val + 1 ∧
            (g⁻¹ (σ⁻¹ ⟨0, hn⟩)).val ≤ (σ⁻¹ ⟨0, hn⟩).val + 1
          rw [hinv]
          exact hgen.2 _
        have ht := ih (σ * g) (fun x hx => hg x (by simp [hx]))
        rw [List.prod_cons, ← mul_assoc, List.length_cons]
        omega
    have := walk w σ hg
    omega
  have equalFiber (n : ℕ) (hn : 0 < n) (j i : Fin n) :
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => (σ⁻¹ ⟨0, hn⟩ : Fin n) = i)).card =
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => (σ⁻¹ ⟨0, hn⟩ : Fin n) = j)).card := by
    let p : Equiv.Perm (Fin n) → Fin n := fun σ => σ⁻¹ ⟨0, hn⟩
    let f (i : Fin n) := Finset.univ.filter (fun σ => p σ = i)
    change (f i).card = (f j).card
    apply Finset.card_bij (fun σ _ => σ * Equiv.swap i j)
    · intro σ hσ
      have h : p σ = i := (Finset.mem_filter.mp hσ).2
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      change p (σ * Equiv.swap i j) = j
      rw [show p (σ * Equiv.swap i j) = (Equiv.swap i j).symm (p σ) by
        rw [show p (σ * Equiv.swap i j) = ((σ * Equiv.swap i j)⁻¹ ⟨0, hn⟩) from rfl, mul_inv_rev]
        rfl]
      simp [h]
    · intro a ha b hb hab
      exact mul_right_cancel hab
    · intro σ hσ
      have h : p σ = j := (Finset.mem_filter.mp hσ).2
      have hs : (Equiv.swap i j : Equiv.Perm (Fin n)) * Equiv.swap i j = 1 := by
        exact Equiv.swap_swap i j
      refine ⟨σ * Equiv.swap i j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · change p (σ * Equiv.swap i j) = i
        rw [show p (σ * Equiv.swap i j) = (Equiv.swap i j).symm (p σ) by
          rw [show p (σ * Equiv.swap i j) = ((σ * Equiv.swap i j)⁻¹ ⟨0, hn⟩) from rfl, mul_inv_rev]
          rfl]
        simp [h]
      · rw [mul_assoc, hs, mul_one]
  have uniform (n : ℕ) (hn : 0 < n) (j : Fin n) :
      n * (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => (σ⁻¹ ⟨0, hn⟩ : Fin n) = j)).card =
      Fintype.card (Equiv.Perm (Fin n)) := by
    let p : Equiv.Perm (Fin n) → Fin n := fun σ => σ⁻¹ ⟨0, hn⟩
    have hc (i : Fin n) :
        (Finset.univ.filter (fun σ => p σ = i)).card =
        (Finset.univ.filter (fun σ => p σ = j)).card := equalFiber n hn j i
    have sum := Finset.sum_card_fiberwise_eq_card_filter
      (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))
      (t := (Finset.univ : Finset (Fin n))) (g := p)
    simp only [hc, Finset.sum_const, nsmul_eq_mul] at sum
    simpa [p] using sum
  refine ⟨lip, ?_, ?_, ?_⟩
  · intro n hn
    let z : Fin n := ⟨0, hn⟩
    let t : Fin n := ⟨n - 1, by omega⟩
    refine ⟨1, Equiv.swap z t, ?_⟩
    intro k h
    have h' := (lip n hn k _ _ h).2
    have hz : posZero hn 1 = 0 := rfl
    have ht : posZero hn (Equiv.swap z t) = n - 1 := by
      change ((Equiv.swap z t).symm z).val = _
      simp [t]
    omega
  · intro n hn j
    rw [← uniform n hn j]
    congr 2
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Fin.ext_iff.symm
  · intro n hn hn4 m
    let p : Equiv.Perm (Fin n) → Fin n := fun σ => σ⁻¹ ⟨0, hn⟩
    let far (x : Fin n) : Prop := m + n / 4 < x.val ∨ x.val + n / 4 < m
    let s := Finset.univ.filter far
    let q := (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => p σ = ⟨0, hn⟩)).card
    have hcard : 4 * s.card ≥ n := by
      let near := (Finset.univ : Finset (Fin n)) \ s
      have hnear : near.card ≤ 2 * (n / 4) + 1 := by
        calc
          near.card ≤ (Finset.Icc (m - n / 4) (m + n / 4)).card := by
            apply Finset.card_le_card_of_injOn Fin.val
            · intro x hx
              have h := (Finset.mem_sdiff.mp hx).2
              simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at h
              simp only [far, not_or, not_lt] at h
              exact Finset.mem_Icc.mpr (by omega)
            · intro a ha b hb hab
              exact Fin.ext hab
          _ ≤ _ := by rw [Nat.card_Icc]; omega
      have hd : near.card + s.card = n := by
        simpa [near] using Finset.card_sdiff_add_card_eq_card
          (Finset.subset_univ s)
      omega
    have htotal : Fintype.card (Equiv.Perm (Fin n)) = n * q := by
      exact (uniform n hn ⟨0, hn⟩).symm
    have hfiber (i : Fin n) :
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => p σ = i)).card = q := by
      exact equalFiber n hn ⟨0, hn⟩ i
    have hsum := Finset.sum_card_fiberwise_eq_card_filter
      (s := (Finset.univ : Finset (Equiv.Perm (Fin n)))) (t := s) (g := p)
    simp only [hfiber, Finset.sum_const, nsmul_eq_mul] at hsum
    change _ ≤ 4 * (Finset.univ.filter (fun σ => far (p σ))).card
    rw [htotal, ← show s.card * q =
        (Finset.univ.filter (fun σ => far (p σ))).card by simpa [s] using hsum, ← mul_assoc]
    exact Nat.mul_le_mul_right q hcard
