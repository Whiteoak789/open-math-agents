import OMAReductions.R_oeis_a340726_c2_R1_H1_R1

-- Step oeis-a340726-c2.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a340726-c2.R1.H1.R1
-- Credit: @megasnappyjay

namespace OeisA340726H1

open OMA.S_oeis_a340726_c2

def edgeOut {m : ℕ} (p : Fin m × Fin m) (u : Fin m → ℤ) (x : Fin m) : ℤ :=
  (if p.1 = x then u x - u p.2 else 0) + (if p.2 = x then u x - u p.1 else 0)

def hits {m : ℕ} (p : Fin m × Fin m) (x : Fin m) : Prop :=
  p.1 = x ∨ p.2 = x

def otherEnd {m : ℕ} (p : Fin m × Fin m) (x : Fin m) : Fin m :=
  if p.1 = x then p.2 else p.1

lemma outflow_two {m : ℕ} (e : Fin 2 → Fin m × Fin m) (u : Fin m → ℤ) (x : Fin m) :
    outflow e u x = edgeOut (e 0) u x + edgeOut (e 1) u x := by
  unfold outflow edgeOut
  exact Fin.sum_univ_two _

lemma edgeOut_of_not_hits {m : ℕ} {p : Fin m × Fin m} {u : Fin m → ℤ} {x : Fin m}
    (h : ¬ hits p x) : edgeOut p u x = 0 := by
  have h1 : p.1 ≠ x := fun hx => h (Or.inl hx)
  have h2 : p.2 ≠ x := fun hx => h (Or.inr hx)
  simp [edgeOut, h1, h2]

lemma edgeOut_of_hits {m : ℕ} {p : Fin m × Fin m} {u : Fin m → ℤ} {x : Fin m}
    (h : hits p x) : edgeOut p u x = u x - u (otherEnd p x) := by
  unfold edgeOut otherEnd
  rcases h with h1 | h2
  · by_cases h2 : p.2 = x <;> simp [h1, h2]
  · by_cases h1 : p.1 = x <;> simp [h1, h2]

lemma hits_otherEnd {m : ℕ} {p : Fin m × Fin m} {x : Fin m} (h : hits p x) :
    hits p (otherEnd p x) := by
  unfold hits otherEnd
  rcases h with h1 | h2
  · rw [if_pos h1]; exact Or.inr rfl
  · by_cases h1 : p.1 = x
    · rw [if_pos h1]; exact Or.inr rfl
    · rw [if_neg h1]; exact Or.inl rfl

lemma otherEnd_otherEnd {m : ℕ} {p : Fin m × Fin m} {x : Fin m}
    (h : hits p x) (hne : otherEnd p x ≠ x) :
    otherEnd p (otherEnd p x) = x := by
  unfold otherEnd at hne ⊢
  rcases h with h1 | h2
  · rw [if_pos h1] at hne ⊢
    rw [if_neg (by rw [h1]; exact hne.symm)]
    exact h1
  · by_cases h1 : p.1 = x
    · rw [if_pos h1] at hne ⊢
      rw [if_neg (by rw [h1]; exact hne.symm)]
      exact h1
    · rw [if_neg h1] at hne ⊢
      rw [if_pos rfl]
      exact h2

lemma hits_iff_eq_or_eq_otherEnd {m : ℕ} {p : Fin m × Fin m} {x y : Fin m}
    (h : hits p x) : hits p y ↔ y = x ∨ y = otherEnd p x := by
  unfold hits otherEnd
  rcases h with h1 | h2
  · rw [if_pos h1, h1]
    exact ⟨fun hy => hy.imp Eq.symm Eq.symm, fun hy => hy.imp Eq.symm Eq.symm⟩
  · by_cases h1 : p.1 = x
    · rw [if_pos h1, h1]
      exact ⟨fun hy => hy.imp Eq.symm Eq.symm, fun hy => hy.imp Eq.symm Eq.symm⟩
    · rw [if_neg h1, h2]
      exact ⟨fun hy => hy.symm.imp Eq.symm Eq.symm, fun hy => hy.symm.imp Eq.symm Eq.symm⟩

/-- Witness 2-resistor series network: `0 -- 1 -- 2` with `V' = 2, A' = 1`. -/
lemma series_two_specific :
    let e' : Fin 2 → Fin 3 × Fin 3 := ![(0, 1), (1, 2)]
    IsSpecific e' 0 2 2 1 ∧ Nat.Coprime 2 1 := by
  intro e'
  refine ⟨⟨by omega, by omega, ?_, ?_⟩, by decide⟩
  · refine ⟨![2, 1, 0], rfl, rfl, ?_, ?_⟩
    · decide
    · intro x hx0 hx2
      fin_cases x
      · exact (hx0 rfl).elim
      · decide
      · exact (hx2 rfl).elim
  · intro V' A' hV' ⟨u, hu0, hu2, _, hkir⟩
    have h1 := hkir 1 (by decide) (by decide)
    rw [outflow_two] at h1
    simp only [e', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      edgeOut, Fin.isValue] at h1
    have h1' : (u 1 - u 0) + (u 1 - u 2) = 0 := by simpa using h1
    rw [hu0, hu2] at h1'
    omega

/-- Case where `e 0` hits `s` and `e 1` does not hit `s`. -/
lemma ratio_of_one_hit {m : ℕ} {e : Fin 2 → Fin m × Fin m} {s t : Fin m}
    {V A : ℕ} {u : Fin m → ℤ}
    (_hV : 0 < V) (hA : 0 < A)
    (hus : u s = (V : ℤ)) (hut : u t = 0)
    (hAs : edgeOut (e 0) u s + edgeOut (e 1) u s = (A : ℤ))
    (hkir : ∀ x : Fin m, x ≠ s → x ≠ t → edgeOut (e 0) u x + edgeOut (e 1) u x = 0)
    (h0 : hits (e 0) s) (h1 : ¬ hits (e 1) s) :
    A = V ∨ A = 2 * V ∨ V = 2 * A := by
  let x := otherEnd (e 0) s
  have hA_eq : (A : ℤ) = (V : ℤ) - u x := by
    rw [edgeOut_of_hits h0, edgeOut_of_not_hits h1, add_zero, hus] at hAs
    exact hAs.symm
  by_cases hxs : x = s
  · rw [hxs, hus, sub_self] at hA_eq; omega
  by_cases hxt : x = t
  · rw [hxt, hut, sub_zero] at hA_eq; left; omega
  have hkx := hkir x hxs hxt
  have he0x : edgeOut (e 0) u x = u x - (V : ℤ) := by
    rw [edgeOut_of_hits (hits_otherEnd h0), otherEnd_otherEnd h0 hxs, hus]
  by_cases h1x : hits (e 1) x
  · let y := otherEnd (e 1) x
    have he1x : edgeOut (e 1) u x = u x - u y := edgeOut_of_hits h1x
    rw [he0x, he1x] at hkx
    by_cases hyx : y = x
    · rw [hyx] at hkx; omega
    by_cases hys : y = s
    · exact (h1 (hys ▸ hits_otherEnd h1x)).elim
    by_cases hyt : y = t
    · rw [hyt, hut] at hkx
      right; right; omega
    have hky := hkir y hys hyt
    have h0_not_y : ¬ hits (e 0) y := by
      rw [hits_iff_eq_or_eq_otherEnd h0]
      exact fun h => h.elim hys hyx
    have he0y : edgeOut (e 0) u y = 0 := edgeOut_of_not_hits h0_not_y
    have he1y : edgeOut (e 1) u y = u y - u x := by
      rw [edgeOut_of_hits (hits_otherEnd h1x), otherEnd_otherEnd h1x hyx]
    rw [he0y, he1y] at hky
    omega
  · rw [he0x, edgeOut_of_not_hits h1x, add_zero] at hkx
    omega

/-- Any `IsSpecific` 2-resistor network has `A = V`, `A = 2 * V`, or `V = 2 * A`. -/
lemma two_resistor_ratio {m : ℕ} {e : Fin 2 → Fin m × Fin m} {s t : Fin m} {V A : ℕ}
    (hs : IsSpecific e s t V A) :
    A = V ∨ A = 2 * V ∨ V = 2 * A := by
  rcases hs with ⟨hV, hA, ⟨u, hus, hut, hAs, hkir⟩, _⟩
  rw [outflow_two] at hAs
  have hkir' : ∀ x : Fin m, x ≠ s → x ≠ t → edgeOut (e 0) u x + edgeOut (e 1) u x = 0 :=
    fun x hxs hxt => by simpa [outflow_two] using hkir x hxs hxt
  by_cases h0 : hits (e 0) s
  · by_cases h1 : hits (e 1) s
    · -- Both edges hit s
      let x := otherEnd (e 0) s
      let y := otherEnd (e 1) s
      have hA_eq : (A : ℤ) = ((V : ℤ) - u x) + ((V : ℤ) - u y) := by
        rw [edgeOut_of_hits h0, edgeOut_of_hits h1, hus] at hAs
        exact hAs.symm
      have hx_cases : u x = (V : ℤ) ∨ x = t := by
        by_cases hxs : x = s
        · left; rw [hxs, hus]
        by_cases hxt : x = t
        · exact Or.inr hxt
        left
        have hkx := hkir' x hxs hxt
        have he0x : edgeOut (e 0) u x = u x - (V : ℤ) := by
          rw [edgeOut_of_hits (hits_otherEnd h0), otherEnd_otherEnd h0 hxs, hus]
        by_cases hxy : x = y
        · have hys' : otherEnd (e 1) s ≠ s := by change y ≠ s; rw [← hxy]; exact hxs
          have he1x : edgeOut (e 1) u x = u x - (V : ℤ) := by
            rw [hxy, edgeOut_of_hits (hits_otherEnd h1), otherEnd_otherEnd h1 hys', hus]
          rw [he0x, he1x] at hkx; omega
        · have h1_not_x : ¬ hits (e 1) x := by
            rw [hits_iff_eq_or_eq_otherEnd h1]
            exact fun h => h.elim hxs hxy
          rw [he0x, edgeOut_of_not_hits h1_not_x, add_zero] at hkx; omega
      have hy_cases : u y = (V : ℤ) ∨ y = t := by
        by_cases hys : y = s
        · left; rw [hys, hus]
        by_cases hyt : y = t
        · exact Or.inr hyt
        left
        have hky := hkir' y hys hyt
        have he1y : edgeOut (e 1) u y = u y - (V : ℤ) := by
          rw [edgeOut_of_hits (hits_otherEnd h1), otherEnd_otherEnd h1 hys, hus]
        by_cases hyx : y = x
        · have hxs' : otherEnd (e 0) s ≠ s := by change x ≠ s; rw [← hyx]; exact hys
          have he0y : edgeOut (e 0) u y = u y - (V : ℤ) := by
            rw [hyx, edgeOut_of_hits (hits_otherEnd h0), otherEnd_otherEnd h0 hxs', hus]
          rw [he0y, he1y] at hky; omega
        · have h0_not_y : ¬ hits (e 0) y := by
            rw [hits_iff_eq_or_eq_otherEnd h0]
            exact fun h => h.elim hys hyx
          rw [edgeOut_of_not_hits h0_not_y, he1y, zero_add] at hky; omega
      rcases hx_cases with hux | hxt <;> rcases hy_cases with huy | hyt
      · rw [hux, huy] at hA_eq; omega
      · rw [hux, hyt, hut] at hA_eq; left; omega
      · rw [hxt, hut, huy] at hA_eq; left; omega
      · rw [hxt, hyt, hut] at hA_eq; right; left; omega
    · exact ratio_of_one_hit hV hA hus hut hAs hkir' h0 h1
  · by_cases h1 : hits (e 1) s
    · let e_sw : Fin 2 → Fin m × Fin m := ![e 1, e 0]
      have hAs_sw : edgeOut (e_sw 0) u s + edgeOut (e_sw 1) u s = (A : ℤ) := by
        simpa [e_sw, add_comm] using hAs
      have hkir_sw : ∀ x : Fin m, x ≠ s → x ≠ t → edgeOut (e_sw 0) u x + edgeOut (e_sw 1) u x = 0 :=
        fun x hxs hxt => by simpa [e_sw, add_comm] using hkir' x hxs hxt
      exact ratio_of_one_hit hV hA hus hut hAs_sw hkir_sw h1 h0
    · rw [edgeOut_of_not_hits h0, edgeOut_of_not_hits h1, add_zero] at hAs
      omega

lemma reduced_prod_le_two {V A : ℕ} (hV : 0 < V) (hA : 0 < A)
    (h : A = V ∨ A = 2 * V ∨ V = 2 * A) :
    (V / Nat.gcd V A) * (A / Nat.gcd V A) ≤ 2 := by
  rcases h with rfl | rfl | rfl
  · rw [Nat.gcd_self, Nat.div_self hV]; omega
  · have hg : Nat.gcd V (2 * V) = V := Nat.gcd_eq_left ⟨2, by ring⟩
    rw [hg, Nat.div_self hV, Nat.mul_div_cancel 2 hV]
  · have hg : Nat.gcd (2 * A) A = A := Nat.gcd_eq_right ⟨2, by ring⟩
    rw [hg, Nat.mul_div_cancel 2 hA, Nat.div_self hA]

end OeisA340726H1

theorem OMA.solution : OMA.R_oeis_a340726_c2_R1_H1_R1.H1 := by
  intro m e s t V A hs
  obtain ⟨hspec, hcop⟩ := OeisA340726H1.series_two_specific
  refine ⟨3, ![(0, 1), (1, 2)], 0, 2, 2, 1, hspec, hcop, ?_⟩
  exact OeisA340726H1.reduced_prod_le_two hs.1 hs.2.1 (OeisA340726H1.two_resistor_ratio hs)
