import OMAReductions.R_oeis_a340726_c2_R1_H2_R1

-- Step oeis-a340726-c2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a340726-c2.R1.H2.R1
-- Credit: @megasnappyjay

namespace OeisA340726H2H1

open OMA.S_oeis_a340726_c2

def edgeOut {m : ℕ} (p : Fin m × Fin m) (u : Fin m → ℤ) (x : Fin m) : ℤ :=
  (if p.1 = x then u x - u p.2 else 0) + (if p.2 = x then u x - u p.1 else 0)

def hits {m : ℕ} (p : Fin m × Fin m) (x : Fin m) : Prop :=
  p.1 = x ∨ p.2 = x

def otherEnd {m : ℕ} (p : Fin m × Fin m) (x : Fin m) : Fin m :=
  if p.1 = x then p.2 else p.1

lemma outflow_one {m : ℕ} (e : Fin 1 → Fin m × Fin m) (u : Fin m → ℤ) (x : Fin m) :
    outflow e u x = edgeOut (e 0) u x := by
  unfold outflow edgeOut
  exact Fin.sum_univ_one _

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

lemma single_resistor_specific :
    let e' : Fin 1 → Fin 2 × Fin 2 := ![(0, 1)]
    IsSpecific e' 0 1 1 1 ∧ Nat.Coprime 1 1 := by
  intro e'
  refine ⟨⟨by omega, by omega, ?_, fun V' _ hV' _ => by omega⟩, by decide⟩
  refine ⟨![1, 0], rfl, rfl, by decide, ?_⟩
  intro x hx0 hx1
  fin_cases x
  · exact (hx0 rfl).elim
  · exact (hx1 rfl).elim

lemma one_resistor_eq {m : ℕ} {e : Fin 1 → Fin m × Fin m} {s t : Fin m} {V A : ℕ}
    (hs : IsSpecific e s t V A) : A = V := by
  rcases hs with ⟨hV, hA, ⟨u, hus, hut, hAs, hkir⟩, _⟩
  rw [outflow_one] at hAs
  by_cases h0 : hits (e 0) s
  · let x := otherEnd (e 0) s
    have hA_eq : (A : ℤ) = (V : ℤ) - u x := by
      rw [edgeOut_of_hits h0, hus] at hAs
      exact hAs.symm
    by_cases hxs : x = s
    · rw [hxs, hus, sub_self] at hA_eq; omega
    by_cases hxt : x = t
    · rw [hxt, hut, sub_zero] at hA_eq; omega
    have hkx := hkir x hxs hxt
    rw [outflow_one, edgeOut_of_hits (hits_otherEnd h0), otherEnd_otherEnd h0 hxs, hus] at hkx
    dsimp only [x] at hA_eq
    omega
  · rw [edgeOut_of_not_hits h0] at hAs; omega

end OeisA340726H2H1

theorem OMA.solution : OMA.R_oeis_a340726_c2_R1_H2_R1.H1 := by
  intro m e s t V A hs
  obtain ⟨hspec, hcop⟩ := OeisA340726H2H1.single_resistor_specific
  refine ⟨2, ![(0, 1)], 0, 1, 1, 1, hspec, hcop, ?_⟩
  have hAV := OeisA340726H2H1.one_resistor_eq hs
  rw [hAV, Nat.gcd_self, Nat.div_self hs.1]
