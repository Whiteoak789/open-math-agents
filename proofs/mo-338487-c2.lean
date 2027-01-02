import OMAStatements.S_mo_338487_c2

-- Problem: mo-338487-c2
-- Upstream: open-math-agents statements/mo-338487-c2.lean (declaration OMA.S_mo_338487_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
We verify the action of `D β i` on basis vectors, prove `gen β m ≤ gen β 0` by stepping up
from `0` with `X i`, prove the reverse inclusion when `β i + k ≠ 0` by stepping down with
`(β i + k)⁻¹ • D β i`, and obstruct equality when `β i₀ + k₀ = 0` via the `D`-submodule of
elements supported on `{a | a i₀ ≥ k₀}`.
-/

namespace OMA.P1

open OMA.S_mo_338487_c2

private lemma X_single {n : ℕ} (i : Fin n) (k : Fin n → ℤ) :
    X i (Finsupp.single k (1 : ℂ)) = Finsupp.single (Function.update k i (k i + 1)) 1 := by
  simp [X]

private lemma D_single {n : ℕ} (β : Fin n → ℂ) (i : Fin n) (k : Fin n → ℤ) :
    D β i (Finsupp.single k (1 : ℂ)) =
      (β i + (k i : ℂ)) • Finsupp.single (Function.update k i (k i - 1)) 1 := by
  simp [D]

private lemma single_mem_of_X_closed {n : ℕ} {N : Submodule ℂ ((Fin n → ℤ) →₀ ℂ)}
    (hX : ∀ i : Fin n, N ≤ N.comap (X i)) (h0 : Finsupp.single (0 : Fin n → ℤ) 1 ∈ N)
    (m : Fin n → ℕ) :
    Finsupp.single (fun i => (m i : ℤ)) 1 ∈ N := by
  suffices ∀ s : ℕ, ∀ m : Fin n → ℕ, (∑ i : Fin n, m i) = s →
      Finsupp.single (fun i => (m i : ℤ)) 1 ∈ N from this (∑ i, m i) m rfl
  intro s
  induction s with
  | zero =>
    intro m hm
    have hm0 : (fun i => (m i : ℤ)) = 0 := by
      ext i
      have hi : m i = 0 := by
        have := Finset.sum_eq_zero_iff.mp hm i (Finset.mem_univ i)
        exact this
      simp [hi]
    rwa [hm0]
  | succ s ih =>
    intro m hm
    have hex : ∃ i : Fin n, 0 < m i := by
      by_contra h
      push Not at h
      have h0' : ∑ i : Fin n, m i = 0 :=
        Finset.sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (h i)
      omega
    obtain ⟨i₀, hi₀⟩ := hex
    let m' : Fin n → ℕ := Function.update m i₀ (m i₀ - 1)
    have hsum' : ∑ i : Fin n, m' i = s := by
      have hsplit : ∑ i : Fin n, m' i + 1 = ∑ i : Fin n, m i := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        have hrest : ∑ i ∈ Finset.univ.erase i₀, m' i = ∑ i ∈ Finset.univ.erase i₀, m i := by
          refine Finset.sum_congr rfl fun i hi => ?_
          simp [m', Finset.ne_of_mem_erase hi]
        rw [hrest]
        simp only [m', Function.update_self]
        omega
      omega
    have hmem' : Finsupp.single (fun i => (m' i : ℤ)) 1 ∈ N := ih m' hsum'
    have hstep := hX i₀ hmem'
    rw [Submodule.mem_comap, X_single] at hstep
    have heq : Function.update (fun i => (m' i : ℤ)) i₀ ((m' i₀ : ℤ) + 1) =
        fun i => (m i : ℤ) := by
      ext i
      by_cases hi : i = i₀
      · subst hi
        simp only [Function.update_self, m']
        omega
      · simp [Function.update_of_ne hi, m']
    rwa [heq] at hstep

private lemma zero_mem_of_D_closed {n : ℕ} {β : Fin n → ℂ} {N : Submodule ℂ ((Fin n → ℤ) →₀ ℂ)}
    (hD : ∀ i : Fin n, N ≤ N.comap (D β i))
    (m : Fin n → ℕ)
    (hne : ∀ (i : Fin n) (k : ℕ), 1 ≤ k → k ≤ m i → β i + (k : ℂ) ≠ 0)
    (hm : Finsupp.single (fun i => (m i : ℤ)) 1 ∈ N) :
    Finsupp.single (0 : Fin n → ℤ) 1 ∈ N := by
  suffices ∀ s : ℕ, ∀ m : Fin n → ℕ, (∑ i : Fin n, m i) = s →
      (∀ (i : Fin n) (k : ℕ), 1 ≤ k → k ≤ m i → β i + (k : ℂ) ≠ 0) →
      Finsupp.single (fun i => (m i : ℤ)) 1 ∈ N →
      Finsupp.single (0 : Fin n → ℤ) 1 ∈ N from this (∑ i, m i) m rfl hne hm
  intro s
  induction s with
  | zero =>
    intro m hm_sum _ hmem
    have hm0 : (fun i => (m i : ℤ)) = 0 := by
      ext i
      have hi : m i = 0 := Finset.sum_eq_zero_iff.mp hm_sum i (Finset.mem_univ i)
      simp [hi]
    rwa [hm0] at hmem
  | succ s ih =>
    intro m hm_sum hne_m hmem
    have hex : ∃ i : Fin n, 0 < m i := by
      by_contra h
      push Not at h
      have h0' : ∑ i : Fin n, m i = 0 :=
        Finset.sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (h i)
      omega
    obtain ⟨i₀, hi₀⟩ := hex
    let m' : Fin n → ℕ := Function.update m i₀ (m i₀ - 1)
    have hsum' : ∑ i : Fin n, m' i = s := by
      have hsplit : ∑ i : Fin n, m' i + 1 = ∑ i : Fin n, m i := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        have hrest : ∑ i ∈ Finset.univ.erase i₀, m' i = ∑ i ∈ Finset.univ.erase i₀, m i := by
          refine Finset.sum_congr rfl fun i hi => ?_
          simp [m', Finset.ne_of_mem_erase hi]
        rw [hrest]
        simp only [m', Function.update_self]
        omega
      omega
    have hne' : ∀ (i : Fin n) (k : ℕ), 1 ≤ k → k ≤ m' i → β i + (k : ℂ) ≠ 0 := by
      intro i k hk1 hk2
      apply hne_m i k hk1
      by_cases hi : i = i₀
      · subst hi; simp only [m', Function.update_self] at hk2; omega
      · simp only [m', Function.update_of_ne hi] at hk2; exact hk2
    have hstep := hD i₀ hmem
    rw [Submodule.mem_comap, D_single] at hstep
    have hcoeff_ne : β i₀ + ((m i₀ : ℤ) : ℂ) ≠ 0 := by
      simpa using hne_m i₀ (m i₀) (by omega) le_rfl
    have hsmul := N.smul_mem (β i₀ + ((m i₀ : ℤ) : ℂ))⁻¹ hstep
    rw [inv_smul_smul₀ hcoeff_ne] at hsmul
    have heq : Function.update (fun i => (m i : ℤ)) i₀ ((m i₀ : ℤ) - 1) =
        fun i => (m' i : ℤ) := by
      ext i
      by_cases hi : i = i₀
      · subst hi; simp only [Function.update_self, m']; omega
      · simp [Function.update_of_ne hi, m']
    rw [heq] at hsmul
    exact ih m' hsum' hne' hsmul

theorem sol_aux :
    ∀ (n : ℕ) (β : Fin n → ℂ) (m : Fin n → ℕ),
      (∀ (i : Fin n) (k : Fin n → ℤ),
        D β i (Finsupp.single k 1) =
          (β i + (k i : ℂ)) • Finsupp.single (Function.update k i (k i - 1)) 1) ∧
      gen β (fun i => (m i : ℤ)) ≤ gen β 0 ∧
      (gen β (fun i => (m i : ℤ)) = gen β 0 ↔
        ∀ (i : Fin n) (k : ℕ), 1 ≤ k → k ≤ m i → β i + (k : ℂ) ≠ 0) := by
  intro n β m
  have hle : gen β (fun i => (m i : ℤ)) ≤ gen β 0 := by
    unfold gen
    refine le_sInf fun N hN => ?_
    refine sInf_le ⟨single_mem_of_X_closed hN.2.1 hN.1 m, hN.2.1, hN.2.2⟩
  refine ⟨fun i k => D_single β i k, hle, ?_⟩
  constructor
  · intro heq i₀ k₀ hk1 hk2 hzero
    let N : Submodule ℂ ((Fin n → ℤ) →₀ ℂ) :=
      { carrier := {f | ∀ a : Fin n → ℤ, a i₀ < (k₀ : ℤ) → f a = 0}
        add_mem' := fun {f g} hf hg a ha => by simp [hf a ha, hg a ha]
        zero_mem' := fun a _ => by simp
        smul_mem' := fun c {f} hf a ha => by simp [hf a ha] }
    have hm_mem : Finsupp.single (fun i => (m i : ℤ)) (1 : ℂ) ∈ N := by
      intro a ha
      have hne : (fun i => (m i : ℤ)) ≠ a := fun h => by
        have := congrFun h i₀
        omega
      exact Finsupp.single_eq_of_ne hne.symm
    have hX_closed : ∀ i : Fin n, N ≤ N.comap (X i) := by
      intro i f hf
      rw [Submodule.mem_comap]
      have hf_sum : f = ∑ b ∈ f.support, f b • Finsupp.single b (1 : ℂ) := by
        conv_lhs => rw [← Finsupp.sum_single f]
        rw [Finsupp.sum]
        refine Finset.sum_congr rfl fun b _ => by simp
      rw [hf_sum, map_sum]
      refine N.sum_mem fun b hb => ?_
      rw [map_smul, X_single]
      refine N.smul_mem _ fun a ha => ?_
      have hb_ge : (k₀ : ℤ) ≤ b i₀ := by
        by_contra hlt
        push Not at hlt
        exact Finsupp.mem_support_iff.mp hb (hf b hlt)
      have hne : Function.update b i (b i + 1) ≠ a := fun h => by
        have hval := congrFun h i₀
        by_cases hi : i = i₀
        · subst hi; simp only [Function.update_self] at hval; omega
        · simp only [Function.update_of_ne (Ne.symm hi)] at hval; omega
      exact Finsupp.single_eq_of_ne hne.symm
    have hD_closed : ∀ i : Fin n, N ≤ N.comap (D β i) := by
      intro i f hf
      rw [Submodule.mem_comap]
      have hf_sum : f = ∑ b ∈ f.support, f b • Finsupp.single b (1 : ℂ) := by
        conv_lhs => rw [← Finsupp.sum_single f]
        rw [Finsupp.sum]
        refine Finset.sum_congr rfl fun b _ => by simp
      rw [hf_sum, map_sum]
      refine N.sum_mem fun b hb => ?_
      rw [map_smul, D_single]
      refine N.smul_mem _ ?_
      have hb_ge : (k₀ : ℤ) ≤ b i₀ := by
        by_contra hlt
        push Not at hlt
        exact Finsupp.mem_support_iff.mp hb (hf b hlt)
      by_cases hkill : i = i₀ ∧ b i₀ = (k₀ : ℤ)
      · rcases hkill with ⟨rfl, hb_eq⟩
        rw [hb_eq, Int.cast_natCast, hzero, zero_smul]
        exact N.zero_mem
      · refine N.smul_mem _ fun a ha => ?_
        have hne : Function.update b i (b i - 1) ≠ a := fun h => by
          have hval := congrFun h i₀
          by_cases hi : i = i₀
          · subst hi
            simp only [Function.update_self] at hval
            have hb_ne : b i ≠ (k₀ : ℤ) := fun he => hkill ⟨rfl, he⟩
            omega
          · simp only [Function.update_of_ne (Ne.symm hi)] at hval; omega
        exact Finsupp.single_eq_of_ne hne.symm
    have hgen_le : gen β (fun i => (m i : ℤ)) ≤ N := sInf_le ⟨hm_mem, hX_closed, hD_closed⟩
    have h0_mem : Finsupp.single (0 : Fin n → ℤ) (1 : ℂ) ∈ gen β 0 :=
      Submodule.mem_sInf.mpr fun M hM => hM.1
    have h0_in_N : Finsupp.single (0 : Fin n → ℤ) (1 : ℂ) ∈ N := hgen_le (heq.symm ▸ h0_mem)
    have h0_val : (Finsupp.single (0 : Fin n → ℤ) (1 : ℂ)) 0 = 0 := h0_in_N 0 (by simp; omega)
    simp at h0_val
  · intro hne
    refine le_antisymm hle ?_
    unfold gen
    refine le_sInf fun N hN => ?_
    exact sInf_le ⟨zero_mem_of_D_closed hN.2.2 m hne hN.1, hN.2.1, hN.2.2⟩


end OMA.P1

theorem OMA.solution : type_of% @OMA.S_mo_338487_c2.main := OMA.P1.sol_aux
