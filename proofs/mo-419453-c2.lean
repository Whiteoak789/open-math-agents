import OMAStatements.S_mo_419453_c2
-- Problem: mo-419453-c2
-- Upstream: open-math-agents statements/mo-419453-c2.lean (declaration OMA.S_mo_419453_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
/-! Arithmetic classification of ranks r admitting expDim r c1 c2 = 0 via divisibility r | c1^2 + 1, parity of c1^2 + r - k, mod-4 obstruction, and ZMod.exists_sq_eq_neg_one_iff. -/
namespace OMA.P1
open OMA.S_mo_419453_c2

private lemma expDim_iff (r : ℕ) (hr : 0 < r) :
    (∃ c₁ c₂ : ℤ, expDim r c₁ c₂ = 0) ↔ ∃ c₁ : ℤ, (r : ℤ) ∣ c₁ ^ 2 + 1 := by
  constructor
  · rintro ⟨c₁, c₂, h⟩
    refine ⟨c₁, c₁ ^ 2 + (r : ℤ) - 2 * c₂, ?_⟩
    unfold expDim at h
    linarith
  · rintro ⟨c₁, k, hk⟩
    have heven : 2 ∣ (c₁ ^ 2 + (r : ℤ) - k) := by
      rcases Int.even_or_odd (r : ℤ) with ⟨m, hm⟩ | ⟨m, hm⟩
      · -- r = m + m is even
        have hc1_odd : ¬ Even c₁ := by
          rintro ⟨t, ht⟩
          have hd : (2 : ℤ) ∣ c₁ ^ 2 + 1 := dvd_trans ⟨m, by omega⟩ ⟨k, hk⟩
          rcases hd with ⟨q, hq⟩
          rw [ht] at hq; ring_nf at hq; omega
        have hc1_mod : c₁ % 2 = 1 := by
          rw [Int.even_iff] at hc1_odd; omega
        have h4 : (c₁ ^ 2 + 1) % 4 = 2 := by
          have : c₁ = 2 * (c₁ / 2) + 1 := by omega
          rw [this]
          ring_nf
          omega
        have hm_odd : m % 2 = 1 := by
          by_contra hm0
          have h2m : 4 ∣ (r : ℤ) := ⟨m / 2, by omega⟩
          have h4dvd : (4 : ℤ) ∣ c₁ ^ 2 + 1 := dvd_trans h2m ⟨k, hk⟩
          omega
        have hk_odd : k % 2 = 1 := by
          by_contra hk0
          obtain ⟨q, hq⟩ : (2 : ℤ) ∣ k := Int.dvd_iff_emod_eq_zero.mpr (by omega)
          have h4dvd : (4 : ℤ) ∣ (r : ℤ) * k := ⟨m * q, by rw [hm, hq]; ring⟩
          rw [← hk] at h4dvd
          omega
        have hc1sq : (c₁ ^ 2) % 2 = 1 := by
          have : c₁ = 2 * (c₁ / 2) + 1 := by omega
          rw [this]; ring_nf; omega
        exact Int.dvd_iff_emod_eq_zero.mpr (by omega)
      · -- r = 2*m + 1 is odd
        have : (c₁ ^ 2 + 1) % 2 = k % 2 := by
          rw [hk, hm]
          have : (2 * m + 1) * k = 2 * (m * k) + k := by ring
          rw [this]; omega
        exact Int.dvd_iff_emod_eq_zero.mpr (by omega)
    rcases heven with ⟨c₂, hc₂⟩
    refine ⟨c₁, c₂, ?_⟩
    unfold expDim
    nlinarith

private lemma expDim_ne_zero_of_four_dvd (r : ℕ) (h4 : 4 ∣ r) (c₁ c₂ : ℤ) :
    expDim r c₁ c₂ ≠ 0 := by
  intro h
  have hdvd : (r : ℤ) ∣ c₁ ^ 2 + 1 := by
    refine ⟨c₁ ^ 2 + (r : ℤ) - 2 * c₂, ?_⟩
    unfold expDim at h
    linarith
  have h4Z : (4 : ℤ) ∣ (r : ℤ) := by exact_mod_cast h4
  have h4c : (4 : ℤ) ∣ c₁ ^ 2 + 1 := dvd_trans h4Z hdvd
  rcases h4c with ⟨t, ht⟩
  have hmod : c₁ = 4 * (c₁ / 4) + c₁ % 4 := by omega
  have hcases : c₁ % 4 = 0 ∨ c₁ % 4 = 1 ∨ c₁ % 4 = 2 ∨ c₁ % 4 = 3 := by omega
  rcases hcases with h0 | h1 | h2 | h3
  · rw [hmod, h0] at ht; ring_nf at ht; omega
  · rw [hmod, h1] at ht; ring_nf at ht; omega
  · rw [hmod, h2] at ht; ring_nf at ht; omega
  · rw [hmod, h3] at ht; ring_nf at ht; omega

private lemma expDim_ne_zero_of_prime_mod_four (r p : ℕ) (hp : Nat.Prime p)
    (hp4 : p % 4 = 3) (hpr : p ∣ r) (c₁ c₂ : ℤ) :
    expDim r c₁ c₂ ≠ 0 := by
  intro h
  have hdvd : (r : ℤ) ∣ c₁ ^ 2 + 1 := by
    refine ⟨c₁ ^ 2 + (r : ℤ) - 2 * c₂, ?_⟩
    unfold expDim at h
    linarith
  have hpZ : (p : ℤ) ∣ (r : ℤ) := by exact_mod_cast hpr
  have hpc : (p : ℤ) ∣ c₁ ^ 2 + 1 := dvd_trans hpZ hdvd
  haveI : Fact p.Prime := ⟨hp⟩
  have hsq : IsSquare (-1 : ZMod p) := by
    refine ⟨(c₁ : ZMod p), ?_⟩
    have h0 : ((c₁ ^ 2 + 1 : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (c₁ ^ 2 + 1) p).mpr hpc
    push_cast at h0
    linear_combination -h0
  have hne : p % 4 ≠ 3 := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp hsq
  exact hne hp4

theorem sol_aux :
    (∀ r : ℕ, 0 < r →
      ((∃ c₁ c₂ : ℤ, expDim r c₁ c₂ = 0) ↔ ∃ c₁ : ℤ, (r : ℤ) ∣ c₁ ^ 2 + 1)) ∧
    (∀ r : ℕ, 4 ∣ r → ∀ c₁ c₂ : ℤ, expDim r c₁ c₂ ≠ 0) ∧
    (∀ r p : ℕ, Nat.Prime p → p % 4 = 3 → p ∣ r → ∀ c₁ c₂ : ℤ, expDim r c₁ c₂ ≠ 0) :=
  ⟨expDim_iff, expDim_ne_zero_of_four_dvd, expDim_ne_zero_of_prime_mod_four⟩


end OMA.P1

theorem OMA.solution : type_of% @OMA.S_mo_419453_c2.main := OMA.P1.sol_aux
