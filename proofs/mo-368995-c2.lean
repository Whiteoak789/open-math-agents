import OMAStatements.S_mo_368995_c2
import Mathlib

namespace P368995
open MvPolynomial OMA.S_mo_368995_c2

variable {K : Type} [Field K] {n : ℕ}

variable (K) in
/-- The monomial field x^m ∂_i. -/
private noncomputable def D (m : Fin n →₀ ℕ) (i : Fin n) : W K n := (monomial m (1 : K)) • pderiv i

private lemma D_X (m : Fin n →₀ ℕ) (i k : Fin n) :
    (D K m i : W K n) (X k) = if i = k then monomial m 1 else 0 := by
  rw [D, Derivation.smul_apply, pderiv_X, smul_eq_mul]
  by_cases h : i = k
  · subst h; simp
  · simp [h, Pi.single_apply, Ne.symm h]

private lemma D_mon (m c : Fin n →₀ ℕ) (i : Fin n) :
    (D K m i : W K n) (monomial c 1) = (c i : K) • monomial (m + (c - Finsupp.single i 1)) 1 := by
  rw [D, Derivation.smul_apply, pderiv_monomial, smul_eq_mul, monomial_mul, smul_monomial]
  simp

private lemma br (a c : Fin n →₀ ℕ) (i j : Fin n) : ⁅(D K a i : W K n), D K c j⁆ =
    (c i : K) • D K (a + (c - Finsupp.single i 1)) j - (a j : K) • D K (c + (a - Finsupp.single j 1)) i := by
  refine MvPolynomial.derivation_ext fun k => ?_
  rw [Derivation.commutator_apply, Derivation.sub_apply, Derivation.smul_apply,
    Derivation.smul_apply]
  simp only [D_X]
  congr 1
  · split_ifs
    · exact D_mon _ _ _
    · simp
  · split_ifs
    · exact D_mon _ _ _
    · simp

private lemma sum_apply' (g : Fin n → W K n) (p : MvPolynomial (Fin n) K) :
    (∑ i, g i) p = ∑ i, g i p := by
  have := congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := K)) g Finset.univ) p
  rw [Finset.sum_apply] at this
  exact this

/-- Linear maps that vanish on monomial fields vanish. -/
private lemma lin_ext {V : Type} [AddCommGroup V] [Module K V] {f g : W K n →ₗ[K] V}
    (h : ∀ m i, f (D K m i) = g (D K m i)) : f = g := by
  have h1 : ∀ (i : Fin n) (p : MvPolynomial (Fin n) K), f (p • pderiv i) = g (p • pderiv i) := by
    intro i p
    induction p using MvPolynomial.induction_on' with
    | monomial m a =>
      have : ((monomial m a : MvPolynomial (Fin n) K) • pderiv i : W K n) = a • D K m i := by
        rw [D, ← smul_assoc, smul_monomial]; simp
      rw [this, map_smul, map_smul, h]
    | add p q hp hq => rw [add_smul, map_add, map_add, hp, hq]
  ext X
  have hX : X = ∑ i, X (MvPolynomial.X i) • (pderiv i : W K n) := by
    refine MvPolynomial.derivation_ext fun k => ?_
    rw [sum_apply', Finset.sum_eq_single k]
    · simp
    · intro b _ hb; simp [pderiv_X, Ne.symm hb]
    · simp
  rw [hX, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => h1 i _

/-- The linear form with prescribed values on monomial fields. -/
private noncomputable def form (v : (Fin n →₀ ℕ) → Fin n → K) : W K n →ₗ[K] K :=
  ∑ i, ((basisMonomials (Fin n) K).constr K fun m => v m i) ∘ₗ
    ({ toFun := fun X => X (MvPolynomial.X i), map_add' := fun _ _ => rfl,
       map_smul' := fun _ _ => rfl } : W K n →ₗ[K] MvPolynomial (Fin n) K)

private lemma form_D (v : (Fin n →₀ ℕ) → Fin n → K) (m : Fin n →₀ ℕ) (i : Fin n) :
    form v (D K m i) = v m i := by
  rw [form, LinearMap.sum_apply, Finset.sum_eq_single i]
  · change ((basisMonomials (Fin n) K).constr K fun m => v m i) ((D K m i : W K n) (X i)) = _
    rw [D_X, if_pos rfl]
    have := (basisMonomials (Fin n) K).constr_basis K (fun m => v m i) m
    rwa [coe_basisMonomials] at this
  · intro b _ hb
    change ((basisMonomials (Fin n) K).constr K fun m => v m b) ((D K m i : W K n) (X b)) = _
    rw [D_X, if_neg (Ne.symm hb), map_zero]
  · simp

/-- The k-th weight of x^m ∂_i. -/
private def wt (k : Fin n) (m : Fin n →₀ ℕ) (i : Fin n) : K := (m k : K) - if i = k then 1 else 0

private lemma add_sub_single {m : Fin n →₀ ℕ} {k : Fin n} (h : m k ≠ 0) :
    Finsupp.single k 1 + (m - Finsupp.single k 1) = m :=
  add_tsub_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 h))

private lemma br_E (k : Fin n) (m : Fin n →₀ ℕ) (i : Fin n) :
    ⁅(D K (Finsupp.single k 1) k : W K n), D K m i⁆ = (wt k m i : K) • D K m i := by
  rw [br, wt]
  refine Eq.trans ?_ (sub_smul (m k : K) (if i = k then 1 else 0) (D K m i)).symm
  congr 1
  · by_cases h : m k = 0
    · simp [h]
    · rw [add_sub_single h]
  · by_cases h : i = k
    · subst h; simp
    · simp [h, Finsupp.single_apply, Ne.symm h]

private lemma br_sq (l : Fin n) : ⁅(D K 0 l : W K n), D K (Finsupp.single l 2) l⁆ =
    (2 : K) • D K (Finsupp.single l 1) l := by
  rw [br]; simp [← Finsupp.single_tsub]

private lemma wt_zero [CharZero K] {m : Fin n →₀ ℕ} {i : Fin n} (h : ∀ k, wt k m i = (0 : K)) :
    m = Finsupp.single i 1 := by
  ext k
  have := sub_eq_zero.1 (h k)
  rw [Finsupp.single_apply]
  split_ifs at this ⊢
  · exact_mod_cast this
  · exact_mod_cast this

private lemma h1 [CharZero K] (α : W K n →ₗ[K] K) (h : ∀ X Y : W K n, α ⁅X, Y⁆ = 0) : α = 0 := by
  refine lin_ext fun m i => ?_
  rw [LinearMap.zero_apply]
  by_cases hk : ∃ k, wt k m i ≠ (0 : K)
  · obtain ⟨k, hk⟩ := hk
    have := h (D K (Finsupp.single k 1) k) (D K m i)
    rw [br_E, map_smul, smul_eq_mul] at this
    exact (mul_eq_zero.1 this).resolve_left hk
  · push Not at hk
    rw [wt_zero hk]
    have := h (D K 0 i) (D K (Finsupp.single i 2) i)
    rw [br_sq, map_smul, smul_eq_mul] at this
    exact (mul_eq_zero.1 this).resolve_left two_ne_zero

section cocycle
variable [CharZero K] (ω : W K n →ₗ[K] W K n →ₗ[K] K) (h0 : ∀ X, ω X X = 0)
  (hc : ∀ X Y Z : W K n, ω ⁅X, Y⁆ Z + ω ⁅Y, Z⁆ X + ω ⁅Z, X⁆ Y = 0)

include h0 in
private lemma skew (X Y : W K n) : ω X Y = -ω Y X := by
  have := h0 (X + Y)
  simp only [map_add, LinearMap.add_apply, h0] at this
  linear_combination this

variable (K) in
/-- The Euler field x_i ∂_i. -/
private noncomputable abbrev E (i : Fin n) : W K n := D K (Finsupp.single i 1) i

include h0 hc in
private lemma ω_EE (i j : Fin n) : ω (E K i) (E K j) = 0 := by
  by_cases h : i = j
  · subst h; exact h0 _
  have := hc (D K 0 j) (D K (Finsupp.single j 2) j) (E K i)
  have e1 : ⁅(D K (Finsupp.single j 2) j : W K n), E K i⁆ = 0 := by
    rw [← lie_skew, br_E, wt]; simp [h, Ne.symm h]
  have e2 : ⁅(E K i : W K n), D K 0 j⁆ = 0 := by
    rw [br_E, wt]; simp [Ne.symm h]
  rw [e1, e2, br_sq] at this
  simp only [map_smul, map_zero, LinearMap.smul_apply, LinearMap.zero_apply, add_zero,
    smul_eq_mul] at this
  rw [skew ω h0, (mul_eq_zero.1 this).resolve_left two_ne_zero, neg_zero]

open Classical in
/-- The values of the form that bounds ω. -/
private noncomputable def val (m : Fin n →₀ ℕ) (i : Fin n) : K :=
  if h : ∃ k, wt k m i ≠ (0 : K) then ω (E K h.choose) (D K m i) / wt h.choose m i
  else ω (D K 0 i) (D K (Finsupp.single i 2) i) / 2

include h0 hc in
private lemma val_wt (k : Fin n) (m : Fin n →₀ ℕ) (i : Fin n) :
    wt k m i * val ω m i = ω (E K k) (D K m i) := by
  by_cases h : ∃ k, wt k m i ≠ (0 : K)
  · have hv : val ω m i = ω (E K h.choose) (D K m i) / wt h.choose m i := by rw [val, dif_pos h]
    have hw := h.choose_spec
    set l := h.choose
    have h1 := hc (E K k) (E K l) (D K m i)
    rw [br_E l m i, ← lie_skew (D K m i) (E K k), br_E k m i] at h1
    have h2 : ω ⁅(E K k : W K n), E K l⁆ (D K m i) = 0 := by
      have : ⁅(E K k : W K n), E K l⁆ = 0 := by
        rw [br_E, wt]
        by_cases h : l = k
        · simp [h]
        · simp [h, Finsupp.single_apply]
      rw [this]; simp
    rw [h2] at h1
    simp only [map_smul, map_neg, LinearMap.smul_apply, LinearMap.neg_apply, smul_eq_mul] at h1
    rw [skew ω h0 (D K m i) (E K k), skew ω h0 (D K m i) (E K l)] at h1
    rw [hv]
    field_simp
    linear_combination h1
  · push Not at h
    rw [h k, zero_mul, wt_zero h, ω_EE ω h0 hc]

private lemma val_E (i : Fin n) :
    2 * val ω (Finsupp.single i 1) i = ω (D K 0 i) (D K (Finsupp.single i 2) i) := by
  have : ¬ ∃ k, wt k (Finsupp.single i 1) i ≠ (0 : K) := by
    push Not; intro k; rw [wt, Finsupp.single_apply]; split_ifs <;> simp
  rw [val, dif_neg this]; field_simp

include h0 hc in
/-- The pair (∂_i, x_i x_j ∂_j). -/
private lemma pairB {i j : Fin n} (h : i ≠ j) :
    ω (D K 0 i) (D K (Finsupp.single i 1 + Finsupp.single j 1) j) = val ω (Finsupp.single j 1) j := by
  have h1 := hc (D K 0 i) (D K 0 j) (D K (Finsupp.single i 1 + Finsupp.single j 2) j)
  have e1 : ⁅(D K 0 i : W K n), D K 0 j⁆ = 0 := by rw [br]; simp
  have e2 : ⁅(D K 0 j : W K n), D K (Finsupp.single i 1 + Finsupp.single j 2) j⁆ =
      (2 : K) • D K (Finsupp.single i 1 + Finsupp.single j 1) j := by
    have : Finsupp.single i 1 + Finsupp.single j 2 - Finsupp.single j 1 =
        (Finsupp.single i 1 + Finsupp.single j 1 : Fin n →₀ ℕ) := by
      ext k; simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_apply]; split_ifs <;> simp_all
    rw [br, zero_add, this]; simp [h]
  have e3 : ⁅(D K (Finsupp.single i 1 + Finsupp.single j 2) j : W K n), D K 0 i⁆ =
      -D K (Finsupp.single j 2) j := by
    have : Finsupp.single i 1 + Finsupp.single j 2 - Finsupp.single i 1 =
        (Finsupp.single j 2 : Fin n →₀ ℕ) := by simp
    rw [← lie_skew, br, zero_add, this]; simp [h, Ne.symm h]
  rw [e1, e2, e3] at h1
  simp only [map_smul, map_neg, map_zero, LinearMap.smul_apply, LinearMap.neg_apply,
    LinearMap.zero_apply, smul_eq_mul] at h1
  have h2 := val_E ω j
  rw [skew ω h0 _ (D K 0 i), skew ω h0 _ (D K 0 j)] at h1
  have h3 : (2 : K) * (ω (D K 0 i) (D K (Finsupp.single i 1 + Finsupp.single j 1) j) -
      val ω (Finsupp.single j 1) j) = 0 := by linear_combination -h1 - h2
  exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left two_ne_zero)

include h0 hc in
/-- The pair (x_j ∂_i, x_i ∂_j). -/
private lemma pairC {i j : Fin n} (h : i ≠ j) :
    ω (D K (Finsupp.single j 1) i) (D K (Finsupp.single i 1) j) =
      val ω (Finsupp.single j 1) j - val ω (Finsupp.single i 1) i := by
  have h1 := hc (D K 0 i) (D K (Finsupp.single i 1 + Finsupp.single j 1) i) (D K (Finsupp.single i 1) j)
  have e1 : ⁅(D K 0 i : W K n), D K (Finsupp.single i 1 + Finsupp.single j 1) i⁆ =
      D K (Finsupp.single j 1) i := by
    rw [br, zero_add, add_tsub_cancel_left]; simp [Ne.symm h]
  have e2 : ⁅(D K (Finsupp.single i 1 + Finsupp.single j 1) i : W K n), D K (Finsupp.single i 1) j⁆ =
      D K (Finsupp.single i 1 + Finsupp.single j 1) j - D K (Finsupp.single i 2) i := by
    rw [br, add_tsub_cancel_right, ← Finsupp.single_add]; simp [h]
  have e3 : ⁅(D K (Finsupp.single i 1) j : W K n), D K 0 i⁆ = -D K 0 j := by
    rw [br]; simp
  rw [e1, e2, e3] at h1
  simp only [map_sub, map_neg, LinearMap.sub_apply, LinearMap.neg_apply] at h1
  have h2 := val_E ω i
  have h3 := pairB ω h0 hc h
  have h4 := pairB ω h0 hc (Ne.symm h)
  rw [add_comm] at h4
  rw [skew ω h0 (D K (Finsupp.single i 1 + Finsupp.single j 1) j),
    skew ω h0 (D K (Finsupp.single i 2) i), h3, h4] at h1
  linear_combination h1 + h2

include h0 hc in
private lemma pair (a c : Fin n →₀ ℕ) (i j : Fin n) :
    ω (D K a i) (D K c j) = form (val ω) ⁅(D K a i : W K n), D K c j⁆ := by
  by_cases h : ∃ k, wt k a i + wt k c j ≠ (0 : K)
  · obtain ⟨k, hk⟩ := h
    have h1 := hc (E K k) (D K a i) (D K c j)
    rw [br_E, ← lie_skew (D K c j) (E K k), br_E] at h1
    simp only [map_smul, map_neg, LinearMap.smul_apply, LinearMap.neg_apply, smul_eq_mul] at h1
    rw [skew ω h0 (D K c j) (D K a i), skew ω h0 _ (E K k)] at h1
    have h2 : ω (E K k) ⁅(D K a i : W K n), D K c j⁆ =
        (wt k a i + wt k c j) * form (val ω) ⁅(D K a i : W K n), D K c j⁆ := by
      have g : ∀ (a c : Fin n →₀ ℕ) (i j : Fin n),
          (c i : K) * ω (E K k) (D K (a + (c - Finsupp.single i 1)) j) =
          (wt k a i + wt k c j) * ((c i : K) * val ω (a + (c - Finsupp.single i 1)) j) := by
        intro a c i j
        by_cases h : c i = 0
        · simp [h]
        rw [← val_wt ω h0 hc]
        have : (wt k (a + (c - Finsupp.single i 1)) j : K) = wt k a i + wt k c j := by
          have h5 := DFunLike.congr_fun (add_sub_single h) k
          rw [Finsupp.add_apply] at h5
          have h6 : (((Finsupp.single i 1 : Fin n →₀ ℕ) k : ℕ) : K) +
              (((c - Finsupp.single i 1 : Fin n →₀ ℕ) k : ℕ) : K) = c k := by exact_mod_cast h5
          rw [Finsupp.single_apply] at h6
          simp only [wt, Finsupp.add_apply]
          push_cast at h6 ⊢
          linear_combination h6
        rw [this]; ring
      rw [br, map_sub, map_sub, map_smul, map_smul, map_smul, map_smul, form_D, form_D]
      simp only [smul_eq_mul]
      rw [g a c i j, g c a j i]; ring
    rw [h2] at h1
    have h3 : (wt k a i + wt k c j) *
        (ω (D K a i) (D K c j) - form (val ω) ⁅(D K a i : W K n), D K c j⁆) = 0 := by linear_combination h1
    exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left hk)
  · push Not at h
    have hs : a + c = Finsupp.single i 1 + Finsupp.single j 1 := by
      ext k
      have := h k
      simp only [wt] at this
      have h' : (a k : K) + c k = (if i = k then 1 else 0) + (if j = k then 1 else 0) := by
        linear_combination this
      simp only [Finsupp.add_apply, Finsupp.single_apply]
      exact_mod_cast h'
    -- the first slot is ∂_i
    have case0 : ∀ i j : Fin n, ω (D K 0 i) (D K (Finsupp.single i 1 + Finsupp.single j 1) j) =
        form (val ω) ⁅(D K 0 i : W K n), D K (Finsupp.single i 1 + Finsupp.single j 1) j⁆ := by
      intro i j
      by_cases hij : i = j
      · subst hij
        rw [← Finsupp.single_add, br_sq, map_smul, form_D, smul_eq_mul, val_E]
      · rw [pairB ω h0 hc hij, br, zero_add, add_tsub_cancel_left]
        simp [hij, Ne.symm hij, form_D]
    have hk : ∀ k, a k + c k = (if i = k then 1 else 0) + (if j = k then 1 else 0) := by
      intro k
      have := DFunLike.congr_fun hs k
      simpa [Finsupp.single_apply] using this
    have cases4 : a = 0 ∨ a = Finsupp.single i 1 ∨ a = Finsupp.single j 1 ∨ c = 0 := by
      have hi := hk i
      have hj := hk j
      by_cases hij : i = j
      · subst hij
        simp only [if_true] at hi
        have : a i = 0 ∨ a i = 1 ∨ c i = 0 := by omega
        rcases this with h | h | h
        · left; ext k; have := hk k
          by_cases hik : i = k
          · subst hik; simpa using h
          · simp [hik] at this ⊢; exact this.1
        · right; left; ext k; have := hk k
          by_cases hik : i = k
          · subst hik; simpa using h
          · simp [hik] at this ⊢; exact this.1
        · right; right; right; ext k; have := hk k
          by_cases hik : i = k
          · subst hik; simpa using h
          · simp [hik] at this ⊢; exact this.2
      · simp only [if_true, hij, Ne.symm hij, if_false] at hi hj
        have hz : ∀ k, i ≠ k → j ≠ k → a k = 0 ∧ c k = 0 := by
          intro k h1 h2; have := hk k; simp [h1, h2] at this; exact this
        have : (a i = 0 ∧ a j = 0) ∨ (a i = 1 ∧ a j = 0) ∨ (a i = 0 ∧ a j = 1) ∨
            (c i = 0 ∧ c j = 0) := by omega
        have fin : ∀ (f g : Fin n →₀ ℕ), f i = g i → f j = g j →
            (∀ k, i ≠ k → j ≠ k → f k = g k) → f = g := by
          intro f g h1 h2 h3; ext k
          by_cases hik : i = k
          · subst hik; exact h1
          by_cases hjk : j = k
          · subst hjk; exact h2
          exact h3 k hik hjk
        rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; exact fin _ _ (by simpa using h1) (by simpa using h2) fun k p q => by
            simpa using (hz k p q).1
        · right; left; exact fin _ _ (by simpa using h1) (by simpa [Ne.symm hij] using h2)
            fun k p q => by simpa [Finsupp.single_apply, p] using (hz k p q).1
        · right; right; left; exact fin _ _ (by simpa [hij] using h1) (by simpa using h2)
            fun k p q => by simpa [Finsupp.single_apply, q] using (hz k p q).1
        · right; right; right; exact fin _ _ (by simpa using h1) (by simpa using h2)
            fun k p q => by simpa using (hz k p q).2
    have EE : ∀ i j : Fin n, ω (E K i) (E K j) = form (val ω) ⁅(E K i : W K n), E K j⁆ := by
      intro i j
      rw [ω_EE ω h0 hc, br_E, wt]
      by_cases h : j = i
      · simp [h]
      · simp [h, Finsupp.single_apply]
    rcases cases4 with rfl | rfl | rfl | rfl
    · rw [zero_add] at hs; subst hs; exact case0 i j
    · rw [add_right_inj] at hs; subst hs; exact EE i j
    · rw [add_comm (Finsupp.single i 1), add_right_inj] at hs; subst hs
      by_cases hij : i = j
      · subst hij; exact EE i i
      · rw [pairC ω h0 hc hij, br]
        simp [form_D]
    · rw [add_zero] at hs; subst hs
      rw [skew ω h0, ← lie_skew, map_neg, add_comm, case0 j i]

end cocycle

end P368995

theorem OMA.solution : type_of% @OMA.S_mo_368995_c2.main := by
  intro K _ _ n
  refine ⟨P368995.h1, fun ω h0 hc => ?_⟩
  have h : ∀ X Y, ω X Y = P368995.form (P368995.val ω) ⁅X, Y⁆ := by
    have h : ω = LinearMap.mk₂ K (fun X Y => P368995.form (P368995.val ω) ⁅X, Y⁆)
        (fun X X' Y => (congrArg _ (add_lie X X' Y)).trans (map_add _ _ _)) (fun c X Y => (congrArg _ (smul_lie c X Y)).trans (map_smul _ _ _))
        (fun X Y Y' => (congrArg _ (lie_add X Y Y')).trans (map_add _ _ _)) (fun c X Y => (congrArg _ (lie_smul c X Y)).trans (map_smul _ _ _)) := by
      refine P368995.lin_ext fun a i => P368995.lin_ext fun c j => ?_
      exact P368995.pair ω h0 hc a c i j
    exact fun X Y => congrArg (fun f => f X Y) h
  refine ⟨P368995.form (P368995.val ω), h, fun β hβ => ?_⟩
  refine sub_eq_zero.1 (P368995.h1 _ fun X Y => ?_)
  rw [LinearMap.sub_apply, ← hβ, h, sub_self]
