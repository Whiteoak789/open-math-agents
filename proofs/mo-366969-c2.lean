import OMAStatements.S_mo_366969_c2
import Mathlib

namespace W4P366969

open OMA.S_mo_366969_c2

variable {m n : ℕ} (p : Fin m → Fin (n + 1) → ℝ)

lemma sw_sw (i : Fin n) (x : Fin (n + 1) → Fin m) : sw i (sw i x) = x := by
  funext j; simp [sw, Equiv.swap_apply_self]

lemma prod_two {ι : Type} [Fintype ι] [DecidableEq ι] (f g : ι → ℝ) (a b : ι) (hab : a ≠ b)
    (h : ∀ j, j ≠ a → j ≠ b → f j = g j) :
    (∏ j, f j) * (g a * g b) = (∏ j, g j) * (f a * f b) := by
  have hb : b ∈ (Finset.univ.erase a) := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  have ef : ∏ j, f j = f a * (f b * ∏ j ∈ (Finset.univ.erase a).erase b, f j) := by
    rw [Finset.mul_prod_erase _ _ hb, Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
  have eg : ∏ j, g j = g a * (g b * ∏ j ∈ (Finset.univ.erase a).erase b, g j) := by
    rw [Finset.mul_prod_erase _ _ hb, Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
  have er : ∏ j ∈ (Finset.univ.erase a).erase b, f j = ∏ j ∈ (Finset.univ.erase a).erase b, g j := by
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hj
    exact h j hj.2.1 hj.1
  rw [ef, eg, er]; ring

lemma w_pos (hp : ∀ c j, 0 < p c j) (x : Fin (n + 1) → Fin m) : 0 < w p x :=
  Finset.prod_pos fun _ _ => hp _ _

lemma w_acc (hp : ∀ c j, 0 < p c j) (i : Fin n) (x : Fin (n + 1) → Fin m) :
    w p x * acc p i x = min (w p x) (w p (sw i x)) := by
  have hne : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ (i := i)).ne
  have key := prod_two (fun j => p (x j) j) (fun j => p (sw i x j) j) i.castSucc i.succ hne
    (fun j h1 h2 => by simp [sw, Equiv.swap_apply_of_ne_of_ne h1 h2])
  simp only [sw, Equiv.swap_apply_left, Equiv.swap_apply_right] at key
  have hD : 0 < p (x i.castSucc) i.castSucc * p (x i.succ) i.succ :=
    mul_pos (hp _ _) (hp _ _)
  have hw' : w p (sw i x) = w p x * (p (x i.castSucc) i.succ * p (x i.succ) i.castSucc /
      (p (x i.castSucc) i.castSucc * p (x i.succ) i.succ)) := by
    rw [mul_div_assoc', eq_div_iff hD.ne']
    unfold w sw
    linarith [key]
  rw [acc, mul_min_of_nonneg _ _ (w_pos p hp x).le, mul_one, hw']

lemma acc_nonneg (hp : ∀ c j, 0 < p c j) (i : Fin n) (x : Fin (n + 1) → Fin m) :
    0 ≤ acc p i x := by
  unfold acc
  refine le_min zero_le_one (div_nonneg ?_ ?_) <;>
    exact (mul_pos (hp _ _) (hp _ _)).le

lemma acc_le_one (i : Fin n) (x : Fin (n + 1) → Fin m) : acc p i x ≤ 1 := min_le_left _ _

lemma K_nonneg (hp : ∀ c j, 0 < p c j) (i : Fin n) (x y : Fin (n + 1) → Fin m) :
    0 ≤ K p i x y := by
  have h0 := acc_nonneg p hp i x
  have h1 := acc_le_one p i x
  unfold K
  split_ifs <;> linarith

lemma K_row (i : Fin n) (x : Fin (n + 1) → Fin m) : ∑ y, K p i x y = 1 := by
  unfold K
  split_ifs with h
  · simp
  · rw [Finset.sum_add_distrib]
    simp

lemma K_off (i : Fin n) (x y : Fin (n + 1) → Fin m) (hxy : y ≠ x) (hs : y ≠ sw i x) :
    K p i x y = 0 := by
  unfold K
  split_ifs <;> simp_all

lemma K_balance (hp : ∀ c j, 0 < p c j) (i : Fin n) (x y : Fin (n + 1) → Fin m) :
    w p x * K p i x y = w p y * K p i y x := by
  by_cases hxy : y = x
  · subst hxy; rfl
  by_cases hs : y = sw i x
  · have hx : x = sw i y := by rw [hs, sw_sw]
    have h1 : sw i x ≠ x := hs ▸ hxy
    have h2 : sw i y ≠ y := fun h => hxy (h ▸ hx).symm
    have k1 : K p i x y = acc p i x := by
      unfold K; rw [if_neg h1, if_pos hs, if_neg hxy, add_zero]
    have k2 : K p i y x = acc p i y := by
      unfold K; rw [if_neg h2, if_pos hx, if_neg (Ne.symm hxy), add_zero]
    rw [k1, k2, w_acc p hp, w_acc p hp, ← hs, ← hx, min_comm]
  · have hs' : x ≠ sw i y := fun h => hs (by rw [h, sw_sw])
    rw [K_off p i x y hxy hs, K_off p i y x (Ne.symm hxy) hs']
    simp

end W4P366969

open OMA.S_mo_366969_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_366969_c2.main := by
  intro m n p hn hp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have bal : ∀ x y, w p x * P p x y = w p y * P p y x := by
    intro x y
    unfold P
    rw [mul_div_assoc', mul_div_assoc', Finset.mul_sum, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => W4P366969.K_balance p hp i x y
  have row : ∀ x, ∑ y, P p x y = 1 := by
    intro x
    unfold P
    rw [← Finset.sum_div, Finset.sum_comm]
    simp only [W4P366969.K_row, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    exact div_self hn'.ne'
  refine ⟨fun x y => ?_, row, bal, fun y => ?_⟩
  · unfold P
    exact div_nonneg (Finset.sum_nonneg fun i _ => W4P366969.K_nonneg p hp i x y) hn'.le
  · rw [Finset.sum_congr rfl fun x _ => bal x y, ← Finset.mul_sum, row, mul_one]
