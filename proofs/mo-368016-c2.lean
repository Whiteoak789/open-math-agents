import OMAStatements.S_mo_368016_c2
import Mathlib.Init

open OMA.S_mo_368016_c2

theorem OMA.solution : type_of% @OMA.S_mo_368016_c2.main := by
  intro m ℓ hm _ x hper
  constructor
  · constructor
    · intro hzero
      refine ⟨total x, ?_, ?_⟩
      · intro i
        induction i with
        | zero => simpa [total] using hzero
        | succ i ih =>
          rw [Nat.succ_add, total, total]
          rw [show total x (i + m) + x (i + m) - (total x i + x i) =
            (total x (i + m) - total x i) + (x (i + m) - x i) by omega]
          exact Int.dvd_add ih (hper i)
      · intro i
        rw [total, show x i - (total x i + x i - total x i) = 0 by omega]
        exact Int.dvd_zero _
    · rintro ⟨y, hy, hx⟩
      have tel (k : Nat) : ℓ ∣ total x k - (y k - y 0) := by
        induction k with
        | zero => simp [total]
        | succ k ih =>
          rw [total]
          rw [show total x k + x k - (y (k + 1) - y 0) =
            (total x k - (y k - y 0)) + (x k - (y (k + 1) - y k)) by omega]
          exact Int.dvd_add ih (hx k)
      have h0 := hy 0
      rw [Nat.zero_add] at h0
      simpa using Int.dvd_add (tel m) h0
  · constructor
    · intro hd
      let y : Nat → Int := fun i => if i % m = 0 then x 0 else 0
      have hy : PeriodicMod m ℓ y := by
        intro i
        simp [y]
      have pulse (k : Nat) (hk : k < m) : total y (k + 1) = x 0 := by
        induction k with
        | zero => simp [total, y]
        | succ k ih =>
          rw [total, ih (by omega)]
          simp [y, Nat.mod_eq_of_lt hk]
      have hs : total y m = x 0 := by
        simpa [Nat.sub_add_cancel hm] using pulse (m - 1) (by omega)
      refine ⟨y, hy, ?_⟩
      intro i
      rw [hs]
      induction i with
      | zero => simp
      | succ i ih =>
        rw [show x (i + 1) - x 0 = (x (i + 1) - x i) + (x i - x 0) by omega]
        exact Int.dvd_add (hd i) ih
    · rintro ⟨y, _, h⟩ i
      rw [show x (i + 1) - x i =
        (x (i + 1) - total y m) - (x i - total y m) by omega]
      exact Int.dvd_sub (h (i + 1)) (h i)
