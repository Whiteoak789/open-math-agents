import OMAStatements.S_oeis_a126180_c2
import Mathlib

/-!
Proof of the g.f. and of Mathar's recurrence for A126180 (branches of hex trees).

Plan. `hexes n` is the finite set of hex trees with n edges and `F f` the series of the sums of a
weight f over them. For a weight with f (one d t) = f t and f (two l r) = f l + f r + c this gives
F f = f(leaf) + 3x F f + x^2 (F f H + H F f + c H^2), where H = F 1. With K the series of the total
of `binCount` and B that of `a`: H = 1 + 3xH + x^2 H^2, K = 3xK + x^2 (H^2 + 2KH) and
B = 3xH + 2K. With S = 1 - 3x - 2x^2 H (the square root of 1 - 6x + 5x^2) this gives the g.f., and
the g.f. gives a first order differential equation for B, hence the recurrence.
-/

namespace OMA.P_oeis_a126180_c2
open OMA.S_oeis_a126180_c2 OMA.S_oeis_a126180_c2.HexTree PowerSeries
open Classical

noncomputable def hexes : ℕ → Finset HexTree
  | 0 => {leaf}
  | n + 1 => (Finset.univ ×ˢ hexes n).image (fun p : Fin 3 × HexTree => one p.1 p.2) ∪
      (Finset.univ.sigma fun i : Fin n => hexes i ×ˢ hexes (n - 1 - i)).image
        fun q => two q.2.1 q.2.2

lemma mem_hexes (t : HexTree) : ∀ n, t ∈ hexes n ↔ t.edges = n := by
  induction t <;> intro n <;> cases n <;> simp [hexes, edges, Fin.exists_iff, *] <;> omega

lemma sum_succ (f : HexTree → ℚ) (n : ℕ) : ∑ t ∈ hexes (n + 1), f t =
    (∑ d : Fin 3, ∑ t ∈ hexes n, f (one d t)) +
      ∑ i : Fin n, ∑ l ∈ hexes i, ∑ r ∈ hexes (n - 1 - i), f (two l r) := by
  rw [hexes, Finset.sum_union (Finset.disjoint_left.2 (by aesop)), Finset.sum_image (by aesop),
    Finset.sum_product, Finset.sum_image, Finset.sum_sigma]
  · simp only [Finset.sum_product]
  · rintro ⟨i, x⟩ hx ⟨j, y⟩ hy h
    simp [mem_hexes] at hx hy h
    obtain rfl : i = j := Fin.ext (by simp_all)
    simp [Prod.ext_iff, h]

/-- The series of the sums of the weight f over the hex trees. -/
noncomputable def F (f : HexTree → ℚ) : ℚ⟦X⟧ := mk fun n => ∑ t ∈ hexes n, f t

lemma coeff_F (f : HexTree → ℚ) (n : ℕ) : coeff n (F f) = ∑ t ∈ hexes n, f t := coeff_mk _ _

lemma mk_hex (f : HexTree → ℚ) (c : ℚ) (h1 : ∀ d t, f (one d t) = f t)
    (h2 : ∀ l r, f (two l r) = f l + f r + c) :
    F f = C (f leaf) + X * (C 3 * F f + X * (F f * F 1 + F 1 * F f + C c * (F 1 * F 1))) := by
  have e : ∀ i j, ∑ l ∈ hexes i, ∑ r ∈ hexes j, f (two l r) = coeff i (F f) * coeff j (F 1)
      + coeff i (F 1) * coeff j (F f) + c * (coeff i (F 1) * coeff j (F 1)) := fun i j => by
    simp [coeff_F, h2, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  ext (_ | n)
  · simp [coeff_F, hexes]
  rw [map_add, coeff_C, if_neg n.succ_ne_zero, zero_add, coeff_succ_X_mul, map_add, coeff_C_mul,
    coeff_F, sum_succ]
  simp only [h1, e]
  refine congr_arg₂ _ (by simp [coeff_F]) ?_
  cases n
  · simp
  rw [coeff_succ_X_mul, map_add, coeff_C_mul]
  simp only [map_add, coeff_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range]
  simp

lemma Hs_eq : F 1 = 1 + 3 * X * F 1 + X ^ 2 * F 1 ^ 2 := by
  have h := mk_hex 1 (-1) (by simp) (by simp)
  simp only [Pi.one_apply, map_one, map_neg, map_ofNat] at h
  linear_combination h

noncomputable def Ks : ℚ⟦X⟧ := F fun t => binCount t

lemma Ks_eq : Ks = 3 * X * Ks + X ^ 2 * (2 * Ks * F 1 + F 1 ^ 2) := by
  have h := mk_hex (fun t => binCount t) 1 (by simp [binCount]) (by simp [binCount])
  simp only [binCount, Nat.cast_zero, map_zero, map_one, map_ofNat] at h
  rw [Ks]
  linear_combination h

noncomputable def Bs : ℚ⟦X⟧ := mk fun n => (a n : ℚ)

lemma Bs_val : Bs = C 3 * X * F 1 + C 2 * Ks := by
  have e : ∀ n, (a n : ℚ) = ∑ t ∈ hexes n, (branches t : ℚ) := fun n => by
    rw [a, show {t : HexTree | t.edges = n} = hexes n by ext; simp [mem_hexes],
      finsum_mem_coe_finset, Nat.cast_sum]
  ext (_ | n)
  · simp [Bs, Ks, F, e, hexes, branches, binCount]
  rw [map_add, mul_assoc, coeff_C_mul, coeff_C_mul, coeff_succ_X_mul]
  simp [Bs, Ks, F, e, sum_succ, branches, binCount, Finset.sum_add_distrib, Finset.mul_sum, mul_add]
  ring_nf

noncomputable def S : ℚ⟦X⟧ := 1 - 3 * X - 2 * X ^ 2 * F 1

lemma S_sq : S ^ 2 = 1 - 6 * X + 5 * X ^ 2 := by
  rw [S]
  linear_combination -4 * X ^ 2 * Hs_eq

lemma gf : 2 * X ^ 2 * S * Bs = (1 - 3 * X) * (2 - 9 * X + 5 * X ^ 2 - (2 - 3 * X) * S) := by
  rw [S, Bs_val]
  simp only [map_ofNat]
  linear_combination 4 * X ^ 2 * Ks_eq + 4 * X ^ 2 * (3 * X - 1) * Hs_eq

noncomputable abbrev D := d⁄dX ℚ

lemma ode (S T : ℚ⟦X⟧) :
    2 * S ^ 2 * (T * S) * D T = (2 * S ^ 2 * D (T * S) - T * S * D (S ^ 2)) * T := by
  simp; ring

end OMA.P_oeis_a126180_c2

open OMA.P_oeis_a126180_c2 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a126180_c2.main := by
  refine ⟨fun T Q _ hQ hc => ?_, fun n hn => ?_⟩
  · obtain rfl | h := sq_eq_sq_iff_eq_or_eq_neg.1 (hQ.trans S_sq.symm)
    · exact gf
    · norm_num [h, S] at hc
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  have q : (2 * (X ^ 2 * Bs) + (1 - 3 * X) * (2 - 3 * X)) * S =
      2 - 15 * X + 32 * X ^ 2 - 15 * X ^ 3 := by linear_combination gf
  have h := ode S (2 * (X ^ 2 * Bs) + (1 - 3 * X) * (2 - 3 * X))
  rw [q, S_sq] at h
  have c := fun m => coeff_X_pow_mul Bs 2 m
  generalize X ^ 2 * Bs = A at c h
  have h2 := congrArg D h
  simp [← map_ofNat C] at h h2
  simp only [map_ofNat] at h h2
  have e : -478 * D (D A) * X + 4620 * D (D A) * X ^ 2 - 12902 * D (D A) * X ^ 3
      + 8760 * D (D A) * X ^ 4 + 2982 * D A - 25557 * D A * X + 63774 * D A * X ^ 2
      - 33555 * D A * X ^ 3 + 13419 * A - 77157 * A * X + 49590 * A * X ^ 2 =
      18234 * X ^ 2 - 38484 * X ^ 3 := by
    refine mul_left_cancel₀ (a := (-8 + 60 * X - 128 * X ^ 2 + 60 * X ^ 3 : ℚ⟦X⟧))
      (ne_of_apply_ne constantCoeff (by simp [map_ofNat])) ?_
    linear_combination (478 * X - 1752 * X ^ 2) * h2 + (11967 * X - 2982) * h
  have c' := congrArg (coeff (k + 5)) e
  simp [← map_ofNat C, coeff_mul_X_pow', coeff_derivative, c, Bs] at c' ⊢
  linear_combination c'
