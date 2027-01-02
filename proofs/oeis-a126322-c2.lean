import OMAStatements.S_oeis_a126322_c2
import Mathlib

/-!
Proof of the g.f. and of Mathar's recurrence for A126323 (branches of length 1 of hex trees).

Plan. `H n` is the finite set of hex trees with n edges, `F s` the series counting the trees with
statistic `s t = 0`. With Z, U, A the series for `sIn`, `endInd + sIn` and `shortB`:
Z = 1 + 3xZ + x^2 U^2, U = 3xZ, A = 1 + 3xU + x^2 U^2. Hence A = (1 - 3x + 9x^2) Z and
S = 1 - 3x - 18x^4 Z is the square root of 1 - 6x + 9x^2 - 36x^4, which gives the g.f. The
coefficients of S satisfy the first order recurrence coming from 2 R S' = R' S, and Mathar's
recurrence is a combination of three consecutive instances of it.
-/

namespace OMA.P_oeis_a126322_c2
open OMA.S_oeis_a126322_c2 OMA.S_oeis_a126322_c2.HexTree PowerSeries Finset
open Classical

noncomputable def H : ℕ → Finset HexTree
  | 0 => {leaf}
  | 1 => image₂ one univ {leaf}
  | n + 2 => image₂ one univ (H (n + 1)) ∪ (antidiagonal n).attach.biUnion fun p =>
      have := mem_antidiagonal.1 p.2
      image₂ two (H p.1.1) (H p.1.2)

lemma mem_H (t : HexTree) : ∀ n, t ∈ H n ↔ t.edges = n := by
  have h (s : HexTree) : s.edges = 0 ↔ leaf = s := by cases s <;> simp [edges]
  induction t <;> rintro (_ | _ | n) <;> simp [H, edges, *]

def u (t : HexTree) : ℕ := t.endInd + t.sIn

noncomputable def v (s : HexTree → ℕ) (t : HexTree) : ℚ := if s t = 0 then 1 else 0

noncomputable def F (s : HexTree → ℕ) : ℚ⟦X⟧ := mk fun n => ∑ t ∈ H n, v s t

lemma sum₂ {α β : Type} {φ : α → β → HexTree} (h : Function.Injective2 φ) (s t) (f : HexTree → ℚ) :
    ∑ x ∈ image₂ φ s t, f x = ∑ a ∈ s, ∑ b ∈ t, f (φ a b) := by
  rw [← image_uncurry_product, sum_image h.uncurry.injOn, sum_product]
  rfl

lemma F_eq (f g : HexTree → ℕ) (c : ℚ) (h1 : ∀ d t, f (one d t) = g t)
    (h2 : ∀ l r, v f (two l r) = c * (v u l * v u r)) :
    F f = C (v f leaf) + X * (C 3 * F g) + X ^ 2 * (C c * F u ^ 2) := by
  have h3 (s) : ∑ t ∈ image₂ one univ s, v f t = 3 * ∑ t ∈ s, v g t := by
    simp [sum₂ (fun _ _ _ _ => one.inj), v, h1]
  ext (_ | _ | n)
  · simp [F, H]
  · rw [F, coeff_mk, H, h3]
    simp [F, H, coeff_X_pow_mul']
  · rw [F, coeff_mk, H, sum_union, sum_biUnion,
      sum_attach (antidiagonal n) fun p => ∑ t ∈ image₂ two (H p.1) (H p.2), v f t, h3]
    · simp [coeff_succ_X_mul, coeff_X_pow_mul']
      rw [sq, coeff_mul]
      simp [F, sum₂ (fun _ _ _ _ => two.inj), h2, ← mul_sum, sum_mul_sum]
    · exact fun p _ q _ h => disjoint_left.2 fun t a b => h (by
        cases t <;> simp [mem_H] at a b
        ext <;> omega)
    · exact disjoint_left.2 fun t => by cases t <;> simp

lemma key : ∃ S : ℚ⟦X⟧, S ^ 2 = 1 - 6 * X + 9 * X ^ 2 - 36 * X ^ 4 ∧ constantCoeff S = 1 ∧
    18 * X ^ 4 * PowerSeries.mk (fun n => (a n : ℚ)) =
      1 - 6 * X + 18 * X ^ 2 - 27 * X ^ 3 - S + 3 * X * S - 9 * X ^ 2 * S := by
  have w l r : v sIn (two l r) = 1 * (v u l * v u r) := by
    simp [v, u, sIn, ← ite_and]
    exact if_congr (by tauto) rfl rfl
  have z := F_eq sIn sIn 1 (fun _ _ => rfl) w
  have y := F_eq shortB u 1 (fun _ _ => rfl) w
  have x := F_eq u sIn 0 (fun _ _ => Nat.zero_add _) (by simp [v, u, endInd])
  simp [v, u, sIn, shortB, endInd, map_ofNat] at z y x
  have e : PowerSeries.mk (fun n => (a n : ℚ)) = F shortB := by
    ext n
    rw [F, coeff_mk, coeff_mk, a, show {t : HexTree | t.edges = n ∧ t.shortB = 0} =
      (H n).filter (shortB · = 0) by ext; simp [mem_H], Set.ncard_coe_finset]
    simp [v]
  refine ⟨1 - 3 * X - 18 * X ^ 4 * F sIn, ?_, by simp, ?_⟩
  · linear_combination -36 * X ^ 4 * (z + X ^ 2 * (F u + 3 * X * F sIn) * x)
  · rw [e]
    linear_combination 18 * X ^ 4 * (y - z + 3 * X * x)

end OMA.P_oeis_a126322_c2

open OMA.P_oeis_a126322_c2 OMA.S_oeis_a126322_c2 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a126322_c2.main := by
  obtain ⟨S, hS, h1, hA⟩ := key
  refine ⟨fun Q hQ hc => ?_, fun n hn => ?_⟩
  · rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hQ.trans hS.symm) with rfl | rfl
    · linear_combination hA
    · norm_num [h1] at hc
  · obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
    have ha m : (a m : ℚ) = -(coeff (m + 4) S - 3 * coeff (m + 3) S + 9 * coeff (m + 2) S) / 18 := by
      have h := congrArg (coeff (m + 4)) hA
      simp [← map_ofNat C, mul_assoc, coeff_X_pow_mul', coeff_X_pow] at h
      linear_combination h / 18
    have h (j : ℕ) : (j + 5 : ℚ) * coeff (j + 5) S - (6 * j + 21) * coeff (j + 4) S
        + (9 * j + 18) * coeff (j + 3) S - (36 * j - 36) * coeff (j + 1) S = 0 := by
      have g := congrArg (d⁄dX ℚ) hS
      simp [sq, ← map_ofNat C] at g
      simp only [map_ofNat] at g
      have e : 2 * d⁄dX ℚ S - 12 * X * d⁄dX ℚ S + 18 * X ^ 2 * d⁄dX ℚ S - 72 * X ^ 4 * d⁄dX ℚ S
          = 18 * X * S - 6 * S - 144 * X ^ 3 * S := by
        linear_combination S * g - 2 * d⁄dX ℚ S * hS
      replace e := congrArg (coeff (j + 4)) e
      simp [← map_ofNat C, mul_assoc, coeff_X_pow_mul', coeff_derivative] at e
      linear_combination e / 2
    simp only [ha, Nat.reduceSubDiff]
    linear_combination (norm := (simp only [Nat.cast_add, Nat.cast_ofNat, add_assoc, Nat.reduceAdd]; ring)) ((75 * (k : ℚ) ^ 2 + 1365 * k + 7371) * h (k + 2)
      - (25 * (k : ℚ) ^ 2 + 430 * k + 2457) * h (k + 3)
      - (225 * (k : ℚ) ^ 2 + 4320 * k + 26208) * h (k + 1)) / 18
