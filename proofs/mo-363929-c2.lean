import OMAStatements.S_mo_363929_c2
import Mathlib

namespace P363929
open OMA.S_mo_363929_c2

private lemma lee_small (p : ℕ) [NeZero p] (x : ℤ) (h : 2 * |x| < p) :
    leeNorm ((x : ℤ) : ZMod p) = x.natAbs := by
  unfold leeNorm
  have hn : 2 * x.natAbs < p := by
    have := Int.natCast_natAbs x
    omega
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg x
  · simp only [Int.natAbs_natCast] at hn ⊢
    rw [Int.cast_natCast, ZMod.val_cast_of_lt (by omega)]
    omega
  · simp only [Int.natAbs_neg, Int.natAbs_natCast] at hn ⊢
    rw [Int.cast_neg, Int.cast_natCast, ZMod.neg_val]
    split_ifs with h0
    · have h1 := ZMod.val_cast_of_lt (n := p) (a := n) (by omega)
      rw [h0, ZMod.val_zero] at h1
      omega
    · rw [ZMod.val_cast_of_lt (by omega)]
      omega

private lemma mem_S (a b : ℤ) (p : ℕ) [NeZero p] (x y : ℤ) (he : y ^ 2 = x ^ 3 + a * x + b)
    (hx : 2 * |x| < p) (hy : 2 * |y| < p) : (x.natAbs, y.natAbs) ∈ S a b p := by
  refine ⟨(x : ZMod p), (y : ZMod p), ?_, ?_⟩
  · have := congrArg (fun z : ℤ => (z : ZMod p)) he
    push_cast at this
    exact this
  · rw [lee_small p x hx, lee_small p y hy]

end P363929

open P363929 OMA.S_mo_363929_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_363929_c2.main := by
  intro a b p₁ p₂ h1 h2 hlt
  have : NeZero p₁ := ⟨h1.ne_zero⟩
  have : NeZero p₂ := ⟨h2.ne_zero⟩
  have part1 : ∀ x y : ℤ, y ^ 2 = x ^ 3 + a * x + b → 2 * |x| < p₁ → 2 * |y| < p₁ →
      (x.natAbs, y.natAbs) ∈ S a b p₁ ∩ S a b p₂ := by
    intro x y he hx hy
    have hlt' : (p₁ : ℤ) < p₂ := by exact_mod_cast hlt
    exact ⟨mem_S a b p₁ x y he hx hy, mem_S a b p₂ x y he (by omega) (by omega)⟩
  refine ⟨part1, fun hd x y he => ?_⟩
  by_contra hc
  push Not at hc
  have hm := part1 x y he hc.1 hc.2
  exact Set.disjoint_iff.mp hd hm
