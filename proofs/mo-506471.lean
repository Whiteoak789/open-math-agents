import OMAStatements.S_mo_506471
import Mathlib

open OMA.S_mo_506471

private lemma bsplit {R : Type*} [CommRing R] {p : ℕ} (hp : Nat.Prime p) (x y : R) :
    (x + y) ^ p = x ^ p + y ^ p +
      (p : R) * ∑ i ∈ Finset.Ico 1 p, (deltaBinom p i : R) * x ^ i * y ^ (p - i) := by
  rw [add_pow, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, mul_one,
    ← Finset.add_sum_erase _ _ (Finset.mem_range.2 hp.pos),
    show (Finset.range p).erase 0 = Finset.Ico 1 p by ext i; simp; omega, Finset.mul_sum]
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
  have hterm : ∑ i ∈ Finset.Ico 1 p, x ^ i * y ^ (p - i) * (Nat.choose p i : R) =
      ∑ i ∈ Finset.Ico 1 p, (p : R) * ((deltaBinom p i : R) * x ^ i * y ^ (p - i)) :=
    Finset.sum_congr rfl fun i hi => by
      have hch : (p : R) * (deltaBinom p i : R) = (Nat.choose p i : R) := by
        have hz : (p : ℤ) * deltaBinom p i = (Nat.choose p i : ℤ) := by
          unfold deltaBinom
          exact_mod_cast Nat.mul_div_cancel' (hp.dvd_choose_self (by have := (Finset.mem_Ico.1 hi).1; omega) (Finset.mem_Ico.1 hi).2)
        simpa using congrArg (Int.cast (R := R)) hz
      rw [← hch]; ring
  rw [hterm]; ring

private lemma htf_delta.{u} (R : Type u) [CommRing R] (p : ℕ) (hp : Nat.Prime p)
    (htf : ∀ r : R, (p : R) * r = 0 → r = 0)
    (φ : R →+* R) (hdiv : ∀ x : R, ∃ z : R, φ x - x ^ p = (p : R) * z) :
    ∃! δ : R → R, (∀ x : R, φ x = x ^ p + (p : R) * δ x) ∧ IsDeltaRing R p δ := by
  let δ (x : R) : R := Classical.choose (hdiv x)
  have hφ (x : R) : φ x = x ^ p + (p : R) * δ x := eq_add_of_sub_eq' (Classical.choose_spec (hdiv x))
  refine ⟨δ, ⟨hφ, ⟨htf _ (by have := hφ 0; rw [map_zero, zero_pow hp.ne_zero, zero_add] at this; exact this.symm),
    htf _ (by have := hφ 1; rw [map_one, one_pow] at this; linear_combination -this),
    fun x y => sub_eq_zero.1 (htf _ (by have h := hφ (x * y); rw [map_mul, hφ x, hφ y, mul_pow] at h; linear_combination -h)),
    fun x y => sub_eq_zero.1 (htf _ (by have h := hφ (x + y); rw [map_add, hφ x, hφ y, bsplit hp x y] at h; linear_combination -h))⟩⟩,
    fun δ' ⟨hφ', _⟩ => funext fun x => sub_eq_zero.1 (htf _ (by rw [mul_sub, add_left_cancel ((hφ' x).symm.trans (hφ x)), sub_self]))⟩

theorem OMA.solution : type_of% @OMA.S_mo_506471.main := by
  refine ⟨fun R _ p hp δ hδ => ⟨
    { toFun := fun x => x ^ p + (p : R) * δ x
      map_one' := by rw [one_pow, hδ.map_one, mul_zero, add_zero]
      map_mul' := fun x y => by rw [hδ.map_mul, mul_pow]; ring
      map_zero' := by rw [zero_pow hp.ne_zero, hδ.map_zero, mul_zero, add_zero]
      map_add' := fun x y => by rw [hδ.map_add, bsplit hp x y]; ring },
    fun _ => rfl, fun x => Ideal.mem_span_singleton.2 ⟨δ x, by change x ^ p + (p : R) * δ x - x ^ p = (p : R) * δ x; ring⟩⟩,
    htf_delta, fun p hp => htf_delta ℤ p hp (fun r hr => (mul_eq_zero.1 hr).resolve_left (mod_cast hp.ne_zero))
      (RingHom.id ℤ) fun n => (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (by
        haveI : Fact p.Prime := ⟨hp⟩; change ((n - n ^ p : ℤ) : ZMod p) = 0; push_cast; rw [ZMod.pow_card, sub_self]),
    fun R _ d => ⟨fun hreg => ⟨LinearEquiv.ofBijective
      { toFun := fun r => ⟨d * r, Ideal.mem_span_singleton.2 ⟨r, rfl⟩⟩
        map_add' := fun a b => Subtype.ext (mul_add d a b)
        map_smul' := fun c a => Subtype.ext (by change d * (c * a) = c * (d * a); ring) }
      ⟨fun a b hab => sub_eq_zero.1 (hreg (a - b) (by rw [mul_sub, show d * a = d * b from congrArg Subtype.val hab, sub_self])),
       fun ⟨_, hx⟩ => let ⟨r, hr⟩ := Ideal.mem_span_singleton.1 hx; ⟨r, Subtype.ext hr.symm⟩⟩,
      fun _ => rfl⟩,
      fun ⟨e, he⟩ r hr => e.injective (Subtype.ext (by rw [he r, hr, map_zero]; rfl))⟩⟩
