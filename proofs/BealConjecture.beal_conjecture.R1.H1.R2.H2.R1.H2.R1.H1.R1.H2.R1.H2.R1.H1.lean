import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
-- Step BealConjecture.beal_conjecture.R1.H1.R2.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1: combines the child proofs already on main through reduction BealConjecture.beal_conjecture.R1.H1.R2.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.
-- Sources: proofs/BealConjecture.beal_conjecture.R1.H1.R2.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.lean, proofs/BealConjecture.beal_conjecture.R1.H1.R2.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.lean

namespace OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1

private def H1 : Prop :=
  ∀ u v s t : ℕ, 600 < u → u ≤ 900 → 0 < v → v < u → u.Coprime v →
    ¬ 5 ∣ u → ¬ 5 ∣ v → 3 ≤ s → 1381 ≤ t → Odd t → t % 10 = 1 →
    s.Coprime t → u.Coprime s → v.Coprime s → ¬ 5 ∣ t →
    (∀ q : ℕ, q.Prime → q ∣ t → 10 ∣ q - 1) →
    t ^ 3 < 78125 * s ^ 12 → 78125 * s ^ 12 ≤ 16 * t ^ 3 →
    u + v = 25 * s ^ 3 →
    4 * t ^ 3 + 78125 * s ^ 12 = (u ^ 2 + v ^ 2) ^ 2 →
    (Even s → t % 40 = 1) →
    (3 ∣ s → t % 30 = 1) →
    (25 : ℤ) ∣ (t : ℤ) ^ 3 - (v : ℤ) ^ 4 →
    (u ^ 5 + v ^ 5) / (u + v) ≠ 5 * t ^ 3

private def H2 : Prop :=
  ∀ u v s t : ℕ, 900 < u → u ≤ 1200 → 0 < v → v < u → u.Coprime v →
    ¬ 5 ∣ u → ¬ 5 ∣ v → 3 ≤ s → 1381 ≤ t → Odd t → t % 10 = 1 →
    s.Coprime t → u.Coprime s → v.Coprime s → ¬ 5 ∣ t →
    (∀ q : ℕ, q.Prime → q ∣ t → 10 ∣ q - 1) →
    t ^ 3 < 78125 * s ^ 12 → 78125 * s ^ 12 ≤ 16 * t ^ 3 →
    u + v = 25 * s ^ 3 →
    4 * t ^ 3 + 78125 * s ^ 12 = (u ^ 2 + v ^ 2) ^ 2 →
    (Even s → t % 40 = 1) →
    (3 ∣ s → t % 30 = 1) →
    (25 : ℤ) ∣ (t : ℤ) ^ 3 - (v : ℤ) ^ 4 →
    (u ^ 5 + v ^ 5) / (u + v) ≠ 5 * t ^ 3
end OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1

-- From proofs/BealConjecture.beal_conjecture.R1.H1.R2.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.lean
section RollupPart1
namespace Sparks4R2H2_5

private def cbrtGo (n lo hi : ℕ) : ℕ → ℕ
  | 0 => lo
  | fuel + 1 =>
    if hi ≤ lo + 1 then lo
    else
      let mid := (lo + hi) / 2
      if mid * mid * mid ≤ n then cbrtGo n mid hi fuel
      else cbrtGo n lo mid fuel

set_option maxHeartbeats 800000 in
private lemma cbrtGo_spec (n lo hi fuel : ℕ)
    (hlo : lo * lo * lo ≤ n) (hhi : n < hi * hi * hi) (hfuel : hi - lo ≤ 2 ^ fuel) :
    let r := cbrtGo n lo hi fuel
    r * r * r ≤ n ∧ n < (r + 1) * (r + 1) * (r + 1) := by
  induction fuel generalizing lo hi with
  | zero =>
    unfold cbrtGo
    have : hi ≤ lo + 1 := by omega
    refine ⟨hlo, ?_⟩
    have h1 : hi ≤ lo + 1 := this
    have h2 : hi * hi * hi ≤ (lo + 1) * (lo + 1) * (lo + 1) := by
      have := Nat.mul_le_mul h1 h1
      exact Nat.mul_le_mul this h1
    omega
  | succ fuel ih =>
    unfold cbrtGo
    by_cases hstop : hi ≤ lo + 1
    · simp only [hstop, ↓reduceIte]
      refine ⟨hlo, ?_⟩
      have h2 : hi * hi * hi ≤ (lo + 1) * (lo + 1) * (lo + 1) := by
        have := Nat.mul_le_mul hstop hstop
        exact Nat.mul_le_mul this hstop
      omega
    · simp only [hstop, ↓reduceIte]
      set mid := (lo + hi) / 2
      by_cases hmid : mid * mid * mid ≤ n
      · simp only [hmid, ↓reduceIte]
        exact ih mid hi hmid hhi (by
          have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ']
          omega)
      · simp only [hmid, ↓reduceIte]
        exact ih lo mid hlo (by omega) (by
          have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ']
          omega)

private def isNotCube (n bound fuel : ℕ) : Bool :=
  let r := cbrtGo n 0 bound fuel
  r * r * r != n

set_option maxHeartbeats 800000 in
private lemma isNotCube_sound {n bound fuel t : ℕ}
    (h : isNotCube n bound fuel = true)
    (ht : t < bound) (hfuel : bound ≤ 2 ^ fuel)
    (heq : t ^ 3 = n) : False := by
  unfold isNotCube at h
  simp only [bne_iff_ne] at h
  have hhi : n < bound * bound * bound := by
    have hlt : t ^ 3 < bound ^ 3 := Nat.pow_lt_pow_left ht (by omega)
    have h1 : bound ^ 3 = bound * bound * bound := by ring
    omega
  have hspec := cbrtGo_spec n 0 bound fuel (by simp) hhi (by omega)
  set r := cbrtGo n 0 bound fuel
  have hteq : t * t * t = n := by
    have : t ^ 3 = t * t * t := by ring
    omega
  have hreq : r * r * r = r ^ 3 := by ring
  have hr1eq : (r + 1) * (r + 1) * (r + 1) = (r + 1) ^ 3 := by ring
  by_cases htr : t ≤ r
  · rcases eq_or_lt_of_le htr with rfl | hlt
    · exact h hteq
    · have : t ^ 3 < r ^ 3 := Nat.pow_lt_pow_left hlt (by omega)
      omega
  · have : (r + 1) ^ 3 ≤ t ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega

set_option maxHeartbeats 800000 in
private lemma chk_s3 :
    (List.range' 601 74).all (fun u =>
      let v := 675 - u
      let lhs := (u * u + v * v) ^ 2
      if lhs < 78125 * 3 ^ 12 then true
      else
        let diff := lhs - 78125 * 3 ^ 12
        if diff % 4 != 0 then true
        else isNotCube (diff / 4) 16384 14) = true := by decide

set_option maxHeartbeats 800000 in
private lemma chk_s4 :
    (List.range' 801 100).all (fun u =>
      let v := 1600 - u
      let lhs := (u * u + v * v) ^ 2
      if lhs < 78125 * 4 ^ 12 then true
      else
        let diff := lhs - 78125 * 4 ^ 12
        if diff % 4 != 0 then true
        else isNotCube (diff / 4) 16384 14) = true := by decide

set_option maxHeartbeats 800000 in
private lemma finish_s (s a len : ℕ)
    (hchk : (List.range' a len).all (fun u =>
      let v := 25 * s ^ 3 - u
      let lhs := (u * u + v * v) ^ 2
      if lhs < 78125 * s ^ 12 then true
      else
        let diff := lhs - 78125 * s ^ 12
        if diff % 4 != 0 then true
        else isNotCube (diff / 4) 16384 14) = true)
    {u v t : ℕ} (hu1 : a ≤ u) (hu2 : u < a + len)
    (hs4 : s ≤ 4) (huv : u + v = 25 * s ^ 3)
    (heq : 4 * t ^ 3 + 78125 * s ^ 12 = (u ^ 2 + v ^ 2) ^ 2)
    (ht3 : t ^ 3 < 78125 * s ^ 12) : False := by
  have hmem : u ∈ List.range' a len := by
    rw [List.mem_range']; exact ⟨u - a, by omega, by omega⟩
  have h1 := List.all_eq_true.mp hchk u hmem
  have hv_eq : 25 * s ^ 3 - u = v := by omega
  have hsq : u * u + v * v = u ^ 2 + v ^ 2 := by ring
  simp only [hv_eq, hsq] at h1
  have hge : ¬ (u ^ 2 + v ^ 2) ^ 2 < 78125 * s ^ 12 := by omega
  simp only [hge, ↓reduceIte] at h1
  have hdiff : (u ^ 2 + v ^ 2) ^ 2 - 78125 * s ^ 12 = 4 * t ^ 3 := by omega
  rw [hdiff] at h1
  have hmod : (4 * t ^ 3) % 4 = 0 := by omega
  have hdiv : (4 * t ^ 3) / 4 = t ^ 3 := by omega
  simp only [hmod, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hdiv] at h1
  have ht16 : t < 16384 := by
    have hs12 : s ^ 12 ≤ 4 ^ 12 := Nat.pow_le_pow_left hs4 12
    by_contra h
    have : 16384 ≤ t := by omega
    have : 16384 ^ 3 ≤ t ^ 3 := Nat.pow_le_pow_left this 3
    omega
  exact isNotCube_sound h1 ht16 (by decide) rfl

end Sparks4R2H2_5

set_option maxHeartbeats 800000 in
private theorem rollup_child_1 : OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro u v s t hlo hhi _hv0 hvu _hcop _hnu5 _hnv5 hs3 _ht1381 _ht_odd _ht_mod
    _hst _hus _hvs _hnt5 _ht_fac ht3 _hs12 huv heq _hev _h3 _hd25 _hneq
  have hs_ub : s ≤ 4 := by
    by_contra h
    have : 5 ≤ s := by omega
    have : 5 ^ 3 ≤ s ^ 3 := Nat.pow_le_pow_left this 3
    omega
  have hs_cases : s = 3 ∨ s = 4 := by omega
  rcases hs_cases with rfl | rfl
  · exact Sparks4R2H2_5.finish_s 3 601 74 Sparks4R2H2_5.chk_s3 (by omega) (by omega) (by decide) huv heq ht3
  · exact Sparks4R2H2_5.finish_s 4 801 100 Sparks4R2H2_5.chk_s4 (by omega) (by omega) (by decide) huv heq ht3
end RollupPart1

-- From proofs/BealConjecture.beal_conjecture.R1.H1.R2.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.lean
section RollupPart2
theorem p5_s4_check : ∀ i < 300, (901 + i) % 2 = 1 → (901 + i) % 5 ≠ 0 → ∃ q ∈ [27, 7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199, 211, 223, 229], 0 < q ∧ ∀ c < q, (4 * c ^ 3 + 78125 * 4 ^ 12) % q ≠ ((901 + i) ^ 2 + (1600 - (901 + i)) ^ 2) ^ 2 % q := by
  decide +kernel

private theorem rollup_child_2 : OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro u v s t hlo hhi hv hvu hcop h5u h5v hs3 ht1381 htodd ht10 hst hus hvs h5t hprim htlt hcheb hS hnorm hmod40 hmod30 h25 hQ
  have hs4 : s ≤ 4 := by
    by_contra h
    have h5 : 5 ^ 3 ≤ s ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h125 : (5 : ℕ) ^ 3 = 125 := by norm_num
    omega
  have hs : s = 3 ∨ s = 4 := by omega
  rcases hs with rfl | rfl
  · have h675 : (25 : ℕ) * 3 ^ 3 = 675 := by norm_num
    omega
  · have h1600 : (25 : ℕ) * 4 ^ 3 = 1600 := by norm_num
    have hv' : v = 1600 - u := by omega
    subst hv'
    have hu_odd : u % 2 = 1 := by
      by_contra h
      have h2 : u % 2 = 0 := by omega
      have hg := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h2) (by norm_num : 2 ∣ 4)
      rw [Nat.Coprime.gcd_eq_one hus] at hg
      exact absurd hg (by decide)
    have hu5 : u % 5 ≠ 0 := fun h => h5u (Nat.dvd_of_mod_eq_zero h)
    have hc := p5_s4_check (u - 901) (by omega)
    have e2 : 901 + (u - 901) = u := by omega
    rw [e2] at hc
    obtain ⟨q, _hq, hqpos, hall⟩ := hc hu_odd hu5
    exact hall (t % q) (Nat.mod_lt _ hqpos) (by
      rw [← hnorm]
      exact (((Nat.mod_modEq t q).pow 3).mul_left 4).add_right _)
end RollupPart2

section RollupReduction

private theorem rollup_reduce : OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 → OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 → OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 u v s t hlo hhi
  by_cases h : u ≤ 900
  · exact h1 u v s t hlo h
  · exact h2 u v s t (Nat.lt_of_not_ge h) hhi
end RollupReduction

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := rollup_reduce rollup_child_1 rollup_child_2
