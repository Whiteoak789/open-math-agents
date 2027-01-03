import OMAReductions.R_oeis_a350545_R1_H1_R1_H2_R2_H2_R1

open OMA.S_oeis_a350545
open OMA.R_oeis_a350545_R1_H1_R1_H2_R2

private lemma cfState_step {k s i m d a rem m' d' : ℕ}
    (hs : k.sqrt = s)
    (hi : cfState k i = (m, d))
    (hd : 0 < d)
    (hdiv : s + m = d * a + rem) (hrem : rem < d)
    (hm : m' + m = d * a)
    (hd' : d * d' + m' * m' = k) :
    cfState k (i + 1) = (m', d') := by
  simp only [cfState, hi, hs]
  have ha : (s + m) / d = a := by
    rw [hdiv, Nat.mul_add_div hd, Nat.div_eq_of_lt hrem, add_zero]
  have hm' : d * a - m = m' := by omega
  rw [ha, hm']
  have hsub : k - m' * m' = d * d' := by omega
  rw [hsub, Nat.mul_div_cancel_left d' hd]

private lemma cfState_next_sum {k r : ℕ} (hn : ¬ IsSquare k) :
    (cfState k (r + 1)).1 + (cfState k r).1 =
      (cfState k r).2 * ((k.sqrt + (cfState k r).1) / (cfState k r).2) := by
  rcases state_bound hn r with ⟨hd_pos, hm_le, hd_le, _, _, _⟩
  set s := k.sqrt
  set m := (cfState k r).1
  set d := (cfState k r).2
  set a := (s + m) / d
  have hdiv : d * a + (s + m) % d = s + m := Nat.div_add_mod (s + m) d
  have hmod : (s + m) % d < d := Nat.mod_lt (s + m) hd_pos
  have ha_pos : 1 ≤ a := Nat.div_pos hd_le hd_pos
  have hm_le_da : m ≤ d * a := by
    by_cases hds : d ≤ s
    · omega
    · have h1 : d * 1 ≤ d * a := Nat.mul_le_mul_left d ha_pos
      omega
  change d * a - m + m = d * a
  omega

private lemma sqrt_lt_m_add_d {k r : ℕ} (hn : ¬ IsSquare k) (hr : 1 ≤ r) :
    k.sqrt < (cfState k r).1 + (cfState k r).2 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  rcases state_bound hn j with ⟨hd0_pos, hm0_le, hd0_le, _, _, _⟩
  rcases state_bound hn (j + 1) with ⟨_, hm1_le, _, _, _, hprod⟩
  have hprod' := hprod (Nat.succ_pos j)
  simp only [Nat.add_sub_cancel] at hprod'
  have hsum := cfState_next_sum (r := j) hn
  set s := k.sqrt
  set m0 := (cfState k j).1
  set d0 := (cfState k j).2
  set a0 := (s + m0) / d0
  set m1 := (cfState k (j + 1)).1
  set d1 := (cfState k (j + 1)).2
  have ha0 : 1 ≤ a0 := Nat.div_pos hd0_le hd0_pos
  have hd0_le_sm1 : d0 ≤ s + m1 := by
    by_cases ha1 : a0 = 1
    · rw [ha1, mul_one] at hsum; omega
    · have ha2 : 2 ≤ a0 := by omega
      have h2 : d0 * 2 ≤ d0 * a0 := Nat.mul_le_mul_left d0 ha2
      omega
  have hsq_lt : s * s < k := lt_of_le_of_ne (Nat.sqrt_le k) (fun h => hn ⟨s, h.symm⟩)
  by_contra hle
  push Not at hle
  have h1 : d1 * d0 ≤ d1 * (s + m1) := Nat.mul_le_mul_left d1 hd0_le_sm1
  nlinarith

private lemma midpoint_return {k M : ℕ} (hn : ¬ IsSquare k)
    (hmid : (cfState k (M + 1)).2 = (cfState k M).2) :
    (cfState k (2 * M + 1)).2 = 1 := by
  have hsym : ∀ j ≤ M,
      (cfState k (M + 1 + j)).2 = (cfState k (M - j)).2 ∧
      (cfState k (M + 1 + j)).1 = (cfState k (M + 1 - j)).1 := by
    intro j
    induction j with
    | zero =>
      intro _
      exact ⟨hmid, rfl⟩
    | succ j ih =>
      intro hj
      obtain ⟨hd_eq, hm_eq⟩ := ih (by omega)
      set r := M - j
      have hr : 1 ≤ r := by omega
      have hr1 : M + 1 - j = r + 1 := by omega
      have hrm1 : M - (j + 1) = r - 1 := by omega
      have hr0 : M + 1 - (j + 1) = r := by omega
      rw [hr1] at hm_eq
      rcases state_bound hn r with ⟨hdr_pos, hmr_le, _, _, _, hprod⟩
      have hprod' := hprod (by omega)
      have hlt := sqrt_lt_m_add_d hn hr
      have hsum := cfState_next_sum (r := r) hn
      have hstate : cfState k (M + 1 + j) = ((cfState k (r + 1)).1, (cfState k r).2) :=
        Prod.ext hm_eq hd_eq
      have hstep : cfState k (M + 1 + j + 1) = ((cfState k r).1, (cfState k (r - 1)).2) := by
        refine cfState_step rfl hstate hdr_pos (a := (k.sqrt + (cfState k r).1) / (cfState k r).2)
          (rem := k.sqrt - (cfState k r).1) ?_ ?_ ?_ ?_
        · omega
        · omega
        · omega
        · exact hprod'
      have hidx : M + 1 + (j + 1) = M + 1 + j + 1 := by omega
      rw [hidx, hstep, hrm1, hr0]
      exact ⟨rfl, rfl⟩
  have hfin := (hsym M le_rfl).1
  have h2m : M + 1 + M = 2 * M + 1 := by omega
  rw [h2m, Nat.sub_self] at hfin
  simpa [cfState] using hfin

private lemma step_3_up {c e s_off N u v i : ℕ}
    (hce : c * e = 3) (hsoff : s_off ≤ 1)
    (huv : u * v = N) (hu : 4 ≤ u) (hv : 4 ≤ v) (hv2 : 2 ∣ v) (hlt : u < v)
    (hs : ((c * N + e) ^ 2 + 4 * N).sqrt = c * N + e + s_off)
    (hi : cfState ((c * N + e) ^ 2 + 4 * N) i = (c * N - 2 * u - e, 4 * u)) :
    cfState ((c * N + e) ^ 2 + 4 * N) (i + 3) = (c * N - 2 * v + e, 4 * v) := by
  set k := (c * N + e) ^ 2 + 4 * N
  set s := c * N + e + s_off
  have hc1 : 1 ≤ c := by
    by_contra hc0; have : c = 0 := by omega
    rw [this, zero_mul] at hce; omega
  have he3 : e ≤ 3 := by
    have : 1 * e ≤ c * e := Nat.mul_le_mul_right e hc1
    omega
  have h4v : 4 * v ≤ N := by nlinarith
  have h4u : 4 * u ≤ N := by nlinarith
  have hN_le : N ≤ c * N := Nat.le_mul_of_pos_left N (by omega)
  have huv_add : u + v + 8 ≤ N := by nlinarith
  obtain ⟨v2, hv_eq⟩ := hv2
  have hv2_ge : 2 ≤ v2 := by omega
  have huv_z : (u : ℤ) * (v : ℤ) = (N : ℤ) := by exact_mod_cast huv
  have hstep1 : cfState k (i + 1) = (c * N - 2 * u + e, c * N + v - u + e) := by
    refine cfState_step hs hi (by omega) (a := c * v2 - 1) (rem := 2 * u + s_off) ?_ ?_ ?_ ?_
    · have h1 : 4 * u * (c * v2 - 1) + 4 * u = 4 * u * (c * v2) := by
        have : 1 ≤ c * v2 := by nlinarith
        zify [this]; ring
      have h2 : 4 * u * (c * v2) = 2 * (c * N) := by rw [← huv, hv_eq]; ring
      omega
    · omega
    · have h1 : 4 * u * (c * v2 - 1) + 4 * u = 4 * u * (c * v2) := by
        have : 1 ≤ c * v2 := by nlinarith
        zify [this]; ring
      have h2 : 4 * u * (c * v2) = 2 * (c * N) := by rw [← huv, hv_eq]; ring
      omega
    · have hle1 : 2 * u ≤ c * N := by omega
      have hle2 : u ≤ c * N + v := by omega
      dsimp only [k]
      zify [hle1, hle2]
      linear_combination 4 * huv_z
  have hstep2 : cfState k (i + 1 + 1) = (v + u, c * N - v + u + e) := by
    refine cfState_step hs hstep1 (by omega) (a := 1) (rem := c * N - v - u + e + s_off) ?_ ?_ ?_ ?_
    · omega
    · omega
    · omega
    · have hle1 : u ≤ c * N + v := by omega
      have hle2 : v ≤ c * N := by omega
      dsimp only [k]
      zify [hle1, hle2]
      linear_combination 4 * huv_z
  have hstep3 : cfState k (i + 1 + 1 + 1) = (c * N - 2 * v + e, 4 * v) := by
    refine cfState_step hs hstep2 (by omega) (a := 1) (rem := 2 * v + s_off) ?_ ?_ ?_ ?_
    · omega
    · omega
    · omega
    · have hle1 : v ≤ c * N := by omega
      have hle2 : 2 * v ≤ c * N := by omega
      dsimp only [k]
      zify [hle1, hle2]
      linear_combination 4 * huv_z
  simpa [Nat.add_assoc] using hstep3

private lemma step_3_down {c e s_off N u v i : ℕ}
    (hce : c * e = 3) (hsoff : s_off ≤ 1)
    (huv : u * v = N) (hu : 4 ≤ u) (hu2 : 2 ∣ u) (hlt : 4 * u < v)
    (hs : ((c * N + e) ^ 2 + 4 * N).sqrt = c * N + e + s_off)
    (hi : cfState ((c * N + e) ^ 2 + 4 * N) i = (c * N - 2 * v + e, 4 * v)) :
    cfState ((c * N + e) ^ 2 + 4 * N) (i + 3) = (c * N - 8 * u - e, 16 * u) := by
  set k := (c * N + e) ^ 2 + 4 * N
  set s := c * N + e + s_off
  have hc1 : 1 ≤ c := by
    by_contra hc0; have : c = 0 := by omega
    rw [this, zero_mul] at hce; omega
  have he3 : e ≤ 3 := by
    have : 1 * e ≤ c * e := Nat.mul_le_mul_right e hc1
    omega
  have h4v : 4 * v ≤ N := by nlinarith
  have hN_le : N ≤ c * N := Nat.le_mul_of_pos_left N (by omega)
  obtain ⟨u2, hu_eq⟩ := hu2
  have hu2_ge : 2 ≤ u2 := by omega
  have hce_z : (c : ℤ) * (e : ℤ) = 3 := by exact_mod_cast hce
  have huv_z : (u : ℤ) * (v : ℤ) = (N : ℤ) := by exact_mod_cast huv
  have hstep1 : cfState k (i + 1) = (c * N - 2 * v - e, c * N + 4 * u - v - e) := by
    refine cfState_step hs hi (by omega) (a := c * u2 - 1) (rem := 2 * v + 2 * e + s_off) ?_ ?_ ?_ ?_
    · have h1 : 4 * v * (c * u2 - 1) + 4 * v = 4 * v * (c * u2) := by
        have : 1 ≤ c * u2 := by nlinarith
        zify [this]; ring
      have h2 : 4 * v * (c * u2) = 2 * (c * N) := by rw [← huv, hu_eq]; ring
      omega
    · omega
    · have h1 : 4 * v * (c * u2 - 1) + 4 * v = 4 * v * (c * u2) := by
        have : 1 ≤ c * u2 := by nlinarith
        zify [this]; ring
      have h2 : 4 * v * (c * u2) = 2 * (c * N) := by rw [← huv, hu_eq]; ring
      omega
    · have hle1 : 2 * v ≤ c * N := by omega
      have hle2 : e ≤ c * N - 2 * v := by omega
      have hle3 : v ≤ c * N + 4 * u := by omega
      have hle4 : e ≤ c * N + 4 * u - v := by omega
      dsimp only [k]
      zify [hle1, hle2, hle3, hle4]
      linear_combination -4 * (N : ℤ) * hce_z + 16 * huv_z
  have hstep2 : cfState k (i + 1 + 1) = (4 * u + v, c * N - 4 * u + v - e) := by
    refine cfState_step hs hstep1 (by omega) (a := 1) (rem := c * N - 4 * u - v + e + s_off) ?_ ?_ ?_ ?_
    · omega
    · omega
    · omega
    · have hle1 : v ≤ c * N + 4 * u := by omega
      have hle2 : e ≤ c * N + 4 * u - v := by omega
      have hle3 : 4 * u ≤ c * N := by omega
      have hle4 : e ≤ c * N - 4 * u + v := by omega
      dsimp only [k]
      zify [hle1, hle2, hle3, hle4]
      linear_combination -4 * (N : ℤ) * hce_z + 16 * huv_z
  have hstep3 : cfState k (i + 1 + 1 + 1) = (c * N - 8 * u - e, 16 * u) := by
    refine cfState_step hs hstep2 (by omega) (a := 1) (rem := 8 * u + 2 * e + s_off) ?_ ?_ ?_ ?_
    · omega
    · omega
    · omega
    · have hle1 : 4 * u ≤ c * N := by omega
      have hle2 : e ≤ c * N - 4 * u + v := by omega
      have hle3 : 8 * u ≤ c * N := by omega
      have hle4 : e ≤ c * N - 8 * u := by omega
      dsimp only [k]
      zify [hle1, hle2, hle3, hle4]
      linear_combination -4 * (N : ℤ) * hce_z + 16 * huv_z
  simpa [Nat.add_assoc] using hstep3

private lemma mid_even {c e s_off N u i : ℕ}
    (hce : c * e = 3) (hsoff : s_off ≤ 1)
    (huv : u * u = N) (hu : 4 ≤ u) (hu2 : 2 ∣ u)
    (hs : ((c * N + e) ^ 2 + 4 * N).sqrt = c * N + e + s_off)
    (hi : cfState ((c * N + e) ^ 2 + 4 * N) i = (c * N - 2 * u - e, 4 * u)) :
    (cfState ((c * N + e) ^ 2 + 4 * N) (i + 2)).2 =
      (cfState ((c * N + e) ^ 2 + 4 * N) (i + 1)).2 := by
  set k := (c * N + e) ^ 2 + 4 * N
  have hc1 : 1 ≤ c := by
    by_contra hc0; have : c = 0 := by omega
    rw [this, zero_mul] at hce; omega
  have he3 : e ≤ 3 := by
    have : 1 * e ≤ c * e := Nat.mul_le_mul_right e hc1
    omega
  have h4u : 4 * u ≤ N := by nlinarith
  have hN_le : N ≤ c * N := Nat.le_mul_of_pos_left N (by omega)
  obtain ⟨u2, hu_eq⟩ := hu2
  have hu2_ge : 2 ≤ u2 := by omega
  have huv_z : (u : ℤ) * (u : ℤ) = (N : ℤ) := by exact_mod_cast huv
  have hstep1 : cfState k (i + 1) = (c * N - 2 * u + e, c * N + e) := by
    refine cfState_step hs hi (by omega) (a := c * u2 - 1) (rem := 2 * u + s_off) ?_ ?_ ?_ ?_
    · have h1 : 4 * u * (c * u2 - 1) + 4 * u = 4 * u * (c * u2) := by
        have : 1 ≤ c * u2 := by nlinarith
        zify [this]; ring
      have h2 : 4 * u * (c * u2) = 2 * (c * N) := by rw [← huv, hu_eq]; ring
      omega
    · omega
    · have h1 : 4 * u * (c * u2 - 1) + 4 * u = 4 * u * (c * u2) := by
        have : 1 ≤ c * u2 := by nlinarith
        zify [this]; ring
      have h2 : 4 * u * (c * u2) = 2 * (c * N) := by rw [← huv, hu_eq]; ring
      omega
    · have hle1 : 2 * u ≤ c * N := by omega
      dsimp only [k]
      zify [hle1]
      linear_combination 4 * huv_z
  have hstep2 : cfState k (i + 1 + 1) = (2 * u, c * N + e) := by
    refine cfState_step hs hstep1 (by omega) (a := 1) (rem := c * N - 2 * u + e + s_off) ?_ ?_ ?_ ?_
    · omega
    · omega
    · omega
    · dsimp only [k]
      zify
      linear_combination 4 * huv_z
  rw [show i + 2 = i + 1 + 1 by omega, hstep1, hstep2]

private lemma mid_odd {c e s_off N u v i : ℕ}
    (hce : c * e = 3) (hsoff : s_off ≤ 1)
    (huv : u * v = N) (hu : 4 ≤ u) (hu2 : 2 ∣ u) (h4u : 4 * u = v)
    (hs : ((c * N + e) ^ 2 + 4 * N).sqrt = c * N + e + s_off)
    (hi : cfState ((c * N + e) ^ 2 + 4 * N) i = (c * N - 2 * v + e, 4 * v)) :
    (cfState ((c * N + e) ^ 2 + 4 * N) (i + 2)).2 =
      (cfState ((c * N + e) ^ 2 + 4 * N) (i + 1)).2 := by
  set k := (c * N + e) ^ 2 + 4 * N
  have hc1 : 1 ≤ c := by
    by_contra hc0; have : c = 0 := by omega
    rw [this, zero_mul] at hce; omega
  have he3 : e ≤ 3 := by
    have : 1 * e ≤ c * e := Nat.mul_le_mul_right e hc1
    omega
  have h4v : 4 * v ≤ N := by nlinarith
  have hN_le : N ≤ c * N := Nat.le_mul_of_pos_left N (by omega)
  obtain ⟨u2, hu_eq⟩ := hu2
  have hu2_ge : 2 ≤ u2 := by omega
  have hce_z : (c : ℤ) * (e : ℤ) = 3 := by exact_mod_cast hce
  have huv_z : (u : ℤ) * (v : ℤ) = (N : ℤ) := by exact_mod_cast huv
  have h4u_z : 4 * (u : ℤ) = (v : ℤ) := by exact_mod_cast h4u
  have hstep1 : cfState k (i + 1) = (c * N - 2 * v - e, c * N - e) := by
    refine cfState_step hs hi (by omega) (a := c * u2 - 1) (rem := 2 * v + 2 * e + s_off) ?_ ?_ ?_ ?_
    · have h1 : 4 * v * (c * u2 - 1) + 4 * v = 4 * v * (c * u2) := by
        have : 1 ≤ c * u2 := by nlinarith
        zify [this]; ring
      have h2 : 4 * v * (c * u2) = 2 * (c * N) := by rw [← huv, hu_eq]; ring
      omega
    · omega
    · have h1 : 4 * v * (c * u2 - 1) + 4 * v = 4 * v * (c * u2) := by
        have : 1 ≤ c * u2 := by nlinarith
        zify [this]; ring
      have h2 : 4 * v * (c * u2) = 2 * (c * N) := by rw [← huv, hu_eq]; ring
      omega
    · have hle1 : 2 * v ≤ c * N := by omega
      have hle2 : e ≤ c * N - 2 * v := by omega
      have hle3 : e ≤ c * N := by omega
      dsimp only [k]
      zify [hle1, hle2, hle3]
      linear_combination -4 * (N : ℤ) * hce_z + 16 * huv_z - 4 * (v : ℤ) * h4u_z
  have hstep2 : cfState k (i + 1 + 1) = (2 * v, c * N - e) := by
    refine cfState_step hs hstep1 (by omega) (a := 1) (rem := c * N - 2 * v + e + s_off) ?_ ?_ ?_ ?_
    · omega
    · omega
    · omega
    · have hle3 : e ≤ c * N := by omega
      dsimp only [k]
      zify [hle3]
      linear_combination -4 * (N : ℤ) * hce_z + 16 * huv_z - 4 * (v : ℤ) * h4u_z
  rw [show i + 2 = i + 1 + 1 by omega, hstep1, hstep2]

private lemma loop_reach {c e s_off t init_idx : ℕ}
    (hce : c * e = 3) (hsoff : s_off ≤ 1) (ht : 3 ≤ t)
    (hs : ((c * 4 ^ t + e) ^ 2 + 4 * 4 ^ t).sqrt = c * 4 ^ t + e + s_off)
    (hinit : cfState ((c * 4 ^ t + e) ^ 2 + 4 * 4 ^ t) init_idx = (c * 4 ^ t - 8 - e, 16)) :
    ∀ j, 2 * j + 2 ≤ t →
      cfState ((c * 4 ^ t + e) ^ 2 + 4 * 4 ^ t) (init_idx + 6 * j) =
        (c * 4 ^ t - 2 * 4 ^ (j + 1) - e, 4 * 4 ^ (j + 1)) := by
  intro j
  induction j with
  | zero =>
    intro _
    simpa using hinit
  | succ j ih =>
    intro hj
    have hprev := ih (by omega)
    set u := 4 ^ (j + 1)
    set v := 4 ^ (t - 1 - j)
    have huv : u * v = 4 ^ t := by
      rw [← pow_add]
      congr 1; omega
    have hu : 4 ≤ u := by
      have : 4 ^ 1 ≤ 4 ^ (j + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      simpa using this
    have hu2 : 2 ∣ u := by
      use 2 * 4 ^ j
      show 4 ^ (j + 1) = 2 * (2 * 4 ^ j)
      rw [pow_succ]; ring
    have hv : 4 ≤ v := by
      have : 4 ^ 1 ≤ 4 ^ (t - 1 - j) := Nat.pow_le_pow_right (by decide) (by omega)
      simpa using this
    have hv2 : 2 ∣ v := by
      have hpos : 1 ≤ t - 1 - j := by omega
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hpos
      use 2 * 4 ^ m
      show 4 ^ (t - 1 - j) = 2 * (2 * 4 ^ m)
      rw [hm, pow_succ]; ring
    have h4u_lt_v : 4 * u < v := by
      have h1 : 4 * u = 4 ^ (j + 2) := by show 4 * 4 ^ (j + 1) = 4 ^ (j + 2); ring
      rw [h1]
      exact Nat.pow_lt_pow_right (by decide) (by omega)
    have hmid1 := step_3_up hce hsoff huv hu hv hv2 (by omega) hs hprev
    have hmid2 := step_3_down hce hsoff huv hu hu2 h4u_lt_v hs hmid1
    have hidx : init_idx + 6 * (j + 1) = init_idx + 6 * j + 3 + 3 := by omega
    rw [hidx, hmid2]
    have hpow : 4 ^ (j + 1 + 1) = 4 * u := by
      show 4 ^ (j + 2) = 4 * 4 ^ (j + 1)
      rw [pow_succ']
    rw [hpow]
    ext <;> dsimp <;> omega

private lemma reach_midpoint {c e s_off t init_idx : ℕ}
    (hce : c * e = 3) (hsoff : s_off ≤ 1) (ht : 3 ≤ t)
    (hs : ((c * 4 ^ t + e) ^ 2 + 4 * 4 ^ t).sqrt = c * 4 ^ t + e + s_off)
    (hinit : cfState ((c * 4 ^ t + e) ^ 2 + 4 * 4 ^ t) init_idx = (c * 4 ^ t - 8 - e, 16)) :
    (cfState ((c * 4 ^ t + e) ^ 2 + 4 * 4 ^ t) (init_idx + 3 * t - 5 + 1)).2 =
      (cfState ((c * 4 ^ t + e) ^ 2 + 4 * 4 ^ t) (init_idx + 3 * t - 5)).2 := by
  have hloop := loop_reach hce hsoff ht hs hinit
  rcases Nat.even_or_odd t with ⟨q, hq⟩ | ⟨q, hq⟩
  · have hq2 : 2 ≤ q := by omega
    have hst := hloop (q - 1) (by omega)
    have hpow : 4 ^ (q - 1 + 1) = 4 ^ q := by congr 1; omega
    rw [hpow] at hst
    have hu : 4 ≤ 4 ^ q := by
      have : 4 ^ 1 ≤ 4 ^ q := Nat.pow_le_pow_right (by decide) (by omega)
      simpa using this
    have hu2 : 2 ∣ 4 ^ q := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ q by omega)
      use 2 * 4 ^ m; rw [hm, pow_succ]; ring
    have huv : 4 ^ q * 4 ^ q = 4 ^ t := by rw [← pow_add]; congr 1; omega
    have hmid := mid_even hce hsoff huv hu hu2 hs hst
    have h1 : init_idx + 6 * (q - 1) + 2 = init_idx + 3 * t - 5 + 1 := by omega
    have h2 : init_idx + 6 * (q - 1) + 1 = init_idx + 3 * t - 5 := by omega
    rwa [h1, h2] at hmid
  · have hq1 : 1 ≤ q := by omega
    have hst := hloop (q - 1) (by omega)
    have hpow : 4 ^ (q - 1 + 1) = 4 ^ q := by congr 1; omega
    rw [hpow] at hst
    set u := 4 ^ q
    set v := 4 ^ (q + 1)
    have hu : 4 ≤ u := by
      have : 4 ^ 1 ≤ 4 ^ q := Nat.pow_le_pow_right (by decide) (by omega)
      simpa using this
    have hu2 : 2 ∣ u := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hq1
      use 2 * 4 ^ m; show 4 ^ q = 2 * (2 * 4 ^ m); rw [hm, pow_succ]; ring
    have hv : 4 ≤ v := by
      have : 4 ^ 1 ≤ 4 ^ (q + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      simpa using this
    have hv2 : 2 ∣ v := by
      use 2 * 4 ^ q; show 4 ^ (q + 1) = 2 * (2 * 4 ^ q); rw [pow_succ]; ring
    have h4u : 4 * u = v := by show 4 * 4 ^ q = 4 ^ (q + 1); rw [pow_succ']
    have huv : u * v = 4 ^ t := by rw [← pow_add]; congr 1; omega
    have hup := step_3_up hce hsoff huv hu hv hv2 (by omega) hs hst
    have hmid := mid_odd hce hsoff huv hu hu2 h4u hs hup
    have h1 : init_idx + 6 * (q - 1) + 3 + 2 = init_idx + 3 * t - 5 + 1 := by omega
    have h2 : init_idx + 6 * (q - 1) + 3 + 1 = init_idx + 3 * t - 5 := by omega
    rwa [h1, h2] at hmid

private lemma family1_period {t p : ℕ} (ht : 3 ≤ t) (hp : p.Prime) (hpeq : 6 * t - 5 = p) :
    let k := (4 ^ t + 3) ^ 2 + 4 * 4 ^ t
    ¬ IsSquare k ∧ period k = p := by
  intro k
  set N := 4 ^ t
  have hN : 64 ≤ N := by
    have : 4 ^ 3 ≤ 4 ^ t := Nat.pow_le_pow_right (by decide) ht
    simpa using this
  have hk_eq : k = (N + 4) * (N + 4) + (2 * N - 7) := by
    show (N + 3) ^ 2 + 4 * N = (N + 4) * (N + 4) + (2 * N - 7)
    have hle : 7 ≤ 2 * N := by omega
    zify [hle]; ring
  have hr_pos : 0 < 2 * N - 7 := by omega
  have hr_le : 2 * N - 7 ≤ (N + 4) + (N + 4) := by omega
  have hnsq : ¬ IsSquare k := by rw [hk_eq]; exact nonsquare_remainder hr_pos hr_le
  have hs : k.sqrt = N + 4 := by rw [hk_eq]; exact Nat.sqrt_add_eq (N + 4) hr_le
  have hs' : ((1 * N + 3) ^ 2 + 4 * N).sqrt = 1 * N + 3 + 1 := by simpa [k] using hs
  have hstep1 : cfState k 1 = (N + 4, 2 * N - 7) := by
    refine cfState_step hs (show cfState k 0 = (0, 1) from rfl) (by decide)
      (a := N + 4) (rem := 0) (by omega) (by decide) (by omega) ?_
    rw [hk_eq]; ring
  have hstep2 : cfState k 2 = (N - 11, 16) := by
    refine cfState_step hs hstep1 (by omega) (a := 1) (rem := 15) (by omega) (by omega) (by omega) ?_
    have hle1 : 7 ≤ 2 * N := by omega
    have hle2 : 11 ≤ N := by omega
    show (2 * N - 7) * 16 + (N - 11) * (N - 11) = (N + 3) ^ 2 + 4 * N
    zify [hle1, hle2]; ring
  have hinit : cfState ((1 * N + 3) ^ 2 + 4 * N) 2 = (1 * N - 8 - 3, 16) := by
    simpa [k, show N - 8 - 3 = N - 11 by omega] using hstep2
  have hmid := reach_midpoint (c := 1) (e := 3) (s_off := 1) (t := t) (init_idx := 2)
    (by decide) (by decide) ht hs' hinit
  have hmid' : (cfState k (3 * t - 3 + 1)).2 = (cfState k (3 * t - 3)).2 := by
    simpa [k, show 2 + 3 * t - 5 = 3 * t - 3 by omega] using hmid
  have hret := midpoint_return hnsq hmid'
  have h2m : 2 * (3 * t - 3) + 1 = p := by omega
  rw [h2m] at hret
  refine ⟨hnsq, (prime_test k p hp).mpr ⟨?_, hret⟩⟩
  rw [hstep1]
  omega

private lemma family2_period {t p : ℕ} (ht : 3 ≤ t) (hp : p.Prime) (hpeq : 6 * t - 1 = p) :
    let k := (3 * 4 ^ t + 1) ^ 2 + 4 * 4 ^ t
    ¬ IsSquare k ∧ period k = p := by
  intro k
  set N := 4 ^ t
  have hN : 64 ≤ N := by
    have : 4 ^ 3 ≤ 4 ^ t := Nat.pow_le_pow_right (by decide) ht
    simpa using this
  have hk_eq : k = (3 * N + 1) * (3 * N + 1) + 4 * N := by
    show (3 * N + 1) ^ 2 + 4 * N = (3 * N + 1) * (3 * N + 1) + 4 * N
    ring
  have hr_pos : 0 < 4 * N := by omega
  have hr_le : 4 * N ≤ (3 * N + 1) + (3 * N + 1) := by omega
  have hnsq : ¬ IsSquare k := by rw [hk_eq]; exact nonsquare_remainder hr_pos hr_le
  have hs : k.sqrt = 3 * N + 1 := by rw [hk_eq]; exact Nat.sqrt_add_eq (3 * N + 1) hr_le
  have hs' : ((3 * N + 1) ^ 2 + 4 * N).sqrt = 3 * N + 1 + 0 := by simpa [k] using hs
  have hstep1 : cfState k 1 = (3 * N + 1, 4 * N) := by
    refine cfState_step hs (show cfState k 0 = (0, 1) from rfl) (by decide)
      (a := 3 * N + 1) (rem := 0) (by omega) (by decide) (by omega) ?_
    rw [hk_eq]; ring
  have hstep2 : cfState k 2 = (N - 1, 2 * N + 3) := by
    refine cfState_step hs hstep1 (by omega) (a := 1) (rem := 2 * N + 2) (by omega) (by omega) (by omega) ?_
    have hle1 : 1 ≤ N := by omega
    show 4 * N * (2 * N + 3) + (N - 1) * (N - 1) = (3 * N + 1) ^ 2 + 4 * N
    zify [hle1]; ring
  have hstep3 : cfState k 3 = (N + 4, 4 * N - 5) := by
    refine cfState_step hs hstep2 (by omega) (a := 1) (rem := 2 * N - 3) (by omega) (by omega) (by omega) ?_
    have hle1 : 5 ≤ 4 * N := by omega
    show (2 * N + 3) * (4 * N - 5) + (N + 4) * (N + 4) = (3 * N + 1) ^ 2 + 4 * N
    zify [hle1]; ring
  have hstep4 : cfState k 4 = (3 * N - 9, 16) := by
    refine cfState_step hs hstep3 (by omega) (a := 1) (rem := 10) (by omega) (by omega) (by omega) ?_
    have hle1 : 5 ≤ 4 * N := by omega
    have hle2 : 9 ≤ 3 * N := by omega
    show (4 * N - 5) * 16 + (3 * N - 9) * (3 * N - 9) = (3 * N + 1) ^ 2 + 4 * N
    zify [hle1, hle2]; ring
  have hinit : cfState ((3 * N + 1) ^ 2 + 4 * N) 4 = (3 * N - 8 - 1, 16) := by
    simpa [k, show 3 * N - 8 - 1 = 3 * N - 9 by omega] using hstep4
  have hmid := reach_midpoint (c := 3) (e := 1) (s_off := 0) (t := t) (init_idx := 4)
    (by decide) (by decide) ht hs' hinit
  have hmid' : (cfState k (3 * t - 1 + 1)).2 = (cfState k (3 * t - 1)).2 := by
    simpa [k, show 4 + 3 * t - 5 = 3 * t - 1 by omega] using hmid
  have hret := midpoint_return hnsq hmid'
  have h2m : 2 * (3 * t - 1) + 1 = p := by omega
  rw [h2m] at hret
  refine ⟨hnsq, (prime_test k p hp).mpr ⟨?_, hret⟩⟩
  rw [hstep1]
  omega

private lemma fib_step6 {n : ℕ} (hn : 2 ≤ n) : 17 * Nat.fib n ≤ Nat.fib (n + 6) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hmono : Nat.fib m ≤ Nat.fib (m + 1) := Nat.fib_mono (by omega)
  have h2 : Nat.fib (m + 2) = Nat.fib m + Nat.fib (m + 1) := Nat.fib_add_two
  have h3 : Nat.fib (m + 3) = Nat.fib (m + 1) + Nat.fib (m + 2) := Nat.fib_add_two
  have h4 : Nat.fib (m + 4) = Nat.fib (m + 2) + Nat.fib (m + 3) := Nat.fib_add_two
  have h5 : Nat.fib (m + 5) = Nat.fib (m + 3) + Nat.fib (m + 4) := Nat.fib_add_two
  have h6 : Nat.fib (m + 6) = Nat.fib (m + 4) + Nat.fib (m + 5) := Nat.fib_add_two
  have h7 : Nat.fib (m + 7) = Nat.fib (m + 5) + Nat.fib (m + 6) := Nat.fib_add_two
  have h8 : Nat.fib (m + 8) = Nat.fib (m + 6) + Nat.fib (m + 7) := Nat.fib_add_two
  rw [show m + 2 + 6 = m + 8 by omega]
  omega

private lemma fib_mul_pow17 (k n : ℕ) (hn : 2 ≤ n) :
    17 ^ k * Nat.fib n ≤ Nat.fib (n + 6 * k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := fib_step6 (n := n + 6 * k) (by omega)
    have h2 : 17 * (17 ^ k * Nat.fib n) ≤ 17 * Nat.fib (n + 6 * k) :=
      Nat.mul_le_mul_left 17 ih
    have h3 : 17 ^ (k + 1) * Nat.fib n = 17 * (17 ^ k * Nat.fib n) := by
      rw [pow_succ']; ring
    rw [show n + 6 * (k + 1) = n + 6 * k + 6 by omega]
    omega

private lemma bound_10_pow16_lt_fib {t : ℕ} (ht : 94 ≤ t) :
    10 * 16 ^ t < 2 * Nat.fib (6 * t - 7) := by
  have hbase : 16 ^ 94 < 17 ^ 92 := by norm_num
  have hpow : 16 ^ t < 17 ^ (t - 2) := by
    have h1 : 16 ^ t = 16 ^ 94 * 16 ^ (t - 94) := by rw [← pow_add]; congr 1; omega
    have h2 : 17 ^ (t - 2) = 17 ^ 92 * 17 ^ (t - 94) := by rw [← pow_add]; congr 1; omega
    have h3 : 16 ^ (t - 94) ≤ 17 ^ (t - 94) := Nat.pow_le_pow_left (by decide) _
    have h4 : 0 < 16 ^ (t - 94) := by positivity
    rw [h1, h2]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hbase h4) (Nat.mul_le_mul_left _ h3)
  have hfib := fib_mul_pow17 (t - 2) 5 (by decide)
  have hf5 : Nat.fib 5 = 5 := by decide
  rw [hf5, show 5 + 6 * (t - 2) = 6 * t - 7 by omega] at hfib
  omega

theorem OMA.solution : OMA.R_oeis_a350545_R1_H1_R1_H2_R2_H2_R1.H2 := by
  intro p hp hgt
  have hnot2 : ¬ 2 ∣ p := by
    intro hd
    rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega
  have hnot3 : ¬ 3 ∣ p := by
    intro hd
    rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega
  have hmod6 : p % 6 = 1 ∨ p % 6 = 5 := by omega
  rcases hmod6 with h1 | h5
  · set t := (p + 5) / 6
    have ht : 94 ≤ t := by omega
    have hpeq : 6 * t - 5 = p := by omega
    obtain ⟨hnsq, hper⟩ := family1_period (by omega : 3 ≤ t) hp hpeq
    refine ⟨(4 ^ t + 3) ^ 2 + 4 * 4 ^ t, hnsq, hper, ?_⟩
    have hN : 64 ≤ 4 ^ t := by
      have : 4 ^ 3 ≤ 4 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
      simpa using this
    have hsq : 4 ^ t * 4 ^ t = 16 ^ t := by rw [← mul_pow]; norm_num
    have hlt1 : (4 ^ t + 3) ^ 2 + 4 * 4 ^ t < 10 * 16 ^ t := by nlinarith
    have hlt2 := bound_10_pow16_lt_fib ht
    rw [show p - 2 = 6 * t - 7 by omega]
    omega
  · set t := (p + 1) / 6
    have ht : 94 ≤ t := by omega
    have hpeq : 6 * t - 1 = p := by omega
    obtain ⟨hnsq, hper⟩ := family2_period (by omega : 3 ≤ t) hp hpeq
    refine ⟨(3 * 4 ^ t + 1) ^ 2 + 4 * 4 ^ t, hnsq, hper, ?_⟩
    have hN : 64 ≤ 4 ^ t := by
      have : 4 ^ 3 ≤ 4 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
      simpa using this
    have hsq : 4 ^ t * 4 ^ t = 16 ^ t := by rw [← mul_pow]; norm_num
    have hlt1 : (3 * 4 ^ t + 1) ^ 2 + 4 * 4 ^ t < 10 * 16 ^ t := by nlinarith
    have hlt2 := bound_10_pow16_lt_fib ht
    have hmono : Nat.fib (6 * t - 7) ≤ Nat.fib (p - 2) := Nat.fib_mono (by omega)
    omega
