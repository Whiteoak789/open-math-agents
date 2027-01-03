import OMAStatements.S_oeis_a317358

open Finset OMA.S_oeis_a317358

private lemma sum_zmod_pow (p : ℕ) [hp : Fact p.Prime] (e : ℕ) (he : 1 ≤ e) :
    ∑ j ∈ range p, ((j : ℕ) : ZMod p) ^ e = if p - 1 ∣ e then -1 else 0 := by
  classical
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  have h1 : ∑ j ∈ range p, ((j : ℕ) : ZMod p) ^ e = ∑ x : ZMod p, x ^ e :=
    sum_nbij' (fun j => (j : ZMod p)) ZMod.val (fun _ _ => mem_univ _) (fun x _ => mem_range.2 x.val_lt)
      (fun j hj => ZMod.val_cast_of_lt (mem_range.1 hj)) (fun x _ => ZMod.natCast_zmod_val x) (fun _ _ => rfl)
  rw [h1, ← sum_erase_add _ _ (mem_univ (0 : ZMod p)), zero_pow (by omega), add_zero]
  have h2 : ∑ x ∈ univ.erase (0 : ZMod p), x ^ e = ∑ u : (ZMod p)ˣ, (u : ZMod p) ^ e :=
    (sum_nbij' (fun u : (ZMod p)ˣ => (u : ZMod p)) (fun x => if h : x = 0 then 1 else Units.mk0 x h)
      (fun u _ => mem_erase.2 ⟨u.ne_zero, mem_univ _⟩) (fun _ _ => mem_univ _)
      (fun u _ => by simp [u.ne_zero]) (fun x hx => by simp [(mem_erase.1 hx).1]) (fun _ _ => rfl)).symm
  rw [h2, FiniteField.sum_pow_units (ZMod p) e, ZMod.card]

theorem OMA.solution : type_of% @OMA.S_oeis_a317358.main := by
  intro n hn ha
  by_contra hnp
  have hne : {k | 1 < k ∧ (∑ i ∈ Icc 1 (n - 1), i ^ (k - 1)) % k = (n - 1) % k}.Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h; unfold a at ha; rw [h, Nat.sInf_empty] at ha; omega
  have hmem : n ∈ {k | 1 < k ∧ (∑ i ∈ Icc 1 (n - 1), i ^ (k - 1)) % k = (n - 1) % k} := by
    have := Nat.sInf_mem hne; unfold a at ha; rwa [ha] at this
  set p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpn : p < n := (Nat.not_prime_iff_minFac_lt hn).1 hnp
  have hpS : (∑ i ∈ Icc 1 (n - 1), i ^ (p - 1)) % p ≠ (n - 1) % p := fun h => by
    have : a (n - 1) ≤ p := Nat.sInf_le ⟨hp.one_lt, h⟩; omega
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨m, hm⟩ := Nat.minFac_dvd n
  have key (e : ℕ) (he : 1 ≤ e) : ((∑ i ∈ Icc 1 (n - 1), i ^ e : ℕ) : ZMod p) =
      (m : ZMod p) * (if p - 1 ∣ e then -1 else 0) := by
    push_cast
    have hicc : ∑ i ∈ Icc 1 (n - 1), ((i : ℕ) : ZMod p) ^ e = ∑ i ∈ range (p * m), ((i : ℕ) : ZMod p) ^ e := by
      rw [← hm, range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega), Nat.cast_zero,
        zero_pow (by omega), zero_add, show Ico 1 n = Icc 1 (n - 1) by ext x; simp; omega]
    have hper : ∀ k : ℕ, ∑ i ∈ range (p * k), ((i : ℕ) : ZMod p) ^ e = (k : ZMod p) * ∑ j ∈ range p, ((j : ℕ) : ZMod p) ^ e := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.mul_succ, sum_range_add, ih]
        simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]; push_cast; ring
    rw [hicc, hper m, sum_zmod_pow p e he]
  have hn1 : ((n - 1 : ℕ) : ZMod p) = -1 := by
    rw [Nat.cast_sub (by omega), hm]; push_cast; simp
  have h1 := (ZMod.natCast_eq_natCast_iff _ _ p).2 (Nat.ModEq.of_dvd ⟨m, hm⟩ hmem.2)
  rw [key (n - 1) (by omega), hn1] at h1
  split_ifs at h1 with hdiv
  · apply hpS
    rw [← ZMod.natCast_eq_natCast_iff', key (p - 1) (by have := hp.two_le; omega), if_pos dvd_rfl, hn1]
    linear_combination h1
  · simp at h1
