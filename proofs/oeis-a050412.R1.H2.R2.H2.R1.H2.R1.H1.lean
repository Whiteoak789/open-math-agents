import OMAReductions.R_oeis_a050412_R1_H2_R2_H2_R1_H2_R1

-- Step oeis-a050412.R1.H2.R2.H2.R1.H2.R1.H1
-- Credit: @Cube-Oakley

-- Finite verification that no odd n = 5 mod 6 with 300 < n <= 600 is a Riesel number, https://oeis.org/A050412.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a233204.R2.H2.R1.H1.lean (via LTS Wiki)
-- Credit: @KoaOkano (https://github.com/lefttosolve2/open-math-agents/pull/356567)
-- Lucas checker adapted from @vavo, proofs/oeis-a224030.R1.H2.R1.H2.R1.H1.lean.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a050412.R1.H2.R2.H1.R1.H1.lean (via LTS Wiki)
-- Credit: @survexman (https://github.com/lefttosolve2/open-math-agents/pull/368062)

namespace A050412RangeB

def mpow (n a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, e =>
    let x := mpow n a k (e/2)
    (if e%2 = 0 then x*x else x*x*a) % n

lemma mpow_eq (n a k e : ℕ) (h : e < 2^k) :
    (mpow n a k e : ZMod n) = (a : ZMod n)^e := by
  induction k generalizing e with
  | zero =>
    rw [pow_zero] at h
    rw [show e = 0 by omega, mpow, pow_zero, Nat.cast_one]
  | succ k ih =>
    rw [pow_succ] at h
    simp only [mpow, ZMod.natCast_mod]
    split <;> simp only [Nat.cast_mul, ih _ (by omega : e/2 < 2^k), ← pow_add]
    · congr 1; omega
    · rw [← pow_succ]; congr 1; omega

def small (n : ℕ) : Bool :=
  decide (2 ≤ n ∧ n < 16384) &&
    (List.range 126).all fun i => decide (i+2 < n → ¬ i+2 ∣ n)

lemma small_ok (n : ℕ) (h : small n = true) : n.Prime := by
  simp only [small, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨h.1.1, fun d hd hs => ?_⟩
  have hlt := Nat.sqrt_lt_self h.1.1
  have hmax : Nat.sqrt n < 128 := Nat.sqrt_lt.mpr (by omega)
  simpa only [Nat.sub_add_cancel hd] using h.2 (d - 2) (by omega) (by omega)

inductive Cert where
  | s
  | c (a : ℕ) (fs : List (ℕ × ℕ × Cert))

open Cert

def checkP : ℕ → ℕ → Cert → Bool
  | 0, _, _ => false
  | _+1, n, s => small n
  | k+1, n, c a fs =>
    decide (1 < n ∧ n < 2^48) &&
    decide ((fs.map fun f => f.1 ^ f.2.1).prod = n-1) &&
    decide (mpow n a 48 (n-1) = 1) &&
    fs.all fun f => checkP k f.1 f.2.2 &&
      decide (mpow n a 48 ((n-1)/f.1) % n ≠ 1)

theorem check_ok (k n : ℕ) (t : Cert) (h : checkP k n t = true) : n.Prime := by
  induction k generalizing n t with
  | zero => simp [checkP] at h
  | succ k ih =>
    cases t with
    | s => exact small_ok n h
    | c a fs =>
      simp only [checkP, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      obtain ⟨⟨⟨⟨hn, bound⟩, prod⟩, full⟩, sub⟩ := h
      apply lucas_primality n (a : ZMod n)
      · rw [← mpow_eq n a 48 _ (by omega), full, Nat.cast_one]
      · intro q hq hd
        rw [← prod] at hd
        obtain ⟨f, hf, hdiv⟩ := hq.prime.exists_mem_multiset_map_dvd
          (s := (fs : Multiset (ℕ × ℕ × Cert))) (f := fun z => z.1 ^ z.2.1) hd
        have hf' := sub f hf
        have eq := (Nat.prime_dvd_prime_iff_eq hq (ih _ _ hf'.1)).mp (hq.dvd_of_dvd_pow hdiv)
        subst q
        rw [← mpow_eq n a 48 _ (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
        intro he
        have : NeZero n := ⟨by omega⟩
        apply hf'.2
        simpa [ZMod.val_natCast, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hn] using congrArg ZMod.val he



structure Q (n D : ℕ) where
  x : ZMod n
  y : ZMod n

theorem Q.ext {n D : ℕ} {a b : Q n D} (h1 : a.x = b.x) (h2 : a.y = b.y) : a = b := by
  cases a
  cases b
  simp only at h1 h2
  rw [h1, h2]

instance (n D : ℕ) : DecidableEq (Q n D) := fun a b =>
  decidable_of_iff (a.x = b.x ∧ a.y = b.y) ⟨fun h => Q.ext h.1 h.2, fun h => h ▸ ⟨rfl, rfl⟩⟩

instance (n D : ℕ) : Mul (Q n D) := ⟨fun u v => ⟨u.x * v.x + (D : ZMod n) * (u.y * v.y), u.x * v.y + u.y * v.x⟩⟩
instance (n D : ℕ) : One (Q n D) := ⟨⟨1, 0⟩⟩

@[simp] theorem mul_x {n D : ℕ} (u v : Q n D) : (u * v).x = u.x * v.x + (D : ZMod n) * (u.y * v.y) := rfl
@[simp] theorem mul_y {n D : ℕ} (u v : Q n D) : (u * v).y = u.x * v.y + u.y * v.x := rfl
@[simp] theorem one_x {n D : ℕ} : (1 : Q n D).x = 1 := rfl
@[simp] theorem one_y {n D : ℕ} : (1 : Q n D).y = 0 := rfl

instance (n D : ℕ) : Monoid (Q n D) where
  mul_assoc a b c := by apply Q.ext <;> simp <;> ring
  one_mul a := by apply Q.ext <;> simp
  mul_one a := by apply Q.ext <;> simp

def Q.equiv (n D : ℕ) : Q n D ≃ ZMod n × ZMod n where
  toFun q := (q.x, q.y)
  invFun p := ⟨p.1, p.2⟩
  left_inv q := rfl
  right_inv p := rfl

instance (n D : ℕ) [NeZero n] : Fintype (Q n D) := Fintype.ofEquiv _ (Q.equiv n D).symm

theorem card_Q (n D : ℕ) [NeZero n] : Fintype.card (Q n D) = n * n := by
  rw [Fintype.card_congr (Q.equiv n D), Fintype.card_prod, ZMod.card]

def Q.map {n r : ℕ} (D : ℕ) (h : r ∣ n) : Q n D →* Q r D where
  toFun q := ⟨ZMod.castHom h (ZMod r) q.x, ZMod.castHom h (ZMod r) q.y⟩
  map_one' := by
    apply Q.ext
    · exact map_one (ZMod.castHom h (ZMod r))
    · exact map_zero (ZMod.castHom h (ZMod r))
  map_mul' u v := by
    apply Q.ext
    · simp only [mul_x, map_add, map_mul, map_natCast]
    · simp only [mul_y, map_add, map_mul]

@[simp] theorem map_x {n r D : ℕ} (h : r ∣ n) (q : Q n D) : (Q.map D h q).x = ZMod.castHom h (ZMod r) q.x := rfl
@[simp] theorem map_y {n r D : ℕ} (h : r ∣ n) (q : Q n D) : (Q.map D h q).y = ZMod.castHom h (ZMod r) q.y := rfl

/-- Lucas-type `N+1` test. -/
theorem morrison {N D : ℕ} (ω : Q N D) (hN : 2 ≤ N) (h1 : ω ^ (N + 1) = 1)
    (h2 : ∀ q, q.Prime → q ∣ N + 1 → ∀ r, r.Prime → (hr : r ∣ N) →
      Q.map D hr (ω ^ ((N + 1) / q)) ≠ 1) : N.Prime := by
  by_contra hn
  set r := N.minFac with hrdef
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hrN : r ∣ N := Nat.minFac_dvd N
  have hsq : r ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hn
  haveI : NeZero r := ⟨hr.ne_zero⟩
  haveI : Fact r.Prime := ⟨hr⟩
  set w := Q.map D hrN ω
  have hw1 : w ^ (N + 1) = 1 := by rw [← map_pow, h1, map_one]
  have hord : orderOf w = N + 1 :=
    orderOf_eq_of_pow_and_pow_div_prime (by omega) hw1
      (fun q hq hqd => by rw [← map_pow]; exact h2 q hq hqd r hr hrN)
  have hu : IsUnit w := IsUnit.of_pow_eq_one hw1 (by omega)
  have h3 : orderOf hu.unit ≤ Fintype.card (Q r D)ˣ := orderOf_le_card_univ
  rw [← orderOf_units, IsUnit.unit_spec, hord] at h3
  have h4 : Fintype.card (Q r D)ˣ < Fintype.card (Q r D) := by
    apply Fintype.card_lt_of_injective_not_surjective (fun v : (Q r D)ˣ => (v : Q r D))
      Units.val_injective
    intro hs
    obtain ⟨v, hv⟩ := hs ⟨0, 0⟩
    have hv' : (v : Q r D) = ⟨0, 0⟩ := hv
    have := v.mul_inv
    rw [hv'] at this
    have hx := congrArg Q.x this
    simp at hx
  rw [card_Q] at h4
  nlinarith

/-! Nat-level arithmetic. -/

def pmul (N D : ℕ) (u v : ℕ × ℕ) : ℕ × ℕ :=
  ((u.1 * v.1 + D * (u.2 * v.2)) % N, (u.1 * v.2 + u.2 * v.1) % N)

def ppow (N D : ℕ) (u : ℕ × ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (1 % N, 0)
  | f + 1, e => if e = 0 then (1 % N, 0) else
      let h := ppow N D u f (e / 2)
      if e % 2 = 0 then pmul N D h h
      else pmul N D (pmul N D h h) u

def toQ (N D : ℕ) (u : ℕ × ℕ) : Q N D := ⟨u.1, u.2⟩

theorem toQ_pmul (N D : ℕ) (u v : ℕ × ℕ) : toQ N D (pmul N D u v) = toQ N D u * toQ N D v := by
  apply Q.ext <;> simp [toQ, pmul, ZMod.natCast_mod]

theorem toQ_one (N D : ℕ) : toQ N D (1 % N, 0) = 1 := by
  apply Q.ext <;> simp [toQ, ZMod.natCast_mod]

theorem toQ_ppow (N D : ℕ) (u : ℕ × ℕ) : ∀ f e, e < 2 ^ f → toQ N D (ppow N D u f e) = toQ N D u ^ e := by
  intro f
  induction f with
  | zero => intro e he; rw [show e = 0 by simpa using he]; simp [ppow, toQ_one]
  | succ f ih =>
    intro e he
    by_cases h0 : e = 0
    · subst h0; simp [ppow, toQ_one]
    have hs : toQ N D u ^ e = toQ N D u ^ (e / 2) * toQ N D u ^ (e / 2) * toQ N D u ^ (e % 2) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have ih' := ih (e / 2) (by rw [pow_succ] at he; omega)
    rw [ppow, if_neg h0]
    dsimp only
    split_ifs with h2
    · rw [toQ_pmul, ih', hs, h2, pow_zero, mul_one]
    · rw [toQ_pmul, toQ_pmul, ih', hs, show e % 2 = 1 by omega, pow_one]

/-- If the image of `toQ w` in `Q r D` is `1`, then `r ∣ (w.1 + N - 1) % N`. -/
theorem gcd_guard {N D r : ℕ} (hN : 1 ≤ N) (hr : r.Prime) (hrN : r ∣ N) (w : ℕ × ℕ)
    (hg : Nat.gcd ((w.1 + N - 1) % N) N = 1) : Q.map D hrN (toQ N D w) ≠ 1 := by
  intro h
  have hx := congrArg Q.x h
  simp only [map_x, toQ, one_x, map_natCast] at hx
  have h0 : (((w.1 + N - 1) % N : ℕ) : ZMod r) = 0 := by
    have e : (((w.1 + N - 1) % N : ℕ) : ZMod r) = ((w.1 + N - 1 : ℕ) : ZMod r) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (Nat.mod_mod_of_dvd _ hrN)
    rw [e, Nat.cast_sub (by omega), Nat.cast_add, hx, (ZMod.natCast_eq_zero_iff N r).mpr hrN]
    simp
  rw [ZMod.natCast_eq_zero_iff] at h0
  have := Nat.dvd_gcd h0 hrN
  rw [hg] at this
  exact hr.one_lt.ne' (Nat.dvd_one.mp this)


theorem mgen {N D F : ℕ} (u : ℕ × ℕ) (qs : List ℕ) (hN2 : 2 ≤ N) (hF : N + 1 < 2 ^ F)
    (hA : ppow N D u F (N + 1) = (1 % N, 0))
    (hfac : ∀ q, q.Prime → q ∣ N + 1 → q ∈ qs)
    (hg : ∀ q ∈ qs, Nat.gcd (((ppow N D u F ((N + 1) / q)).1 + N - 1) % N) N = 1) :
    N.Prime := by
  refine morrison (toQ N D u) hN2 ?_ ?_
  · rw [← toQ_ppow N D u F (N + 1) hF, hA, toQ_one]
  · intro q hq hqd r hr hrN
    rw [← toQ_ppow N D u F _ (lt_of_le_of_lt (Nat.div_le_self _ _) hF)]
    exact gcd_guard (by omega) hr hrN _ (hg q (hfac q hq hqd))


theorem cover {M : ℕ} (l qs : List ℕ) (hl : l.prod = M) (hp : l.all small = true)
    (hs : l.all (fun x => decide (x ∈ qs)) = true) : ∀ q, q.Prime → q ∣ M → q ∈ qs := by
  intro q hq hd
  rw [← hl] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  rw [(Nat.prime_dvd_prime_iff_eq hq (small_ok x (List.all_eq_true.mp hp x hx))).mp hqx]
  exact of_decide_eq_true (List.all_eq_true.mp hs x hx)

theorem answer (n j p : ℕ) (hj : 1 ≤ j) (he : n * 4 ^ j - 1 = p) (hp : p.Prime) :
    ∃ j : ℕ, 1 ≤ j ∧ Nat.Prime (n * 4 ^ j - 1) := by
  subst he
  exact ⟨j, hj, hp⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cases50 (i : ℕ) (lo : 50 ≤ i) (hi : i ≤ 59) :
    ∃ j : ℕ, 1 ≤ j ∧ Nat.Prime ((6 * i + 5) * 4 ^ j - 1) := by
  interval_cases i
  · exact answer 305 4 78079 (by decide) (by decide +kernel) (check_ok 16 78079 (c 12 [(2, 1, s), (3, 1, s), (7, 1, s), (11, 1, s), (13, 2, s)]) (by decide +kernel))
  · exact answer 311 13 20870856703 (by decide) (by decide +kernel) (check_ok 16 20870856703 (c 3 [(2, 1, s), (3, 2, s), (31, 1, s), (37402969, 1, (c 11 [(2, 3, s), (3, 1, s), (23, 1, s), (67759, 1, (c 6 [(2, 1, s), (3, 1, s), (23, 1, s), (491, 1, s)]))]))]) (by decide +kernel))
  · exact answer 317 3 20287 (by decide) (by decide +kernel) (check_ok 16 20287 (c 5 [(2, 1, s), (3, 2, s), (7, 2, s), (23, 1, s)]) (by decide +kernel))
  · exact answer 323 1 1291 (by decide) (by decide +kernel) (check_ok 16 1291 s (by decide +kernel))
  · exact answer 329 4 84223 (by decide) (by decide +kernel) (check_ok 16 84223 (c 6 [(2, 1, s), (3, 2, s), (4679, 1, s)]) (by decide +kernel))
  · exact answer 335 9 87818239 (by decide) (by decide +kernel) (check_ok 16 87818239 (c 3 [(2, 1, s), (3, 2, s), (4878791, 1, (c 11 [(2, 1, s), (5, 1, s), (7, 1, s), (69697, 1, (c 5 [(2, 6, s), (3, 2, s), (11, 2, s)]))]))]) (by decide +kernel))
  · exact answer 341 5 349183 (by decide) (by decide +kernel) (check_ok 16 349183 (c 3 [(2, 1, s), (3, 2, s), (19, 1, s), (1021, 1, s)]) (by decide +kernel))
  · exact answer 347 9 90963967 (by decide) (by decide +kernel) (check_ok 16 90963967 (c 6 [(2, 1, s), (3, 1, s), (15160661, 1, (c 2 [(2, 2, s), (5, 1, s), (809, 1, s), (937, 1, s)]))]) (by decide +kernel))
  · exact answer 353 2 5647 (by decide) (by decide +kernel) (check_ok 16 5647 s (by decide +kernel))
  · exact answer 359 2 5743 (by decide) (by decide +kernel) (check_ok 16 5743 s (by decide +kernel))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cases60 (i : ℕ) (lo : 60 ≤ i) (hi : i ≤ 69) :
    ∃ j : ℕ, 1 ≤ j ∧ Nat.Prime ((6 * i + 5) * 4 ^ j - 1) := by
  interval_cases i
  · exact answer 365 1 1459 (by decide) (by decide +kernel) (check_ok 16 1459 s (by decide +kernel))
  · exact answer 371 1 1483 (by decide) (by decide +kernel) (check_ok 16 1483 s (by decide +kernel))
  · exact answer 377 5 386047 (by decide) (by decide +kernel) (check_ok 16 386047 (c 6 [(2, 1, s), (3, 4, s), (2383, 1, s)]) (by decide +kernel))
  · exact answer 383 1 1531 (by decide) (by decide +kernel) (check_ok 16 1531 s (by decide +kernel))
  · exact answer 389 10 407896063 (by decide) (by decide +kernel) (check_ok 16 407896063 (c 5 [(2, 1, s), (3, 1, s), (7, 1, s), (17, 1, s), (397, 1, s), (1439, 1, s)]) (by decide +kernel))
  · exact answer 395 1 1579 (by decide) (by decide +kernel) (check_ok 16 1579 s (by decide +kernel))
  · exact answer 401 5 410623 (by decide) (by decide +kernel) (check_ok 16 410623 (c 5 [(2, 1, s), (3, 1, s), (68437, 1, (c 2 [(2, 2, s), (3, 2, s), (1901, 1, s)]))]) (by decide +kernel))
  · exact answer 407 1 1627 (by decide) (by decide +kernel) (check_ok 16 1627 s (by decide +kernel))
  · exact answer 413 2 6607 (by decide) (by decide +kernel) (check_ok 16 6607 s (by decide +kernel))
  · exact answer 419 2 6703 (by decide) (by decide +kernel) (check_ok 16 6703 s (by decide +kernel))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem P449 : Nat.Prime 2331341289482137605210192851819823103 := by
  refine mgen (D := 3) (F := 121) (2331341289482137605210192851819823101, 2331341289482137605210192851819823102) [2, 449] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  exact cover [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 449] [2, 449] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cases70 (i : ℕ) (lo : 70 ≤ i) (hi : i ≤ 79) :
    ∃ j : ℕ, 1 ≤ j ∧ Nat.Prime ((6 * i + 5) * 4 ^ j - 1) := by
  interval_cases i
  · exact answer 425 1 1699 (by decide) (by decide +kernel) (check_ok 16 1699 s (by decide +kernel))
  · exact answer 431 1 1723 (by decide) (by decide +kernel) (check_ok 16 1723 s (by decide +kernel))
  · exact answer 437 1 1747 (by decide) (by decide +kernel) (check_ok 16 1747 s (by decide +kernel))
  · exact answer 443 3 28351 (by decide) (by decide +kernel) (check_ok 16 28351 (c 6 [(2, 1, s), (3, 4, s), (5, 2, s), (7, 1, s)]) (by decide +kernel))
  · exact answer 449 56 2331341289482137605210192851819823103 (by decide) (by decide +kernel) P449
  · exact answer 455 10 477102079 (by decide) (by decide +kernel) (check_ok 16 477102079 (c 3 [(2, 1, s), (3, 2, s), (53, 1, s), (500107, 1, (c 2 [(2, 1, s), (3, 1, s), (17, 1, s), (4903, 1, s)]))]) (by decide +kernel))
  · exact answer 461 5 472063 (by decide) (by decide +kernel) (check_ok 16 472063 (c 3 [(2, 1, s), (3, 1, s), (29, 1, s), (2713, 1, s)]) (by decide +kernel))
  · exact answer 467 1 1867 (by decide) (by decide +kernel) (check_ok 16 1867 s (by decide +kernel))
  · exact answer 473 3 30271 (by decide) (by decide +kernel) (check_ok 16 30271 (c 3 [(2, 1, s), (3, 1, s), (5, 1, s), (1009, 1, s)]) (by decide +kernel))
  · exact answer 479 6 1961983 (by decide) (by decide +kernel) (check_ok 16 1961983 (c 3 [(2, 1, s), (3, 5, s), (11, 1, s), (367, 1, s)]) (by decide +kernel))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem P491 : Nat.Prime 34551053391233023 := by
  refine mgen (D := 3) (F := 55) (34551053391233021, 34551053391233022) [2, 491] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  exact cover [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 491] [2, 491] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cases80 (i : ℕ) (lo : 80 ≤ i) (hi : i ≤ 89) :
    ∃ j : ℕ, 1 ≤ j ∧ Nat.Prime ((6 * i + 5) * 4 ^ j - 1) := by
  interval_cases i
  · exact answer 485 2 7759 (by decide) (by decide +kernel) (check_ok 16 7759 s (by decide +kernel))
  · exact answer 491 23 34551053391233023 (by decide) (by decide +kernel) P491
  · exact answer 497 1 1987 (by decide) (by decide +kernel) (check_ok 16 1987 s (by decide +kernel))
  · exact answer 503 1 2011 (by decide) (by decide +kernel) (check_ok 16 2011 s (by decide +kernel))
  · exact answer 509 4 130303 (by decide) (by decide +kernel) (check_ok 16 130303 (c 3 [(2, 1, s), (3, 3, s), (19, 1, s), (127, 1, s)]) (by decide +kernel))
  · exact answer 515 4 131839 (by decide) (by decide +kernel) (check_ok 16 131839 (c 3 [(2, 1, s), (3, 1, s), (7, 1, s), (43, 1, s), (73, 1, s)]) (by decide +kernel))
  · exact answer 521 1 2083 (by decide) (by decide +kernel) (check_ok 16 2083 s (by decide +kernel))
  · exact answer 527 2 8431 (by decide) (by decide +kernel) (check_ok 16 8431 s (by decide +kernel))
  · exact answer 533 1 2131 (by decide) (by decide +kernel) (check_ok 16 2131 s (by decide +kernel))
  · exact answer 539 2 8623 (by decide) (by decide +kernel) (check_ok 16 8623 s (by decide +kernel))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cases90 (i : ℕ) (lo : 90 ≤ i) (hi : i ≤ 99) :
    ∃ j : ℕ, 1 ≤ j ∧ Nat.Prime ((6 * i + 5) * 4 ^ j - 1) := by
  interval_cases i
  · exact answer 545 1 2179 (by decide) (by decide +kernel) (check_ok 16 2179 s (by decide +kernel))
  · exact answer 551 1 2203 (by decide) (by decide +kernel) (check_ok 16 2203 s (by decide +kernel))
  · exact answer 557 4 142591 (by decide) (by decide +kernel) (check_ok 16 142591 (c 3 [(2, 1, s), (3, 1, s), (5, 1, s), (7, 2, s), (97, 1, s)]) (by decide +kernel))
  · exact answer 563 1 2251 (by decide) (by decide +kernel) (check_ok 16 2251 s (by decide +kernel))
  · exact answer 569 2 9103 (by decide) (by decide +kernel) (check_ok 16 9103 s (by decide +kernel))
  · exact answer 575 2 9199 (by decide) (by decide +kernel) (check_ok 16 9199 s (by decide +kernel))
  · exact answer 581 9 152305663 (by decide) (by decide +kernel) (check_ok 16 152305663 (c 3 [(2, 1, s), (3, 1, s), (47, 1, s), (419, 1, s), (1289, 1, s)]) (by decide +kernel))
  · exact answer 587 1 2347 (by decide) (by decide +kernel) (check_ok 16 2347 s (by decide +kernel))
  · exact answer 593 1 2371 (by decide) (by decide +kernel) (check_ok 16 2371 s (by decide +kernel))
  · exact answer 599 4 153343 (by decide) (by decide +kernel) (check_ok 16 153343 (c 5 [(2, 1, s), (3, 2, s), (7, 1, s), (1217, 1, s)]) (by decide +kernel))

end A050412RangeB

open A050412RangeB in
theorem OMA.solution : OMA.R_oeis_a050412_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro n hlo hhi _ hodd hmod
  obtain ⟨i, rfl⟩ : ∃ i, n = 6 * i + 5 := ⟨n / 6, by rw [Nat.odd_iff] at hodd; omega⟩
  by_cases hb50 : i ≤ 59
  · exact cases50 i (by omega) hb50
  by_cases hb60 : i ≤ 69
  · exact cases60 i (by omega) hb60
  by_cases hb70 : i ≤ 79
  · exact cases70 i (by omega) hb70
  by_cases hb80 : i ≤ 89
  · exact cases80 i (by omega) hb80
  exact cases90 i (by omega) (by omega)
