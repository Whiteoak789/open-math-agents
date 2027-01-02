import OMAReductions.R_oeis_a212488_R1_H2_R1_H2_R1

-- Step oeis-a212488.R1.H2.R1.H2.R1.H1
-- Credit: @Cube-Oakley

-- Finite verification of the conjecture of Pierre CAMI, https://oeis.org/A212488, for 6 < n <= 16.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a233204.R2.H2.R1.H1.lean (via LTS Wiki)
-- Credit: @KoaOkano (https://github.com/lefttosolve2/open-math-agents/pull/356567)
-- Lucas checker adapted from @vavo, proofs/oeis-a224030.R1.H2.R1.H2.R1.H1.lean.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a050412.R1.H2.R2.H1.R1.H1.lean (via LTS Wiki)
-- Credit: @survexman (https://github.com/lefttosolve2/open-math-agents/pull/368062)

namespace A212488Range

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
    decide (1 < n ∧ n < 2^80) &&
    decide ((fs.map fun f => f.1 ^ f.2.1).prod = n-1) &&
    decide (mpow n a 80 (n-1) = 1) &&
    fs.all fun f => checkP k f.1 f.2.2 &&
      decide (mpow n a 80 ((n-1)/f.1) % n ≠ 1)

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
      · rw [← mpow_eq n a 80 _ (by omega), full, Nat.cast_one]
      · intro q hq hd
        rw [← prod] at hd
        obtain ⟨f, hf, hdiv⟩ := hq.prime.exists_mem_multiset_map_dvd
          (s := (fs : Multiset (ℕ × ℕ × Cert))) (f := fun z => z.1 ^ z.2.1) hd
        have hf' := sub f hf
        have eq := (Nat.prime_dvd_prime_iff_eq hq (ih _ _ hf'.1)).mp (hq.dvd_of_dvd_pow hdiv)
        subst q
        rw [← mpow_eq n a 80 _ (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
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



theorem answer (n k a b : ℕ) (hk : 0 < k ∧ k < 5 ^ n ∧ 6 ∣ 5 ^ n - k)
    (ha : (5 ^ n - k) * 5 ^ n - 1 = a) (hb : (5 ^ n - k) * 5 ^ n + 1 = b)
    (pa : a.Prime) (pb : b.Prime) :
    ∃ k : ℕ, 0 < k ∧ k < 5 ^ n ∧ 6 ∣ 5 ^ n - k ∧
      Nat.Prime ((5 ^ n - k) * 5 ^ n - 1) ∧ Nat.Prime ((5 ^ n - k) * 5 ^ n + 1) := by
  subst ha hb
  exact ⟨k, hk.1, hk.2.1, hk.2.2, pa, pb⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem P7 : Nat.Prime 6102187499 := by
  refine mgen (D := 7) (F := 33) (2034062496, 4068124998) [2, 3, 5, 23, 283] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  exact cover [2, 2, 3, 5, 5, 5, 5, 5, 5, 5, 23, 283] [2, 3, 5, 23, 283] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem P8 : Nat.Prime 152578124999 := by
  refine mgen (D := 11) (F := 38) (122062499998, 122062499999) [2, 3, 5, 7, 31] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  exact cover [2, 2, 2, 3, 3, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 7, 31] [2, 3, 5, 7, 31] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem P9 : Nat.Prime 3813761718749 := by
  refine mgen (D := 3) (F := 42) (3813761718747, 3813761718748) [2, 3, 5, 503, 647] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  exact cover [2, 3, 5, 5, 5, 5, 5, 5, 5, 5, 5, 503, 647] [2, 3, 5, 503, 647] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem P10 : Nat.Prime 95367187499999 := by
  refine mgen (D := 7) (F := 47) (63578124999998, 63578124999999) [2, 3, 5, 13, 313] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  exact cover [2, 2, 2, 2, 2, 3, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 13, 313] [2, 3, 5, 13, 313] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem P11 : Nat.Prime 2384181738281249 := by
  refine mgen (D := 3) (F := 52) (2, 1) [2, 3, 5, 631, 1433] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  exact cover [2, 3, 3, 3, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 631, 1433] [2, 3, 5, 631, 1433] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem P12 : Nat.Prime 59604269531249999 := by
  refine mgen (D := 19) (F := 56) (33113483072916665, 33113483072916666) [2, 3, 5, 431, 11801] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  exact cover [2, 2, 2, 2, 3, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 431, 11801] [2, 3, 5, 431, 11801] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem P13 : Nat.Prime 1490111696777343749 := by
  refine mgen (D := 3) (F := 61) (1490111696777343747, 1490111696777343748) [2, 3, 5, 11, 109, 163, 347] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  exact cover [2, 3, 3, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 11, 109, 163, 347] [2, 3, 5, 11, 109, 163, 347] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem P14 : Nat.Prime 37252887341308593749 := by
  refine mgen (D := 3) (F := 66) (37252887341308593747, 37252887341308593748) [2, 3, 5, 263, 827, 1559] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  exact cover [2, 3, 3, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 263, 827, 1559] [2, 3, 5, 263, 827, 1559] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem P15 : Nat.Prime 931322352539062499999 := by
  refine mgen (D := 7) (F := 70) (173768740830139544026, 812222429048742138364) [2, 3, 5, 367, 607, 1427] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  exact cover [2, 2, 2, 2, 2, 3, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 367, 607, 1427] [2, 3, 5, 367, 607, 1427] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem P16 : Nat.Prime 23283064178466796874999 := by
  refine mgen (D := 11) (F := 75) (18626451342773437499998, 18626451342773437499999) [2, 3, 5, 17, 139, 281, 383] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  exact cover [2, 2, 2, 3, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 17, 139, 281, 383] [2, 3, 5, 17, 139, 281, 383] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
theorem cases (n : ℕ) (lo : 7 ≤ n) (hi : n ≤ 16) :
    ∃ k : ℕ, 0 < k ∧ k < 5 ^ n ∧ 6 ∣ 5 ^ n - k ∧
      Nat.Prime ((5 ^ n - k) * 5 ^ n - 1) ∧ Nat.Prime ((5 ^ n - k) * 5 ^ n + 1) := by
  interval_cases n
  · exact answer 7 17 6102187499 6102187501 (by decide +kernel) (by decide +kernel) (by decide +kernel) P7 (check_ok 40 6102187501 (c 2 [(2, 2, s), (3, 1, s), (5, 7, s), (23, 1, s), (283, 1, s)]) (by decide +kernel))
  · exact answer 8 25 152578124999 152578125001 (by decide +kernel) (by decide +kernel) (by decide +kernel) P8 (check_ok 40 152578125001 (c 19 [(2, 3, s), (3, 2, s), (5, 10, s), (7, 1, s), (31, 1, s)]) (by decide +kernel))
  · exact answer 9 479 3813761718749 3813761718751 (by decide +kernel) (by decide +kernel) (by decide +kernel) P9 (check_ok 40 3813761718751 (c 6 [(2, 1, s), (3, 1, s), (5, 9, s), (503, 1, s), (647, 1, s)]) (by decide +kernel))
  · exact answer 10 25 95367187499999 95367187500001 (by decide +kernel) (by decide +kernel) (by decide +kernel) P10 (check_ok 40 95367187500001 (c 19 [(2, 5, s), (3, 1, s), (5, 12, s), (13, 1, s), (313, 1, s)]) (by decide +kernel))
  · exact answer 11 83 2384181738281249 2384181738281251 (by decide +kernel) (by decide +kernel) (by decide +kernel) P11 (check_ok 40 2384181738281251 (c 2 [(2, 1, s), (3, 3, s), (5, 11, s), (631, 1, s), (1433, 1, s)]) (by decide +kernel))
  · exact answer 12 1537 59604269531249999 59604269531250001 (by decide +kernel) (by decide +kernel) (by decide +kernel) P12 (check_ok 40 59604269531250001 (c 11 [(2, 4, s), (3, 1, s), (5, 12, s), (431, 1, s), (11801, 1, s)]) (by decide +kernel))
  · exact answer 13 3623 1490111696777343749 1490111696777343751 (by decide +kernel) (by decide +kernel) (by decide +kernel) P13 (check_ok 40 1490111696777343751 (c 3 [(2, 1, s), (3, 2, s), (5, 13, s), (11, 1, s), (109, 1, s), (163, 1, s), (347, 1, s)]) (by decide +kernel))
  · exact answer 14 2563 37252887341308593749 37252887341308593751 (by decide +kernel) (by decide +kernel) (by decide +kernel) P14 (check_ok 40 37252887341308593751 (c 6 [(2, 1, s), (3, 2, s), (5, 14, s), (263, 1, s), (827, 1, s), (1559, 1, s)]) (by decide +kernel))
  · exact answer 15 7277 931322352539062499999 931322352539062500001 (by decide +kernel) (by decide +kernel) (by decide +kernel) P15 (check_ok 40 931322352539062500001 (c 11 [(2, 5, s), (3, 1, s), (5, 15, s), (367, 1, s), (607, 1, s), (1427, 1, s)]) (by decide +kernel))
  · exact answer 16 1225 23283064178466796874999 23283064178466796875001 (by decide +kernel) (by decide +kernel) (by decide +kernel) P16 (check_ok 40 23283064178466796875001 (c 7 [(2, 3, s), (3, 1, s), (5, 18, s), (17, 1, s), (139, 1, s), (281, 1, s), (383, 1, s)]) (by decide +kernel))

end A212488Range

theorem OMA.solution : OMA.R_oeis_a212488_R1_H2_R1_H2_R1.H1 := fun n h1 h2 => A212488Range.cases n h1 h2
