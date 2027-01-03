import OMAReductions.R_oeis_a233204_R2_H2_R1_H2_R1

-- Step oeis-a233204.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a233204.R2.H2.R1.H2.R1
-- Credit: @Cube-Oakley

-- Finite verification of conjecture (i) of Zhi-Wei Sun, https://oeis.org/A233204, for 300 < n <= 600.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a233204.R2.H2.R1.H1.lean (via LTS Wiki)
-- Credit: @KoaOkano (https://github.com/lefttosolve2/open-math-agents/pull/356567)
-- Ranks adapted from @SkylerIreland, proofs/oeis-a246810.R1.H1.lean.
-- Lucas checker adapted from @vavo, proofs/oeis-a224030.R1.H2.R1.H2.R1.H1.lean.

namespace A233204Range

def wheel : ℕ := 0x5628da9dc960ba04d0efe0e71eb66ae0eba4032ef99e0395b390ee5e47e07a4ef89bfde0cf710a6253453c89dc1c94a0baf8bd26ea7e578b6e70f7efc204c57ddd1c844822ed27a0d951b8869713edaed299fc113ca07505dbb7ffb44bb7595a33890b6db909ead3b0964431f97e673668cac0000000000000000000000000000000000000000000

theorem wheel_eq : wheel = Nat.factorial 179 := by decide +kernel

def flag (n : ℕ) : ℕ :=
  if n ≤ 179 then if n.Prime then 1 else 0
  else if n.gcd wheel = 1 then 1 else 0

theorem flag_eq (n : ℕ) (hn : n < 180^2) :
    flag n = if n.Prime then 1 else 0 := by
  by_cases h : n ≤ 179
  · simp only [flag, if_pos h]
  · have eqv : n.Coprime wheel ↔ n.Prime := by
      rw [wheel_eq, Nat.coprime_factorial_iff (by omega : n ≠ 1)]
      constructor
      · intro hmin
        by_contra hnp
        have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
        have hle : 180^2 ≤ n.minFac^2 := Nat.pow_le_pow_left (by omega) 2
        omega
      · intro hp
        simpa [hp.minFac_eq] using (show 179 < n by omega)
    simp only [flag, if_neg h]
    change (if n.Coprime wheel then 1 else 0) = _
    simp only [eqv]

def countInterval (base : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => countInterval base k + flag (base+k)

theorem count_add_interval (base k : ℕ) (h : base+k ≤ 180^2) :
    Nat.count Nat.Prime (base+k) = Nat.count Nat.Prime base + countInterval base k := by
  induction k with
  | zero => simp [countInterval]
  | succ k ih =>
    rw [Nat.add_succ, Nat.count_succ, ih (by omega), countInterval,
      flag_eq _ (by omega), Nat.add_assoc]

/- Each word packs 64 consecutive primes, least-significant field first. -/
def primeAtBlock : ℕ → ℕ
  | 0 => 0x26e04cc092811b02320454087810d020e040407d80f101de03a407280e301be034c06380c5018202fc05a80b3015a029c051809d012e02540458089010601fc038806d00d6019c032806100b2014c0278049008e010c01e803b006a00bc0158029004a007c00e801700260044006800b000e00140018002
  | 1 => 0x59e0b1415e82b305560a94150829505260a341438283050209dc135826904ca097c12c825704a2092c120823b047208cc1168223043a082c10481fd03ee07cc0f581e703be074c0e781cd039207040dd81b7036206bc0d281a3033206440c6818502fe05ec0ba816f02ce05840ae815b02a2052c09e8139
  | 2 => 0x916120423f846908c6117422a844f08921114221843f085a109c212841b0832103c204840707fa0fec1fa83f107ca0f7c1eb83d107960f1c1dc83b3075a0ea41d08397071e0e2c1bb837306e20db41af835b06b20d541a3833d06760cdc19a832b06520c74189830506020be417a82ef05ce0b8c16e82d7
  | 3 => 0xca6193432486470c8218f4317862b0c46187c30b86110c1a181c2fd85f30bce176c2ea85d10b9e172c2e485bf0b6616b42d585a70b3e16642ca85930b1e16042bb85650aba155c2a8852f0a52149c28d85170a2a144428585090a0613fc27e84eb09c2135426784cd098e130425e84b10952128c24e8493
  | 4 => 0x10a2210441f88331052209c4118821102a203c40287f70fda1fac3f087db0fa61f3c3e687c90f861eec3da879f0f3a1e343c587790ee61db43b087570eaa1d443a7874b0e8a1cdc393871f0e261c2437e86fb0dee1bc436f86d90da61b3436286bb0d721ab435186a10d3a1a14341867f0cf2199432d8655
  | 5 => 0x14c2295c5248a3d147228c45108a1f142627f44fb89f513de27ac4f189d9138e26b44d489a31336263c4c4898512ee25c44b5895f12b225544a7894d1292250c49a892f12562494491891d120e241447c88f511de23a447088dd11b6232c46188bf117a22b4452889f1136220c438886910be217442c8853
  | 6 => 0x18be316c6208c31185e30946088c0b180e2fec5fa8be917c22f745e78bcb17862ee45db8b9b17322e4c5c68b8916f62dbc5b28b5d16ae2d445a38b3f165a2ca45918b1b162a2c445818af315e22bb45738ae515b22b3c5608abd156a2aac5548a9f15322a5c5498a8b150a2a0453f8a7b14ea29bc5338a63
  | 7 => 0x1cae392c71d8e351c5e389c7108e1d1c2e38246ff8dfd1be6379c6f28ddb1baa374c6e68dc91b8e36f46db8dab1b4636346c58d871b0a36046bc8d691aaa353c69f8d3d1a5a34ac6908d1f1a26343c6818d0119f633dc6788ceb19ca338c6638cbb197232d46598c9d192a32446448c8318ee31cc6368c61
  | 8 => 0x20e641a4828903f207a40e481590252042407c80790031ffa3fec7f78fe91fb23f4c7e88fbb1f6a3ecc7d68fa71f463e847ca8f7f1ed63d9c7ad8f591ea63d3c7a68f471e863cc47948f251e2e3c347858f071df23bbc7768edb1daa3b447618eb91d6e3ac474d8e951d1e3a1c73e8e751ce239ac72e8e59
  | 9 => 0x251e49f493c927324e2497c9299247248248dc918922b2452488c90f921d241a47ec8fa91ef23ce475c8e891c5238646ac8d391a52342466c8c69183230245bc8b4916322be45648a39145227244b489391152216441487e90f321e2439c86490c1217642c485790a5214642748499091210e421483d9079
  | _ => 0

def primeAt (j : ℕ) : ℕ :=
  (primeAtBlock (j/64) >>> (15*(j%64))) % 32768

def Step (j : ℕ) : Prop :=
  let p := primeAt j
  let q := primeAt (j+1)
  p < q ∧ q < 180^2 ∧ flag p = 1 ∧ flag q = 1 ∧
    countInterval p (q-p) = 1

instance (j : ℕ) : Decidable (Step j) := by
  unfold Step
  infer_instance

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 4096 in
theorem steps : ∀ i : Fin 600, Step i.val := by decide +kernel

theorem prime_count (i : ℕ) (hi : i ≤ 600) :
    Nat.count Nat.Prime (primeAt i) = i := by
  induction i with
  | zero => decide +kernel
  | succ i ih =>
    obtain ⟨hlt, hq, _, _, hgap⟩ := steps ⟨i, by omega⟩
    change primeAt i < primeAt (i+1) at hlt
    change primeAt (i+1) < 180^2 at hq
    change countInterval (primeAt i) (primeAt (i+1)-primeAt i) = 1 at hgap
    have hadd := Nat.add_sub_of_le hlt.le
    have h := count_add_interval (primeAt i) (primeAt (i+1)-primeAt i) (by omega)
    rw [hadd, hgap, ih (by omega)] at h
    exact h

theorem nth_eq (j : ℕ) (hj : j < 600) :
    Nat.nth Nat.Prime j = primeAt j := by
  obtain ⟨hlt, hq, hp, _, _⟩ := steps ⟨j, hj⟩
  change primeAt j < primeAt (j+1) at hlt
  change primeAt (j+1) < 180^2 at hq
  change flag (primeAt j) = 1 at hp
  have hprime : (primeAt j).Prime := by
    by_contra hn
    simp [flag_eq _ (hlt.trans hq), hn] at hp
  have hc := prime_count j hj.le
  simpa only [hc] using Nat.nth_count hprime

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


theorem answer (i k p : ℕ) (hk : 0 < k ∧ 2*k < i)
    (he : 2^k * primeAt (i-k-1) + 3 = p) (hp : p.Prime) :
    ∃ k m : ℕ, 0 < k ∧ k < m ∧ k + m = i ∧ (2 ^ k * primeAt (m-1) + 3).Prime := by
  subst he
  exact ⟨k, i-k, hk.1, by omega, by omega, hp⟩

abbrev Row (i : ℕ) : Prop :=
  primeAt (i-2) % 5 ≠ 1 → ¬ (2 * primeAt (i-2) + 3).Prime →
  ∃ k m : ℕ, 0 < k ∧ k < m ∧ k + m = i ∧ (2 ^ k * primeAt (m-1) + 3).Prime


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cases301 (i : ℕ) (lo : 301 ≤ i) (hi : i ≤ 310) : Row i := by
  interval_cases i
  · exact fun _ _ => answer 301 2 7919 (by decide) (by decide +kernel) (check_ok 16 7919 s (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ _ => answer 303 4 31667 (by decide) (by decide +kernel) (check_ok 16 31667 (c 2 [(2, 1, s), (71, 1, s), (223, 1, s)]) (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ _ => answer 305 4 31891 (by decide) (by decide +kernel) (check_ok 16 31891 (c 2 [(2, 1, s), (3, 1, s), (5, 1, s), (1063, 1, s)]) (by decide +kernel))
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ _ => answer 307 5 63907 (by decide) (by decide +kernel) (check_ok 16 63907 (c 2 [(2, 1, s), (3, 1, s), (10651, 1, s)]) (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ _ => answer 309 2 8111 (by decide) (by decide +kernel) (check_ok 16 8111 s (by decide +kernel))
  · exact fun _ _ => answer 310 9 1020419 (by decide) (by decide +kernel) (check_ok 16 1020419 (c 2 [(2, 1, s), (7, 1, s), (23, 1, s), (3169, 1, s)]) (by decide +kernel))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cases311 (i : ℕ) (lo : 311 ≤ i) (hi : i ≤ 320) : Row i := by
  interval_cases i
  · exact fun _ _ => answer 311 9 1022467 (by decide) (by decide +kernel) (check_ok 16 1022467 (c 5 [(2, 1, s), (3, 1, s), (19, 1, s), (8969, 1, s)]) (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ _ => answer 313 3 16427 (by decide) (by decide +kernel) (check_ok 16 16427 (c 2 [(2, 1, s), (43, 1, s), (191, 1, s)]) (by decide +kernel))
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ _ => answer 315 5 65699 (by decide) (by decide +kernel) (check_ok 16 65699 (c 2 [(2, 1, s), (107, 1, s), (307, 1, s)]) (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ _ => answer 317 15 65437699 (by decide) (by decide +kernel) (check_ok 16 65437699 (c 10 [(2, 1, s), (3, 1, s), (83, 1, s), (101, 1, s), (1301, 1, s)]) (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cases321 (i : ℕ) (lo : 321 ≤ i) (hi : i ≤ 330) : Row i := by
  interval_cases i
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ _ => answer 323 2 8527 (by decide) (by decide +kernel) (check_ok 16 8527 s (by decide +kernel))
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ _ => answer 326 9 1074691 (by decide) (by decide +kernel) (check_ok 16 1074691 (c 15 [(2, 1, s), (3, 2, s), (5, 1, s), (11941, 1, s)]) (by decide +kernel))
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ _ => answer 328 2 8647 (by decide) (by decide +kernel) (check_ok 16 8647 s (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ _ => answer 330 5 68899 (by decide) (by decide +kernel) (check_ok 16 68899 (c 2 [(2, 1, s), (3, 1, s), (11483, 1, s)]) (by decide +kernel))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cases331 (i : ℕ) (lo : 331 ≤ i) (hi : i ≤ 340) : Row i := by
  interval_cases i
  · exact fun _ _ => answer 331 2 8831 (by decide) (by decide +kernel) (check_ok 16 8831 s (by decide +kernel))
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ _ => answer 333 2 8887 (by decide) (by decide +kernel) (check_ok 16 8887 s (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ _ => answer 335 14 34914307 (by decide) (by decide +kernel) (check_ok 16 34914307 (c 3 [(2, 1, s), (3, 1, s), (7, 1, s), (389, 1, s), (2137, 1, s)]) (by decide +kernel))
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ _ => answer 337 2 9007 (by decide) (by decide +kernel) (check_ok 16 9007 s (by decide +kernel))
  · exact fun _ _ => answer 338 29 1094679789571 (by decide) (by decide +kernel) (check_ok 16 1094679789571 (c 2 [(2, 1, s), (3, 3, s), (5, 1, s), (4054369591, 1, (c 12 [(2, 1, s), (3, 2, s), (5, 1, s), (127, 1, s), (431, 1, s), (823, 1, s)]))]) (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun h => (h (by decide +kernel)).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cases341 (i : ℕ) (lo : 341 ≤ i) (hi : i ≤ 350) : Row i := by
  interval_cases i
  · exact fun _ _ => answer 341 2 9127 (by decide) (by decide +kernel) (check_ok 16 9127 s (by decide +kernel))
  · exact fun _ _ => answer 342 2 9151 (by decide) (by decide +kernel) (check_ok 16 9151 s (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ _ => answer 346 5 73379 (by decide) (by decide +kernel) (check_ok 16 73379 (c 2 [(2, 1, s), (19, 1, s), (1931, 1, s)]) (by decide +kernel))
  · exact fun _ _ => answer 347 4 36947 (by decide) (by decide +kernel) (check_ok 16 36947 (c 2 [(2, 1, s), (7, 2, s), (13, 1, s), (29, 1, s)]) (by decide +kernel))
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ _ => answer 349 6 147779 (by decide) (by decide +kernel) (check_ok 16 147779 (c 2 [(2, 1, s), (37, 1, s), (1997, 1, s)]) (by decide +kernel))
  · exact fun h => (h (by decide +kernel)).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cases351 (i : ℕ) (lo : 351 ≤ i) (hi : i ≤ 360) : Row i := by
  interval_cases i
  · exact fun _ _ => answer 351 11 4683779 (by decide) (by decide +kernel) (check_ok 16 4683779 (c 7 [(2, 1, s), (11, 1, s), (211, 1, s), (1009, 1, s)]) (by decide +kernel))
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ _ => answer 353 4 37619 (by decide) (by decide +kernel) (check_ok 16 37619 (c 2 [(2, 1, s), (7, 1, s), (2687, 1, s)]) (by decide +kernel))
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ _ => answer 355 9 1197571 (by decide) (by decide +kernel) (check_ok 16 1197571 (c 2 [(2, 1, s), (3, 1, s), (5, 1, s), (11, 1, s), (19, 1, s), (191, 1, s)]) (by decide +kernel))
  · exact fun _ _ => answer 356 3 19051 (by decide) (by decide +kernel) (check_ok 16 19051 (c 2 [(2, 1, s), (3, 1, s), (5, 2, s), (127, 1, s)]) (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ _ => answer 360 7 304771 (by decide) (by decide +kernel) (check_ok 16 304771 (c 3 [(2, 1, s), (3, 1, s), (5, 1, s), (10159, 1, s)]) (by decide +kernel))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cases361 (i : ℕ) (lo : 361 ≤ i) (hi : i ≤ 370) : Row i := by
  interval_cases i
  · exact fun _ _ => answer 361 5 76579 (by decide) (by decide +kernel) (check_ok 16 76579 (c 14 [(2, 1, s), (3, 1, s), (12763, 1, s)]) (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ _ => answer 364 2 9767 (by decide) (by decide +kernel) (check_ok 16 9767 s (by decide +kernel))
  · exact fun _ _ => answer 365 2 9791 (by decide) (by decide +kernel) (check_ok 16 9791 s (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ _ => answer 367 2 9871 (by decide) (by decide +kernel) (check_ok 16 9871 s (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun h => (h (by decide +kernel)).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cases371 (i : ℕ) (lo : 371 ≤ i) (hi : i ≤ 380) : Row i := by
  interval_cases i
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ _ => answer 373 2 10159 (by decide) (by decide +kernel) (check_ok 16 10159 s (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ _ => answer 376 13 20045827 (by decide) (by decide +kernel) (check_ok 16 20045827 (c 2 [(2, 1, s), (3, 3, s), (43, 1, s), (89, 1, s), (97, 1, s)]) (by decide +kernel))
  · exact fun _ _ => answer 377 3 20411 (by decide) (by decide +kernel) (check_ok 16 20411 (c 6 [(2, 1, s), (5, 1, s), (13, 1, s), (157, 1, s)]) (by decide +kernel))
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ _ => answer 380 3 20731 (by decide) (by decide +kernel) (check_ok 16 20731 (c 2 [(2, 1, s), (3, 1, s), (5, 1, s), (691, 1, s)]) (by decide +kernel))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cases381 (i : ℕ) (lo : 381 ≤ i) (hi : i ≤ 390) : Row i := by
  interval_cases i
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ _ => answer 383 2 10487 (by decide) (by decide +kernel) (check_ok 16 10487 s (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ _ => answer 385 3 21067 (by decide) (by decide +kernel) (check_ok 16 21067 (c 2 [(2, 1, s), (3, 1, s), (3511, 1, s)]) (by decide +kernel))
  · exact fun _ _ => answer 386 2 10631 (by decide) (by decide +kernel) (check_ok 16 10631 s (by decide +kernel))
  · exact fun _ _ => answer 387 2 10639 (by decide) (by decide +kernel) (check_ok 16 10639 s (by decide +kernel))
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ _ => answer 389 2 10687 (by decide) (by decide +kernel) (check_ok 16 10687 s (by decide +kernel))
  · exact fun _ _ => answer 390 2 10711 (by decide) (by decide +kernel) (check_ok 16 10711 s (by decide +kernel))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cases391 (i : ℕ) (lo : 391 ≤ i) (hi : i ≤ 400) : Row i := by
  interval_cases i
  · exact fun _ _ => answer 391 3 21419 (by decide) (by decide +kernel) (check_ok 16 21419 (c 2 [(2, 1, s), (10709, 1, s)]) (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ _ => answer 393 3 21499 (by decide) (by decide +kernel) (check_ok 16 21499 (c 3 [(2, 1, s), (3, 1, s), (3583, 1, s)]) (by decide +kernel))
  · exact fun _ _ => answer 394 8 681731 (by decide) (by decide +kernel) (check_ok 16 681731 (c 2 [(2, 1, s), (5, 1, s), (7, 1, s), (9739, 1, s)]) (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ _ => answer 397 2 10847 (by decide) (by decide +kernel) (check_ok 16 10847 s (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ _ => answer 399 9 1375747 (by decide) (by decide +kernel) (check_ok 16 1375747 (c 2 [(2, 1, s), (3, 1, s), (167, 1, s), (1373, 1, s)]) (by decide +kernel))
  · exact fun h => (h (by decide +kernel)).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cases401 (i : ℕ) (lo : 401 ≤ i) (hi : i ≤ 410) : Row i := by
  interval_cases i
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ _ => answer 403 10 2763779 (by decide) (by decide +kernel) (check_ok 16 2763779 (c 2 [(2, 1, s), (19, 1, s), (257, 1, s), (283, 1, s)]) (by decide +kernel))
  · exact fun _ _ => answer 404 6 174659 (by decide) (by decide +kernel) (check_ok 16 174659 (c 2 [(2, 1, s), (11, 1, s), (17, 1, s), (467, 1, s)]) (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ _ => answer 408 8 701699 (by decide) (by decide +kernel) (check_ok 16 701699 (c 2 [(2, 1, s), (97, 1, s), (3617, 1, s)]) (by decide +kernel))
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ _ => answer 410 12 11177987 (by decide) (by decide +kernel) (check_ok 16 11177987 (c 2 [(2, 1, s), (823, 1, s), (6791, 1, s)]) (by decide +kernel))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cases411 (i : ℕ) (lo : 411 ≤ i) (hi : i ≤ 420) : Row i := by
  interval_cases i
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ _ => answer 413 8 713987 (by decide) (by decide +kernel) (check_ok 16 713987 (c 2 [(2, 1, s), (7, 1, s), (13, 1, s), (3923, 1, s)]) (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ _ => answer 418 2 11447 (by decide) (by decide +kernel) (check_ok 16 11447 s (by decide +kernel))
  · exact fun _ _ => answer 419 2 11519 (by decide) (by decide +kernel) (check_ok 16 11519 s (by decide +kernel))
  · exact fun _ _ => answer 420 2 11551 (by decide) (by decide +kernel) (check_ok 16 11551 s (by decide +kernel))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cases421 (i : ℕ) (lo : 421 ≤ i) (hi : i ≤ 430) : Row i := by
  interval_cases i
  · exact fun _ _ => answer 421 3 23099 (by decide) (by decide +kernel) (check_ok 16 23099 (c 2 [(2, 1, s), (11549, 1, s)]) (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ _ => answer 423 5 92387 (by decide) (by decide +kernel) (check_ok 16 92387 (c 2 [(2, 1, s), (7, 1, s), (6599, 1, s)]) (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ _ => answer 426 13 23289859 (by decide) (by decide +kernel) (check_ok 16 23289859 (c 2 [(2, 1, s), (3, 2, s), (19, 1, s), (68099, 1, (c 2 [(2, 1, s), (79, 1, s), (431, 1, s)]))]) (by decide +kernel))
  · exact fun _ _ => answer 427 7 371587 (by decide) (by decide +kernel) (check_ok 16 371587 (c 2 [(2, 1, s), (3, 1, s), (17, 1, s), (3643, 1, s)]) (by decide +kernel))
  · exact fun _ _ => answer 428 2 11831 (by decide) (by decide +kernel) (check_ok 16 11831 s (by decide +kernel))
  · exact fun _ _ => answer 429 4 47251 (by decide) (by decide +kernel) (check_ok 16 47251 (c 10 [(2, 1, s), (3, 3, s), (5, 3, s), (7, 1, s)]) (by decide +kernel))
  · exact fun h => (h (by decide +kernel)).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cases431 (i : ℕ) (lo : 431 ≤ i) (hi : i ≤ 440) : Row i := by
  interval_cases i
  · exact fun _ _ => answer 431 2 11887 (by decide) (by decide +kernel) (check_ok 16 11887 s (by decide +kernel))
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ _ => answer 434 18 749993987 (by decide) (by decide +kernel) (check_ok 16 749993987 (c 2 [(2, 1, s), (7, 1, s), (199, 1, s), (269201, 1, (c 6 [(2, 4, s), (5, 2, s), (673, 1, s)]))]) (by decide +kernel))
  · exact fun _ _ => answer 435 3 24091 (by decide) (by decide +kernel) (check_ok 16 24091 (c 7 [(2, 1, s), (3, 1, s), (5, 1, s), (11, 1, s), (73, 1, s)]) (by decide +kernel))
  · exact fun _ _ => answer 436 4 48179 (by decide) (by decide +kernel) (check_ok 16 48179 (c 6 [(2, 1, s), (13, 1, s), (17, 1, s), (109, 1, s)]) (by decide +kernel))
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ _ => answer 440 5 97187 (by decide) (by decide +kernel) (check_ok 16 97187 (c 2 [(2, 1, s), (48593, 1, (c 3 [(2, 4, s), (3037, 1, s)]))]) (by decide +kernel))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cases441 (i : ℕ) (lo : 441 ≤ i) (hi : i ≤ 450) : Row i := by
  interval_cases i
  · exact fun _ _ => answer 441 4 48787 (by decide) (by decide +kernel) (check_ok 16 48787 (c 2 [(2, 1, s), (3, 1, s), (47, 1, s), (173, 1, s)]) (by decide +kernel))
  · exact fun _ _ => answer 442 5 97571 (by decide) (by decide +kernel) (check_ok 16 97571 (c 2 [(2, 1, s), (5, 1, s), (11, 1, s), (887, 1, s)]) (by decide +kernel))
  · exact fun _ _ => answer 443 9 1547779 (by decide) (by decide +kernel) (check_ok 16 1547779 (c 7 [(2, 1, s), (3, 1, s), (19, 1, s), (13577, 1, s)]) (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ _ => answer 445 4 49331 (by decide) (by decide +kernel) (check_ok 16 49331 (c 2 [(2, 1, s), (5, 1, s), (4933, 1, s)]) (by decide +kernel))
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ _ => answer 450 2 12671 (by decide) (by decide +kernel) (check_ok 16 12671 s (by decide +kernel))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cases451 (i : ℕ) (lo : 451 ≤ i) (hi : i ≤ 460) : Row i := by
  interval_cases i
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ _ => answer 452 6 200771 (by decide) (by decide +kernel) (check_ok 16 200771 (c 2 [(2, 1, s), (5, 1, s), (17, 1, s), (1181, 1, s)]) (by decide +kernel))
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ _ => answer 454 5 101411 (by decide) (by decide +kernel) (check_ok 16 101411 (c 2 [(2, 1, s), (5, 1, s), (10141, 1, s)]) (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ _ => answer 456 4 51059 (by decide) (by decide +kernel) (check_ok 16 51059 (c 2 [(2, 1, s), (7, 2, s), (521, 1, s)]) (by decide +kernel))
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ _ => answer 458 5 102499 (by decide) (by decide +kernel) (check_ok 16 102499 (c 3 [(2, 1, s), (3, 1, s), (11, 1, s), (1553, 1, s)]) (by decide +kernel))
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ _ => answer 460 2 13007 (by decide) (by decide +kernel) (check_ok 16 13007 s (by decide +kernel))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cases461 (i : ℕ) (lo : 461 ≤ i) (hi : i ≤ 470) : Row i := by
  interval_cases i
  · exact fun _ _ => answer 461 15 102793219 (by decide) (by decide +kernel) (check_ok 16 102793219 (c 3 [(2, 1, s), (3, 1, s), (11, 1, s), (787, 1, s), (1979, 1, s)]) (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ _ => answer 464 11 6559747 (by decide) (by decide +kernel) (check_ok 16 6559747 (c 5 [(2, 1, s), (3, 1, s), (263, 1, s), (4157, 1, s)]) (by decide +kernel))
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ _ => answer 466 7 416387 (by decide) (by decide +kernel) (check_ok 16 416387 (c 2 [(2, 1, s), (61, 1, s), (3413, 1, s)]) (by decide +kernel))
  · exact fun _ _ => answer 467 8 832771 (by decide) (by decide +kernel) (check_ok 16 832771 (c 10 [(2, 1, s), (3, 2, s), (5, 1, s), (19, 1, s), (487, 1, s)]) (by decide +kernel))
  · exact fun _ _ => answer 468 3 26459 (by decide) (by decide +kernel) (check_ok 16 26459 (c 2 [(2, 1, s), (13229, 1, s)]) (by decide +kernel))
  · exact fun _ _ => answer 469 12 13225987 (by decide) (by decide +kernel) (check_ok 16 13225987 (c 2 [(2, 1, s), (3, 2, s), (191, 1, s), (3847, 1, s)]) (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cases471 (i : ℕ) (lo : 471 ≤ i) (hi : i ≤ 480) : Row i := by
  interval_cases i
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ _ => answer 473 6 212419 (by decide) (by decide +kernel) (check_ok 16 212419 (c 2 [(2, 1, s), (3, 2, s), (11801, 1, s)]) (by decide +kernel))
  · exact fun _ _ => answer 474 4 53299 (by decide) (by decide +kernel) (check_ok 16 53299 (c 2 [(2, 1, s), (3, 4, s), (7, 1, s), (47, 1, s)]) (by decide +kernel))
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ _ => answer 477 2 13487 (by decide) (by decide +kernel) (check_ok 16 13487 s (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ _ => answer 480 2 13567 (by decide) (by decide +kernel) (check_ok 16 13567 s (by decide +kernel))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cases481 (i : ℕ) (lo : 481 ≤ i) (hi : i ≤ 490) : Row i := by
  interval_cases i
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ _ => answer 483 6 216899 (by decide) (by decide +kernel) (check_ok 16 216899 (c 2 [(2, 1, s), (11, 1, s), (9859, 1, s)]) (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ _ => answer 486 5 109859 (by decide) (by decide +kernel) (check_ok 16 109859 (c 2 [(2, 1, s), (7, 2, s), (19, 1, s), (59, 1, s)]) (by decide +kernel))
  · exact fun _ _ => answer 487 3 27691 (by decide) (by decide +kernel) (check_ok 16 27691 (c 3 [(2, 1, s), (3, 1, s), (5, 1, s), (13, 1, s), (71, 1, s)]) (by decide +kernel))
  · exact fun _ _ => answer 488 10 3472387 (by decide) (by decide +kernel) (check_ok 16 3472387 (c 2 [(2, 1, s), (3, 1, s), (17, 1, s), (59, 1, s), (577, 1, s)]) (by decide +kernel))
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cases491 (i : ℕ) (lo : 491 ≤ i) (hi : i ≤ 500) : Row i := by
  interval_cases i
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ _ => answer 492 8 886019 (by decide) (by decide +kernel) (check_ok 16 886019 (c 2 [(2, 1, s), (7, 2, s), (9041, 1, s)]) (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ _ => answer 494 4 56179 (by decide) (by decide +kernel) (check_ok 16 56179 (c 3 [(2, 1, s), (3, 2, s), (3121, 1, s)]) (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ _ => answer 496 25 112172466179 (by decide) (by decide +kernel) (check_ok 16 112172466179 (c 2 [(2, 1, s), (53, 1, s), (353, 1, s), (2997821, 1, (c 2 [(2, 2, s), (5, 1, s), (7, 3, s), (19, 1, s), (23, 1, s)]))]) (by decide +kernel))
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ _ => answer 498 4 56531 (by decide) (by decide +kernel) (check_ok 16 56531 (c 2 [(2, 1, s), (5, 1, s), (5653, 1, s)]) (by decide +kernel))
  · exact fun _ _ => answer 499 6 225859 (by decide) (by decide +kernel) (check_ok 16 225859 (c 7 [(2, 1, s), (3, 1, s), (37643, 1, (c 2 [(2, 1, s), (11, 1, s), (29, 1, s), (59, 1, s)]))]) (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cases501 (i : ℕ) (lo : 501 ≤ i) (hi : i ≤ 510) : Row i := by
  interval_cases i
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ _ => answer 503 2 14327 (by decide) (by decide +kernel) (check_ok 16 14327 s (by decide +kernel))
  · exact fun _ _ => answer 504 4 57139 (by decide) (by decide +kernel) (check_ok 16 57139 (c 2 [(2, 1, s), (3, 1, s), (89, 1, s), (107, 1, s)]) (by decide +kernel))
  · exact fun _ _ => answer 505 28 909727760387 (by decide) (by decide +kernel) (check_ok 16 909727760387 (c 2 [(2, 1, s), (454863880193, 1, (c 3 [(2, 27, s), (3389, 1, s)]))]) (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ _ => answer 508 30 3641058525187 (by decide) (by decide +kernel) (check_ok 16 3641058525187 (c 2 [(2, 1, s), (3, 2, s), (5381, 1, s), (37591717, 1, (c 2 [(2, 2, s), (3, 1, s), (31, 1, s), (139, 1, s), (727, 1, s)]))]) (by decide +kernel))
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ _ => answer 510 8 917251 (by decide) (by decide +kernel) (check_ok 16 917251 (c 2 [(2, 1, s), (3, 1, s), (5, 3, s), (1223, 1, s)]) (by decide +kernel))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cases511 (i : ℕ) (lo : 511 ≤ i) (hi : i ≤ 520) : Row i := by
  interval_cases i
  · exact fun _ _ => answer 511 2 14551 (by decide) (by decide +kernel) (check_ok 16 14551 s (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ _ => answer 515 5 116579 (by decide) (by decide +kernel) (check_ok 16 116579 (c 2 [(2, 1, s), (7, 1, s), (11, 1, s), (757, 1, s)]) (by decide +kernel))
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ _ => answer 517 2 14767 (by decide) (by decide +kernel) (check_ok 16 14767 s (by decide +kernel))
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ _ => answer 519 7 469891 (by decide) (by decide +kernel) (check_ok 16 469891 (c 2 [(2, 1, s), (3, 2, s), (5, 1, s), (23, 1, s), (227, 1, s)]) (by decide +kernel))
  · exact fun _ _ => answer 520 3 29611 (by decide) (by decide +kernel) (check_ok 16 29611 (c 3 [(2, 1, s), (3, 2, s), (5, 1, s), (7, 1, s), (47, 1, s)]) (by decide +kernel))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cases521 (i : ℕ) (lo : 521 ≤ i) (hi : i ≤ 530) : Row i := by
  interval_cases i
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ _ => answer 522 22 14977859587 (by decide) (by decide +kernel) (check_ok 16 14977859587 (c 3 [(2, 1, s), (3, 1, s), (131, 1, s), (733, 1, s), (25997, 1, (c 2 [(2, 2, s), (67, 1, s), (97, 1, s)]))]) (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ _ => answer 529 6 240707 (by decide) (by decide +kernel) (check_ok 16 240707 (c 2 [(2, 1, s), (61, 1, s), (1973, 1, s)]) (by decide +kernel))
  · exact fun _ _ => answer 530 3 30347 (by decide) (by decide +kernel) (check_ok 16 30347 (c 2 [(2, 1, s), (15173, 1, s)]) (by decide +kernel))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cases531 (i : ℕ) (lo : 531 ≤ i) (hi : i ≤ 540) : Row i := by
  interval_cases i
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ _ => answer 534 6 243011 (by decide) (by decide +kernel) (check_ok 16 243011 (c 2 [(2, 1, s), (5, 1, s), (19, 1, s), (1279, 1, s)]) (by decide +kernel))
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ _ => answer 536 4 61331 (by decide) (by decide +kernel) (check_ok 16 61331 (c 2 [(2, 1, s), (5, 1, s), (6133, 1, s)]) (by decide +kernel))
  · exact fun _ _ => answer 537 12 15437827 (by decide) (by decide +kernel) (check_ok 16 15437827 (c 2 [(2, 1, s), (3, 2, s), (131, 1, s), (6547, 1, s)]) (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ _ => answer 540 2 15527 (by decide) (by decide +kernel) (check_ok 16 15527 s (by decide +kernel))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cases541 (i : ℕ) (lo : 541 ≤ i) (hi : i ≤ 550) : Row i := by
  interval_cases i
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ _ => answer 543 2 15647 (by decide) (by decide +kernel) (check_ok 16 15647 s (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ _ => answer 545 2 15679 (by decide) (by decide +kernel) (check_ok 16 15679 s (by decide +kernel))
  · exact fun _ _ => answer 546 6 250051 (by decide) (by decide +kernel) (check_ok 16 250051 (c 10 [(2, 1, s), (3, 1, s), (5, 2, s), (1667, 1, s)]) (by decide +kernel))
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ _ => answer 548 2 15727 (by decide) (by decide +kernel) (check_ok 16 15727 s (by decide +kernel))
  · exact fun _ _ => answer 549 8 1001219 (by decide) (by decide +kernel) (check_ok 16 1001219 (c 2 [(2, 1, s), (269, 1, s), (1861, 1, s)]) (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cases551 (i : ℕ) (lo : 551 ≤ i) (hi : i ≤ 560) : Row i := by
  interval_cases i
  · exact fun _ _ => answer 551 10 4004867 (by decide) (by decide +kernel) (check_ok 16 4004867 (c 2 [(2, 1, s), (277, 1, s), (7229, 1, s)]) (by decide +kernel))
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ _ => answer 555 3 32027 (by decide) (by decide +kernel) (check_ok 16 32027 (c 2 [(2, 1, s), (67, 1, s), (239, 1, s)]) (by decide +kernel))
  · exact fun _ _ => answer 556 7 507779 (by decide) (by decide +kernel) (check_ok 16 507779 (c 2 [(2, 1, s), (307, 1, s), (827, 1, s)]) (by decide +kernel))
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ _ => answer 558 2 16087 (by decide) (by decide +kernel) (check_ok 16 16087 s (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun h => (h (by decide +kernel)).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cases561 (i : ℕ) (lo : 561 ≤ i) (hi : i ≤ 570) : Row i := by
  interval_cases i
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ _ => answer 562 2 16231 (by decide) (by decide +kernel) (check_ok 16 16231 s (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ _ => answer 565 4 65171 (by decide) (by decide +kernel) (check_ok 16 65171 (c 2 [(2, 1, s), (5, 1, s), (7, 3, s), (19, 1, s)]) (by decide +kernel))
  · exact fun _ _ => answer 566 4 65267 (by decide) (by decide +kernel) (check_ok 16 65267 (c 2 [(2, 1, s), (32633, 1, (c 3 [(2, 3, s), (4079, 1, s)]))]) (by decide +kernel))
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ _ => answer 568 2 16447 (by decide) (by decide +kernel) (check_ok 16 16447 (c 3 [(2, 1, s), (3, 1, s), (2741, 1, s)]) (by decide +kernel))
  · exact fun _ _ => answer 569 4 65587 (by decide) (by decide +kernel) (check_ok 16 65587 (c 2 [(2, 1, s), (3, 1, s), (17, 1, s), (643, 1, s)]) (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cases571 (i : ℕ) (lo : 571 ≤ i) (hi : i ≤ 580) : Row i := by
  interval_cases i
  · exact fun _ _ => answer 571 7 523907 (by decide) (by decide +kernel) (check_ok 16 523907 (c 2 [(2, 1, s), (17, 1, s), (19, 1, s), (811, 1, s)]) (by decide +kernel))
  · exact fun _ _ => answer 572 4 66067 (by decide) (by decide +kernel) (check_ok 16 66067 (c 3 [(2, 1, s), (3, 1, s), (7, 1, s), (11, 2, s), (13, 1, s)]) (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ _ => answer 574 2 16631 (by decide) (by decide +kernel) (check_ok 16 16631 (c 19 [(2, 1, s), (5, 1, s), (1663, 1, s)]) (by decide +kernel))
  · exact fun _ _ => answer 575 11 8382467 (by decide) (by decide +kernel) (check_ok 16 8382467 (c 2 [(2, 1, s), (4191233, 1, (c 3 [(2, 10, s), (4093, 1, s)]))]) (by decide +kernel))
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ _ => answer 578 6 266051 (by decide) (by decide +kernel) (check_ok 16 266051 (c 2 [(2, 1, s), (5, 2, s), (17, 1, s), (313, 1, s)]) (by decide +kernel))
  · exact fun _ _ => answer 579 2 16871 (by decide) (by decide +kernel) (check_ok 16 16871 (c 17 [(2, 1, s), (5, 1, s), (7, 1, s), (241, 1, s)]) (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cases581 (i : ℕ) (lo : 581 ≤ i) (hi : i ≤ 590) : Row i := by
  interval_cases i
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ _ => answer 583 3 33851 (by decide) (by decide +kernel) (check_ok 16 33851 (c 2 [(2, 1, s), (5, 2, s), (677, 1, s)]) (by decide +kernel))
  · exact fun _ _ => answer 584 4 67699 (by decide) (by decide +kernel) (check_ok 16 67699 (c 2 [(2, 1, s), (3, 2, s), (3761, 1, s)]) (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ _ => answer 588 4 68147 (by decide) (by decide +kernel) (check_ok 16 68147 (c 2 [(2, 1, s), (13, 1, s), (2621, 1, s)]) (by decide +kernel))
  · exact fun _ _ => answer 589 3 34171 (by decide) (by decide +kernel) (check_ok 16 34171 (c 2 [(2, 1, s), (3, 1, s), (5, 1, s), (17, 1, s), (67, 1, s)]) (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cases591 (i : ℕ) (lo : 591 ≤ i) (hi : i ≤ 600) : Row i := by
  interval_cases i
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ _ => answer 592 5 136739 (by decide) (by decide +kernel) (check_ok 16 136739 (c 2 [(2, 1, s), (7, 1, s), (9767, 1, s)]) (by decide +kernel))
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ h => (h (small_ok _ (by decide +kernel))).elim
  · exact fun _ _ => answer 595 5 137507 (by decide) (by decide +kernel) (check_ok 16 137507 (c 2 [(2, 1, s), (197, 1, s), (349, 1, s)]) (by decide +kernel))
  · exact fun _ _ => answer 596 8 1096451 (by decide) (by decide +kernel) (check_ok 16 1096451 (c 2 [(2, 1, s), (5, 2, s), (21929, 1, (c 3 [(2, 3, s), (2741, 1, s)]))]) (by decide +kernel))
  · exact fun _ _ => answer 597 2 17431 (by decide) (by decide +kernel) (check_ok 16 17431 (c 3 [(2, 1, s), (3, 1, s), (5, 1, s), (7, 1, s), (83, 1, s)]) (by decide +kernel))
  · exact fun _ _ => answer 598 12 17494019 (by decide) (by decide +kernel) (check_ok 16 17494019 (c 2 [(2, 1, s), (29, 1, s), (89, 1, s), (3389, 1, s)]) (by decide +kernel))
  · exact fun h => (h (by decide +kernel)).elim
  · exact fun _ _ => answer 600 13 35004419 (by decide) (by decide +kernel) (check_ok 16 35004419 (c 2 [(2, 1, s), (67, 1, s), (239, 1, s), (1093, 1, s)]) (by decide +kernel))

theorem allCases (i : ℕ) (lo : 301 ≤ i) (hi : i ≤ 600) : Row i := by
  by_cases hb301 : i ≤ 310
  · exact cases301 i (by omega) hb301
  by_cases hb311 : i ≤ 320
  · exact cases311 i (by omega) hb311
  by_cases hb321 : i ≤ 330
  · exact cases321 i (by omega) hb321
  by_cases hb331 : i ≤ 340
  · exact cases331 i (by omega) hb331
  by_cases hb341 : i ≤ 350
  · exact cases341 i (by omega) hb341
  by_cases hb351 : i ≤ 360
  · exact cases351 i (by omega) hb351
  by_cases hb361 : i ≤ 370
  · exact cases361 i (by omega) hb361
  by_cases hb371 : i ≤ 380
  · exact cases371 i (by omega) hb371
  by_cases hb381 : i ≤ 390
  · exact cases381 i (by omega) hb381
  by_cases hb391 : i ≤ 400
  · exact cases391 i (by omega) hb391
  by_cases hb401 : i ≤ 410
  · exact cases401 i (by omega) hb401
  by_cases hb411 : i ≤ 420
  · exact cases411 i (by omega) hb411
  by_cases hb421 : i ≤ 430
  · exact cases421 i (by omega) hb421
  by_cases hb431 : i ≤ 440
  · exact cases431 i (by omega) hb431
  by_cases hb441 : i ≤ 450
  · exact cases441 i (by omega) hb441
  by_cases hb451 : i ≤ 460
  · exact cases451 i (by omega) hb451
  by_cases hb461 : i ≤ 470
  · exact cases461 i (by omega) hb461
  by_cases hb471 : i ≤ 480
  · exact cases471 i (by omega) hb471
  by_cases hb481 : i ≤ 490
  · exact cases481 i (by omega) hb481
  by_cases hb491 : i ≤ 500
  · exact cases491 i (by omega) hb491
  by_cases hb501 : i ≤ 510
  · exact cases501 i (by omega) hb501
  by_cases hb511 : i ≤ 520
  · exact cases511 i (by omega) hb511
  by_cases hb521 : i ≤ 530
  · exact cases521 i (by omega) hb521
  by_cases hb531 : i ≤ 540
  · exact cases531 i (by omega) hb531
  by_cases hb541 : i ≤ 550
  · exact cases541 i (by omega) hb541
  by_cases hb551 : i ≤ 560
  · exact cases551 i (by omega) hb551
  by_cases hb561 : i ≤ 570
  · exact cases561 i (by omega) hb561
  by_cases hb571 : i ≤ 580
  · exact cases571 i (by omega) hb571
  by_cases hb581 : i ≤ 590
  · exact cases581 i (by omega) hb581
  exact cases591 i (by omega) hi

end A233204Range

open A233204Range in
theorem OMA.solution : OMA.R_oeis_a233204_R2_H2_R1_H2_R1.H1 := by
  intro n hn hi hm hnp
  rw [nth_eq (n-2) (by omega)] at hm hnp
  obtain ⟨k,m,hk,hl,he,hp⟩ := allCases n (by omega) hi hm hnp
  exact ⟨k,m,hk,hl,he,by rw [nth_eq (m-1) (by omega)]; exact hp⟩
