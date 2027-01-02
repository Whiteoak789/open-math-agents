import OMAReductions.R_oeis_a242976_R2_H1_R1_H2_R1

-- Even n with 302 < n <= 604, one triple of triangular prime-ranks each.

namespace PrimeRanks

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

def primeAtBlock : ℕ → ℕ
  | 0 => 0x26e04cc092811b02320454087810d020e040407d80f101de03a407280e301be034c06380c5018202fc05a80b3015a029c051809d012e02540458089010601fc038806d00d6019c032806100b2014c0278049008e010c01e803b006a00bc0158029004a007c00e801700260044006800b000e00140018002
  | 1 => 0x59e0b1415e82b305560a94150829505260a341438283050209dc135826904ca097c12c825704a2092c120823b047208cc1168223043a082c10481fd03ee07cc0f581e703be074c0e781cd039207040dd81b7036206bc0d281a3033206440c6818502fe05ec0ba816f02ce05840ae815b02a2052c09e8139
  | 2 => 0x916120423f846908c6117422a844f08921114221843f085a109c212841b0832103c204840707fa0fec1fa83f107ca0f7c1eb83d107960f1c1dc83b3075a0ea41d08397071e0e2c1bb837306e20db41af835b06b20d541a3833d06760cdc19a832b06520c74189830506020be417a82ef05ce0b8c16e82d7
  | 3 => 0xca6193432486470c8218f4317862b0c46187c30b86110c1a181c2fd85f30bce176c2ea85d10b9e172c2e485bf0b6616b42d585a70b3e16642ca85930b1e16042bb85650aba155c2a8852f0a52149c28d85170a2a144428585090a0613fc27e84eb09c2135426784cd098e130425e84b10952128c24e8493
  | 4 => 0x10a2210441f88331052209c4118821102a203c40287f70fda1fac3f087db0fa61f3c3e687c90f861eec3da879f0f3a1e343c587790ee61db43b087570eaa1d443a7874b0e8a1cdc393871f0e261c2437e86fb0dee1bc436f86d90da61b3436286bb0d721ab435186a10d3a1a14341867f0cf2199432d8655
  | 5 => 0x14c2295c5248a3d147228c45108a1f142627f44fb89f513de27ac4f189d9138e26b44d489a31336263c4c4898512ee25c44b5895f12b225544a7894d1292250c49a892f12562494491891d120e241447c88f511de23a447088dd11b6232c46188bf117a22b4452889f1136220c438886910be217442c8853
  | 6 => 0x18be316c6208c31185e30946088c0b180e2fec5fa8be917c22f745e78bcb17862ee45db8b9b17322e4c5c68b8916f62dbc5b28b5d16ae2d445a38b3f165a2ca45918b1b162a2c445818af315e22bb45738ae515b22b3c5608abd156a2aac5548a9f15322a5c5498a8b150a2a0453f8a7b14ea29bc5338a63
  | 7 => 0x1cae392c71d8e351c5e389c7108e1d1c2e38246ff8dfd1be6379c6f28ddb1baa374c6e68dc91b8e36f46db8dab1b4636346c58d871b0a36046bc8d691aaa353c69f8d3d1a5a34ac6908d1f1a26343c6818d0119f633dc6788ceb19ca338c6638cbb197232d46598c9d192a32446448c8318ee31cc6368c61
  | _ => 0

def primeAt (j : ℕ) : ℕ :=
  (primeAtBlock (j/64) >>> (15*(j%64))) % 32768

def Step (j : ℕ) : Prop :=
  let p := primeAt j
  let q := primeAt (j+1)
  p < q ∧ q < 180^2 ∧ flag p = 1 ∧ flag q = 1 ∧
    countInterval p (q-p) = 1

private instance (j : ℕ) : Decidable (Step j) := by
  unfold Step
  infer_instance

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
theorem steps0 : ∀ i : Fin 160, Step i.val := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
theorem steps1 : ∀ i : Fin 160, Step (160 + i.val) := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
theorem steps2 : ∀ i : Fin 138, Step (320 + i.val) := by decide +kernel

theorem stepAt (i : ℕ) (hi : i < 458) : Step i := by
  by_cases h0 : i < 160
  · exact steps0 ⟨i, h0⟩
  by_cases h1 : i < 320
  · have hs : Step (160 + (i - 160)) := steps1 ⟨i - 160, by omega⟩
    rwa [Nat.add_sub_of_le (by omega : 160 ≤ i)] at hs
  · have hs : Step (320 + (i - 320)) := steps2 ⟨i - 320, by omega⟩
    rwa [Nat.add_sub_of_le (by omega : 320 ≤ i)] at hs

set_option maxHeartbeats 8000000 in
theorem prime_count (i : ℕ) (hi : i ≤ 458) :
    Nat.count Nat.Prime (primeAt i) = i := by
  induction i with
  | zero => decide +kernel
  | succ i ih =>
    obtain ⟨hlt, hq, _, _, hgap⟩ := stepAt i (by omega)
    change primeAt i < primeAt (i+1) at hlt
    change primeAt (i+1) < 180^2 at hq
    change countInterval (primeAt i) (primeAt (i+1)-primeAt i) = 1 at hgap
    have hadd := Nat.add_sub_of_le hlt.le
    have h := count_add_interval (primeAt i) (primeAt (i+1)-primeAt i) (by omega)
    rw [hadd, hgap, ih (by omega)] at h
    exact h

theorem nth_eq (j : ℕ) (hj : j < 458) :
    Nat.nth Nat.Prime j = primeAt j := by
  obtain ⟨hlt, hq, hp, _, _⟩ := stepAt j hj
  change primeAt j < primeAt (j+1) at hlt
  change primeAt (j+1) < 180^2 at hq
  change flag (primeAt j) = 1 at hp
  have hprime : (primeAt j).Prime := by
    by_contra hn
    simp [flag_eq _ (hlt.trans hq), hn] at hp
  have hc := prime_count j hj.le
  simpa only [hc] using Nat.nth_count hprime

end PrimeRanks

open OMA.S_oeis_a242976

private theorem t1 : T 1 := by
  refine ⟨0, ?_⟩
  rw [PrimeRanks.nth_eq 0 (by decide)]
  decide +kernel

private theorem t2 : T 2 := by
  refine ⟨1, ?_⟩
  rw [PrimeRanks.nth_eq 1 (by decide)]
  decide +kernel

private theorem t4 : T 4 := by
  refine ⟨2, ?_⟩
  rw [PrimeRanks.nth_eq 3 (by decide)]
  decide +kernel

private theorem t5 : T 5 := by
  refine ⟨1, ?_⟩
  rw [PrimeRanks.nth_eq 4 (by decide)]
  decide +kernel

private theorem t6 : T 6 := by
  refine ⟨1, ?_⟩
  rw [PrimeRanks.nth_eq 5 (by decide)]
  decide +kernel

private theorem t7 : T 7 := by
  refine ⟨2, ?_⟩
  rw [PrimeRanks.nth_eq 6 (by decide)]
  decide +kernel

private theorem t8 : T 8 := by
  refine ⟨2, ?_⟩
  rw [PrimeRanks.nth_eq 7 (by decide)]
  decide +kernel

private theorem t12 : T 12 := by
  refine ⟨1, ?_⟩
  rw [PrimeRanks.nth_eq 11 (by decide)]
  decide +kernel

private theorem t14 : T 14 := by
  refine ⟨1, ?_⟩
  rw [PrimeRanks.nth_eq 13 (by decide)]
  decide +kernel

private theorem t19 : T 19 := by
  refine ⟨4, ?_⟩
  rw [PrimeRanks.nth_eq 18 (by decide)]
  decide +kernel

private theorem t21 : T 21 := by
  refine ⟨4, ?_⟩
  rw [PrimeRanks.nth_eq 20 (by decide)]
  decide +kernel

private theorem t31 : T 31 := by
  refine ⟨2, ?_⟩
  rw [PrimeRanks.nth_eq 30 (by decide)]
  decide +kernel

private theorem t32 : T 32 := by
  refine ⟨2, ?_⟩
  rw [PrimeRanks.nth_eq 31 (by decide)]
  decide +kernel

private theorem t34 : T 34 := by
  refine ⟨2, ?_⟩
  rw [PrimeRanks.nth_eq 33 (by decide)]
  decide +kernel

private theorem t41 : T 41 := by
  refine ⟨5, ?_⟩
  rw [PrimeRanks.nth_eq 40 (by decide)]
  decide +kernel

private theorem t46 : T 46 := by
  refine ⟨5, ?_⟩
  rw [PrimeRanks.nth_eq 45 (by decide)]
  decide +kernel

private theorem t62 : T 62 := by
  refine ⟨9, ?_⟩
  rw [PrimeRanks.nth_eq 61 (by decide)]
  decide +kernel

private theorem t63 : T 63 := by
  refine ⟨10, ?_⟩
  rw [PrimeRanks.nth_eq 62 (by decide)]
  decide +kernel

private theorem t64 : T 64 := by
  refine ⟨10, ?_⟩
  rw [PrimeRanks.nth_eq 63 (by decide)]
  decide +kernel

private theorem t74 : T 74 := by
  refine ⟨2, ?_⟩
  rw [PrimeRanks.nth_eq 73 (by decide)]
  decide +kernel

private theorem t76 : T 76 := by
  refine ⟨2, ?_⟩
  rw [PrimeRanks.nth_eq 75 (by decide)]
  decide +kernel

private theorem t79 : T 79 := by
  refine ⟨3, ?_⟩
  rw [PrimeRanks.nth_eq 78 (by decide)]
  decide +kernel

private theorem t94 : T 94 := by
  refine ⟨6, ?_⟩
  rw [PrimeRanks.nth_eq 93 (by decide)]
  decide +kernel

private theorem t99 : T 99 := by
  refine ⟨7, ?_⟩
  rw [PrimeRanks.nth_eq 98 (by decide)]
  decide +kernel

private theorem t125 : T 125 := by
  refine ⟨11, ?_⟩
  rw [PrimeRanks.nth_eq 124 (by decide)]
  decide +kernel

private theorem t166 : T 166 := by
  refine ⟨17, ?_⟩
  rw [PrimeRanks.nth_eq 165 (by decide)]
  decide +kernel

private theorem t178 : T 178 := by
  refine ⟨18, ?_⟩
  rw [PrimeRanks.nth_eq 177 (by decide)]
  decide +kernel

private theorem t181 : T 181 := by
  refine ⟨1, ?_⟩
  rw [PrimeRanks.nth_eq 180 (by decide)]
  decide +kernel

private theorem t221 : T 221 := by
  refine ⟨10, ?_⟩
  rw [PrimeRanks.nth_eq 220 (by decide)]
  decide +kernel

private theorem t251 : T 251 := by
  refine ⟨13, ?_⟩
  rw [PrimeRanks.nth_eq 250 (by decide)]
  decide +kernel

private theorem t263 : T 263 := by
  refine ⟨13, ?_⟩
  rw [PrimeRanks.nth_eq 262 (by decide)]
  decide +kernel

private theorem t378 : T 378 := by
  refine ⟨25, ?_⟩
  rw [PrimeRanks.nth_eq 377 (by decide)]
  decide +kernel

private theorem t445 : T 445 := by
  refine ⟨3, ?_⟩
  rw [PrimeRanks.nth_eq 444 (by decide)]
  decide +kernel

private theorem t446 : T 446 := by
  refine ⟨5, ?_⟩
  rw [PrimeRanks.nth_eq 445 (by decide)]
  decide +kernel

private theorem t458 : T 458 := by
  refine ⟨9, ?_⟩
  rw [PrimeRanks.nth_eq 457 (by decide)]
  decide +kernel

private theorem bounded {s : Set (ℕ × ℕ × ℕ)} (n : ℕ)
    (h : ∀ x ∈ s, x.1 + x.2.1 + x.2.2 = n) : s.Finite := by
  apply (((Set.finite_Iic n).prod ((Set.finite_Iic n).prod (Set.finite_Iic n)))).subset
  intro x hx
  have e := h x hx
  exact ⟨show x.1 ≤ n by omega, show x.2.1 ≤ n by omega, show x.2.2 ≤ n by omega⟩

private abbrev Row (i : ℕ) : Prop :=
  let n := 2 * i
  ∃ x : ℕ × ℕ × ℕ, 0 < x.1 ∧ x.1 ≤ x.2.1 ∧ x.2.1 ≤ x.2.2 ∧
    x.1 + x.2.1 + x.2.2 = n ∧ T x.1 ∧ T x.2.1 ∧ T x.2.2

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases152 (i : ℕ) (lo : 152 ≤ i) (hi : i ≤ 166) : Row i := by
  interval_cases i
  · exact ⟨(64, 74, 166), by decide, by decide, by decide, by decide, t64, t74, t166⟩
  · exact ⟨(41, 99, 166), by decide, by decide, by decide, by decide, t41, t99, t166⟩
  · exact ⟨(5, 125, 178), by decide, by decide, by decide, by decide, t5, t125, t178⟩
  · exact ⟨(19, 125, 166), by decide, by decide, by decide, by decide, t19, t125, t166⟩
  · exact ⟨(62, 125, 125), by decide, by decide, by decide, by decide, t62, t125, t125⟩
  · exact ⟨(64, 125, 125), by decide, by decide, by decide, by decide, t64, t125, t125⟩
  · exact ⟨(74, 76, 166), by decide, by decide, by decide, by decide, t74, t76, t166⟩
  · exact ⟨(94, 99, 125), by decide, by decide, by decide, by decide, t94, t99, t125⟩
  · exact ⟨(14, 125, 181), by decide, by decide, by decide, by decide, t14, t125, t181⟩
  · exact ⟨(31, 125, 166), by decide, by decide, by decide, by decide, t31, t125, t166⟩
  · exact ⟨(74, 125, 125), by decide, by decide, by decide, by decide, t74, t125, t125⟩
  · exact ⟨(76, 125, 125), by decide, by decide, by decide, by decide, t76, t125, t125⟩
  · exact ⟨(63, 99, 166), by decide, by decide, by decide, by decide, t63, t99, t166⟩
  · exact ⟨(76, 76, 178), by decide, by decide, by decide, by decide, t76, t76, t178⟩
  · exact ⟨(41, 125, 166), by decide, by decide, by decide, by decide, t41, t125, t166⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases167 (i : ℕ) (lo : 167 ≤ i) (hi : i ≤ 181) : Row i := by
  interval_cases i
  · exact ⟨(2, 166, 166), by decide, by decide, by decide, by decide, t2, t166, t166⟩
  · exact ⟨(4, 166, 166), by decide, by decide, by decide, by decide, t4, t166, t166⟩
  · exact ⟨(6, 166, 166), by decide, by decide, by decide, by decide, t6, t166, t166⟩
  · exact ⟨(8, 166, 166), by decide, by decide, by decide, by decide, t8, t166, t166⟩
  · exact ⟨(62, 99, 181), by decide, by decide, by decide, by decide, t62, t99, t181⟩
  · exact ⟨(94, 125, 125), by decide, by decide, by decide, by decide, t94, t125, t125⟩
  · exact ⟨(14, 166, 166), by decide, by decide, by decide, by decide, t14, t166, t166⟩
  · exact ⟨(4, 166, 178), by decide, by decide, by decide, by decide, t4, t166, t178⟩
  · exact ⟨(6, 166, 178), by decide, by decide, by decide, by decide, t6, t166, t178⟩
  · exact ⟨(8, 166, 178), by decide, by decide, by decide, by decide, t8, t166, t178⟩
  · exact ⟨(63, 125, 166), by decide, by decide, by decide, by decide, t63, t125, t166⟩
  · exact ⟨(12, 166, 178), by decide, by decide, by decide, by decide, t12, t166, t178⟩
  · exact ⟨(2, 178, 178), by decide, by decide, by decide, by decide, t2, t178, t178⟩
  · exact ⟨(4, 178, 178), by decide, by decide, by decide, by decide, t4, t178, t178⟩
  · exact ⟨(6, 178, 178), by decide, by decide, by decide, by decide, t6, t178, t178⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases182 (i : ℕ) (lo : 182 ≤ i) (hi : i ≤ 196) : Row i := by
  interval_cases i
  · exact ⟨(32, 166, 166), by decide, by decide, by decide, by decide, t32, t166, t166⟩
  · exact ⟨(34, 166, 166), by decide, by decide, by decide, by decide, t34, t166, t166⟩
  · exact ⟨(12, 178, 178), by decide, by decide, by decide, by decide, t12, t178, t178⟩
  · exact ⟨(79, 125, 166), by decide, by decide, by decide, by decide, t79, t125, t166⟩
  · exact ⟨(46, 63, 263), by decide, by decide, by decide, by decide, t46, t63, t263⟩
  · exact ⟨(94, 99, 181), by decide, by decide, by decide, by decide, t94, t99, t181⟩
  · exact ⟨(32, 166, 178), by decide, by decide, by decide, by decide, t32, t166, t178⟩
  · exact ⟨(46, 166, 166), by decide, by decide, by decide, by decide, t46, t166, t166⟩
  · exact ⟨(21, 178, 181), by decide, by decide, by decide, by decide, t21, t178, t181⟩
  · exact ⟨(79, 125, 178), by decide, by decide, by decide, by decide, t79, t125, t178⟩
  · exact ⟨(64, 99, 221), by decide, by decide, by decide, by decide, t64, t99, t221⟩
  · exact ⟨(41, 94, 251), by decide, by decide, by decide, by decide, t41, t94, t251⟩
  · exact ⟨(32, 178, 178), by decide, by decide, by decide, by decide, t32, t178, t178⟩
  · exact ⟨(99, 125, 166), by decide, by decide, by decide, by decide, t99, t125, t166⟩
  · exact ⟨(5, 166, 221), by decide, by decide, by decide, by decide, t5, t166, t221⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases197 (i : ℕ) (lo : 197 ≤ i) (hi : i ≤ 211) : Row i := by
  interval_cases i
  · exact ⟨(62, 166, 166), by decide, by decide, by decide, by decide, t62, t166, t166⟩
  · exact ⟨(64, 166, 166), by decide, by decide, by decide, by decide, t64, t166, t166⟩
  · exact ⟨(41, 94, 263), by decide, by decide, by decide, by decide, t41, t94, t263⟩
  · exact ⟨(41, 178, 181), by decide, by decide, by decide, by decide, t41, t178, t181⟩
  · exact ⟨(46, 178, 178), by decide, by decide, by decide, by decide, t46, t178, t178⟩
  · exact ⟨(2, 181, 221), by decide, by decide, by decide, by decide, t2, t181, t221⟩
  · exact ⟨(74, 166, 166), by decide, by decide, by decide, by decide, t74, t166, t166⟩
  · exact ⟨(76, 166, 166), by decide, by decide, by decide, by decide, t76, t166, t166⟩
  · exact ⟨(63, 166, 181), by decide, by decide, by decide, by decide, t63, t166, t181⟩
  · exact ⟨(62, 99, 251), by decide, by decide, by decide, by decide, t62, t99, t251⟩
  · exact ⟨(12, 181, 221), by decide, by decide, by decide, by decide, t12, t181, t221⟩
  · exact ⟨(125, 125, 166), by decide, by decide, by decide, by decide, t125, t125, t166⟩
  · exact ⟨(62, 178, 178), by decide, by decide, by decide, by decide, t62, t178, t178⟩
  · exact ⟨(64, 178, 178), by decide, by decide, by decide, by decide, t64, t178, t178⟩
  · exact ⟨(63, 178, 181), by decide, by decide, by decide, by decide, t63, t178, t181⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases212 (i : ℕ) (lo : 212 ≤ i) (hi : i ≤ 226) : Row i := by
  interval_cases i
  · exact ⟨(7, 166, 251), by decide, by decide, by decide, by decide, t7, t166, t251⟩
  · exact ⟨(94, 166, 166), by decide, by decide, by decide, by decide, t94, t166, t166⟩
  · exact ⟨(125, 125, 178), by decide, by decide, by decide, by decide, t125, t125, t178⟩
  · exact ⟨(74, 178, 178), by decide, by decide, by decide, by decide, t74, t178, t178⟩
  · exact ⟨(76, 178, 178), by decide, by decide, by decide, by decide, t76, t178, t178⟩
  · exact ⟨(32, 181, 221), by decide, by decide, by decide, by decide, t32, t181, t221⟩
  · exact ⟨(34, 181, 221), by decide, by decide, by decide, by decide, t34, t181, t221⟩
  · exact ⟨(94, 166, 178), by decide, by decide, by decide, by decide, t94, t166, t178⟩
  · exact ⟨(41, 178, 221), by decide, by decide, by decide, by decide, t41, t178, t221⟩
  · exact ⟨(1, 63, 378), by decide, by decide, by decide, by decide, t1, t63, t378⟩
  · exact ⟨(12, 181, 251), by decide, by decide, by decide, by decide, t12, t181, t251⟩
  · exact ⟨(99, 166, 181), by decide, by decide, by decide, by decide, t99, t166, t181⟩
  · exact ⟨(46, 181, 221), by decide, by decide, by decide, by decide, t46, t181, t221⟩
  · exact ⟨(94, 178, 178), by decide, by decide, by decide, by decide, t94, t178, t178⟩
  · exact ⟨(76, 125, 251), by decide, by decide, by decide, by decide, t76, t125, t251⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases227 (i : ℕ) (lo : 227 ≤ i) (hi : i ≤ 241) : Row i := by
  interval_cases i
  · exact ⟨(12, 64, 378), by decide, by decide, by decide, by decide, t12, t64, t378⟩
  · exact ⟨(12, 181, 263), by decide, by decide, by decide, by decide, t12, t181, t263⟩
  · exact ⟨(99, 178, 181), by decide, by decide, by decide, by decide, t99, t178, t181⟩
  · exact ⟨(31, 166, 263), by decide, by decide, by decide, by decide, t31, t166, t263⟩
  · exact ⟨(63, 178, 221), by decide, by decide, by decide, by decide, t63, t178, t221⟩
  · exact ⟨(62, 181, 221), by decide, by decide, by decide, by decide, t62, t181, t221⟩
  · exact ⟨(64, 181, 221), by decide, by decide, by decide, by decide, t64, t181, t221⟩
  · exact ⟨(14, 76, 378), by decide, by decide, by decide, by decide, t14, t76, t378⟩
  · exact ⟨(94, 125, 251), by decide, by decide, by decide, by decide, t94, t125, t251⟩
  · exact ⟨(125, 166, 181), by decide, by decide, by decide, by decide, t125, t166, t181⟩
  · exact ⟨(32, 64, 378), by decide, by decide, by decide, by decide, t32, t64, t378⟩
  · exact ⟨(74, 181, 221), by decide, by decide, by decide, by decide, t74, t181, t221⟩
  · exact ⟨(76, 181, 221), by decide, by decide, by decide, by decide, t76, t181, t221⟩
  · exact ⟨(63, 166, 251), by decide, by decide, by decide, by decide, t63, t166, t251⟩
  · exact ⟨(94, 125, 263), by decide, by decide, by decide, by decide, t94, t125, t263⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases242 (i : ℕ) (lo : 242 ≤ i) (hi : i ≤ 256) : Row i := by
  interval_cases i
  · exact ⟨(125, 178, 181), by decide, by decide, by decide, by decide, t125, t178, t181⟩
  · exact ⟨(99, 166, 221), by decide, by decide, by decide, by decide, t99, t166, t221⟩
  · exact ⟨(31, 79, 378), by decide, by decide, by decide, by decide, t31, t79, t378⟩
  · exact ⟨(46, 181, 263), by decide, by decide, by decide, by decide, t46, t181, t263⟩
  · exact ⟨(8, 221, 263), by decide, by decide, by decide, by decide, t8, t221, t263⟩
  · exact ⟨(62, 181, 251), by decide, by decide, by decide, by decide, t62, t181, t251⟩
  · exact ⟨(94, 181, 221), by decide, by decide, by decide, by decide, t94, t181, t221⟩
  · exact ⟨(166, 166, 166), by decide, by decide, by decide, by decide, t166, t166, t166⟩
  · exact ⟨(46, 76, 378), by decide, by decide, by decide, by decide, t46, t76, t378⟩
  · exact ⟨(62, 62, 378), by decide, by decide, by decide, by decide, t62, t62, t378⟩
  · exact ⟨(32, 94, 378), by decide, by decide, by decide, by decide, t32, t94, t378⟩
  · exact ⟨(74, 181, 251), by decide, by decide, by decide, by decide, t74, t181, t251⟩
  · exact ⟨(76, 181, 251), by decide, by decide, by decide, by decide, t76, t181, t251⟩
  · exact ⟨(166, 166, 178), by decide, by decide, by decide, by decide, t166, t166, t178⟩
  · exact ⟨(125, 166, 221), by decide, by decide, by decide, by decide, t125, t166, t221⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases257 (i : ℕ) (lo : 257 ≤ i) (hi : i ≤ 271) : Row i := by
  interval_cases i
  · exact ⟨(62, 74, 378), by decide, by decide, by decide, by decide, t62, t74, t378⟩
  · exact ⟨(74, 221, 221), by decide, by decide, by decide, by decide, t74, t221, t221⟩
  · exact ⟨(76, 221, 221), by decide, by decide, by decide, by decide, t76, t221, t221⟩
  · exact ⟨(76, 181, 263), by decide, by decide, by decide, by decide, t76, t181, t263⟩
  · exact ⟨(166, 178, 178), by decide, by decide, by decide, by decide, t166, t178, t178⟩
  · exact ⟨(125, 178, 221), by decide, by decide, by decide, by decide, t125, t178, t221⟩
  · exact ⟨(94, 181, 251), by decide, by decide, by decide, by decide, t94, t181, t251⟩
  · exact ⟨(166, 181, 181), by decide, by decide, by decide, by decide, t166, t181, t181⟩
  · exact ⟨(46, 221, 263), by decide, by decide, by decide, by decide, t46, t221, t263⟩
  · exact ⟨(41, 46, 445), by decide, by decide, by decide, by decide, t41, t46, t445⟩
  · exact ⟨(178, 178, 178), by decide, by decide, by decide, by decide, t178, t178, t178⟩
  · exact ⟨(94, 221, 221), by decide, by decide, by decide, by decide, t94, t221, t221⟩
  · exact ⟨(94, 181, 263), by decide, by decide, by decide, by decide, t94, t181, t263⟩
  · exact ⟨(178, 181, 181), by decide, by decide, by decide, by decide, t178, t181, t181⟩
  · exact ⟨(125, 166, 251), by decide, by decide, by decide, by decide, t125, t166, t251⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases272 (i : ℕ) (lo : 272 ≤ i) (hi : i ≤ 286) : Row i := by
  interval_cases i
  · exact ⟨(41, 125, 378), by decide, by decide, by decide, by decide, t41, t125, t378⟩
  · exact ⟨(32, 251, 263), by decide, by decide, by decide, by decide, t32, t251, t263⟩
  · exact ⟨(46, 251, 251), by decide, by decide, by decide, by decide, t46, t251, t251⟩
  · exact ⟨(41, 63, 446), by decide, by decide, by decide, by decide, t41, t63, t446⟩
  · exact ⟨(31, 63, 458), by decide, by decide, by decide, by decide, t31, t63, t458⟩
  · exact ⟨(125, 166, 263), by decide, by decide, by decide, by decide, t125, t166, t263⟩
  · exact ⟨(79, 99, 378), by decide, by decide, by decide, by decide, t79, t99, t378⟩
  · exact ⟨(32, 263, 263), by decide, by decide, by decide, by decide, t32, t263, t263⟩
  · exact ⟨(34, 263, 263), by decide, by decide, by decide, by decide, t34, t263, t263⟩
  · exact ⟨(41, 63, 458), by decide, by decide, by decide, by decide, t41, t63, t458⟩
  · exact ⟨(62, 251, 251), by decide, by decide, by decide, by decide, t62, t251, t251⟩
  · exact ⟨(64, 251, 251), by decide, by decide, by decide, by decide, t64, t251, t251⟩
  · exact ⟨(166, 181, 221), by decide, by decide, by decide, by decide, t166, t181, t221⟩
  · exact ⟨(62, 62, 446), by decide, by decide, by decide, by decide, t62, t62, t446⟩
  · exact ⟨(46, 263, 263), by decide, by decide, by decide, by decide, t46, t263, t263⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases287 (i : ℕ) (lo : 287 ≤ i) (hi : i ≤ 301) : Row i := by
  interval_cases i
  · exact ⟨(4, 125, 445), by decide, by decide, by decide, by decide, t4, t125, t445⟩
  · exact ⟨(74, 251, 251), by decide, by decide, by decide, by decide, t74, t251, t251⟩
  · exact ⟨(76, 251, 251), by decide, by decide, by decide, by decide, t76, t251, t251⟩
  · exact ⟨(178, 181, 221), by decide, by decide, by decide, by decide, t178, t181, t221⟩
  · exact ⟨(79, 125, 378), by decide, by decide, by decide, by decide, t79, t125, t378⟩
  · exact ⟨(14, 125, 445), by decide, by decide, by decide, by decide, t14, t125, t445⟩
  · exact ⟨(62, 79, 445), by decide, by decide, by decide, by decide, t62, t79, t445⟩
  · exact ⟨(62, 263, 263), by decide, by decide, by decide, by decide, t62, t263, t263⟩
  · exact ⟨(64, 263, 263), by decide, by decide, by decide, by decide, t64, t263, t263⟩
  · exact ⟨(21, 125, 446), by decide, by decide, by decide, by decide, t21, t125, t446⟩
  · exact ⟨(74, 74, 446), by decide, by decide, by decide, by decide, t74, t74, t446⟩
  · exact ⟨(94, 251, 251), by decide, by decide, by decide, by decide, t94, t251, t251⟩
  · exact ⟨(166, 181, 251), by decide, by decide, by decide, by decide, t166, t181, t251⟩
  · exact ⟨(74, 263, 263), by decide, by decide, by decide, by decide, t74, t263, t263⟩
  · exact ⟨(76, 263, 263), by decide, by decide, by decide, by decide, t76, t263, t263⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases302 (i : ℕ) (lo : 302 ≤ i) (hi : i ≤ 302) : Row i := by
  interval_cases i
  · exact ⟨(34, 125, 445), by decide, by decide, by decide, by decide, t34, t125, t445⟩

set_option maxHeartbeats 2000000 in
private theorem allCases (i : ℕ) (lo : 152 ≤ i) (hi : i ≤ 302) : Row i := by
  by_cases h166 : i ≤ 166
  · exact cases152 i (by omega) h166
  by_cases h181 : i ≤ 181
  · exact cases167 i (by omega) h181
  by_cases h196 : i ≤ 196
  · exact cases182 i (by omega) h196
  by_cases h211 : i ≤ 211
  · exact cases197 i (by omega) h211
  by_cases h226 : i ≤ 226
  · exact cases212 i (by omega) h226
  by_cases h241 : i ≤ 241
  · exact cases227 i (by omega) h241
  by_cases h256 : i ≤ 256
  · exact cases242 i (by omega) h256
  by_cases h271 : i ≤ 271
  · exact cases257 i (by omega) h271
  by_cases h286 : i ≤ 286
  · exact cases272 i (by omega) h286
  by_cases h301 : i ≤ 301
  · exact cases287 i (by omega) h301
  exact cases302 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a242976_R2_H1_R1_H2_R1.H1 := by
  intro n hl hu he
  obtain ⟨i, hi⟩ := he
  unfold a
  apply (Set.ncard_pos (bounded n (fun _ h => h.2.2.2.1))).2
  have hn : n = 2 * i := by omega
  subst hn
  exact allCases i (by omega) (by omega)
