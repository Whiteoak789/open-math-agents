import OMAReductions.R_oeis_a308411_R1_H2_R1_H2_R1

-- Step oeis-a308411.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a308411.R1.H2.R1.H2.R1
-- Credit: @Cube-Oakley
-- H1 := ∀ n : ℕ, 500 < n → n ≤ 1000 → ∃ i j k : ℕ, 0 < k ∧ (n : ℤ) = 2 ^ i * 3 ^ j + s k

-- Zhi-Wei Sun's conjecture (https://oeis.org/A308411) for 500 < n ≤ 1000: each n is written
-- explicitly as 2^i 3^j + A008347(k), with k ≤ 255.

namespace OMA.P_oeis_a308411_R1_H2_R1_H2_R1_H1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3ee30b350a289e8b3cc2c6354a0ef9515691a723/proofs/oeis-a308411.R1.H2.R1.H1.lean#L2-L100 (via LTS Wiki)
-- Credit: @KoaOkano (https://github.com/lefttosolve2/open-math-agents/pull/356198), with the prime table extended
open Finset (Icc)
open Nat

-- Evaluate alternating sums of the first 104 primes.

-- proofs/oeis-a246810.R1.H1.lean, via my A246810 interval proof.
namespace PrimeRanks


def wheel : ℕ := 0x5628da9dc960ba04d0efe0e71eb66ae0eba4032ef99e0395b390ee5e47e07a4ef89bfde0cf710a6253453c89dc1c94a0baf8bd26ea7e578b6e70f7efc204c57ddd1c844822ed27a0d951b8869713edaed299fc113ca07505dbb7ffb44bb7595a33890b6db909ead3b0964431f97e673668cac0000000000000000000000000000000000000000000

theorem wheel_eq : wheel = factorial 179 := by decide +kernel

def flag (n : ℕ) : ℕ :=
  if n ≤ 179 then if n.Prime then 1 else 0
  else if n.gcd wheel = 1 then 1 else 0

theorem flag_eq (n : ℕ) (hn : n < 180^2) :
    flag n = if n.Prime then 1 else 0 := by
  by_cases h : n ≤ 179
  · simp only [flag, if_pos h]
  · have eqv : n.Coprime wheel ↔ n.Prime := by
      rw [wheel_eq, coprime_factorial_iff (by omega : n ≠ 1)]
      constructor
      · intro hmin
        by_contra hnp
        have hsq := minFac_sq_le_self (by omega : 0 < n) hnp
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
    count Nat.Prime (base+k) = count Nat.Prime base + countInterval base k := by
  induction k with
  | zero => simp [countInterval]
  | succ k ih =>
    rw [add_succ, count_succ, ih (by omega), countInterval,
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

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
theorem steps : ∀ i : Fin 300, Step i.val := by decide +kernel

theorem prime_count (i : ℕ) (hi : i ≤ 300) :
    count Nat.Prime (primeAt i) = i := by
  induction i with
  | zero => decide +kernel
  | succ i ih =>
    obtain ⟨hlt, hq, _, _, hgap⟩ := steps ⟨i, by omega⟩
    change primeAt i < primeAt (i+1) at hlt
    change primeAt (i+1) < 180^2 at hq
    change countInterval (primeAt i) (primeAt (i+1)-primeAt i) = 1 at hgap
    have hadd := add_sub_of_le hlt.le
    have h := count_add_interval (primeAt i) (primeAt (i+1)-primeAt i) (by omega)
    rw [hadd, hgap, ih (by omega)] at h
    exact h

theorem nth_eq (j : ℕ) (hj : j < 300) :
    nth Nat.Prime j = primeAt j := by
  obtain ⟨hlt, hq, hp, _, _⟩ := steps ⟨j, hj⟩
  change primeAt j < primeAt (j+1) at hlt
  change primeAt (j+1) < 180^2 at hq
  change flag (primeAt j) = 1 at hp
  have hprime : (primeAt j).Prime := by
    by_contra hn
    simp [flag_eq _ (hlt.trans hq), hn] at hp
  have hc := prime_count j hj.le
  simpa only [hc] using Nat.nth_count hprime

end PrimeRanks

open OMA.S_oeis_a308411

private def val (k : ℕ) : ℤ :=
  ∑ m ∈ Icc 1 k, (-1) ^ (k-m) * (PrimeRanks.primeAt (m-1) : ℤ)

private theorem agrees (k : ℕ) (hk : k ≤ 255) : s k = val k := by
  apply Finset.sum_congr rfl
  intro i hi
  have h := Finset.mem_Icc.1 hi
  rw [pr, PrimeRanks.nth_eq _ (by omega)]

private def ok (n : ℕ) (w : ℕ × ℕ × ℕ) : Bool :=
  decide (0 < w.2.2) && decide (w.2.2 ≤ 255) && decide ((n : ℤ) = 2 ^ w.1 * 3 ^ w.2.1 + val w.2.2)

private def chk : ℕ → List (ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | n, w :: ws => ok n w && chk (n+1) ws

private abbrev Goal (n : ℕ) : Prop := ∃ i j k : ℕ, 0 < k ∧ (n : ℤ) = 2 ^ i * 3 ^ j + s k

private theorem chk_sound (ws : List (ℕ × ℕ × ℕ)) : ∀ n m : ℕ, chk n ws = true → n ≤ m →
    m < n + ws.length → Goal m := by
  induction ws with
  | nil => intro n m _ h1 h2; simp at h2; omega
  | cons w ws ih =>
    intro n m h h1 h2
    simp only [chk, Bool.and_eq_true] at h
    by_cases hm : m = n
    · subst hm
      have hw := h.1
      simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at hw
      exact ⟨w.1, w.2.1, w.2.2, hw.1.1, by rw [agrees _ hw.1.2]; exact hw.2⟩
    · simp only [List.length_cons] at h2
      exact ih (n+1) m h.2 (by omega) (by omega)

private def w0 : List (ℕ × ℕ × ℕ) := [(0,5,87), (1,5,9), (4,3,38), (1,5,11), (1,5,12), (3,3,99), (1,5,14), (1,5,13), (4,3,40), (5,2,77), (4,3,42), (1,5,15), (9,0,2), (9,0,1), (9,0,4), (9,0,3), (9,0,6), (1,5,17), (9,0,8), (9,0,5), (5,2,98), (7,1,53), (7,1,64), (9,0,7), (9,0,10), (1,5,21), (4,3,48), (9,0,9), (4,3,50), (9,0,11), (9,0,12), (0,5,114), (9,0,14), (9,0,13), (1,5,26), (3,3,109), (2,4,92), (9,0,15), (9,0,16), (1,5,27), (9,0,18), (1,5,29), (1,5,30), (9,0,17), (9,0,20), (2,4,77), (1,5,32), (4,3,45), (1,5,34), (9,0,19)]
set_option maxHeartbeats 4000000 in
private theorem c0 : chk 501 w0 = true := by decide +kernel
private theorem l0 : w0.length = 50 := rfl

private def w1 : List (ℕ × ℕ × ℕ) := [(9,0,22), (9,0,21), (4,3,58), (5,2,91), (5,2,104), (9,0,23), (9,0,24), (7,1,65), (7,1,78), (4,3,47), (9,0,26), (1,5,33), (1,5,40), (9,0,25), (9,0,28), (9,0,27), (1,5,44), (9,0,29), (9,0,30), (4,3,53), (4,3,64), (1,5,35), (9,0,32), (1,4,139), (9,0,34), (4,3,55), (6,2,2), (6,2,1), (6,2,4), (6,2,3), (6,2,6), (9,0,31), (6,2,8), (6,2,5), (7,1,90), (7,1,71), (5,2,116), (6,2,7), (6,2,10), (4,3,61), (9,0,42), (6,2,9), (9,0,44), (6,2,11), (6,2,12), (3,3,129), (6,2,14), (6,2,13), (1,5,54), (7,1,75)]
set_option maxHeartbeats 4000000 in
private theorem c1 : chk 551 w1 = true := by decide +kernel
private theorem l1 : w1.length = 50 := rfl

private def w2 : List (ℕ × ℕ × ℕ) := [(7,1,94), (6,2,15), (6,2,16), (9,0,37), (6,2,18), (4,3,65), (9,0,48), (6,2,17), (6,2,20), (7,1,79), (1,5,60), (2,4,97), (2,4,114), (6,2,19), (6,2,22), (6,2,21), (4,3,82), (1,5,49), (4,3,84), (6,2,23), (6,2,24), (1,5,51), (4,3,86), (9,0,43), (6,2,26), (2,4,103), (2,4,118), (6,2,25), (6,2,28), (6,2,27), (9,0,56), (6,2,29), (6,2,30), (4,3,71), (1,5,68), (1,5,57), (6,2,32), (2,4,107), (6,2,34), (9,0,47), (6,2,36), (1,5,59), (1,5,72), (9,0,49), (4,3,92), (6,2,31), (6,2,38), (9,0,51), (3,4,2), (3,4,1)]
set_option maxHeartbeats 4000000 in
private theorem c2 : chk 601 w2 = true := by decide +kernel
private theorem l2 : w2.length = 50 := rfl

private def w3 : List (ℕ × ℕ × ℕ) := [(3,4,4), (3,4,3), (3,4,6), (4,3,77), (3,4,8), (3,4,5), (6,2,44), (1,5,63), (6,2,46), (3,4,7), (3,4,10), (6,2,35), (9,0,70), (3,4,9), (4,3,98), (3,4,11), (3,4,12), (6,2,37), (3,4,14), (3,4,13), (6,2,48), (6,2,39), (6,2,50), (3,4,15), (3,4,16), (2,4,121), (3,4,18), (6,2,41), (6,2,52), (3,4,17), (3,4,20), (5,2,133), (4,3,100), (9,0,63), (1,5,88), (3,4,19), (3,4,22), (3,4,21), (6,2,54), (4,3,87), (0,5,151), (3,4,23), (3,4,24), (4,3,89), (6,2,56), (1,5,73), (3,4,26), (4,3,91), (9,0,84), (3,4,25)]
set_option maxHeartbeats 4000000 in
private theorem c3 : chk 651 w3 = true := by decide +kernel
private theorem l3 : w3.length = 50 := rfl

private def w4 : List (ℕ × ℕ × ℕ) := [(3,4,28), (3,4,27), (9,0,86), (3,4,29), (3,4,30), (4,3,93), (1,5,96), (6,2,49), (3,4,32), (9,0,69), (3,4,34), (6,2,51), (3,4,36), (6,2,53), (6,2,64), (1,4,175), (5,2,150), (3,4,31), (3,4,38), (6,2,55), (4,3,114), (9,0,73), (6,1,188), (3,4,33), (3,4,40), (6,2,57), (3,4,42), (9,0,75), (3,4,44), (0,6,2), (0,6,1), (0,6,4), (0,6,3), (0,6,6), (4,3,118), (0,6,8), (0,6,5), (9,0,79), (6,2,74), (3,4,37), (0,6,7), (0,6,10), (3,4,48), (3,4,39), (0,6,9), (4,3,107), (0,6,11), (0,6,12), (2,4,148), (0,6,14)]
set_option maxHeartbeats 4000000 in
private theorem c4 : chk 701 w4 = true := by decide +kernel
private theorem l4 : w4.length = 50 := rfl

private def w5 : List (ℕ × ℕ × ℕ) := [(0,6,13), (1,5,91), (1,5,104), (3,3,171), (0,6,15), (0,6,16), (2,4,152), (0,6,18), (6,2,80), (3,4,43), (0,6,17), (0,6,20), (6,2,84), (3,4,45), (1,5,108), (5,2,157), (0,6,19), (0,6,22), (8,1,2), (8,1,1), (8,1,4), (8,1,3), (8,1,6), (0,6,24), (8,1,8), (8,1,5), (6,2,90), (0,6,26), (9,0,104), (8,1,7), (8,1,10), (0,6,28), (0,6,27), (8,1,9), (0,6,29), (8,1,11), (8,1,12), (1,5,103), (8,1,14), (8,1,13), (3,4,66), (0,6,34), (6,2,94), (8,1,15), (8,1,16), (4,3,125), (8,1,18), (3,4,57), (0,6,31), (8,1,17)]
set_option maxHeartbeats 4000000 in
private theorem c5 : chk 751 w5 = true := by decide +kernel
private theorem l5 : w5.length = 50 := rfl

private def w6 : List (ℕ × ℕ × ℕ) := [(8,1,20), (6,2,79), (4,3,136), (3,4,59), (0,6,33), (8,1,19), (8,1,22), (8,1,21), (6,2,98), (0,6,44), (3,4,74), (8,1,23), (8,1,24), (9,0,103), (0,6,35), (9,0,105), (8,1,26), (4,3,131), (2,4,176), (8,1,25), (8,1,28), (8,1,27), (3,4,78), (8,1,29), (8,1,30), (0,6,50), (6,2,100), (6,2,85), (8,1,32), (1,5,117), (8,1,34), (0,6,52), (8,1,36), (6,2,87), (3,4,84), (3,4,67), (6,2,102), (8,1,31), (8,1,38), (8,0,185), (0,6,43), (0,6,54), (6,2,104), (8,1,33), (8,1,40), (3,4,69), (8,1,42), (0,6,56), (8,1,44), (0,6,58)]
set_option maxHeartbeats 4000000 in
private theorem c6 : chk 801 w6 = true := by decide +kernel
private theorem l6 : w6.length = 50 := rfl

private def w7 : List (ℕ × ℕ × ℕ) := [(8,1,46), (7,0,231), (4,3,146), (8,1,35), (6,2,108), (9,0,117), (0,6,47), (3,4,73), (9,0,128), (8,1,37), (0,6,49), (9,0,119), (8,1,48), (8,1,39), (5,3,2), (5,3,1), (5,3,4), (5,3,3), (5,3,6), (8,1,41), (5,3,8), (5,3,5), (0,6,55), (3,4,79), (6,2,116), (5,3,7), (5,3,10), (0,6,68), (0,6,57), (5,3,9), (8,1,54), (5,3,11), (5,3,12), (8,1,45), (5,3,14), (5,3,13), (8,1,56), (1,5,137), (8,1,58), (5,3,15), (5,3,16), (0,6,74), (5,3,18), (3,4,83), (7,1,180), (5,3,17), (5,3,20), (9,0,131), (3,4,100), (8,1,49)]
set_option maxHeartbeats 4000000 in
private theorem c7 : chk 851 w7 = true := by decide +kernel
private theorem l7 : w7.length = 50 := rfl

private def w8 : List (ℕ × ℕ × ℕ) := [(0,6,63), (5,3,19), (5,3,22), (5,3,21), (0,5,211), (8,1,53), (8,1,64), (5,3,23), (5,3,24), (3,4,89), (8,1,66), (8,1,55), (5,3,26), (0,6,82), (3,4,104), (5,3,25), (5,3,28), (5,3,27), (8,1,70), (5,3,29), (5,3,30), (3,4,93), (6,2,128), (8,1,59), (5,3,32), (8,1,61), (5,3,34), (0,6,88), (5,3,36), (0,6,90), (0,6,71), (6,2,123), (6,2,132), (5,3,31), (5,3,38), (3,4,97), (3,4,114), (3,4,99), (0,6,73), (5,3,33), (5,3,40), (8,1,65), (5,3,42), (3,4,101), (5,3,44), (0,6,94), (5,3,46), (6,2,127), (9,0,154), (5,3,35)]
set_option maxHeartbeats 4000000 in
private theorem c8 : chk 901 w8 = true := by decide +kernel
private theorem l8 : w8.length = 50 := rfl

private def w9 : List (ℕ × ℕ × ℕ) := [(0,6,77), (3,4,105), (8,1,82), (3,3,235), (0,6,79), (5,3,37), (3,4,120), (4,2,255), (5,3,48), (5,3,39), (5,3,50), (0,6,98), (9,0,158), (1,5,157), (0,6,81), (5,3,41), (5,3,52), (3,4,109), (8,1,90), (8,1,71), (1,5,174), (1,5,159), (2,5,2), (2,5,1), (2,5,4), (2,5,3), (2,5,6), (8,1,73), (2,5,8), (2,5,5), (0,6,85), (9,0,155), (5,3,56), (2,5,7), (2,5,10), (4,3,175), (0,6,87), (2,5,9), (5,3,60), (2,5,11), (2,5,12), (5,3,47), (2,5,14), (2,5,13), (0,6,91), (5,3,49), (6,2,146), (2,5,15), (2,5,16), (5,3,51)]
set_option maxHeartbeats 4000000 in
private theorem c9 : chk 951 w9 = true := by decide +kernel
private theorem l9 : w9.length = 50 := rfl

end OMA.P_oeis_a308411_R1_H2_R1_H2_R1_H1

open OMA.P_oeis_a308411_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a308411_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu
  by_cases h0 : n < 551
  · exact chk_sound _ _ n c0 (by omega) (by rw [l0]; omega)
  by_cases h1 : n < 601
  · exact chk_sound _ _ n c1 (by omega) (by rw [l1]; omega)
  by_cases h2 : n < 651
  · exact chk_sound _ _ n c2 (by omega) (by rw [l2]; omega)
  by_cases h3 : n < 701
  · exact chk_sound _ _ n c3 (by omega) (by rw [l3]; omega)
  by_cases h4 : n < 751
  · exact chk_sound _ _ n c4 (by omega) (by rw [l4]; omega)
  by_cases h5 : n < 801
  · exact chk_sound _ _ n c5 (by omega) (by rw [l5]; omega)
  by_cases h6 : n < 851
  · exact chk_sound _ _ n c6 (by omega) (by rw [l6]; omega)
  by_cases h7 : n < 901
  · exact chk_sound _ _ n c7 (by omega) (by rw [l7]; omega)
  by_cases h8 : n < 951
  · exact chk_sound _ _ n c8 (by omega) (by rw [l8]; omega)
  exact chk_sound _ _ n c9 (by omega) (by rw [l9]; omega)
