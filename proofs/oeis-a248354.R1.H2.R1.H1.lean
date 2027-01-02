import OMAReductions.R_oeis_a248354_R1_H2_R1

-- A248354 at scale k = 2: for each b from 4 to 7 the short rectangle has few hits.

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
  | 8 => 0x20e641a4828903f207a40e481590252042407c80790031ffa3fec7f78fe91fb23f4c7e88fbb1f6a3ecc7d68fa71f463e847ca8f7f1ed63d9c7ad8f591ea63d3c7a68f471e863cc47948f251e2e3c347858f071df23bbc7768edb1daa3b447618eb91d6e3ac474d8e951d1e3a1c73e8e751ce239ac72e8e59
  | 9 => 0x251e49f493c927324e2497c9299247248248dc918922b2452488c90f921d241a47ec8fa91ef23ce475c8e891c5238646ac8d391a52342466c8c69183230245bc8b4916322be45648a39145227244b489391152216441487e90f321e2439c86490c1217642c485790a5214642748499091210e421483d9079
  | 10 => 0x297a52dca5894a1293e5264a46947528e251bca359459289a5114a1d9433285e5084a0d93ff27f24fcc9f693eb27be4f649ea93c327764ebc9cf939d27264e449c5938727024dec9b6936926ce4d749ab934f26924d149a19337265a4c9c98c930d260e4bf496f92d1259a4b0495f92b9256a4acc9579297
  | 11 => 0x2db25b4cb6796c32d7a5ad4b5796a92d3e5a5cb4996752cde59b4b3496552c9e5914b1e96392c665894b0d96192c2a584cb0796092c0e57dcaeb95cd2b8a5704add95b52b36565cac8958f2b0655fcabe956b2ace5594aaf95492a865504a9e95372a5654a4a92951f2a2e5444a85950529ce538ca6a94cb
  | 12 => 0x31d66394c6f98d931ae6344c6398c1317262ccc5698a7313a626cc47988530fe61f4c3b987130ce6154c269849308660ecc1b9835303a604cc0397ff2fea5fccbf497e12faa5f2cbe497bf2f725eccbd2979f2f365e54bc6977b2eee5d8cbae97412e665c9cb91970f2e125be4b7b96ed2dd65b94b7096db
  | 13 => 0x36766cdcd989b2f364a6c8cd829aff35f66bccd719ad735aa6b3cd649ab935626ab4d559aa735266a24d439a7d34f669acd349a51349a68fcd1a9a2f345a688cd109a1734226814d0199fd33da676cce799c7336a66c4cd599a933466664ccb9993330265e4cad995132926514c99993132366454c7e98f5
  | 14 => 0x3b12761cebe9d7b3aea75c4eb49d633aba754cea59d413a7e74e4e9a9d233a42746ce849cf939e67384e649cb7396a7294e519c99391a722ce409c7338aa713ce259c45387a70cce169c2b384e7064e099c0937ee6fbcdec9bd737a26f14ddf9ba7373a6e44dc19b7f36e66dacdb29b5936aa6d3cda39b41
  | 15 => 0x3fc27f4cfdd9fb53f5e7e94fce9f993f2e7e44fc29f7b3eea7d9cfa89f4b3e927ce4f8d9f0f3e1a7c04f7e9ef73dde7b8cf6e9ecb3d8e7b14f609ebb3d5a7a84f4a9e8f3d1279c4f369e4f3c9a7924f1e9e2f3c567894f0b9e133c16781cf009df93bea7784eed9dd73b8a76dced99da73b4a767cecc9d95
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

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 8192 in
theorem steps0 : ∀ i : Fin 160, Step i.val := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 8192 in
theorem steps1 : ∀ i : Fin 160, Step (160 + i.val) := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 8192 in
theorem steps2 : ∀ i : Fin 160, Step (320 + i.val) := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 8192 in
theorem steps3 : ∀ i : Fin 160, Step (480 + i.val) := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 8192 in
theorem steps4 : ∀ i : Fin 160, Step (640 + i.val) := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 8192 in
theorem steps5 : ∀ i : Fin 161, Step (800 + i.val) := by decide +kernel

theorem stepAt (i : ℕ) (hi : i < 961) : Step i := by
  by_cases h0 : i < 160
  · exact steps0 ⟨i, h0⟩
  by_cases h1 : i < 320
  · have hs : Step (160 + (i - 160)) := steps1 ⟨i - 160, by omega⟩
    rwa [Nat.add_sub_of_le (by omega : 160 ≤ i)] at hs
  by_cases h2 : i < 480
  · have hs : Step (320 + (i - 320)) := steps2 ⟨i - 320, by omega⟩
    rwa [Nat.add_sub_of_le (by omega : 320 ≤ i)] at hs
  by_cases h3 : i < 640
  · have hs : Step (480 + (i - 480)) := steps3 ⟨i - 480, by omega⟩
    rwa [Nat.add_sub_of_le (by omega : 480 ≤ i)] at hs
  by_cases h4 : i < 800
  · have hs : Step (640 + (i - 640)) := steps4 ⟨i - 640, by omega⟩
    rwa [Nat.add_sub_of_le (by omega : 640 ≤ i)] at hs
  · have hs : Step (800 + (i - 800)) := steps5 ⟨i - 800, by omega⟩
    rwa [Nat.add_sub_of_le (by omega : 800 ≤ i)] at hs

set_option maxHeartbeats 8000000 in
theorem prime_count (i : ℕ) (hi : i ≤ 961) :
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

theorem nth_eq (j : ℕ) (hj : j < 961) :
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

open PrimeRanks

noncomputable def hits (i : ℕ) : ℕ :=
  ((Finset.Icc 1 4).filter
    (fun m => m + i ∣ Nat.nth Nat.Prime (m^2-1) + Nat.nth Nat.Prime (i^2-1))).card

private theorem nth0 : Nat.nth Nat.Prime 0 = 2 := by
  rw [nth_eq 0 (by decide)]
  decide +kernel

private theorem nth3 : Nat.nth Nat.Prime 3 = 7 := by
  rw [nth_eq 3 (by decide)]
  decide +kernel

private theorem nth8 : Nat.nth Nat.Prime 8 = 23 := by
  rw [nth_eq 8 (by decide)]
  decide +kernel

private theorem nth15 : Nat.nth Nat.Prime 15 = 53 := by
  rw [nth_eq 15 (by decide)]
  decide +kernel

private theorem nth_i16 : Nat.nth Nat.Prime (16^2-1) = 1619 := by
  rw [nth_eq (16^2-1) (by decide)]
  decide +kernel

private theorem nth_i17 : Nat.nth Nat.Prime (17^2-1) = 1879 := by
  rw [nth_eq (17^2-1) (by decide)]
  decide +kernel

private theorem nth_i18 : Nat.nth Nat.Prime (18^2-1) = 2143 := by
  rw [nth_eq (18^2-1) (by decide)]
  decide +kernel

private theorem nth_i19 : Nat.nth Nat.Prime (19^2-1) = 2437 := by
  rw [nth_eq (19^2-1) (by decide)]
  decide +kernel

private theorem nth_i20 : Nat.nth Nat.Prime (20^2-1) = 2741 := by
  rw [nth_eq (20^2-1) (by decide)]
  decide +kernel

private theorem nth_i21 : Nat.nth Nat.Prime (21^2-1) = 3083 := by
  rw [nth_eq (21^2-1) (by decide)]
  decide +kernel

private theorem nth_i22 : Nat.nth Nat.Prime (22^2-1) = 3461 := by
  rw [nth_eq (22^2-1) (by decide)]
  decide +kernel

private theorem nth_i23 : Nat.nth Nat.Prime (23^2-1) = 3803 := by
  rw [nth_eq (23^2-1) (by decide)]
  decide +kernel

private theorem nth_i24 : Nat.nth Nat.Prime (24^2-1) = 4211 := by
  rw [nth_eq (24^2-1) (by decide)]
  decide +kernel

private theorem nth_i25 : Nat.nth Nat.Prime (25^2-1) = 4637 := by
  rw [nth_eq (25^2-1) (by decide)]
  decide +kernel

private theorem nth_i26 : Nat.nth Nat.Prime (26^2-1) = 5051 := by
  rw [nth_eq (26^2-1) (by decide)]
  decide +kernel

private theorem nth_i27 : Nat.nth Nat.Prime (27^2-1) = 5519 := by
  rw [nth_eq (27^2-1) (by decide)]
  decide +kernel

private theorem nth_i28 : Nat.nth Nat.Prime (28^2-1) = 6007 := by
  rw [nth_eq (28^2-1) (by decide)]
  decide +kernel

private theorem nth_i29 : Nat.nth Nat.Prime (29^2-1) = 6481 := by
  rw [nth_eq (29^2-1) (by decide)]
  decide +kernel

private theorem nth_i30 : Nat.nth Nat.Prime (30^2-1) = 6997 := by
  rw [nth_eq (30^2-1) (by decide)]
  decide +kernel

private theorem nth_i31 : Nat.nth Nat.Prime (31^2-1) = 7573 := by
  rw [nth_eq (31^2-1) (by decide)]
  decide +kernel

private theorem hits16 : hits 16 = 0 := by
  rw [hits, Finset.card_filter_eq_zero_iff]
  intro m hm
  obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
  interval_cases m
  · rw [show (1 : ℕ) ^ 2 - 1 = 0 by decide, nth0, nth_i16]; decide
  · rw [show (2 : ℕ) ^ 2 - 1 = 3 by decide, nth3, nth_i16]; decide
  · rw [show (3 : ℕ) ^ 2 - 1 = 8 by decide, nth8, nth_i16]; decide
  · rw [show (4 : ℕ) ^ 2 - 1 = 15 by decide, nth15, nth_i16]; decide

private theorem hits17 : hits 17 = 1 := by
  rw [hits, Finset.card_eq_one]
  refine ⟨4, ?_⟩
  ext m
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · intro hm
    obtain ⟨hr, hd⟩ := hm
    obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hr
    interval_cases m
    · rw [show (1 : ℕ) ^ 2 - 1 = 0 by decide, nth0, nth_i17] at hd
      exact absurd hd (by decide : ¬ (1 + 17 ∣ 2 + 1879))
    · rw [show (2 : ℕ) ^ 2 - 1 = 3 by decide, nth3, nth_i17] at hd
      exact absurd hd (by decide : ¬ (2 + 17 ∣ 7 + 1879))
    · rw [show (3 : ℕ) ^ 2 - 1 = 8 by decide, nth8, nth_i17] at hd
      exact absurd hd (by decide : ¬ (3 + 17 ∣ 23 + 1879))
    · rfl
  · intro hm
    subst hm
    refine ⟨Finset.mem_Icc.mpr ⟨by decide, by decide⟩, ?_⟩
    rw [show (4 : ℕ) ^ 2 - 1 = 15 by decide, nth15, nth_i17]
    decide

private theorem hits18 : hits 18 = 0 := by
  rw [hits, Finset.card_filter_eq_zero_iff]
  intro m hm
  obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
  interval_cases m
  · rw [show (1 : ℕ) ^ 2 - 1 = 0 by decide, nth0, nth_i18]; decide
  · rw [show (2 : ℕ) ^ 2 - 1 = 3 by decide, nth3, nth_i18]; decide
  · rw [show (3 : ℕ) ^ 2 - 1 = 8 by decide, nth8, nth_i18]; decide
  · rw [show (4 : ℕ) ^ 2 - 1 = 15 by decide, nth15, nth_i18]; decide

private theorem hits19 : hits 19 = 0 := by
  rw [hits, Finset.card_filter_eq_zero_iff]
  intro m hm
  obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
  interval_cases m
  · rw [show (1 : ℕ) ^ 2 - 1 = 0 by decide, nth0, nth_i19]; decide
  · rw [show (2 : ℕ) ^ 2 - 1 = 3 by decide, nth3, nth_i19]; decide
  · rw [show (3 : ℕ) ^ 2 - 1 = 8 by decide, nth8, nth_i19]; decide
  · rw [show (4 : ℕ) ^ 2 - 1 = 15 by decide, nth15, nth_i19]; decide

private theorem hits20 : hits 20 = 0 := by
  rw [hits, Finset.card_filter_eq_zero_iff]
  intro m hm
  obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
  interval_cases m
  · rw [show (1 : ℕ) ^ 2 - 1 = 0 by decide, nth0, nth_i20]; decide
  · rw [show (2 : ℕ) ^ 2 - 1 = 3 by decide, nth3, nth_i20]; decide
  · rw [show (3 : ℕ) ^ 2 - 1 = 8 by decide, nth8, nth_i20]; decide
  · rw [show (4 : ℕ) ^ 2 - 1 = 15 by decide, nth15, nth_i20]; decide

private theorem hits21 : hits 21 = 0 := by
  rw [hits, Finset.card_filter_eq_zero_iff]
  intro m hm
  obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
  interval_cases m
  · rw [show (1 : ℕ) ^ 2 - 1 = 0 by decide, nth0, nth_i21]; decide
  · rw [show (2 : ℕ) ^ 2 - 1 = 3 by decide, nth3, nth_i21]; decide
  · rw [show (3 : ℕ) ^ 2 - 1 = 8 by decide, nth8, nth_i21]; decide
  · rw [show (4 : ℕ) ^ 2 - 1 = 15 by decide, nth15, nth_i21]; decide

private theorem hits22 : hits 22 = 0 := by
  rw [hits, Finset.card_filter_eq_zero_iff]
  intro m hm
  obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
  interval_cases m
  · rw [show (1 : ℕ) ^ 2 - 1 = 0 by decide, nth0, nth_i22]; decide
  · rw [show (2 : ℕ) ^ 2 - 1 = 3 by decide, nth3, nth_i22]; decide
  · rw [show (3 : ℕ) ^ 2 - 1 = 8 by decide, nth8, nth_i22]; decide
  · rw [show (4 : ℕ) ^ 2 - 1 = 15 by decide, nth15, nth_i22]; decide

private theorem hits23 : hits 23 = 0 := by
  rw [hits, Finset.card_filter_eq_zero_iff]
  intro m hm
  obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
  interval_cases m
  · rw [show (1 : ℕ) ^ 2 - 1 = 0 by decide, nth0, nth_i23]; decide
  · rw [show (2 : ℕ) ^ 2 - 1 = 3 by decide, nth3, nth_i23]; decide
  · rw [show (3 : ℕ) ^ 2 - 1 = 8 by decide, nth8, nth_i23]; decide
  · rw [show (4 : ℕ) ^ 2 - 1 = 15 by decide, nth15, nth_i23]; decide

private theorem hits24 : hits 24 = 0 := by
  rw [hits, Finset.card_filter_eq_zero_iff]
  intro m hm
  obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
  interval_cases m
  · rw [show (1 : ℕ) ^ 2 - 1 = 0 by decide, nth0, nth_i24]; decide
  · rw [show (2 : ℕ) ^ 2 - 1 = 3 by decide, nth3, nth_i24]; decide
  · rw [show (3 : ℕ) ^ 2 - 1 = 8 by decide, nth8, nth_i24]; decide
  · rw [show (4 : ℕ) ^ 2 - 1 = 15 by decide, nth15, nth_i24]; decide

private theorem hits25 : hits 25 = 1 := by
  rw [hits, Finset.card_eq_one]
  refine ⟨2, ?_⟩
  ext m
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · intro hm
    obtain ⟨hr, hd⟩ := hm
    obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hr
    interval_cases m
    · rw [show (1 : ℕ) ^ 2 - 1 = 0 by decide, nth0, nth_i25] at hd
      exact absurd hd (by decide : ¬ (1 + 25 ∣ 2 + 4637))
    · rfl
    · rw [show (3 : ℕ) ^ 2 - 1 = 8 by decide, nth8, nth_i25] at hd
      exact absurd hd (by decide : ¬ (3 + 25 ∣ 23 + 4637))
    · rw [show (4 : ℕ) ^ 2 - 1 = 15 by decide, nth15, nth_i25] at hd
      exact absurd hd (by decide : ¬ (4 + 25 ∣ 53 + 4637))
  · intro hm
    subst hm
    refine ⟨Finset.mem_Icc.mpr ⟨by decide, by decide⟩, ?_⟩
    rw [show (2 : ℕ) ^ 2 - 1 = 3 by decide, nth3, nth_i25]
    decide

private theorem hits26 : hits 26 = 0 := by
  rw [hits, Finset.card_filter_eq_zero_iff]
  intro m hm
  obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
  interval_cases m
  · rw [show (1 : ℕ) ^ 2 - 1 = 0 by decide, nth0, nth_i26]; decide
  · rw [show (2 : ℕ) ^ 2 - 1 = 3 by decide, nth3, nth_i26]; decide
  · rw [show (3 : ℕ) ^ 2 - 1 = 8 by decide, nth8, nth_i26]; decide
  · rw [show (4 : ℕ) ^ 2 - 1 = 15 by decide, nth15, nth_i26]; decide

private theorem hits27 : hits 27 = 0 := by
  rw [hits, Finset.card_filter_eq_zero_iff]
  intro m hm
  obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
  interval_cases m
  · rw [show (1 : ℕ) ^ 2 - 1 = 0 by decide, nth0, nth_i27]; decide
  · rw [show (2 : ℕ) ^ 2 - 1 = 3 by decide, nth3, nth_i27]; decide
  · rw [show (3 : ℕ) ^ 2 - 1 = 8 by decide, nth8, nth_i27]; decide
  · rw [show (4 : ℕ) ^ 2 - 1 = 15 by decide, nth15, nth_i27]; decide

private theorem hits28 : hits 28 = 0 := by
  rw [hits, Finset.card_filter_eq_zero_iff]
  intro m hm
  obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
  interval_cases m
  · rw [show (1 : ℕ) ^ 2 - 1 = 0 by decide, nth0, nth_i28]; decide
  · rw [show (2 : ℕ) ^ 2 - 1 = 3 by decide, nth3, nth_i28]; decide
  · rw [show (3 : ℕ) ^ 2 - 1 = 8 by decide, nth8, nth_i28]; decide
  · rw [show (4 : ℕ) ^ 2 - 1 = 15 by decide, nth15, nth_i28]; decide

private theorem hits29 : hits 29 = 1 := by
  rw [hits, Finset.card_eq_one]
  refine ⟨4, ?_⟩
  ext m
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · intro hm
    obtain ⟨hr, hd⟩ := hm
    obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hr
    interval_cases m
    · rw [show (1 : ℕ) ^ 2 - 1 = 0 by decide, nth0, nth_i29] at hd
      exact absurd hd (by decide : ¬ (1 + 29 ∣ 2 + 6481))
    · rw [show (2 : ℕ) ^ 2 - 1 = 3 by decide, nth3, nth_i29] at hd
      exact absurd hd (by decide : ¬ (2 + 29 ∣ 7 + 6481))
    · rw [show (3 : ℕ) ^ 2 - 1 = 8 by decide, nth8, nth_i29] at hd
      exact absurd hd (by decide : ¬ (3 + 29 ∣ 23 + 6481))
    · rfl
  · intro hm
    subst hm
    refine ⟨Finset.mem_Icc.mpr ⟨by decide, by decide⟩, ?_⟩
    rw [show (4 : ℕ) ^ 2 - 1 = 15 by decide, nth15, nth_i29]
    decide

private theorem hits30 : hits 30 = 0 := by
  rw [hits, Finset.card_filter_eq_zero_iff]
  intro m hm
  obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
  interval_cases m
  · rw [show (1 : ℕ) ^ 2 - 1 = 0 by decide, nth0, nth_i30]; decide
  · rw [show (2 : ℕ) ^ 2 - 1 = 3 by decide, nth3, nth_i30]; decide
  · rw [show (3 : ℕ) ^ 2 - 1 = 8 by decide, nth8, nth_i30]; decide
  · rw [show (4 : ℕ) ^ 2 - 1 = 15 by decide, nth15, nth_i30]; decide

private theorem hits31 : hits 31 = 0 := by
  rw [hits, Finset.card_filter_eq_zero_iff]
  intro m hm
  obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
  interval_cases m
  · rw [show (1 : ℕ) ^ 2 - 1 = 0 by decide, nth0, nth_i31]; decide
  · rw [show (2 : ℕ) ^ 2 - 1 = 3 by decide, nth3, nth_i31]; decide
  · rw [show (3 : ℕ) ^ 2 - 1 = 8 by decide, nth8, nth_i31]; decide
  · rw [show (4 : ℕ) ^ 2 - 1 = 15 by decide, nth15, nth_i31]; decide

private theorem block4 :
    let L := 2^2
    let A := 4*L
    8 * (∑ i ∈ Finset.Ico A (A+L), ((Finset.Icc 1 L).filter
      (fun m => m + i ∣ Nat.nth Nat.Prime (m^2-1) + Nat.nth Nat.Prime (i^2-1))).card)
      + 8 ≤ 7*L := by
  change 8 * (Finset.sum (Finset.Ico 16 20) hits) + 8 ≤ 28
  rw [Finset.sum_Ico_succ_top (by decide : (16 : ℕ) ≤ 19)]
  rw [Finset.sum_Ico_succ_top (by decide : (16 : ℕ) ≤ 18)]
  rw [Finset.sum_Ico_succ_top (by decide : (16 : ℕ) ≤ 17)]
  rw [Finset.sum_Ico_succ_top (by decide : (16 : ℕ) ≤ 16)]
  simp [Finset.sum_empty, hits16, hits17, hits18, hits19]

private theorem block5 :
    let L := 2^2
    let A := 5*L
    8 * (∑ i ∈ Finset.Ico A (A+L), ((Finset.Icc 1 L).filter
      (fun m => m + i ∣ Nat.nth Nat.Prime (m^2-1) + Nat.nth Nat.Prime (i^2-1))).card)
      + 8 ≤ 7*L := by
  change 8 * (Finset.sum (Finset.Ico 20 24) hits) + 8 ≤ 28
  rw [Finset.sum_Ico_succ_top (by decide : (20 : ℕ) ≤ 23)]
  rw [Finset.sum_Ico_succ_top (by decide : (20 : ℕ) ≤ 22)]
  rw [Finset.sum_Ico_succ_top (by decide : (20 : ℕ) ≤ 21)]
  rw [Finset.sum_Ico_succ_top (by decide : (20 : ℕ) ≤ 20)]
  simp [Finset.sum_empty, hits20, hits21, hits22, hits23]

private theorem block6 :
    let L := 2^2
    let A := 6*L
    8 * (∑ i ∈ Finset.Ico A (A+L), ((Finset.Icc 1 L).filter
      (fun m => m + i ∣ Nat.nth Nat.Prime (m^2-1) + Nat.nth Nat.Prime (i^2-1))).card)
      + 8 ≤ 7*L := by
  change 8 * (Finset.sum (Finset.Ico 24 28) hits) + 8 ≤ 28
  rw [Finset.sum_Ico_succ_top (by decide : (24 : ℕ) ≤ 27)]
  rw [Finset.sum_Ico_succ_top (by decide : (24 : ℕ) ≤ 26)]
  rw [Finset.sum_Ico_succ_top (by decide : (24 : ℕ) ≤ 25)]
  rw [Finset.sum_Ico_succ_top (by decide : (24 : ℕ) ≤ 24)]
  simp [Finset.sum_empty, hits24, hits25, hits26, hits27]

private theorem block7 :
    let L := 2^2
    let A := 7*L
    8 * (∑ i ∈ Finset.Ico A (A+L), ((Finset.Icc 1 L).filter
      (fun m => m + i ∣ Nat.nth Nat.Prime (m^2-1) + Nat.nth Nat.Prime (i^2-1))).card)
      + 8 ≤ 7*L := by
  change 8 * (Finset.sum (Finset.Ico 28 32) hits) + 8 ≤ 28
  rw [Finset.sum_Ico_succ_top (by decide : (28 : ℕ) ≤ 31)]
  rw [Finset.sum_Ico_succ_top (by decide : (28 : ℕ) ≤ 30)]
  rw [Finset.sum_Ico_succ_top (by decide : (28 : ℕ) ≤ 29)]
  rw [Finset.sum_Ico_succ_top (by decide : (28 : ℕ) ≤ 28)]
  simp [Finset.sum_empty, hits28, hits29, hits30, hits31]

theorem OMA.solution : OMA.R_oeis_a248354_R1_H2_R1.H1 := by
  intro b hb1 hb2
  interval_cases b
  · exact block4
  · exact block5
  · exact block6
  · exact block7

