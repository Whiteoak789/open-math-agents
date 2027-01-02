import OMAReductions.R_oeis_a214196_R1_H3_R1_H2_R1
-- Step oeis-a214196.R1.H3.R1.H2.R1.H1: combines the child proofs already on main through reduction oeis-a214196.R1.H3.R1.H2.R1.H1.R1.
-- Sources: proofs/oeis-a214196.R1.H3.R1.H2.R1.H1.R1.H1.lean, proofs/oeis-a214196.R1.H3.R1.H2.R1.H1.R1.H2.lean

namespace OMA.R_oeis_a214196_R1_H3_R1_H2_R1_H1_R1

open OMA.S_oeis_a214196

private def H1 : Prop :=
  ∀ n z : ℕ, 300 < n → n ≤ 450 → 104 ≤ n → 1 < z → z.Coprime 6 → 5*z < n^2 / (n.log2+1) →
    n+1-n/4 ≤ z →
    (∀ k : ℕ, n/4 ≤ k → k < n → Nat.nth Nat.Prime k ∣ z →
      n-k ≤ z / Nat.nth Nat.Prime k) →
    ∃ i j : ℕ, n/4 ≤ i ∧ i < j ∧ j ≤ n ∧
      (∏ k ∈ Finset.Ico i j, Nat.nth Nat.Prime k) ≡ 1 [MOD z]

private def H2 : Prop :=
  ∀ n z : ℕ, 450 < n → n ≤ 600 → 104 ≤ n → 1 < z → z.Coprime 6 → 5*z < n^2 / (n.log2+1) →
    n+1-n/4 ≤ z →
    (∀ k : ℕ, n/4 ≤ k → k < n → Nat.nth Nat.Prime k ∣ z →
      n-k ≤ z / Nat.nth Nat.Prime k) →
    ∃ i j : ℕ, n/4 ≤ i ∧ i < j ∧ j ≤ n ∧
      (∏ k ∈ Finset.Ico i j, Nat.nth Nat.Prime k) ≡ 1 [MOD z]
end OMA.R_oeis_a214196_R1_H3_R1_H2_R1_H1_R1

-- From proofs/oeis-a214196.R1.H3.R1.H2.R1.H1.R1.H1.lean
section RollupPart1
-- Step oeis-a214196.R1.H3.R1.H2.R1.H1.R1.H1
-- Credit: @qwe75983 with OpenAI Codex
-- Source: @para1lel's reduction to products of consecutive primes, R1.

namespace OMA.P_oeis_a214196_R1_H3_R1_H2_R1_H1_R1_H1

/-! Reuse a single certificate per modulus, independently of n.
For n between 301 and 450 the lower index is at most 112. The size
condition 45z < n² lets us extend the upper index to 330 for z ≥ 2500.
A zero length certifies a violation of the divisor condition instead. -/

-- Twelve bits per entry, least significant first. Check all ranks by counting.
private def tab (k : ℕ) : ℕ := (0x8f98f58ef8e98e18dd8db8cb8c38bf8bd8ad8a589f89b88387186985f85d85985385184183f83382982782382181580f8057f77ed7eb7e17db7d37cf7cd7c97c37bb7b579f79d78d78b77977376d76175775575174f74b74573772771f7137096fd6fb6f76f16df6d96d36cd6c56bb6b96ad6a36a169d68568367f67966565b65565364d64964764163d62f62b62361f61761160d6075fb5f35e75db5d55d15cf5cb5c95bf5b35ad5ab5a759f59959559358f58157756555d55755152f52952751b51751551150b5095034ff4fd4eb4e14d54cf4cd4c74c14bd4b14a94a349d49348b48147f46946345d45544f44944544343f42d42742541b41940f4094073fd3fb3f53f13e53df3d73d13cb3c73b93b33ad3a93a139738f38b37737337136d35f35b35935534733d33b33733532b32931d3133053012f92f52ef2e72e32dd2d72cf2c52bd2b32ab2a52a129529328d28728328127726b26926525f25925725124b24123b23923322d22321d20b2091fd1f71f31eb1e71df1d31cf1cd1c91c11bb1b71b11af1a51a319919118d18517f17b17516f16716115d15b15114b13d13913713312511b11911510f10d1071010fb0f10ef0e90e50e30df0d30c70c50c10bf0b50b30ad0a70a309d09709508b08908307f07106d06b06706506105905304f04904704303d03b03502f02b02902501f01d01701301100d00b007005003002 >>> (12 * k)) % 4096

private def test (p : ℕ) : Bool :=
  if p ≤ 48 then decide p.Prime else p.gcd (Nat.factorial 48) == 1

private lemma test_iff {p : ℕ} (hp : p < 2300) : test p = true ↔ p.Prime := by
  unfold test
  split
  · exact decide_eq_true_iff
  next h =>
    rw [beq_iff_eq]
    constructor
    · intro hc
      by_contra hn
      have hs := Nat.minFac_sq_le_self (by omega : 0 < p) hn
      have hl : p.minFac ≤ 48 := by nlinarith
      have hd := Nat.dvd_gcd (Nat.minFac_dvd p) (Nat.dvd_factorial (Nat.minFac_pos p) hl)
      rw [hc] at hd
      exact (Nat.minFac_prime (by omega : p ≠ 1)).ne_one (Nat.eq_one_of_dvd_one hd)
    · intro hpr
      exact (hpr.coprime_iff_not_dvd.mpr (fun d => h (hpr.dvd_factorial.mp d))).gcd_eq_one

private def scan : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, c, d => c == d
  | t+1, p, c, d =>
    if test p then (tab c == p) && scan t (p+1) (c+1) d
    else scan t (p+1) c d

private def ranked (p c : ℕ) : Prop :=
  Nat.count Nat.Prime p = c ∧ ∀ i, i < c → tab i = Nat.nth Nat.Prime i

private lemma advance (t p c d : ℕ) (lim : p+t ≤ 2300) (ok : ranked p c)
    (h : scan t p c d = true) : ranked (p+t) d := by
  induction t generalizing p c with
  | zero =>
    simp only [scan, beq_iff_eq] at h
    exact h ▸ ok
  | succ t ih =>
    rw [scan] at h
    rw [show p + (t+1) = p+1+t by omega]
    split at h
    next ht =>
      have hp := (test_iff (by omega : p < 2300)).mp ht
      obtain ⟨hb, hr⟩ := Bool.and_eq_true_iff.mp h
      apply ih (p+1) (c+1) (by omega) _ hr
      refine ⟨by rw [Nat.count_succ, ok.1, if_pos hp], ?_⟩
      intro i hi
      by_cases hlt : i < c
      · exact ok.2 i hlt
      have he : i = c := by omega
      have hn : Nat.nth Nat.Prime c = p := by simpa only [ok.1] using Nat.nth_count hp
      rw [he, hn]
      exact eq_of_beq hb
    next ht =>
      have hp := mt (test_iff (by omega : p < 2300)).mpr ht
      apply ih (p+1) c (by omega) _ h
      exact ⟨by rw [Nat.count_succ, ok.1, if_neg hp, Nat.add_zero], ok.2⟩

private theorem rank_ok (i : ℕ) (hi : i < 330) : tab i = Nat.nth Nat.Prime i := by
  have h0 : ranked 0 0 := ⟨rfl, by intros; omega⟩
  have h1 := advance 460 0 0 88 (by decide) h0 (by decide +kernel)
  have h2 := advance 460 460 88 157 (by decide) h1 (by decide +kernel)
  have h3 := advance 460 920 157 220 (by decide) h2 (by decide +kernel)
  have h4 := advance 460 1380 220 282 (by decide) h3 (by decide +kernel)
  have h5 := advance 460 1840 282 342 (by decide) h4 (by decide +kernel)
  exact h5.2 i (by omega)

private def span (i : ℕ) : ℕ → ℕ
  | 0 => 1
  | d+1 => span i d * tab (i+d)

private lemma span_eq (i d : ℕ) (h : i+d ≤ 330) :
    span i d = ∏ k ∈ Finset.Ico i (i+d), Nat.nth Nat.Prime k := by
  induction d with
  | zero => simp [span]
  | succ d ih =>
    rw [span, ih (by omega), rank_ok _ (by omega), ← Nat.add_assoc,
      Finset.prod_Ico_succ_top (by omega)]

private def bound (z : ℕ) : ℕ := if z < 2500 then 301 else 330

-- One word per z coprime to six. The low byte is i-112 and the high byte is j-i.
private def good (z i d : ℕ) : Bool :=
  if d = 0 then decide (i + z / tab i < bound z) && (z % tab i == 0)
  else decide (i+d ≤ bound z) && (span i d % z == 1)

private def batch : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | t+1, z, b =>
    if z.gcd 6 == 1 then
      good z (112 + b%256) (b/256%256) && batch t (z+1) (b/65536)
    else batch t (z+1) b

private def witness (z : ℕ) : Prop :=
  ∃ i d : ℕ, 112 ≤ i ∧ good z i d = true

private lemma batch_ok (t a b : ℕ) (h : batch t a b = true)
    (z : ℕ) (lo : a ≤ z) (hi : z < a+t) (hz : z.Coprime 6) : witness z := by
  induction t generalizing a b with
  | zero => omega
  | succ t ih =>
    rw [batch] at h
    split at h
    next =>
      obtain ⟨hv, hr⟩ := Bool.and_eq_true_iff.mp h
      by_cases he : z = a
      · subst z
        exact ⟨_, _, Nat.le_add_right _ _, hv⟩
      · exact ih (a+1) _ hr (by omega) (by omega)
    next hn =>
      have hne : z ≠ a := by
        rintro rfl
        exact hn (beq_iff_eq.mpr hz.gcd_eq_one)
      exact ih (a+1) b h (by omega) (by omega)

private def verified (t : ℕ) : Prop :=
  ∀ z : ℕ, 227 ≤ z → z < t → z.Coprime 6 → witness z

private lemma extend (t a b : ℕ) (v : verified a) (h : batch t a b = true) :
    verified (a+t) := by
  intro z lo hi hz
  by_cases he : z < a
  · exact v z lo he hz
  · exact batch_ok t a b h z (by omega) hi hz

private theorem all_moduli : verified 4500 := by
  have h0 : verified 227 := by intro z lo hi; omega
  have h1 := extend 210 227
    0x19d0125019a0250043301210354011f0192062c018e026c02a70326021b087b0308054203650333017d01130333058d0324010f031102b504010641016b010b0324023001bb010701630105015d028e01b001ac015801a903580603015101a1021d019c0199028d014902780191020101410188034101820139045e017a0178017401b4012f016d0277029c
    h0 (by decide +kernel)
  have h2 := extend 210 437
    0x400030467031d0002015c022c027b0001000002060157023a044b0701023c059a01520367053d0548014f0500014d0632023b0362047803200517034d014804670145069403370331030a0218022103100e250373013c0638013a054402070311036101b9013501b701330985083701b2013001af028202350226048f012b0b430230029f012902680982
    h1 (by decide +kernel)
  have h3 := extend 210 647
    0x220b0902a5040f064b0021077301950020001f001e001d03ac0325001c001b04b4018c0200001a031f01890019018702770185028900180017026d032e00160015017f0014017e02a60013001204430011077b001001750697000f040f0170000e0574066f000d03a80583000c02360537000b0221000a000902040c8d05ae000800070497000606970005
    h2 (by decide +kernel)
  have h4 := extend 210 857
    0x420041045009030040003f020903b3003e0a0b003d003c034d0327003b003a0765003900380339030c0697003702a6003601ba045c0035022a0034065c0033003201b50c51038d02100031063800300474002f002e01ad070c002d023b01aa002c0e340961002b002a01a70782073b040c01a4023c002900280027002604b402870373041e002500240023
    h3 (by decide +kernel)
  have h5 := extend 210 1067
    0xf0f03a80b69041f030a005c05830341005b07920e5e0509005a071d00590058053900570323005600550b3d0589031300540209063f00530f330052093c0051033107260050021d0278004f1b030287004e004d029f055a110407281f450697004c02b7004b1813004a04ae05440049032500480a140047004600450044028908730710049a038900431472
    h4 (by decide +kernel)
  have h6 := extend 210 1277
    0x7a00791204041e00780781033505ae0077171d007600750074050d04730073108a007200710070006f041a038303520710006e03b20c04006d03a9076b0623049f02b3006c04920496006b0296006a0c190069062b039911290e7b0e71097a030a0c520c23038700680c04006700660d62075f059a0065006400630062048a00610060026d005f005e005d
    h5 (by decide +kernel)
  have h7 := extend 210 1487
    0x971d7702b703330a380395048f078300960095009405440093089011430221056c032302a6009211430289009107880090008f0e7b008e008d008c0d72008b008a054402960c46085e008900880c57069700870086085f0e2900850b99008400830d8100820c2b037e0a9f0081058305660080196c0e360b18007f03000d080587007e0788007d007c007b
    h6 (by decide +kernel)
  have h8 := extend 210 1697
    0xe5400b20b471500020400b103330e7100b000af00ae00ad00ac080000ab040f086d0953075a00aa1b6b03610661033300a9191806a000a803a3303e193c00a70a9b08b200a60a0b1479187400a500a400a30e5c00a20369107d094903080c7900a1086d00a003a3009f0c3d009e06a10c61009d097004b7009c009b103004612674009a02040e6a00990098
    h7 (by decide +kernel)
  have h9 := extend 210 1907
    0x6490619117a04330922087412391039165a0daa106f0437126109610209067b16a3100206770268022d0335317e08821424115e099d0a5407710c43021d06620400040f03710b6709440471113f2f5f09340c0e00bb054c085e00ba076200b904361a300a93135707030c0400b800b73767064b03080e6a00b600b5025405ae18941d1f080900b4081d00b3
    h8 (by decide +kernel)
  have h10 := extend 210 2117
    0x2f23022a0c60045c0214028d0b6212200f01037718460377042e048f2368097f08a1126b020b067205210b6058031325077e082602301177077d03440d080d55052f3a6c0a8402a508000d60063b0f730976147c0f9102b3046702a610670e170c1908580634096007780f4e041f04441759086209b20362074b144a0b7804800c382e850e0c067b0325039b
    h9 (by decide +kernel)
  have h11 := extend 210 2327
    0x8812f0c0f2605b4399b0277065309051eb80dc11aa308ce1f4503111734224e080f0448041d06770c7103080d5d1270079c04860829134b096e0682093502150a92321f0c36105b044909630e250f180c9e0a8e2912098505970973103a561a0c4e2144046102552c29057e045a09970d080a9b0704112515831446025b0a060a3d129d08691d800f740396
    h10 (by decide +kernel)
  have h12 := extend 210 2537
    0x154d032f0474238913a0149c049a04bf03d108b20b05082603060694027f170418a21c964a1d2840020e08092665177e14320bb6030a11410eaa12611b640abd0496021809230c9403a80231202f027f701504d204900461076b0398345d05bf0c521d78085205d0047c06ad0aae36140c1f32810b6808bb027807780e6c093a072505a30a9f3c146c0b0841
    h11 (by decide +kernel)
  have h13 := extend 210 2747
    0x29a132e186708cd350e2968065b03d50359096b0d6403b91f2c05d202900e10046110b414681826286e039209980e0c02ab02c404b4141a1e61147f0abd26ae0f2013c0034e0661023b082b021d198c10490b8d0a0b149c08bf036b04780765382a06830c81146e081b0d0d05d1122f1c310f4902a70ac80c4103252793108a0583029f2a0a18000a8611b6
    h12 (by decide +kernel)
  have h14 := extend 210 2957
    0xb5f0b0208ce000203b6203b0ab1077e08410a700bb30521098b060a134517a12f63035203860236212304b32c2d00011099087900003b4620a8437b074713b61a9b1b1e146a2d3b13620d0d0869030831860c01160917c004240ec5044b07490b6d1d021d0c0e6b022109210c6d0c0308561e63496e16bd077c0399157f0bb60d7c310d2360029302011c2a
    h13 (by decide +kernel)
  have h15 := extend 210 3167
    0x8380f1511190009093a0e1a020417811c46066d065c026d105e0c8d040a050203c805cc0b2f0521116904a5136b000861150db30007029f132539290935044407a610bf06370a5b00063e1b1264096a0346045d0a692145128409c400050c0410051e090948483b0ca7000408b206880003062621640c8d099705bf26710d81037f09a0114303245e470fa9
    h14 (by decide +kernel)
  have h16 := extend 210 3377
    0x21095e58486c13ab0f9712a508cd19bd02ce023405bf2a8e073e000e066e063f0a310ca0329d19c0227512090fc6066f05c6067c000d0c750c0b24b61aac028802a503a82fa7080f092305cc186007380b890d1a0bbb000c202e07500ea204080b66042e28ac338e0e26053704360361000b177814ae0b3c09c804360c3a031d0e630d65000a076b08641043
    h15 (by decide +kernel)
  have h17 := extend 210 3587
    0xca10dca225400150a541a621e61066c0e3a6a460f6c1c94141a001415a0072405c9066f0bbd49843008093c14810d161a560d34001303730d63089b0c582f340f48001206a2022105830444564402020275021308d0001103100fbd1f0f0aca0c46111302b4176f045a0010025204481028038c105e1ab90d6b195c3361085e08a10238000f061d0ab50a1f
    h16 (by decide +kernel)
  have h18 := extend 210 3797
    0xfba08b922290e4d237a09b5001a192e823a030a472f08b204170a060278041d2046161b1d4e067f07761c520f020019197c0d7a041c1a0e30a503cc0e9324950db703990e4d051708d03e9289191b1d030804ad5f2709330bae0f6d0018047d112a03490fa41c631c0b00171035053b026d114404671d7708092da60c99040c1b240391001603a31b240723
    h17 (by decide +kernel)
  have h19 := extend 210 4007
    0x299918610921275d07602a6a0021023c0238054821470427493610903757036f0d6604390e1e299c0c9d09d00aae00200d440e43001f10270794116c1b020b305614001e238e053d001d081a0b3003130c860e380a0603ac0548030f060a04cc046704610200202e1615001c4f5f2816001b08580e0c055c0e360c8d109c04b4070b04900d03372816c2172d
    h18 (by decide +kernel)
  have h20 := extend 210 4217
    0xb91305000020028026c3203002712600f0107150a692dab5a190026033303771690068b0a0b02a7248c0467119805a62a48254802bc03ca0a830f9100010238037b041e1251000000250c033915062102160f490ac7002408460da300230a681e8f07ca02790f6914a60022537816ab0b090a910ba820444814126304ae42670b911c2c057d030a2caa0a24
    h19 (by decide +kernel)
  have h21 := extend 73 4427
    0xabd076503b702ab000318b71bb0272e0a8a08bb0e360726164b04670a4f21510534130a031d03963a2c0029040f0a034d16
    h20 (by decide +kernel)
  exact h21

theorem result : OMA.R_oeis_a214196_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro n z lo hi _ hz hc hsize hmin hd
  have loglo : 8 ≤ n.log2 := (Nat.le_log2 (by omega : n ≠ 0)).mpr (by norm_num; omega)
  have big : 45*z < n^2 := by
    have hh := (Nat.mul_lt_mul_of_pos_right hsize (Nat.succ_pos n.log2)).trans_le
      (Nat.div_mul_le_self (n^2) (n.log2+1))
    nlinarith [Nat.mul_le_mul_left (5*z) (show 9 ≤ n.log2+1 by omega)]
  have hz' : z < 4500 := by nlinarith [Nat.pow_le_pow_left hi 2]
  have limits : bound z ≤ n ∧ bound z ≤ 330 := by
    unfold bound
    split
    · omega
    · constructor
      · by_contra! h
        nlinarith [Nat.pow_le_pow_left h.le 2]
      · exact le_rfl
  obtain ⟨i, d, hl, ok⟩ := all_moduli z (by omega) hz' hc
  unfold good at ok
  split at ok
  next =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
    have hx : i < bound z := lt_of_le_of_lt (Nat.le_add_right _ _) ok.1
    rw [rank_ok i (hx.trans_le limits.2)] at ok
    have hw := hd i (by omega) (hx.trans_le limits.1) (Nat.dvd_of_mod_eq_zero ok.2)
    omega
  next =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
    refine ⟨i, i+d, by omega, by omega, by omega, ?_⟩
    rw [span_eq i d (by omega)] at ok
    unfold Nat.ModEq
    rw [Nat.mod_eq_of_lt hz]
    exact ok.2

end OMA.P_oeis_a214196_R1_H3_R1_H2_R1_H1_R1_H1

private theorem rollup_child_1 : OMA.R_oeis_a214196_R1_H3_R1_H2_R1_H1_R1.H1 :=
  OMA.P_oeis_a214196_R1_H3_R1_H2_R1_H1_R1_H1.result
end RollupPart1

-- From proofs/oeis-a214196.R1.H3.R1.H2.R1.H1.R1.H2.lean
section RollupPart2
-- Step oeis-a214196.R1.H3.R1.H2.R1.H1.R1.H2
-- Credit: @qwe75983 with OpenAI Codex
-- Source: @para1lel's reduction to products of consecutive primes, R1.

namespace OMA.P_oeis_a214196_R1_H3_R1_H2_R1_H1_R1_H2

/-! Reuse a single certificate per modulus, independently of n.
For n between 451 and 600, every interval within [150,451] is usable.
Since 45z < n², only z below 8000 need to be considered.
A zero length certifies a violation of the divisor condition instead. -/

-- Twelve bits per entry, least significant first. Check all ranks by counting.
private def tab (k : ℕ) : ℕ := (0xdabda3d8dd8bd87d85d81d79d69d55d4fd3fd3dd2dd2bd21d1fd13d0fd03d01cfbcf7cf1cebce5ce3cc7cbbcb9cb5cb3c9dc95c91c89c83c77c73c6dc61c5fc5bc41c31c2fc25c11c0bc07bfbbf5be9be1bddbcfbcbbc3bb9bb7b9bb99b93b8db89b7bb6fb65b5db57b51b47b3fb2db29b23b1bb15b11b03af3af1aedae7ae5ad9acfac1abdab5aabaa9a9fa99a97a93a8ba85a81a7fa7ba75a6fa67a63a61a57a49a3da39a31a21a1fa139fd9f79f59ef9eb9e39d99c79ad9a99a399b98f98998597797196b95f95995594f94d94994393592f92b92592391d9079058f98f58ef8e98e18dd8db8cb8c38bf8bd8ad8a589f89b88387186985f85d85985385184183f83382982782382181580f8057f77ed7eb7e17db7d37cf7cd7c97c37bb7b579f79d78d78b77977376d76175775575174f74b74573772771f7137096fd6fb6f76f16df6d96d36cd6c56bb6b96ad6a36a169d68568367f67966565b65565364d64964764163d62f62b62361f61761160d6075fb5f35e75db5d55d15cf5cb5c95bf5b35ad5ab5a759f59959559358f58157756555d55755152f52952751b51751551150b5095034ff4fd4eb4e14d54cf4cd4c74c14bd4b14a94a349d49348b48147f46946345d45544f44944544343f42d42742541b41940f4094073fd3fb3f53f13e53df3d73d13cb3c73b93b33ad3a93a139738f38b37737337136d35f35b35935534733d33b33733532b32931d3133053012f92f52ef2e72e32dd2d72cf2c52bd2b32ab2a52a129529328d28728328127726b26926525f25925725124b24123b23923322d22321d20b2091fd1f71f31eb1e71df1d31cf1cd1c91c11bb1b71b11af1a51a319919118d18517f17b17516f16716115d15b15114b13d13913713312511b11911510f10d1071010fb0f10ef0e90e50e30df0d30c70c50c10bf0b50b30ad0a70a309d09709508b08908307f07106d06b06706506105905304f04904704303d03b03502f02b02902501f01d01701301100d00b007005003002 >>> (12 * k)) % 4096

private def test (p : ℕ) : Bool :=
  if p ≤ 60 then decide p.Prime else p.gcd (Nat.factorial 60) == 1

private lemma test_iff {p : ℕ} (hp : p < 3500) : test p = true ↔ p.Prime := by
  unfold test
  split
  · exact decide_eq_true_iff
  next h =>
    rw [beq_iff_eq]
    constructor
    · intro hc
      by_contra hn
      have hs := Nat.minFac_sq_le_self (by omega : 0 < p) hn
      have hl : p.minFac ≤ 60 := by nlinarith
      have hd := Nat.dvd_gcd (Nat.minFac_dvd p) (Nat.dvd_factorial (Nat.minFac_pos p) hl)
      rw [hc] at hd
      exact (Nat.minFac_prime (by omega : p ≠ 1)).ne_one (Nat.eq_one_of_dvd_one hd)
    · intro hpr
      exact (hpr.coprime_iff_not_dvd.mpr (fun d => h (hpr.dvd_factorial.mp d))).gcd_eq_one

private def scan : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, c, d => c == d
  | t+1, p, c, d =>
    if test p then (tab c == p) && scan t (p+1) (c+1) d
    else scan t (p+1) c d

private def ranked (p c : ℕ) : Prop :=
  Nat.count Nat.Prime p = c ∧ ∀ i, i < c → tab i = Nat.nth Nat.Prime i

private lemma advance (t p c d : ℕ) (lim : p+t ≤ 3500) (ok : ranked p c)
    (h : scan t p c d = true) : ranked (p+t) d := by
  induction t generalizing p c with
  | zero =>
    simp only [scan, beq_iff_eq] at h
    exact h ▸ ok
  | succ t ih =>
    rw [scan] at h
    rw [show p + (t+1) = p+1+t by omega]
    split at h
    next ht =>
      have hp := (test_iff (by omega : p < 3500)).mp ht
      obtain ⟨hb, hr⟩ := Bool.and_eq_true_iff.mp h
      apply ih (p+1) (c+1) (by omega) _ hr
      refine ⟨by rw [Nat.count_succ, ok.1, if_pos hp], ?_⟩
      intro i hi
      by_cases hlt : i < c
      · exact ok.2 i hlt
      have he : i = c := by omega
      have hn : Nat.nth Nat.Prime c = p := by simpa only [ok.1] using Nat.nth_count hp
      rw [he, hn]
      exact eq_of_beq hb
    next ht =>
      have hp := mt (test_iff (by omega : p < 3500)).mpr ht
      apply ih (p+1) c (by omega) _ h
      exact ⟨by rw [Nat.count_succ, ok.1, if_neg hp, Nat.add_zero], ok.2⟩

private theorem rank_ok (i : ℕ) (hi : i < 451) : tab i = Nat.nth Nat.Prime i := by
  have h0 : ranked 0 0 := ⟨rfl, by intros; omega⟩
  have h1 := advance 500 0 0 95 (by decide) h0 (by decide +kernel)
  have h2 := advance 500 500 95 168 (by decide) h1 (by decide +kernel)
  have h3 := advance 500 1000 168 239 (by decide) h2 (by decide +kernel)
  have h4 := advance 500 1500 239 303 (by decide) h3 (by decide +kernel)
  have h5 := advance 500 2000 303 367 (by decide) h4 (by decide +kernel)
  have h6 := advance 500 2500 367 430 (by decide) h5 (by decide +kernel)
  have h7 := advance 500 3000 430 489 (by decide) h6 (by decide +kernel)
  exact h7.2 i (by omega)

private def span (i : ℕ) : ℕ → ℕ
  | 0 => 1
  | d+1 => span i d * tab (i+d)

private lemma span_eq (i d : ℕ) (h : i+d ≤ 451) :
    span i d = ∏ k ∈ Finset.Ico i (i+d), Nat.nth Nat.Prime k := by
  induction d with
  | zero => simp [span]
  | succ d ih =>
    rw [span, ih (by omega), rank_ok _ (by omega), ← Nat.add_assoc,
      Finset.prod_Ico_succ_top (by omega)]

-- Each 17-bit word stores i-150 in the low nine bits and j-i in the high eight.
private def good (z i d : ℕ) : Bool :=
  if d = 0 then decide (i + z / tab i < 451) && (z % tab i == 0)
  else decide (i+d ≤ 451) && (span i d % z == 1)

private def batch : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | t+1, z, b =>
    if z.gcd 6 == 1 then
      good z (150 + b%512) (b/512%256) && batch t (z+1) (b/131072)
    else batch t (z+1) b

private def witness (z : ℕ) : Prop :=
  ∃ i d : ℕ, 150 ≤ i ∧ good z i d = true

private lemma batch_ok (t a b : ℕ) (h : batch t a b = true)
    (z : ℕ) (lo : a ≤ z) (hi : z < a+t) (hz : z.Coprime 6) : witness z := by
  induction t generalizing a b with
  | zero => omega
  | succ t ih =>
    rw [batch] at h
    split at h
    next =>
      obtain ⟨hv, hr⟩ := Bool.and_eq_true_iff.mp h
      by_cases he : z = a
      · subst z
        exact ⟨_, _, Nat.le_add_right _ _, hv⟩
      · exact ih (a+1) _ hr (by omega) (by omega)
    next hn =>
      have hne : z ≠ a := by
        rintro rfl
        exact hn (beq_iff_eq.mpr hz.gcd_eq_one)
      exact ih (a+1) b h (by omega) (by omega)

private def verified (t : ℕ) : Prop :=
  ∀ z : ℕ, 340 ≤ z → z < t → z.Coprime 6 → witness z

private lemma extend (t a b : ℕ) (v : verified a) (h : batch t a b = true) :
    verified (a+t) := by
  intro z lo hi hz
  by_cases he : z < a
  · exact v z lo he hz
  · exact batch_ok t a b h z (by omega) hi hz

private theorem all_moduli : verified 8000 := by
  have h0 : verified 340 := by intro z lo hi; omega
  have h1 := extend 210 340
    0x1082021f06370184405580507032d80ca00cca06d801508085806400214050f00c68052e063b01498083c0522020d0185824640518020a014480c08081e02fc04348081405e6040a01760080c088404e8013b8106404e802df0406810000c5c063e01360139804d00446016580b20058a08990160828700c7e060d012b80c54056204fb03528115c0554048f037080a8c048a02f7
    h0 (by decide +kernel)
  have h2 := extend 210 550
    0x99e0259031500960090002550189820740c80091d01870093c18e2024d018480928060a0a4e0624813e805fc0a5d02040104005f20244071f819dc05e20e840b8681a8814a402400173008fc18e20c8d0529008e405bc06d40459008d8080c0455016c0331011e80231020a0209419c804160165008b0058e04aa0161008a405800227048f010540c7804ae015a838dc05660222
    h1 (by decide +kernel)
  have h3 := extend 210 760
    0x18028f0b600147814be000b060900028109c0009000400a1c198c0007020a80a10000c06c4091d8001400080281072e0385411de027e020b0000c0004000100000223808c204960670832ec09740414022e0334808fe06d10612818181c9a026f0a3503178185e05080259819e00a3c026904470099814860e8c08468098c0ce6026102288097c08c60695040b0111c0c10025a
    h2 (by decide +kernel)
  have h4 := extend 210 970
    0xc1602c6001500b0c08a4002908920118400500027023c812580d660aba044d00ae4004c0491001280adc00480888050f0008c248200220879800840040001f000f0118c11883a7403598198c003a1291000e0006c105402a7000d000640a2402a4000c09234002e0016031381804002a0014056a0004c00240613031f00a6400220480000800a50106c000f020200038186c000d
    h3 (by decide +kernel)
  have h5 := extend 210 1180
    0x10f2048d0023021b010e000450238001100e2e0043060280bd0440602f2025f00bbc18e2182c048e80bac00842119002080100212a06a40477800fc007c003d001e00b880076003a0223800e400700037035d00b74212602db0411800d814ba061b001a839b0292e0714001a0345c006600320509800c4419c0030001780b4414c602cf001700b380dec002d0b63800b00d5e002b
    h4 (by decide +kernel)
  have h6 := extend 210 1390
    0xc80a1e023804a8c20700063003102c0c18e200610030040e43806005f07678017800ba0921002e00c880cb01479002d829740e2a005a156c852dc25bc0059034180c6409740058046c0015c00ac0055002a0014c0dda0823002900c440c1e0310002885b0000a0004f002701a7c109a004d0854001300096004a002480c180cba062c0c18801200d18348f002381a0c1c8a160d
    h5 (by decide +kernel)
  have h7 := extend 210 1600
    0x28ea06a50040053f009b020c6003f801f800fa08a8003e0190c3e141223095f0424c00f61047003d019f400f21817003c01c5c3076007709250136000ec00750375020ec2d1c0074058982c8c00e6007200388daec0922060d054b819bc10d20e5d0038001bc00dc08c80036841a8443a06c3052304c8c0900006c110e8118c00d60e620035001a438aa00680033801980d2e0065
    h6 (by decide +kernel)
  have h8 := extend 210 1810
    0x1360882004d03be4243c0099004c0025c012c3508004a824542070009405520024c102030be0286832800a1c05180049002442dea0c25054785aac0120008f0217023bc51fc26ce1d13802382566008d0491002302c4206cf0a4a8022c0c1a16a900450022401100087004303288010a108c078f048b41c6800841b22818ec1876060d00418440409f60082033e952fc21e00081
    h7 (by decide +kernel)
  have h9 := extend 210 2020
    0x14120ecc005a011fc243200b3060a802c8016211010e4981234092e0480036c04c90016010320607048e81ca40aa2005781ba821a000ae034b818f0015a00ac005582168015400a90870831543160067500540029c15a4080d0c4180298414e0ea4005280290014600a2121d81acc4de200a106570028018a20442004f8183c0e46092004848027819e6142e004e8027015b604b3
    h8 (by decide +kernel)
  have h10 := extend 210 2230
    0x1a40ae00c0802b48104600d1265d003400da800cf047c0242414e200ce0c858033401983ca400658032801920a58006401b98493414751c248031c54ba00c6006289854018800c30821803081246067003718101021f008360060803000d4a12a3078b802fc017c0651005e821a401781259083d802ec017400b907660331831be0f01005c03a48081400b7005b002d43d841a2f
    h9 (by decide +kernel)
  have h11 := extend 210 2440
    0x1d0164f1356061b80d0400e70e6b01164fcf600e60072820ec1c8a00e4036c023f41db21cd700718038810ac0c8709590038441ca42b50b210425408a40e5200700485001be00de056a0037401b8101b082d8036c3c000a8e006d01144185a16941a8304acc01b210a8044d06c645c1c05080f5402088184a00d8006b829cc01ac12c3035a8035415fa0aac092400350241e00d3
    h10 (by decide +kernel)
  have h12 := extend 210 2650
    0x2101f040083830ec082a01060c680041402081667133987aa0213201030374038fc199206c400810040402001ec0007f803f81d5c09220240803f43036348c007e01af014ba04790b63803ec01f422900672003e4109c14c6007c003dc10e80899007b0423001ea00f40079831b808b200f20874003c401e000ef0077043c001da2e58007605a40246200eb0075003a436141497
    h11 (by decide +kernel)
  have h13 := extend 210 2860
    0x24040b6008f86444258436fc008f03c1411de011d008e0aa98321a16d404128046c023454061b5f8046414240ce4008c0045c122a16c7176a083941cac0673025b8146c022c0115216480450097c01130089098202a2210a7613780444186a06af031980440347c0693008782ab008d4010e035980434322e010c0f85819b002160b0b024280428111c06f81e1d8341011860109
    h12 (by decide +kernel)
  have h14 := extend 210 3070
    0x1d0020990608850d460ea2ac7121f049100c4008370a219043448bc129e1a4385428160e1ecd066c91b4c31020aac0383831880dd00c0015548619c24e20a99095d8696c0256127a110e82a7c0254012900940e9242150149203481005429160cdd080d8049c09be0916093284c90024c01251850018b002480410035b8223471440a2a03828048c206001220090863641c422690
    h13 (by decide +kernel)
  have h15 := extend 210 3280
    0x8fe0682125285aa430ce0aa6066f838482cc607080b4a84ab415ea04da0d6d0988821660808284314a780d8005230408018ec080c2e52144405858254408100c0a038fc387a1a3f033b8391419e6201d08090ebb041d21024090a0c9a01d080ad5195f0311c186c0447101c05c343106287e035102a982c1218631121821fc4c8a18ff1e51833b01c2e0479047002b78241e081e
    h14 (by decide +kernel)
  have h16 := extend 210 3490
    0x3c440a80063e0540014ba081e028381034089e0eb80855030980cca1e97077e052903040290c02470b92410681c33021602088258c0666101c0c3ec348a0ce30973840e020f604120776012d4291e1916257b03c6831a210b5027201acc214e0ad402540103815324eb0070c093b809b20c190a05861e8c8ee329a222786c403d400c490550031580a46184f0d0685488690c0462
    h15 (by decide +kernel)
  have h17 := extend 210 3700
    0x19be06730e138897021543ccd255001c1c103a08871654848342d101e471a4181ca025f806230f3f0e0f4cd380add100782854088e0aec0420862e42daa5a800c39863b4c92c066b0210819f480103c3a0c3d82c9c885c0a5d09770d0f078760c460e0a06bf03c8c12ad048882a8432040e2a0551831242d2e12cf06630485821be2ebb1a180683855a4064d0d1e82380306418b8
    h16 (by decide +kernel)
  have h18 := extend 210 3910
    0xb55210bd0b658285c7478171b057005a4030c01503089201a1814440e610359822981082083b2845862b409f81494496f85c70689410320585828d819e618670982022383880086a0b639b808322c2e07058a0424c759610e1027c814001e3e32080491013dc29d4108c15800809808a420e90f540449009b00c5907280e0b044560673192b069502d2010b90f7f01a9838da486f
    h17 (by decide +kernel)
  have h19 := extend 210 4120
    0xcaa0ce1077f0d8ac2d9812ee0c5c8406c10ee1e2307708a22820401a7d0f2f8510849f80ea4022984b98510010573e578b21419a4146b0b4106468b930243d04440fb382cd63806052b8d084b1082905067887bac25442ed2071d0ab20392e0416020902888844208010c8385488dc6206490d200204c3a0852760c3b84aa82910269a0d0f070742816200107370334c25c6160a
    h18 (by decide +kernel)
  have h20 := extend 210 4330
    0xedca00040c43032344d3012450d060bbc04cbe04df038c0846438bc1497071f81a44090a063b12680da28698c08ef084a870400da82c250420850a484560a0e10710b1000ce03ce700018f29028340abb0b35852bc1590000202231922c0002243a06649538c288606c4274b800000c1a0651163503194414a0481036a0210444e40a80137092888092c06a40a2e8244878a80412
    h19 (by decide +kernel)
  have h21 := extend 210 4540
    0x149c14d4087f81a5c001412570c5a8309831ca0ea20a440593c31de1e7300048a390881e0e84041101c7410e80008126f860a008a40c36210305a50c1c84d002569868f016480e4c0003848a05c547cc903440d840421012c60b3e909c00c860a08068f8236c81f6101b0b728001835ee14751339021902d1a0d0c05218394cc91e123b133004384000a10f31d191004c18e24009
    h20 (by decide +kernel)
  have h22 := extend 210 4750
    0x445c00100b61884201df84cca072c01ab0213204ea185b020d87cfe082200078e24c2cfe1c22040f019201e1404be147e01254001c180f04270eb6434ec1c17072b063b4220a3a51000681a4c2e360a09034a08474255a000c2c61011081c6a280e06878129c363e56d71055878cc09fe0ef70d0906be030921c2b14520834c28223662030685108001616110818991801c8a4304
    h21 (by decide +kernel)
  have h23 := extend 210 4960
    0x520e0017183f89854002c342402870d30c194a17171e520602011da180a085401ac40cf00efc040f89af47d0200151f638519800281acb0f7a8e3c45d48cabd142b168ac1c9610790009909f40a3420f60c5804370803c00121d7986c54407a423e108e912fc08e404d71e81042d0f1203008281c0fb70695a0c8b0d1c8430520700011173e9104040f60c790479034582dc81676
    h22 (by decide +kernel)
  have h24 := extend 210 5170
    0x19ec08741b4c031c40cc612e3032d8418820462913046f0007415a4d0101c038d1302494100d11528d2a01186001c1a20813c0003620d405658da24157426eb0247820a811f6921e1c2784848b1d6540e0746813ac44c8001a311b0590c00322ed40c158793c9dcc34fc3e0002a209cf81cdf034687114755e1820054e0e078158600180338029f485180459158806c24519032d0
    h23 (by decide +kernel)
  have h25 := extend 210 5380
    0x460c0024092483c7c11100ce80b811e22c3128405107870287841a4109100118124410441497431087bc40c101a5b2a40978e8004436a70c1f85c2019ac88551a7a05a40896219160010841242e2a4ef0097e811d440700020264932b10003e508e1c5581abc20ec20b8190f800781cc418a702318604021d20c70045a0921d0842164f08018494489564aff053f0c81415ba361e
    h24 (by decide +kernel)
  have h26 := extend 210 5590
    0x404240e7111a0502c24fc38bf371c88338318838640924000a0d0685cff00138287cb8842edc372294b301d0e04792a7b8140c197e08230670048c010d814da066681acc1c7878ef0f5a850680a2e20383109013a00a3c607c125210b905c20443a06698b8e8743c0ecd0c378009832302c4e08648711081b024db0f639082c20520025201f812b0a1cc7e3c08570207835a8329c
    h25 (by decide +kernel)
  have h27 := extend 210 5800
    0x1402002e0247832c819e63cff0a109888016000ecf0c5c90024e41406d4001681184217a2a580788831b8301616c7073102b48005826cb2f4d9c180495c94de297f0b90c301e0810001584b34860a321113248ebf85d60060b1162e186021c2501c020d0f84079cc04862643800a898923ea50a04859340e383305471a039141190045213041728800521105027306930a9066c1f
    h26 (by decide +kernel)
  have h28 := extend 210 6010
    0x2512469b087d8000c71901ee22a7f8f29d7cc6046a1772000d000040c3b260e07128dcc20001654c049c85d78003363260ea4000641a9c000006458397604343d1b063f84e1438bd00188413079cc083650568b88830dc247e0886048d800600a221743031c4807e3ca41f78800bc1e060cb60971811344d8604690d618b1f595561c5521030cab82d206e0a1488880588d5224ff
    h27 (by decide +kernel)
  have h29 := extend 210 6220
    0x202c6426363e9002000720a220c080711041f224f8038b800e0703c3ac5001b85834501600050e74883a009164c26060008c040d04b8ab00020d155049a0e450a2c8c8747d1c10f80670a4210161482c1080d9a84060de08232c5b0a428006c0e3f5e12024541138091e2a1d09a10f06822f304778287046000b09075b0830465b200350f2d859081cd836442e08843ec10d8263d
    h28 (by decide +kernel)
  have h30 := extend 210 6430
    0x10c280042050a8002848fc061b0f64842b86cb41c733d2800104109c481800202e33489be0009032a0309808ec4a290e110a9ec895622ed00041c86028422e8e070c023bc55f6306f001f9c38c65a62ed4050a8eab4585a003e06788b184007a0007471403b30108c2aa81e5a800f0648e06410e6481b9021ec0a7c3428818ec986e003b13791089000741edb1586100a0000c2c8c
    h29 (by decide +kernel)
  have h31 := extend 210 6640
    0x31a0080d021f8003800880a30030c0bae845bc5e7204919190c7d502c4c00218e058143e000d0e64b40e0712a522f036f0d918b81b3e52000603a7461404eab55519481415382e370e2ab01041806127c0e19118204c9a1522101c1397c61941ee90c0c052ac09d22829065c0ca201a18209c40041605cf4221234305a8002c5c4036aa1f2009af519b80ac91013111f818240a67
    h30 (by decide +kernel)
  have h32 := extend 210 6850
    0x2e0761c2707018184c00904e6a051e832ed1d680e73136991a9c0c7c321e1d2a328600d66103203348202851a400470236082f8f0a8151c00088ebd8211804455137083c035964c13187f8e3f81184c03d182e028a00020105c1e118485820f60efc1c0a83b34518054f02578801181168224e083d08bd438f62e67042f8003c5d4808701c671e934008a5a350f8c9628036002519
    h31 (by decide +kernel)
  have h33 := extend 210 7060
    0xd480050053c8bb50009e1c9808478a12c0c3c0eae345000138002e210f0c0a8118c52120016246e82acc15182099185b098d4009a30b70313852715582200f195c042a02d8c2242002602088245e08de1c4a9f834002a004b1973831c4009400140c1a08860159216ad1430001241082363a2e598e06535423e0b28308004c1944127e15191c1eced580aac13828297c00242630
    h32 (by decide +kernel)
  have h34 := extend 210 7270
    0x51a20e620b4805c5c00ae044229210717491500ae12a7b8015800381021002a882543db4001b27818424c587a0054205a1513c00a654635f0809b54894a0ed1212e8e13cf8f25ec9099204408492030db13188b03c003400521254a7220388a00192961238a518241c51148c161f408811270054411a1414c044ff1b532a088b91c00515b1803124785c5e2b6219ad2fc0030781c
    h33 (by decide +kernel)
  have h35 := extend 210 7480
    0x989e44cb146a8008451d036ee362405b5d196c064f4c6a0016c00403314052e87178317e001f172b880f8256410a802088385400b444c0000f0814c758204080e5091af8649e704a0a5b89248291058862e5e83a001d485e3d0283019dc00b25c2711491c124442a18d92038848ec519a8c5203598f140220428d3602801c5d295c0abf266da726800b02c5f2560c0970003a8259
    h34 (by decide +kernel)
  have h36 := extend 210 7690
    0x5d7600620e4f81244c9f02aef4a198f850c57650d2177f9336c004ad0830030a31b10c26304813398901090e40060343d12c04207222c900120346819c8101b145a8700cbc7c1460002f8926c416628000849942f968842022082e37aec00bc002322378e2dcb91008e0090f80174087c32690d2d8fb7c75d80c0f0276800883876005c047b082bc984c085306538dc3421e61466
    h35 (by decide +kernel)
  have h37 := extend 100 7900
    0x2e2c34b107932e984352a00640b888796c2d8e3ef83677899ccbdd42e392f3883801e5162cfe253688474164e32ce0d8e831c421dc167c1209848fc00c610aa043535934004c1cbb
    h36 (by decide +kernel)
  exact h37

theorem result : OMA.R_oeis_a214196_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro n z lo hi _ hz hc hsize hmin hd
  have loglo : 8 ≤ n.log2 := (Nat.le_log2 (by omega : n ≠ 0)).mpr (by norm_num; omega)
  have big : 45*z < n^2 := by
    have hh := (Nat.mul_lt_mul_of_pos_right hsize (Nat.succ_pos n.log2)).trans_le
      (Nat.div_mul_le_self (n^2) (n.log2+1))
    nlinarith [Nat.mul_le_mul_left (5*z) (show 9 ≤ n.log2+1 by omega)]
  have hz' : z < 8000 := by nlinarith [Nat.pow_le_pow_left hi 2]
  obtain ⟨i, d, hl, ok⟩ := all_moduli z (by omega) hz' hc
  unfold good at ok
  split at ok
  next =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
    have hx : i < 451 := lt_of_le_of_lt (Nat.le_add_right _ _) ok.1
    rw [rank_ok i hx] at ok
    have hw := hd i (by omega) (hx.trans_le lo) (Nat.dvd_of_mod_eq_zero ok.2)
    omega
  next =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
    refine ⟨i, i+d, by omega, by omega, by omega, ?_⟩
    rw [span_eq i d (by omega)] at ok
    unfold Nat.ModEq
    rw [Nat.mod_eq_of_lt hz]
    exact ok.2

end OMA.P_oeis_a214196_R1_H3_R1_H2_R1_H1_R1_H2

private theorem rollup_child_2 : OMA.R_oeis_a214196_R1_H3_R1_H2_R1_H1_R1.H2 :=
  OMA.P_oeis_a214196_R1_H3_R1_H2_R1_H1_R1_H2.result
end RollupPart2

section RollupReduction

open OMA.S_oeis_a214196
private theorem rollup_reduce : OMA.R_oeis_a214196_R1_H3_R1_H2_R1_H1_R1.H1 → OMA.R_oeis_a214196_R1_H3_R1_H2_R1_H1_R1.H2 → OMA.R_oeis_a214196_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 n z hlo hhi
  by_cases h : n ≤ 450
  · exact h1 n z hlo h
  · exact h2 n z (Nat.lt_of_not_ge h) hhi
end RollupReduction

theorem OMA.solution : OMA.R_oeis_a214196_R1_H3_R1_H2_R1.H1 := rollup_reduce rollup_child_1 rollup_child_2
