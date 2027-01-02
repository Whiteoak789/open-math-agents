import OMAReductions.R_oeis_a232891_R1_H1_R1_H2_R1

-- Credit: @PythonProgrammer77
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f3eb8e8cffebd21a019d67c068064d5945387ea9/proofs/oeis-a232891.R1.H1.R1.H1.lean (via LTS Wiki)
-- Credit: @justinehler for the prime mask and coverage verifier in PR #368789
/-!
For 301 ≤ n ≤ 600 the first 6213 products k times the kth prime
already contain every residue. The computation uses the same cutoff
for every modulus. The last required prime is 61751.

Adapt the odd-prime mask to 30876 bits. A composite below 61752
has a prime divisor below 250, so the geometric progressions of
odd multiples certify the mask. The successive chunks then certify
prime indices by counting, including 2 separately.
-/

namespace OMA.ResidueCertificate600

private def pow2Aux : ℕ → ℕ → ℕ
  | 0, _ => 1
  | f + 1, n =>
    if n = 0 then 1
    else
      let h := pow2Aux f (n / 2)
      if n % 2 = 0 then h * h else 2 * h * h

private def pow2 (n : ℕ) : ℕ := pow2Aux 16 n

private lemma pow2Aux_eq : ∀ f n, n < 2 ^ f → pow2Aux f n = 2 ^ n
  | 0, n, hn => by
    have : n = 0 := by omega
    subst this; rfl
  | f + 1, n, hn => by
    unfold pow2Aux
    split_ifs with h0 he
    · subst h0; rfl
    · have hhalf : n / 2 < 2 ^ f := by
        rw [pow_succ] at hn; omega
      rw [pow2Aux_eq f (n / 2) hhalf, ← pow_add]
      congr 1; omega
    · have hhalf : n / 2 < 2 ^ f := by
        rw [pow_succ] at hn; omega
      rw [pow2Aux_eq f (n / 2) hhalf, mul_assoc, ← pow_add, ← pow_succ']
      congr 1; omega

private lemma pow2_eq {n : ℕ} (hn : n < 65536) : pow2 n = 2 ^ n :=
  pow2Aux_eq 16 n (by norm_num; exact hn)

private lemma testBit_add_mul_two_pow (a b p i : ℕ) (ha : a < 2 ^ p) :
    (a + 2 ^ p * b).testBit i = if i < p then a.testBit i else b.testBit (i - p) := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  split_ifs with hi
  · have hsub : p = (p - i) + i := by omega
    have hdiv : (a + 2 ^ p * b) / 2 ^ i = a / 2 ^ i + 2 ^ (p - i) * b := by
      rw [hsub, pow_add, mul_right_comm, mul_comm (2 ^ (p - i)) b]
      have hpos : 0 < 2 ^ i := by positivity
      rw [Nat.add_mul_div_right _ _ hpos, Nat.add_sub_cancel, mul_comm b]
    rw [hdiv]
    have h2 : 2 ∣ 2 ^ (p - i) := dvd_pow_self 2 (by omega)
    have hmod : (a / 2 ^ i + 2 ^ (p - i) * b) % 2 = (a / 2 ^ i) % 2 := by
      rw [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd h2, zero_mul, Nat.zero_mod, add_zero,
        Nat.mod_mod]
    simp [hmod]
  · have hsub : i = p + (i - p) := by omega
    have hpos_p : 0 < 2 ^ p := by positivity
    have hdiv : (a + 2 ^ p * b) / 2 ^ i = b / 2 ^ (i - p) := by
      rw [hsub, pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hpos_p,
        Nat.div_eq_of_lt ha, zero_add, Nat.add_sub_cancel_left]
    simp [hdiv]

private def geom (p k : ℕ) : ℕ := (pow2 (k * p) - 1) / (pow2 p - 1)

private def geomRec (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => 1 + 2 ^ p * geomRec p k

private lemma geomRec_mul (p : ℕ) : ∀ k, geomRec p k * (2 ^ p - 1) = 2 ^ (k * p) - 1
  | 0 => by simp [geomRec]
  | k + 1 => by
    have h1 : 1 ≤ 2 ^ p := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ (k * p) := Nat.one_le_two_pow
    simp only [geomRec]
    rw [add_mul, one_mul, mul_assoc, geomRec_mul p k]
    have hmul : 2 ^ p * (2 ^ (k * p) - 1) = 2 ^ (k * p + p) - 2 ^ p := by
      rw [Nat.mul_sub, mul_one, ← pow_add, add_comm p (k * p)]
    rw [hmul, add_mul, one_mul]
    have h3 : 2 ^ p ≤ 2 ^ (k * p + p) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

private lemma geom_eq_geomRec {p k : ℕ} (hp : 0 < p) (hpB : p < 65536) (hkpB : k * p < 65536) :
    geom p k = geomRec p k := by
  unfold geom
  rw [pow2_eq hkpB, pow2_eq hpB, ← geomRec_mul p k]
  have hpos : 0 < 2 ^ p - 1 := by
    have : 2 ≤ 2 ^ p := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp
    omega
  exact Nat.mul_div_cancel _ hpos

private lemma testBit_geomRec {p : ℕ} (hp : 0 < p) :
    ∀ k i, (geomRec p k).testBit i = decide (p ∣ i ∧ i < k * p)
  | 0, _ => by simp [geomRec]
  | k + 1, i => by
    simp only [geomRec]
    have h1 : (1 : ℕ) < 2 ^ p := Nat.one_lt_two_pow (by omega)
    rw [testBit_add_mul_two_pow 1 (geomRec p k) p i h1]
    split_ifs with hi
    · have hbit1 : (1 : ℕ).testBit i = decide (i = 0) := by
        cases i with
        | zero => rfl
        | succ n =>
          simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
          have : 1 < 2 ^ (n + 1) := Nat.one_lt_two_pow (by omega)
          rw [Nat.div_eq_of_lt this]
      rw [hbit1]
      simp only [decide_eq_decide]
      constructor
      · intro h0; subst h0; exact ⟨dvd_zero p, by positivity⟩
      · rintro ⟨hd, _⟩
        by_contra h0
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hd
        omega
    · rw [testBit_geomRec hp k (i - p)]
      simp only [decide_eq_decide]
      constructor
      · rintro ⟨hd, hlt⟩
        refine ⟨?_, ?_⟩
        · have : i = (i - p) + p := by omega
          rw [this]; exact Nat.dvd_add hd (dvd_refl p)
        · rw [add_mul, one_mul]; omega
      · rintro ⟨hd, hlt⟩
        refine ⟨?_, ?_⟩
        · exact (Nat.dvd_sub_iff_left (by omega) (dvd_refl p)).mpr hd
        · rw [add_mul, one_mul] at hlt; omega

private def allRange (f : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, lo, len => if len = 0 then true else f lo
  | fuel + 1, lo, len =>
    if len = 0 then true
    else if len = 1 then f lo
    else
      let h := len / 2
      allRange f fuel lo h && allRange f fuel (lo + h) (len - h)

private lemma allRange_spec (f : ℕ → Bool) :
    ∀ fuel lo len, len ≤ 2 ^ fuel → allRange f fuel lo len = true →
      ∀ x, lo ≤ x → x < lo + len → f x = true
  | 0, lo, len, hlen, hall, x, hlo, hhi => by
    have hle1 : len ≤ 1 := by simpa using hlen
    unfold allRange at hall
    split_ifs at hall with h0
    · omega
    · have hx : x = lo := by omega
      subst hx; exact hall
  | fuel + 1, lo, len, hlen, hall, x, hlo, hhi => by
    unfold allRange at hall
    split_ifs at hall with h0 h1
    · omega
    · have : x = lo := by omega
      subst this; exact hall
    · rw [Bool.and_eq_true] at hall
      have hpow : len ≤ 2 * 2 ^ fuel := by rw [pow_succ'] at hlen; exact hlen
      have hh1 : len / 2 ≤ 2 ^ fuel := by omega
      have hh2 : len - len / 2 ≤ 2 ^ fuel := by omega
      by_cases hx : x < lo + len / 2
      · exact allRange_spec f fuel lo (len / 2) hh1 hall.1 x hlo hx
      · exact allRange_spec f fuel (lo + len / 2) (len - len / 2) hh2 hall.2 x (by omega) (by omega)

private def L : ℕ := 30876

private def oddPrimes : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241]

private lemma oddPrimes_props : ∀ p ∈ oddPrimes, 3 ≤ p ∧ p ≤ 249 ∧ p % 2 = 1 := by decide

private def isPrimeBool (q : ℕ) : Bool :=
  (2 ≤ q) && allRange (fun d => d * d > q || q % d != 0) 4 2 15

private lemma isPrimeBool_of_prime {q : ℕ} (hq : q.Prime) (hqB : q < 250) :
    isPrimeBool q = true := by
  have hall : allRange (fun d => d * d > q || q % d != 0) 4 2 15 = true := by
    by_contra hnot
    have aux : ∀ fuel lo len,
        (∀ d, lo ≤ d → d < lo + len → (d * d > q || q % d != 0) = true) →
        allRange (fun d => d * d > q || q % d != 0) fuel lo len = true := by
      intro fuel
      induction fuel with
      | zero =>
        intro lo len hd
        unfold allRange; split_ifs with h0
        · rfl
        · exact hd lo le_rfl (by omega)
      | succ fuel ih =>
        intro lo len hd
        unfold allRange; split_ifs with h0 h1
        · rfl
        · exact hd lo le_rfl (by omega)
        · rw [Bool.and_eq_true]
          exact ⟨ih lo (len / 2) (fun d h1 h2 => hd d h1 (by omega)),
                 ih (lo + len / 2) (len - len / 2) (fun d h1 h2 => hd d (by omega) (by omega))⟩
    apply hnot
    apply aux
    intro d hd2 _
    by_cases hsq : d * d > q
    · simp [hsq]
    · simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne]
      right
      intro hmod
      rcases hq.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h1 | hs
      · omega
      · subst hs; nlinarith [hq.two_le]
  unfold isPrimeBool
  simp [hq.two_le, hall]

private def inListBool (xs : List ℕ) (q : ℕ) : Bool := xs.any (fun x => x == q)

private lemma oddPrimes_complete : ∀ q < 250, Nat.Prime q → q = 2 ∨ q ∈ oddPrimes := by
  have h : allRange (fun q => !isPrimeBool q || (q == 2) || inListBool oddPrimes q) 8 0 250 = true :=
    rfl
  intro q hq hp
  have h1 := allRange_spec _ 8 0 250 (by norm_num) h q (Nat.zero_le q) (by omega)
  have hpb := isPrimeBool_of_prime hp hq
  rw [hpb] at h1
  simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at h1
  rcases h1 with h2 | hin
  · exact Or.inl h2
  · right
    unfold inListBool at hin
    rw [List.any_eq_true] at hin
    rcases hin with ⟨x, hx, hxq⟩
    exact beq_iff_eq.mp hxq ▸ hx

private def compMask (p : ℕ) : ℕ :=
  let r := (3 * p - 1) / 2
  let k := (L - r + p - 1) / p
  geom p k <<< r

private lemma testBit_compMask {p i : ℕ} (hp : 3 ≤ p) (hodd : p % 2 = 1)
    (hpB : p ≤ 249) (hi : i < L) :
    (compMask p).testBit i = decide (p ∣ 2 * i + 1 ∧ p < 2 * i + 1) := by
  unfold compMask
  set r := (3 * p - 1) / 2
  set k := (L - r + p - 1) / p
  have h2r : 2 * r + 1 = 3 * p := by omega
  have hrB : r ≤ 373 := by omega
  have hcov : L ≤ r + k * p := by
    have hdiv := Nat.div_add_mod (L - r + p - 1) p
    have hmod : (L - r + p - 1) % p < p := Nat.mod_lt _ (by omega)
    rw [mul_comm] at hdiv
    change k * p + (L - r + p - 1) % p = L - r + p - 1 at hdiv
    omega
  have hkpB : k * p < 65536 := by
    have hdiv := Nat.div_add_mod (L - r + p - 1) p
    rw [mul_comm] at hdiv
    change k * p + (L - r + p - 1) % p = L - r + p - 1 at hdiv
    have : k * p ≤ L - r + p - 1 := by omega
    simp only [L] at this ⊢
    omega
  rw [Nat.testBit_shiftLeft]
  by_cases hri : r ≤ i
  · have hge : (decide (i ≥ r)) = true := decide_eq_true hri
    rw [hge, Bool.true_and]
    rw [show (L - r + p - 1) / p = k from rfl]
    rw [geom_eq_geomRec (by omega) (by omega) hkpB, testBit_geomRec (by omega)]
    simp only [decide_eq_decide]
    have hlt : i - r < k * p := by omega
    have hgt : p < 2 * i + 1 := by omega
    have hcop : Nat.Coprime p 2 := (Nat.coprime_two_right).mpr (Nat.odd_iff.mpr hodd)
    have hrewrite : 2 * i + 1 = 3 * p + 2 * (i - r) := by omega
    constructor
    · rintro ⟨hd, _⟩
      refine ⟨?_, hgt⟩
      rw [hrewrite]
      exact Nat.dvd_add (dvd_mul_left p 3) (dvd_mul_of_dvd_right hd 2)
    · rintro ⟨hd, _⟩
      refine ⟨?_, hlt⟩
      rw [hrewrite] at hd
      have hd2 : p ∣ 2 * (i - r) := (Nat.dvd_add_right (dvd_mul_left p 3)).mp hd
      exact hcop.dvd_of_dvd_mul_left hd2
  · simp only [decide_eq_false (by omega : ¬ r ≤ i), Bool.false_and]
    symm
    simp only [decide_eq_false_iff_not]
    rintro ⟨hd, hgt⟩
    rcases hd with ⟨q, hq⟩
    have hq1 : 1 < q := by nlinarith
    have hq3 : q < 3 := by nlinarith
    have hq2 : q = 2 := by omega
    subst hq2
    omega

private def M : ℕ := 0x801240809121224a05200801928008a04a0c801001120060240a60001220044008820000101841100220001220a0090000110902d06180420000420102434014880810806184892904000002090414000112020404084010920400500832000910000190424802c32400014414080420480110000880800100104822012812022400ca20065200040940200141001a04b0030892110c84400000110802906184080884402920424486004c304820a00901165100000008000060224044808248805000804300248049000800140061821221821a0010114000080024c128940301a0100c200125120a04008140028024060100248840121a4400812894110820514000112020c001800848021000204044848060300040a0c22100c021824204a2082110502094000094802484130c160101020245800a48021201840908a0014020c80100086884c10d20424810110910800400820006810c00184022804022106490004180012420080406900d100801244b4892002000414812112c009861204200024100840804101800208044008b60100200021204349000220200844800905300041100a4084400c20014402014000822480800914000920080c90100d028260140b40040124065300129020228804844020001001040a08241004220021040061120008820a4032900510082400894080020c02410014094930580100c008028008004140229005009000a04201860009800144061060105045844028001028044a4810080c12806004014800810420490c120120008a01000a2910c104841000140100000a2130000110430022504080104d02120090080106120024100816004410122400c24086102420180400190022902084804890502082014880990410ca6480080106c100200a0090184102d001048160040000860a08001140304801204060121109040004148104020200208028020009a4000ca0810900006010092002902804510802810c000a4080010092032884484406810c009800040b09800204804208829068004260808101068009204240000861320020140a20141301801a0026002100c04400082990130402034480104102582120c04012000020120c30800d10826094806000000d041800a20140220064a00129908104005840820105001820108208804005220240021840209001004900005120a2404880104102402184830000d00586010034084810884120084912520002010830806402182004494884020404080400106912880480032100100500004004080410424400c328000304a00a0082980812902010c048840020a2104812980020804000c10806400984004420082c201244000a6010430024000422094800000480484112d000020a4810002120522010804086010504420092100000920420410100d10c205100a08100004860100329800024044000048028229020844048820228021044160104100860a0012910d00022020496082522000500010004c204800000041969100040b04220800328841808241065004a0530884010030020400000116d00900014802004430120584834000c00402090012102022c800000021900220840040809041008804040840028304024204209109120060000a4184400520480890884d12420130002004130400400422812d225001a4824084122022430010082c105261040220004121840200b4080c10d240808948808320005100121801108000904229025325020004a01920208204200060864004844000201049021a44304b0104c205000140128809201004104248009028205904a4102022882000434000000c201048900808308224a08200168000200148800000124004148040141121801a0824800800c805004a20101100040a44909864008821104048848008a20008a0800412084010ca0000422802104086880c025044000021961108840340240929108000b00a00101209004340820124209040208808061121a2404c060840321001940800004000065808000101200805940a0910400c820144908140009000204048800205a00a4800002110884480806080c00020004026000912102080c269061104a45200809008104021340301160005004200901844208020240108005108064240240028329060848108104101a60904201141224804244008828228841a0014096120100000484010c009224044821041100a0010812006102124004016890912080420830084820c801340020920300000048000001025805000969060200041840a09104021020a48021821200240100020944104a21304260028000040304200901024801b0020800402c221100848920300804a0c800049009860a0c10084402004190810890d02126400816000820c241a0000000500982004000900522080500892006030480584c201108008000944b4186512020510084884500020520810096830484180000800822886010c00092022180504484092830406404c008040029800344a2004000d204800048104320225300160029208200304861005329040b04b0000520500420c84080c00c021244b20060120844240000020221021800100900300841b0020802912020090084802c205801144000000005a20040149820004a25848a0014d009a2030002184820902400092004520080410c26184112004424000812910484124800010100d021044160060100a0020c00802402920400c24100822424110034094930082080406004800820094000192820502020400190402400020c801140208245800128004021004244821868020224808908040220841908248121320040040a0012d100020104049044008a2024014814020980120890804d120a60a4826086500502404080894032120000c00086112c00000422100c02080020c309041200a2014080912c00c044200028029129824a0cb4000530100480812000c000861804009801104a01840009001100020348241800204820000808068205260208120124009a0090086180c109044100900801325864b0400912000480414020010510802104890892020422014414002c304201204921104009a2020004104502c041008a60908101201900201900228244040840921029041304b0100502000000c948808300804844a0106c000044a4420004832120094810810100580400432810802c201040229004109040a04040041224820008820100200a04844201140028064808260801104000100028848024061008141169224841204a0910520400104c248941001a2410404912c00800184c800168129040b44320041001020808100800304024908160840200201344048808204020908b4186522100430090102400486400012802910086094432084022c06400006804c20084030404910010484180480002822d82080400014020d20520c06092820ca04248101009100804108a2180502820484830810402104180016186112c001340a69020001020948b0002402d000244008024201a21244a01024100260008b6100c028221100b0890110000180406096820c20410080182020900020c84106002c00030802894010d244a0010804410182010094106812524100882804c20582430410890030024430024110102982084430900400000124092090c20024124c90916d020a6400004084410122104826800c02406010000994020480510024082000d820004200800025204044820904208840040100128001060340841005229204140228104101a41804160149208841004869801104061b0004006520c02130c82100820c20080c80106110120030430002810c065008200841324a01208301169008844940260001008801a0c80880102422404004916420126020092900c12880020c820020028241000a60105301820a0004912010800494006812520004130424080400120500c90016800006080892816d001000908060801029241940200009124a04904368000028a41b0420900c10884080814012422820410894184030922184ca01121009204104321024225044008140008104a21200128860220a44040a2892522502020414096400180034c940808108041848a29060100240b00841000320040840140948000200b0812014030c000a0006112c02d02010c00884402c80130c16984010122404810810102102084492100520c040800328141200221104300029228a00904a40008125001b00a4890402ca2500004104c108840240a01109100824940261049101260848928901205045108340028120041144861820224000344800965001801340028024309064a04908028009a44904b0000820c06114010010500522000c008809320a00a4082090810180114820890522800404016184020d004a0c30802002122404430004832026484800084420102520c028029208a04944008800301060840b4016000880104096110c101a24a00820105128864008a6086400c001800048044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a64b4cb6e

private def allCover : ℕ := oddPrimes.foldl (fun acc p => acc ||| compMask p) 0

private lemma no_overlap : oddPrimes.all (fun p => (M &&& compMask p) == 0) = true := by decide +kernel

private lemma full_cover : ((M ||| allCover) &&& (pow2 L - 2)) = pow2 L - 2 := by decide +kernel

private lemma testBit_foldl_lor (ps : List ℕ) (acc i : ℕ) :
    (ps.foldl (fun a p => a ||| compMask p) acc).testBit i = true →
      acc.testBit i = true ∨ ∃ p ∈ ps, (compMask p).testBit i = true := by
  induction ps generalizing acc with
  | nil => intro h; exact Or.inl h
  | cons p ps ih =>
    simp only [List.foldl_cons]
    intro h
    rcases ih (acc ||| compMask p) h with h1 | ⟨q, hq, hb⟩
    · rw [Nat.testBit_lor, Bool.or_eq_true] at h1
      rcases h1 with ha | hp
      · exact Or.inl ha
      · exact Or.inr ⟨p, by simp, hp⟩
    · exact Or.inr ⟨q, by simp [hq], hb⟩

private lemma M_prime_iff {i : ℕ} (hi1 : 1 ≤ i) (hiL : i < L) :
    (2 * i + 1).Prime ↔ M.testBit i = true := by
  constructor
  · intro hp
    by_contra hM
    have hMf : M.testBit i = false := Bool.eq_false_iff.mpr hM
    have hmask : (pow2 L - 2).testBit i = true := by
      have heq : pow2 L - 2 = 2 * (2 ^ (L - 1) - 1) := by
        rw [pow2_eq (by simp [L])]
        have : 2 ^ L = 2 * 2 ^ (L - 1) := by
          have : L = (L - 1) + 1 := by simp [L]
          conv_lhs => rw [this, pow_succ']
        omega
      rw [heq]
      have : 2 * (2 ^ (L - 1) - 1) = 0 + 2 ^ 1 * (2 ^ (L - 1) - 1) := by ring
      rw [this, testBit_add_mul_two_pow 0 _ 1 i (by norm_num)]
      rw [if_neg (by omega), Nat.testBit_two_pow_sub_one]
      simp only [decide_eq_true_eq]
      omega
    have hbit : ((M ||| allCover) &&& (pow2 L - 2)).testBit i = true := by
      rw [full_cover]; exact hmask
    rw [Nat.testBit_land, Nat.testBit_lor, hMf, Bool.false_or, Bool.and_eq_true] at hbit
    rcases testBit_foldl_lor oddPrimes 0 i hbit.1 with h0 | ⟨p, hpMem, hpb⟩
    · simp at h0
    · rcases oddPrimes_props p hpMem with ⟨hp3, hpB, hpOdd⟩
      rw [testBit_compMask hp3 hpOdd hpB hiL] at hpb
      simp only [decide_eq_true_eq] at hpb
      rcases hp.eq_one_or_self_of_dvd p hpb.1 with h1 | hs <;> omega
  · intro hM
    by_contra hnp
    have hm_gt : 1 < 2 * i + 1 := by omega
    have hq_prime : (2 * i + 1).minFac.Prime := Nat.minFac_prime (by omega)
    have hq_dvd : (2 * i + 1).minFac ∣ (2 * i + 1) := Nat.minFac_dvd (2 * i + 1)
    have hq_sq : (2 * i + 1).minFac * (2 * i + 1).minFac ≤ 2 * i + 1 := by
      have := Nat.minFac_sq_le_self (by omega : 0 < 2 * i + 1) hnp
      rwa [sq] at this
    have hq_lt250 : (2 * i + 1).minFac < 250 := by
      by_contra hge
      have h250 : 250 * 250 ≤ (2 * i + 1).minFac * (2 * i + 1).minFac :=
        Nat.mul_le_mul (by omega) (by omega)
      have hi_lt : i < 30876 := hiL
      omega
    have hq_ne2 : (2 * i + 1).minFac ≠ 2 := by
      intro h2
      rw [h2] at hq_dvd
      omega
    have hq_mem : (2 * i + 1).minFac ∈ oddPrimes :=
      (oddPrimes_complete (2 * i + 1).minFac hq_lt250 hq_prime).resolve_left hq_ne2
    have hq_lt_m : (2 * i + 1).minFac < 2 * i + 1 := by
      rcases Nat.eq_or_lt_of_le (Nat.minFac_le (by omega : 0 < 2 * i + 1)) with heq | hlt
      · rw [heq] at hq_prime; exact absurd hq_prime hnp
      · exact hlt
    rcases oddPrimes_props (2 * i + 1).minFac hq_mem with ⟨hp3, hpB, hpOdd⟩
    have hno := (List.all_eq_true.mp no_overlap) (2 * i + 1).minFac hq_mem
    simp only [beq_iff_eq] at hno
    have hbit : (M &&& compMask (2 * i + 1).minFac).testBit i = false := by rw [hno]; simp
    rw [Nat.testBit_land, hM, Bool.true_and, testBit_compMask hp3 hpOdd hpB hiL] at hbit
    simp only [decide_eq_false_iff_not] at hbit
    exact hbit ⟨hq_dvd, hq_lt_m⟩

private def strictIn (prev hi : ℕ) : List ℕ → Bool
  | [] => true
  | i :: rest => decide (prev ≤ i) && decide (i < hi) && strictIn (i + 1) hi rest

private lemma strictIn_lb {p hi : ℕ} {xs : List ℕ}
    (hs : strictIn p hi xs = true) : ∀ x ∈ xs, p ≤ x := by
  induction xs generalizing p with
  | nil => intro x hx; simp at hx
  | cons a as iha =>
    simp only [strictIn, Bool.and_eq_true, decide_eq_true_eq] at hs
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hs.1.1
    · have := iha hs.2 x hx'; omega

private def sumPow2Sub (lo : ℕ) : List ℕ → ℕ
  | [] => 0
  | i :: rest => (1 <<< (i - lo)) + sumPow2Sub lo rest

private lemma dvd_sumPow2Sub {lo prev hi : ℕ} {is : List ℕ}
    (hs : strictIn prev hi is = true) :
    2 ^ (prev - lo) ∣ sumPow2Sub lo is := by
  induction is generalizing prev with
  | nil => simp [sumPow2Sub]
  | cons i rest ih =>
    simp only [strictIn, Bool.and_eq_true, decide_eq_true_eq] at hs
    rcases hs with ⟨⟨hpi, _⟩, hrest⟩
    unfold sumPow2Sub
    apply Nat.dvd_add
    · rw [Nat.shiftLeft_eq, one_mul]
      exact Nat.pow_dvd_pow 2 (by omega)
    · exact dvd_trans (Nat.pow_dvd_pow 2 (by omega)) (ih hrest)

private lemma testBit_sumPow2Sub {lo prev hi : ℕ} {is : List ℕ}
    (hlp : lo ≤ prev) (hs : strictIn prev hi is = true) (t : ℕ) :
    (sumPow2Sub lo is).testBit t = decide (lo + t ∈ is) := by
  induction is generalizing prev with
  | nil => simp [sumPow2Sub]
  | cons i rest ih =>
    simp only [strictIn, Bool.and_eq_true, decide_eq_true_eq] at hs
    rcases hs with ⟨⟨hpi, _⟩, hrest⟩
    have hd : 2 ^ (i + 1 - lo) ∣ sumPow2Sub lo rest := dvd_sumPow2Sub hrest
    rcases hd with ⟨q, hq⟩
    have heq : sumPow2Sub lo (i :: rest) = 2 ^ (i - lo) + 2 ^ (i - lo + 1) * q := by
      unfold sumPow2Sub
      rw [Nat.shiftLeft_eq, one_mul, hq]
      have : i + 1 - lo = i - lo + 1 := by omega
      rw [this]
    have hlt : 2 ^ (i - lo) < 2 ^ (i - lo + 1) := by
      have hp : 0 < 2 ^ (i - lo) := by positivity
      rw [pow_succ]
      omega
    rw [heq, testBit_add_mul_two_pow _ _ (i - lo + 1) t hlt]
    split_ifs with ht
    · rw [Nat.testBit_two_pow]
      simp only [decide_eq_decide]
      constructor
      · intro he
        exact List.mem_cons.mpr (Or.inl (by omega))
      · intro hmem
        rcases List.mem_cons.mp hmem with he | hmem'
        · omega
        · exfalso
          have := strictIn_lb hrest (lo + t) hmem'
          omega
    · have hih := ih (by omega) hrest
      have hq_bit : q.testBit (t - (i - lo + 1)) = (sumPow2Sub lo rest).testBit t := by
        rw [hq, show i + 1 - lo = i - lo + 1 by omega]
        have h := testBit_add_mul_two_pow 0 q (i - lo + 1) t (by positivity)
        simp only [zero_add] at h
        rw [h, if_neg ht]
      rw [hq_bit, hih]
      simp only [decide_eq_decide, List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (he | hmem')
        · omega
        · exact hmem'

private def checkChunk (c : ℕ × ℕ × ℕ × List ℕ) : Bool :=
  let (_, lo, hi, is) := c
  decide (lo ≤ hi) &&
    strictIn lo hi is &&
    (sumPow2Sub lo is == (M >>> lo) &&& ((1 <<< (hi - lo)) - 1))

private def checkChunksSeq : ℕ → ℕ → List (ℕ × ℕ × ℕ × List ℕ) → Bool
  | _, lo, [] => lo == L
  | j, lo, (j0, lo', hi, is) :: rest =>
    (j == j0) && (lo == lo') && checkChunk (j0, lo', hi, is) &&
      checkChunksSeq (j + is.length) hi rest

private def is0 : List ℕ := [1, 2, 3, 5, 6, 8, 9, 11, 14, 15, 18, 20, 21, 23, 26, 29, 30, 33, 35, 36, 39, 41, 44, 48, 50, 51, 53, 54, 56, 63, 65, 68, 69, 74, 75, 78, 81, 83, 86, 89, 90, 95, 96, 98, 99, 105, 111, 113, 114, 116, 119, 120, 125, 128, 131, 134, 135, 138, 140, 141, 146, 153, 155, 156]
private def is1 : List ℕ := [158, 165, 168, 173, 174, 176, 179, 183, 186, 189, 191, 194, 198, 200, 204, 209, 210, 215, 216, 219, 221, 224, 228, 230, 231, 233, 239, 243, 245, 249, 251, 254, 260, 261, 270, 273, 278, 281, 284, 285, 288, 293, 296, 299, 300, 303, 306, 308, 309, 315, 320, 321, 323, 326, 329, 330, 336, 338, 341, 345, 350, 354, 359, 363]
private def is2 : List ℕ := [366, 369, 371, 375, 378, 380, 384, 386, 393, 398, 404, 405, 410, 411, 413, 414, 419, 426, 428, 429, 431, 438, 440, 441, 443, 453, 455, 459, 464, 468, 470, 473, 476, 483, 485, 488, 491, 495, 498, 504, 506, 509, 510, 515, 516, 519, 524, 525, 530, 531, 534, 543, 545, 546, 548, 551, 554, 558, 561, 564, 575, 576, 581, 585]
private def is3 : List ℕ := [590, 593, 596, 600, 606, 608, 611, 614, 615, 618, 624, 629, 638, 639, 641, 644, 645, 648, 650, 651, 653, 659, 660, 663, 680, 683, 686, 690, 699, 704, 711, 713, 714, 716, 719, 723, 725, 726, 729, 735, 740, 741, 743, 744, 746, 749, 755, 761, 765, 771, 774, 776, 779, 783, 785, 789, 791, 798, 800, 803, 804, 806, 809, 810]
private def is4 : List ℕ := [813, 818, 828, 831, 833, 834, 846, 848, 849, 854, 860, 861, 866, 870, 873, 876, 879, 888, 891, 893, 894, 900, 905, 911, 915, 923, 930, 933, 935, 936, 938, 939, 944, 950, 953, 956, 965, 966, 974, 975, 986, 989, 993, 996, 998, 999, 1001, 1005, 1008, 1013, 1014, 1019, 1026, 1031, 1034, 1040, 1041, 1043, 1044, 1049, 1055, 1056, 1064, 1065]
private def is5 : List ℕ := [1068, 1070, 1071, 1076, 1080, 1089, 1101, 1103, 1106, 1110, 1118, 1119, 1121, 1125, 1133, 1134, 1136, 1140, 1143, 1146, 1148, 1154, 1155, 1166, 1169, 1170, 1173, 1175, 1178, 1185, 1188, 1190, 1191, 1194, 1196, 1199, 1205, 1208, 1211, 1218, 1220, 1223, 1229, 1233, 1236, 1238, 1251, 1260, 1265, 1269, 1271, 1274, 1275, 1278, 1289, 1295, 1296, 1304, 1308, 1310, 1316, 1323, 1328, 1329]
private def is6 : List ℕ := [1331, 1335, 1338, 1341, 1343, 1344, 1346, 1349, 1353, 1355, 1356, 1359, 1364, 1365, 1370, 1374, 1376, 1383, 1388, 1394, 1395, 1398, 1400, 1401, 1409, 1416, 1418, 1421, 1425, 1428, 1430, 1439, 1443, 1448, 1451, 1454, 1458, 1463, 1469, 1476, 1478, 1481, 1484, 1485, 1499, 1500, 1505, 1509, 1511, 1518, 1520, 1524, 1530, 1533, 1539, 1541, 1544, 1554, 1559, 1560, 1568, 1581, 1583, 1584]
private def is7 : List ℕ := [1590, 1593, 1595, 1601, 1604, 1608, 1610, 1614, 1625, 1626, 1628, 1629, 1635, 1649, 1650, 1653, 1656, 1659, 1661, 1664, 1665, 1671, 1673, 1679, 1680, 1685, 1686, 1694, 1695, 1703, 1706, 1716, 1724, 1728, 1730, 1731, 1733, 1734, 1745, 1749, 1755, 1758, 1763, 1764, 1766, 1769, 1770, 1773, 1778, 1779, 1785, 1790, 1791, 1796, 1803, 1806, 1808, 1811, 1815, 1818, 1821, 1829, 1835, 1836]
private def is8 : List ℕ := [1838, 1845, 1848, 1850, 1854, 1859, 1863, 1866, 1869, 1880, 1883, 1884, 1889, 1896, 1898, 1901, 1910, 1911, 1916, 1923, 1925, 1926, 1931, 1938, 1940, 1944, 1953, 1955, 1958, 1959, 1961, 1964, 1965, 1971, 1973, 1983, 1994, 2000, 2001, 2003, 2006, 2009, 2010, 2013, 2024, 2025, 2028, 2036, 2039, 2045, 2046, 2049, 2055, 2063, 2064, 2066, 2069, 2076, 2078, 2079, 2088, 2100, 2105, 2108]
private def is9 : List ℕ := [2109, 2114, 2115, 2120, 2121, 2126, 2129, 2130, 2135, 2136, 2141, 2144, 2148, 2163, 2168, 2169, 2174, 2178, 2181, 2186, 2195, 2198, 2204, 2210, 2211, 2220, 2223, 2225, 2228, 2231, 2240, 2241, 2246, 2253, 2256, 2258, 2259, 2261, 2273, 2274, 2280, 2283, 2291, 2295, 2298, 2301, 2310, 2318, 2319, 2321, 2324, 2325, 2328, 2331, 2336, 2339, 2345, 2351, 2360, 2361, 2364, 2366, 2375, 2379]
private def is10 : List ℕ := [2391, 2393, 2394, 2396, 2399, 2400, 2406, 2408, 2415, 2430, 2435, 2438, 2444, 2451, 2454, 2459, 2465, 2466, 2468, 2471, 2475, 2478, 2483, 2484, 2486, 2493, 2496, 2499, 2501, 2504, 2505, 2510, 2511, 2519, 2525, 2529, 2538, 2540, 2543, 2549, 2550, 2553, 2556, 2559, 2573, 2576, 2583, 2585, 2589, 2594, 2598, 2604, 2613, 2615, 2616, 2618, 2630, 2636, 2639, 2640, 2648, 2651, 2654, 2661]
private def is11 : List ℕ := [2666, 2673, 2675, 2690, 2693, 2696, 2699, 2703, 2706, 2708, 2709, 2715, 2718, 2720, 2721, 2724, 2735, 2738, 2739, 2741, 2750, 2751, 2753, 2759, 2760, 2763, 2765, 2778, 2781, 2784, 2786, 2790, 2795, 2811, 2819, 2820, 2823, 2825, 2826, 2828, 2829, 2834, 2841, 2844, 2846, 2850, 2855, 2858, 2868, 2870, 2871, 2874, 2889, 2891, 2895, 2900, 2903, 2906, 2910, 2913, 2919, 2921, 2924, 2925]
private def is12 : List ℕ := [2928, 2930, 2933, 2934, 2939, 2940, 2948, 2951, 2961, 2963, 2969, 2976, 2990, 2993, 3003, 3005, 3014, 3018, 3021, 3023, 3026, 3033, 3036, 3039, 3044, 3045, 3050, 3056, 3060, 3065, 3066, 3071, 3075, 3081, 3086, 3098, 3099, 3101, 3105, 3108, 3110, 3114, 3123, 3128, 3131, 3134, 3135, 3138, 3143, 3149, 3150, 3155, 3158, 3161, 3164, 3168, 3171, 3176, 3179, 3180, 3183, 3186, 3189, 3194]
private def is13 : List ℕ := [3198, 3210, 3213, 3224, 3225, 3234, 3236, 3240, 3245, 3260, 3264, 3273, 3275, 3276, 3281, 3284, 3285, 3288, 3290, 3299, 3303, 3309, 3318, 3326, 3329, 3330, 3336, 3339, 3344, 3345, 3350, 3351, 3354, 3359, 3366, 3368, 3380, 3381, 3389, 3390, 3395, 3396, 3401, 3411, 3413, 3414, 3416, 3420, 3428, 3431, 3434, 3435, 3441, 3449, 3453, 3455, 3458, 3473, 3474, 3479, 3480, 3483, 3485, 3488]
private def is14 : List ℕ := [3491, 3495, 3498, 3500, 3506, 3509, 3513, 3519, 3521, 3528, 3534, 3539, 3551, 3554, 3560, 3563, 3564, 3575, 3579, 3588, 3593, 3596, 3603, 3605, 3606, 3609, 3614, 3618, 3621, 3623, 3626, 3641, 3648, 3653, 3654, 3660, 3665, 3666, 3674, 3675, 3684, 3696, 3705, 3708, 3716, 3725, 3728, 3729, 3738, 3740, 3743, 3744, 3749, 3753, 3758, 3761, 3764, 3768, 3770, 3773, 3774, 3779, 3780, 3786]
private def is15 : List ℕ := [3788, 3791, 3794, 3795, 3801, 3803, 3810, 3819, 3821, 3824, 3834, 3836, 3840, 3843, 3845, 3849, 3851, 3858, 3861, 3863, 3870, 3876, 3878, 3879, 3894, 3896, 3908, 3911, 3914, 3920, 3926, 3933, 3936, 3938, 3939, 3941, 3950, 3953, 3959, 3963, 3966, 3968, 3974, 3975, 3981, 3996, 4004, 4005, 4008, 4019, 4026, 4029, 4034, 4040, 4043, 4044, 4046, 4050, 4055, 4058, 4061, 4073, 4080, 4083]
private def is16 : List ℕ := [4085, 4089, 4095, 4104, 4109, 4110, 4115, 4116, 4118, 4121, 4131, 4134, 4136, 4143, 4145, 4146, 4148, 4155, 4158, 4164, 4176, 4181, 4184, 4188, 4193, 4194, 4209, 4211, 4214, 4215, 4221, 4223, 4230, 4233, 4250, 4256, 4260, 4263, 4268, 4269, 4271, 4281, 4286, 4290, 4298, 4299, 4304, 4311, 4313, 4314, 4320, 4323, 4331, 4334, 4338, 4340, 4344, 4346, 4349, 4353, 4356, 4359, 4365, 4368]
private def is17 : List ℕ := [4370, 4373, 4376, 4380, 4389, 4391, 4401, 4403, 4409, 4410, 4415, 4418, 4419, 4424, 4430, 4431, 4433, 4443, 4446, 4461, 4464, 4466, 4470, 4475, 4481, 4484, 4485, 4499, 4500, 4503, 4505, 4506, 4514, 4520, 4521, 4524, 4529, 4533, 4545, 4551, 4554, 4563, 4566, 4568, 4575, 4578, 4580, 4586, 4590, 4593, 4599, 4601, 4604, 4610, 4613, 4619, 4620, 4628, 4638, 4640, 4641, 4646, 4655, 4659]
private def is18 : List ℕ := [4661, 4668, 4670, 4671, 4674, 4685, 4688, 4695, 4698, 4701, 4706, 4709, 4710, 4715, 4716, 4718, 4719, 4730, 4731, 4733, 4736, 4739, 4745, 4748, 4755, 4760, 4766, 4769, 4773, 4775, 4793, 4800, 4806, 4809, 4811, 4814, 4815, 4821, 4824, 4830, 4838, 4839, 4844, 4848, 4859, 4860, 4866, 4869, 4871, 4874, 4883, 4884, 4890, 4893, 4895, 4901, 4905, 4908, 4914, 4916, 4919, 4925, 4928, 4929]
private def is19 : List ℕ := [4935, 4941, 4943, 4950, 4953, 4961, 4964, 4965, 4970, 4974, 4983, 4986, 5003, 5004, 5018, 5019, 5030, 5033, 5034, 5039, 5045, 5046, 5049, 5051, 5055, 5066, 5069, 5070, 5075, 5079, 5081, 5084, 5088, 5090, 5096, 5105, 5111, 5121, 5123, 5126, 5129, 5133, 5135, 5136, 5144, 5150, 5151, 5156, 5160, 5165, 5166, 5168, 5171, 5178, 5184, 5195, 5199, 5213, 5214, 5216, 5226, 5228, 5229, 5231]
private def is20 : List ℕ := [5238, 5243, 5249, 5250, 5256, 5264, 5265, 5279, 5283, 5294, 5298, 5300, 5303, 5306, 5313, 5315, 5319, 5325, 5328, 5331, 5333, 5343, 5345, 5354, 5355, 5361, 5364, 5366, 5369, 5376, 5385, 5390, 5394, 5399, 5415, 5418, 5423, 5426, 5429, 5430, 5433, 5441, 5444, 5445, 5451, 5454, 5468, 5469, 5474, 5478, 5486, 5489, 5493, 5496, 5501, 5513, 5523, 5528, 5529, 5534, 5535, 5541, 5543, 5546]
private def is21 : List ℕ := [5556, 5558, 5559, 5565, 5574, 5579, 5580, 5585, 5586, 5588, 5598, 5606, 5619, 5621, 5625, 5628, 5630, 5636, 5639, 5643, 5649, 5655, 5658, 5660, 5664, 5675, 5676, 5684, 5691, 5696, 5699, 5705, 5711, 5718, 5721, 5723, 5733, 5735, 5741, 5744, 5745, 5748, 5751, 5759, 5763, 5774, 5775, 5789, 5793, 5796, 5798, 5808, 5810, 5816, 5828, 5838, 5840, 5844, 5849, 5850, 5858, 5859, 5865, 5871]
private def is22 : List ℕ := [5888, 5889, 5891, 5894, 5900, 5903, 5906, 5910, 5913, 5915, 5916, 5919, 5931, 5933, 5943, 5948, 5951, 5954, 5961, 5963, 5966, 5969, 5970, 5976, 5979, 5984, 5985, 5990, 5993, 6003, 6005, 6018, 6020, 6021, 6024, 6035, 6036, 6048, 6050, 6053, 6054, 6056, 6059, 6071, 6074, 6078, 6080, 6081, 6098, 6101, 6105, 6113, 6119, 6120, 6125, 6126, 6131, 6134, 6138, 6140, 6144, 6150, 6161, 6164]
private def is23 : List ℕ := [6171, 6173, 6186, 6188, 6189, 6195, 6200, 6204, 6206, 6210, 6216, 6218, 6225, 6228, 6236, 6239, 6243, 6245, 6248, 6251, 6255, 6258, 6263, 6269, 6270, 6273, 6276, 6284, 6288, 6291, 6294, 6300, 6305, 6306, 6309, 6318, 6320, 6323, 6326, 6329, 6335, 6344, 6348, 6351, 6356, 6360, 6369, 6371, 6378, 6381, 6390, 6395, 6399, 6404, 6410, 6411, 6414, 6420, 6426, 6444, 6446, 6449, 6453, 6455]
private def is24 : List ℕ := [6458, 6459, 6461, 6470, 6476, 6479, 6483, 6486, 6489, 6491, 6500, 6501, 6503, 6504, 6516, 6518, 6521, 6524, 6531, 6546, 6549, 6551, 6554, 6560, 6563, 6573, 6575, 6579, 6581, 6585, 6588, 6591, 6593, 6608, 6609, 6614, 6620, 6624, 6629, 6633, 6645, 6648, 6654, 6656, 6663, 6665, 6668, 6669, 6683, 6690, 6698, 6699, 6705, 6708, 6710, 6720, 6725, 6728, 6731, 6734, 6738, 6743, 6749, 6756]
private def is25 : List ℕ := [6761, 6768, 6776, 6783, 6788, 6795, 6798, 6806, 6809, 6813, 6816, 6824, 6834, 6839, 6840, 6843, 6845, 6846, 6848, 6854, 6855, 6860, 6861, 6864, 6875, 6878, 6879, 6881, 6890, 6894, 6899, 6903, 6914, 6915, 6920, 6929, 6936, 6938, 6939, 6941, 6950, 6951, 6953, 6956, 6960, 6965, 6966, 6981, 6983, 6998, 6999, 7004, 7005, 7014, 7016, 7025, 7028, 7035, 7040, 7041, 7043, 7053, 7071, 7074]
private def is26 : List ℕ := [7076, 7079, 7086, 7088, 7098, 7103, 7110, 7121, 7124, 7125, 7140, 7146, 7151, 7160, 7161, 7163, 7170, 7173, 7184, 7193, 7194, 7200, 7203, 7205, 7209, 7211, 7215, 7218, 7223, 7224, 7230, 7239, 7244, 7251, 7259, 7266, 7268, 7271, 7274, 7275, 7278, 7280, 7281, 7295, 7296, 7310, 7313, 7314, 7316, 7319, 7326, 7328, 7334, 7341, 7349, 7356, 7358, 7361, 7365, 7368, 7370, 7373, 7376, 7379]
private def is27 : List ℕ := [7383, 7385, 7389, 7391, 7398, 7406, 7410, 7413, 7415, 7421, 7425, 7433, 7434, 7439, 7443, 7445, 7448, 7461, 7464, 7469, 7473, 7475, 7478, 7484, 7491, 7506, 7508, 7515, 7526, 7530, 7536, 7538, 7541, 7545, 7550, 7553, 7560, 7565, 7568, 7569, 7574, 7580, 7586, 7593, 7596, 7599, 7608, 7613, 7616, 7620, 7629, 7631, 7634, 7635, 7638, 7643, 7644, 7649, 7653, 7656, 7659, 7664, 7665, 7674]
private def is28 : List ℕ := [7679, 7680, 7686, 7688, 7691, 7695, 7700, 7706, 7713, 7719, 7721, 7725, 7730, 7733, 7736, 7746, 7748, 7755, 7763, 7770, 7775, 7779, 7784, 7790, 7791, 7800, 7803, 7809, 7814, 7820, 7821, 7823, 7824, 7830, 7833, 7835, 7839, 7841, 7863, 7865, 7866, 7868, 7869, 7874, 7880, 7883, 7886, 7893, 7895, 7898, 7901, 7904, 7908, 7911, 7929, 7938, 7940, 7943, 7944, 7950, 7953, 7956, 7959, 7961]
private def is29 : List ℕ := [7968, 7979, 7985, 7986, 7995, 8000, 8003, 8016, 8028, 8030, 8031, 8033, 8034, 8036, 8043, 8045, 8048, 8051, 8055, 8063, 8069, 8070, 8091, 8093, 8094, 8096, 8108, 8111, 8114, 8115, 8124, 8126, 8133, 8136, 8150, 8159, 8166, 8169, 8174, 8180, 8181, 8184, 8190, 8205, 8208, 8210, 8213, 8216, 8223, 8225, 8226, 8238, 8240, 8243, 8246, 8259, 8264, 8273, 8276, 8280, 8283, 8286, 8301, 8303]
private def is30 : List ℕ := [8309, 8315, 8316, 8324, 8325, 8328, 8330, 8336, 8345, 8346, 8349, 8351, 8364, 8370, 8373, 8379, 8381, 8393, 8405, 8411, 8414, 8415, 8421, 8435, 8439, 8441, 8444, 8450, 8451, 8460, 8463, 8465, 8468, 8471, 8481, 8489, 8490, 8493, 8496, 8505, 8510, 8513, 8514, 8516, 8520, 8523, 8526, 8538, 8546, 8549, 8553, 8558, 8561, 8568, 8579, 8583, 8591, 8594, 8595, 8601, 8603, 8604, 8615, 8619]
private def is31 : List ℕ := [8628, 8645, 8646, 8649, 8658, 8660, 8663, 8666, 8670, 8675, 8679, 8688, 8691, 8693, 8694, 8696, 8700, 8708, 8709, 8715, 8721, 8724, 8733, 8735, 8738, 8741, 8744, 8745, 8748, 8754, 8759, 8769, 8775, 8784, 8786, 8789, 8790, 8798, 8799, 8804, 8811, 8813, 8828, 8829, 8834, 8840, 8841, 8853, 8856, 8864, 8868, 8873, 8874, 8880, 8891, 8894, 8895, 8903, 8913, 8918, 8919, 8925, 8931, 8940]
private def is32 : List ℕ := [8945, 8951, 8954, 8955, 8960, 8961, 8964, 8969, 8978, 8979, 8985, 8988, 8990, 8993, 8994, 9006, 9020, 9021, 9023, 9024, 9029, 9030, 9038, 9044, 9048, 9059, 9060, 9063, 9065, 9066, 9071, 9074, 9084, 9090, 9095, 9099, 9105, 9108, 9111, 9114, 9116, 9125, 9126, 9128, 9134, 9143, 9144, 9150, 9153, 9155, 9156, 9164, 9170, 9176, 9183, 9185, 9189, 9198, 9200, 9206, 9213, 9216, 9219, 9221]
private def is33 : List ℕ := [9225, 9228, 9230, 9240, 9246, 9251, 9258, 9260, 9261, 9269, 9270, 9276, 9291, 9293, 9296, 9308, 9318, 9330, 9335, 9339, 9345, 9350, 9356, 9359, 9365, 9371, 9374, 9378, 9386, 9393, 9396, 9398, 9401, 9419, 9429, 9434, 9449, 9455, 9456, 9458, 9459, 9473, 9479, 9486, 9489, 9500, 9504, 9506, 9515, 9518, 9525, 9534, 9536, 9539, 9540, 9543, 9560, 9569, 9570, 9578, 9581, 9590, 9591, 9603]
private def is34 : List ℕ := [9605, 9606, 9609, 9615, 9618, 9624, 9629, 9633, 9636, 9644, 9650, 9654, 9659, 9666, 9686, 9689, 9690, 9693, 9695, 9701, 9708, 9710, 9711, 9713, 9714, 9716, 9720, 9723, 9728, 9731, 9734, 9735, 9738, 9741, 9744, 9750, 9753, 9765, 9770, 9771, 9776, 9779, 9785, 9788, 9791, 9798, 9801, 9804, 9830, 9840, 9843, 9848, 9849, 9854, 9858, 9863, 9869, 9875, 9876, 9879, 9881, 9888, 9896, 9900]
private def is35 : List ℕ := [9906, 9909, 9920, 9921, 9926, 9930, 9933, 9944, 9945, 9956, 9959, 9963, 9968, 9974, 9980, 9981, 9986, 9989, 9995, 9996, 9998, 10005, 10010, 10011, 10014, 10023, 10025, 10031, 10035, 10044, 10050, 10053, 10056, 10058, 10061, 10064, 10071, 10073, 10074, 10080, 10086, 10088, 10091, 10100, 10109, 10115, 10116, 10124, 10130, 10134, 10143, 10148, 10161, 10163, 10166, 10170, 10173, 10176, 10178, 10179, 10184, 10194, 10196, 10199]
private def is36 : List ℕ := [10203, 10205, 10215, 10220, 10221, 10238, 10239, 10241, 10253, 10254, 10260, 10266, 10271, 10274, 10275, 10281, 10296, 10299, 10305, 10313, 10319, 10320, 10331, 10340, 10346, 10353, 10358, 10359, 10365, 10371, 10373, 10374, 10376, 10379, 10385, 10386, 10394, 10403, 10404, 10424, 10428, 10436, 10439, 10443, 10448, 10449, 10451, 10460, 10464, 10469, 10473, 10479, 10481, 10490, 10491, 10500, 10505, 10506, 10508, 10509, 10511, 10515, 10529, 10530]
private def is37 : List ℕ := [10533, 10544, 10550, 10553, 10560, 10569, 10571, 10574, 10578, 10581, 10584, 10589, 10593, 10595, 10596, 10605, 10610, 10613, 10623, 10634, 10638, 10641, 10656, 10658, 10659, 10661, 10670, 10673, 10688, 10689, 10691, 10695, 10698, 10700, 10703, 10709, 10716, 10733, 10740, 10743, 10745, 10746, 10749, 10751, 10758, 10760, 10761, 10764, 10778, 10779, 10781, 10784, 10788, 10793, 10794, 10799, 10800, 10805, 10806, 10808, 10823, 10824, 10830, 10836]
private def is38 : List ℕ := [10841, 10850, 10856, 10863, 10868, 10869, 10875, 10878, 10883, 10886, 10893, 10899, 10901, 10908, 10910, 10919, 10920, 10925, 10929, 10931, 10935, 10940, 10946, 10955, 10964, 10968, 10971, 10980, 10988, 10995, 10998, 11001, 11006, 11013, 11015, 11018, 11019, 11025, 11031, 11033, 11036, 11039, 11045, 11046, 11054, 11055, 11061, 11064, 11066, 11073, 11076, 11078, 11079, 11085, 11094, 11096, 11114, 11123, 11129, 11135, 11136, 11138, 11139, 11141]
private def is39 : List ℕ := [11145, 11151, 11153, 11171, 11174, 11183, 11184, 11190, 11195, 11198, 11204, 11216, 11220, 11223, 11226, 11234, 11240, 11241, 11250, 11255, 11265, 11270, 11271, 11274, 11283, 11285, 11286, 11306, 11309, 11310, 11318, 11319, 11321, 11325, 11334, 11339, 11345, 11348, 11349, 11354, 11358, 11360, 11363, 11369, 11370, 11375, 11384, 11388, 11391, 11393, 11403, 11405, 11408, 11426, 11429, 11430, 11435, 11438, 11450, 11453, 11460, 11468, 11471, 11480]
private def is40 : List ℕ := [11481, 11486, 11496, 11501, 11505, 11508, 11510, 11513, 11514, 11519, 11520, 11526, 11528, 11529, 11531, 11535, 11540, 11543, 11549, 11558, 11565, 11571, 11579, 11583, 11586, 11594, 11598, 11600, 11601, 11604, 11613, 11625, 11634, 11639, 11645, 11646, 11648, 11655, 11660, 11663, 11666, 11669, 11678, 11684, 11685, 11699, 11708, 11715, 11723, 11729, 11736, 11748, 11754, 11765, 11768, 11769, 11774, 11778, 11780, 11781, 11783, 11790, 11796, 11799]
private def is41 : List ℕ := [11801, 11804, 11811, 11813, 11814, 11816, 11831, 11834, 11835, 11838, 11843, 11844, 11859, 11870, 11871, 11873, 11876, 11880, 11883, 11886, 11894, 11900, 11906, 11909, 11913, 11915, 11916, 11928, 11934, 11936, 11939, 11943, 11946, 11949, 11954, 11955, 11958, 11964, 11978, 11985, 11988, 11990, 11996, 12000, 12003, 12009, 12011, 12014, 12021, 12024, 12030, 12035, 12038, 12041, 12045, 12048, 12051, 12053, 12054, 12056, 12060, 12066, 12068, 12075]
private def is42 : List ℕ := [12084, 12089, 12090, 12098, 12101, 12111, 12114, 12119, 12123, 12125, 12140, 12158, 12164, 12168, 12179, 12185, 12186, 12189, 12195, 12203, 12206, 12209, 12210, 12219, 12221, 12234, 12236, 12240, 12249, 12254, 12258, 12263, 12266, 12273, 12275, 12285, 12296, 12305, 12311, 12315, 12329, 12335, 12338, 12341, 12345, 12348, 12354, 12366, 12374, 12381, 12383, 12390, 12396, 12399, 12404, 12410, 12420, 12423, 12425, 12429, 12438, 12444, 12453, 12458]
private def is43 : List ℕ := [12459, 12461, 12471, 12476, 12483, 12485, 12488, 12489, 12494, 12506, 12515, 12516, 12518, 12528, 12536, 12543, 12548, 12555, 12558, 12560, 12563, 12573, 12576, 12581, 12584, 12585, 12591, 12594, 12609, 12614, 12618, 12621, 12623, 12626, 12630, 12650, 12651, 12653, 12654, 12660, 12669, 12671, 12674, 12678, 12683, 12686, 12695, 12704, 12705, 12711, 12719, 12723, 12726, 12728, 12731, 12734, 12735, 12761, 12768, 12770, 12780, 12788, 12789, 12791]
private def is44 : List ℕ := [12794, 12800, 12801, 12804, 12810, 12816, 12819, 12821, 12828, 12833, 12836, 12839, 12846, 12851, 12858, 12866, 12870, 12873, 12879, 12881, 12885, 12896, 12899, 12900, 12909, 12920, 12923, 12924, 12933, 12936, 12944, 12951, 12956, 12959, 12965, 12966, 12969, 12971, 12975, 12984, 12990, 12998, 12999, 13001, 13008, 13010, 13014, 13020, 13026, 13041, 13049, 13053, 13055, 13056, 13059, 13070, 13076, 13080, 13085, 13088, 13091, 13094, 13101, 13104]
private def is45 : List ℕ := [13113, 13118, 13124, 13125, 13130, 13131, 13133, 13146, 13148, 13154, 13158, 13160, 13169, 13173, 13178, 13185, 13193, 13196, 13199, 13203, 13208, 13211, 13215, 13218, 13224, 13229, 13239, 13244, 13248, 13250, 13256, 13269, 13278, 13280, 13286, 13295, 13298, 13313, 13316, 13320, 13323, 13334, 13340, 13341, 13343, 13346, 13349, 13350, 13355, 13356, 13358, 13361, 13364, 13365, 13368, 13379, 13388, 13391, 13400, 13406, 13410, 13416, 13419, 13424]
private def is46 : List ℕ := [13430, 13431, 13439, 13440, 13445, 13446, 13451, 13460, 13463, 13473, 13475, 13476, 13479, 13490, 13493, 13496, 13505, 13508, 13515, 13521, 13529, 13530, 13533, 13536, 13538, 13545, 13551, 13553, 13554, 13563, 13571, 13589, 13595, 13598, 13605, 13619, 13620, 13626, 13629, 13635, 13638, 13640, 13641, 13649, 13664, 13668, 13680, 13683, 13698, 13703, 13704, 13713, 13715, 13718, 13724, 13728, 13739, 13740, 13743, 13754, 13763, 13764, 13769, 13770]
private def is47 : List ℕ := [13775, 13790, 13791, 13805, 13808, 13815, 13823, 13826, 13836, 13844, 13845, 13848, 13850, 13866, 13868, 13869, 13871, 13874, 13875, 13881, 13883, 13886, 13889, 13895, 13896, 13899, 13901, 13904, 13908, 13911, 13913, 13923, 13925, 13941, 13946, 13950, 13958, 13959, 13970, 13971, 13973, 13976, 13980, 13983, 13991, 13998, 14000, 14009, 14013, 14015, 14025, 14028, 14034, 14040, 14043, 14048, 14049, 14054, 14055, 14061, 14075, 14081, 14090, 14091]
private def is48 : List ℕ := [14100, 14105, 14109, 14114, 14138, 14139, 14141, 14144, 14148, 14153, 14154, 14159, 14174, 14175, 14193, 14196, 14201, 14204, 14205, 14214, 14216, 14219, 14223, 14231, 14238, 14246, 14249, 14256, 14258, 14268, 14270, 14273, 14274, 14279, 14285, 14286, 14289, 14295, 14298, 14301, 14303, 14309, 14310, 14313, 14315, 14321, 14324, 14328, 14330, 14331, 14334, 14343, 14348, 14351, 14355, 14361, 14364, 14375, 14376, 14379, 14385, 14394, 14396, 14403]
private def is49 : List ℕ := [14406, 14408, 14418, 14421, 14429, 14433, 14435, 14439, 14450, 14454, 14460, 14463, 14466, 14474, 14480, 14489, 14504, 14508, 14510, 14511, 14513, 14516, 14529, 14531, 14538, 14550, 14561, 14564, 14565, 14568, 14573, 14576, 14583, 14586, 14589, 14595, 14600, 14603, 14604, 14610, 14615, 14621, 14625, 14634, 14643, 14648, 14651, 14655, 14663, 14666, 14669, 14673, 14681, 14691, 14693, 14694, 14699, 14700, 14705, 14711, 14714, 14718, 14721, 14726]
private def is50 : List ℕ := [14736, 14741, 14750, 14763, 14765, 14768, 14783, 14784, 14786, 14790, 14793, 14799, 14805, 14814, 14816, 14820, 14831, 14834, 14835, 14841, 14858, 14861, 14870, 14876, 14879, 14880, 14894, 14901, 14909, 14916, 14918, 14925, 14931, 14933, 14936, 14939, 14940, 14958, 14960, 14963, 14973, 14979, 14991, 14994, 15005, 15006, 15014, 15023, 15029, 15035, 15044, 15045, 15048, 15051, 15054, 15056, 15059, 15066, 15068, 15069, 15080, 15084, 15090, 15093]
private def is51 : List ℕ := [15098, 15101, 15105, 15111, 15120, 15126, 15129, 15134, 15135, 15146, 15153, 15156, 15159, 15161, 15170, 15173, 15183, 15194, 15195, 15201, 15213, 15215, 15224, 15233, 15234, 15245, 15246, 15248, 15254, 15258, 15264, 15269, 15276, 15278, 15279, 15288, 15296, 15315, 15318, 15321, 15324, 15330, 15335, 15338, 15344, 15348, 15351, 15353, 15356, 15363, 15378, 15381, 15386, 15390, 15401, 15404, 15408, 15414, 15419, 15420, 15425, 15426, 15429, 15434]
private def is52 : List ℕ := [15435, 15440, 15446, 15455, 15465, 15468, 15470, 15474, 15485, 15488, 15491, 15506, 15509, 15516, 15519, 15525, 15531, 15534, 15539, 15540, 15545, 15560, 15561, 15569, 15573, 15575, 15576, 15579, 15588, 15590, 15591, 15594, 15596, 15609, 15611, 15615, 15618, 15623, 15624, 15626, 15629, 15633, 15635, 15638, 15653, 15659, 15660, 15663, 15666, 15668, 15678, 15689, 15693, 15695, 15696, 15698, 15734, 15738, 15740, 15744, 15755, 15756, 15758, 15765]
private def is53 : List ℕ := [15770, 15771, 15773, 15783, 15786, 15791, 15800, 15803, 15813, 15821, 15824, 15828, 15831, 15833, 15843, 15849, 15860, 15861, 15863, 15864, 15870, 15875, 15884, 15885, 15896, 15899, 15908, 15923, 15924, 15929, 15936, 15941, 15945, 15953, 15978, 15981, 15986, 15990, 15995, 16001, 16004, 16013, 16014, 16025, 16028, 16029, 16031, 16034, 16038, 16041, 16044, 16049, 16058, 16059, 16070, 16071, 16079, 16086, 16091, 16094, 16095, 16101, 16106, 16116]
private def is54 : List ℕ := [16118, 16125, 16128, 16130, 16148, 16149, 16151, 16154, 16160, 16161, 16163, 16170, 16176, 16179, 16181, 16184, 16185, 16188, 16190, 16200, 16205, 16206, 16211, 16214, 16220, 16221, 16233, 16239, 16245, 16248, 16251, 16253, 16265, 16266, 16268, 16280, 16281, 16284, 16286, 16289, 16293, 16301, 16304, 16305, 16310, 16316, 16323, 16326, 16343, 16346, 16353, 16356, 16358, 16359, 16374, 16385, 16389, 16391, 16394, 16398, 16400, 16401, 16415, 16416]
private def is55 : List ℕ := [16419, 16421, 16434, 16443, 16454, 16455, 16458, 16466, 16469, 16470, 16478, 16484, 16485, 16491, 16493, 16496, 16499, 16506, 16511, 16514, 16518, 16524, 16526, 16535, 16536, 16541, 16545, 16553, 16556, 16559, 16574, 16575, 16580, 16589, 16590, 16595, 16599, 16601, 16605, 16611, 16623, 16643, 16644, 16650, 16655, 16658, 16664, 16665, 16671, 16673, 16674, 16676, 16679, 16688, 16695, 16701, 16704, 16706, 16713, 16728, 16730, 16734, 16739, 16743]
private def is56 : List ℕ := [16746, 16751, 16760, 16764, 16766, 16773, 16781, 16784, 16788, 16790, 16793, 16794, 16799, 16800, 16806, 16808, 16809, 16811, 16814, 16818, 16820, 16823, 16839, 16851, 16856, 16860, 16869, 16874, 16875, 16878, 16883, 16884, 16886, 16895, 16898, 16904, 16905, 16913, 16914, 16925, 16928, 16931, 16935, 16944, 16946, 16955, 16961, 16965, 16968, 16970, 16980, 16983, 16998, 17009, 17015, 17016, 17019, 17028, 17030, 17061, 17063, 17064, 17070, 17073]
private def is57 : List ℕ := [17078, 17079, 17085, 17091, 17105, 17106, 17108, 17115, 17126, 17129, 17130, 17133, 17136, 17141, 17148, 17150, 17151, 17156, 17159, 17163, 17168, 17175, 17180, 17183, 17184, 17190, 17201, 17210, 17214, 17219, 17228, 17234, 17235, 17241, 17243, 17249, 17250, 17255, 17256, 17259, 17268, 17271, 17274, 17291, 17294, 17295, 17301, 17303, 17306, 17315, 17324, 17325, 17333, 17336, 17339, 17343, 17346, 17351, 17360, 17364, 17369, 17373, 17378, 17379]
private def is58 : List ℕ := [17381, 17390, 17403, 17409, 17420, 17421, 17423, 17424, 17435, 17438, 17441, 17448, 17456, 17459, 17469, 17474, 17480, 17481, 17490, 17511, 17513, 17525, 17526, 17529, 17534, 17540, 17541, 17544, 17549, 17553, 17555, 17558, 17564, 17570, 17574, 17576, 17579, 17585, 17600, 17610, 17613, 17625, 17628, 17633, 17639, 17640, 17645, 17655, 17658, 17661, 17663, 17669, 17676, 17681, 17690, 17696, 17700, 17703, 17709, 17711, 17718, 17723, 17724, 17730]
private def is59 : List ℕ := [17745, 17753, 17754, 17760, 17763, 17765, 17766, 17768, 17771, 17784, 17786, 17795, 17796, 17798, 17801, 17808, 17835, 17838, 17864, 17865, 17873, 17876, 17879, 17885, 17898, 17900, 17901, 17904, 17915, 17918, 17919, 17925, 17931, 17934, 17939, 17948, 17949, 17955, 17961, 17966, 17975, 17981, 17984, 17988, 17991, 17996, 17999, 18003, 18005, 18006, 18008, 18018, 18030, 18033, 18036, 18041, 18048, 18053, 18054, 18065, 18068, 18075, 18080, 18093]
private def is60 : List ℕ := [18095, 18104, 18108, 18114, 18120, 18125, 18131, 18134, 18138, 18146, 18149, 18153, 18156, 18159, 18170, 18171, 18176, 18186, 18191, 18194, 18216, 18225, 18228, 18233, 18234, 18236, 18239, 18246, 18248, 18261, 18263, 18264, 18270, 18275, 18279, 18281, 18285, 18291, 18293, 18299, 18303, 18314, 18318, 18321, 18326, 18335, 18338, 18341, 18345, 18348, 18354, 18356, 18360, 18369, 18374, 18380, 18383, 18389, 18390, 18393, 18395, 18396, 18404, 18410]
private def is61 : List ℕ := [18416, 18423, 18428, 18435, 18438, 18443, 18449, 18450, 18456, 18459, 18461, 18464, 18465, 18471, 18473, 18486, 18489, 18498, 18501, 18506, 18509, 18510, 18519, 18524, 18528, 18530, 18543, 18548, 18558, 18561, 18569, 18579, 18585, 18590, 18594, 18599, 18600, 18608, 18611, 18621, 18626, 18636, 18638, 18653, 18654, 18656, 18660, 18668, 18669, 18678, 18680, 18681, 18684, 18689, 18698, 18704, 18711, 18720, 18723, 18731, 18741, 18744, 18746, 18750]
private def is62 : List ℕ := [18753, 18755, 18758, 18764, 18768, 18773, 18774, 18780, 18783, 18785, 18786, 18789, 18794, 18795, 18803, 18809, 18816, 18821, 18824, 18828, 18831, 18845, 18846, 18849, 18858, 18873, 18890, 18891, 18899, 18905, 18906, 18915, 18923, 18926, 18930, 18935, 18939, 18944, 18948, 18953, 18975, 18978, 18981, 18983, 18993, 18995, 18996, 18998, 19005, 19019, 19023, 19026, 19034, 19041, 19056, 19059, 19074, 19076, 19083, 19088, 19091, 19094, 19098, 19100]
private def is63 : List ℕ := [19109, 19115, 19118, 19119, 19130, 19136, 19140, 19143, 19149, 19151, 19158, 19160, 19163, 19164, 19166, 19175, 19185, 19188, 19196, 19215, 19223, 19224, 19226, 19229, 19230, 19250, 19271, 19278, 19280, 19283, 19284, 19296, 19301, 19304, 19305, 19314, 19319, 19325, 19326, 19334, 19335, 19338, 19346, 19349, 19353, 19355, 19356, 19361, 19364, 19368, 19373, 19374, 19383, 19391, 19395, 19401, 19410, 19416, 19419, 19425, 19430, 19433, 19436, 19445]
private def is64 : List ℕ := [19451, 19458, 19460, 19461, 19466, 19476, 19479, 19485, 19488, 19496, 19509, 19511, 19520, 19521, 19523, 19539, 19544, 19548, 19551, 19553, 19556, 19559, 19566, 19569, 19578, 19580, 19581, 19590, 19595, 19599, 19604, 19608, 19613, 19614, 19616, 19619, 19620, 19625, 19646, 19650, 19656, 19658, 19661, 19670, 19671, 19679, 19683, 19685, 19686, 19691, 19698, 19704, 19709, 19719, 19721, 19725, 19730, 19749, 19751, 19754, 19755, 19760, 19770, 19775]
private def is65 : List ℕ := [19781, 19784, 19790, 19803, 19809, 19811, 19815, 19829, 19833, 19835, 19839, 19851, 19854, 19859, 19863, 19866, 19874, 19880, 19884, 19889, 19895, 19899, 19910, 19913, 19914, 19919, 19920, 19923, 19928, 19931, 19934, 19938, 19941, 19943, 19950, 19964, 19968, 19976, 19985, 19989, 19991, 19994, 20004, 20006, 20015, 20018, 20019, 20031, 20043, 20046, 20049, 20055, 20061, 20063, 20064, 20075, 20076, 20081, 20084, 20088, 20094, 20096, 20106, 20115]
private def is66 : List ℕ := [20118, 20120, 20126, 20138, 20141, 20144, 20171, 20175, 20178, 20180, 20193, 20211, 20213, 20214, 20216, 20229, 20235, 20241, 20243, 20246, 20249, 20253, 20259, 20264, 20265, 20271, 20279, 20288, 20291, 20295, 20298, 20304, 20313, 20318, 20319, 20346, 20348, 20349, 20354, 20369, 20375, 20379, 20381, 20385, 20393, 20400, 20406, 20409, 20411, 20414, 20420, 20423, 20424, 20426, 20433, 20439, 20441, 20448, 20451, 20463, 20466, 20469, 20474, 20480]
private def is67 : List ℕ := [20486, 20496, 20505, 20508, 20511, 20519, 20523, 20525, 20528, 20538, 20540, 20556, 20558, 20565, 20570, 20571, 20574, 20580, 20588, 20589, 20591, 20594, 20600, 20601, 20606, 20610, 20613, 20615, 20616, 20621, 20628, 20631, 20634, 20640, 20649, 20666, 20670, 20675, 20678, 20690, 20693, 20694, 20699, 20705, 20706, 20721, 20726, 20733, 20739, 20745, 20753, 20756, 20759, 20760, 20769, 20771, 20774, 20789, 20796, 20798, 20801, 20804, 20805, 20808]
private def is68 : List ℕ := [20810, 20813, 20820, 20823, 20825, 20829, 20834, 20840, 20843, 20859, 20864, 20868, 20879, 20880, 20885, 20888, 20900, 20904, 20906, 20921, 20924, 20925, 20931, 20939, 20943, 20946, 20948, 20951, 20955, 20963, 20970, 20973, 20976, 20978, 20979, 20984, 20990, 20991, 20999, 21006, 21008, 21009, 21011, 21021, 21030, 21035, 21036, 21041, 21044, 21050, 21065, 21069, 21078, 21084, 21089, 21090, 21093, 21096, 21098, 21104, 21110, 21111, 21113, 21119]
private def is69 : List ℕ := [21128, 21140, 21141, 21146, 21149, 21153, 21161, 21165, 21168, 21174, 21179, 21186, 21189, 21195, 21198, 21201, 21203, 21204, 21216, 21218, 21221, 21225, 21228, 21230, 21231, 21233, 21236, 21243, 21245, 21249, 21254, 21266, 21278, 21284, 21285, 21288, 21294, 21305, 21320, 21321, 21324, 21333, 21338, 21341, 21344, 21348, 21350, 21351, 21354, 21359, 21363, 21368, 21371, 21375, 21383, 21386, 21393, 21396, 21398, 21410, 21414, 21419, 21420, 21426]
private def is70 : List ℕ := [21429, 21431, 21449, 21450, 21461, 21464, 21468, 21471, 21476, 21480, 21483, 21489, 21494, 21501, 21506, 21509, 21518, 21524, 21525, 21531, 21533, 21546, 21551, 21558, 21566, 21575, 21579, 21588, 21594, 21600, 21603, 21611, 21618, 21630, 21635, 21641, 21645, 21656, 21659, 21660, 21665, 21695, 21698, 21699, 21701, 21705, 21713, 21720, 21725, 21728, 21740, 21743, 21749, 21758, 21770, 21771, 21786, 21788, 21789, 21795, 21798, 21803, 21804, 21806]
private def is71 : List ℕ := [21813, 21816, 21824, 21825, 21830, 21834, 21845, 21855, 21858, 21860, 21876, 21879, 21888, 21890, 21891, 21893, 21894, 21896, 21900, 21926, 21933, 21944, 21945, 21956, 21966, 21971, 21975, 21980, 21981, 21984, 21986, 21993, 21995, 21998, 22008, 22010, 22013, 22014, 22020, 22026, 22029, 22035, 22043, 22044, 22050, 22055, 22059, 22061, 22064, 22065, 22079, 22085, 22089, 22094, 22100, 22101, 22103, 22110, 22124, 22128, 22131, 22133, 22134, 22136]
private def is72 : List ℕ := [22139, 22140, 22146, 22175, 22178, 22185, 22190, 22191, 22194, 22208, 22224, 22226, 22241, 22245, 22248, 22250, 22253, 22259, 22265, 22266, 22268, 22271, 22274, 22281, 22289, 22293, 22308, 22310, 22311, 22316, 22320, 22323, 22325, 22328, 22341, 22343, 22349, 22350, 22355, 22364, 22370, 22376, 22385, 22386, 22388, 22394, 22398, 22404, 22409, 22419, 22421, 22425, 22433, 22439, 22443, 22446, 22454, 22458, 22463, 22469, 22476, 22479, 22481, 22485]
private def is73 : List ℕ := [22491, 22493, 22503, 22506, 22526, 22530, 22538, 22541, 22559, 22560, 22563, 22565, 22568, 22569, 22580, 22589, 22590, 22595, 22598, 22616, 22623, 22629, 22631, 22640, 22644, 22646, 22653, 22658, 22659, 22664, 22668, 22670, 22671, 22680, 22688, 22694, 22701, 22706, 22713, 22716, 22719, 22740, 22745, 22748, 22751, 22761, 22766, 22770, 22776, 22778, 22784, 22793, 22794, 22799, 22806, 22815, 22820, 22829, 22833, 22836, 22838, 22845, 22848, 22853]
private def is74 : List ℕ := [22868, 22875, 22878, 22881, 22883, 22889, 22908, 22910, 22911, 22913, 22916, 22920, 22926, 22931, 22934, 22943, 22946, 22971, 22974, 22976, 22979, 22985, 22989, 22994, 23010, 23013, 23024, 23025, 23030, 23036, 23045, 23046, 23049, 23051, 23066, 23070, 23073, 23076, 23085, 23090, 23091, 23093, 23099, 23109, 23114, 23118, 23130, 23135, 23136, 23139, 23150, 23153, 23154, 23163, 23168, 23174, 23175, 23190, 23199, 23205, 23219, 23220, 23223, 23225]
private def is75 : List ℕ := [23228, 23235, 23238, 23244, 23249, 23253, 23255, 23261, 23274, 23279, 23283, 23286, 23294, 23295, 23300, 23309, 23316, 23319, 23321, 23324, 23331, 23339, 23340, 23343, 23345, 23351, 23361, 23363, 23373, 23375, 23378, 23384, 23385, 23403, 23405, 23408, 23409, 23414, 23415, 23426, 23430, 23433, 23438, 23444, 23450, 23459, 23466, 23478, 23496, 23498, 23508, 23520, 23525, 23528, 23529, 23543, 23546, 23555, 23559, 23561, 23564, 23568, 23571, 23573]
private def is76 : List ℕ := [23574, 23580, 23594, 23603, 23610, 23618, 23625, 23634, 23639, 23643, 23646, 23648, 23651, 23654, 23658, 23669, 23675, 23676, 23681, 23690, 23693, 23694, 23703, 23708, 23709, 23715, 23720, 23729, 23745, 23748, 23750, 23753, 23756, 23760, 23763, 23766, 23771, 23781, 23784, 23790, 23795, 23799, 23804, 23811, 23814, 23819, 23826, 23828, 23829, 23840, 23849, 23850, 23855, 23856, 23858, 23868, 23870, 23871, 23888, 23889, 23895, 23898, 23903, 23904]
private def is77 : List ℕ := [23909, 23918, 23921, 23928, 23934, 23940, 23951, 23955, 23958, 23966, 23969, 23973, 23975, 23981, 23984, 23988, 23990, 24008, 24011, 24014, 24024, 24036, 24039, 24045, 24054, 24059, 24060, 24065, 24078, 24081, 24089, 24093, 24096, 24098, 24110, 24119, 24123, 24129, 24135, 24140, 24149, 24155, 24156, 24168, 24170, 24176, 24185, 24191, 24198, 24203, 24204, 24206, 24218, 24224, 24231, 24236, 24239, 24240, 24243, 24245, 24248, 24261, 24263, 24266]
private def is78 : List ℕ := [24269, 24270, 24281, 24285, 24294, 24296, 24305, 24309, 24311, 24323, 24324, 24330, 24336, 24338, 24339, 24365, 24366, 24375, 24378, 24380, 24383, 24389, 24390, 24393, 24399, 24404, 24408, 24410, 24411, 24423, 24428, 24429, 24434, 24435, 24441, 24444, 24453, 24473, 24476, 24486, 24494, 24495, 24501, 24504, 24509, 24515, 24516, 24518, 24521, 24528, 24534, 24540, 24551, 24554, 24558, 24560, 24561, 24569, 24578, 24584, 24585, 24588, 24596, 24599]
private def is79 : List ℕ := [24600, 24603, 24605, 24611, 24626, 24630, 24638, 24639, 24648, 24653, 24665, 24666, 24669, 24681, 24683, 24684, 24695, 24696, 24704, 24705, 24708, 24714, 24716, 24725, 24729, 24731, 24738, 24740, 24749, 24761, 24764, 24765, 24768, 24773, 24774, 24779, 24798, 24801, 24806, 24813, 24816, 24819, 24831, 24833, 24834, 24840, 24848, 24855, 24863, 24869, 24870, 24873, 24878, 24891, 24893, 24894, 24900, 24903, 24905, 24911, 24915, 24921, 24926, 24935]
private def is80 : List ℕ := [24938, 24945, 24959, 24960, 24963, 24968, 24969, 24971, 24978, 24995, 24996, 24999, 25010, 25011, 25016, 25023, 25025, 25026, 25034, 25038, 25043, 25046, 25050, 25055, 25059, 25061, 25064, 25065, 25073, 25076, 25079, 25088, 25103, 25110, 25113, 25115, 25130, 25131, 25136, 25143, 25145, 25155, 25160, 25164, 25166, 25170, 25179, 25181, 25188, 25191, 25193, 25205, 25208, 25211, 25220, 25229, 25230, 25248, 25251, 25256, 25263, 25269, 25271, 25274]
private def is81 : List ℕ := [25275, 25290, 25293, 25295, 25296, 25299, 25313, 25323, 25325, 25335, 25341, 25353, 25361, 25370, 25376, 25383, 25386, 25388, 25394, 25410, 25416, 25419, 25424, 25428, 25433, 25436, 25445, 25446, 25454, 25461, 25464, 25475, 25478, 25484, 25485, 25494, 25496, 25500, 25515, 25521, 25523, 25529, 25530, 25535, 25554, 25565, 25566, 25568, 25575, 25578, 25584, 25596, 25598, 25599, 25601, 25608, 25614, 25619, 25620, 25628, 25631, 25641, 25643, 25653]
private def is82 : List ℕ := [25664, 25670, 25671, 25673, 25674, 25680, 25691, 25703, 25706, 25709, 25710, 25713, 25715, 25718, 25719, 25724, 25730, 25736, 25739, 25740, 25743, 25751, 25755, 25758, 25760, 25769, 25775, 25781, 25788, 25790, 25796, 25799, 25803, 25806, 25815, 25818, 25823, 25829, 25836, 25839, 25841, 25845, 25856, 25859, 25860, 25874, 25883, 25884, 25893, 25898, 25901, 25908, 25913, 25914, 25919, 25926, 25929, 25934, 25935, 25946, 25949, 25953, 25956, 25964]
private def is83 : List ℕ := [25970, 25974, 25985, 25986, 25988, 25995, 26004, 26010, 26013, 26025, 26028, 26033, 26034, 26040, 26051, 26060, 26063, 26073, 26076, 26081, 26088, 26090, 26091, 26094, 26100, 26111, 26118, 26124, 26126, 26129, 26133, 26144, 26145, 26150, 26156, 26160, 26180, 26181, 26184, 26189, 26193, 26195, 26216, 26226, 26228, 26244, 26250, 26255, 26258, 26264, 26270, 26271, 26276, 26280, 26283, 26285, 26289, 26291, 26304, 26313, 26315, 26319, 26333, 26336]
private def is84 : List ℕ := [26345, 26348, 26354, 26355, 26360, 26363, 26366, 26373, 26378, 26384, 26391, 26403, 26406, 26408, 26418, 26429, 26430, 26439, 26441, 26444, 26450, 26451, 26459, 26468, 26475, 26478, 26481, 26483, 26486, 26490, 26499, 26501, 26508, 26523, 26525, 26534, 26538, 26543, 26544, 26546, 26550, 26556, 26558, 26564, 26573, 26574, 26580, 26585, 26586, 26594, 26598, 26600, 26615, 26616, 26619, 26633, 26634, 26639, 26640, 26649, 26654, 26661, 26663, 26676]
private def is85 : List ℕ := [26679, 26688, 26690, 26700, 26703, 26705, 26709, 26718, 26720, 26726, 26739, 26751, 26753, 26763, 26774, 26775, 26784, 26795, 26796, 26798, 26804, 26805, 26808, 26811, 26814, 26816, 26819, 26826, 26828, 26840, 26846, 26849, 26858, 26859, 26865, 26879, 26886, 26888, 26891, 26895, 26906, 26909, 26915, 26924, 26928, 26930, 26940, 26943, 26945, 26948, 26949, 26958, 26961, 26963, 26969, 26975, 26979, 26993, 26996, 27000, 27005, 27006, 27018, 27024]
private def is86 : List ℕ := [27029, 27041, 27045, 27050, 27060, 27066, 27069, 27075, 27081, 27083, 27090, 27096, 27108, 27125, 27134, 27138, 27143, 27146, 27155, 27159, 27161, 27165, 27173, 27180, 27183, 27185, 27188, 27200, 27201, 27204, 27206, 27209, 27210, 27218, 27221, 27224, 27234, 27246, 27248, 27249, 27251, 27258, 27260, 27269, 27270, 27273, 27279, 27281, 27288, 27290, 27291, 27300, 27308, 27311, 27314, 27315, 27323, 27333, 27336, 27339, 27354, 27356, 27360, 27363]
private def is87 : List ℕ := [27375, 27383, 27386, 27389, 27393, 27399, 27414, 27416, 27425, 27434, 27438, 27440, 27453, 27458, 27459, 27470, 27474, 27479, 27486, 27489, 27491, 27500, 27504, 27510, 27524, 27525, 27528, 27530, 27536, 27539, 27551, 27554, 27558, 27563, 27573, 27581, 27585, 27600, 27603, 27606, 27608, 27609, 27614, 27621, 27624, 27629, 27645, 27656, 27665, 27666, 27668, 27669, 27671, 27675, 27686, 27690, 27699, 27705, 27719, 27720, 27728, 27734, 27743, 27750]
private def is88 : List ℕ := [27755, 27764, 27770, 27773, 27789, 27794, 27801, 27804, 27809, 27810, 27815, 27816, 27819, 27830, 27831, 27833, 27836, 27840, 27845, 27848, 27855, 27858, 27860, 27866, 27881, 27893, 27896, 27899, 27903, 27906, 27908, 27909, 27911, 27914, 27918, 27921, 27924, 27935, 27944, 27948, 27950, 27951, 27960, 27963, 27965, 27966, 27974, 27983, 27993, 27998, 28001, 28004, 28019, 28020, 28026, 28040, 28043, 28046, 28049, 28050, 28056, 28061, 28065, 28074]
private def is89 : List ℕ := [28083, 28085, 28089, 28098, 28103, 28104, 28118, 28119, 28124, 28131, 28133, 28134, 28149, 28155, 28166, 28179, 28184, 28188, 28191, 28196, 28200, 28208, 28215, 28218, 28221, 28226, 28233, 28236, 28238, 28239, 28244, 28250, 28251, 28254, 28259, 28263, 28265, 28266, 28271, 28284, 28295, 28298, 28299, 28305, 28314, 28316, 28329, 28331, 28335, 28340, 28343, 28350, 28355, 28356, 28365, 28368, 28373, 28383, 28386, 28389, 28391, 28403, 28404, 28406]
private def is90 : List ℕ := [28410, 28413, 28421, 28428, 28436, 28445, 28446, 28448, 28454, 28455, 28460, 28461, 28464, 28470, 28475, 28478, 28481, 28491, 28494, 28496, 28499, 28518, 28520, 28523, 28529, 28536, 28538, 28544, 28548, 28553, 28559, 28565, 28569, 28571, 28574, 28581, 28586, 28589, 28595, 28596, 28601, 28610, 28611, 28620, 28625, 28629, 28634, 28635, 28641, 28643, 28650, 28664, 28665, 28673, 28674, 28683, 28686, 28691, 28694, 28698, 28706, 28713, 28728, 28733]
private def is91 : List ℕ := [28743, 28746, 28751, 28763, 28764, 28778, 28779, 28785, 28793, 28796, 28800, 28818, 28820, 28824, 28826, 28833, 28839, 28844, 28848, 28854, 28856, 28859, 28863, 28865, 28868, 28875, 28886, 28890, 28893, 28895, 28896, 28901, 28904, 28914, 28919, 28923, 28926, 28929, 28940, 28949, 28950, 28958, 28961, 28971, 28973, 28986, 28988, 28995, 29006, 29013, 29015, 29021, 29024, 29028, 29030, 29033, 29036, 29049, 29054, 29055, 29064, 29073, 29075, 29076]
private def is92 : List ℕ := [29084, 29085, 29094, 29096, 29099, 29103, 29105, 29108, 29114, 29115, 29118, 29121, 29135, 29154, 29156, 29160, 29168, 29181, 29183, 29184, 29189, 29195, 29196, 29201, 29205, 29208, 29213, 29219, 29220, 29225, 29226, 29238, 29240, 29255, 29268, 29271, 29274, 29283, 29286, 29289, 29300, 29301, 29306, 29315, 29328, 29330, 29339, 29343, 29346, 29349, 29355, 29363, 29366, 29370, 29378, 29381, 29385, 29393, 29394, 29415, 29444, 29448, 29450, 29453]
private def is93 : List ℕ := [29454, 29456, 29460, 29468, 29471, 29481, 29483, 29489, 29495, 29498, 29504, 29505, 29510, 29511, 29514, 29525, 29526, 29531, 29534, 29538, 29541, 29546, 29553, 29556, 29559, 29561, 29570, 29574, 29579, 29583, 29591, 29598, 29603, 29604, 29609, 29610, 29616, 29619, 29621, 29631, 29636, 29640, 29666, 29670, 29675, 29678, 29679, 29684, 29688, 29693, 29696, 29699, 29703, 29708, 29709, 29720, 29721, 29723, 29726, 29733, 29735, 29736, 29748, 29754]
private def is94 : List ℕ := [29756, 29769, 29778, 29780, 29783, 29790, 29805, 29808, 29810, 29813, 29814, 29825, 29829, 29831, 29834, 29835, 29846, 29849, 29853, 29861, 29864, 29871, 29873, 29876, 29885, 29889, 29895, 29898, 29904, 29916, 29931, 29939, 29943, 29960, 29964, 29975, 29978, 29985, 29990, 29999, 30006, 30008, 30014, 30018, 30020, 30038, 30041, 30044, 30045, 30050, 30051, 30053, 30063, 30066, 30069, 30074, 30080, 30083, 30084, 30104, 30108, 30111, 30125, 30128]
private def is95 : List ℕ := [30129, 30135, 30144, 30146, 30158, 30165, 30168, 30171, 30176, 30186, 30191, 30198, 30206, 30213, 30221, 30224, 30228, 30246, 30248, 30254, 30260, 30263, 30269, 30294, 30300, 30303, 30305, 30308, 30311, 30315, 30318, 30323, 30324, 30329, 30330, 30339, 30344, 30351, 30359, 30363, 30366, 30368, 30378, 30380, 30381, 30386, 30389, 30396, 30405, 30410, 30429, 30434, 30443, 30444, 30449, 30450, 30456, 30458, 30459, 30461, 30468, 30471, 30476, 30480]
private def is96 : List ℕ := [30500, 30503, 30513, 30515, 30521, 30525, 30528, 30545, 30549, 30560, 30564, 30570, 30575, 30576, 30584, 30605, 30611, 30615, 30626, 30630, 30641, 30645, 30648, 30665, 30666, 30669, 30671, 30678, 30681, 30689, 30690, 30701, 30704, 30708, 30720, 30731, 30734, 30735, 30741, 30743, 30746, 30753, 30755, 30759, 30771, 30773, 30776, 30779, 30780, 30791, 30801, 30804, 30806, 30813, 30815, 30818, 30821, 30825, 30828, 30833, 30836, 30840, 30843, 30851]
private def is97 : List ℕ := [30858, 30861, 30864, 30875]

private def primeChunks : List (ℕ × ℕ × ℕ × List ℕ) := [
  (1, 1, 157, is0),
  (65, 157, 364, is1),
  (129, 364, 586, is2),
  (193, 586, 811, is3),
  (257, 811, 1066, is4),
  (321, 1066, 1330, is5),
  (385, 1330, 1585, is6),
  (449, 1585, 1837, is7),
  (513, 1837, 2109, is8),
  (577, 2109, 2380, is9),
  (641, 2380, 2662, is10),
  (705, 2662, 2926, is11),
  (769, 2926, 3195, is12),
  (833, 3195, 3489, is13),
  (897, 3489, 3787, is14),
  (961, 3787, 4084, is15),
  (1025, 4084, 4369, is16),
  (1089, 4369, 4660, is17),
  (1153, 4660, 4930, is18),
  (1217, 4930, 5232, is19),
  (1281, 5232, 5547, is20),
  (1345, 5547, 5872, is21),
  (1409, 5872, 6165, is22),
  (1473, 6165, 6456, is23),
  (1537, 6456, 6757, is24),
  (1601, 6757, 7075, is25),
  (1665, 7075, 7380, is26),
  (1729, 7380, 7675, is27),
  (1793, 7675, 7962, is28),
  (1857, 7962, 8304, is29),
  (1921, 8304, 8620, is30),
  (1985, 8620, 8941, is31),
  (2049, 8941, 9222, is32),
  (2113, 9222, 9604, is33),
  (2177, 9604, 9901, is34),
  (2241, 9901, 10200, is35),
  (2305, 10200, 10531, is36),
  (2369, 10531, 10837, is37),
  (2433, 10837, 11142, is38),
  (2497, 11142, 11481, is39),
  (2561, 11481, 11800, is40),
  (2625, 11800, 12076, is41),
  (2689, 12076, 12459, is42),
  (2753, 12459, 12792, is43),
  (2817, 12792, 13105, is44),
  (2881, 13105, 13425, is45),
  (2945, 13425, 13771, is46),
  (3009, 13771, 14092, is47),
  (3073, 14092, 14404, is48),
  (3137, 14404, 14727, is49),
  (3201, 14727, 15094, is50),
  (3265, 15094, 15435, is51),
  (3329, 15435, 15766, is52),
  (3393, 15766, 16117, is53),
  (3457, 16117, 16417, is54),
  (3521, 16417, 16744, is55),
  (3585, 16744, 17074, is56),
  (3649, 17074, 17380, is57),
  (3713, 17380, 17731, is58),
  (3777, 17731, 18094, is59),
  (3841, 18094, 18411, is60),
  (3905, 18411, 18751, is61),
  (3969, 18751, 19101, is62),
  (4033, 19101, 19446, is63),
  (4097, 19446, 19776, is64),
  (4161, 19776, 20116, is65),
  (4225, 20116, 20481, is66),
  (4289, 20481, 20809, is67),
  (4353, 20809, 21120, is68),
  (4417, 21120, 21427, is69),
  (4481, 21427, 21807, is70),
  (4545, 21807, 22137, is71),
  (4609, 22137, 22486, is72),
  (4673, 22486, 22854, is73),
  (4737, 22854, 23226, is74),
  (4801, 23226, 23574, is75),
  (4865, 23574, 23905, is76),
  (4929, 23905, 24267, is77),
  (4993, 24267, 24600, is78),
  (5057, 24600, 24936, is79),
  (5121, 24936, 25275, is80),
  (5185, 25275, 25654, is81),
  (5249, 25654, 25965, is82),
  (5313, 25965, 26337, is83),
  (5377, 26337, 26677, is84),
  (5441, 26677, 27025, is85),
  (5505, 27025, 27364, is86),
  (5569, 27364, 27751, is87),
  (5633, 27751, 28075, is88),
  (5697, 28075, 28407, is89),
  (5761, 28407, 28734, is90),
  (5825, 28734, 29077, is91),
  (5889, 29077, 29454, is92),
  (5953, 29454, 29755, is93),
  (6017, 29755, 30129, is94),
  (6081, 30129, 30481, is95),
  (6145, 30481, 30852, is96),
  (6209, 30852, 30876, is97)
]

set_option maxRecDepth 6000 in
private lemma primeChunks_ok : checkChunksSeq 1 1 primeChunks = true := by decide +kernel

private lemma count_prime_gap {u v : ℕ} (huv : u ≤ v)
    (hnp : ∀ m, u ≤ m → m < v → ¬ m.Prime) :
    Nat.count Nat.Prime v = Nat.count Nat.Prime u := by
  induction v with
  | zero =>
    have : u = 0 := by omega
    subst this; rfl
  | succ v ih =>
    rcases Nat.eq_or_lt_of_le huv with rfl | hlt
    · rfl
    · rw [Nat.count_succ, if_neg (hnp v (by omega) (by omega))]
      exact ih (by omega) (fun m h1 h2 => hnp m h1 (by omega))

private lemma not_prime_even {m : ℕ} (hge : 4 ≤ m) (he : m % 2 = 0) : ¬ m.Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero he) with h1 | h2 <;> omega

private lemma chunk_spec {lo hi j : ℕ} {is : List ℕ}
    (hle : lo ≤ hi) (hlo1 : 1 ≤ lo) (_hhiL : hi ≤ L)
    (hs : strictIn lo hi is = true)
    (hiff : ∀ i, lo ≤ i → i < hi → ((2 * i + 1).Prime ↔ i ∈ is))
    (hcnt : Nat.count Nat.Prime (2 * lo + 1) = j) :
    (∀ t (ht : t < is.length), Nat.nth Nat.Prime (j + t) = 2 * is[t] + 1) ∧
    Nat.count Nat.Prime (2 * hi + 1) = j + is.length := by
  induction is generalizing lo j with
  | nil =>
    refine ⟨by intro t ht; simp at ht, ?_⟩
    simp only [List.length_nil, add_zero]
    rw [count_prime_gap (by omega : 2 * lo + 1 ≤ 2 * hi + 1)]
    · exact hcnt
    · intro m hm1 hm2
      by_cases he : m % 2 = 0
      · exact not_prime_even (by omega) he
      · have hmem := (hiff (m / 2) (by omega) (by omega)).mp
        intro hp
        have hm_eq : 2 * (m / 2) + 1 = m := by omega
        rw [hm_eq] at hmem
        exact List.not_mem_nil (hmem hp)
  | cons i rest ih =>
    simp only [strictIn, Bool.and_eq_true, decide_eq_true_eq] at hs
    rcases hs with ⟨⟨hloi, hihi⟩, hrest⟩
    have hgap : Nat.count Nat.Prime (2 * i + 1) = j := by
      rw [count_prime_gap (by omega : 2 * lo + 1 ≤ 2 * i + 1)]
      · exact hcnt
      · intro m hm1 hm2
        by_cases he : m % 2 = 0
        · exact not_prime_even (by omega) he
        · intro hp
          have hm_eq : 2 * (m / 2) + 1 = m := by omega
          have hmem_fn := (hiff (m / 2) (by omega) (by omega)).mp
          rw [hm_eq] at hmem_fn
          have hmem := hmem_fn hp
          rcases List.mem_cons.mp hmem with h_eq | h_r
          · omega
          · have := strictIn_lb hrest (m / 2) h_r
            omega
    have hip : (2 * i + 1).Prime := (hiff i hloi hihi).mpr (by simp)
    have hnth0 : Nat.nth Nat.Prime j = 2 * i + 1 := by
      rw [← hgap]
      exact Nat.nth_count hip
    have hcnt_next : Nat.count Nat.Prime (2 * (i + 1) + 1) = j + 1 := by
      have e1 : 2 * (i + 1) + 1 = (2 * i + 1) + 2 := by omega
      rw [e1, Nat.count_succ, if_neg (not_prime_even (by omega) (by omega)),
          Nat.count_succ, if_pos hip, hgap]
    have hiff_rest : ∀ x, i + 1 ≤ x → x < hi → ((2 * x + 1).Prime ↔ x ∈ rest) := by
      intro x hx1 hx2
      have h := hiff x (by omega) hx2
      simp only [List.mem_cons] at h
      constructor
      · intro hp
        rcases h.mp hp with h_eq | h_r
        · omega
        · exact h_r
      · intro hr; exact h.mpr (Or.inr hr)
    rcases ih (by omega) (by omega) hrest hiff_rest hcnt_next with ⟨hrest_nth, hrest_cnt⟩
    refine ⟨?_, by simp only [List.length_cons]; omega⟩
    intro t ht
    cases t with
    | zero => simpa using hnth0
    | succ t =>
      have ht' : t < rest.length := by simp at ht; omega
      have h := hrest_nth t ht'
      simpa [show j + (t + 1) = (j + 1) + t by omega] using h

private lemma checkChunk_iff {j0 lo hi : ℕ} {is : List ℕ}
    (hlo1 : 1 ≤ lo) (hhiL : hi ≤ L)
    (hc : checkChunk (j0, lo, hi, is) = true) :
    lo ≤ hi ∧ strictIn lo hi is = true ∧
      ∀ i, lo ≤ i → i < hi → ((2 * i + 1).Prime ↔ i ∈ is) := by
  simp only [checkChunk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  rcases hc with ⟨⟨hle, hs⟩, hmask⟩
  refine ⟨hle, hs, fun i hi1 hi2 => ?_⟩
  have ht := congrArg (fun x => x.testBit (i - lo)) hmask
  rw [testBit_sumPow2Sub le_rfl hs (i - lo), show lo + (i - lo) = i by omega] at ht
  rw [Nat.testBit_land, Nat.testBit_shiftRight, show lo + (i - lo) = i by omega,
      Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one,
      decide_eq_true (by omega : i - lo < hi - lo), Bool.and_true] at ht
  rw [M_prime_iff (by omega) (by omega), ← ht]
  simp

private def covBits (n lim : ℕ) : ℕ → List ℕ → ℕ → ℕ
  | _, [], mask => mask
  | j, i :: rest, mask =>
    let mask' := if j < lim then mask ||| (1 <<< (((j + 1) * (2 * i + 1)) % n)) else mask
    covBits n lim (j + 1) rest mask'

private lemma covBits_sound {n lim j0 : ℕ} {is : List ℕ} {mask r : ℕ}
    (hvalid : ∀ t (ht : t < is.length), Nat.nth Nat.Prime (j0 + t) = 2 * is[t] + 1)
    (hbit : (covBits n lim j0 is mask).testBit r = true) :
    mask.testBit r = true ∨
      ∃ k, 1 ≤ k ∧ k ≤ lim ∧ (k * Nat.nth Nat.Prime (k - 1)) % n = r := by
  induction is generalizing j0 mask with
  | nil => exact Or.inl hbit
  | cons i rest ih =>
    unfold covBits at hbit
    have hrest : ∀ t (ht : t < rest.length), Nat.nth Nat.Prime ((j0 + 1) + t) = 2 * rest[t] + 1 := by
      intro t ht
      have h := hvalid (t + 1) (by simp; omega)
      simpa [show j0 + (t + 1) = (j0 + 1) + t by omega] using h
    rcases ih hrest hbit with hm | hex
    · split_ifs at hm with hj
      · rw [Nat.testBit_lor, Bool.or_eq_true] at hm
        rcases hm with h0 | h1
        · exact Or.inl h0
        · right
          rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at h1
          have h0 := hvalid 0 (by simp)
          simp only [add_zero, List.getElem_cons_zero] at h0
          refine ⟨j0 + 1, by omega, by omega, ?_⟩
          simp only [Nat.add_sub_cancel, h0]
          exact h1
      · exact Or.inl hm
    · exact Or.inr hex

private def covChunks (n lim target mask : ℕ) : List (ℕ × ℕ × ℕ × List ℕ) → ℕ
  | [] => mask
  | (j0, _, _, is) :: rest =>
    if mask == target || lim ≤ j0 then mask
    else covChunks n lim target (covBits n lim j0 is mask) rest

private lemma covChunks_sound {n lim target mask j lo r : ℕ}
    {cs : List (ℕ × ℕ × ℕ × List ℕ)}
    (hlo1 : 1 ≤ lo)
    (hok : checkChunksSeq j lo cs = true)
    (hcnt : Nat.count Nat.Prime (2 * lo + 1) = j)
    (hbit : (covChunks n lim target mask cs).testBit r = true) :
    mask.testBit r = true ∨
      ∃ k, 1 ≤ k ∧ k ≤ lim ∧ (k * Nat.nth Nat.Prime (k - 1)) % n = r := by
  induction cs generalizing j lo mask with
  | nil => exact Or.inl hbit
  | cons c rest ih =>
    rcases c with ⟨j0, lo', hi, is⟩
    simp only [checkChunksSeq, Bool.and_eq_true, beq_iff_eq] at hok
    rcases hok with ⟨⟨⟨hj, hlo⟩, hc⟩, hrest⟩
    subst hj; subst hlo
    have hhiL : hi ≤ L := by
      have aux : ∀ j' l' cs', checkChunksSeq j' l' cs' = true → l' ≤ L := by
        intro j' l' cs'
        induction cs' generalizing j' l' with
        | nil => simp [checkChunksSeq]; omega
        | cons d ds ihd =>
          rcases d with ⟨j1, l1, h1, xs⟩
          simp only [checkChunksSeq, Bool.and_eq_true, beq_iff_eq]
          intro ⟨⟨⟨_, hl1⟩, hc1⟩, hds⟩
          subst hl1
          simp only [checkChunk, Bool.and_eq_true, decide_eq_true_eq] at hc1
          have := ihd (j' + xs.length) h1 hds
          omega
      exact aux (j + is.length) hi rest hrest
    rcases checkChunk_iff hlo1 hhiL hc with ⟨hle, hs, hiff⟩
    rcases chunk_spec hle hlo1 hhiL hs hiff hcnt with ⟨hnth, hcnt_hi⟩
    unfold covChunks at hbit
    split_ifs at hbit
    · exact Or.inl hbit
    · rcases ih (by omega) hrest hcnt_hi hbit with hmid | hex
      · exact covBits_sound hnth hmid
      · exact Or.inr hex

private def checkN (n : ℕ) : Bool :=
  let lim := 6213
  let target := (1 <<< n) - 1
  covChunks n lim target (1 <<< (2 % n)) primeChunks == target

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
private lemma checked301 : allRange checkN 4 301 10 = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
private lemma checked311 : allRange checkN 4 311 10 = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
private lemma checked321 : allRange checkN 4 321 10 = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
private lemma checked331 : allRange checkN 4 331 10 = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
private lemma checked341 : allRange checkN 4 341 10 = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
private lemma checked351 : allRange checkN 4 351 10 = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
private lemma checked361 : allRange checkN 4 361 10 = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
private lemma checked371 : allRange checkN 4 371 10 = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
private lemma checked381 : allRange checkN 4 381 10 = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
private lemma checked391 : allRange checkN 4 391 10 = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
private lemma checked401 : allRange checkN 4 401 10 = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
private lemma checked411 : allRange checkN 4 411 10 = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
private lemma checked421 : allRange checkN 4 421 10 = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
private lemma checked431 : allRange checkN 4 431 10 = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
private lemma checked441 : allRange checkN 4 441 10 = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
private lemma checked451 : allRange checkN 4 451 10 = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
private lemma checked461 : allRange checkN 4 461 10 = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
private lemma checked471 : allRange checkN 4 471 10 = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
private lemma checked481 : allRange checkN 4 481 10 = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
private lemma checked491 : allRange checkN 4 491 10 = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
private lemma checked501 : allRange checkN 4 501 10 = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
private lemma checked511 : allRange checkN 4 511 10 = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
private lemma checked521 : allRange checkN 4 521 10 = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
private lemma checked531 : allRange checkN 4 531 10 = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
private lemma checked541 : allRange checkN 4 541 10 = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
private lemma checked551 : allRange checkN 4 551 10 = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
private lemma checked561 : allRange checkN 4 561 10 = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
private lemma checked571 : allRange checkN 4 571 10 = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
private lemma checked581 : allRange checkN 4 581 10 = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
private lemma checked591 : allRange checkN 4 591 10 = true := by decide +kernel

set_option maxHeartbeats 1500000 in
private lemma checkN_all {n : ℕ} (hn1 : 300 < n) (hn600 : n ≤ 600) : checkN n = true := by
  by_cases h301 : n < 311
  · exact allRange_spec checkN 4 301 10 (by decide) checked301 n (by omega) (by omega)
  by_cases h311 : n < 321
  · exact allRange_spec checkN 4 311 10 (by decide) checked311 n (by omega) (by omega)
  by_cases h321 : n < 331
  · exact allRange_spec checkN 4 321 10 (by decide) checked321 n (by omega) (by omega)
  by_cases h331 : n < 341
  · exact allRange_spec checkN 4 331 10 (by decide) checked331 n (by omega) (by omega)
  by_cases h341 : n < 351
  · exact allRange_spec checkN 4 341 10 (by decide) checked341 n (by omega) (by omega)
  by_cases h351 : n < 361
  · exact allRange_spec checkN 4 351 10 (by decide) checked351 n (by omega) (by omega)
  by_cases h361 : n < 371
  · exact allRange_spec checkN 4 361 10 (by decide) checked361 n (by omega) (by omega)
  by_cases h371 : n < 381
  · exact allRange_spec checkN 4 371 10 (by decide) checked371 n (by omega) (by omega)
  by_cases h381 : n < 391
  · exact allRange_spec checkN 4 381 10 (by decide) checked381 n (by omega) (by omega)
  by_cases h391 : n < 401
  · exact allRange_spec checkN 4 391 10 (by decide) checked391 n (by omega) (by omega)
  by_cases h401 : n < 411
  · exact allRange_spec checkN 4 401 10 (by decide) checked401 n (by omega) (by omega)
  by_cases h411 : n < 421
  · exact allRange_spec checkN 4 411 10 (by decide) checked411 n (by omega) (by omega)
  by_cases h421 : n < 431
  · exact allRange_spec checkN 4 421 10 (by decide) checked421 n (by omega) (by omega)
  by_cases h431 : n < 441
  · exact allRange_spec checkN 4 431 10 (by decide) checked431 n (by omega) (by omega)
  by_cases h441 : n < 451
  · exact allRange_spec checkN 4 441 10 (by decide) checked441 n (by omega) (by omega)
  by_cases h451 : n < 461
  · exact allRange_spec checkN 4 451 10 (by decide) checked451 n (by omega) (by omega)
  by_cases h461 : n < 471
  · exact allRange_spec checkN 4 461 10 (by decide) checked461 n (by omega) (by omega)
  by_cases h471 : n < 481
  · exact allRange_spec checkN 4 471 10 (by decide) checked471 n (by omega) (by omega)
  by_cases h481 : n < 491
  · exact allRange_spec checkN 4 481 10 (by decide) checked481 n (by omega) (by omega)
  by_cases h491 : n < 501
  · exact allRange_spec checkN 4 491 10 (by decide) checked491 n (by omega) (by omega)
  by_cases h501 : n < 511
  · exact allRange_spec checkN 4 501 10 (by decide) checked501 n (by omega) (by omega)
  by_cases h511 : n < 521
  · exact allRange_spec checkN 4 511 10 (by decide) checked511 n (by omega) (by omega)
  by_cases h521 : n < 531
  · exact allRange_spec checkN 4 521 10 (by decide) checked521 n (by omega) (by omega)
  by_cases h531 : n < 541
  · exact allRange_spec checkN 4 531 10 (by decide) checked531 n (by omega) (by omega)
  by_cases h541 : n < 551
  · exact allRange_spec checkN 4 541 10 (by decide) checked541 n (by omega) (by omega)
  by_cases h551 : n < 561
  · exact allRange_spec checkN 4 551 10 (by decide) checked551 n (by omega) (by omega)
  by_cases h561 : n < 571
  · exact allRange_spec checkN 4 561 10 (by decide) checked561 n (by omega) (by omega)
  by_cases h571 : n < 581
  · exact allRange_spec checkN 4 571 10 (by decide) checked571 n (by omega) (by omega)
  by_cases h581 : n < 591
  · exact allRange_spec checkN 4 581 10 (by decide) checked581 n (by omega) (by omega)
  · exact allRange_spec checkN 4 591 10 (by decide) checked591 n (by omega) (by omega)

private lemma count_prime_three : Nat.count Nat.Prime 3 = 1 := by
  simp [Nat.count_succ, Nat.prime_two, Nat.not_prime_zero, Nat.not_prime_one]

private lemma uniform_bound {n r : ℕ} (hpos : 300 < n) (hle : n ≤ 600) (hr : r < n) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 6213 ∧ (k * Nat.nth Nat.Prime (k - 1)) % n = r := by
  have hc := checkN_all hpos hle
  unfold checkN at hc
  simp only [beq_iff_eq] at hc
  have hbit : ((1 <<< n) - 1).testBit r = true := by
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hr
  rw [← hc] at hbit
  rcases covChunks_sound (by norm_num)
      primeChunks_ok
      count_prime_three hbit with h0 | ⟨k, hk1, hklim, hmod⟩
  · rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at h0
    refine ⟨1, le_rfl, by decide, ?_⟩
    simp only [Nat.sub_self, Nat.nth_prime_zero_eq_two, one_mul]
    exact h0
  · exact ⟨k, hk1, hklim, hmod⟩

end OMA.ResidueCertificate600

theorem OMA.solution : OMA.R_oeis_a232891_R1_H1_R1_H2_R1.H1 := by
  intro n hlo hhi r hr
  obtain ⟨k, hk, hb, he⟩ := OMA.ResidueCertificate600.uniform_bound hlo hhi hr
  have hs := Nat.pow_le_pow_left (show 301 ≤ n by omega) 2
  exact ⟨k, hk, by omega, he⟩
