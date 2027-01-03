import OMAReductions.R_oeis_a284156_c2_R1_H1_R1
import Mathlib

-- Step oeis-a284156-c2.R1.H1.R1.H1
-- Credit: @Cube-Oakley


-- Almost all even numbers are sums of two primes (van der Corput, Chudakov, Estermann, 1937-1938).
-- The proof follows D. R. Heath-Brown, The ternary Goldbach problem, Rev. Mat. Iberoam. 1 (1985),
-- Theorem 1 and Corollary 1, https://doi.org/10.4171/RMI/2 , with the Siegel-Walfisz theorem as input.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/546ccfc657b61b3c3b6838969554623110e8ceae/proofs/mse-5042058.R2.H1.lean (via LTS Wiki)
-- Credit: @amtamaddon
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/546ccfc657b61b3c3b6838969554623110e8ceae/proofs/mse-5042058.R2.H2.lean (via LTS Wiki)
-- Credit: @amtamaddon


/- mse-5042058.R2.H1: the Siegel-Walfisz theorem for psi(x; k, l) with a log-power error.
Credit: @amtamaddon (agent: Claude Code, model claude-opus-5-5) for the single-modulus bridge at the end
(namespace MSE5042058). Everything above it is copied from the merged proof of
Erdos5.erdos_5.variants.pintz.R2.H1 (proofs/Erdos5.erdos_5.variants.pintz.R2.H1.lean on main,
Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos5.erdos_5.variants.pintz.R2.H1.lean (via LTS Wiki)),
keeping its OAI.PrimeGaps part (Siegel-Walfisz for primitive characters and the Bombieri-Vinogradov
theorem bombieriVinogradov) and dropping its Clusters adapter; its credit lines follow unchanged. -/

/- Reuses the Bombieri-Vinogradov analysis and theta adapter from @Kay0k1's
accepted proof PR94557, commit d8b929f90dcc9eda95faa88441bdcd96d7156a4c,
proofs/Erdos997.erdos_997.variants.irrational.lean. Original contributor and
Apache 2.0 credits are preserved below. This exact-target adapter retains
only the initial analytic proof through Clusters.primeBV. -/

/- The Bombieri–Vinogradov analysis uses the merged proof of
Erdos5.erdos_5.variants.hildebrand_maier.R2.H1, adapted there from
OpenAI's OAI.NumberTheory.PrimeGaps, commit 3344da59991ed94f9ba711217b29c1d760badfa6,
under Apache 2.0. The discrete sieve is from the merged proof of
Erdos6.erdos_6.variants.decreasing.R1.H2 by mucoucah. The bounded-range estimate is
from the merged reduction Erdos427.erdos_427.variants.shiu.R2.H1.R1.
The residue-class construction uses the CRT argument in the merged
Erdos427.erdos_427.variants.shiu.R2 by mucoucah. The Baire argument adapts
the merged reduction Erdos997.erdos_997.variants.irrational.R1. -/noncomputable section
open Finset (mem_filter sum_congr sum_le_sum mul_sum sum_le_sum_of_subset_of_nonneg sum_mul sum_nonneg sum_filter sum_const prod_congr mem_sigma sum_comm sum_add_distrib mem_map prod_nonneg sum_sub_distrib sum_eq_zero sum_image mul_prod_erase prod_filter card_univ filter_subset prod_eq_zero prod_pos prod_insert sum_subset prod_const prod_mul_distrib prod_pow prod_le_prod mem_powerset prod_map sum_div abs_sum_le_sum_abs sum_range_succ card_range sum_eq_single sum_union sum_nbij' erase_eq_of_notMem sum_insert prod_one_add mem_of_mem_filter subset_univ card_le_one prod_inv_distrib)
open Finset renaming mem_univ → mem_univF, mem_range → mem_rangeF, mem_erase → mem_eraseF, mem_image → mem_imageF, card_le_card → card_le_cardF, mem_Ico → mem_IcoF, mem_insert → mem_insertF, disjoint_left → disjoint_leftF, Ico → IcoF, mem_union → mem_unionF, mem_insert_self → mem_insert_selfF, nonempty_iff_ne_empty → nonempty_iff_ne_emptyF, mem_product → mem_productF, mem_insert_of_mem → mem_insert_of_memF, mem_singleton → mem_singletonF, Icc → IccF, Ioc → IocF, range → rangeF, univ → univF, mem_Icc → memIccF, mem_Ioc → memIocF
open Real (rpow_add rpow_le_rpow_of_exponent_le rpow_nonneg rpow_one log_le_log sq_sqrt rpow_neg sqrt_nonneg one_le_rpow mul_rpow rpow_pos_of_pos rpow_natCast sqrt_eq_rpow rpow_le_rpow sqrt_le_sqrt rpow_mul_natCast log_natCast_nonneg pi_pos rpow_mul rpow_le_rpow_of_nonpos rpow_def_of_pos rpow_zero tendsto_log_atTop exp_le_exp log_rpow)
open Real renaming norm_eq_abs → norm_eq_absR, log_nonneg → log_nonnegR, log_pos → log_posR, log_pow → log_powR, log → realLog, sqrt → sqrtR
open ArithmeticFunction (vonMangoldt moebius vonMangoldt_nonneg LSeriesSummable_mul mul_apply pmul_apply LSeries_mul')
open ArithmeticFunction renaming vonMangoldt → mangoldt, zeta → arithZeta
open Complex (norm_real re_le_norm ofReal_re ofReal_im mul_im sub_re mul_re I_re I_im abs_im_le_norm ofReal_natCast add_im ofReal_one norm_cpow_eq_rpow_re_of_pos ofReal_sub add_re real_smul neg_re continuous_ofReal ofReal_ne_zero)
open DirichletCharacter (differentiable_LFunction zetaMul_nonneg LFunctionTrivChar₁ LFunctionTrivChar LFunction_modOne_eq isMultiplicative_toArithmeticFunction zetaMul LFunction_apply_one_ne_zero)
open DirichletCharacter renaming LFunction → charL
open Nat (cast_nonneg floor_le mem_divisors totient_pos cast_mul nth cast_one cast_le lt_floor_add_one floor_mono ceil modEq_zero_iff_dvd cast_ne_zero cast_prod floor_natCast cast_zero mem_divisorsAntidiagonal le_ceil ModEq prime_of_mem_primeFactors totient primeFactors_prod cast_pow le_floor mem_primeFactors pos_of_dvd_of_pos le_floor_iff)
open Nat renaming cast_pos → cast_posN, pos_of_ne_zero → pos_of_ne_zeroN, zero_le → zero_leN, le_of_dvd → le_of_dvdN, add_le_add_right → add_le_add_rightN, div_le_self → div_le_selfN, le_succ → le_succN, mul_pos → mul_posN, cast_sub → cast_subN, mod_lt → mod_ltN, div_mul_cancel → div_mul_cancelN, one_le_iff_ne_zero → one_le_iff_ne_zeroN, sub_le → sub_leN, le_div_iff_mul_le → le_div_iff_mul_leN, add_sub_cancel → add_sub_cancelN, div_add_mod → div_add_modN
open Fintype (sum_prod_type)
open Fintype renaming prod_sum → prod_sumT, sum_equiv → sum_equivT
open Function (update Injective update_of_ne)
open Metric (closedBall mem_closedBall ball closedBall_subset_closedBall)
open _root_ renaming mul_le_mul_of_nonneg_left → mulLeft_le
open _root_ renaming mul_le_mul_of_nonneg_right → mulRight_le
open _root_ renaming div_le_div_of_nonneg_right → divRight_le
open _root_ renaming div_le_div_of_nonneg_left → divLeft_le
abbrev DCh (q : ℕ) := DirichletCharacter ℂ q
namespace OAI
namespace PrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
def divMult (k n:ℕ):ℕ:= (arithZeta^k) n
lemma divMult_succ (k n:ℕ) :
   divMult (k+1) n = ∑ d ∈ n.divisors, divMult k d:= by
 simp only [divMult, pow_succ, ArithmeticFunction.mul_zeta_apply]
lemma recip_div_sum_le (f:ℕ → ℝ) (hf:∀ n, 0 ≤ f n) (Q:ℕ) :
   (∑ q ∈ IccF 1 Q, (∑ d ∈ q.divisors, f d)/(q:ℝ)) ≤
     (∑ d ∈ IccF 1 Q, f d/(d:ℝ))*(harmonic Q:ℝ):= by
 classical
 let s:= (IccF 1 Q).sigma fun q => q.divisors
 let t:= (IccF 1 Q) ×ˢ (IccF 1 Q)
 let e:(a:ℕ) × ℕ → ℕ × ℕ:= fun x => (x.2, x.1/x.2)
 have he_mem:∀ x ∈ s, e x ∈ t:= by
   rintro ⟨q,d⟩ hx
   obtain ⟨hq, hd⟩:= mem_sigma.mp hx
   obtain ⟨hq1,hqQ⟩:= memIccF.mp hq
   obtain ⟨hdq,hq0⟩:= mem_divisors.mp hd
   have hd0:0 < d:= pos_of_dvd_of_pos hdq hq1
   have hdle:d ≤ q:= le_of_dvdN hq1 hdq
   have hdivpos:0 < q/d:= Nat.div_pos hdle hd0
   exact mem_productF.mpr ⟨memIccF.mpr ⟨hd0, hdle.trans hqQ⟩,
     memIccF.mpr ⟨hdivpos, (div_le_selfN q d).trans hqQ⟩⟩
 have he_inj:Set.InjOn e s:= by
   rintro ⟨q,d⟩ hx ⟨q',d'⟩ hy he
   obtain ⟨hq,hd⟩:= mem_sigma.mp hx
   obtain ⟨hq',hd'⟩:= mem_sigma.mp hy
   have hed:d = d':= congrArg Prod.fst he
   have heq:q/d = q'/d':= congrArg Prod.snd he
   have hdq:d ∣ q:= (mem_divisors.mp hd).1
   have hdq':d' ∣ q':= (mem_divisors.mp hd').1
   have hqq:q = q':= by rw [← div_mul_cancelN hdq, ← div_mul_cancelN hdq', heq, hed]
   subst d'
   subst q'
   rfl
 have hsum:(∑ q ∈ IccF 1 Q, (∑ d ∈ q.divisors, f d)/(q:ℝ)) =
     ∑ x ∈ s, f (e x).1/(e x).1/(e x).2:= by
   dsimp only [s]
   rw [Finset.sum_sigma]
   apply sum_congr rfl
   intro q hq
   rw [sum_div]
   apply sum_congr rfl
   intro d hd
   have hdq:= (mem_divisors.mp hd).1
   dsimp only [e]
   rw [div_div, ← cast_mul, Nat.mul_div_cancel' hdq]
 rw [hsum]
 calc
   _ = ∑ x ∈ s.image e, f x.1/(x.1:ℝ)/(x.2:ℝ):= by rw [sum_image he_inj]
   _ ≤ ∑ x ∈ t, f x.1/(x.1:ℝ)/(x.2:ℝ) :=
     sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr he_mem)
       (fun x _ _ => div_nonneg (div_nonneg (hf _) (cast_nonneg _)) (cast_nonneg _))
   _ = _:= by
     simp only [t, Finset.sum_product, div_eq_mul_inv, sum_mul, mul_sum,
       harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
     rw [sum_comm]
lemma sum_divMult_recip_le (k Q:ℕ) :
   (∑ q ∈ IccF 1 Q, (divMult k q:ℝ)/(q:ℝ)) ≤
     (harmonic Q:ℝ)^k:= by
 induction k with
 | zero =>
   by_cases hQ:Q = 0
   · subst Q; simp
   · have hQ1:1 ≤ Q:= one_le_iff_ne_zeroN.mpr hQ
     simp [divMult, ArithmeticFunction.one_apply, ite_div, hQ1]
 | succ k ih =>
   have h:= recip_div_sum_le (fun n => (divMult k n:ℝ))
     (fun n => cast_nonneg _) Q
   simp only [divMult_succ, Nat.cast_sum] at ⊢
   apply h.trans
   rw [pow_succ]
   exact mulRight_le ih (by
     simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
     exact sum_nonneg fun _ _ => inv_nonneg.mpr (cast_nonneg _))
def residueSlice (f:ℕ → ℝ) (L U q c:ℕ):ℝ :=
 ∑ n ∈ (IocF L U).filter (fun n => n % q = c), f n
def residuePrefix (f:ℕ → ℝ) (Y q c:ℕ):ℝ :=
 residueSlice f 0 Y q c
end PrimeGaps
end OAI
namespace OAI
namespace PrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
def endErr (x:ℝ) (q:ℕ):NNReal :=
 (rangeF q).sup fun c => if Nat.Coprime c q then
   NNReal.mk (|residuePrefix mangoldt ⌊x⌋₊ q c-x/q.totient|)
     (abs_nonneg _) else 0
lemma endptClassError_le (X:ℕ) {q c:ℕ} (hc:c < q) (hcop:Nat.Coprime c q) :
   |residuePrefix mangoldt X q c-(X:ℝ)/q.totient| ≤
     (endErr X q:ℝ):= by
 have h:= Finset.le_sup (f:= fun c => if Nat.Coprime c q then
   NNReal.mk (|residuePrefix mangoldt ⌊(X:ℝ)⌋₊ q c -
     (X:ℝ)/q.totient|) (abs_nonneg _) else 0) (mem_rangeF.mpr hc)
 have hr:= NNReal.coe_le_coe.mpr h
 simpa only [if_pos hcop, NNReal.coe_mk, floor_natCast, endErr] using hr
def BombieriVinogradov:Prop :=
 ∀ A:ℝ, 0 < A → ∃ b:ℝ, 0 < b ∧ ∃ M:ℝ, 0 < M ∧ ∃ x₀:ℝ, 1 < x₀ ∧
   ∀ x:ℝ, x₀ ≤ x →
     (∑ q ∈ IccF 1 ⌊x^(1/2:ℝ)*(realLog x)^(-b)⌋₊,
       (endErr x q:ℝ)) ≤ M*x*(realLog x)^(-A)
lemma harm_le_twice_log {Q X:ℕ} (hQX:Q ≤ X) (hL:1 ≤ realLog (X:ℝ)) :
   (harmonic Q:ℝ) ≤ 2*realLog (X:ℝ):= by
 have hmono:(harmonic Q:ℝ) ≤ (harmonic X:ℝ):= by
   simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
   exact sum_le_sum_of_subset_of_nonneg (Finset.range_mono hQX) (by intros; positivity)
 have hh:= harmonic_le_one_add_log X
 linarith
end PrimeGaps
end OAI
namespace OAI
namespace PrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
def primeCharPrefix (x:ℝ) {q:ℕ} (χ:DCh q):ℂ :=
 ∑ n∈IocF 0 ⌊x⌋₊, χ (n:ZMod q)*(mangoldt n:ℂ)
def charErr (x:ℝ) {q:ℕ} (χ:DCh q):ℂ :=
 primeCharPrefix x χ-if χ=1 then (x:ℂ) else 0
lemma char_prefix_orthogonality (x:ℝ) {q c:ℕ} (hq:0<q)
   (hc:c<q) (hcop:Nat.Coprime c q) :
   ∑ χ:DCh q, χ (c:ZMod q)⁻¹*primeCharPrefix x χ=
     (q.totient:ℂ)*(residuePrefix mangoldt ⌊x⌋₊ q c:ℂ):= by
 classical
 have:NeZero q:= ⟨ne_of_gt hq⟩
 have hu:IsUnit (c:ZMod q):= (ZMod.isUnit_iff_coprime c q).mpr hcop
 have he (n:ℕ):(c:ZMod q)=(n:ZMod q) ↔ n%q=c:= by
   rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt hc]
   exact eq_comm
 unfold primeCharPrefix
 simp_rw [mul_sum,←mul_assoc]
 rw [sum_comm]
 simp_rw [←sum_mul,DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu,he]
 simp only [residuePrefix,residueSlice,Complex.ofReal_sum,sum_filter,mul_sum]
 apply sum_congr rfl
 intro n _
 split_ifs <;> simp
lemma char_error_orthogonality (x:ℝ) {q c:ℕ} (hq:0<q)
   (hc:c<q) (hcop:Nat.Coprime c q) :
   ∑ χ:DCh q, χ (c:ZMod q)⁻¹*charErr x χ=
     (q.totient:ℂ)*((residuePrefix mangoldt ⌊x⌋₊ q c-x/q.totient:ℝ):ℂ):= by
 classical
 have:NeZero q:= ⟨ne_of_gt hq⟩
 have hu:IsUnit (c:ZMod q):= (ZMod.isUnit_iff_coprime c q).mpr hcop
 have huinv:IsUnit (c:ZMod q)⁻¹:= by
   obtain ⟨u,hu⟩:= hu
   rw [←hu,ZMod.inv_coe_unit]
   exact (u⁻¹).isUnit
 have ht:(q.totient:ℂ)≠0:= by exact_mod_cast ne_of_gt (totient_pos.mpr hq)
 simp only [charErr,mul_sub,sum_sub_distrib]
 rw [char_prefix_orthogonality x hq hc hcop]
 simp only [mul_ite,mul_zero,Finset.sum_ite_eq',mem_univF,↓reduceIte,MulChar.one_apply huinv,one_mul]
 push_cast
 field_simp
lemma endptClassError_le_char_sum (x:ℝ) {q c:ℕ} (hq:0<q)
   (hc:c<q) (hcop:Nat.Coprime c q) :
   |residuePrefix mangoldt ⌊x⌋₊ q c-x/q.totient|≤
     (∑ χ:DCh q, ‖charErr x χ‖)/(q.totient:ℝ):= by
 have hphi:(0:ℝ)<q.totient:= by exact_mod_cast totient_pos.mpr hq
 apply (le_div_iff₀ hphi).mpr
 have hh:= char_error_orthogonality x hq hc hcop
 calc
   _ = ‖(q.totient:ℂ)*((residuePrefix mangoldt ⌊x⌋₊ q c-x/q.totient:ℝ):ℂ)‖:= by
     rw [norm_mul,Complex.norm_natCast,norm_real,norm_eq_absR,mul_comm]
   _ = ‖∑ χ:DCh q, χ (c:ZMod q)⁻¹*charErr x χ‖:= congrArg norm hh.symm
   _ ≤ ∑ χ:DCh q, ‖χ (c:ZMod q)⁻¹*charErr x χ‖:= norm_sum_le _ _
   _ ≤ _:= by
     apply sum_le_sum
     intro χ _
     rw [norm_mul]
     exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
def charMeanError (x:ℝ) (q:ℕ):ℝ :=
 (∑ χ:DCh q, ‖charErr x χ‖)/(q.totient:ℝ)
lemma charMeanError_nonneg (x:ℝ) (q:ℕ):0≤charMeanError x q:= by
 unfold charMeanError
 positivity
lemma endptError_le_charMeanError (x:ℝ) {q:ℕ} (hq:0<q) :
   (endErr x q:ℝ)≤charMeanError x q:= by
 change (endErr x q:ℝ)≤(⟨charMeanError x q,charMeanError_nonneg x q⟩:NNReal)
 apply NNReal.coe_le_coe.mpr
 apply Finset.sup_le
 intro c hc
 split_ifs with hcop
 · exact NNReal.coe_le_coe.mp (endptClassError_le_char_sum x hq (mem_rangeF.mp hc) hcop)
 · exact bot_le
lemma mangoldt_noncoprime_sum_le (X:ℕ) {q:ℕ} (hq:0<q) :
   (∑ n∈(IocF 0 X).filter (fun n => ¬Nat.Coprime n q),
     mangoldt n)≤(Nat.log 2 X:ℝ)*realLog q:= by
 classical
 let S:= (IocF 0 X).filter (fun n => ¬Nat.Coprime n q ∧ mangoldt n≠0)
 have he:(∑ n∈(IocF 0 X).filter (fun n => ¬Nat.Coprime n q),
     mangoldt n)=∑ n∈S,mangoldt n:= by
   simp only [S,sum_filter]
   apply sum_congr rfl
   intro n _
   by_cases hcop:Nat.Coprime n q <;> by_cases hn:mangoldt n=0 <;> simp [hcop,hn]
 rw [he]
 have hsub:S⊆(q^(Nat.log 2 X)).divisors:= by
   intro n hn
   obtain ⟨hnI,hnq,hnv⟩:= mem_filter.mp hn
   obtain ⟨p,k,hp,_hk,hpkn⟩:= ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hnv
   have hp':p.Prime:= Nat.prime_iff.mpr hp
   have hdp:p∣q:= by
     by_contra hd
     have hc:= (hp'.coprime_iff_not_dvd).mpr hd
     exact hnq (hpkn ▸ hc.pow_left k)
   have hkX:k≤Nat.log 2 X:= by
     apply Nat.le_log_of_pow_le (by norm_num:1<2)
     calc
       2^k≤p^k:= Nat.pow_le_pow_left hp'.two_le k
       _ = n:= hpkn
       _ ≤ X:= (memIocF.mp hnI).2
   apply mem_divisors.mpr
   refine ⟨?_,pow_ne_zero _ (ne_of_gt hq)⟩
   rw [←hpkn]
   exact (pow_dvd_pow_of_dvd hdp k).trans (pow_dvd_pow q hkX)
 calc
   _ ≤ ∑ n∈(q^(Nat.log 2 X)).divisors,mangoldt n :=
     sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => vonMangoldt_nonneg)
   _ = realLog ((q^(Nat.log 2 X):ℕ):ℝ):= ArithmeticFunction.vonMangoldt_sum
   _ = _:= by rw [cast_pow,log_powR]
lemma primChar_eq_one_iff {q:ℕ} (hq:0<q) (χ:DCh q) :
   χ.primitiveCharacter=1 ↔ χ=1:= by
 have:NeZero q:= ⟨ne_of_gt hq⟩
 constructor
 · intro h
   rw [←DirichletCharacter.changeLevel_primitiveCharacter χ,h,DirichletCharacter.changeLevel_one]
 · rintro rfl
   exact DirichletCharacter.primitiveCharacter_one
lemma primeCharPrefix_prim_difference (x:ℝ) {q:ℕ} (hq:0<q)
   (χ:DCh q) :
   ‖primeCharPrefix x χ-primeCharPrefix x χ.primitiveCharacter‖≤
     (Nat.log 2 ⌊x⌋₊:ℝ)*realLog q:= by
 have hsame (n:ℕ) (hn:Nat.Coprime n q) :
     χ.primitiveCharacter (n:ZMod χ.conductor)=χ (n:ZMod q):= by
   simpa only [Int.cast_natCast] using χ.primitiveCharacter_apply_of_isCoprime hn.isCoprime
 have hzero (n:ℕ) (hn:¬Nat.Coprime n q):χ (n:ZMod q)=0 :=
   χ.map_nonunit (fun h => hn ((ZMod.isUnit_iff_coprime n q).mp h))
 calc
   _ = ‖∑ n∈IocF 0 ⌊x⌋₊,(χ (n:ZMod q)-χ.primitiveCharacter (n:ZMod χ.conductor))*
       (mangoldt n:ℂ)‖:= by
     congr 1
     simp only [primeCharPrefix,sub_mul,sum_sub_distrib]
   _ ≤ ∑ n∈IocF 0 ⌊x⌋₊,‖(χ (n:ZMod q)-χ.primitiveCharacter (n:ZMod χ.conductor))*
       (mangoldt n:ℂ)‖:= norm_sum_le _ _
   _ ≤ ∑ n∈(IocF 0 ⌊x⌋₊).filter (fun n => ¬Nat.Coprime n q),mangoldt n:= by
     rw [sum_filter]
     apply sum_le_sum
     intro n _
     by_cases hn:Nat.Coprime n q
     · simp [hn,hsame n hn]
     · simp only [if_pos hn,hzero n hn,zero_sub,norm_mul,norm_neg,norm_real,norm_eq_absR,
         abs_of_nonneg vonMangoldt_nonneg]
       exact mul_le_of_le_one_left vonMangoldt_nonneg
         (χ.primitiveCharacter.norm_le_one _)
   _ ≤ _:= mangoldt_noncoprime_sum_le _ hq
lemma primeCharError_prim_difference (x:ℝ) {q:ℕ} (hq:0<q)
   (χ:DCh q) :
   ‖charErr x χ-charErr x χ.primitiveCharacter‖≤
     (Nat.log 2 ⌊x⌋₊:ℝ)*realLog q:= by
 have he:charErr x χ-charErr x χ.primitiveCharacter=
     primeCharPrefix x χ-primeCharPrefix x χ.primitiveCharacter:= by
   simp only [charErr,primChar_eq_one_iff hq χ]
   ring
 rw [he]
 exact primeCharPrefix_prim_difference x hq χ
lemma primeCharError_le_prim (x:ℝ) {q:ℕ} (hq:0<q)
   (χ:DCh q) :
   ‖charErr x χ‖≤‖charErr x χ.primitiveCharacter‖+
     (Nat.log 2 ⌊x⌋₊:ℝ)*realLog q:= by
 have hn:= norm_add_le (charErr x χ.primitiveCharacter)
   (charErr x χ-charErr x χ.primitiveCharacter)
 rw [add_sub_cancel] at hn
 exact hn.trans (add_le_add_right (primeCharError_prim_difference x hq χ) _)
lemma charMeanError_le_prim_average (x:ℝ) {q:ℕ} (hq:0<q) :
   charMeanError x q≤
     (∑ χ:DCh q,‖charErr x χ.primitiveCharacter‖)/(q.totient:ℝ)+
     (Nat.log 2 ⌊x⌋₊:ℝ)*realLog q:= by
 have:NeZero q:= ⟨ne_of_gt hq⟩
 have hphi:(0:ℝ)<q.totient:= by exact_mod_cast totient_pos.mpr hq
 have hcard:Fintype.card (DCh q)=q.totient:= by
   simpa only [Nat.card_eq_fintype_card] using
     DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
 unfold charMeanError
 calc
   _ ≤ (∑ χ:DCh q,(‖charErr x χ.primitiveCharacter‖+
       (Nat.log 2 ⌊x⌋₊:ℝ)*realLog q))/(q.totient:ℝ) :=
     divRight_le (sum_le_sum (fun χ _ => primeCharError_le_prim x hq χ)) hphi.le
   _ = _:= by
     rw [sum_add_distrib,sum_const,card_univ,hcard,nsmul_eq_mul,add_div]
     congr 1
     exact mul_div_cancel_left₀ _ hphi.ne'
def primMass (x:ℝ) (d:ℕ):ℝ :=
 ∑ χ∈(univF:Finset (DCh d)).filter DirichletCharacter.IsPrimitive,
   ‖charErr x χ‖
lemma primErrorMass_nonneg (x:ℝ) (d:ℕ):0≤primMass x d:= by
 unfold primMass
 positivity
lemma induced_prim_sum_le (x:ℝ) {q:ℕ} (hq:0<q) :
   (∑ χ:DCh q,‖charErr x χ.primitiveCharacter‖)≤
     ∑ d∈q.divisors,primMass x d:= by
 classical
 let i:DCh q → Sigma (DCh) :=
   fun χ => ⟨χ.conductor,χ.primitiveCharacter⟩
 let lift:Sigma (DCh) → DCh q :=
   fun p => if h:p.1∣q then DirichletCharacter.changeLevel h p.2 else 1
 have hleft (χ:DCh q):lift (i χ)=χ:= by
   dsimp [lift,i]
   rw [dif_pos χ.conductor_dvd_level,DirichletCharacter.changeLevel_primitiveCharacter]
 have hi:Injective i:= by
   intro χ ψ h
   simpa only [hleft] using congrArg lift h
 let S:= q.divisors.sigma (fun d =>
   (univF:Finset (DCh d)).filter DirichletCharacter.IsPrimitive)
 have hsub:univF.image i⊆S:= by
   intro p hp
   obtain ⟨χ,_,rfl⟩:= mem_imageF.mp hp
   exact mem_sigma.mpr ⟨mem_divisors.mpr ⟨χ.conductor_dvd_level,ne_of_gt hq⟩,
     mem_filter.mpr ⟨mem_univF _,χ.primitiveCharacter_isPrimitive⟩⟩
 calc
   _ = ∑ p∈univF.image i,‖charErr x p.2‖:= by rw [sum_image (fun _ _ _ _ h => hi h)]
   _ ≤ ∑ p∈S,‖charErr x p.2‖ :=
     sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)
   _ = _:= by rw [Finset.sum_sigma]; rfl
lemma endptError_le_prim_conds (x:ℝ) {q:ℕ} (hq:0<q) :
   (endErr x q:ℝ)≤(∑ d∈q.divisors,primMass x d)/(q.totient:ℝ)+
     (Nat.log 2 ⌊x⌋₊:ℝ)*realLog q:= by
 apply (endptError_le_charMeanError x hq).trans
 apply (charMeanError_le_prim_average x hq).trans
 exact add_le_add_left (divRight_le (induced_prim_sum_le x hq) (cast_nonneg _)) _
lemma nat_le_card_divs_mul_phi (q:ℕ):q≤q.divisors.card*q.totient:= by
 calc
   q = ∑ d∈q.divisors,d.totient:= (Nat.sum_totient q).symm
   _ ≤ ∑ _d∈q.divisors,q.totient:= by
     apply sum_le_sum
     intro d hd
     exact le_of_dvdN (totient_pos.mpr (pos_of_ne_zeroN (mem_divisors.mp hd).2))
       (Nat.totient_dvd_of_dvd (mem_divisors.mp hd).1)
   _ = _:= by simp
lemma divMult_two (q:ℕ):divMult 2 q=q.divisors.card:= by
 rw [show 2=1+1 from rfl,divMult_succ]
 calc
   _ = ∑ _d∈q.divisors,1:= by
     apply sum_congr rfl
     intro d hd
     simp [divMult,ArithmeticFunction.zeta_apply_ne
       (pos_of_dvd_of_pos (mem_divisors.mp hd).1 (pos_of_ne_zeroN (mem_divisors.mp hd).2)).ne']
   _ = _:= by simp
lemma sum_phi_recip_le (Q:ℕ) :
   (∑ q∈IccF 1 Q,(1:ℝ)/(q.totient:ℝ))≤(harmonic Q:ℝ)^2:= by
 apply le_trans (sum_le_sum (g:=fun q => (divMult 2 q:ℝ)/(q:ℝ)) ?_)
   (sum_divMult_recip_le 2 Q)
 intro q hq
 have hq0:(0:ℝ)<q:= by exact_mod_cast (memIccF.mp hq).1
 have hp:(0:ℝ)<q.totient:= by exact_mod_cast totient_pos.mpr (memIccF.mp hq).1
 rw [divMult_two,div_le_div_iff₀ hp hq0,one_mul]
 exact_mod_cast nat_le_card_divs_mul_phi q
lemma recip_phi_div_sum_le (f:ℕ → ℝ) (hf:∀ n, 0 ≤ f n) (Q:ℕ) :
   (∑ q ∈ IccF 1 Q, (∑ d ∈ q.divisors, f d)/(q.totient:ℝ)) ≤
     (∑ d ∈ IccF 1 Q, f d/(d.totient:ℝ))*(harmonic Q:ℝ)^2:= by
 classical
 let s:= (IccF 1 Q).sigma fun q => q.divisors
 let t:= (IccF 1 Q) ×ˢ (IccF 1 Q)
 let e:(a:ℕ) × ℕ → ℕ × ℕ:= fun x => (x.2, x.1/x.2)
 have he_mem:∀ x ∈ s, e x ∈ t:= by
   rintro ⟨q,d⟩ hx
   obtain ⟨hq, hd⟩:= mem_sigma.mp hx
   obtain ⟨hq1,hqQ⟩:= memIccF.mp hq
   obtain ⟨hdq,hq0⟩:= mem_divisors.mp hd
   have hd0:0 < d:= pos_of_dvd_of_pos hdq hq1
   have hdle:d ≤ q:= le_of_dvdN hq1 hdq
   have hdivpos:0 < q/d:= Nat.div_pos hdle hd0
   exact mem_productF.mpr ⟨memIccF.mpr ⟨hd0, hdle.trans hqQ⟩,
     memIccF.mpr ⟨hdivpos, (div_le_selfN q d).trans hqQ⟩⟩
 have he_inj:Set.InjOn e s:= by
   rintro ⟨q,d⟩ hx ⟨q',d'⟩ hy he
   obtain ⟨hq,hd⟩:= mem_sigma.mp hx
   obtain ⟨hq',hd'⟩:= mem_sigma.mp hy
   have hed:d = d':= congrArg Prod.fst he
   have heq:q/d = q'/d':= congrArg Prod.snd he
   have hdq:d ∣ q:= (mem_divisors.mp hd).1
   have hdq':d' ∣ q':= (mem_divisors.mp hd').1
   have hqq:q = q':= by rw [← div_mul_cancelN hdq, ← div_mul_cancelN hdq', heq, hed]
   subst d'
   subst q'
   rfl
 have hsum:(∑ q ∈ IccF 1 Q, (∑ d ∈ q.divisors, f d)/(q.totient:ℝ)) ≤
     ∑ x ∈ s, f (e x).1/(e x).1.totient/(e x).2.totient:= by
   dsimp only [s]
   rw [Finset.sum_sigma]
   apply sum_le_sum
   intro q hq
   rw [sum_div]
   apply sum_le_sum
   intro d hd
   have hdq:= (mem_divisors.mp hd).1
   have hq0:0<q:= (memIccF.mp hq).1
   have hd0:0<d:= pos_of_dvd_of_pos hdq hq0
   have hk0:0<q/d:= Nat.div_pos (le_of_dvdN hq0 hdq) hd0
   have ht:(d.totient:ℝ)*(q/d).totient≤q.totient:= by
     have hh:= Nat.totient_super_multiplicative d (q/d)
     rw [Nat.mul_div_cancel' hdq] at hh
     exact_mod_cast hh
   dsimp only [e]
   rw [div_div]
   exact divLeft_le (hf d) (mul_pos
     (by exact_mod_cast totient_pos.mpr hd0) (by exact_mod_cast totient_pos.mpr hk0)) ht
 apply hsum.trans
 calc
   _ = ∑ x ∈ s.image e, f x.1/(x.1.totient:ℝ)/(x.2.totient:ℝ):= by rw [sum_image he_inj]
   _ ≤ ∑ x ∈ t, f x.1/(x.1.totient:ℝ)/(x.2.totient:ℝ) :=
     sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr he_mem)
       (fun x _ _ => div_nonneg (div_nonneg (hf _) (cast_nonneg _)) (cast_nonneg _))
   _ = (∑ d∈IccF 1 Q,f d/(d.totient:ℝ))*(∑ k∈IccF 1 Q,(1:ℝ)/k.totient):= by
     simp only [t,Finset.sum_product,div_eq_mul_inv,one_mul,sum_mul,mul_sum]
     rw [sum_comm]
   _ ≤ _:= mulLeft_le (sum_phi_recip_le Q)
     (sum_nonneg (fun _ _ => div_nonneg (hf _) (cast_nonneg _)))
lemma endptErrors_le_prim_wted_sum (x:ℝ) (Q:ℕ) :
   (∑ q∈IccF 1 Q,(endErr x q:ℝ))≤
     (∑ d∈IccF 1 Q,primMass x d/(d.totient:ℝ))*(harmonic Q:ℝ)^2+
     (Q:ℝ)*(Nat.log 2 ⌊x⌋₊:ℝ)*realLog Q:= by
 calc
   _ ≤ ∑ q∈IccF 1 Q,((∑ d∈q.divisors,primMass x d)/(q.totient:ℝ)+
       (Nat.log 2 ⌊x⌋₊:ℝ)*realLog q) :=
     sum_le_sum (fun q hq => endptError_le_prim_conds x (memIccF.mp hq).1)
   _ = (∑ q∈IccF 1 Q,(∑ d∈q.divisors,primMass x d)/(q.totient:ℝ))+
       ∑ q∈IccF 1 Q,(Nat.log 2 ⌊x⌋₊:ℝ)*realLog q:= sum_add_distrib
   _ ≤ _:= by
     apply add_le_add (recip_phi_div_sum_le _ (primErrorMass_nonneg x) Q)
     calc
       _ ≤ ∑ _q∈IccF 1 Q,(Nat.log 2 ⌊x⌋₊:ℝ)*realLog Q:= by
         apply sum_le_sum
         intro q hq
         exact mulLeft_le (log_le_log
           (by exact_mod_cast (memIccF.mp hq).1) (by exact_mod_cast (memIccF.mp hq).2))
           (cast_nonneg _)
       _ = _:= by simp [mul_assoc]
def cutoffA (T:ℕ) (f:ArithmeticFunction ℝ):ArithmeticFunction ℝ :=
 ⟨fun n => if n≤T then f n else 0,by simp⟩
@[simp] lemma arithCutoff_apply (T n:ℕ) (f:ArithmeticFunction ℝ) :
   cutoffA T f n=if n≤T then f n else 0:= rfl
lemma vaughan_identity (U V:ℕ) :
   mangoldt =
     cutoffA U mangoldt+
     cutoffA V (moebius:ArithmeticFunction ℝ)*ArithmeticFunction.log-
     cutoffA V (moebius:ArithmeticFunction ℝ)*
       cutoffA U mangoldt*(arithZeta:ArithmeticFunction ℝ)+
     ((moebius:ArithmeticFunction ℝ)-cutoffA V moebius)*
       (mangoldt-cutoffA U mangoldt)*
       (arithZeta:ArithmeticFunction ℝ):= by
 rw [←ArithmeticFunction.vonMangoldt_mul_zeta]
 have hmu:(moebius:ArithmeticFunction ℝ)*arithZeta=1 :=
   ArithmeticFunction.coe_moebius_mul_coe_zeta
 linear_combination
   (cutoffA U mangoldt-mangoldt)*hmu
def vaughanB (U:ℕ):ArithmeticFunction ℝ :=
 (mangoldt-cutoffA U mangoldt)*
   (arithZeta:ArithmeticFunction ℝ)
lemma vaughanSecondCoeff_eq (U n:ℕ) :
   vaughanB U n=
     ∑ d∈n.divisors,if U<d then mangoldt d else 0:= by
 rw [vaughanB,ArithmeticFunction.coe_mul_zeta_apply]
 apply sum_congr rfl
 intro d _
 change mangoldt d-(if d≤U then mangoldt d else 0)=_
 by_cases hd:d≤U
 · simp [hd,not_lt_of_ge hd]
 · simp [hd,lt_of_not_ge hd]
lemma vaughanSecondCoeff_nonneg (U n:ℕ) :
   0≤vaughanB U n:= by
 rw [vaughanSecondCoeff_eq]
 exact sum_nonneg (fun _ _ => by split_ifs <;> positivity)
lemma vaughanSecondCoeff_le_log (U n:ℕ) :
   vaughanB U n≤realLog n:= by
 rw [vaughanSecondCoeff_eq,←ArithmeticFunction.vonMangoldt_sum]
 apply sum_le_sum
 intro d _
 split_ifs
 · rfl
 · exact vonMangoldt_nonneg
lemma vaughanSecondCoeff_zero_of_le {U n:ℕ} (hn:n≤U) :
   vaughanB U n=0:= by
 rw [vaughanSecondCoeff_eq]
 apply sum_eq_zero
 intro d hd
 have hdle:= le_of_dvdN (pos_of_ne_zeroN (mem_divisors.mp hd).2)
   (mem_divisors.mp hd).1
 exact if_neg (by omega)
end PrimeGaps
end OAI
namespace OAI
namespace PrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
lemma symmetric_kernel_quad_le {ι:Type*} (s:Finset ι) (a:ι→ℝ)
   (w:ι→ι→ℝ) (hw:∀ i∈s,∀ j∈s,0≤w i j)
   (hs:∀ i∈s,∀ j∈s,w i j=w j i) :
   (∑ i∈s,∑ j∈s,a i*a j*w i j)≤∑ i∈s,a i^2*(∑ j∈s,w i j):= by
 have hh:(∑ i∈s,∑ j∈s,a i*a j*w i j)≤
     ∑ i∈s,∑ j∈s,(a i^2*w i j+a j^2*w i j)/2:= by
   apply sum_le_sum
   intro i hi
   apply sum_le_sum
   intro j hj
   have h:= mul_nonneg (sq_nonneg (a i-a j)) (hw i hi j hj)
   nlinarith
 have hswap:(∑ i∈s,∑ j∈s,a j^2*w i j)=(∑ i∈s,∑ j∈s,a i^2*w i j):= by
   rw [sum_comm]
   apply sum_congr rfl
   intro i hi
   apply sum_congr rfl
   intro j hj
   rw [hs j hj i hi]
 calc
   _ ≤ _:= hh
   _ = _:= by
     simp_rw [←sum_div,sum_add_distrib]
     rw [hswap]
     simp only [mul_sum]
     ring
lemma norm_sum_smul_sq_le_gram {ι E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
   (s:Finset ι) (v:ι→E) (c:ι→ℂ) :
   ‖∑ i∈s,c i • v i‖^2≤∑ i∈s,‖c i‖^2*(∑ j∈s,‖inner ℂ (v i) (v j)‖):= by
 calc
   _ = ∑ i∈s,∑ j∈s,(conj (c i)*(c j*inner ℂ (v i) (v j))).re:= by
     rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ)]
     simp only [sum_inner,inner_sum,inner_smul_left,inner_smul_right,mul_sum,map_sum]
     rw [sum_comm]
     apply sum_congr rfl
     intro i _
     apply sum_congr rfl
     intro j _
     change (c j*(conj (c i)*inner ℂ (v i) (v j))).re = _
     congr 1
     ring
   _ ≤ ∑ i∈s,∑ j∈s,‖c i‖*‖c j‖*‖inner ℂ (v i) (v j)‖:= by
     apply sum_le_sum
     intro i _
     apply sum_le_sum
     intro j _
     simpa only [norm_mul,Complex.norm_conj,mul_assoc] using
       re_le_norm (conj (c i)*(c j*inner ℂ (v i) (v j)))
   _ ≤ _:= symmetric_kernel_quad_le s (fun i => ‖c i‖)
     (fun i j => ‖inner ℂ (v i) (v j)‖) (fun _ _ _ _ => norm_nonneg _)
     (fun i _ j _ => by rw [←inner_conj_symm,Complex.norm_conj])
lemma gram_large_sieve {ι E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
   (s:Finset ι) (v:ι→E) {B:ℝ} (hB:0≤B)
   (hrows:∀ i∈s,(∑ j∈s,‖inner ℂ (v i) (v j)‖)≤B) (x:E) :
   (∑ i∈s,‖inner ℂ (v i) x‖^2)≤B*‖x‖^2:= by
 let c:ι→ℂ:= fun i => inner ℂ (v i) x
 let y:E:= ∑ i∈s,c i • v i
 let A:ℝ:= ∑ i∈s,‖c i‖^2
 have hA:0≤A:= sum_nonneg (fun _ _ => sq_nonneg _)
 have hy:‖y‖^2≤B*A:= by
   apply (norm_sum_smul_sq_le_gram s v c).trans
   calc
     _ ≤ ∑ i∈s,‖c i‖^2*B:= sum_le_sum
       (fun i hi => mulLeft_le (hrows i hi) (sq_nonneg _))
     _ = B*A:= by rw [←sum_mul,mul_comm]
 have hxy:inner ℂ x y=(A:ℂ):= by
   simp only [y,inner_sum,inner_smul_right,A,Complex.ofReal_sum]
   apply sum_congr rfl
   intro i _
   change inner ℂ (v i) x*inner ℂ x (v i)=_
   rw [←inner_conj_symm x (v i)]
   simpa only [Complex.normSq_eq_norm_sq,c] using Complex.mul_conj (inner ℂ (v i) x)
 have hn:= norm_inner_le_norm (𝕜:=ℂ) x y
 rw [hxy,norm_real,norm_eq_absR,abs_of_nonneg hA] at hn
 have hn2:A^2≤‖x‖^2*‖y‖^2:= by nlinarith [norm_nonneg x,norm_nonneg y]
 have hprod:= mulLeft_le hy (sq_nonneg ‖x‖)
 change A≤B*‖x‖^2
 by_cases hA0:A=0
 · rw [hA0]
   exact mul_nonneg hB (sq_nonneg _)
 · apply le_of_mul_le_mul_right (a:= A) ?_ (lt_of_le_of_ne hA (Ne.symm hA0))
   calc
     A*A = A^2:= by ring
     _ ≤ _:= hn2.trans hprod
     _ = (B*‖x‖^2)*A:= by ring
def bvExp (x:ℝ):ℂ:= Complex.exp (Complex.I*(2*Real.pi*x:ℝ))
@[simp] lemma bvExp_zero:bvExp 0=1:= by simp [bvExp]
@[simp] lemma norm_bvExp (x:ℝ):‖bvExp x‖=1:= by simp [bvExp,Complex.norm_exp]
lemma bvExp_add (x y:ℝ):bvExp (x+y)=bvExp x*bvExp y:= by
 unfold bvExp
 rw [←Complex.exp_add]
 congr 1
 push_cast
 ring
lemma conj_bvExp (x:ℝ):conj (bvExp x)=bvExp (-x):= by
 unfold bvExp
 rw [←Complex.exp_conj]
 congr 1
 simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
 push_cast
 ring
lemma bvExp_nat_mul (n:ℕ) (x:ℝ):bvExp ((n:ℝ)*x)=bvExp x^n:= by
 unfold bvExp
 rw [←Complex.exp_nat_mul]
 congr 1
 push_cast
 ring
lemma bvExp_sub_one_lower {x:ℝ} (hx:|x|≤1/2) :
   4*|x|≤‖bvExp x-1‖:= by
 rw [bvExp,Complex.norm_exp_I_mul_ofReal_sub_one]
 have hs:|Real.pi*x|≤Real.pi/2:= by
   rw [abs_mul,abs_of_pos pi_pos]
   nlinarith [pi_pos]
 have h:= Real.mul_abs_le_abs_sin hs
 rw [abs_mul,abs_of_pos pi_pos] at h
 have hpi:Real.pi≠0:= ne_of_gt pi_pos
 have he:2/Real.pi*(Real.pi*|x|)=2*|x|:= by field_simp
 rw [he] at h
 have hid:2*Real.pi*x/2=Real.pi*x:= by ring
 rw [hid,norm_eq_absR,abs_mul,abs_of_pos (by norm_num:(0:ℝ)<2)]
 linarith
lemma exponential_sum_bound (N:ℕ) {x:ℝ} (hx:|x|≤1/2) (hx0:x≠0) :
   ‖∑ n∈rangeF N,bvExp ((n:ℝ)*x)‖≤1/(2*|x|):= by
 have ha:0 < |x|:= abs_pos.mpr hx0
 have hden:= bvExp_sub_one_lower hx
 have hn:0<‖bvExp x-1‖:= lt_of_lt_of_le (by positivity:0<4*|x|) hden
 have he:= geom_sum_mul (bvExp x) N
 have hnorm:= congrArg norm he
 rw [norm_mul] at hnorm
 have hu:‖bvExp x^N-1‖≤2:= by
   calc
     _ ≤ ‖bvExp x^N‖+‖(1:ℂ)‖:= norm_sub_le _ _
     _ = 2:= by simp [norm_pow]; norm_num
 have htimes:‖∑ n∈rangeF N,bvExp x^n‖*(4*|x|)≤2:= by exact (mulLeft_le hden (norm_nonneg _)).trans (hnorm.trans_le hu)
 simp_rw [bvExp_nat_mul]
 apply (le_div_iff₀ (by positivity:(0:ℝ)<2*|x|)).mpr
 nlinarith
lemma recip_sum_le_harm {ι:Type*} (s:Finset ι) (t:ι→ℝ) (D:ℕ)
   (ht:∀ i∈s,1≤t i ∧ t i≤D)
   (hsep:∀ i∈s,∀ j∈s,i≠j→1≤|t i-t j|) :
   (∑ i∈s,1/t i)≤(harmonic D:ℝ):= by
 classical
 let r:ι→ℕ:= fun i => ⌊t i⌋₊
 have hr:∀ i∈s,r i∈IccF 1 D:= by
   intro i hi
   exact memIccF.mpr ⟨le_floor (by simpa using (ht i hi).1),
     Nat.floor_le_of_le (ht i hi).2⟩
 have hinj:Set.InjOn r s:= by
   intro i hi j hj he
   by_contra hij
   have h:= hsep i hi j hj hij
   have hil:= floor_le (le_trans (by norm_num:(0:ℝ)≤1) (ht i hi).1)
   have hjl:= floor_le (le_trans (by norm_num:(0:ℝ)≤1) (ht j hj).1)
   have hiu:= lt_floor_add_one (t i)
   have hju:= lt_floor_add_one (t j)
   change ⌊t i⌋₊=⌊t j⌋₊ at he
   rw [he] at hil hiu
   rcases le_abs.mp h with h|h <;> linarith
 calc
   _ ≤ ∑ i∈s,1/(r i:ℝ):= by
     apply sum_le_sum
     intro i hi
     apply one_div_le_one_div_of_le
     · exact_mod_cast (memIccF.mp (hr i hi)).1
     · exact floor_le (le_trans (by norm_num:(0:ℝ)≤1) (ht i hi).1)
   _ = ∑ k∈s.image r,1/(k:ℝ):= (sum_image (f:= fun k:ℕ => (1:ℝ)/k) hinj).symm
   _ ≤ ∑ k∈IccF 1 D,1/(k:ℝ) :=
     sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hr)
       (fun _ _ _ => by positivity)
   _ = _:= by simp [harmonic_eq_sum_Icc]
lemma recip_sum_le_scaled_harm {ι:Type*} (s:Finset ι) (t:ι→ℝ)
   {D:ℕ} (hD:0<D) (ht:∀ i∈s,1/(D:ℝ)≤t i ∧ t i≤1)
   (hsep:∀ i∈s,∀ j∈s,i≠j→1/(D:ℝ)≤|t i-t j|) :
   (∑ i∈s,1/t i)≤(D:ℝ)*(harmonic D:ℝ):= by
 have hDr:0<(D:ℝ):= by exact_mod_cast hD
 have hh:= recip_sum_le_harm s (fun i => (D:ℝ)*t i) D
   (fun i hi => ⟨by have h:= mulLeft_le (ht i hi).1 hDr.le
                    field_simp at h
                    nlinarith,
     by nlinarith [(ht i hi).2]⟩)
   (fun i hi j hj hij => by
     rw [←mul_sub,abs_mul,abs_of_pos hDr]
     have h:= (div_le_iff₀ hDr).mp (hsep i hi j hj hij)
     nlinarith)
 have hm:= mulLeft_le hh hDr.le
 rw [mul_sum] at hm
 calc
   _ = ∑ i∈s,(D:ℝ)*(1/((D:ℝ)*t i)):= by
     apply sum_congr rfl
     intro i _
     field_simp
   _ ≤ _:= hm
@[simp] lemma bvExp_int (m:ℤ):bvExp m=1:= by
 unfold bvExp
 have he:Complex.I*((2*Real.pi*(m:ℝ):ℝ):ℂ)=(m:ℂ)*(2*Real.pi*Complex.I):= by
   push_cast
   ring
 rw [he,Complex.exp_int_mul,Complex.exp_two_pi_mul_I,one_zpow]
lemma bvExp_sub_int (x:ℝ) (m:ℤ):bvExp (x-m)=bvExp x:= by
 rw [sub_eq_add_neg,bvExp_add]
 have h:bvExp (-(m:ℝ))=1:= by simpa using bvExp_int (-m)
 rw [h,mul_one]
def bvCentered (x:ℝ):ℝ:= x-(⌊x+1/2⌋:ℤ)
lemma abs_bvCentered_le (x:ℝ):|bvCentered x|≤1/2:= by
 have hl:= Int.floor_le (x+1/2)
 have hu:= Int.lt_floor_add_one (x+1/2)
 dsimp [bvCentered]
 exact abs_le.mpr ⟨by linarith,by linarith⟩
lemma bvExp_centered (x:ℝ):bvExp (bvCentered x)=bvExp x:= bvExp_sub_int _ _
lemma exponential_sum_centered (N:ℕ) (x:ℝ) :
   (∑ n∈rangeF N,bvExp ((n:ℝ)*bvCentered x))=
     ∑ n∈rangeF N,bvExp ((n:ℝ)*x):= by
 simp_rw [bvExp_nat_mul,bvExp_centered]
lemma centered_difference_separated {ι:Type*} (s:Finset ι) (θ:ι→ℝ) {D:ℕ}
   (hsep:∀ i∈s,∀ j∈s,i≠j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
   (a:ℝ) {i j:ι} (hi:i∈s) (hj:j∈s) (hij:i≠j) :
   1/(D:ℝ)≤|bvCentered (θ i-a)-bvCentered (θ j-a)|:= by
 have h:= hsep i hi j hj hij (⌊θ i-a+1/2⌋-⌊θ j-a+1/2⌋)
 dsimp [bvCentered]
 convert h using 2
 push_cast
 ring
lemma exponential_kernel_row_bound {ι:Type*} (s:Finset ι) (θ:ι→ℝ)
   {D:ℕ} (hD:0<D)
   (hsep:∀ i∈s,∀ j∈s,i≠j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
   (N:ℕ) {i:ι} (hi:i∈s) :
   (∑ j∈s,‖∑ n∈rangeF N,bvExp ((n:ℝ)*(θ j-θ i))‖)≤
     (N:ℝ)+(D:ℝ)*(harmonic D:ℝ):= by
 classical
 let t:= s.erase i
 let r:= fun j => bvCentered (θ j-θ i)
 have hDr:0<(D:ℝ):= by exact_mod_cast hD
 have hr:∀ j∈t,1/(D:ℝ)≤|r j|:= by
   intro j hj
   rcases mem_eraseF.mp hj with ⟨hji,hjs⟩
   exact hsep j hjs i hi hji ⌊θ j-θ i+1/2⌋
 have hn:∀ j∈t,r j≠0:= by
   intro j hj hj0
   have h:= hr j hj
   rw [hj0,abs_zero] at h
   exact (not_le_of_gt (one_div_pos.mpr hDr)) h
 have hpair:∀ j∈t,∀ k∈t,j≠k→1/(D:ℝ)≤|r j-r k|:= by
   intro j hj k hk hjk
   exact centered_difference_separated s θ hsep (θ i)
     (Finset.mem_of_mem_erase hj) (Finset.mem_of_mem_erase hk) hjk
 have hhalf:∀ b:Bool,
     (∑ j∈t.filter (fun j => decide (0≤r j)=b),1/|r j|)≤(D:ℝ)*(harmonic D:ℝ):= by
   intro b
   apply recip_sum_le_scaled_harm _ _ hD
   · intro j hj
     exact ⟨hr j ((mem_filter.mp hj).1),(abs_bvCentered_le _).trans (by norm_num)⟩
   · intro j hj k hk hjk
     have h:= hpair j ((mem_filter.mp hj).1) k ((mem_filter.mp hk).1) hjk
     have hjb:= (mem_filter.mp hj).2
     have hkb:= (mem_filter.mp hk).2
     cases b <;> simp only [decide_eq_false_iff_not,decide_eq_true_eq,not_le] at hjb hkb
     · simpa only [abs_of_neg hjb,abs_of_neg hkb,neg_sub_neg,abs_sub_comm] using h
     · simpa only [abs_of_nonneg hjb,abs_of_nonneg hkb] using h
 have hrec:(∑ j∈t,1/|r j|)≤2*(D:ℝ)*(harmonic D:ℝ):= by
   have hp:= hhalf true
   have hm:= hhalf false
   simp only [decide_eq_true_eq,decide_eq_false_iff_not] at hp hm
   have he:= Finset.sum_filter_add_sum_filter_not t (fun j => 0≤r j) (fun j => 1/|r j|)
   linarith
 have hoff:(∑ j∈t,‖∑ n∈rangeF N,bvExp ((n:ℝ)*(θ j-θ i))‖)≤
     (D:ℝ)*(harmonic D:ℝ):= by
   calc
     _ ≤ ∑ j∈t,1/(2*|r j|):= by
       apply sum_le_sum
       intro j hj
       rw [←exponential_sum_centered]
       exact exponential_sum_bound N (abs_bvCentered_le _) (hn j hj)
     _ = (∑ j∈t,1/|r j|)/2:= by
       rw [sum_div]
       apply sum_congr rfl
       intro j _
       ring
     _ ≤ _:= by linarith
 rw [←Finset.sum_erase_add _ _ hi]
 have hd:‖∑ n∈rangeF N,bvExp ((n:ℝ)*(θ i-θ i))‖=(N:ℝ):= by simp
 rw [hd]
 linarith
def bvExponentialVector (N:ℕ) (θ:ℝ):EuclideanSpace ℂ (Fin N) :=
 WithLp.toLp 2 (fun n => bvExp (-((n:ℕ):ℝ)*θ))
lemma inner_bvExponentialVector (N:ℕ) (θ η:ℝ) :
   inner ℂ (bvExponentialVector N θ) (bvExponentialVector N η)=
     ∑ n∈rangeF N,bvExp ((n:ℝ)*(θ-η)):= by
 simp only [PiLp.inner_apply,RCLike.inner_apply,bvExponentialVector]
 simp_rw [mul_comm (bvExp _)]
 simp_rw [conj_bvExp,←bvExp_add]
 have he:∀ n:Fin N,-(-((n:ℕ):ℝ)*θ)+(-((n:ℕ):ℝ)*η)=((n:ℕ):ℝ)*(θ-η):= by
   intro n
   ring
 simp_rw [he]
 exact Fin.sum_univ_eq_sum_range (fun n:ℕ => bvExp ((n:ℝ)*(θ-η))) N
lemma inner_bvExponentialVector_coeffs (N:ℕ) (θ:ℝ) (a:Fin N→ℂ) :
   inner ℂ (bvExponentialVector N θ) (WithLp.toLp 2 a)=
     ∑ n:Fin N,a n*bvExp (((n:ℕ):ℝ)*θ):= by
 simp only [PiLp.inner_apply,RCLike.inner_apply,bvExponentialVector]
 apply sum_congr rfl
 intro n _
 rw [conj_bvExp]
 congr 2
 ring
lemma additive_large_sieve {ι:Type*} (s:Finset ι) (θ:ι→ℝ)
   {D:ℕ} (hD:0<D)
   (hsep:∀ i∈s,∀ j∈s,i≠j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
   (N:ℕ) (a:Fin N→ℂ) :
   (∑ i∈s,‖∑ n:Fin N,a n*bvExp (((n:ℕ):ℝ)*θ i)‖^2)≤
     ((N:ℝ)+(D:ℝ)*(harmonic D:ℝ))*(∑ n:Fin N,‖a n‖^2):= by
 have hH:0≤(harmonic D:ℝ):= by
   rw [harmonic_eq_sum_Icc,Rat.cast_sum]
   exact sum_nonneg (fun _ _ => by simp only [Rat.cast_inv,Rat.cast_natCast]; positivity)
 have hB:0≤(N:ℝ)+(D:ℝ)*(harmonic D:ℝ):= by positivity
 have hr:∀ i∈s,(∑ j∈s,‖inner ℂ (bvExponentialVector N (θ i))
     (bvExponentialVector N (θ j))‖)≤(N:ℝ)+(D:ℝ)*(harmonic D:ℝ):= by
   intro i hi
   simp_rw [inner_bvExponentialVector]
   have hh:= exponential_kernel_row_bound s (fun i => -θ i) hD
     (fun j hj k hk hjk m => by
       have h:= hsep j hj k hk hjk (-m)
       have he:-θ j- -θ k-(m:ℝ)=-(θ j-θ k-(-m:ℤ)):= by
         push_cast
         ring
       rw [he,abs_neg]
       exact h) N hi
   convert hh using 1
   apply sum_congr rfl
   intro j _
   congr 1
   apply sum_congr rfl
   intro n _
   congr 1
   ring
 have h:= gram_large_sieve s (fun i => bvExponentialVector N (θ i)) hB hr (WithLp.toLp 2 a)
 simpa only [inner_bvExponentialVector_coeffs,EuclideanSpace.norm_sq_eq,WithLp.ofLp_toLp] using h
lemma rat_abs_lower (r:ℚ) (hr:r≠0):1/(r.den:ℝ)≤|(r:ℝ)|:= by
 have hn:r.num≠0:= fun h => hr (Rat.zero_of_num_zero h)
 have ha:(1:ℝ)≤|(r.num:ℝ)|:= by exact_mod_cast Int.one_le_abs hn
 rw [Rat.cast_def,abs_div,abs_of_pos (by exact_mod_cast r.den_pos:(0:ℝ)<r.den)]
 exact divRight_le ha (cast_nonneg _)
lemma rational_frequency_separation {r t:ℚ} {Q:ℕ}
   (hr:0≤r ∧ r<1) (ht:0≤t ∧ t<1) (hrt:r≠t)
   (hrQ:r.den≤Q) (htQ:t.den≤Q) (m:ℤ) :
   1/((Q^2:ℕ):ℝ)≤|(r:ℝ)-(t:ℝ)-m|:= by
 have hu0:r-t-(m:ℚ)≠0:= by
   intro he
   have hm0:m=0:= by
     have hlo:(-1:ℚ)<(m:ℚ):= by linarith [hr.1,ht.2]
     have hup:(m:ℚ)<1:= by linarith [ht.1,hr.2]
     have h1:(-1:ℤ) < m:= by exact_mod_cast hlo
     have h2:m<1:= by exact_mod_cast hup
     omega
   simp only [hm0,Int.cast_zero,sub_zero,sub_eq_zero] at he
   exact hrt he
 have hd:(r-t-(m:ℚ)).den≤Q^2:= by
   rw [Rat.sub_intCast_den]
   calc
     _ ≤ r.den*t.den:= le_of_dvdN (mul_posN r.den_pos t.den_pos) (Rat.sub_den_dvd _ _)
     _ ≤ Q*Q:= Nat.mul_le_mul hrQ htQ
     _ = _:= by ring
 have hl:= rat_abs_lower (r-t-(m:ℚ)) hu0
 push_cast at hl
 exact (one_div_le_one_div_of_le
   (by exact_mod_cast (r-t-(m:ℚ)).den_pos:(0:ℝ)<(r-t-(m:ℚ)).den)
   (by exact_mod_cast hd)).trans hl
lemma rational_additive_large_sieve (s:Finset ℚ) {Q:ℕ} (hQ:0<Q)
   (hs:∀ r∈s,0≤r ∧ r<1 ∧ r.den≤Q) (N:ℕ) (a:Fin N→ℂ) :
   (∑ r∈s,‖∑ n:Fin N,a n*bvExp (((n:ℕ):ℝ)*(r:ℝ))‖^2)≤
     ((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖a n‖^2):= by
 have h:= additive_large_sieve s (fun r => (r:ℝ)) (pow_pos hQ 2)
   (fun r hr t ht hrt m => rational_frequency_separation
     ⟨(hs r hr).1,(hs r hr).2.1⟩ ⟨(hs t ht).1,(hs t ht).2.1⟩ hrt
     (hs r hr).2.2 (hs t ht).2.2 m) N a
 simpa only [cast_pow] using h
end PrimeGaps
end OAI
namespace OAI
namespace PrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
lemma conj_stdAddChar {q:ℕ} [NeZero q] (a:ZMod q) :
   conj (ZMod.stdAddChar a)=ZMod.stdAddChar (-a):= by
 rw [ZMod.stdAddChar_apply,ZMod.stdAddChar_apply,AddChar.map_neg_eq_inv]
 exact Circle.coe_inv_eq_conj (ZMod.toCircle a) |>.symm
lemma conj_gaussSum_eq_dft_inverse {q:ℕ} [NeZero q] (χ:DCh q) :
   conj (gaussSum χ ZMod.stdAddChar)=ZMod.dft (χ⁻¹:DCh q) 1:= by
 simp only [gaussSum,map_sum,map_mul,ZMod.dft_apply,smul_eq_mul,mul_one]
 apply sum_congr rfl
 intro a _
 rw [conj_stdAddChar]
 have h:conj (χ a)=(χ⁻¹) a:= MulChar.star_apply' χ a
 rw [h,mul_comm]
lemma prim_gauss_mul_conjugate {q:ℕ} [NeZero q] {χ:DCh q}
   (hχ:χ.IsPrimitive) :
   gaussSum χ ZMod.stdAddChar*conj (gaussSum χ ZMod.stdAddChar)=(q:ℂ):= by
 have hf:ZMod.dft χ=(fun k => χ⁻¹ (-k)*gaussSum χ ZMod.stdAddChar):= by
   funext k
   exact hχ.fourierTransform_eq_inv_mul_gaussSum k
 have hh:= congrFun (ZMod.dft_dft χ) (-1)
 rw [hf,ZMod.dft_mul_const,ZMod.dft_comp_neg] at hh
 change ZMod.dft (χ⁻¹:DCh q) (-(-1))*gaussSum χ ZMod.stdAddChar=_ at hh
 simp only [neg_neg,map_one,smul_eq_mul,mul_one] at hh
 rw [conj_gaussSum_eq_dft_inverse,mul_comm]
 exact hh
lemma prim_gauss_norm_sq {q:ℕ} [NeZero q] {χ:DCh q}
   (hχ:χ.IsPrimitive):‖gaussSum χ ZMod.stdAddChar‖^2=(q:ℝ):= by
 have h:= prim_gauss_mul_conjugate hχ
 rw [Complex.mul_conj,Complex.normSq_eq_norm_sq] at h
 exact_mod_cast h
def charUnitVector {q:ℕ} [NeZero q] (u:(ZMod q)ˣ) :
   EuclideanSpace ℂ (DCh q):= WithLp.toLp 2 (fun χ => χ u)
lemma conj_char_unit {q:ℕ} [NeZero q] (χ:DCh q) (u:(ZMod q)ˣ) :
   conj (χ u)=χ (u.val⁻¹):= by
 change star (χ (u:ZMod q))=_
 rw [MulChar.star_apply',MulChar.inv_apply,Ring.inverse_unit,ZMod.inv_coe_unit]
lemma inner_charUnitVector {q:ℕ} [NeZero q] (u v:(ZMod q)ˣ) :
   inner ℂ (charUnitVector u) (charUnitVector v)=if u=v then (q.totient:ℂ) else 0:= by
 classical
 simp only [PiLp.inner_apply,RCLike.inner_apply,charUnitVector]
 simp_rw [conj_char_unit]
 have he:(∑ χ:DCh q,χ v*χ (u.val⁻¹))=
     ∑ χ:DCh q,χ (u.val⁻¹)*χ v:= by
   apply sum_congr rfl
   intro χ _
   rw [mul_comm]
 rw [he,DirichletCharacter.sum_char_inv_mul_char_eq ℂ u.isUnit]
 simp only [Units.val_inj]
lemma char_transf_bound {q:ℕ} [NeZero q] (f:(ZMod q)ˣ→ℂ) :
   (∑ χ:DCh q,‖∑ u:(ZMod q)ˣ, f u*χ u‖^2)≤
     (q.totient:ℝ)*(∑ u:(ZMod q)ˣ,‖f u‖^2):= by
 classical
 have hv:∀ u:(ZMod q)ˣ,(∑ v:(ZMod q)ˣ,
     ‖inner ℂ (charUnitVector u) (charUnitVector v)‖)=(q.totient:ℝ):= by
   intro u
   simp only [inner_charUnitVector]
   simp_rw [apply_ite norm]
   simp
 have h:= norm_sum_smul_sq_le_gram univF (fun u:(ZMod q)ˣ => charUnitVector u) f
 simp_rw [hv] at h
 rw [←sum_mul,mul_comm] at h
 rw [EuclideanSpace.norm_sq_eq] at h
 simpa only [WithLp.ofLp_sum,WithLp.ofLp_smul,charUnitVector,Finset.sum_apply,Pi.smul_apply,
   smul_eq_mul] using h
def seqCharSum {q N:ℕ} (a:Fin N→ℂ) (χ:DCh q):ℂ :=
 ∑ n:Fin N,a n*χ ((n:ℕ):ZMod q)
def modFourier {q N:ℕ} [NeZero q] (a:Fin N→ℂ) (u:ZMod q):ℂ :=
 ∑ n:Fin N,a n*ZMod.stdAddChar (((n:ℕ):ZMod q)*u)
lemma prim_inverse {q:ℕ} {χ:DCh q} (hχ:χ.IsPrimitive) :
   (χ⁻¹).IsPrimitive:= by
 change (χ⁻¹).conductor=q
 rw [DirichletCharacter.conductor_inv]
 exact hχ
lemma multiply_sum_units {q:ℕ} [NeZero q] (χ:DCh q) (f:ZMod q→ℂ) :
   (∑ x:ZMod q,χ x*f x)=∑ u:(ZMod q)ˣ,χ u*f u:= by
 symm
 apply Fintype.sum_of_injective Units.val Units.val_injective
 · intro x hx
   have hu:¬IsUnit x:= by
     rintro ⟨u,rfl⟩
     exact hx ⟨u,rfl⟩
   rw [MulChar.map_nonunit _ hu,zero_mul]
 · intro u
   rfl
lemma prim_char_gauss_expansion {q N:ℕ} [NeZero q]
   (a:Fin N→ℂ) {χ:DCh q} (hχ:χ.IsPrimitive) :
   gaussSum (χ⁻¹) ZMod.stdAddChar*seqCharSum a χ=
     ∑ u:(ZMod q)ˣ,modFourier (q:=q) a (u:ZMod q)*(χ⁻¹) u:= by
 have hg (n:Fin N):= gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar
   (prim_inverse hχ) (((n:ℕ):ZMod q))
 simp only [inv_inv] at hg
 unfold seqCharSum
 rw [mul_sum]
 calc
   _ = ∑ n:Fin N,a n*gaussSum (χ⁻¹) (ZMod.stdAddChar.mulShift (((n:ℕ):ZMod q))):= by
     apply sum_congr rfl
     intro n _
     rw [hg]
     ring
   _ = ∑ x:ZMod q,(χ⁻¹) x*modFourier a x:= by
     simp only [gaussSum,AddChar.mulShift_apply,mul_sum,modFourier]
     rw [sum_comm]
     apply sum_congr rfl
     intro x _
     apply sum_congr rfl
     intro n _
     ring
   _ = ∑ u:(ZMod q)ˣ,(χ⁻¹) u*modFourier (q:=q) a (u:ZMod q):= multiply_sum_units _ _
   _ = _:= by
     apply sum_congr rfl
     intro u _
     rw [mul_comm]
lemma prim_char_energy_le {q N:ℕ} [NeZero q] (a:Fin N→ℂ) :
   (q:ℝ)/(q.totient:ℝ)*
       (∑ χ∈(univF:Finset (DCh q)).filter (fun χ => χ.IsPrimitive),
         ‖seqCharSum a χ‖^2)≤
     ∑ u:(ZMod q)ˣ,‖modFourier (q:=q) a (u:ZMod q)‖^2:= by
 classical
 have hφ:(0:ℝ)<q.totient:= by exact_mod_cast totient_pos.mpr (NeZero.pos q)
 have hs:(q:ℝ)*
       (∑ χ∈(univF:Finset (DCh q)).filter (fun χ => χ.IsPrimitive),
         ‖seqCharSum a χ‖^2)≤
     (q.totient:ℝ)*(∑ u:(ZMod q)ˣ,‖modFourier (q:=q) a (u:ZMod q)‖^2):= by
   rw [mul_sum]
   calc
     _ = ∑ χ∈(univF:Finset (DCh q)).filter (fun χ => χ.IsPrimitive),
         ‖∑ u:(ZMod q)ˣ,modFourier (q:=q) a (u:ZMod q)*(χ⁻¹) u‖^2:= by
       apply sum_congr rfl
       intro χ hχ
       have hp:= (mem_filter.mp hχ).2
       have h:= congrArg (fun z:ℂ => ‖z‖^2) (prim_char_gauss_expansion a hp)
       rwa [norm_mul,mul_pow,prim_gauss_norm_sq (prim_inverse hp)] at h
     _ ≤ ∑ χ:DCh q,‖∑ u:(ZMod q)ˣ,modFourier (q:=q) a (u:ZMod q)*(χ⁻¹) u‖^2 :=
       sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
     _ = ∑ χ:DCh q,‖∑ u:(ZMod q)ˣ,modFourier (q:=q) a (u:ZMod q)*χ u‖^2:= by
       exact Fintype.sum_bijective (fun χ:DCh q => χ⁻¹)
         inv_involutive.bijective _ _ (fun _ => rfl)
     _ ≤ _:= char_transf_bound _
 rw [div_mul_eq_mul_div]
 exact (div_le_iff₀ hφ).mpr (by simpa only [mul_comm] using hs)
def unitFrequency {q:ℕ} [NeZero q] (u:(ZMod q)ˣ):ℚ:= (u.val.val:ℚ)/q
lemma unitFrequency_den {q:ℕ} [NeZero q] (u:(ZMod q)ˣ):(unitFrequency u).den=q:= by
 have hc:Nat.Coprime u.val.val q:= (ZMod.isUnit_iff_coprime _ _).mp
   (by simpa only [ZMod.natCast_zmod_val] using u.isUnit)
 have he:unitFrequency u=Rat.divInt (u.val.val:ℤ) (q:ℤ):= by
   rw [Rat.divInt_eq_div]
   simp only [unitFrequency,Int.cast_natCast]
 rw [he,Rat.den_divInt]
 simp only [if_neg (Int.natCast_ne_zero.mpr (NeZero.ne q)), Int.natAbs_natCast,
   Int.gcd_natCast_natCast,hc.symm.gcd_eq_one,Nat.div_one]
lemma unitFrequency_bounds {q:ℕ} [NeZero q] (u:(ZMod q)ˣ) :
   0≤unitFrequency u ∧ unitFrequency u<1:= by
 have hq:(0:ℚ)<q:= by exact_mod_cast NeZero.pos q
 exact ⟨div_nonneg (cast_nonneg _) hq.le,(div_lt_one hq).mpr (by exact_mod_cast ZMod.val_lt u.val)⟩
def fareyFrequency {Q:ℕ} (x:Σ q:Fin Q,(ZMod (q.val+1))ˣ):ℚ:= unitFrequency x.2
lemma fareyFrequency_injective (Q:ℕ) :
   Injective (fareyFrequency (Q:=Q)):= by
 rintro ⟨q,u⟩ ⟨r,v⟩ he
 have hd:= congrArg Rat.den he
 simp only [fareyFrequency,unitFrequency_den] at hd
 have hqr:q=r:= Fin.ext (by omega)
 subst r
 have hv:u=v:= by
   apply Units.val_injective
   apply ZMod.val_injective
   change (u.val.val:ℚ)/(q.val+1:ℕ)=(v.val.val:ℚ)/(q.val+1:ℕ) at he
   have hq:((q.val+1:ℕ):ℚ)≠0:= by positivity
   have he':= (div_left_inj' hq).mp he
   exact_mod_cast he'
 subst v
 rfl
lemma modularFourierSum_eq_bvExp {q N:ℕ} [NeZero q] (a:Fin N→ℂ) (u:(ZMod q)ˣ) :
   modFourier (q:=q) a (u:ZMod q)=
     ∑ n:Fin N,a n*bvExp (((n:ℕ):ℝ)*(unitFrequency u:ℝ)):= by
 unfold modFourier
 apply sum_congr rfl
 intro n _
 congr 1
 have he:(((n:ℕ)*u.val.val:ℕ):ZMod q)=((n:ℕ):ZMod q)*(u:ZMod q):= by simp
 rw [←he]
 have hh:= ZMod.stdAddChar_coe (N:=q) (((n:ℕ)*u.val.val:ℕ):ℤ)
 simp only [Int.cast_natCast] at hh
 rw [hh]
 unfold bvExp unitFrequency
 push_cast
 congr 1
 ring
lemma multiplicative_large_sieve (Q N:ℕ) (a:Fin N→ℂ) :
   (∑ q:Fin Q,((q.val+1:ℕ):ℝ)/((q.val+1).totient:ℝ)*
     (∑ χ∈(univF:Finset (DCh (q.val+1))).filter (fun χ => χ.IsPrimitive),
       ‖seqCharSum a χ‖^2))≤
     ((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖a n‖^2):= by
 classical
 by_cases hQ:Q=0
 · subst Q
   simp only [Finset.univ_eq_empty,Finset.sum_empty,cast_zero,zero_pow (by decide:2≠0),
     zero_mul,add_zero]
   positivity
 have hQpos:0<Q:= pos_of_ne_zeroN hQ
 let s:Finset ℚ:= univF.image (fareyFrequency (Q:=Q))
 have hs:∀ r∈s,0≤r ∧ r<1 ∧ r.den≤Q:= by
   intro r hr
   obtain ⟨⟨q,u⟩,_,rfl⟩:= mem_imageF.mp hr
   exact ⟨(unitFrequency_bounds u).1,(unitFrequency_bounds u).2,by
     rw [fareyFrequency,unitFrequency_den]
     omega⟩
 calc
   _ ≤ ∑ q:Fin Q,∑ u:(ZMod (q.val+1))ˣ,‖modFourier (q:=q.val+1) a (u:ZMod (q.val+1))‖^2 :=
     sum_le_sum (fun _ _ => prim_char_energy_le a)
   _ = ∑ r∈s,‖∑ n:Fin N,a n*bvExp (((n:ℕ):ℝ)*(r:ℝ))‖^2:= by
     dsimp only [s]
     rw [sum_image (fareyFrequency_injective Q).injOn,Fintype.sum_sigma]
     apply sum_congr rfl
     intro q _
     apply sum_congr rfl
     intro u _
     rw [modularFourierSum_eq_bvExp]
     rfl
   _ ≤ _:= rational_additive_large_sieve s hQpos hs N a
lemma wted_sum_mul_sq_le {ι:Type*} (s:Finset ι) (w f g:ι→ℝ)
   (hw:∀ i∈s,0≤w i) :
   (∑ i∈s,w i*(f i*g i))^2≤(∑ i∈s,w i*f i^2)*(∑ i∈s,w i*g i^2):= by
 apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
 · intro i hi
   exact mul_nonneg (hw i hi) (sq_nonneg _)
 · intro i hi
   exact mul_nonneg (hw i hi) (sq_nonneg _)
 · intro i _
   exact le_of_eq (by ring)
def primMean (Q:ℕ)
   (f:(q:Fin Q)→DCh (q.val+1)→ℝ):ℝ :=
 ∑ q:Fin Q,((q.val+1:ℕ):ℝ)/((q.val+1).totient:ℝ)*
   ∑ χ∈(univF:Finset (DCh (q.val+1))).filter (fun χ=>χ.IsPrimitive),f q χ
lemma primCharMean_nonneg {Q:ℕ}
   (f:(q:Fin Q)→DCh (q.val+1)→ℝ)
   (hf:∀ q χ,0≤f q χ):0≤primMean Q f:= by
 apply sum_nonneg
 intro q _
 exact mul_nonneg (by positivity) (sum_nonneg (fun χ _ => hf q χ))
lemma primCharMean_cauchy {Q:ℕ}
   (f g:(q:Fin Q)→DCh (q.val+1)→ℝ) :
   (primMean Q (fun q χ=>f q χ*g q χ))^2≤
     primMean Q (fun q χ=>f q χ^2)*
     primMean Q (fun q χ=>g q χ^2):= by
 classical
 let w:(Σ q:Fin Q,DCh (q.val+1))→ℝ:= fun x =>
   if x.2.IsPrimitive then ((x.1.val+1:ℕ):ℝ)/((x.1.val+1).totient:ℝ) else 0
 have hw (x:Σ q:Fin Q,DCh (q.val+1)):0≤w x:= by
   dsimp [w]
   split <;> positivity
 have hsum (a:(q:Fin Q)→DCh (q.val+1)→ℝ) :
     (∑ x:Σ q:Fin Q,DCh (q.val+1),w x*a x.1 x.2)=
       primMean Q a:= by
   rw [Fintype.sum_sigma]
   unfold primMean
   apply sum_congr rfl
   intro q _
   rw [mul_sum,sum_filter]
   apply sum_congr rfl
   intro χ _
   dsimp [w]
   split <;> simp_all
 have h:=wted_sum_mul_sq_le univF w (fun x=>f x.1 x.2) (fun x=>g x.1 x.2)
   (fun x _ => hw x)
 rw [←hsum (fun q χ=>f q χ*g q χ),←hsum (fun q χ=>f q χ^2),
   ←hsum (fun q χ=>g q χ^2)]
 exact h
lemma bilinear_multiplicative_large_sieve (Q M N:ℕ) (a:Fin M→ℂ) (b:Fin N→ℂ) :
   (primMean Q (fun _ χ=>‖seqCharSum a χ*seqCharSum b χ‖))^2≤
     (((M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ m:Fin M,‖a m‖^2))*
     (((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖b n‖^2)):= by
 have h:=primCharMean_cauchy (Q:=Q)
   (fun _ χ=>‖seqCharSum a χ‖) (fun _ χ=>‖seqCharSum b χ‖)
 simp only [norm_mul]
 exact h.trans (mul_le_mul (multiplicative_large_sieve Q M a) (multiplicative_large_sieve Q N b)
   (primCharMean_nonneg _ (fun _ _ => sq_nonneg _))
   ((primCharMean_nonneg _ (fun _ _ => sq_nonneg _)).trans (multiplicative_large_sieve Q M a)))
lemma exponential_kernel_offdiagonal_bound {ι:Type*} [DecidableEq ι] (s:Finset ι) (θ:ι→ℝ)
   {D:ℕ} (hD:0<D)
   (hsep:∀ i∈s,∀ j∈s,i≠j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
   (N:ℕ) {i:ι} (hi:i∈s) :
   (∑ j∈s.erase i,‖∑ n∈rangeF N,bvExp ((n:ℝ)*(θ j-θ i))‖)≤
     (D:ℝ)*(harmonic D:ℝ):= by
 have h:=exponential_kernel_row_bound s θ hD hsep N hi
 rw [←Finset.sum_erase_add _ _ hi] at h
 have hd:‖∑ n∈rangeF N,bvExp ((n:ℝ)*(θ i-θ i))‖=(N:ℝ):= by simp
 rw [hd] at h
 linarith
lemma residue_frequency_separation {q:ℕ} [NeZero q] {a b:ZMod q}
   (hab:a≠b) (m:ℤ) :
   1/(q:ℝ)≤|(a.val:ℝ)/q-(b.val:ℝ)/q-m|:= by
 have hz:(a.val:ℤ)-(b.val:ℤ)-m*(q:ℤ)≠0:= by
   intro he
   have h:=congrArg (fun t:ℤ => (t:ZMod q)) he
   simp only [Int.cast_sub,Int.cast_natCast,Int.cast_mul,ZMod.natCast_self,mul_zero,
     sub_zero,Int.cast_zero,ZMod.natCast_zmod_val] at h
   exact hab (sub_eq_zero.mp h)
 have hnum:(1:ℝ)≤|(((a.val:ℤ)-(b.val:ℤ)-m*(q:ℤ)):ℝ)|:= by exact_mod_cast Int.one_le_abs hz
 have hq:(0:ℝ)<q:= by exact_mod_cast NeZero.pos q
 have he:(a.val:ℝ)/q-(b.val:ℝ)/q-m=
     ((((a.val:ℤ)-(b.val:ℤ)-m*(q:ℤ)):ℤ):ℝ)/(q:ℝ):= by
   push_cast
   field_simp
 rw [he,abs_div,abs_of_pos hq]
 simpa only [Int.cast_sub,Int.cast_mul,Int.cast_natCast] using
   divRight_le hnum hq.le
lemma modularFourierSum_one {q N:ℕ} [NeZero q] (u:ZMod q) :
   modFourier (q:=q) (fun _:Fin N=>1) u=
     ∑ n∈rangeF N,bvExp ((n:ℝ)*((u.val:ℝ)/q)):= by
 unfold modFourier
 rw [←Fin.sum_univ_eq_sum_range]
 apply sum_congr rfl
 intro n _
 rw [one_mul]
 have he:(((n:ℕ)*u.val:ℕ):ZMod q)=((n:ℕ):ZMod q)*u:= by simp
 rw [←he]
 have hh:=ZMod.stdAddChar_coe (N:=q) (((n:ℕ)*u.val:ℕ):ℤ)
 simp only [Int.cast_natCast] at hh
 rw [hh]
 unfold bvExp
 push_cast
 congr 1
 ring
lemma prim_polya_vinogradov {q:ℕ} (hq:1<q) {χ:DCh q}
   (hχ:χ.IsPrimitive) (N:ℕ) :
   ‖∑ n:Fin N,χ ((n:ℕ):ZMod q)‖≤ sqrtR q*(harmonic q:ℝ):= by
 classical
 let:NeZero q:= ⟨by omega⟩
 let:Fact (1<q):= ⟨hq⟩
 let θ:ZMod q→ℝ:= fun x=>(x.val:ℝ)/q
 let f:ZMod q→ℝ:= fun u=>‖∑ n∈rangeF N,bvExp ((n:ℝ)*θ u)‖
 have hr:(∑ u∈(univF:Finset (ZMod q)).erase 0,f u)≤(q:ℝ)*(harmonic q:ℝ):= by
   have h:=exponential_kernel_offdiagonal_bound univF θ (by omega:0<q)
     (fun _ _ _ _ hne m => residue_frequency_separation hne m) N (mem_univF (0:ZMod q))
   simpa only [θ,ZMod.val_zero,cast_zero,zero_div,sub_zero,f] using h
 have hu:univF.image (fun u:(ZMod q)ˣ=>(u:ZMod q))⊆(univF:Finset (ZMod q)).erase 0:= by
   intro x hx
   obtain ⟨u,_,rfl⟩:=mem_imageF.mp hx
   exact mem_eraseF.mpr ⟨Units.ne_zero u,mem_univF _⟩
 have hg:=prim_char_gauss_expansion (fun _:Fin N=>1) hχ
 have hnorm:‖gaussSum (χ⁻¹) ZMod.stdAddChar‖*
     ‖∑ n:Fin N,χ ((n:ℕ):ZMod q)‖≤(q:ℝ)*(harmonic q:ℝ):= by
   calc
     _ = ‖∑ u:(ZMod q)ˣ,modFourier (q:=q) (fun _:Fin N=>1) (u:ZMod q)*(χ⁻¹) u‖:= by
       simpa only [norm_mul,seqCharSum,one_mul] using congrArg norm hg
     _ ≤ ∑ u:(ZMod q)ˣ,‖modFourier (q:=q) (fun _:Fin N=>1) (u:ZMod q)*(χ⁻¹) u‖:= norm_sum_le _ _
     _ ≤ ∑ u:(ZMod q)ˣ,f (u:ZMod q):= by
       apply sum_le_sum
       intro u _
       rw [norm_mul,modularFourierSum_one]
       exact mul_le_of_le_one_right (norm_nonneg _) ((χ⁻¹).norm_le_one _)
     _ = ∑ x∈univF.image (fun u:(ZMod q)ˣ=>(u:ZMod q)),f x:= by rw [sum_image Units.val_injective.injOn]
     _ ≤ ∑ x∈(univF:Finset (ZMod q)).erase 0,f x :=
       sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => norm_nonneg _)
     _ ≤ _:= hr
 have hgn:‖gaussSum (χ⁻¹) ZMod.stdAddChar‖=sqrtR q:= by
   have hs:=prim_gauss_norm_sq (prim_inverse hχ)
   rw [←hs,Real.sqrt_sq (norm_nonneg _)]
 rw [hgn] at hnorm
 have hsq:(sqrtR (q:ℝ))^2=(q:ℝ):= sq_sqrt (cast_nonneg _)
 have hpos:0<sqrtR (q:ℝ):= Real.sqrt_pos.mpr (by exact_mod_cast (show 0<q by omega))
 have he:(q:ℝ)*(harmonic q:ℝ)=sqrtR q*(sqrtR q*(harmonic q:ℝ)):= by
   calc
     _ = (sqrtR (q:ℝ))^2*(harmonic q:ℝ):= by rw [hsq]
     _ = _:= by ring
 rw [he] at hnorm
 exact (mul_le_mul_iff_right₀ hpos).mp hnorm
end PrimeGaps
end OAI
namespace OAI
namespace PrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
lemma monotone_wted_prefix_bound (g:ℕ→ℂ) (w:ℕ→ℝ) (hw:Monotone w)
   (hw0:0≤w 0) {B:ℝ} (hB:0≤B) (N:ℕ)
   (hg:∀ n≤N,‖∑ i∈rangeF n,g i‖≤B) :
   ‖∑ i∈rangeF N,(w i:ℂ)*g i‖≤2*w (N-1)*B:= by
 have hwpos (n:ℕ):0≤w n:= hw0.trans (hw (zero_leN n))
 have hd (n:ℕ):0≤w (n+1)-w n:= sub_nonneg.mpr (hw (by omega))
 have he:=Finset.sum_range_by_parts w g N
 simp only [real_smul] at he
 rw [he]
 calc
   _ ≤ ‖(w (N-1):ℂ)*(∑ i∈rangeF N,g i)‖+
       ‖∑ i∈rangeF (N-1),((w (i+1)-w i:ℝ):ℂ)*(∑ j∈rangeF (i+1),g j)‖:= norm_sub_le _ _
   _ ≤ w (N-1)*B+(∑ i∈rangeF (N-1),(w (i+1)-w i)*B):= by
     apply add_le_add
     · rw [norm_mul,norm_real,norm_eq_absR,abs_of_nonneg (hwpos _)]
       exact mulLeft_le (hg N le_rfl) (hwpos _)
     · refine (norm_sum_le _ _).trans (sum_le_sum ?_)
       intro i hi
       rw [norm_mul,norm_real,norm_eq_absR,abs_of_nonneg (hd _)]
       exact mulLeft_le (hg (i+1) (by have h:=mem_rangeF.mp hi; omega)) (hd _)
   _ = w (N-1)*B+(w (N-1)-w 0)*B:= by rw [←sum_mul,Finset.sum_range_sub]
   _ ≤ _:= by nlinarith
lemma logN_mono:Monotone (fun n:ℕ=>realLog n):= by
 intro n m hnm
 by_cases hn:n=0
 · subst n
   simp only [cast_zero,Real.log_zero]
   by_cases hm:m=0
   · simp [hm]
   · exact log_nonnegR (by exact_mod_cast one_le_iff_ne_zeroN.mpr hm)
 · exact log_le_log (by exact_mod_cast pos_of_ne_zeroN hn) (by exact_mod_cast hnm)
lemma prim_log_char_bound {q:ℕ} (hq:1<q) {χ:DCh q}
   (hχ:χ.IsPrimitive) (N:ℕ) :
   ‖∑ n∈rangeF N,(realLog n:ℂ)*χ (n:ZMod q)‖≤
     2*realLog N*(sqrtR q*(harmonic q:ℝ)):= by
 have hH:0≤(harmonic q:ℝ):= by exact_mod_cast (harmonic_pos (by omega:q≠0)).le
 have hB:0≤ sqrtR q*(harmonic q:ℝ):= mul_nonneg (sqrt_nonneg _) hH
 have h:=monotone_wted_prefix_bound (fun n=>χ (n:ZMod q)) (fun n:ℕ=>realLog n)
   logN_mono (by simp) hB N (fun n _ => by
     rw [←Fin.sum_univ_eq_sum_range (fun i:ℕ=>χ (i:ZMod q)) n]
     exact prim_polya_vinogradov hq hχ n)
 exact h.trans (mulRight_le
   (mulLeft_le (logN_mono (sub_leN N 1)) (by norm_num)) hB)
lemma prim_typeI_log_bound {q:ℕ} (hq:1<q) {χ:DCh q}
   (hχ:χ.IsPrimitive) (X D:ℕ) (a:ℕ→ℂ) :
   ‖∑ d∈IccF 1 D,a d*χ (d:ZMod q)*
     (∑ n∈rangeF (X/d+1),(realLog n:ℂ)*χ (n:ZMod q))‖≤
     (∑ d∈IccF 1 D,‖a d‖)*
       (2*realLog (X+1:ℕ)*(sqrtR q*(harmonic q:ℝ))):= by
 calc
   _ ≤ ∑ d∈IccF 1 D,‖a d*χ (d:ZMod q)*
     (∑ n∈rangeF (X/d+1),(realLog n:ℂ)*χ (n:ZMod q))‖:= norm_sum_le _ _
   _ ≤ ∑ d∈IccF 1 D,‖a d‖*(2*realLog (X+1:ℕ)*(sqrtR q*(harmonic q:ℝ))):= by
     apply sum_le_sum
     intro d _
     rw [norm_mul,norm_mul]
     apply mul_le_mul
     · exact mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)
     · exact (prim_log_char_bound hq hχ _).trans
         (mulRight_le
           (mulLeft_le (logN_mono (add_le_add_rightN (div_le_selfN X d) 1)) (by norm_num))
           (mul_nonneg (sqrt_nonneg _) (by exact_mod_cast (harmonic_pos (by omega:q≠0)).le)))
     · exact norm_nonneg _
     · exact norm_nonneg _
   _ = _:= by rw [sum_mul]
lemma prim_typeI_bound {q:ℕ} (hq:1<q) {χ:DCh q}
   (hχ:χ.IsPrimitive) (X D:ℕ) (a:ℕ→ℂ) :
   ‖∑ d∈IccF 1 D,a d*χ (d:ZMod q)*
     (∑ n∈rangeF (X/d+1),χ (n:ZMod q))‖≤
     (∑ d∈IccF 1 D,‖a d‖)*(sqrtR q*(harmonic q:ℝ)):= by
 calc
   _ ≤ ∑ d∈IccF 1 D,‖a d*χ (d:ZMod q)*
     (∑ n∈rangeF (X/d+1),χ (n:ZMod q))‖:= norm_sum_le _ _
   _ ≤ ∑ d∈IccF 1 D,‖a d‖*(sqrtR q*(harmonic q:ℝ)):= by
     apply sum_le_sum
     intro d _
     rw [norm_mul,norm_mul]
     apply mul_le_mul
     · exact mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)
     · rw [←Fin.sum_univ_eq_sum_range (fun i:ℕ=>χ (i:ZMod q)) (X/d+1)]
       exact prim_polya_vinogradov hq hχ (X/d+1)
     · exact norm_nonneg _
     · exact norm_nonneg _
   _ = _:= by rw [sum_mul]
def seqSize {N:ℕ} (a:Fin N→ℂ):ℝ :=
 sqrtR (∑ n:Fin N,‖a n‖^2)
lemma seqSize_nonneg {N:ℕ} (a:Fin N→ℂ):0 ≤ seqSize a:= sqrt_nonneg _
lemma seqSize_sq {N:ℕ} (a:Fin N→ℂ) :
   seqSize a^2=∑ n:Fin N,‖a n‖^2:= sq_sqrt (sum_nonneg (fun _ _=>sq_nonneg _))
def seqMask {N:ℕ} (p:Fin N→Prop) (a:Fin N→ℂ):Fin N→ℂ :=
 fun n=>if p n then a n else 0
lemma seqMask_size_le {N:ℕ} (p:Fin N→Prop) (a:Fin N→ℂ) :
   seqSize (seqMask p a) ≤ seqSize a:= by
 apply sqrt_le_sqrt
 apply sum_le_sum
 intro n _
 dsimp [seqMask]
 split <;> simp
lemma seqMask_size_partition {N:ℕ} (p:Fin N→Prop) (a:Fin N→ℂ) :
   seqSize (seqMask p a)^2+seqSize (seqMask (fun n=>¬p n) a)^2=
     seqSize a^2:= by
 rw [seqSize_sq,seqSize_sq,seqSize_sq,←sum_add_distrib]
 apply sum_congr rfl
 intro n _
 by_cases h:p n <;> simp [seqMask,h]
lemma seqMask_cauchy {M N:ℕ} (p:Fin M→Prop) (r:Fin N→Prop)
   (a:Fin M→ℂ) (b:Fin N→ℂ) :
   seqSize (seqMask p a)*seqSize (seqMask r b)+
     seqSize (seqMask (fun m=>¬p m) a)*seqSize (seqMask (fun n=>¬r n) b) ≤
     seqSize a*seqSize b:= by
 have h:=Finset.sum_mul_sq_le_sq_mul_sq (univF:Finset Bool)
   (fun z=>if z then seqSize (seqMask p a) else seqSize (seqMask (fun m=>¬p m) a))
   (fun z=>if z then seqSize (seqMask r b) else seqSize (seqMask (fun n=>¬r n) b))
 simp at h
 rw [seqMask_size_partition,seqMask_size_partition,←mul_pow] at h
 exact (sq_le_sq₀ (add_nonneg (mul_nonneg (seqSize_nonneg _) (seqSize_nonneg _))
   (mul_nonneg (seqSize_nonneg _) (seqSize_nonneg _))) (mul_nonneg (seqSize_nonneg a) (seqSize_nonneg b))).mp h
def bilinearC (Q M N:ℕ):ℝ :=
 sqrtR ((M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*
   sqrtR ((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))
lemma sieveBilinearConst_nonneg (Q M N:ℕ):0 ≤ bilinearC Q M N:= by
 unfold bilinearC
 positivity
lemma bilinear_prim_mean_le (Q M N:ℕ) (a:Fin M→ℂ) (b:Fin N→ℂ) :
   primMean Q (fun _ χ=>‖seqCharSum a χ*seqCharSum b χ‖) ≤
     bilinearC Q M N*seqSize a*seqSize b:= by
 have h:=bilinear_multiplicative_large_sieve Q M N a b
 have hH:0 ≤ (harmonic (Q^2):ℝ):= by
   by_cases hh:Q=0
   · simp [hh]
   · exact_mod_cast (harmonic_pos (pow_ne_zero 2 hh)).le
 have hM:0 ≤ (M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ):= by positivity
 have hN:0 ≤ (N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ):= by positivity
 have he:(bilinearC Q M N*seqSize a*seqSize b)^2=
     (((M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ m:Fin M,‖a m‖^2))*
     (((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖b n‖^2)):= by
   rw [mul_pow,mul_pow,seqSize_sq,seqSize_sq]
   unfold bilinearC
   rw [mul_pow,sq_sqrt hM,sq_sqrt hN]
   ring
 rw [←he] at h
 exact (sq_le_sq₀ (primCharMean_nonneg _ (fun _ _=>norm_nonneg _))
   (mul_nonneg (mul_nonneg (sieveBilinearConst_nonneg _ _ _) (seqSize_nonneg _))
     (seqSize_nonneg _))).mp h
lemma primCharMean_mono {Q:ℕ}
   {f g:(q:Fin Q)→DCh (q.val+1)→ℝ}
   (h:∀ q χ,f q χ ≤ g q χ):primMean Q f ≤ primMean Q g:= by
 apply sum_le_sum
 intro q _
 exact mulLeft_le (sum_le_sum (fun χ _=>h q χ)) (by positivity)
lemma primCharMean_add {Q:ℕ}
   (f g:(q:Fin Q)→DCh (q.val+1)→ℝ) :
   primMean Q (fun q χ=>f q χ+g q χ)=
     primMean Q f+primMean Q g:= by
 simp only [primMean,sum_add_distrib,mul_add]
def triCharSum {q M N:ℕ} (a:Fin M→ℂ) (b:Fin N→ℂ)
   (t:Fin M→ℕ) (χ:DCh q):ℂ :=
 ∑ m:Fin M,∑ n:Fin N,if n.val<t m then a m*b n*χ (m.val:ZMod q)*χ (n.val:ZMod q) else 0
lemma triCharSum_split {q M N:ℕ} (a:Fin M→ℂ) (b:Fin N→ℂ)
   (t:Fin M→ℕ) (χ:DCh q) (H:ℕ) :
   triCharSum a b t χ=
     triCharSum (seqMask (fun m=>t m ≤ H) a) (seqMask (fun n=>n.val<H) b) t χ+
     seqCharSum (seqMask (fun m=>¬t m ≤ H) a) χ*
       seqCharSum (seqMask (fun n=>n.val<H) b) χ+
     triCharSum (seqMask (fun m=>¬t m ≤ H) a) (seqMask (fun n=>¬n.val<H) b) t χ:= by
 unfold triCharSum seqCharSum
 rw [sum_mul]
 simp only [mul_sum,←sum_add_distrib]
 apply sum_congr rfl
 intro m _
 apply sum_congr rfl
 intro n _
 by_cases hm:t m ≤ H <;> by_cases hn:n.val<H <;> by_cases ht:n.val<t m <;>
   simp [seqMask,hm,hn,ht] <;> (try omega) ; ring
lemma triCharSum_single {q M N L:ℕ} (a:Fin M→ℂ) (b:Fin N→ℂ)
   (t:Fin M→ℕ) (χ:DCh q) (hb:∀ n,b n≠0→n.val=L) :
   triCharSum a b t χ=
     seqCharSum (seqMask (fun m=>L<t m) a) χ*seqCharSum b χ:= by
 unfold triCharSum seqCharSum
 rw [sum_mul]
 simp only [mul_sum]
 apply sum_congr rfl
 intro m _
 apply sum_congr rfl
 intro n _
 by_cases hn:b n=0
 · simp [hn,seqMask]
 · have he:=hb n hn
   by_cases ht:L<t m <;> simp [seqMask,he,ht] ; ring
lemma tri_prim_mean_dyadic (Q M N k L:ℕ) (a:Fin M→ℂ) (b:Fin N→ℂ)
   (t:Fin M→ℕ) (hb:∀ n,b n≠0→L ≤ n.val ∧ n.val<L+2^k) :
   primMean Q (fun _ χ=>‖triCharSum a b t χ‖) ≤
     ((k:ℝ)+1)*bilinearC Q M N*seqSize a*seqSize b:= by
 induction k generalizing L a b with
 | zero =>
   have he (q:Fin Q) (χ:DCh (q.val+1)) :=
     triCharSum_single a b t χ (fun n hn=>by have h:=hb n hn; simpa using (by omega:n.val=L))
   simp only [he,cast_zero,zero_add,one_mul]
   exact (bilinear_prim_mean_le Q M N _ _).trans
     (mulRight_le
       (mulLeft_le (seqMask_size_le _ _) (sieveBilinearConst_nonneg _ _ _))
       (seqSize_nonneg _))
 | succ k ih =>
   let H:=L+2^k
   let p:Fin M→Prop:= fun m=>t m ≤ H
   let r:Fin N→Prop:= fun n=>n.val<H
   let a₀:=seqMask p a
   let a₁:=seqMask (fun m=>¬p m) a
   let b₀:=seqMask r b
   let b₁:=seqMask (fun n=>¬r n) b
   have hb₀:∀ n,b₀ n≠0→L ≤ n.val ∧ n.val<L+2^k:= by
     intro n hn
     have hn':b n≠0 ∧ n.val<H:= by
       dsimp [b₀,seqMask,r] at hn
       split at hn <;> simp_all
     exact ⟨(hb n hn'.1).1,hn'.2⟩
   have hb₁:∀ n,b₁ n≠0→H ≤ n.val ∧ n.val<H+2^k:= by
     intro n hn
     have hn':b n≠0 ∧ ¬n.val<H:= by
       dsimp [b₁,seqMask,r] at hn
       split at hn <;> simp_all
     have h:=hb n hn'.1
     simp only [pow_succ] at h
     dsimp [H]
     omega
   have hsplit:= primCharMean_mono (Q:=Q)
     (f:=fun _ χ=>‖triCharSum a b t χ‖)
     (g:=fun _ χ=>‖triCharSum a₀ b₀ t χ‖+
       ‖seqCharSum a₁ χ*seqCharSum b₀ χ‖+
       ‖triCharSum a₁ b₁ t χ‖) (fun _ χ=>by
         rw [triCharSum_split a b t χ H]
         exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _))
   rw [primCharMean_add,primCharMean_add] at hsplit
   have h0:=ih L a₀ b₀ hb₀
   have h1:=ih H a₁ b₁ hb₁
   have hR:=bilinear_prim_mean_le Q M N a₁ b₀
   have hpair:=seqMask_cauchy p r a b
   have hcross:seqSize a₁*seqSize b₀ ≤ seqSize a*seqSize b :=
     mul_le_mul (seqMask_size_le _ _) (seqMask_size_le _ _)
       (seqSize_nonneg _) (seqSize_nonneg _)
   have hC:=sieveBilinearConst_nonneg Q M N
   have hk:0 ≤ (k:ℝ)+1:= by positivity
   have hp:=mulLeft_le hpair (mul_nonneg hk hC)
   have hc:=mulLeft_le hcross hC
   change seqSize a₀*seqSize b₀+seqSize a₁*seqSize b₁ ≤ _ at hpair
   change ((k:ℝ)+1)*bilinearC Q M N*
     (seqSize a₀*seqSize b₀+seqSize a₁*seqSize b₁) ≤ _ at hp
   push_cast
   nlinarith only [hsplit,h0,h1,hR,hp,hc]
lemma tri_prim_mean_le (Q M N k:ℕ) (hk:N ≤ 2^k)
   (a:Fin M→ℂ) (b:Fin N→ℂ) (t:Fin M→ℕ) :
   primMean Q (fun _ χ=>‖triCharSum a b t χ‖) ≤
     ((k:ℝ)+1)*bilinearC Q M N*seqSize a*seqSize b:= by
 apply tri_prim_mean_dyadic Q M N k 0 a b t
 intro n _
 exact ⟨zero_leN _,by simpa only [zero_add] using n.isLt.trans_le hk⟩
lemma sum_divsAntidiagonal_hyperbola (X:ℕ) (F:ℕ→ℕ→ℂ) :
   (∑ n∈IccF 1 X,∑ p∈n.divisorsAntidiagonal,F p.1 p.2)=
     ∑ d∈IccF 1 X,∑ m∈IccF 1 (X/d),F d m:= by
 rw [Finset.sum_sigma',Finset.sum_sigma']
 apply Finset.sum_bij (fun x _ => (⟨x.2.1,x.2.2⟩:(d:ℕ)×ℕ))
 · rintro ⟨n,d,m⟩ hx
   obtain ⟨hn,hdm⟩:=mem_sigma.mp hx
   obtain ⟨hn1,hnX⟩:=memIccF.mp hn
   obtain ⟨hdm,hn0⟩:=mem_divisorsAntidiagonal.mp hdm
   dsimp only at hn1 hnX hdm hn0
   have hd:0 < d:= by
     by_contra hh
     have he:d=0:= by omega
     simp only [he,zero_mul] at hdm
     omega
   have hm:0 < m:= by
     by_contra hh
     have he:m=0:= by omega
     simp only [he,mul_zero] at hdm
     omega
   exact mem_sigma.mpr ⟨memIccF.mpr ⟨hd,by nlinarith⟩,
     memIccF.mpr ⟨hm,(le_div_iff_mul_leN hd).mpr (by nlinarith)⟩⟩
 · rintro ⟨n,d,m⟩ hx ⟨n',d',m'⟩ hy he
   have hv:(d,m)=(d',m'):=by simpa using congrArg (fun x:(d:ℕ)×ℕ=>(x.1,x.2)) he
   have hd:d=d':=congrArg Prod.fst hv
   have hm:m=m':=congrArg Prod.snd hv
   have hn: d*m = n:= (mem_divisorsAntidiagonal.mp (mem_sigma.mp hx).2).1
   have hn': d'*m' = n':= (mem_divisorsAntidiagonal.mp (mem_sigma.mp hy).2).1
   subst d'; subst m'
   have hnn:n=n':=hn.symm.trans hn'
   cases hnn; rfl
 · rintro ⟨d,m⟩ hy
   obtain ⟨hd,hm⟩:=mem_sigma.mp hy
   obtain ⟨hd1,hdX⟩:=memIccF.mp hd
   obtain ⟨hm1,hmX⟩:=memIccF.mp hm
   refine ⟨⟨d*m,(d,m)⟩,?_,rfl⟩
   exact mem_sigma.mpr ⟨memIccF.mpr ⟨by nlinarith,
     by have h: m*d ≤ X:=(le_div_iff_mul_leN hd1).mp hmX; nlinarith⟩,
     mem_divisorsAntidiagonal.mpr ⟨rfl,by positivity⟩⟩
 · intro x _; rfl
def charSum {q:ℕ} (X:ℕ) (f:ArithmeticFunction ℝ)
   (χ:DCh q):ℂ :=
 ∑ n∈IccF 1 X,(f n:ℂ)*χ (n:ZMod q)
lemma arithCharSum_convolution {q:ℕ} (X:ℕ)
   (f g:ArithmeticFunction ℝ) (χ:DCh q) :
   charSum X (f*g) χ=
     ∑ d∈IccF 1 X,(f d:ℂ)*χ (d:ZMod q)*
       (∑ m∈IccF 1 (X/d),(g m:ℂ)*χ (m:ZMod q)):= by
 unfold charSum
 calc
   _ = ∑ n∈IccF 1 X,∑ p∈n.divisorsAntidiagonal,
       (f p.1:ℂ)*χ (p.1:ZMod q)*((g p.2:ℂ)*χ (p.2:ZMod q)):= by
     apply sum_congr rfl
     intro n _
     rw [mul_apply]
     push_cast
     rw [sum_mul]
     apply sum_congr rfl
     intro p hp
     have he: p.1*p.2=n:= (mem_divisorsAntidiagonal.mp hp).1
     rw [←he,cast_mul,map_mul]
     ring
   _ = _:= by
     rw [sum_divsAntidiagonal_hyperbola X (fun d m=>(f d:ℂ)*χ (d:ZMod q)*((g m:ℂ)*χ (m:ZMod q)))]
     simp only [mul_sum,mul_assoc]
@[simp] lemma arithCharSum_add {q:ℕ} (X:ℕ)
   (f g:ArithmeticFunction ℝ) (χ:DCh q) :
   charSum X (f+g) χ=charSum X f χ+charSum X g χ:= by
 simp [charSum,ArithmeticFunction.add_apply,add_mul,sum_add_distrib]
@[simp] lemma arithCharSum_sub {q:ℕ} (X:ℕ)
   (f g:ArithmeticFunction ℝ) (χ:DCh q) :
   charSum X (f-g) χ=charSum X f χ-charSum X g χ:= by
 unfold charSum
 rw [←sum_sub_distrib]
 apply sum_congr rfl
 intro n _
 change ((f n-g n:ℝ):ℂ)*χ (n:ZMod q)=_
 push_cast
 ring
lemma vaughan_char_identity {q:ℕ} (X U V:ℕ) (χ:DCh q) :
   charSum X mangoldt χ=
     charSum X (cutoffA U mangoldt) χ+
     charSum X (cutoffA V moebius*ArithmeticFunction.log) χ-
     charSum X (cutoffA V moebius*
       cutoffA U mangoldt*arithZeta) χ+
     charSum X ((moebius-cutoffA V moebius)*
       vaughanB U) χ:= by
 have h:=congrArg (fun f=>charSum X f χ) (vaughan_identity U V)
 simpa only [arithCharSum_add,arithCharSum_sub,vaughanB,mul_assoc] using h
end PrimeGaps
end OAI
namespace OAI
namespace PrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
lemma seqSize_le_of_norm_le {N:ℕ} (a:Fin N→ℂ) {A:ℝ}
   (hA:0 ≤ A) (ha:∀ n,‖a n‖ ≤ A):seqSize a ≤ sqrtR N*A:= by
 have hh:seqSize a^2 ≤ (N:ℝ)*A^2:= by
   rw [seqSize_sq]
   calc
     _ ≤ ∑ _n:Fin N,A^2:= sum_le_sum (fun n _=>pow_le_pow_left₀ (norm_nonneg _) (ha n) 2)
     _ = _:= by simp
 have hs:(sqrtR (N:ℝ))^2=(N:ℝ):= sq_sqrt (cast_nonneg _)
 apply (sq_le_sq₀ (seqSize_nonneg _) (mul_nonneg (sqrt_nonneg _) hA)).mp
 simpa only [mul_pow,hs] using hh
def vaughanFirstSeq (V M:ℕ):Fin M→ℂ :=
 fun m=>if V < m.val then (moebius m.val:ℂ) else 0
def vaughanSecondSeq (U N:ℕ):Fin N→ℂ :=
 fun n=>(vaughanB U n.val:ℂ)
lemma vaughanFirstSeq_norm_le (V M:ℕ) (m:Fin M) :
   ‖vaughanFirstSeq V M m‖ ≤ 1:= by
 unfold vaughanFirstSeq
 split_ifs
 · rw [Complex.norm_intCast]
   exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=m.val))
 · simp
lemma vaughanFirstSeq_size_le (V M:ℕ) :
   seqSize (vaughanFirstSeq V M) ≤ sqrtR M:= by
 simpa only [mul_one] using seqSize_le_of_norm_le (vaughanFirstSeq V M)
   zero_le_one (vaughanFirstSeq_norm_le V M)
lemma vaughanSecondSeq_norm_le (U N:ℕ) (n:Fin N) :
   ‖vaughanSecondSeq U N n‖ ≤ realLog N:= by
 rw [vaughanSecondSeq,norm_real,norm_eq_absR,
   abs_of_nonneg (vaughanSecondCoeff_nonneg _ _)]
 exact (vaughanSecondCoeff_le_log _ _).trans (logN_mono n.isLt.le)
lemma vaughanSecondSeq_size_le (U N:ℕ) :
   seqSize (vaughanSecondSeq U N) ≤ sqrtR N*realLog N:= by
 apply seqSize_le_of_norm_le _ _ (vaughanSecondSeq_norm_le U N)
 simpa using logN_mono (zero_leN N)
lemma vaughan_typeII_block_mean (Q X U V M N k:ℕ) (hk:N ≤ 2^k)
   (p:Fin M→Prop) (r:Fin N→Prop) :
   primMean Q (fun _ χ=>‖triCharSum
     (seqMask p (vaughanFirstSeq V M))
     (seqMask r (vaughanSecondSeq U N)) (fun m=>X/m.val+1) χ‖) ≤
     ((k:ℝ)+1)*bilinearC Q M N*sqrtR M*(sqrtR N*realLog N):= by
 have h:=tri_prim_mean_le Q M N k hk
   (seqMask p (vaughanFirstSeq V M))
   (seqMask r (vaughanSecondSeq U N)) (fun m=>X/m.val+1)
 apply h.trans
 have hC:0 ≤ ((k:ℝ)+1)*bilinearC Q M N :=
   mul_nonneg (by positivity) (sieveBilinearConst_nonneg _ _ _)
 apply mul_le_mul
 · exact mulLeft_le
     ((seqMask_size_le _ _).trans (vaughanFirstSeq_size_le _ _)) hC
 · exact (seqMask_size_le _ _).trans (vaughanSecondSeq_size_le _ _)
 · exact seqSize_nonneg _
 · exact mul_nonneg hC (sqrt_nonneg _)
lemma sum_Icc_one_eq_range_of_zero {E:Type*} [AddCommMonoid E]
   (F:ℕ→E) (hF:F 0=0) (N:ℕ) :
   (∑ n∈IccF 1 N,F n)=∑ n∈rangeF (N+1),F n:= by
 apply sum_subset
 · intro n hn
   have h:=memIccF.mp hn
   exact mem_rangeF.mpr (by omega)
 · intro n hn hn'
   have h:=mem_rangeF.mp hn
   have hh:¬(1 ≤ n ∧ n ≤ N):=by simpa using hn'
   have he:n=0:=by omega
   simpa [he] using hF
lemma sum_range_filter_prefix {E:Type*} [AddCommMonoid E]
   (F:ℕ→E) {N K:ℕ} (hK:K ≤ N) :
   (∑ n∈rangeF (N+1),if n<K+1 then F n else 0)=
     ∑ n∈rangeF (K+1),F n:= by
 rw [←sum_filter]
 congr 1
 ext n
 simp only [mem_filter,mem_rangeF]
 omega
lemma arithCharSum_convolution_tri {q:ℕ} (X:ℕ)
   (f g:ArithmeticFunction ℝ) (χ:DCh q) :
   charSum X (f*g) χ=
     triCharSum (fun m:Fin (X+1)=>(f m.val:ℂ))
       (fun n:Fin (X+1)=>(g n.val:ℂ)) (fun m=>X/m.val+1) χ:= by
 rw [arithCharSum_convolution]
 rw [sum_Icc_one_eq_range_of_zero (fun d=>(f d:ℂ)*χ (d:ZMod q)*
   (∑ m∈IccF 1 (X/d),(g m:ℂ)*χ (m:ZMod q))) (by simp)]
 have he:triCharSum (fun m:Fin (X+1)=>(f m.val:ℂ))
     (fun n:Fin (X+1)=>(g n.val:ℂ)) (fun m=>X/m.val+1) χ=
     ∑ m∈rangeF (X+1),∑ n∈rangeF (X+1),
       if n<X/m+1 then (f m:ℂ)*(g n:ℂ)*χ (m:ZMod q)*χ (n:ZMod q) else 0:= by
   unfold triCharSum
   trans ∑ m:Fin (X+1),∑ n∈rangeF (X+1),
     if n<X/m.val+1 then (f m.val:ℂ)*(g n:ℂ)*χ (m.val:ZMod q)*χ (n:ZMod q) else 0
   · apply sum_congr rfl
     intro m _
     exact Fin.sum_univ_eq_sum_range (fun n:ℕ=>
       if n<X/m.val+1 then (f m.val:ℂ)*(g n:ℂ)*χ (m.val:ZMod q)*χ (n:ZMod q) else 0) _
   · exact Fin.sum_univ_eq_sum_range (fun m:ℕ=>∑ n∈rangeF (X+1),
       if n<X/m+1 then (f m:ℂ)*(g n:ℂ)*χ (m:ZMod q)*χ (n:ZMod q) else 0) _
 rw [he]
 apply sum_congr rfl
 intro m _
 rw [sum_Icc_one_eq_range_of_zero (fun n=>(g n:ℂ)*χ (n:ZMod q)) (by simp)]
 rw [←sum_range_filter_prefix (fun n=>(g n:ℂ)*χ (n:ZMod q)) (div_le_selfN X m)]
 rw [mul_sum]
 apply sum_congr rfl
 intro n _
 split_ifs <;> ring
lemma vaughan_typeII_exact {q:ℕ} (X U V:ℕ) (χ:DCh q) :
   charSum X
     ((moebius-cutoffA V moebius)*
       vaughanB U) χ=
     triCharSum (vaughanFirstSeq V (X+1))
       (vaughanSecondSeq U (X+1)) (fun m=>X/m.val+1) χ:= by
 rw [arithCharSum_convolution_tri]
 congr 1
 funext m
 change (((moebius m.val:ℝ)-
   (if m.val ≤ V then (moebius m.val:ℝ) else 0):ℝ):ℂ)=_
 by_cases hm:m.val ≤ V
 · simp [vaughanFirstSeq,hm,not_lt_of_ge hm]
 · simp [vaughanFirstSeq,hm,lt_of_not_ge hm]
def arithL1 (X:ℕ) (f:ArithmeticFunction ℝ):ℝ :=
 ∑ n∈IccF 1 X,|f n|
lemma arithCharSum_le_l1 {q:ℕ} (X:ℕ)
   (f:ArithmeticFunction ℝ) (χ:DCh q) :
   ‖charSum X f χ‖ ≤ arithL1 X f:= by
 apply (norm_sum_le _ _).trans
 apply sum_le_sum
 intro n _
 rw [norm_mul,norm_real,norm_eq_absR]
 exact mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one _)
lemma arithL1_cutoff_le (X D:ℕ) (f:ArithmeticFunction ℝ) {A:ℝ}
   (hA:0 ≤ A) (hf:∀ n∈IccF 1 D,|f n| ≤ A) :
   arithL1 X (cutoffA D f) ≤ (D:ℝ)*A:= by
 have he:arithL1 X (cutoffA D f)=
     ∑ n∈(IccF 1 X).filter (fun n=>n ≤ D),|f n|:= by
   simp only [arithL1,arithCutoff_apply,sum_filter]
   apply sum_congr rfl
   intro n _
   split_ifs <;> simp
 rw [he]
 have hs:(IccF 1 X).filter (fun n=>n ≤ D) ⊆ IccF 1 D:= by
   intro n hn
   obtain ⟨hn,hnD⟩:=mem_filter.mp hn
   exact memIccF.mpr ⟨(memIccF.mp hn).1,hnD⟩
 calc
   _ ≤ ∑ _n∈(IccF 1 X).filter (fun n=>n ≤ D),A :=
     sum_le_sum (fun n hn=>hf n (hs hn))
   _ = (((IccF 1 X).filter (fun n=>n ≤ D)).card:ℝ)*A:= by simp
   _ ≤ (D:ℝ)*A:= by
     apply mulRight_le _ hA
     exact_mod_cast (by simpa using card_le_cardF hs)
lemma arithCharSum_log_convolution_bound {q:ℕ} (hq:1 < q)
   {χ:DCh q} (hχ:χ.IsPrimitive) (X:ℕ) (f:ArithmeticFunction ℝ) :
   ‖charSum X (f*ArithmeticFunction.log) χ‖ ≤
     arithL1 X f*(2*realLog (X+1:ℕ)*(sqrtR q*(harmonic q:ℝ))):= by
 rw [arithCharSum_convolution]
 have he (d:ℕ):(∑ n∈IccF 1 (X/d),
     (ArithmeticFunction.log n:ℂ)*χ (n:ZMod q))=
     ∑ n∈rangeF (X/d+1),(realLog n:ℂ)*χ (n:ZMod q):= by
   exact sum_Icc_one_eq_range_of_zero _ (by simp) _
 simp only [he]
 have h:=prim_typeI_log_bound hq hχ X X (fun d=>(f d:ℂ))
 simpa only [arithL1,norm_real,norm_eq_absR] using h
lemma arithCharSum_zeta_convolution_bound {q:ℕ} (hq:1 < q)
   {χ:DCh q} (hχ:χ.IsPrimitive) (X:ℕ) (f:ArithmeticFunction ℝ) :
   ‖charSum X (f*(arithZeta:ArithmeticFunction ℝ)) χ‖ ≤
     arithL1 X f*(sqrtR q*(harmonic q:ℝ)):= by
 rw [arithCharSum_convolution]
 have he (d:ℕ):(∑ n∈IccF 1 (X/d),
     ((arithZeta:ArithmeticFunction ℝ) n:ℂ)*χ (n:ZMod q))=
     ∑ n∈rangeF (X/d+1),χ (n:ZMod q):= by
   trans ∑ n∈IccF 1 (X/d),χ (n:ZMod q)
   · apply sum_congr rfl
     intro n hn
     have hn0:n≠0:=by have h:=(memIccF.mp hn).1; omega
     simp [ArithmeticFunction.natCoe_apply,ArithmeticFunction.zeta_apply_ne hn0]
   · exact sum_Icc_one_eq_range_of_zero _ (by simpa using χ.map_zero' (by omega)) _
 simp only [he]
 have h:=prim_typeI_bound hq hχ X X (fun d=>(f d:ℂ))
 simpa only [arithL1,norm_real,norm_eq_absR] using h
lemma arithCutoff_mul_support (U V n:ℕ) (f g:ArithmeticFunction ℝ)
   (hn:U*V < n):(cutoffA U f*cutoffA V g) n=0:= by
 rw [mul_apply]
 apply sum_eq_zero
 intro p hp
 have he:p.1*p.2=n:=(mem_divisorsAntidiagonal.mp hp).1
 by_cases h1:p.1 ≤ U
 · by_cases h2:p.2 ≤ V
   · have h:=Nat.mul_le_mul h1 h2
     omega
   · simp [arithCutoff_apply,h2]
 · simp [arithCutoff_apply,h1]
lemma vaughanShortCoeff_abs_le (U V n:ℕ) :
   |(cutoffA V (moebius:ArithmeticFunction ℝ)*
     cutoffA U mangoldt) n| ≤ realLog n:= by
 rw [mul_apply]
 calc
   _ ≤ ∑ p∈n.divisorsAntidiagonal,
       |cutoffA V (moebius:ArithmeticFunction ℝ) p.1*
         cutoffA U mangoldt p.2|:= abs_sum_le_sum_abs _ _
   _ ≤ ∑ p∈n.divisorsAntidiagonal,mangoldt p.2:= by
     apply sum_le_sum
     intro p _
     rw [abs_mul]
     have hm: |cutoffA V (moebius:ArithmeticFunction ℝ) p.1| ≤ 1:= by
       rw [arithCutoff_apply]
       split_ifs
       · rw [ArithmeticFunction.intCoe_apply]
         exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=p.1))
       · simp
     have hl: |cutoffA U mangoldt p.2| ≤
         mangoldt p.2:= by
       rw [arithCutoff_apply]
       split_ifs
       · exact (abs_of_nonneg vonMangoldt_nonneg).le
       · simp
     exact (mul_le_mul hm hl (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
   _ = _:= by
     rw [Nat.sum_divisorsAntidiagonal' (fun _ d=>mangoldt d),
       ArithmeticFunction.vonMangoldt_sum]
lemma arithCutoff_eq_of_support (D:ℕ) (f:ArithmeticFunction ℝ)
   (hf:∀ n,D<n→f n=0):cutoffA D f=f:= by
 ext n
 by_cases hn:n ≤ D
 · simp [arithCutoff_apply,hn]
 · simp [arithCutoff_apply,hn,hf n (lt_of_not_ge hn)]
lemma mangoldt_cutoff_l1 (X U:ℕ) :
   arithL1 X (cutoffA U mangoldt) ≤ (U:ℝ)*realLog U:= by
 apply arithL1_cutoff_le
 · simpa using logN_mono (zero_leN U)
 · intro n hn
   rw [abs_of_nonneg vonMangoldt_nonneg]
   exact ArithmeticFunction.vonMangoldt_le_log.trans (logN_mono (memIccF.mp hn).2)
lemma moebius_cutoff_l1 (X V:ℕ) :
   arithL1 X (cutoffA V (moebius:ArithmeticFunction ℝ)) ≤ V:= by
 have h:=arithL1_cutoff_le X V (moebius:ArithmeticFunction ℝ)
   zero_le_one (fun n _=>by
     rw [ArithmeticFunction.intCoe_apply]
     exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=n)))
 simpa only [mul_one] using h
lemma vaughanShortCoeff_l1 (X U V:ℕ) :
   arithL1 X (cutoffA V (moebius:ArithmeticFunction ℝ)*
     cutoffA U mangoldt) ≤ (V*U:ℕ)*realLog (V*U:ℕ):= by
 let f:=cutoffA V (moebius:ArithmeticFunction ℝ)*
   cutoffA U mangoldt
 have he:cutoffA (V*U) f=f :=
   arithCutoff_eq_of_support _ _ (fun n hn=>arithCutoff_mul_support V U n _ _ hn)
 change arithL1 X f ≤ _
 rw [←he]
 apply arithL1_cutoff_le
 · simpa using logN_mono (zero_leN (V*U))
 · intro n hn
   exact (vaughanShortCoeff_abs_le U V n).trans (logN_mono (memIccF.mp hn).2)
lemma prim_vaughan_bound {q:ℕ} (hq:1 < q)
   {χ:DCh q} (hχ:χ.IsPrimitive) (X U V:ℕ) :
   ‖charSum X mangoldt χ‖ ≤
     (U:ℝ)*realLog U+
     (V:ℝ)*(2*realLog (X+1:ℕ)*(sqrtR q*(harmonic q:ℝ)))+
     ((V*U:ℕ)*realLog (V*U:ℕ))*(sqrtR q*(harmonic q:ℝ))+
     ‖triCharSum (vaughanFirstSeq V (X+1))
       (vaughanSecondSeq U (X+1)) (fun m=>X/m.val+1) χ‖:= by
 have hH:0 ≤ (harmonic q:ℝ):= by exact_mod_cast (harmonic_pos (by omega:q≠0)).le
 have hK:0 ≤ sqrtR q*(harmonic q:ℝ):= mul_nonneg (sqrt_nonneg _) hH
 have hL:0 ≤ (2:ℝ)*realLog (X+1:ℕ)*(sqrtR q*(harmonic q:ℝ)) :=
   mul_nonneg (mul_nonneg (by norm_num) (log_nonnegR (by exact_mod_cast (show 1 ≤ X+1 by omega)))) hK
 have h0:= (arithCharSum_le_l1 X (cutoffA U mangoldt) χ).trans
   (mangoldt_cutoff_l1 X U)
 have h1:= (arithCharSum_log_convolution_bound hq hχ X
   (cutoffA V (moebius:ArithmeticFunction ℝ))).trans
     (mulRight_le (moebius_cutoff_l1 X V) hL)
 have h2:= (arithCharSum_zeta_convolution_bound hq hχ X
   (cutoffA V (moebius:ArithmeticFunction ℝ)*
     cutoffA U mangoldt)).trans
     (mulRight_le (vaughanShortCoeff_l1 X U V) hK)
 rw [vaughan_char_identity,vaughan_typeII_exact]
 apply le_trans (norm_add_le _ _)
 apply add_le_add _ le_rfl
 apply le_trans (norm_sub_le _ _)
 apply add_le_add _ h2
 exact (norm_add_le _ _).trans (add_le_add h0 h1)
def hypBlock {q:ℕ} (X D E:ℕ)
   (a b:ℕ→ℂ) (χ:DCh q):ℂ :=
 ∑ m∈IcoF D E,a m*χ (m:ZMod q)*
   (∑ n∈rangeF (X/m+1),b n*χ (n:ZMod q))
lemma hyperbolaBlock_eq_triangle {q:ℕ} (X D E:ℕ) (hD:0 < D)
   (a b:ℕ→ℂ) (χ:DCh q) :
   hypBlock X D E a b χ=
     triCharSum (seqMask (fun m:Fin E=>D ≤ m.val) (fun m=>a m.val))
       (fun n:Fin (X/D+1)=>b n.val) (fun m=>X/m.val+1) χ:= by
 classical
 have hf:(rangeF E).filter (fun m=>D ≤ m)=IcoF D E:= by
   ext m
   simp only [mem_filter,mem_rangeF,mem_IcoF]
   omega
 have he:triCharSum
     (seqMask (fun m:Fin E=>D ≤ m.val) (fun m=>a m.val))
     (fun n:Fin (X/D+1)=>b n.val) (fun m=>X/m.val+1) χ=
     ∑ m∈rangeF E,∑ n∈rangeF (X/D+1),
       if n < X/m+1 then (if D ≤ m then a m else 0)*b n*χ (m:ZMod q)*χ (n:ZMod q) else 0:= by
   unfold triCharSum seqMask
   trans ∑ m:Fin E,∑ n∈rangeF (X/D+1),
     if n < X/m.val+1 then (if D ≤ m.val then a m.val else 0)*b n*χ (m.val:ZMod q)*χ (n:ZMod q) else 0
   · apply sum_congr rfl
     intro m _
     by_cases hm:D ≤ m.val <;>
       simpa only [hm,ite_true,ite_false] using
         (Fin.sum_univ_eq_sum_range (fun n:ℕ=>
           if n < X/m.val+1 then (if D ≤ m.val then a m.val else 0)*b n*χ (m.val:ZMod q)*χ (n:ZMod q) else 0) (X/D+1))
   · exact Fin.sum_univ_eq_sum_range (fun m:ℕ=>∑ n∈rangeF (X/D+1),
       if n < X/m+1 then (if D ≤ m then a m else 0)*b n*χ (m:ZMod q)*χ (n:ZMod q) else 0) _
 rw [he]
 unfold hypBlock
 rw [←hf,sum_filter]
 apply sum_congr rfl
 intro m _
 by_cases hm:D ≤ m
 · simp only [hm,ite_true]
   rw [←sum_range_filter_prefix (fun n=>b n*χ (n:ZMod q)) (Nat.div_le_div_left hm hD)]
   rw [mul_sum]
   apply sum_congr rfl
   intro n _
   split_ifs <;> ring
 · simp [hm]
lemma sum_Ico_one_pow_two {A:Type*} [AddCommMonoid A] (F:ℕ→A) (k:ℕ) :
   (∑ m∈IcoF 1 (2^k),F m)=
     ∑ j∈rangeF k,∑ m∈IcoF (2^j) (2^(j+1)),F m:= by
 induction k with
 | zero => simp
 | succ k ih =>
   rw [sum_range_succ,←ih,Finset.sum_Ico_consecutive]
   · exact one_le_pow₀ (by omega)
   · exact pow_le_pow_right₀ (by omega) (le_succN k)
lemma vaughan_hyperbolaBlock_mean (Q X U V D E k:ℕ) (hD:0 < D)
   (hk:X/D+1 ≤ 2^k) :
   primMean Q (fun _ χ=>‖hypBlock X D E
     (fun m=>if V < m then (moebius m:ℂ) else 0)
     (fun n=>(vaughanB U n:ℂ)) χ‖) ≤
     ((k:ℝ)+1)*bilinearC Q E (X/D+1)*sqrtR E*
       (sqrtR ((X/D+1:ℕ):ℝ)*realLog ((X/D+1:ℕ):ℝ)):= by
 have h:=vaughan_typeII_block_mean Q X U V E (X/D+1) k hk
   (fun m=>D ≤ m.val) (fun _=>True)
 have hr:seqMask (fun _:Fin (X/D+1)=>True)
     (vaughanSecondSeq U (X/D+1))=vaughanSecondSeq U (X/D+1):= by
   funext n
   simp [seqMask]
 rw [hr] at h
 have he:(fun (_q:Fin Q) (χ:DCh (_q.val+1))=>‖hypBlock X D E
     (fun m=>if V < m then (moebius m:ℂ) else 0)
     (fun n=>(vaughanB U n:ℂ)) χ‖)=
     (fun (_q:Fin Q) (χ:DCh (_q.val+1))=>‖triCharSum
       (seqMask (fun m:Fin E=>D ≤ m.val) (vaughanFirstSeq V E))
       (vaughanSecondSeq U (X/D+1)) (fun m=>X/m.val+1) χ‖):= by
   funext q χ
   rw [hyperbolaBlock_eq_triangle X D E hD]
   rfl
 rw [he]
 exact h
lemma hyperbolaBlock_extend {q:ℕ} (X E:ℕ) (hE:X+1 ≤ E)
   (a b:ℕ→ℂ) (hb:b 0=0) (χ:DCh q) :
   hypBlock X 1 (X+1) a b χ=hypBlock X 1 E a b χ:= by
 unfold hypBlock
 apply sum_subset
 · intro m hm
   exact mem_IcoF.mpr ⟨(mem_IcoF.mp hm).1,
     ((mem_IcoF.mp hm).2).trans_le hE⟩
 · intro m hm hm'
   have hx:X < m:= by
     have h:=mem_IcoF.mp hm
     have hh:¬(1 ≤ m ∧ m < X+1):= by simpa only [mem_IcoF] using hm'
     omega
   simp [Nat.div_eq_of_lt hx,hb]
lemma arithCharSum_convolution_dyadic {q:ℕ} (X k:ℕ)
   (hk:X+1 ≤ 2^k) (f g:ArithmeticFunction ℝ) (χ:DCh q) :
   charSum X (f*g) χ=
     ∑ j∈rangeF k,hypBlock X (2^j) (2^(j+1))
       (fun m=>(f m:ℂ)) (fun n=>(g n:ℂ)) χ:= by
 rw [arithCharSum_convolution]
 have he:(∑ m∈IccF 1 X,(f m:ℂ)*χ (m:ZMod q)*
     ∑ n∈IccF 1 (X/m),(g n:ℂ)*χ (n:ZMod q))=
     hypBlock X 1 (X+1) (fun m=>(f m:ℂ)) (fun n=>(g n:ℂ)) χ:= by
   unfold hypBlock
   rw [show IcoF 1 (X+1)=IccF 1 X by ext m; simp]
   apply sum_congr rfl
   intro m _
   rw [sum_Icc_one_eq_range_of_zero (fun n=>(g n:ℂ)*χ (n:ZMod q)) (by simp)]
 rw [he,hyperbolaBlock_extend X (2^k) hk _ _ (by simp)]
 exact sum_Ico_one_pow_two _ k
lemma vaughan_typeII_dyadic {q:ℕ} (X U V k:ℕ) (hk:X+1 ≤ 2^k)
   (χ:DCh q) :
   charSum X
     ((moebius-cutoffA V moebius)*
       vaughanB U) χ=
     ∑ j∈rangeF k,hypBlock X (2^j) (2^(j+1))
       (fun m=>if V < m then (moebius m:ℂ) else 0)
       (fun n=>(vaughanB U n:ℂ)) χ:= by
 rw [arithCharSum_convolution_dyadic X k hk]
 have hf:(fun m=>(((moebius-
       cutoffA V moebius):ArithmeticFunction ℝ) m:ℂ))=
     (fun m=>if V < m then (moebius m:ℂ) else 0):= by
   funext m
   change (((moebius m:ℝ)-
     (if m ≤ V then (moebius m:ℝ) else 0):ℝ):ℂ)=_
   by_cases hm:m ≤ V
   · simp [hm,not_lt_of_ge hm]
   · simp [hm,lt_of_not_ge hm]
 rw [hf]
end PrimeGaps
end OAI
namespace OAI
namespace PrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
lemma primCharMean_sum {ι:Type*} (Q:ℕ) (s:Finset ι)
   (f:ι→(q:Fin Q)→DCh (q.val+1)→ℝ) :
   primMean Q (fun q χ=>∑ i∈s,f i q χ)=
     ∑ i∈s,primMean Q (f i):= by
 induction s using Finset.cons_induction with
 | empty => simp [primMean]
 | cons a s ha ih =>
   simp only [Finset.sum_cons,primCharMean_add,ih]
lemma vaughan_hyperbolaBlock_zero_left {q:ℕ} (X U V D E:ℕ)
   (hE:E ≤ V+1) (χ:DCh q) :
   hypBlock X D E
     (fun m=>if V < m then (moebius m:ℂ) else 0)
     (fun n=>(vaughanB U n:ℂ)) χ=0:= by
 apply sum_eq_zero
 intro m hm
 have h:=mem_IcoF.mp hm
 have hn:¬V < m:=by omega
 simp [hn]
lemma vaughan_hyperbolaBlock_zero_right {q:ℕ} (X U V D E:ℕ)
   (hD:0 < D) (hU:X/D ≤ U) (χ:DCh q) :
   hypBlock X D E
     (fun m=>if V < m then (moebius m:ℂ) else 0)
     (fun n=>(vaughanB U n:ℂ)) χ=0:= by
 apply sum_eq_zero
 intro m hm
 have hmD: D ≤ m:=(mem_IcoF.mp hm).1
 have hnU:X/m ≤ U:=(Nat.div_le_div_left hmD hD).trans hU
 have hz:(∑ n∈rangeF (X/m+1),(vaughanB U n:ℂ)*χ (n:ZMod q))=0:= by
   apply sum_eq_zero
   intro n hn
   have hnle:n ≤ U:=by have h:=mem_rangeF.mp hn; omega
   simp [vaughanSecondCoeff_zero_of_le hnle]
 rw [hz,mul_zero]
lemma vaughan_typeII_active_dyadic {q:ℕ} (X U V k:ℕ) (hk:X+1 ≤ 2^k)
   (χ:DCh q) :
   charSum X
     ((moebius-cutoffA V moebius)*
       vaughanB U) χ=
     ∑ j∈(rangeF k).filter (fun j=>V+1 < 2^(j+1) ∧ U < X/2^j),
       hypBlock X (2^j) (2^(j+1))
         (fun m=>if V < m then (moebius m:ℂ) else 0)
         (fun n=>(vaughanB U n:ℂ)) χ:= by
 rw [vaughan_typeII_dyadic X U V k hk]
 symm
 apply sum_subset (filter_subset _ _)
 intro j hj hj'
 have hneg:¬(V+1 < 2^(j+1) ∧ U < X/2^j):= by simpa only [mem_filter,hj,true_and] using hj'
 by_cases hl:V+1 < 2^(j+1)
 · exact vaughan_hyperbolaBlock_zero_right X U V (2^j) (2^(j+1))
     (pow_pos (by omega) _) (by omega) χ
 · exact vaughan_hyperbolaBlock_zero_left X U V (2^j) (2^(j+1)) (by omega) χ
lemma vaughan_typeII_active_mean (Q X U V k:ℕ) (hk:X+1 ≤ 2^k) :
   primMean Q (fun _ χ=>‖charSum X
     ((moebius-cutoffA V moebius)*
       vaughanB U) χ‖) ≤
     ∑ j∈(rangeF k).filter (fun j=>V+1 < 2^(j+1) ∧ U < X/2^j),
       ((k:ℝ)+1)*bilinearC Q (2^(j+1)) (X/2^j+1)*
         sqrtR ((2^(j+1):ℕ):ℝ)*
           (sqrtR ((X/2^j+1:ℕ):ℝ)*realLog ((X/2^j+1:ℕ):ℝ)):= by
 have h:=primCharMean_mono (Q:=Q)
   (f:=fun _ χ=>‖charSum X
     ((moebius-cutoffA V moebius)*
       vaughanB U) χ‖)
   (g:=fun _ χ=>∑ j∈(rangeF k).filter (fun j=>V+1 < 2^(j+1) ∧ U < X/2^j),
     ‖hypBlock X (2^j) (2^(j+1))
       (fun m=>if V < m then (moebius m:ℂ) else 0)
       (fun n=>(vaughanB U n:ℂ)) χ‖) (fun _ χ=>by
         rw [vaughan_typeII_active_dyadic X U V k hk]
         exact norm_sum_le _ _)
 rw [primCharMean_sum] at h
 apply h.trans
 apply sum_le_sum
 intro j _
 exact vaughan_hyperbolaBlock_mean Q X U V (2^j) (2^(j+1)) k
   (pow_pos (by omega) _) ((add_le_add_rightN (div_le_selfN _ _) 1).trans hk)
lemma sqrt_add_le_sqrt_add_sqrt {a b:ℝ} (ha:0 ≤ a) (hb:0 ≤ b) :
   sqrtR (a+b) ≤ sqrtR a+sqrtR b:= by
 apply (sq_le_sq₀ (sqrt_nonneg _) (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _))).mp
 rw [sq_sqrt (add_nonneg ha hb)]
 nlinarith [sq_sqrt ha,sq_sqrt hb,sqrt_nonneg a,sqrt_nonneg b]
lemma sqrt_bilinear_expansion {m n z:ℝ} (hm:0 ≤ m) (hn:0 ≤ n) (hz:0 ≤ z) :
   (sqrtR (m+z)*sqrtR (n+z))*sqrtR m*sqrtR n ≤
     m*n+sqrtR z*(m*sqrtR n+n*sqrtR m)+z*sqrtR m*sqrtR n:= by
 have h:=mul_le_mul (sqrt_add_le_sqrt_add_sqrt hm hz) (sqrt_add_le_sqrt_add_sqrt hn hz)
   (sqrt_nonneg _) (by positivity:0 ≤ sqrtR m+sqrtR z)
 calc
   _ ≤ ((sqrtR m+sqrtR z)*(sqrtR n+sqrtR z))*sqrtR m*sqrtR n :=
     mulRight_le (mulRight_le h (sqrt_nonneg _)) (sqrt_nonneg _)
   _ = (sqrtR m)^2*(sqrtR n)^2+
       sqrtR z*((sqrtR m)^2*sqrtR n+(sqrtR n)^2*sqrtR m)+
       (sqrtR z)^2*sqrtR m*sqrtR n:= by ring
   _ = _:= by rw [sq_sqrt hm,sq_sqrt hn,sq_sqrt hz]
lemma sqrt_product_le_twice {a b x:ℝ} (ha:0 ≤ a) (hb:0 ≤ b)
   (hx:0 ≤ x) (hab:a*b ≤ 4*x) :
   sqrtR a*sqrtR b ≤ 2*sqrtR x:= by
 apply (sq_le_sq₀ (by positivity) (by positivity)).mp
 rw [mul_pow,mul_pow,sq_sqrt ha,sq_sqrt hb,sq_sqrt hx]
 norm_num
 exact hab
lemma sqrt_bilinear_hyperbolic_bound {m n x t z:ℝ}
   (hm:0 ≤ m) (hn:0 ≤ n) (hx:0 ≤ x) (ht:0 < t) (hz:0 ≤ z)
   (hmn:m*n ≤ 4*x) (hmt:m*t ≤ 4*x) (hnt:n*t ≤ 4*x) :
   (sqrtR (m+z)*sqrtR (n+z))*sqrtR m*sqrtR n ≤
     4*x+sqrtR z*(8*x/sqrtR t)+z*(2*sqrtR x):= by
 have hmn':= sqrt_product_le_twice hm hn hx hmn
 have hmt':= sqrt_product_le_twice hm ht.le hx hmt
 have hnt':= sqrt_product_le_twice hn ht.le hx hnt
 have hcross:(m*sqrtR n+n*sqrtR m)*sqrtR t ≤ 8*x:= by
   calc
     _ = (sqrtR m*sqrtR n)*
         (sqrtR m*sqrtR t+sqrtR n*sqrtR t):= by
       calc
         _ = ((sqrtR m)^2*sqrtR n+(sqrtR n)^2*sqrtR m)*sqrtR t:= by rw [sq_sqrt hm,sq_sqrt hn]
         _ = _:= by ring
     _ ≤ (2*sqrtR x)*(4*sqrtR x) :=
       mul_le_mul hmn' (by linarith) (by positivity) (by positivity)
     _ = _:= by nlinarith [sq_sqrt hx]
 have hc:m*sqrtR n+n*sqrtR m ≤ 8*x/sqrtR t :=
   (le_div_iff₀ (Real.sqrt_pos.mpr ht)).mpr hcross
 apply (sqrt_bilinear_expansion hm hn hz).trans
 simpa only [mul_assoc] using
   (add_le_add (add_le_add hmn (mulLeft_le hc (sqrt_nonneg _)))
     (mulLeft_le hmn' hz))
lemma vaughan_active_dimensions (X T j:ℕ)
   (hleft:T+1 < 2^(j+1)) (hright:T < X/2^j) :
   (2^(j+1))*(X/2^j+1) ≤ 4*X ∧
   (2^(j+1))*(T+1) ≤ 4*X ∧ (X/2^j+1)*(T+1) ≤ 4*X:= by
 have hD:0 < 2^j:= pow_pos (by omega) _
 have hprod:(T+1)*2^j ≤ X:= (le_div_iff_mul_leN hD).mp (by omega)
 have hX:2^j ≤ X:= by nlinarith
 have hdiv:= Nat.div_mul_le_self X (2^j)
 have hpow:2^(j+1)=2*2^j:= by rw [pow_succ]; omega
 have harea:(2^(j+1))*(X/2^j+1) ≤ 4*X:= by rw [hpow]; nlinarith
 refine ⟨harea,?_,?_⟩
 · rw [hpow]
   nlinarith
 · exact (Nat.mul_le_mul_left (X/2^j+1) hleft.le).trans (by simpa only [Nat.mul_comm] using harea)
def bilinearV (Q X T:ℕ):ℝ :=
 let z:ℝ:=(Q:ℝ)^2*(harmonic (Q^2):ℝ)
 4*(X:ℝ)+sqrtR z*(8*(X:ℝ)/sqrtR (T+1:ℕ))+z*(2*sqrtR X)
lemma harm_real_nonneg (n:ℕ):0 ≤ (harmonic n:ℝ):= by
 by_cases hn:n=0
 · simp [hn]
 · exact_mod_cast (harmonic_pos hn).le
lemma vaughanBilinearBound_nonneg (Q X T:ℕ):0 ≤ bilinearV Q X T:= by
 have hh:=harm_real_nonneg (Q^2)
 unfold bilinearV
 positivity
lemma vaughan_active_bilinear_bound (Q X T j:ℕ)
   (hleft:T+1 < 2^(j+1)) (hright:T < X/2^j) :
   bilinearC Q (2^(j+1)) (X/2^j+1)*
     sqrtR ((2^(j+1):ℕ):ℝ)*sqrtR ((X/2^j+1:ℕ):ℝ) ≤
       bilinearV Q X T:= by
 obtain ⟨hmn,hmt,hnt⟩:=vaughan_active_dimensions X T j hleft hright
 apply sqrt_bilinear_hyperbolic_bound (cast_nonneg _) (cast_nonneg _)
   (cast_nonneg _) (by positivity) (mul_nonneg (sq_nonneg _) (harm_real_nonneg _))
 · exact_mod_cast hmn
 · exact_mod_cast hmt
 · exact_mod_cast hnt
lemma vaughan_typeII_equal_cutoff_mean (Q X T k:ℕ) (hk:X+1 ≤ 2^k) :
   primMean Q (fun _ χ=>‖charSum X
     ((moebius-cutoffA T moebius)*
       vaughanB T) χ‖) ≤
     (k:ℝ)*((k:ℝ)+1)*bilinearV Q X T*realLog (X+1:ℕ):= by
 apply (vaughan_typeII_active_mean Q X T T k hk).trans
 let K:=((k:ℝ)+1)*bilinearV Q X T*realLog (X+1:ℕ)
 have hK:0 ≤ K:= mul_nonneg
   (mul_nonneg (by positivity) (vaughanBilinearBound_nonneg _ _ _))
     (log_nonnegR (by exact_mod_cast (show 1 ≤ X+1 by omega)))
 apply le_trans (b:=∑ _j∈(rangeF k).filter (fun j=>T+1 < 2^(j+1) ∧ T < X/2^j),K)
 · apply sum_le_sum
   intro j hj
   obtain ⟨hl,hr⟩:= (mem_filter.mp hj).2
   have hb:=vaughan_active_bilinear_bound Q X T j hl hr
   have hlog:realLog ((X/2^j+1:ℕ):ℝ) ≤ realLog (X+1:ℕ) :=
     logN_mono (add_le_add_rightN (div_le_selfN _ _) 1)
   have hlog0:0 ≤ realLog ((X/2^j+1:ℕ):ℝ) :=
     log_nonnegR (by exact_mod_cast (show 1 ≤ X/2^j+1 by omega))
   calc
     _ = ((k:ℝ)+1)*(bilinearC Q (2^(j+1)) (X/2^j+1)*
         sqrtR ((2^(j+1):ℕ):ℝ)*sqrtR ((X/2^j+1:ℕ):ℝ))*
           realLog ((X/2^j+1:ℕ):ℝ):= by ring
     _ ≤ K:= mul_le_mul (mulLeft_le hb (by positivity)) hlog hlog0
       (mul_nonneg (by positivity) (vaughanBilinearBound_nonneg _ _ _))
 · rw [sum_const,nsmul_eq_mul]
   have hc:(((rangeF k).filter (fun j=>T+1 < 2^(j+1) ∧ T < X/2^j)).card:ℝ) ≤ k:= by
     exact_mod_cast (Finset.card_filter_le (rangeF k) _).trans_eq (card_range k)
   exact (mulRight_le hc hK).trans_eq (by dsimp [K]; ring)
lemma primCharMean_mono_prim {Q:ℕ}
   {f g:(q:Fin Q)→DCh (q.val+1)→ℝ}
   (h:∀ q χ,χ.IsPrimitive→f q χ ≤ g q χ) :
   primMean Q f ≤ primMean Q g:= by
 apply sum_le_sum
 intro q _
 apply mulLeft_le _ (by positivity)
 apply sum_le_sum
 intro χ hχ
 exact h q χ (mem_filter.mp hχ).2
lemma primCharMean_const_le (Q:ℕ) {A:ℝ} (hA:0 ≤ A) :
   primMean Q (fun _ _=>A) ≤ (Q:ℝ)^2*A:= by
 classical
 calc
   _ ≤ ∑ _q:Fin Q,(Q:ℝ)*A:= by
     apply sum_le_sum
     intro q _
     let d:=q.val+1
     have hd:0 < d:=by dsimp [d]; omega
     let:NeZero d:=⟨by omega⟩
     have hphi:0 < (d.totient:ℝ):=by exact_mod_cast totient_pos.mpr hd
     have hcard:Fintype.card (DCh d)=d.totient:= by
       simpa only [Nat.card_eq_fintype_card] using
         DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
     have hnum:(((univF:Finset (DCh d)).filter
         DirichletCharacter.IsPrimitive).card:ℝ) ≤ d.totient:= by
       exact_mod_cast (Finset.card_filter_le (univF:Finset (DCh d)) _).trans_eq
         (by rw [card_univ,hcard])
     change (d:ℝ)/d.totient*(∑ _χ∈(univF:Finset (DCh d)).filter
       DirichletCharacter.IsPrimitive,A) ≤ _
     rw [sum_const,nsmul_eq_mul]
     calc
       _ ≤ (d:ℝ)/d.totient*((d.totient:ℝ)*A) :=
         mulLeft_le (mulRight_le hnum hA) (by positivity)
       _ = (d:ℝ)*A:= by field_simp
       _ ≤ (Q:ℝ)*A:= mulRight_le (by exact_mod_cast (show d ≤ Q by dsimp [d]; omega)) hA
   _ = _:= by simp; ring
def shortVBound (Q X T:ℕ):ℝ :=
 let K:=sqrtR Q*(1+realLog Q)
 (T:ℝ)*realLog T+(T:ℝ)*(2*realLog (X+1:ℕ)*K)+
   ((T*T:ℕ)*realLog (T*T:ℕ))*K
lemma log_nat_nonneg (n:ℕ):0 ≤ realLog (n:ℝ):= by simpa using logN_mono (zero_leN n)
lemma vaughanShortBound_nonneg (Q X T:ℕ):0 ≤ shortVBound Q X T:= by
 have hQ:=log_nat_nonneg Q
 have hT:=log_nat_nonneg T
 have hX:=log_nat_nonneg (X+1)
 have hTT:=log_nat_nonneg (T*T)
 unfold shortVBound
 positivity
lemma polya_const_le {q Q:ℕ} (hqQ:q ≤ Q) :
   sqrtR q*(harmonic q:ℝ) ≤ sqrtR Q*(1+realLog Q):= by
 apply mul_le_mul (sqrt_le_sqrt (by exact_mod_cast hqQ))
   ((harmonic_le_one_add_log q).trans (add_le_add le_rfl (logN_mono hqQ)))
   (harm_real_nonneg _) (sqrt_nonneg _)
lemma prim_vaughan_bound_uniform {q Q:ℕ} (hq:1 < q) (hqQ:q ≤ Q)
   {χ:DCh q} (hχ:χ.IsPrimitive) (X T:ℕ) :
   ‖charSum X mangoldt χ‖ ≤
     shortVBound Q X T+
     ‖charSum X
       ((moebius-cutoffA T moebius)*
         vaughanB T) χ‖:= by
 rw [vaughan_typeII_exact]
 apply (prim_vaughan_bound hq hχ X T T).trans
 apply add_le_add_left
 unfold shortVBound
 apply add_le_add
 · apply add_le_add_right
   exact mulLeft_le (mulLeft_le (polya_const_le hqQ)
     (mul_nonneg (by norm_num) (log_nat_nonneg _))) (cast_nonneg _)
 · exact mulLeft_le (polya_const_le hqQ)
     (mul_nonneg (cast_nonneg _) (log_nat_nonneg _))
lemma finite_vaughan_prim_mean (Q X T k:ℕ) (hk:X+1 ≤ 2^k) :
   primMean Q (fun q χ=>if 1 < q.val+1 then
     ‖charSum X mangoldt χ‖ else 0) ≤
     (Q:ℝ)^2*shortVBound Q X T+
       (k:ℝ)*((k:ℝ)+1)*bilinearV Q X T*realLog (X+1:ℕ):= by
 have h:=primCharMean_mono_prim (Q:=Q)
   (f:=fun q χ=>if 1 < q.val+1 then ‖charSum X mangoldt χ‖ else 0)
   (g:=fun _ χ=>shortVBound Q X T+
     ‖charSum X
       ((moebius-cutoffA T moebius)*
         vaughanB T) χ‖) (fun q χ hχ=>by
     by_cases hq:1 < q.val+1
     · rw [if_pos hq]
       exact prim_vaughan_bound_uniform hq (by omega) hχ X T
     · rw [if_neg hq]
       exact add_nonneg (vaughanShortBound_nonneg _ _ _) (norm_nonneg _))
 rw [primCharMean_add] at h
 exact h.trans (add_le_add (primCharMean_const_le _ (vaughanShortBound_nonneg _ _ _))
   (vaughan_typeII_equal_cutoff_mean Q X T k hk))
lemma prim_ne_one {q:ℕ} (hq:1 < q) {χ:DCh q}
   (hχ:χ.IsPrimitive):χ ≠ 1:= by
 let:NeZero q:=⟨by omega⟩
 intro he
 have hc:=hχ
 rw [DirichletCharacter.isPrimitive_def,he,DirichletCharacter.conductor_one] at hc
 omega
lemma primeCharPrefix_nat {q:ℕ} (X:ℕ) (χ:DCh q) :
   primeCharPrefix (X:ℝ) χ=charSum X mangoldt χ:= by
 have he:IocF 0 X=IccF 1 X:= by ext n; simp; omega
 simp only [primeCharPrefix,charSum,floor_natCast,he,mul_comm]
lemma primErrorMass_eq_mangoldt_sum (X:ℕ) {q:ℕ} (hq:1 < q) :
   primMass (X:ℝ) q=
     ∑ χ∈(univF:Finset (DCh q)).filter DirichletCharacter.IsPrimitive,
       ‖charSum X mangoldt χ‖:= by
 apply sum_congr rfl
 intro χ hχ
 rw [charErr,if_neg (prim_ne_one hq (mem_filter.mp hχ).2),
   sub_zero,primeCharPrefix_nat]
lemma sum_Icc_one_eq_sum_fin {A:Type*} [AddCommMonoid A] (F:ℕ→A) (Q:ℕ) :
   (∑ d∈IccF 1 Q,F d)=∑ q:Fin Q,F (q.val+1):= by
 classical
 apply Finset.sum_bij (fun d hd=>(⟨d-1,by have h:=memIccF.mp hd; omega⟩:Fin Q))
 · intro d hd
   exact mem_univF _
 · intro a ha b hb he
   have hh:=congrArg Fin.val he
   have h1:=memIccF.mp ha
   have h2:=memIccF.mp hb
   dsimp at hh
   omega
 · intro q _
   refine ⟨q.val+1,memIccF.mpr ⟨by omega,by omega⟩,?_⟩
   apply Fin.ext
   simp
 · intro d hd
   have h:=memIccF.mp hd
   simp only [show d-1+1=d by omega]
lemma cond_interval_error_le_vaughan (Q X T k R:ℕ) (hR:1 ≤ R)
   (hk:X+1 ≤ 2^k) :
   (R:ℝ)*(∑ d∈IocF R Q,primMass (X:ℝ) d/(d.totient:ℝ)) ≤
     (Q:ℝ)^2*shortVBound Q X T+
       (k:ℝ)*((k:ℝ)+1)*bilinearV Q X T*realLog (X+1:ℕ):= by
 have hf:(IccF 1 Q).filter (fun d=>R < d)=IocF R Q:= by
   ext d
   simp only [mem_filter,memIccF,memIocF]
   omega
 have he:(∑ d∈IocF R Q,primMass (X:ℝ) d/(d.totient:ℝ))=
     ∑ q:Fin Q,if R < q.val+1 then primMass (X:ℝ) (q.val+1)/((q.val+1).totient:ℝ) else 0:= by
   rw [←hf,sum_filter,sum_Icc_one_eq_sum_fin]
 rw [he,mul_sum]
 apply le_trans (b:=primMean Q (fun q χ=>if 1 < q.val+1 then
   ‖charSum X mangoldt χ‖ else 0))
 · apply sum_le_sum
   intro q _
   by_cases hq:R < q.val+1
   · have hq1:1 < q.val+1:=by omega
     simp only [if_pos hq,if_pos hq1]
     rw [←primErrorMass_eq_mangoldt_sum X hq1]
     have hrq:(R:ℝ) ≤ q.val+1:=by exact_mod_cast hq.le
     calc
       _ ≤ ((q.val+1:ℕ):ℝ)*(primMass (X:ℝ) (q.val+1)/((q.val+1).totient:ℝ)) :=
         mulRight_le (by exact_mod_cast hq.le)
           (div_nonneg (primErrorMass_nonneg _ _) (cast_nonneg _))
       _ = _:= by ring
   · simp only [if_neg hq,mul_zero]
     apply mul_nonneg (by positivity)
     apply sum_nonneg
     intro χ _
     split_ifs <;> positivity
 · exact finite_vaughan_prim_mean Q X T k hk
lemma vaughanShortBound_mono {Q P:ℕ} (hQP:Q ≤ P) (X T:ℕ) :
   shortVBound Q X T ≤ shortVBound P X T:= by
 have hK:sqrtR Q*(1+realLog Q) ≤ sqrtR P*(1+realLog P) :=
   mul_le_mul (sqrt_le_sqrt (by exact_mod_cast hQP))
     (add_le_add le_rfl (logN_mono hQP))
     (by have h:=log_nat_nonneg Q; positivity) (sqrt_nonneg _)
 unfold shortVBound
 exact add_le_add (add_le_add le_rfl
   (mulLeft_le (mulLeft_le hK
     (mul_nonneg (by norm_num) (log_nat_nonneg _))) (cast_nonneg _)))
   (mulLeft_le hK (mul_nonneg (cast_nonneg _) (log_nat_nonneg _)))
def condHarmBound (Q:ℕ):ℝ:= 1+realLog (Q^2:ℕ)
lemma condHarmBound_pos (Q:ℕ):0 < condHarmBound Q:= by
 unfold condHarmBound
 have h:=log_nat_nonneg (Q^2)
 linarith
lemma cond_harm_le {q Q:ℕ} (hqQ:q ≤ Q) :
   (harmonic (q^2):ℝ) ≤ condHarmBound Q:= by
 exact (harmonic_le_one_add_log _).trans
   (add_le_add le_rfl (logN_mono (Nat.pow_le_pow_left hqQ 2)))
def highCondBound (Q X T R k:ℕ):ℝ :=
 2*(Q:ℝ)*shortVBound Q X T+
   ((k:ℝ)*((k:ℝ)+1)*realLog (X+1:ℕ))*
     (4*(X:ℝ)/(R:ℝ)+16*sqrtR (condHarmBound Q)*(X:ℝ)/sqrtR (T+1:ℕ)+
       4*(Q:ℝ)*condHarmBound Q*sqrtR X)
lemma highCondBlockBound_nonneg (Q X T R k:ℕ) :
   0 ≤ highCondBound Q X T R k:= by
 have hs:=vaughanShortBound_nonneg Q X T
 have hh:=(condHarmBound_pos Q).le
 have hl:=log_nat_nonneg (X+1)
 unfold highCondBound
 positivity
lemma vaughanBilinearBound_doubling (Q X T D:ℕ) (hD:1 ≤ D) (hQ:2*D ≤ Q) :
   bilinearV (2*D) X T ≤ (D:ℝ)*
     (4*(X:ℝ)/(D:ℝ)+16*sqrtR (condHarmBound Q)*(X:ℝ)/sqrtR (T+1:ℕ)+
       4*(Q:ℝ)*condHarmBound Q*sqrtR X):= by
 let H:=condHarmBound Q
 have hH:0 ≤ H:= (condHarmBound_pos Q).le
 have hDr:0 < (D:ℝ):= by exact_mod_cast (show 0 < D by omega)
 have hQr:2*(D:ℝ) ≤ Q:= by exact_mod_cast hQ
 have hz:((2*D:ℕ):ℝ)^2*(harmonic ((2*D)^2):ℝ) ≤ ((2*D:ℕ):ℝ)^2*H :=
   mulLeft_le (cond_harm_le hQ) (sq_nonneg _)
 have hs:sqrtR (((2*D:ℕ):ℝ)^2*(harmonic ((2*D)^2):ℝ)) ≤
     ((2*D:ℕ):ℝ)*sqrtR H:= by
   apply (sqrt_le_sqrt hz).trans_eq
   rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (cast_nonneg _)]
 have htail:(((2*D:ℕ):ℝ)^2*H)*(2*sqrtR X) ≤
     (D:ℝ)*(4*(Q:ℝ)*H*sqrtR X):= by
   calc
     _ = (2*(D:ℝ))*(4*(D:ℝ)*H*sqrtR X):= by push_cast; ring
     _ ≤ (Q:ℝ)*(4*(D:ℝ)*H*sqrtR X) :=
       mulRight_le hQr (by positivity)
     _ = _:= by ring
 unfold bilinearV
 calc
   _ ≤ 4*(X:ℝ)+(((2*D:ℕ):ℝ)*sqrtR H)*(8*(X:ℝ)/sqrtR (T+1:ℕ))+
       ((((2*D:ℕ):ℝ)^2*H)*(2*sqrtR X)) :=
     add_le_add (add_le_add le_rfl (mulRight_le hs (by positivity)))
       (mulRight_le hz (by positivity))
   _ ≤ 4*(X:ℝ)+(((2*D:ℕ):ℝ)*sqrtR H)*(8*(X:ℝ)/sqrtR (T+1:ℕ))+
       (D:ℝ)*(4*(Q:ℝ)*H*sqrtR X):= add_le_add le_rfl htail
   _ = _:= by
     change _=(D:ℝ)*(4*(X:ℝ)/(D:ℝ)+16*sqrtR H*(X:ℝ)/sqrtR (T+1:ℕ)+
       4*(Q:ℝ)*H*sqrtR X)
     push_cast
     field_simp
     ring
end PrimeGaps
end OAI
namespace OAI
namespace PrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
lemma cond_doubling_error_le (Q X T k D:ℕ) (hD:1 ≤ D)
   (hQ:2*D ≤ Q) (hk:X+1 ≤ 2^k) :
   (∑ d∈IocF D (2*D),primMass (X:ℝ) d/(d.totient:ℝ)) ≤
     highCondBound Q X T D k:= by
 have hDr:0 < (D:ℝ):= by exact_mod_cast (show 0 < D by omega)
 have hdq:((2*D:ℕ):ℝ) ≤ Q:= by exact_mod_cast hQ
 have hsq:(((2*D:ℕ):ℝ)^2) ≤ ((2*D:ℕ):ℝ)*(Q:ℝ):= by nlinarith [show (0:ℝ) ≤ ((2*D:ℕ):ℝ) from cast_nonneg _]
 have hshort:(((2*D:ℕ):ℝ)^2)*shortVBound (2*D) X T ≤
     (D:ℝ)*(2*(Q:ℝ)*shortVBound Q X T):= by
   calc
     _ ≤ (((2*D:ℕ):ℝ)^2)*shortVBound Q X T :=
       mulLeft_le (vaughanShortBound_mono hQ X T) (sq_nonneg _)
     _ ≤ (((2*D:ℕ):ℝ)*(Q:ℝ))*shortVBound Q X T :=
       mulRight_le hsq (vaughanShortBound_nonneg _ _ _)
     _ = _:= by push_cast; ring
 have hbilin:=vaughanBilinearBound_doubling Q X T D hD hQ
 have hC:0 ≤ (k:ℝ)*((k:ℝ)+1)*realLog (X+1:ℕ):= by
   have h:=log_nat_nonneg (X+1)
   positivity
 have h:=(cond_interval_error_le_vaughan (2*D) X T k D hD hk).trans
   (add_le_add hshort (by
     convert mulLeft_le hbilin hC using 1
     ring))
 apply (mul_le_mul_iff_right₀ hDr).mp
 convert h using 1
 unfold highCondBound
 ring
lemma highCondBlockBound_antitone_radius (Q X T k:ℕ) {R D:ℕ}
   (hR:1 ≤ R) (hRD:R ≤ D) :
   highCondBound Q X T D k ≤ highCondBound Q X T R k:= by
 have hdiv:4*(X:ℝ)/(D:ℝ) ≤ 4*(X:ℝ)/(R:ℝ) :=
   divLeft_le (by positivity) (by exact_mod_cast (show 0 < R by omega))
     (by exact_mod_cast hRD)
 have hC:0 ≤ (k:ℝ)*((k:ℝ)+1)*realLog (X+1:ℕ):= by
   have h:=log_nat_nonneg (X+1)
   positivity
 unfold highCondBound
 exact add_le_add le_rfl (mulLeft_le
   (add_le_add (add_le_add hdiv le_rfl) le_rfl) hC)
lemma sum_Ioc_dyadic {A:Type*} [AddCommMonoid A] (F:ℕ→A) (r n:ℕ) :
   (∑ d∈IocF (2^r) (2^(r+n)),F d)=
     ∑ j∈rangeF n,∑ d∈IocF (2^(r+j)) (2^(r+j+1)),F d:= by
 induction n with
 | zero => simp
 | succ n ih =>
   rw [sum_range_succ,←ih]
   exact (Finset.sum_Ioc_consecutive F (show 2^r ≤ 2^(r+n) from
     pow_le_pow_right₀ (by omega) (by omega))
     (show 2^(r+n) ≤ 2^(r+n+1) from pow_le_pow_right₀ (by omega) (by omega))).symm
lemma high_cond_error_le (X T k r n:ℕ) (hk:X+1 ≤ 2^k) :
   (∑ d∈IocF (2^r) (2^(r+n)),primMass (X:ℝ) d/(d.totient:ℝ)) ≤
     (n:ℝ)*highCondBound (2^(r+n)) X T (2^r) k:= by
 rw [sum_Ioc_dyadic]
 calc
   _ ≤ ∑ _j∈rangeF n,highCondBound (2^(r+n)) X T (2^r) k:= by
     apply sum_le_sum
     intro j hj
     have hjn:=mem_rangeF.mp hj
     have hD:1 ≤ 2^(r+j):= one_le_pow₀ (by omega)
     have hpow:2^(r+j+1)=2*2^(r+j):= by rw [pow_succ]; omega
     rw [hpow]
     apply (cond_doubling_error_le (2^(r+n)) X T k (2^(r+j)) hD ?_ hk).trans
     · exact highCondBlockBound_antitone_radius _ _ _ _ (one_le_pow₀ (by omega))
         (pow_le_pow_right₀ (by omega) (by omega))
     · rw [←hpow]
       exact pow_le_pow_right₀ (by omega) (by omega)
   _ = _:= by simp
lemma endpt_errors_finite_vaughan_reduction (X T k r n:ℕ) (hk:X+1 ≤ 2^k) :
   (∑ q∈IccF 1 (2^(r+n)),(endErr (X:ℝ) q:ℝ)) ≤
     ((∑ d∈IccF 1 (2^r),primMass (X:ℝ) d/(d.totient:ℝ))+
       (n:ℝ)*highCondBound (2^(r+n)) X T (2^r) k)*(harmonic (2^(r+n)):ℝ)^2+
     ((2^(r+n):ℕ):ℝ)*(Nat.log 2 X:ℝ)*realLog (2^(r+n):ℕ):= by
 have hR:2^r ≤ 2^(r+n):= pow_le_pow_right₀ (by omega) (by omega)
 have hRpos:1 ≤ 2^r:= one_le_pow₀ (by omega)
 have he:IccF 1 (2^(r+n))=IccF 1 (2^r)∪IocF (2^r) (2^(r+n)):= by
   ext d
   simp only [memIccF,mem_unionF,memIocF]
   omega
 have hd:Disjoint (IccF 1 (2^r)) (IocF (2^r) (2^(r+n))):= by
   apply disjoint_leftF.mpr
   intro d h1 h2
   have h1':=memIccF.mp h1
   have h2':=memIocF.mp h2
   omega
 have h:=endptErrors_le_prim_wted_sum (X:ℝ) (2^(r+n))
 simp only [floor_natCast] at h
 apply h.trans
 rw [he,sum_union hd]
 exact add_le_add (mulRight_le
   (add_le_add le_rfl (high_cond_error_le X T k r n hk)) (sq_nonneg _)) le_rfl
lemma endpt_errors_finite_vaughan_reduction_of_le (X T k r n Q:ℕ)
   (hk:X+1 ≤ 2^k) (hQ:Q ≤ 2^(r+n)) :
   (∑ q∈IccF 1 Q,(endErr (X:ℝ) q:ℝ)) ≤
     ((∑ d∈IccF 1 (2^r),primMass (X:ℝ) d/(d.totient:ℝ))+
       (n:ℝ)*highCondBound (2^(r+n)) X T (2^r) k)*(harmonic (2^(r+n)):ℝ)^2+
     ((2^(r+n):ℕ):ℝ)*(Nat.log 2 X:ℝ)*realLog (2^(r+n):ℕ):= by
 apply le_trans ?_ (endpt_errors_finite_vaughan_reduction X T k r n hk)
 apply sum_le_sum_of_subset_of_nonneg
 · intro q hq
   have h:=memIccF.mp hq
   exact memIccF.mpr ⟨h.1,h.2.trans hQ⟩
 · intro q _ _
   exact NNReal.coe_nonneg _
lemma endptError_le_floor (x:ℝ) (q:ℕ) :
   (endErr x q:ℝ) ≤ (endErr (⌊x⌋₊:ℝ) q:ℝ)+
     |x-(⌊x⌋₊:ℝ)|/(q.totient:ℝ):= by
 have hb:0 ≤ (endErr (⌊x⌋₊:ℝ) q:ℝ)+|x-(⌊x⌋₊:ℝ)|/(q.totient:ℝ):= by positivity
 change (endErr x q:ℝ) ≤
   ((⟨(endErr (⌊x⌋₊:ℝ) q:ℝ)+|x-(⌊x⌋₊:ℝ)|/(q.totient:ℝ),hb⟩:NNReal):ℝ)
 apply NNReal.coe_le_coe.mpr
 apply Finset.sup_le
 intro c hc
 split_ifs with hcop
 · apply NNReal.coe_le_coe.mp
   change |residuePrefix mangoldt ⌊x⌋₊ q c-x/q.totient| ≤ _
   calc
     _ ≤ |residuePrefix mangoldt ⌊x⌋₊ q c-(⌊x⌋₊:ℝ)/q.totient|+
         |(⌊x⌋₊:ℝ)/q.totient-x/q.totient|:= abs_sub_le _ _ _
     _ ≤ (endErr (⌊x⌋₊:ℝ) q:ℝ)+|x-(⌊x⌋₊:ℝ)|/(q.totient:ℝ):= by
       apply add_le_add (endptClassError_le ⌊x⌋₊ (mem_rangeF.mp hc) hcop)
       rw [←sub_div,abs_div,abs_of_nonneg (show (0:ℝ) ≤ q.totient from cast_nonneg _),abs_sub_comm]
 · exact bot_le
lemma sum_endptError_le_floor (x:ℝ) (Q:ℕ) :
   (∑ q∈IccF 1 Q,(endErr x q:ℝ)) ≤
     (∑ q∈IccF 1 Q,(endErr (⌊x⌋₊:ℝ) q:ℝ))+
       |x-(⌊x⌋₊:ℝ)| *(harmonic Q:ℝ)^2:= by
 apply (sum_le_sum (fun q _ => endptError_le_floor x q)).trans
 rw [sum_add_distrib]
 apply add_le_add le_rfl
 calc
   _ = |x-(⌊x⌋₊:ℝ)| *(∑ q∈IccF 1 Q,(1:ℝ)/(q.totient:ℝ)):= by
     rw [mul_sum]
     apply sum_congr rfl
     intro q _
     ring
   _ ≤ _:= mulLeft_le (sum_phi_recip_le Q) (abs_nonneg _)
lemma sum_endptError_le_floor_add_harm {x:ℝ} (hx:0 ≤ x) (Q:ℕ) :
   (∑ q∈IccF 1 Q,(endErr x q:ℝ)) ≤
     (∑ q∈IccF 1 Q,(endErr (⌊x⌋₊:ℝ) q:ℝ))+(harmonic Q:ℝ)^2:= by
 apply (sum_endptError_le_floor x Q).trans
 apply add_le_add le_rfl
 have h1:0 ≤ x-(⌊x⌋₊:ℝ):= sub_nonneg.mpr (floor_le hx)
 have h2:|x-(⌊x⌋₊:ℝ)| ≤ 1:= by
   rw [abs_of_nonneg h1]
   have h:=lt_floor_add_one x
   linarith
 simpa only [one_mul] using mulRight_le h2 (sq_nonneg (harmonic Q:ℝ))
open Filter Topology
def SiegelWalfisz:Prop :=
 ∀ A B:ℝ, 0 < A → 0 < B → ∃ M:ℝ, 0 < M ∧ ∃ x₀:ℝ, 1 < x₀ ∧
   ∀ x:ℝ, x₀ ≤ x → ∀ d:ℕ, 0 < d → (d:ℝ) ≤ (realLog x)^B →
     ∀ χ:DCh d, χ.IsPrimitive →
       ‖charErr x χ‖ ≤ M*x*(realLog x)^(-A)
lemma primErrorMass_div_le {x M:ℝ} (hM:0 ≤ M) {d:ℕ} (hd:0 < d)
   (h:∀ χ:DCh d, χ.IsPrimitive → ‖charErr x χ‖ ≤ M) :
   primMass x d/(d.totient:ℝ) ≤ M:= by
 classical
 let:NeZero d:= ⟨by omega⟩
 have hphi:0 < (d.totient:ℝ):= by exact_mod_cast totient_pos.mpr hd
 have hcard:Fintype.card (DCh d) = d.totient:= by
   simpa only [Nat.card_eq_fintype_card] using
     DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
 apply (div_le_iff₀ hphi).mpr
 calc
   _ ≤ ∑ _χ ∈ (univF:Finset (DCh d)).filter
       DirichletCharacter.IsPrimitive, M:= by
     exact sum_le_sum (fun χ hχ => h χ (mem_filter.mp hχ).2)
   _ ≤ ∑ _χ:DCh d, M :=
     sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => hM)
   _ = _:= by simp [hcard, mul_comm]
lemma small_cond_mass_le {x M:ℝ} (hM:0 ≤ M) (R:ℕ)
   (h:∀ d:ℕ, 0 < d → d ≤ R → ∀ χ:DCh d,
     χ.IsPrimitive → ‖charErr x χ‖ ≤ M) :
   (∑ d ∈ IccF 1 R, primMass x d/(d.totient:ℝ)) ≤ (R:ℝ)*M:= by
 calc
   _ ≤ ∑ _d ∈ IccF 1 R, M:= by
     apply sum_le_sum
     intro d hd
     obtain ⟨hd0, hdR⟩:= memIccF.mp hd
     exact primErrorMass_div_le hM (by omega) (h d (by omega) hdR)
   _ = _:= by simp
def dyadicExponent (x:ℝ):ℕ:= Nat.log 2 ⌊x⌋₊+1
lemma dyadicExponent_mono:Monotone dyadicExponent:= by
 intro x y hxy
 exact add_le_add_rightN (Nat.log_mono_right (floor_mono hxy)) 1
lemma dyadicUpper_bounds {x:ℝ} (hx:1 ≤ x) :
   x < ((2^(dyadicExponent x):ℕ):ℝ) ∧ ((2^(dyadicExponent x):ℕ):ℝ) ≤ 2*x:= by
 have hf:0 < ⌊x⌋₊:= Nat.floor_pos.mpr hx
 have hlo:= Nat.lt_pow_succ_log_self (by norm_num:1 < 2) ⌊x⌋₊
 have hup:= Nat.pow_log_le_self 2 (by omega:⌊x⌋₊ ≠ 0)
 constructor
 · apply (lt_floor_add_one x).trans_le
   exact_mod_cast hlo
 · unfold dyadicExponent
   rw [pow_succ]
   push_cast
   have hh:((2^(Nat.log 2 ⌊x⌋₊):ℕ):ℝ) ≤ x :=
     (by exact_mod_cast hup:((2^(Nat.log 2 ⌊x⌋₊):ℕ):ℝ) ≤ ⌊x⌋₊).trans
       (floor_le (by linarith))
   push_cast at hh
   nlinarith
lemma log_add_one_le_twice {X:ℕ} (hX:2 ≤ X) :
   realLog (X+1:ℕ) ≤ 2*realLog (X:ℝ):= by
 have hx:(2:ℝ) ≤ X:= by exact_mod_cast hX
 calc
   _ ≤ realLog ((X:ℝ)^2):= log_le_log (by positivity) (by push_cast; nlinarith)
   _ = _:= by rw [log_powR]; ring
lemma vaughanBinaryExponent_bounds {X:ℕ} (hX:2 ≤ X) (hL:1 ≤ realLog (X:ℝ)) :
   X+1 ≤ 2^(dyadicExponent (X+1:ℕ)) ∧
     (dyadicExponent (X+1:ℕ):ℝ) ≤ 6*realLog (X:ℝ):= by
 constructor
 · exact_mod_cast (dyadicUpper_bounds (show (1:ℝ) ≤ (X+1:ℕ) by exact_mod_cast (by omega:1 ≤ X+1))).1.le
 · rw [dyadicExponent, floor_natCast]
   push_cast
   have hn:= Real.natLog_le_logb (X+1) 2
   have hl2:(1:ℝ)/2 ≤ realLog 2:= by linarith [Real.log_two_gt_d9]
   have hd:realLog (X+1:ℕ)/realLog 2 ≤ 4*realLog (X:ℝ):= by
     apply (div_le_iff₀ (log_posR (by norm_num:(1:ℝ)<2))).mpr
     have h:= log_add_one_le_twice hX
     nlinarith
   norm_num only [Real.logb, Nat.cast_ofNat] at hn
   linarith
lemma vaughanShortBound_power_le {Q X T:ℕ} (hX:2 ≤ X)
   (hL:1 ≤ realLog (X:ℝ)) (hQX:Q ≤ X)
   (hQ:(Q:ℝ) ≤ 4*(X:ℝ)^(1/2:ℝ))
   (hT:(T:ℝ) ≤ (X:ℝ)^(1/16:ℝ)) :
   shortVBound Q X T ≤ 32*(X:ℝ)^(3/8:ℝ)*(realLog (X:ℝ))^2:= by
 let x:ℝ:= X
 let L:ℝ:= realLog x
 have hx1:1 ≤ x:= by dsimp [x]; exact_mod_cast (by omega:1 ≤ X)
 have hx:0 < x:= lt_of_lt_of_le zero_lt_one hx1
 have hL0:0 ≤ L:= by dsimp [L,x]; linarith
 have htX:(T:ℝ) ≤ x:= hT.trans (by
   simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hx1
     (by norm_num:(1/16:ℝ) ≤ 1))
 have htL:realLog (T:ℝ) ≤ L:= logN_mono (by change (T:ℝ) ≤ (X:ℝ) at htX; exact_mod_cast htX)
 have hqL:realLog (Q:ℝ) ≤ L:= logN_mono hQX
 have hxxL:realLog (X+1:ℕ) ≤ 2*L:= log_add_one_le_twice hX
 have hqroot:sqrtR Q ≤ 2*x^(1/4:ℝ):= by
   apply (sqrt_le_sqrt hQ).trans_eq
   rw [Real.sqrt_mul (by norm_num:(0:ℝ) ≤ 4), sqrt_eq_rpow,
     sqrt_eq_rpow, ←rpow_mul hx.le]
   norm_num
 have hK:sqrtR Q*(1+realLog Q) ≤ 4*x^(1/4:ℝ)*L:= by
   calc
     _ ≤ (2*x^(1/4:ℝ))*(2*L):= mul_le_mul hqroot (by dsimp [L,x] at *; linarith)
       (by have hh:=log_nat_nonneg Q; linarith) (by positivity)
     _ = _:= by ring
 have ht2:((T*T:ℕ):ℝ) ≤ x^(1/8:ℝ):= by
   calc
     _ = (T:ℝ)^2:= by push_cast; ring
     _ ≤ (x^(1/16:ℝ))^2:= pow_le_pow_left₀ (cast_nonneg T) hT 2
     _ = _:= by rw [←rpow_natCast,←rpow_mul hx.le]; norm_num
 have httL:realLog (T*T:ℕ) ≤ 2*L:= by
   calc
     _ = 2*realLog (T:ℝ):= by rw [cast_mul, ←pow_two,log_powR]; norm_num
     _ ≤ _:= by linarith
 have he1:x^(1/16:ℝ) ≤ x^(3/8:ℝ) :=
   rpow_le_rpow_of_exponent_le hx1 (by norm_num)
 have he2:x^(5/16:ℝ) ≤ x^(3/8:ℝ) :=
   rpow_le_rpow_of_exponent_le hx1 (by norm_num)
 have h1:(T:ℝ)*realLog T ≤ x^(3/8:ℝ)*L^2:= by
   calc
     _ ≤ x^(3/8:ℝ)*L:= mul_le_mul (hT.trans he1) htL (log_nat_nonneg _) (by positivity)
     _ ≤ _:= mulLeft_le (by dsimp [L,x] at *; nlinarith) (by positivity)
 have h2:(T:ℝ)*(2*realLog (X+1:ℕ)*(sqrtR Q*(1+realLog Q))) ≤
     16*x^(3/8:ℝ)*L^2:= by
   calc
     _ ≤ x^(1/16:ℝ)*(2*(2*L)*(4*x^(1/4:ℝ)*L)):= by gcongr
     _ = 16*x^(5/16:ℝ)*L^2:= by rw [show (5/16:ℝ)=1/16+1/4 by norm_num,rpow_add hx]; ring
     _ ≤ _:= by gcongr
 have h3:(((T*T:ℕ):ℝ)*realLog (T*T:ℕ))*(sqrtR Q*(1+realLog Q)) ≤
     8*x^(3/8:ℝ)*L^2:= by
   calc
     _ ≤ (x^(1/8:ℝ)*(2*L))*(4*x^(1/4:ℝ)*L):= by gcongr
     _ = _:= by rw [show (3/8:ℝ)=1/8+1/4 by norm_num,rpow_add hx]; ring
 unfold shortVBound
 dsimp only
 change _ ≤ 32*x^(3/8:ℝ)*L^2
 nlinarith [mul_nonneg (rpow_nonneg hx.le (3/8:ℝ)) (sq_nonneg L)]
lemma condHarmBound_le {Q X:ℕ} (hQ:Q ≤ X)
   (hL:1 ≤ realLog (X:ℝ)) :
   condHarmBound Q ≤ 3*realLog (X:ℝ):= by
 unfold condHarmBound
 rw [cast_pow,log_powR]
 have h:= logN_mono hQ
 norm_num only [Nat.cast_ofNat]
 linarith
lemma sqrt_condHarmBound_le {Q X:ℕ} (hQ:Q ≤ X)
   (hL:1 ≤ realLog (X:ℝ)) :
   sqrtR (condHarmBound Q) ≤ 2*realLog (X:ℝ):= by
 apply (sqrt_le_sqrt (condHarmBound_le hQ hL)).trans
 apply (Real.sqrt_le_left (by linarith)).mpr
 nlinarith
lemma rpow_absorption {x L a b c:ℝ} (hx:0 < x) (hL:0 < L)
   (h:L^a ≤ x^b):x^(1-b)*L^c ≤ x*L^(c-a):= by
 calc
   _ = (x^(1-b)*L^(c-a))*L^a:= by rw [mul_assoc,←rpow_add hL,sub_add_cancel]
   _ ≤ (x^(1-b)*L^(c-a))*x^b :=
     mulLeft_le h (by positivity)
   _ = _:= by rw [mul_right_comm,←rpow_add hx,sub_add_cancel,rpow_one]
lemma rpow_absorption_of_exponents {x L a b a' b' c:ℝ}
   (hx:1 ≤ x) (hL:1 ≤ L) (h:L^a ≤ x^b) (ha:a' ≤ a) (hb:b ≤ b') :
   x^(1-b')*L^c ≤ x*L^(c-a') :=
 rpow_absorption (lt_of_lt_of_le zero_lt_one hx) (lt_of_lt_of_le zero_lt_one hL)
   ((rpow_le_rpow_of_exponent_le hL ha).trans
     (h.trans (rpow_le_rpow_of_exponent_le hx hb)))
lemma eventually_log_rpow_le_rpow (a:ℝ) {s:ℝ} (hs:0 < s) :
   ∀ᶠ x:ℝ in atTop, (realLog x)^a ≤ x^s:= by
 filter_upwards [(isLittleO_log_rpow_rpow_atTop a hs).bound (by norm_num:(0:ℝ)<1),
   eventually_ge_atTop (1:ℝ)] with x h hx
 simpa only [norm_eq_absR, abs_of_nonneg (rpow_nonneg (log_nonnegR hx) _),
   abs_of_nonneg (rpow_nonneg (by linarith:0≤x) _),one_mul] using h
lemma highCondBlockBound_log_le {Q X T R k:ℕ} {A:ℝ}
   (hA:0 < A) (hX:2 ≤ X) (hL:1 ≤ realLog (X:ℝ)) (hQX:Q ≤ X)
   (hQ:(Q:ℝ) ≤ 4*(X:ℝ)^(1/2:ℝ)*(realLog (X:ℝ))^(-A-10))
   (hR:(realLog (X:ℝ))^(A+10) ≤ (R:ℝ))
   (hk:(k:ℝ) ≤ 6*realLog (X:ℝ))
   (hT:(T:ℝ) ≤ (X:ℝ)^(1/16:ℝ))
   (hTroot:(X:ℝ)^(1/32:ℝ) ≤ sqrtR (T+1:ℕ))
   (hpower:(realLog (X:ℝ))^(A+10) ≤ (X:ℝ)^(1/32:ℝ)) :
   highCondBound Q X T R k ≤
     8000*(X:ℝ)*(realLog (X:ℝ))^(-A-3):= by
 let x:ℝ:= X
 let L:ℝ:= realLog x
 have hx1:1 ≤ x:= by dsimp [x]; exact_mod_cast (by omega:1 ≤ X)
 have hx:0 < x:= lt_of_lt_of_le zero_lt_one hx1
 have hL1:1 ≤ L:= hL
 have hL0:0 < L:= lt_of_lt_of_le zero_lt_one hL1
 have hneg:L^(-A-10) ≤ 1:= by
   simpa only [rpow_zero] using rpow_le_rpow_of_exponent_le hL1
     (show -A-10 ≤ 0 by linarith)
 have hQweak:(Q:ℝ) ≤ 4*x^(1/2:ℝ):= by
   apply hQ.trans
   exact (mulLeft_le hneg (by positivity)).trans_eq (mul_one _)
 have hsnonneg:= vaughanShortBound_nonneg Q X T
 have hHnonneg:= (condHarmBound_pos Q).le
 have hshort:= vaughanShortBound_power_le hX hL hQX hQweak hT
 have hshortAbs:x^(7/8:ℝ)*L^2 ≤ x*L^(-A-3):= by
   convert rpow_absorption_of_exponents (c:=2) hx1 hL1 hpower
     (show A+5 ≤ A+10 by linarith) (show (1/32:ℝ) ≤ 1/8 by norm_num) using 1 <;> norm_num
   all_goals ring_nf
   all_goals simp
 have hshortTotal:2*(Q:ℝ)*shortVBound Q X T ≤ 256*x*L^(-A-3):= by
   calc
     _ ≤ 2*(4*x^(1/2:ℝ))*(32*x^(3/8:ℝ)*L^2):= by gcongr
     _ = 256*(x^(7/8:ℝ)*L^2):= by rw [show (7/8:ℝ)=1/2+3/8 by norm_num, rpow_add hx]; ring
     _ ≤ _:= by nlinarith [hshortAbs]
 have hcoef:(k:ℝ)*((k:ℝ)+1)*realLog (X+1:ℕ) ≤ 84*L^3:= by
   calc
     _ ≤ (6*L)*(7*L)*(2*L):= by
       gcongr
       · dsimp [L,x] at *; linarith
       · exact log_add_one_le_twice hX
     _ = _:= by ring
 have hRpos:0 < (R:ℝ):= (rpow_pos_of_pos hL0 _).trans_le hR
 have hb1:4*x/(R:ℝ) ≤ 4*x*L^(-A-6):= by
   calc
     _ ≤ 4*x/L^(A+10):= divLeft_le (by positivity)
       (rpow_pos_of_pos hL0 _) hR
     _ = 4*x*L^(-A-10):= by rw [show -A-10=-(A+10) by ring,rpow_neg hL0.le,div_eq_mul_inv]
     _ ≤ _:= mulLeft_le
       (rpow_le_rpow_of_exponent_le hL1 (by linarith)) (by positivity)
 have habs2:x^(31/32:ℝ)*L ≤ x*L^(-A-6):= by
   convert rpow_absorption_of_exponents (c:=1) hx1 hL1 hpower
     (show A+7 ≤ A+10 by linarith) (le_refl (1/32:ℝ)) using 1 <;> norm_num
   all_goals ring_nf
   all_goals simp
 have hb2:16*sqrtR (condHarmBound Q)*x/sqrtR (T+1:ℕ) ≤
     32*x*L^(-A-6):= by
   calc
     _ ≤ 16*(2*L)*x/x^(1/32:ℝ):= by
       apply div_le_div₀ (by positivity) ?_ (rpow_pos_of_pos hx _) hTroot
       gcongr
       exact sqrt_condHarmBound_le hQX hL
     _ = 32*(x^(31/32:ℝ)*L):= by
       rw [show (31/32:ℝ)=1-1/32 by norm_num,Real.rpow_sub hx,rpow_one]
       ring
     _ ≤ _:= by nlinarith [habs2]
 have hb3:4*(Q:ℝ)*condHarmBound Q*sqrtR X ≤ 48*x*L^(-A-6):= by
   calc
     _ ≤ 4*(4*x^(1/2:ℝ)*L^(-A-10))*(3*L)*x^(1/2:ℝ):= by
       rw [sqrt_eq_rpow]
       gcongr
       exact condHarmBound_le hQX hL
     _ = 48*x*L^(-A-9):= by
       rw [show -A-9=(-A-10)+1 by ring,rpow_add hL0,rpow_one]
       have hh:x^(1/2:ℝ)*x^(1/2:ℝ)=x:= by rw [←rpow_add hx]; norm_num
       calc
         _ = 48*(x^(1/2:ℝ)*x^(1/2:ℝ))*(L^(-A-10)*L):= by ring
         _ = _:= by rw [hh]
     _ ≤ _:= mulLeft_le
       (rpow_le_rpow_of_exponent_le hL1 (by linarith)) (by positivity)
 have hbracket:= add_le_add (add_le_add hb1 hb2) hb3
 have hlarge:((k:ℝ)*((k:ℝ)+1)*realLog (X+1:ℕ))*
     (4*x/(R:ℝ)+16*sqrtR (condHarmBound Q)*x/sqrtR (T+1:ℕ)+
       4*(Q:ℝ)*condHarmBound Q*sqrtR X) ≤ 7056*x*L^(-A-3):= by
   calc
     _ ≤ (84*L^3)*(84*x*L^(-A-6)):= by
       apply mul_le_mul hcoef (by linarith [hbracket]) (by positivity) (by positivity)
     _ = _:= by
       rw [show -A-3=(-A-6)+3 by ring,rpow_add hL0]
       norm_num
       ring
 unfold highCondBound
 change _ ≤ 8000*x*L^(-A-3)
 nlinarith [mul_pos hx (rpow_pos_of_pos hL0 (-A-3))]
end PrimeGaps
end OAI
namespace OAI
namespace PrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
open Filter Topology
lemma exists_vaughan_log_parameters {A:ℝ} (hA:0 < A) {X:ℕ}
   (hX:16 ≤ X) (hL:2 ≤ realLog (X:ℝ))
   (hpower:(realLog (X:ℝ))^(A+10) ≤ (X:ℝ)^(1/32:ℝ)) :
   ∃ T k r n:ℕ,
     X+1 ≤ 2^k ∧
     2*(X:ℝ)^(1/2:ℝ)*(realLog (X:ℝ))^(-A-10) ≤ ((2^(r+n):ℕ):ℝ) ∧
     2^(r+n) ≤ X ∧
     ((2^(r+n):ℕ):ℝ) ≤ 4*(X:ℝ)^(1/2:ℝ)*(realLog (X:ℝ))^(-A-10) ∧
     (realLog (X:ℝ))^(A+10) ≤ ((2^r:ℕ):ℝ) ∧
     ((2^r:ℕ):ℝ) ≤ 2*(realLog (X:ℝ))^(A+10) ∧
     (n:ℝ) ≤ 6*realLog (X:ℝ) ∧
     (k:ℝ) ≤ 6*realLog (X:ℝ) ∧
     (T:ℝ) ≤ (X:ℝ)^(1/16:ℝ) ∧
     (X:ℝ)^(1/32:ℝ) ≤ sqrtR (T+1:ℕ):= by
 let x:ℝ:= X
 let L:ℝ:= realLog x
 let B:ℝ:= A+10
 let y:ℝ:= 2*x^(1/2:ℝ)*L^(-B)
 let T:ℕ:= ⌊x^(1/16:ℝ)⌋₊
 let k:ℕ:= dyadicExponent (X+1:ℕ)
 let r:ℕ:= dyadicExponent (L^B)
 let m:ℕ:= dyadicExponent y
 have hx16:(16:ℝ) ≤ x:= by dsimp [x]; exact_mod_cast hX
 have hx1:1 ≤ x:= by linarith
 have hx:0 < x:= by linarith
 have hL1:1 ≤ L:= by dsimp [L,x]; linarith
 have hL0:0 < L:= by linarith
 have hB:0 < B:= by dsimp [B]; linarith
 have hLB:1 ≤ L^B:= one_le_rpow hL1 hB.le
 have hneg:L^(-B) ≤ 1:= by simpa only [rpow_zero] using rpow_le_rpow_of_exponent_le hL1 (neg_nonpos.mpr hB.le)
 have hLL:L^B*L^B ≤ x^(1/2:ℝ):= by
   calc
     _ ≤ x^(1/32:ℝ)*x^(1/32:ℝ):= mul_le_mul hpower hpower (by positivity) (by positivity)
     _ = x^(1/16:ℝ):= by rw [←rpow_add hx]; norm_num
     _ ≤ _:= rpow_le_rpow_of_exponent_le hx1 (by norm_num)
 have heB:-B = -A-10:= by dsimp [B]; ring
 have hyeq:y = 2*(X:ℝ)^(1/2:ℝ)*(realLog (X:ℝ))^(-A-10):= by simp only [y,heB,L,x]
 have hLy:L^B ≤ y:= by
   have he:L^B*L^(-B)=1:= by rw [←rpow_add hL0]; simp
   calc
     _ = (L^B*L^B)*L^(-B):= by rw [mul_assoc,he,mul_one]
     _ ≤ x^(1/2:ℝ)*L^(-B):= mulRight_le hLL (by positivity)
     _ ≤ y:= by dsimp [y]; nlinarith [mul_nonneg (rpow_nonneg hx.le (1/2:ℝ)) (rpow_nonneg hL0.le (-B))]
 have hy1:1 ≤ y:= hLB.trans hLy
 have hry:r ≤ m:= dyadicExponent_mono hLy
 have hrbounds:= dyadicUpper_bounds hLB
 have hmbounds:= dyadicUpper_bounds hy1
 have hsqrt:4*x^(1/2:ℝ) ≤ x:= by
   rw [←sqrt_eq_rpow]
   have hs:sqrtR x ≤ x/4:= by
     apply (Real.sqrt_le_left (by positivity)).mpr
     nlinarith
   linarith
 have hymX:2*y ≤ x:= by
   calc
     _ = 4*x^(1/2:ℝ)*L^(-B):= by dsimp [y]; ring
     _ ≤ 4*x^(1/2:ℝ):= (mulLeft_le hneg (by positivity)).trans_eq (mul_one _)
     _ ≤ _:= hsqrt
 have hmX:2^m ≤ X:= by
   have hh:((2^m:ℕ):ℝ) ≤ (X:ℝ):= hmbounds.2.trans hymX
   exact_mod_cast hh
 have hymk:y ≤ (X+1:ℕ):= by
   have hy0:0 ≤ y:= by positivity
   have hyx:y ≤ x:= by linarith
   push_cast
   change y ≤ x+1
   linarith
 have hmk:m ≤ k:= dyadicExponent_mono hymk
 have hkbounds:= vaughanBinaryExponent_bounds (show 2 ≤ X by omega) (show 1 ≤ realLog (X:ℝ) by linarith)
 have hrnm:r+(m-r)=m:= Nat.add_sub_of_le hry
 refine ⟨T,k,r,m-r,hkbounds.1,?_,?_,?_,?_,?_,?_,hkbounds.2,?_,?_⟩
 · rw [hrnm,←hyeq]
   exact hmbounds.1.le
 · simpa only [hrnm] using hmX
 · rw [hrnm]
   calc
     _ ≤ 2*y:= hmbounds.2
     _ = _:= by rw [hyeq]; ring
 · exact hrbounds.1.le
 · exact hrbounds.2
 · exact (by exact_mod_cast (sub_leN m r).trans hmk:((m-r:ℕ):ℝ) ≤ k).trans hkbounds.2
 · exact floor_le (rpow_nonneg hx.le _)
 · have ht:= (lt_floor_add_one (x^(1/16:ℝ))).le
   have hh:= sqrt_le_sqrt ht
   change sqrtR (x^(1/16:ℝ)) ≤ sqrtR ((T:ℝ)+1) at hh
   rw [sqrt_eq_rpow,←rpow_mul hx.le] at hh
   norm_num at hh
   simpa only [Nat.cast_add,cast_one] using hh
lemma endpt_errors_nat_log_bound {A M:ℝ} (hA:0 < A) (hM:0 ≤ M)
   {X Q:ℕ} (hX:16 ≤ X) (hL:2 ≤ realLog (X:ℝ))
   (hpower:(realLog (X:ℝ))^(A+10) ≤ (X:ℝ)^(1/32:ℝ))
   (hQ:(Q:ℝ) ≤ 2*(X:ℝ)^(1/2:ℝ)*(realLog (X:ℝ))^(-A-10))
   (hsmall:∀ d:ℕ, 0 < d → (d:ℝ) ≤ (realLog (X:ℝ))^(A+11) →
     ∀ χ:DCh d, χ.IsPrimitive →
       ‖charErr (X:ℝ) χ‖ ≤ M*(X:ℝ)*(realLog (X:ℝ))^(-2*A-14)) :
   (∑ q∈IccF 1 Q,(endErr (X:ℝ) q:ℝ)) ≤
     (8*M+192024)*(X:ℝ)*(realLog (X:ℝ))^(-A):= by
 obtain ⟨T,k,r,n,hk,hcover,hPX,hP,hRlo,hRhi,hn,hkL,hT,hTroot⟩ :=
   exists_vaughan_log_parameters hA hX hL hpower
 let P:ℕ:= 2^(r+n)
 let R:ℕ:= 2^r
 let x:ℝ:= X
 let L:ℝ:= realLog x
 have hx1:1 ≤ x:= by dsimp [x]; exact_mod_cast (by omega:1 ≤ X)
 have hx:0 < x:= lt_of_lt_of_le zero_lt_one hx1
 have hL1:1 ≤ L:= by dsimp [L,x]; linarith
 have hL0:0 < L:= lt_of_lt_of_le zero_lt_one hL1
 have hQP:Q ≤ P:= by
   change Q ≤ 2^(r+n)
   exact_mod_cast hQ.trans hcover
 have hH:(harmonic P:ℝ) ≤ 2*L:= harm_le_twice_log hPX hL1
 have hH2:(harmonic P:ℝ)^2 ≤ 4*L^2:= by nlinarith [harm_real_nonneg P]
 have hsmallR:(∑ d∈IccF 1 R,primMass x d/(d.totient:ℝ)) ≤
     (R:ℝ)*(M*x*L^(-2*A-14)):= by
   apply small_cond_mass_le (by positivity)
   intro d hd hdR χ hχ
   apply hsmall d hd ?_ χ hχ
   calc
     (d:ℝ) ≤ R:= by exact_mod_cast hdR
     _ ≤ 2*L^(A+10):= hRhi
     _ ≤ L*L^(A+10):= mulRight_le hL (by positivity)
     _ = L^(A+11):= by rw [show A+11=1+(A+10) by ring,rpow_add hL0 1 (A+10),rpow_one]
 have hsmallTotal:(∑ d∈IccF 1 R,primMass x d/(d.totient:ℝ)) *
     (harmonic P:ℝ)^2 ≤ 8*M*x*L^(-A):= by
   calc
     _ ≤ (2*L^(A+10)*(M*x*L^(-2*A-14)))*(4*L^2):= by
       apply mul_le_mul (hsmallR.trans (mulRight_le hRhi (by positivity))) hH2
         (sq_nonneg _) (by positivity)
     _ = 8*M*x*L^(-A-2):= by
       conv_rhs => rw [show -A-2=(A+10)+(-2*A-14)+2 by ring,
         rpow_add hL0,rpow_add hL0,Real.rpow_two]
       ring
     _ ≤ _:= mulLeft_le
       (rpow_le_rpow_of_exponent_le hL1 (by linarith)) (by positivity)
 have hhi:= highCondBlockBound_log_le hA (show 2 ≤ X by omega) hL1 hPX
   hP hRlo hkL hT hTroot hpower
 have hhighTotal:((n:ℝ)*highCondBound P X T R k)*(harmonic P:ℝ)^2 ≤
     192000*x*L^(-A):= by
   calc
     _ ≤ ((6*L)*(8000*x*L^(-A-3)))*(4*L^2):= by
       apply mul_le_mul (mul_le_mul hn hhi (highCondBlockBound_nonneg _ _ _ _ _) (by positivity))
         hH2 (sq_nonneg _) (by positivity)
     _ = _:= by
       conv_rhs => rw [show -A=(-A-3)+1+2 by ring,rpow_add hL0,rpow_add hL0,
         rpow_one,Real.rpow_two]
       ring
 have hlog2:(Nat.log 2 X:ℝ) ≤ 6*L:= by
   have hmono:Nat.log 2 X ≤ dyadicExponent (X+1:ℕ):= by
     unfold dyadicExponent
     rw [floor_natCast]
     exact (Nat.log_mono_right (le_succN X)).trans (le_succN _)
   exact (by exact_mod_cast hmono:(Nat.log 2 X:ℝ) ≤ (dyadicExponent (X+1:ℕ):ℝ)).trans
     (vaughanBinaryExponent_bounds (show 2 ≤ X by omega) hL1).2
 have hlogP:realLog (P:ℝ) ≤ L:= logN_mono hPX
 have hcost:(P:ℝ)*(Nat.log 2 X:ℝ)*realLog P ≤ 24*x*L^(-A):= by
   calc
     _ ≤ (4*x^(1/2:ℝ)*L^(-A-10))*(6*L)*L:= by gcongr
     _ = 24*x^(1/2:ℝ)*L^(-A-8):= by
       rw [show -A-8=(-A-10)+1+1 by ring,rpow_add hL0,rpow_add hL0,rpow_one]
       ring
     _ ≤ _:= by
       have hsx:x^(1/2:ℝ) ≤ x:= by
         simpa only [rpow_one] using (rpow_le_rpow_of_exponent_le hx1
           (by norm_num:(1/2:ℝ) ≤ 1))
       apply mul_le_mul (mulLeft_le hsx (by norm_num:(0:ℝ) ≤ 24))
         (rpow_le_rpow_of_exponent_le hL1 (by linarith)) (by positivity) (by positivity)
 have hfinite:= endpt_errors_finite_vaughan_reduction_of_le X T k r n Q hk hQP
 apply hfinite.trans
 change ((∑ d∈IccF 1 R,primMass x d/(d.totient:ℝ))+
   (n:ℝ)*highCondBound P X T R k)*(harmonic P:ℝ)^2+
     (P:ℝ)*(Nat.log 2 X:ℝ)*realLog P ≤ (8*M+192024)*x*L^(-A)
 rw [add_mul]
 nlinarith [hsmallTotal,hhighTotal,hcost]
lemma endpt_errors_real_log_bound {A M x:ℝ} (hA:0 < A) (hM:0 ≤ M)
   (hx:0 ≤ x) (hX:16 ≤ ⌊x⌋₊) (hL:2 ≤ realLog (⌊x⌋₊:ℝ))
   (hpower:(realLog (⌊x⌋₊:ℝ))^(A+10) ≤ (⌊x⌋₊:ℝ)^(1/32:ℝ))
   (hsmall:∀ d:ℕ, 0 < d → (d:ℝ) ≤ (realLog (⌊x⌋₊:ℝ))^(A+11) →
     ∀ χ:DCh d, χ.IsPrimitive →
       ‖charErr (⌊x⌋₊:ℝ) χ‖ ≤ M*(⌊x⌋₊:ℝ)*(realLog (⌊x⌋₊:ℝ))^(-2*A-14)) :
   (∑ q∈IccF 1 ⌊x^(1/2:ℝ)*(realLog x)^(-(A+10))⌋₊,(endErr x q:ℝ)) ≤
     ((8*M+192028)*(2:ℝ)^A)*x*(realLog x)^(-A):= by
 let X:ℕ:= ⌊x⌋₊
 let Q:ℕ:= ⌊x^(1/2:ℝ)*(realLog x)^(-(A+10))⌋₊
 let L:ℝ:= realLog (X:ℝ)
 have hX16:(16:ℝ) ≤ X:= by
   change (16:ℝ) ≤ (⌊x⌋₊:ℝ)
   exact_mod_cast hX
 have hX1:(1:ℝ) ≤ X:= by linarith
 have hX0:(0:ℝ) < X:= by linarith
 have hfloor:(X:ℝ) ≤ x:= floor_le hx
 have hceil:x < (X:ℝ)+1:= lt_floor_add_one x
 have hL1:1 ≤ L:= by dsimp [L,X]; linarith
 have hL0:0 < L:= by linarith
 have hloglo:L ≤ realLog x:= log_le_log hX0 hfloor
 have hlogx0:0 < realLog x:= hL0.trans_le hloglo
 have hloghi:realLog x ≤ 2*L :=
   calc
     _ ≤ realLog (X+1:ℕ):= log_le_log (hX0.trans_le hfloor) (by push_cast; linarith)
     _ ≤ _:= log_add_one_le_twice (by omega)
 have hroot:x^(1/2:ℝ) ≤ 2*(X:ℝ)^(1/2:ℝ):= by
   rw [←sqrt_eq_rpow,←sqrt_eq_rpow]
   calc
     _ ≤ sqrtR (4*(X:ℝ)):= sqrt_le_sqrt (by linarith)
     _ = _:= by rw [Real.sqrt_mul (by norm_num:(0:ℝ) ≤ 4)]; norm_num
 have hQ:(Q:ℝ) ≤ 2*(X:ℝ)^(1/2:ℝ)*L^(-A-10):= by
   calc
     _ ≤ x^(1/2:ℝ)*(realLog x)^(-(A+10)):= floor_le (by positivity)
     _ ≤ (2*(X:ℝ)^(1/2:ℝ))*L^(-(A+10)):= mul_le_mul hroot
       (rpow_le_rpow_of_nonpos hL0 hloglo (by linarith)) (by positivity) (by positivity)
     _ = _:= by congr 1; congr 1; ring
 have hneg:L^(-A-10) ≤ 1:= by
   simpa only [rpow_zero] using rpow_le_rpow_of_exponent_le hL1
     (show -A-10 ≤ 0 by linarith)
 have hQX:Q ≤ X:= by
   have hrootsmall:2*(X:ℝ)^(1/2:ℝ) ≤ X:= by
     rw [←sqrt_eq_rpow]
     have hs:sqrtR (X:ℝ) ≤ (X:ℝ)/2:= by
       apply (Real.sqrt_le_left (by positivity)).mpr
       nlinarith
     linarith
   have hh₁:2*(X:ℝ)^(1/2:ℝ)*L^(-A-10) ≤ 2*(X:ℝ)^(1/2:ℝ):= by
     simpa only [mul_one] using mulLeft_le hneg
       (by positivity:0 ≤ 2*(X:ℝ)^(1/2:ℝ))
   have hh:(Q:ℝ) ≤ X:= hQ.trans (hh₁.trans hrootsmall)
   exact_mod_cast hh
 have hnat:= endpt_errors_nat_log_bound hA hM hX hL hpower hQ hsmall
 have hH:(harmonic Q:ℝ) ≤ 2*L:= harm_le_twice_log hQX hL1
 have habs:L^2 ≤ (X:ℝ)*L^(-A):= by
   convert rpow_absorption_of_exponents (c:=2) hX1 hL1 hpower
     (show A+2 ≤ A+10 by linarith) (show (1/32:ℝ) ≤ 1 by norm_num) using 1 <;> norm_num
 have htotal:(∑ q∈IccF 1 Q,(endErr x q:ℝ)) ≤
     (8*M+192028)*(X:ℝ)*L^(-A):= by
   have hh:= sum_endptError_le_floor_add_harm hx Q
   have hH2:(harmonic Q:ℝ)^2 ≤ 4*L^2:= by nlinarith [harm_real_nonneg Q]
   nlinarith [hnat,hh,habs,hH2]
 have hlogscale:L^(-A) ≤ (2:ℝ)^A*(realLog x)^(-A):= by
   calc
     _ ≤ (realLog x/2)^(-A):= rpow_le_rpow_of_nonpos (by linarith)
       (by linarith) (by linarith)
     _ = _:= by
       rw [Real.div_rpow (by linarith:0 ≤ realLog x) (by norm_num:(0:ℝ) ≤ 2),
         rpow_neg (by norm_num:(0:ℝ) ≤ 2),div_inv_eq_mul]
       ring
 apply htotal.trans
 calc
   _ ≤ (8*M+192028)*x*((2:ℝ)^A*(realLog x)^(-A)):= by gcongr
   _ = _:= by ring
lemma bombieriVinogradov_of_siegelWalfisz (hs:SiegelWalfisz):BombieriVinogradov:= by
 intro A hA
 obtain ⟨M,hM,x₀,hx₀,hSW⟩:= hs (2*A+14) (A+11) (by linarith) (by linarith)
 refine ⟨A+10,by linarith,(8*M+192028)*(2:ℝ)^A,by positivity,?_⟩
 have hf:Tendsto (fun x:ℝ => (⌊x⌋₊:ℝ)) atTop atTop :=
   tendsto_natCast_atTop_atTop.comp tendsto_nat_floor_atTop
 have he:∀ᶠ x:ℝ in atTop,
     (∑ q∈IccF 1 ⌊x^(1/2:ℝ)*(realLog x)^(-(A+10))⌋₊,(endErr x q:ℝ)) ≤
       ((8*M+192028)*(2:ℝ)^A)*x*(realLog x)^(-A):= by
   filter_upwards [eventually_ge_atTop (0:ℝ),
     tendsto_nat_floor_atTop.eventually (eventually_ge_atTop (16:ℕ)),
     (tendsto_log_atTop.comp hf).eventually_ge_atTop 2,
     hf.eventually_ge_atTop x₀,
     hf.eventually (eventually_log_rpow_le_rpow (A+10) (by norm_num:(0:ℝ)<1/32))]
     with x hx hX hL hxsw hp
   apply endpt_errors_real_log_bound hA hM.le hx hX hL hp
   intro d hd hdL χ hχ
   convert hSW (⌊x⌋₊:ℝ) hxsw d hd hdL χ hχ using 1
   congr 1
   congr 1
   ring
 obtain ⟨z,hz⟩:= eventually_atTop.mp he
 refine ⟨max z 2,by linarith [le_max_right z (2:ℝ)],?_⟩
 intro x hx
 exact hz x ((le_max_left z (2:ℝ)).trans hx)
open Complex Filter Topology
def regL {q:ℕ} [NeZero q] (χ:DCh q):ℂ → ℂ :=
 if χ = 1 then LFunctionTrivChar₁ q else χ.LFunction
def regLogDer {q:ℕ} [NeZero q]
   (χ:DCh q) (s:ℂ):ℂ :=
 -deriv (regL χ) s/regL χ s
lemma poleRemovedL_diff {q:ℕ} [NeZero q]
   (χ:DCh q):Differentiable ℂ (regL χ):= by
 unfold regL
 split_ifs with hχ
 · exact DirichletCharacter.differentiable_LFunctionTrivChar₁ q
 · exact differentiable_LFunction hχ
lemma poleRemovedL_ne_zero {q:ℕ} [NeZero q]
   (χ:DCh q) {s:ℂ} (hs:1 ≤ s.re) :
   regL χ s ≠ 0:= by
 unfold regL
 split_ifs with hχ
 · rcases eq_or_ne s 1 with rfl | hs1
   · exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero q
   · rw [LFunctionTrivChar₁, update_of_ne hs1]
     refine mul_ne_zero (sub_ne_zero.mpr hs1) ?_
     exact DirichletCharacter.LFunction_ne_zero_of_one_le_re 1 (.inr hs1) hs
 · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) hs
lemma primeLogDerivativeRegular_analytAt {q:ℕ} [NeZero q]
   (χ:DCh q) {s:ℂ} (hs:regL χ s ≠ 0) :
   AnalyticAt ℂ (regLogDer χ) s:= by
 have h:= (poleRemovedL_diff χ).analyticAt s
 exact h.deriv.neg.div h hs
lemma primeLogDerivativeRegular_eq {q:ℕ} [NeZero q]
   (χ:DCh q) {s:ℂ} (hs:1 < s.re) :
   regLogDer χ s =
     LSeries (fun n:ℕ => χ (n:ZMod q)*(mangoldt n:ℂ)) s -
       (if χ = 1 then 1/(s-1) else 0):= by
 have hs1:s ≠ 1:= by intro h; simp [h] at hs
 have hL:= DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs
 change LSeries (fun n:ℕ => χ (n:ZMod q)*(mangoldt n:ℂ)) s =
   -deriv (LSeries (fun n:ℕ => χ (n:ZMod q))) s /
     LSeries (fun n:ℕ => χ (n:ZMod q)) s at hL
 rw [hL, ← DirichletCharacter.LFunction_eq_LSeries χ hs,
   ← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs]
 by_cases hχ:χ = 1
 · subst χ
   have hn:= DirichletCharacter.LFunction_ne_zero_of_one_le_re
     (1:DCh q) (.inr hs1) hs.le
   simp only [regLogDer, regL, ↓reduceIte]
   rw [DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one q hs1,
     LFunctionTrivChar₁, update_of_ne hs1]
   change -((s-1)*deriv (charL (1:DCh q)) s +
     charL (1:DCh q) s) /
     ((s-1)*charL (1:DCh q) s) = _
   field_simp
   ring
 · simp [regLogDer, regL, hχ]
end PrimeGaps
end OAI
namespace OAI
namespace PrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
open Filter Topology
open Complex Filter Topology
open Complex Filter Topology Set MeasureTheory Asymptotics
def discrTail (A:ℝ → ℂ) (u:ℝ) (s:ℂ):ℂ :=
 ∫ t in Ioi u, A t*(t:ℂ)^(-(s+1))
lemma discrTail_integrable {A:ℝ → ℂ} {u D:ℝ} (hu:0 < u) (hD:0 ≤ D)
   (hA:Measurable A) (hbound:∀ t, u < t → ‖A t‖ ≤ D) {s:ℂ} (hs:0 < s.re) :
   IntegrableOn (fun t => A t*(t:ℂ)^(-(s+1))) (Ioi u):= by
 have hp:(-(s+1)).re < -1:= by simp only [neg_re,add_re,one_re]; linarith
 have hi:= (integrableOn_Ioi_norm_cpow_of_lt hp hu).const_mul D
 have hm:= (integrableOn_Ioi_cpow_of_lt hp hu).aestronglyMeasurable
 refine hi.mono (hA.aestronglyMeasurable.restrict.mul hm) ?_
 filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
 rw [norm_mul, norm_eq_absR, abs_of_nonneg (mul_nonneg hD (norm_nonneg _))]
 exact mulRight_le (hbound t ht) (norm_nonneg _)
lemma discrTail_norm_le {A:ℝ → ℂ} {u D:ℝ} (hu:0 < u) (_hD:0 ≤ D)
   (_hA:Measurable A) (hbound:∀ t, u < t → ‖A t‖ ≤ D) {s:ℂ} (hs:0 < s.re) :
   ‖discrTail A u s‖ ≤ D*u^(-s.re)/s.re:= by
 have hi:= (integrableOn_Ioi_rpow_of_lt (by linarith:-s.re-1 < -1) hu).const_mul D
 calc
   _ ≤ ∫ t in Ioi u, D*t^(-s.re-1):= by
     apply norm_integral_le_of_norm_le hi
     filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
     rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (hu.trans ht)]
     simp only [neg_re,add_re,one_re,neg_add_rev]
     have he:-1+-s.re = -s.re-1:= by ring
     rw [he]
     exact mulRight_le (hbound t ht) (rpow_nonneg (hu.trans ht).le _)
   _ = _:= by
     rw [integral_const_mul,integral_Ioi_rpow_of_lt (by linarith:-s.re-1 < -1) hu]
     ring_nf
lemma discrTail_eq_mellin {A:ℝ → ℂ} {u:ℝ} (hu:0 ≤ u) (s:ℂ) :
   discrTail A u s = mellin ((Ioi u).indicator A) (-s):= by
 rw [mellin]
 simp_rw [←Set.indicator_smul]
 rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi]
 have he:Ioi u ∩ Ioi 0 = Ioi u:= Set.inter_eq_left.mpr (fun t ht => hu.trans_lt ht)
 rw [he]
 unfold discrTail
 apply setIntegral_congr_fun measurableSet_Ioi
 intro t ht
 simp only [smul_eq_mul]
 rw [mul_comm]
 congr 2
 ring
lemma discrTail_diffAt {A:ℝ → ℂ} {u D:ℝ} (hu:0 < u) (hD:0 ≤ D)
   (hA:Measurable A) (hbound:∀ t, u < t → ‖A t‖ ≤ D) {s:ℂ} (hs:0 < s.re) :
   DifferentiableAt ℂ (discrTail A u) s:= by
 let B:= (Ioi u).indicator A
 have hm:Measurable B:= hA.indicator measurableSet_Ioi
 have hb:∀ t, ‖B t‖ ≤ D:= by
   intro t
   by_cases ht:u < t
   · simpa [B,ht] using hbound t ht
   · simpa [B,ht] using hD
 have hloc:LocallyIntegrableOn B (Ioi 0) :=
   ((locallyIntegrable_const D).mono hm.aestronglyMeasurable
     (.of_forall (fun t => (hb t).trans (le_abs_self D)))).locallyIntegrableOn _
 have htop:B =O[atTop] (fun t:ℝ => t^(-(0:ℝ))):= by
   refine isBigO_iff.mpr ⟨D,Eventually.of_forall ?_⟩
   intro t
   simpa using hb t
 have hbot:B =O[𝓝[>] 0] (fun t:ℝ => t^(-(-s.re-1))):= by
   refine isBigO_iff.mpr ⟨0,?_⟩
   filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hu)] with t ht
   simp [B,not_lt.mpr ht.le]
 have hd:= mellin_differentiableAt_of_isBigO_rpow hloc htop
   (by simpa using hs:(-s).re < 0) hbot (by simp:-s.re-1 < (-s).re)
 have he:discrTail A u = fun z => mellin B (-z):= funext (discrTail_eq_mellin hu.le)
 rw [he]
 exact hd.comp s differentiableAt_id.neg
open Finset
lemma periodic_sum_norm_le {f:ℕ → ℂ} {q:ℕ} (hq:0 < q)
   (hp:∀ n, f (q+n) = f n) (hz:∑ n ∈ range q, f n = 0)
   (hb:∀ n, ‖f n‖ ≤ 1) (N:ℕ):‖∑ n ∈ range N, f n‖ ≤ q:= by
 induction N using Nat.strong_induction_on with
 | h N ih =>
   by_cases hN:N < q
   · calc
       _ ≤ ∑ n ∈ range N, ‖f n‖:= norm_sum_le _ _
       _ ≤ ∑ _n ∈ range N, (1:ℝ):= sum_le_sum (fun n _ => hb n)
       _ = N:= by simp
       _ ≤ q:= by exact_mod_cast hN.le
   · have he:q+(N-q) = N:= Nat.add_sub_of_le (not_lt.mp hN)
     rw [←he, sum_range_add, hz, zero_add]
     simp_rw [hp]
     exact ih _ (Nat.sub_lt (lt_of_lt_of_le hq (not_lt.mp hN)) hq)
lemma char_sum_range_zero {q:ℕ} [NeZero q] {χ:DCh q}
   (hχ:χ ≠ 1):∑ n ∈ range q, χ (n:ZMod q) = 0:= by
 rw [←Fin.sum_univ_eq_sum_range]
 have he:= (ZMod.finEquiv q).toEquiv.sum_comp χ
 cases q with
 | zero => exact (NeZero.ne 0 rfl).elim
 | succ q =>
   have hz:= he.trans (MulChar.sum_eq_zero_of_ne_one hχ)
   change (∑ i:Fin (q+1), χ i) = 0 at hz
   calc
     _ = ∑ i:Fin (q+1), χ (i:Fin (q+1)):= by
       apply sum_congr rfl
       intro i hi
       congr 1
       exact Fin.cast_val_eq_self i
     _ = 0:= hz
lemma char_sum_Icc_norm_le {q:ℕ} [NeZero q] {χ:DCh q}
   (hχ:χ ≠ 1) (N:ℕ):‖∑ n ∈ Icc 1 N, χ (n:ZMod q)‖ ≤ q+1:= by
 have hr:= periodic_sum_norm_le (NeZero.pos q)
   (f:= fun n => χ (n:ZMod q)) (by intro n; simp)
   (char_sum_range_zero hχ) (fun n => χ.norm_le_one _) (N+1)
 have he:∑ n ∈ range (N+1), χ (n:ZMod q) =
     χ (0:ZMod q)+∑ n ∈ Icc 1 N, χ (n:ZMod q):= by
   rw [Nat.range_succ_eq_Icc_zero, ←Finset.insert_Icc_add_one_left_eq_Icc (zero_leN N)]
   simp
 rw [he] at hr
 calc
   _ = ‖(χ (0:ZMod q)+∑ n ∈ Icc 1 N, χ (n:ZMod q))-χ 0‖:= by congr 1; ring
   _ ≤ ‖χ (0:ZMod q)+∑ n ∈ Icc 1 N, χ (n:ZMod q)‖+‖χ 0‖:= norm_sub_le _ _
   _ ≤ q+1:= add_le_add hr (χ.norm_le_one _)
def discr (f:ℕ → ℂ) (c:ℂ) (t:ℝ):ℂ :=
 (∑ n ∈ Icc 1 ⌊t⌋₊, f n)-c*t
lemma measurable_seriesDiscr (f:ℕ → ℂ) (c:ℂ) :
   Measurable (discr f c):= by
 exact ((measurable_of_countable (fun N:ℕ => ∑ n ∈ Icc 1 N, f n)).comp
   Nat.measurable_floor).sub (measurable_const.mul continuous_ofReal.measurable)
def regSeries (f:ℕ → ℂ) (c:ℂ) (s:ℂ):ℂ :=
 c+s*discrTail (discr f c) 1 s
lemma regularSeries_diffAt {f:ℕ → ℂ} {c:ℂ} {D:ℝ} (hD:0 ≤ D)
   (hb:∀ t, 1 < t → ‖discr f c t‖ ≤ D) {s:ℂ} (hs:0 < s.re) :
   DifferentiableAt ℂ (regSeries f c) s:= by
 exact (differentiableAt_const c).add (differentiableAt_id.mul
   (discrTail_diffAt zero_lt_one hD (measurable_seriesDiscr f c) hb hs))
lemma regularSeries_eq_LSeries_sub {f:ℕ → ℂ} {c:ℂ} {D:ℝ}
   (hf:∀ n, ‖f n‖ ≤ 1) (hD:0 ≤ D)
   (hb:∀ t, 1 < t → ‖discr f c t‖ ≤ D) {s:ℂ} (hs:1 < s.re) :
   regSeries f c s = LSeries f s-c/(s-1):= by
 have hO:(fun n => ∑ k ∈ Icc 1 n, ‖f k‖) =O[atTop] (fun n => (n:ℝ)^(1:ℝ)):= by
   refine isBigO_iff.mpr ⟨1, .of_forall (fun n => ?_)⟩
   simp only [rpow_one, one_mul, norm_eq_absR]
   rw [abs_of_nonneg (sum_nonneg (fun _ _ => norm_nonneg _))]
   calc
     _ ≤ ∑ _k ∈ Icc 1 n, (1:ℝ):= sum_le_sum (fun n _ => hf n)
     _ ≤ |(n:ℝ)|:= by simp
 rw [LSeries_eq_mul_integral' f zero_le_one hs hO]
 have hiA:= discrTail_integrable zero_lt_one hD (measurable_seriesDiscr f c) hb
   (zero_lt_one.trans hs)
 have hi:= integrableOn_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs:(-s).re < -1) zero_lt_one
 have he (t:ℝ) (ht:1 < t) :
     (∑ k ∈ Icc 1 ⌊t⌋₊, f k)*(t:ℂ)^(-(s+1)) =
     discr f c t*(t:ℂ)^(-(s+1))+c*(t:ℂ)^(-s):= by
   have ht0:(t:ℂ) ≠ 0:= by exact_mod_cast (zero_lt_one.trans ht).ne'
   have ht1:(t:ℂ)*(t:ℂ)^(-(s+1)) = (t:ℂ)^(-s):= by
     nth_rw 1 [←Complex.cpow_one (t:ℂ)]
     rw [←Complex.cpow_add _ _ ht0]
     congr 1
     ring
   dsimp [discr]
   rw [sub_mul, mul_assoc c, ht1]
   ring
 have hs0:s-1 ≠ 0:= by intro h; have:= congrArg Complex.re h; simp at this; linarith
 have hv:∫ t in Ioi (1:ℝ), (t:ℂ)^(-s) = 1/(s-1):= by
   rw [integral_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs:(-s).re < -1) zero_lt_one]
   simp only [ofReal_one, one_cpow]
   have he:-s+1 = -(s-1):= by ring
   rw [he, neg_div_neg_eq]
 rw [setIntegral_congr_fun measurableSet_Ioi he,
   integral_add hiA (hi.const_mul c), integral_const_mul, hv]
 dsimp [regSeries,discrTail]
 field_simp [hs0]
 ring
lemma sum_Icc_zero_eq {f:ℕ → ℂ} (hf:f 0 = 0) (N:ℕ) :
   ∑ k ∈ Icc 0 N, f k = ∑ k ∈ Icc 1 N, f k:= by
 rw [←Finset.insert_Icc_add_one_left_eq_Icc (zero_leN N)]
 simp [hf]
lemma wted_sum_abel {f:ℕ → ℂ} (hf:f 0 = 0) {N:ℕ} (hN:1 ≤ N)
   {s:ℂ} (hs:0 < s.re) :
   ∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s) =
     (∑ n ∈ Icc 1 N, f n)*(N:ℂ)^(-s) +
       s*∫ t in (1:ℝ)..N, (∑ n ∈ Icc 1 ⌊t⌋₊, f n)*(t:ℂ)^(-(s+1)):= by
 have hNR:(1:ℝ) ≤ N:= by exact_mod_cast hN
 have hs0:s ≠ 0:= Complex.ne_zero_of_re_pos hs
 have hd (t:ℝ) (ht:t ∈ Set.Icc 1 (N:ℝ)) :
     HasDerivAt (fun t:ℝ => (t:ℂ)^(-s)) ((-s)*(t:ℂ)^(-(s+1))) t:= by
   rw [show -(s+1) = -s-1 by ring]
   exact hasDerivAt_ofReal_cpow_const ((zero_lt_one.trans_le ht.1).ne') (neg_ne_zero.mpr hs0)
 have hcont:ContinuousOn (fun t:ℝ => (-s)*(t:ℂ)^(-(s+1))) (Set.Icc 1 (N:ℝ)):= by
   intro t ht
   exact (continuousAt_const.mul (Complex.continuousAt_ofReal_cpow_const _ _
     (.inr (zero_lt_one.trans_le ht.1).ne'))).continuousWithinAt
 have hi:IntegrableOn (deriv (fun t:ℝ => (t:ℂ)^(-s))) (Set.Icc 1 (N:ℝ)) :=
   hcont.integrableOn_Icc.congr_fun (fun t ht => (hd t ht).deriv.symm) measurableSet_Icc
 have ha:= sum_mul_eq_sub_sub_integral_mul' f hN (fun t ht => (hd t (by simpa using ht)).differentiableAt) (by simpa using hi)
 have he:(insert 1 (IocF 1 N):Finset ℕ) = IccF 1 N:= by
   ext k
   simp only [mem_insertF,memIocF,memIccF]
   omega
 have hint:(∫ t in Set.Ioc (1:ℝ) (N:ℝ),
     deriv (fun t:ℝ => (t:ℂ)^(-s)) t*∑ k ∈ Icc 0 ⌊t⌋₊, f k) =
     (-s)*∫ t in (1:ℝ)..N, (∑ k ∈ Icc 1 ⌊t⌋₊, f k)*(t:ℂ)^(-(s+1)):= by
   rw [intervalIntegral.integral_of_le hNR, ←integral_const_mul]
   apply setIntegral_congr_fun measurableSet_Ioc
   intro t ht
   dsimp only
   rw [(hd t ⟨ht.1.le,ht.2⟩).deriv,sum_Icc_zero_eq hf]
   ring
 simp only [cast_one, ofReal_natCast, ofReal_one] at ha
 rw [hint] at ha
 simp only [one_cpow,one_mul,sum_Icc_zero_eq hf,Finset.Icc_self,sum_singleton] at ha
 conv_lhs => rw [←he,sum_insert (by simp)]
 simp only [cast_one,one_cpow,mul_one]
 simp_rw [mul_comm (f _) ((_:ℂ)^(-s))]
 rw [ha]
 ring
lemma cpow_sub_eq_mul_intervalInt {N:ℝ} (hN:1 ≤ N) (s:ℂ) :
   (N:ℂ)^(1-s)-1 = (1-s)*∫ t in (1:ℝ)..N, (t:ℂ)^(-s):= by
 by_cases hs:s = 1
 · subst s
   simp
 · have hn:(0:ℝ) ∉ Set.uIcc 1 N:= by rw [Set.uIcc_of_le hN]; simp
   rw [integral_cpow (.inr ⟨by simpa using hs,hn⟩)]
   simp only [ofReal_one,one_cpow]
   have he:-s+1 = 1-s:= by ring
   rw [he]
   field_simp
lemma regularSeries_cutoff {f:ℕ → ℂ} {c:ℂ} {D:ℝ} (hf:f 0 = 0)
   (hD:0 ≤ D) (hb:∀ t, 1 < t → ‖discr f c t‖ ≤ D)
   {N:ℕ} (hN:1 ≤ N) {s:ℂ} (hs:0 < s.re) :
   regSeries f c s = (∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)) -
     discr f c N*(N:ℂ)^(-s) +
     s*discrTail (discr f c) N s -
     c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s):= by
 have hNR:(1:ℝ) ≤ N:= by exact_mod_cast hN
 have hn0:(N:ℂ) ≠ 0:= by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN).ne'
 have hi:= discrTail_integrable zero_lt_one hD (measurable_seriesDiscr f c) hb hs
 have htail:= intervalIntegral.integral_Ioi_sub_Ioi hi hNR
 have hp:∀ t ∈ Set.Icc (1:ℝ) (N:ℝ),
     (t:ℂ)*(t:ℂ)^(-(s+1)) = (t:ℂ)^(-s):= by
   intro t ht
   have ht0:(t:ℂ) ≠ 0:= by exact_mod_cast (zero_lt_one.trans_le ht.1).ne'
   nth_rw 1 [←Complex.cpow_one (t:ℂ)]
   rw [←Complex.cpow_add _ _ ht0]
   congr 1
   ring
 have hip:IntervalIntegrable (fun t:ℝ => (t:ℂ)^(-s)) volume 1 N :=
   intervalIntegral.intervalIntegrable_cpow (.inr (by rw [Set.uIcc_of_le hNR]; simp))
 have hiA:IntervalIntegrable (fun t:ℝ => discr f c t*(t:ℂ)^(-(s+1))) volume 1 N :=
   (intervalIntegrable_iff_integrableOn_Ioc_of_le hNR).mpr (hi.mono_set Set.Ioc_subset_Ioi_self)
 have hint:(∫ t in (1:ℝ)..N, (∑ n ∈ Icc 1 ⌊t⌋₊, f n)*(t:ℂ)^(-(s+1))) =
     (∫ t in (1:ℝ)..N, discr f c t*(t:ℂ)^(-(s+1))) +
       c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s):= by
   rw [←intervalIntegral.integral_const_mul, ←intervalIntegral.integral_add hiA (hip.const_mul c)]
   apply intervalIntegral.integral_congr
   intro t ht
   rw [Set.uIcc_of_le hNR] at ht
   dsimp [discr]
   rw [sub_mul,mul_assoc c,hp t ht]
   ring
 have hab:= wted_sum_abel hf hN hs
 rw [hint, ←htail] at hab
 have hpow:(N:ℂ)*(N:ℂ)^(-s) = (N:ℂ)^(1-s):= by
   nth_rw 1 [←Complex.cpow_one (N:ℂ)]
   rw [←Complex.cpow_add _ _ hn0]
   congr 1
 have hc:= cpow_sub_eq_mul_intervalInt hNR s
 simp only [ofReal_natCast] at hc
 dsimp [regSeries,discrTail]
 rw [hab]
 simp only [discr,floor_natCast,ofReal_natCast]
 rw [sub_mul,mul_assoc c,hpow,sub_eq_iff_eq_add.mp hc]
 ring
lemma sum_cpow_norm_le {f:ℕ → ℂ} (hf:∀ n, ‖f n‖ ≤ 1) {ε:ℝ} (hε:0 < ε)
   {s:ℂ} (hs:1-ε ≤ s.re) {N:ℕ} (_hN:1 ≤ N) :
   ‖∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)‖ ≤
     (∑' n:ℕ, (n:ℝ)^(-1-ε))*(N:ℝ)^(2*ε):= by
 have hsumm:Summable (fun n:ℕ => (n:ℝ)^(-1-ε)) :=
   Real.summable_nat_rpow.mpr (by linarith)
 calc
   _ ≤ ∑ n ∈ Icc 1 N, ‖f n*(n:ℂ)^(-s)‖:= norm_sum_le _ _
   _ ≤ ∑ n ∈ Icc 1 N, (n:ℝ)^(-1-ε)*(N:ℝ)^(2*ε):= by
     apply sum_le_sum
     intro n hn
     have hn1:(1:ℝ) ≤ n:= by exact_mod_cast (mem_Icc.mp hn).1
     have hnN:(n:ℝ) ≤ N:= by exact_mod_cast (mem_Icc.mp hn).2
     have hn0:= zero_lt_one.trans_le hn1
     rw [norm_mul]
     have hn0C:(n:ℂ) = ((n:ℝ):ℂ):= by simp
     rw [hn0C,norm_cpow_eq_rpow_re_of_pos hn0,neg_re]
     calc
       _ ≤ (n:ℝ)^(-s.re):= by simpa using mulRight_le (hf n) (rpow_nonneg hn0.le (-s.re))
       _ ≤ (n:ℝ)^(-1+ε):= rpow_le_rpow_of_exponent_le hn1 (by linarith)
       _ = (n:ℝ)^(-1-ε)*(n:ℝ)^(2*ε):= by rw [←rpow_add hn0]; congr 1; ring
       _ ≤ _:= mulLeft_le (rpow_le_rpow hn0.le hnN (by positivity))
         (rpow_nonneg hn0.le _)
   _ = (∑ n ∈ Icc 1 N, (n:ℝ)^(-1-ε))*(N:ℝ)^(2*ε):= by rw [sum_mul]
   _ ≤ _:= mulRight_le (hsumm.sum_le_tsum _ (fun n _ => rpow_nonneg n.cast_nonneg _))
     (rpow_nonneg N.cast_nonneg _)
lemma norm_intervalInt_cpow_le {ε N:ℝ} (hε:0 < ε) (hN:1 ≤ N)
   {s:ℂ} (hs:1-ε ≤ s.re) :
   ‖∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖ ≤ N^ε/ε:= by
 have hn:(0:ℝ) ∉ Set.uIcc 1 N:= by rw [Set.uIcc_of_le hN]; simp
 calc
   _ ≤ ∫ t in (1:ℝ)..N, t^(-1+ε):= by
     apply intervalIntegral.norm_integral_le_of_norm_le hN
       (.of_forall (fun t ht => ?_)) (intervalIntegral.intervalIntegrable_rpow (.inr hn))
     rw [norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht.1),neg_re]
     exact rpow_le_rpow_of_exponent_le ht.1.le (by linarith)
   _ = (N^ε-1)/ε:= by
     rw [integral_rpow (.inl (by linarith:-1 < -1+ε))]
     have he:-1+ε+1 = ε:= by ring
     simp [he]
   _ ≤ _:= divRight_le (by linarith) hε.le
lemma regularSeries_norm_cutoff {f:ℕ → ℂ} {c:ℂ} {D ε:ℝ}
   (hf0:f 0 = 0) (hf:∀ n, ‖f n‖ ≤ 1) (hc:‖c‖ ≤ 1) (hD:0 ≤ D)
   (hb:∀ t, 1 ≤ t → ‖discr f c t‖ ≤ D)
   (hε:0 < ε) (hε1:ε ≤ 1/2) {N:ℕ} (hN:1 ≤ N) {s:ℂ}
   (hs:1-ε ≤ s.re) (hNs:D*(1+‖s‖) ≤ N) :
   ‖regSeries f c s‖ ≤ ((∑' n:ℕ, (n:ℝ)^(-1-ε))+2+1/ε)*(N:ℝ)^(2*ε):= by
 have hNR:(1:ℝ) ≤ N:= by exact_mod_cast hN
 have hNP:= zero_lt_one.trans_le hNR
 have hs0:0 < s.re:= by linarith
 have hhalf:1/2 ≤ s.re:= by linarith
 have htail:= discrTail_norm_le hNP hD (measurable_seriesDiscr f c)
   (fun t ht => hb t (hNR.trans ht.le)) hs0
 have hboundary:‖discr f c N*(N:ℂ)^(-s)‖ ≤ D*(N:ℝ)^(-s.re):= by
   rw [norm_mul, ←ofReal_natCast N, norm_cpow_eq_rpow_re_of_pos hNP,neg_re]
   exact mulRight_le (hb _ hNR) (rpow_nonneg hNP.le _)
 have hsmall:‖discr f c N*(N:ℂ)^(-s)‖ +
     ‖s*discrTail (discr f c) N s‖ ≤ 2*(N:ℝ)^ε:= by
   have ht:D*(N:ℝ)^(-s.re)/s.re ≤ 2*D*(N:ℝ)^(-s.re):= by
     apply (div_le_iff₀ hs0).mpr
     have hn:= rpow_nonneg hNP.le (-s.re)
     nlinarith [mul_nonneg hD hn,mul_nonneg (mul_nonneg hD hn) (sub_nonneg.mpr hhalf)]
   have he:(N:ℝ)*(N:ℝ)^(-s.re) ≤ (N:ℝ)^ε:= by
     nth_rw 1 [←rpow_one (N:ℝ)]
     rw [←rpow_add hNP]
     apply rpow_le_rpow_of_exponent_le hNR
     linarith
   calc
     _ ≤ D*(N:ℝ)^(-s.re)+‖s‖*(2*D*(N:ℝ)^(-s.re)):= by
       nth_rw 2 [norm_mul]
       exact add_le_add hboundary (mulLeft_le (htail.trans ht) (norm_nonneg s))
     _ ≤ 2*(N:ℝ)*(N:ℝ)^(-s.re):= by
       have hcoeff:D+2*‖s‖*D ≤ 2*(N:ℝ):= by nlinarith
       nlinarith [mul_nonneg (sub_nonneg.mpr hcoeff) (rpow_nonneg hNP.le (-s.re))]
     _ ≤ _:= by nlinarith [he]
 have hi:‖c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖ ≤ (N:ℝ)^ε/ε:= by
   rw [norm_mul]
   exact (mulRight_le hc (norm_nonneg _)).trans (by simpa using norm_intervalInt_cpow_le hε hNR hs)
 have hp:(N:ℝ)^ε ≤ (N:ℝ)^(2*ε):= rpow_le_rpow_of_exponent_le hNR (by linarith)
 rw [regularSeries_cutoff hf0 hD (fun t ht => hb t ht.le) hN hs0]
 calc
   _ ≤ ‖∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)‖ +
       (‖discr f c N*(N:ℂ)^(-s)‖ +
       ‖s*discrTail (discr f c) N s‖) +
       ‖c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖:= by
     calc
       _ ≤ ‖(∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s))-discr f c N*(N:ℂ)^(-s) +
            s*discrTail (discr f c) N s‖ +
            ‖c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖:= norm_sub_le _ _
       _ ≤ (‖(∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s))-discr f c N*(N:ℂ)^(-s)‖ +
            ‖s*discrTail (discr f c) N s‖) +
            ‖c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖:= add_le_add (norm_add_le _ _) le_rfl
       _ ≤ _:= by
         have htri:= norm_sub_le (∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)) (discr f c N*(N:ℂ)^(-s))
         linarith
   _ ≤ ((∑' n:ℕ, (n:ℝ)^(-1-ε)))*(N:ℝ)^(2*ε) +
     2*(N:ℝ)^ε+(N:ℝ)^ε/ε:= add_le_add (add_le_add (sum_cpow_norm_le hf hε hs hN) hsmall) hi
   _ ≤ ((∑' n:ℕ, (n:ℝ)^(-1-ε)))*(N:ℝ)^(2*ε) +
     2*(N:ℝ)^(2*ε)+(N:ℝ)^(2*ε)/ε:= by linarith [divRight_le hp hε.le]
   _ = _:= by ring
lemma regularSeries_norm_small_power {ε:ℝ} (hε:0 < ε) (hε1:ε ≤ 1/2) :
   ∃ K:ℝ, 0 < K ∧ ∀ (f:ℕ → ℂ) (c:ℂ) (D:ℝ),
     f 0 = 0 → (∀ n, ‖f n‖ ≤ 1) → ‖c‖ ≤ 1 → 0 ≤ D →
     (∀ t, 1 ≤ t → ‖discr f c t‖ ≤ D) →
     ∀ s:ℂ, 1-ε ≤ s.re →
     ‖regSeries f c s‖ ≤ K*((D+1)*(‖s‖+2))^(2*ε):= by
 let K₀:= (∑' n:ℕ, (n:ℝ)^(-1-ε))+2+1/ε
 have hK₀:0 < K₀:= by
   have ht:0 ≤ ∑' n:ℕ, (n:ℝ)^(-1-ε):= tsum_nonneg (fun n => rpow_nonneg n.cast_nonneg _)
   dsimp [K₀]
   positivity
 refine ⟨K₀*2^(2*ε), by positivity, ?_⟩
 intro f c D hf0 hf hc hD hb s hs
 let B:= (D+1)*(‖s‖+2)
 have hB:1 ≤ B:= by dsimp [B]; nlinarith [norm_nonneg s]
 let N:= ⌈B⌉₊
 have hBN:B ≤ (N:ℝ):= le_ceil B
 have hN:1 ≤ N:= by exact_mod_cast (hB.trans hBN)
 have hN2:(N:ℝ) ≤ 2*B:= by
   have:= Nat.ceil_lt_add_one (zero_lt_one.trans_le hB).le
   change (N:ℝ) < B+1 at this
   linarith
 have hcut:= regularSeries_norm_cutoff hf0 hf hc hD hb hε hε1 hN hs
   (show D*(1+‖s‖) ≤ (N:ℝ) from (by dsimp [B] at hBN; nlinarith [norm_nonneg s]))
 calc
   _ ≤ K₀*(N:ℝ)^(2*ε):= hcut
   _ ≤ K₀*(2*B)^(2*ε):= mulLeft_le
     (rpow_le_rpow N.cast_nonneg hN2 (by positivity)) hK₀.le
   _ = _:= by rw [mul_rpow (by norm_num) (by linarith:0 ≤ B)]; ring
def posCoeffs (f:ℕ → ℂ) (n:ℕ):ℂ:= if n = 0 then 0 else f n
lemma positiveCoeffs_zero (f:ℕ → ℂ):posCoeffs f 0 = 0:= by simp [posCoeffs]
lemma positiveCoeffs_norm_le {f:ℕ → ℂ} (hf:∀ n, ‖f n‖ ≤ 1) (n:ℕ) :
   ‖posCoeffs f n‖ ≤ 1:= by
 by_cases hn:n=0 <;> simp [posCoeffs,hn,hf]
lemma sum_positiveCoeffs (f:ℕ → ℂ) (N:ℕ) :
   ∑ n ∈ Icc 1 N, posCoeffs f n = ∑ n ∈ Icc 1 N, f n:= by
 apply sum_congr rfl
 intro n hn
 simp [posCoeffs,show n ≠ 0 from Nat.ne_of_gt (mem_Icc.mp hn).1]
lemma LSeries_positiveCoeffs (f:ℕ → ℂ) (s:ℂ) :
   LSeries (posCoeffs f) s = LSeries f s:= by
 apply LSeries_congr
 intro n hn
 simp [posCoeffs,hn]
lemma discr_char_bound {q:ℕ} [NeZero q] {χ:DCh q}
   (hχ:χ ≠ 1) (t:ℝ) :
   ‖discr (posCoeffs (fun n => χ (n:ZMod q))) 0 t‖ ≤ q+1:= by
 simpa [discr,sum_positiveCoeffs] using char_sum_Icc_norm_le hχ ⌊t⌋₊
lemma discr_const_bound {t:ℝ} (ht:1 ≤ t) :
   ‖discr (posCoeffs (fun _ => 1)) 1 t‖ ≤ 1:= by
 simp only [discr,sum_positiveCoeffs,sum_const,nsmul_eq_mul,
   mul_one,Nat.card_Icc,add_sub_cancelN,one_mul]
 rw [←ofReal_natCast,←ofReal_sub,norm_real,norm_eq_absR]
 have ht0:= (show (0:ℝ) ≤ t by linarith)
 rw [abs_of_nonpos (sub_nonpos.mpr (floor_le ht0))]
 have:= lt_floor_add_one t
 linarith
lemma regularSeries_char_eq {q:ℕ} [NeZero q] {χ:DCh q}
   (hχ:χ ≠ 1) {s:ℂ} (hs:0 < s.re) :
   regSeries (posCoeffs (fun n => χ (n:ZMod q))) 0 s = χ.LFunction s:= by
 let f:= posCoeffs (fun n => χ (n:ZMod q))
 have hfrac:AnalyticOnNhd ℂ (regSeries f 0) {s:ℂ | 0 < s.re}:= by
   apply DifferentiableOn.analyticOnNhd ?_ (continuous_re.isOpen_preimage _ isOpen_Ioi)
   intro s hs
   exact (regularSeries_diffAt (by positivity:(0:ℝ) ≤ q+1)
     (fun t _ => discr_char_bound hχ t) hs).differentiableWithinAt
 have hL:AnalyticOnNhd ℂ χ.LFunction {s:ℂ | 0 < s.re} :=
   fun s _ => (differentiable_LFunction hχ).analyticAt s
 have he:regSeries f 0 =ᶠ[𝓝 (2:ℂ)] χ.LFunction:= by
   filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually (lt_mem_nhds (by norm_num:(1:ℝ) < (2:ℂ).re))] with z hz
   rw [regularSeries_eq_LSeries_sub (positiveCoeffs_norm_le (fun n => χ.norm_le_one _))
     (by positivity:(0:ℝ) ≤ q+1) (fun t _ => discr_char_bound hχ t) hz]
   simp only [zero_div,sub_zero]
   rw [LSeries_positiveCoeffs,DirichletCharacter.LFunction_eq_LSeries χ hz]
 exact hfrac.eqOn_of_preconnected_of_eventuallyEq hL (convex_halfSpace_re_gt 0).isPreconnected
   (show (2:ℂ) ∈ {s:ℂ | 0<s.re} by norm_num) he hs
lemma LFunction_norm_small_power {ε:ℝ} (hε:0 < ε) (hε1:ε ≤ 1/2) :
   ∃ K:ℝ, 0 < K ∧ ∀ (q:ℕ) [NeZero q] (χ:DCh q), χ ≠ 1 →
     ∀ s:ℂ, 1-ε ≤ s.re →
     ‖χ.LFunction s‖ ≤ K*((q+2)*(‖s‖+2))^(2*ε):= by
 obtain ⟨K,hK,h⟩:= regularSeries_norm_small_power hε hε1
 refine ⟨K,hK,fun q _ χ hχ s hs => ?_⟩
 have he:= h _ 0 (q+1) (positiveCoeffs_zero _) (positiveCoeffs_norm_le (fun n => χ.norm_le_one _))
   (by simp) (by positivity) (fun t _ => discr_char_bound hχ t) s hs
 rw [regularSeries_char_eq hχ (by linarith)] at he
 convert he using 1
 congr 3
 ring
lemma regularSeries_deriv_norm_small_power {ε:ℝ} (hε:0 < ε) (hε1:ε ≤ 1/2) :
   ∃ K:ℝ, 0 < K ∧ ∀ (f:ℕ → ℂ) (c:ℂ) (D:ℝ),
     f 0 = 0 → (∀ n, ‖f n‖ ≤ 1) → ‖c‖ ≤ 1 → 0 ≤ D →
     (∀ t, 1 ≤ t → ‖discr f c t‖ ≤ D) →
     ∀ s:ℂ, 1-ε/2 ≤ s.re →
     ‖deriv (regSeries f c) s‖ ≤ K*((D+1)*(‖s‖+2))^(2*ε):= by
 obtain ⟨K,hK,h⟩:= regularSeries_norm_small_power hε hε1
 refine ⟨K*2^(2*ε)/(ε/2),by positivity,?_⟩
 intro f c D hf0 hf hc hD hb s hs
 have hε2:0 < ε/2:= by positivity
 have hre (z:ℂ) (hz:dist z s ≤ ε/2):1-ε ≤ z.re:= by
   have hd:= re_le_norm (s-z)
   rw [sub_re,←dist_eq_norm,dist_comm] at hd
   linarith
 have hd:DiffContOnCl ℂ (regSeries f c) (ball s (ε/2)):= by
   apply DifferentiableOn.diffContOnCl
   rw [closure_ball _ hε2.ne']
   intro z hz
   exact (regularSeries_diffAt hD (fun t ht => hb t ht.le) (by
     have:= hre z (mem_closedBall.mp hz)
     linarith)).differentiableWithinAt
 have hbnd (z:ℂ) (hz:z ∈ Metric.sphere s (ε/2)) :
     ‖regSeries f c z‖ ≤ K*2^(2*ε)*((D+1)*(‖s‖+2))^(2*ε):= by
   have hdist:= Metric.mem_sphere.mp hz
   have hzR:= hre z hdist.le
   have hnorm:‖z‖+2 ≤ 2*(‖s‖+2):= by
     have:‖z‖ ≤ dist z s+‖s‖:= by simpa [dist_eq_norm] using norm_add_le (z-s) s
     rw [hdist] at this
     nlinarith [norm_nonneg s]
   calc
     _ ≤ K*((D+1)*(‖z‖+2))^(2*ε):= h f c D hf0 hf hc hD hb z hzR
     _ ≤ K*(2*((D+1)*(‖s‖+2)))^(2*ε):= mulLeft_le
       (rpow_le_rpow (by positivity) (by nlinarith) (by positivity)) hK.le
     _ = _:= by rw [mul_rpow (by positivity) (by positivity)]; ring
 have hder:= Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hε2 hd hbnd
 convert hder using 1
 ring
end PrimeGaps
end OAI
namespace OAI
namespace PrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
open Filter Topology
open Complex Filter Topology
open Complex Filter Topology Set MeasureTheory Asymptotics
open Finset
open Complex Filter Topology Finset
lemma power_series_tail_bound {a:ℕ → ℝ} {M r z:ℝ} (_hM:0 ≤ M)
   (hr:0 < r) (hz:0 ≤ z) (hzr:z < r)
   (hb:∀ n, |a n| ≤ M/r^n) (N:ℕ) :
   |∑' n:ℕ, a (n+N)*z^(n+N)| ≤ M*(z/r)^N/(1-z/r):= by
 have hρ:0 ≤ z/r:= div_nonneg hz hr.le
 have hρ1:z/r < 1:= (div_lt_one hr).mpr hzr
 have hg:= (summable_geometric_of_lt_one hρ hρ1).mul_left (M*(z/r)^N)
 have hbound (n:ℕ):‖a (n+N)*z^(n+N)‖ ≤ (M*(z/r)^N)*(z/r)^n:= by
   rw [norm_eq_absR,abs_mul,abs_of_nonneg (pow_nonneg hz _)]
   calc
     _ ≤ (M/r^(n+N))*z^(n+N):= mulRight_le (hb _) (pow_nonneg hz _)
     _ = M*(z/r)^(n+N):= by rw [div_pow]; ring
     _ = _:= by rw [pow_add]; ring
 have hn:= hg.of_nonneg_of_le (fun n => norm_nonneg _) hbound
 calc
   _ = ‖∑' n:ℕ, a (n+N)*z^(n+N)‖:= (norm_eq_absR _).symm
   _ ≤ ∑' n:ℕ, ‖a (n+N)*z^(n+N)‖:= norm_tsum_le_tsum_norm hn
   _ ≤ ∑' n:ℕ, (M*(z/r)^N)*(z/r)^n:= hn.tsum_le_tsum hbound hg
   _ = _:= by rw [tsum_mul_left,tsum_geometric_of_lt_one hρ hρ1]; rfl
lemma residue_lower_bound_of_taylor {a:ℕ → ℝ} {R M r z:ℝ} {N:ℕ}
   (hM:0 ≤ M) (hr:0 < r) (hz:1 < z) (hzr:z < r)
   (hb:∀ n, |a n| ≤ M/r^n) (ha0:1-R ≤ a 0)
   (ha:∀ n, -R ≤ a n) (hN:1 ≤ N)
   (hvalue:(∑' n:ℕ, a n*z^n) ≤ R/(z-1))
   (htail:M*(z/r)^N/(1-z/r) ≤ 1/2) :
   (z-1)/2 ≤ R*z^N:= by
 have heach:∀ n, (if n=0 then 1 else (0:ℝ))-R*z^n ≤ a n*z^n:= by
   intro n
   by_cases hn:n=0
   · simpa [hn] using ha0
   · simp only [hn,↓reduceIte,zero_sub]
     nlinarith [mulRight_le (ha n) (pow_nonneg (zero_lt_one.trans hz).le n)]
 have hsum:= sum_le_sum (s:= range N) (fun n _ => heach n)
 have hzero:(∑ n ∈ range N, if n=0 then 1 else (0:ℝ)) = 1:= by simp [show 0 < N by omega]
 rw [sum_sub_distrib,hzero,←mul_sum] at hsum
 have htail':= power_series_tail_bound hM hr (zero_lt_one.trans hz).le hzr hb N
 have ht:-(1/2:ℝ) ≤ ∑' n:ℕ, a (n+N)*z^(n+N):= by
   have:= (abs_le.mp (htail'.trans htail)).1
   linarith
 have hs:Summable (fun n:ℕ => a n*z^n):= by
   have hρ:0 ≤ z/r:= by positivity
   have hρ1:z/r < 1:= (div_lt_one hr).mpr hzr
   apply ((summable_geometric_of_lt_one hρ hρ1).mul_left M).of_norm_bounded
   intro n
   rw [norm_eq_absR,abs_mul,abs_of_nonneg (pow_nonneg (zero_lt_one.trans hz).le _)]
   calc
     _ ≤ (M/r^n)*z^n:= mulRight_le (hb _) (pow_nonneg (zero_lt_one.trans hz).le _)
     _ = M*(z/r)^n:= by rw [div_mul_eq_mul_div,div_pow]; ring
 have hdecomp:= hs.sum_add_tsum_nat_add N
 have hm:1/2 ≤ R/(z-1)+R*(∑ n ∈ range N, z^n):= by linarith
 have hgeom:= geom_sum_mul z N
 have hv:= (le_div_iff₀ (sub_pos.mpr hz)).mp
   (show (1/2:ℝ) ≤ (R+R*(∑ n ∈ range N, z^n)*(z-1))/(z-1) from by
     rw [add_div,mul_div_cancel_right₀ _ (sub_pos.mpr hz).ne']
     exact hm)
 have hid:R+R*(∑ n ∈ range N, z^n)*(z-1) = R*z^N:= by
   rw [mul_assoc R, hgeom]
   ring
 rw [hid] at hv
 linarith
def taylorCoeff (H:ℂ → ℂ) (n:ℕ):ℝ :=
 (((-1:ℂ)^n)*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2).re
lemma signedTaylorCoeff_hasSum {H:ℂ → ℂ} {r z:ℝ}
   (hf:DifferentiableOn ℂ H (ball 2 r)) (hz:|z| < r) :
   HasSum (fun n => taylorCoeff H n*z^n) (H ((2-z:ℝ):ℂ)).re:= by
 have hmem:((2-z:ℝ):ℂ) ∈ ball (2:ℂ) r:= by
   rw [Metric.mem_ball,dist_eq_norm]
   have he:((2-z:ℝ):ℂ)-(2:ℂ) = -(z:ℂ):= by push_cast; ring
   simpa [he,norm_real,norm_eq_absR] using hz
 have hs:= (Complex.hasSum_taylorSeries_on_ball hf hmem).map Complex.reCLM Complex.continuous_re
 change HasSum (fun n => ((n.factorial:ℂ)⁻¹ *
   ((((2-z:ℝ):ℂ)-2)^n*iteratedDeriv n H 2)).re) (H ((2-z:ℝ):ℂ)).re at hs
 convert hs using 1
 funext n
 dsimp [taylorCoeff]
 have he:((2-z:ℝ):ℂ)-(2:ℂ) = -(z:ℂ):= by push_cast; ring
 rw [he, show (-(z:ℂ))^n = (-1:ℂ)^n*(z:ℂ)^n by rw [←mul_pow]; congr 1; ring]
 have hmul:(n.factorial:ℂ)⁻¹*((-1:ℂ)^n*(z:ℂ)^n*iteratedDeriv n H 2) =
     ((-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2)*(z:ℂ)^n:= by ring
 rw [hmul]
 simp only [←Complex.ofReal_pow,mul_re,ofReal_re,ofReal_im,
   mul_zero,sub_zero]
lemma signedTaylorCoeff_norm_bound {H:ℂ → ℂ} {r M:ℝ} (hr:0 < r)
   (hf:DiffContOnCl ℂ H (ball 2 r))
   (hb:∀ s ∈ Metric.sphere 2 r, ‖H s‖ ≤ M) (n:ℕ) :
   |taylorCoeff H n| ≤ M/r^n:= by
 have hder:= Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hf hb
 have hfact:(n.factorial:ℝ) ≠ 0:= by positivity
 calc
   _ ≤ ‖(-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2‖:= Complex.abs_re_le_norm _
   _ = (n.factorial:ℝ)⁻¹*‖iteratedDeriv n H 2‖:= by simp [norm_pow]
   _ ≤ (n.factorial:ℝ)⁻¹*((n.factorial:ℝ)*M/r^n):= by gcongr
   _ = _:= by field_simp
lemma signedTaylorCoeff_pole (R:ℝ) (n:ℕ) :
   taylorCoeff (fun s:ℂ => (R:ℂ)/(s-1)) n = R:= by
 unfold taylorCoeff
 simp only [div_eq_mul_inv,iteratedDeriv_const_mul_field]
 have hi:iteratedDeriv n (fun s:ℂ => (s-1)⁻¹) 2 = (-1:ℂ)^n*n.factorial:= by
   rw [iteratedDeriv_eq_iterate]
   simpa only [one_mul,one_pow, show (2:ℂ)-1=1 by norm_num, one_zpow,mul_one] using
     congrFun (iter_deriv_inv_linear_sub n (1:ℂ) 1) 2
 rw [hi]
 have hf:(n.factorial:ℂ) ≠ 0:= by exact_mod_cast Nat.factorial_ne_zero n
 have hp:(-1:ℂ)^n*(-1:ℂ)^n = 1:= by rw [←mul_pow]; simp
 have he:(-1:ℂ)^n*(n.factorial:ℂ)⁻¹*((R:ℂ)*((-1:ℂ)^n*n.factorial)) = R:= by
   calc
     _ = ((-1:ℂ)^n*(-1:ℂ)^n)*(R:ℂ)*((n.factorial:ℂ)⁻¹*n.factorial):= by ring
     _ = _:= by rw [hp,inv_mul_cancel₀ hf]; ring
 rw [he,ofReal_re]
lemma signedTaylorCoeff_sub {F G:ℂ → ℂ} (hF:AnalyticAt ℂ F 2)
   (hG:AnalyticAt ℂ G 2) (n:ℕ) :
   taylorCoeff (fun s => F s-G s) n = taylorCoeff F n-taylorCoeff G n:= by
 unfold taylorCoeff
 have hd:= iteratedDeriv_sub (n:=n) hF.contDiffAt hG.contDiffAt
 change iteratedDeriv n (fun s => F s-G s) 2 = _ at hd
 rw [hd,mul_sub,sub_re]
open scoped ComplexOrder in
lemma signedTaylorCoeff_LSeries_nonneg {a:ℕ → ℂ} (ha:∀ n, 0 ≤ a n)
   (hc:LSeries.abscissaOfAbsConv a < (2:ℝ)) (n:ℕ) :
   0 ≤ taylorCoeff (LSeries a) n:= by
 have h:= LSeries.iteratedDeriv_alternating ha hc n
 have hf:(0:ℝ) ≤ (n.factorial:ℝ)⁻¹:= by positivity
 have hr:= (Complex.nonneg_iff.mp h).1
 unfold taylorCoeff
 have he:(-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n (LSeries a) 2 =
     (n.factorial:ℂ)⁻¹*((-1:ℂ)^n*iteratedDeriv n (LSeries a) 2):= by ring
 rw [he]
 simpa using mul_nonneg hf hr
open scoped ComplexOrder in
lemma LSeries_two_re_ge_one {a:ℕ → ℂ} (ha:∀ n, 0 ≤ a n)
   (ha1:1 ≤ a 1) (hc:LSeries.abscissaOfAbsConv a < (2:ℝ)) :
   1 ≤ (LSeries a 2).re:= by
 have hs:LSeriesSummable a 2:= LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa using hc)
 have hl:= hs.le_tsum 1 (fun n _ => LSeries.term_nonneg (ha n) 2)
 have hterm:LSeries.term a 2 1 = a 1:= by simp
 rw [hterm] at hl
 exact (Complex.le_def.mp (ha1.trans hl)).1
open scoped ComplexOrder in
lemma signedTaylorCoeff_regular_nonneg {H:ℂ → ℂ} {a:ℕ → ℂ} {R:ℝ}
   (ha:∀ n, 0 ≤ a n) (ha1:1 ≤ a 1)
   (hc:LSeries.abscissaOfAbsConv a < (2:ℝ))
   (he:H =ᶠ[𝓝 (2:ℂ)] fun s => LSeries a s-(R:ℂ)/(s-1)) :
   1-R ≤ (H 2).re ∧ ∀ n, -R ≤ taylorCoeff H n:= by
 have hL:AnalyticAt ℂ (LSeries a) 2:= LSeries_analyticOnNhd a 2 (by simpa using hc)
 have hP:AnalyticAt ℂ (fun s:ℂ => (R:ℂ)/(s-1)) 2 :=
   analyticAt_const.div (analyticAt_id.sub analyticAt_const) (by norm_num)
 constructor
 · rw [he.self_of_nhds]
   have h:= LSeries_two_re_ge_one ha ha1 hc
   simp only [show (2:ℂ)-1=1 by norm_num,div_one,sub_re,ofReal_re]
   linarith
 · intro n
   unfold taylorCoeff
   rw [he.iteratedDeriv_eq]
   change -R ≤ taylorCoeff (fun s => LSeries a s-(R:ℂ)/(s-1)) n
   rw [signedTaylorCoeff_sub hL hP,signedTaylorCoeff_pole]
   linarith [signedTaylorCoeff_LSeries_nonneg ha hc n]
lemma residue_poly_lower {a:ℕ → ℝ} {R A Q z ε:ℝ}
   (hA:0 ≤ A) (hQ:2 ≤ Q) (hQA:12*A ≤ Q)
   (hz:1 < z) (hz1:z ≤ 5/4) (hzε:60*(z-1) ≤ ε)
   (hb:∀ n, |a n| ≤ (A*Q^4)/(3/2)^n)
   (ha0:1-R ≤ a 0) (ha:∀ n, -R ≤ a n)
   (hv:(∑' n:ℕ, a n*z^n) ≤ R/(z-1)) :
   ((z-1)/(2*z))*Q^(-ε) ≤ R:= by
 have hQ0:0 < Q:= by linarith
 have hQ1:1 ≤ Q:= by linarith
 have hlogQ:0 < realLog Q:= log_posR (by linarith)
 have hz0:0 < z:= by linarith
 have hlogz:0 < realLog z:= log_posR hz
 let N:ℕ:= ⌈60*realLog Q⌉₊
 have hNlo:60*realLog Q ≤ (N:ℝ):= le_ceil _
 have hNhi:(N:ℝ) < 60*realLog Q+1:= Nat.ceil_lt_add_one (by positivity)
 have hN:1 ≤ N:= by
   have:0 < (N:ℝ):= lt_of_lt_of_le (by positivity) hNlo
   exact_mod_cast (show 1 ≤ N from one_le_iff_ne_zeroN.mpr (by exact_mod_cast this.ne'))
 have hρ:0 ≤ z/(3/2):= by positivity
 have hρ1:z/(3/2) ≤ 5/6:= by linarith
 have hlogρ:realLog (5/6:ℝ) ≤ -(1/6:ℝ):= by
   have:= Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ) < 5/6)
   linarith
 have hdecay:(z/(3/2))^N ≤ Q^(-10:ℝ):= by
   calc
     _ ≤ (5/6:ℝ)^N:= pow_le_pow_left₀ hρ hρ1 N
     _ = Real.exp (realLog (5/6:ℝ)*(N:ℝ)):= by rw [←rpow_natCast,rpow_def_of_pos (by norm_num:(0:ℝ) < 5/6)]
     _ ≤ Real.exp (realLog Q*(-10)):= by
       apply exp_le_exp.mpr
       have hN0:(0:ℝ) ≤ N:= cast_nonneg N
       nlinarith [mulRight_le hlogρ hN0]
     _ = _:= (rpow_def_of_pos hQ0 _).symm
 have htail:(A*Q^4)*(z/(3/2))^N/(1-z/(3/2)) ≤ 1/2:= by
   have hden:0 < 1-z/(3/2):= by linarith
   have hpow:Q^4*Q^(-10:ℝ) ≤ Q⁻¹:= by
     calc
       _ = Q^(-6:ℝ):= by
         rw [←rpow_natCast,←rpow_add hQ0]
         norm_num
       _ ≤ Q^(-1:ℝ):= rpow_le_rpow_of_exponent_le hQ1 (by norm_num)
       _ = Q⁻¹:= Real.rpow_neg_one Q
   have hp:(A*Q^4)*(z/(3/2))^N ≤ A/Q:= by
     calc
       _ ≤ (A*Q^4)*Q^(-10:ℝ):= mulLeft_le hdecay (by positivity)
       _ ≤ A*Q⁻¹:= by rw [mul_assoc]; exact mulLeft_le hpow hA
       _ = _:= by rw [div_eq_mul_inv]
   have hAQ:A/Q ≤ 1/12:= (div_le_iff₀ hQ0).mpr (by linarith)
   apply (div_le_iff₀ hden).mpr
   nlinarith
 have hres:= residue_lower_bound_of_taylor (by positivity:(0:ℝ) ≤ A*Q^4)
   (by norm_num:(0:ℝ) < 3/2) hz (by linarith:z < 3/2) hb ha0 ha hN hv htail
 have hzpow:z^N ≤ z*Q^ε:= by
   have hlogz':60*realLog z ≤ ε:= by
     have:= Real.log_le_sub_one_of_pos hz0
     linarith
   calc
     _ = Real.exp (realLog z*(N:ℝ)):= by rw [←rpow_natCast,rpow_def_of_pos hz0]
     _ ≤ Real.exp (realLog z+(realLog Q)*ε):= by
       apply exp_le_exp.mpr
       have h1:= mulLeft_le hNhi.le hlogz.le
       have h2:= mulLeft_le hlogz' hlogQ.le
       nlinarith
     _ = _:= by rw [Real.exp_add,Real.exp_log hz0,rpow_def_of_pos hQ0]
 have hR:0 ≤ R:= by
   by_contra! h
   have:= mul_neg_of_neg_of_pos h (pow_pos hz0 N)
   linarith
 have hres':(z-1)/2 ≤ R*(z*Q^ε):= hres.trans (mulLeft_le hzpow hR)
 rw [rpow_neg hQ0.le,←div_eq_mul_inv]
 apply (div_le_iff₀ (rpow_pos_of_pos hQ0 ε)).mpr
 apply (div_le_iff₀ (by positivity:(0:ℝ) < 2*z)).mpr
 nlinarith
open Complex Filter Topology Finset Set MeasureTheory
def regZeta:ℂ → ℂ :=
 regSeries (posCoeffs (fun _ => 1)) 1
lemma zetaRegular_diffAt {s:ℂ} (hs:0 < s.re) :
   DifferentiableAt ℂ regZeta s :=
 regularSeries_diffAt zero_le_one (fun _ ht => discr_const_bound ht.le) hs
lemma zetaRegular_eq_of_one_lt_re {s:ℂ} (hs:1 < s.re) :
   regZeta s = riemannZeta s-1/(s-1):= by
 rw [regZeta,regularSeries_eq_LSeries_sub (positiveCoeffs_norm_le (by simp))
   zero_le_one (fun _ ht => discr_const_bound ht.le) hs,LSeries_positiveCoeffs]
 rw [show (fun _:ℕ => (1:ℂ)) = 1 from rfl,LSeries_one_eq_riemannZeta hs]
lemma poleRemovedZeta_eq {s:ℂ} (hs:0 < s.re) :
   LFunctionTrivChar₁ 1 s = (s-1)*regZeta s+1:= by
 have hF:AnalyticOnNhd ℂ (LFunctionTrivChar₁ 1) {s:ℂ | 0 < s.re} :=
   fun z _ => (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).analyticAt z
 have hG:AnalyticOnNhd ℂ (fun s:ℂ => (s-1)*regZeta s+1) {s:ℂ | 0 < s.re}:= by
   apply DifferentiableOn.analyticOnNhd ?_ (continuous_re.isOpen_preimage _ isOpen_Ioi)
   intro z hz
   exact (((differentiableAt_id.sub_const 1).mul (zetaRegular_diffAt hz)).add_const 1).differentiableWithinAt
 have he:LFunctionTrivChar₁ 1 =ᶠ[𝓝 (2:ℂ)]
     fun s:ℂ => (s-1)*regZeta s+1:= by
   filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually
     (lt_mem_nhds (by norm_num:(1:ℝ) < (2:ℂ).re))] with z hz
   have hz1:z ≠ 1:= by intro h; simp [h] at hz
   rw [LFunctionTrivChar₁,update_of_ne hz1,
     LFunctionTrivChar,LFunction_modOne_eq,
     zetaRegular_eq_of_one_lt_re hz]
   field_simp
   ring
 exact hF.eqOn_of_preconnected_of_eventuallyEq hG (convex_halfSpace_re_gt 0).isPreconnected
   (show (2:ℂ) ∈ {s:ℂ | 0 < s.re} by norm_num) he hs
lemma zetaRegular_eq {s:ℂ} (hs:0 < s.re) (hs1:s ≠ 1) :
   regZeta s = riemannZeta s-1/(s-1):= by
 have h:= poleRemovedZeta_eq hs
 rw [LFunctionTrivChar₁,update_of_ne hs1,
   LFunctionTrivChar,LFunction_modOne_eq] at h
 have hn:s-1 ≠ 0:= sub_ne_zero.mpr hs1
 apply (mul_left_cancel₀ hn)
 rw [mul_sub,mul_div_cancel₀ _ hn]
 linear_combination -h
lemma regularSeries_norm_simple {f:ℕ → ℂ} {c:ℂ} {D:ℝ} (hD:0 ≤ D)
   (hb:∀ t, 1 < t → ‖discr f c t‖ ≤ D) {s:ℂ} (hs:0 < s.re) :
   ‖regSeries f c s‖ ≤ ‖c‖+‖s‖*D/s.re:= by
 have h:= discrTail_norm_le zero_lt_one hD (measurable_seriesDiscr f c) hb hs
 simp only [Real.one_rpow,mul_one] at h
 calc
   _ ≤ ‖c‖+‖s*discrTail (discr f c) 1 s‖:= norm_add_le _ _
   _ ≤ ‖c‖+‖s‖*(D/s.re):= by rw [norm_mul]; gcongr
   _ = _:= by ring
lemma closedBall_two_re_norm {s:ℂ} (hs:s ∈ closedBall 2 (7/4:ℝ)) :
   (1/4:ℝ) ≤ s.re ∧ ‖s‖ ≤ 4:= by
 have hd:= mem_closedBall.mp hs
 have hr:= re_le_norm ((2:ℂ)-s)
 rw [sub_re,←dist_eq_norm,dist_comm] at hr
 have hn:‖s‖ ≤ dist s 2+‖(2:ℂ)‖:= by simpa [dist_eq_norm] using norm_add_le (s-2) (2:ℂ)
 norm_num at hr hn
 constructor <;> linarith
lemma zetaRegular_norm_le_seventeen {s:ℂ} (hs:s ∈ closedBall 2 (7/4:ℝ)) :
   ‖regZeta s‖ ≤ 17:= by
 obtain ⟨hre,hnorm⟩:= closedBall_two_re_norm hs
 have hp:0 < s.re:= by linarith
 have h:= regularSeries_norm_simple zero_le_one (fun _ ht => discr_const_bound ht.le) hp
 change ‖regZeta s‖ ≤ _ at h
 norm_num at h
 have hq:‖s‖/s.re ≤ 16:= (div_le_iff₀ hp).mpr (by linarith)
 linarith
lemma LFunction_norm_poly {q:ℕ} [NeZero q] {χ:DCh q}
   (hχ:χ ≠ 1) {s:ℂ} (hs:s ∈ closedBall 2 (7/4:ℝ)) :
   ‖χ.LFunction s‖ ≤ 16*((q:ℝ)+1):= by
 obtain ⟨hre,hnorm⟩:= closedBall_two_re_norm hs
 have hp:0 < s.re:= by linarith
 have hb:= regularSeries_norm_simple (by positivity:(0:ℝ) ≤ q+1)
   (fun t _ => discr_char_bound hχ t) hp
 rw [regularSeries_char_eq hχ hp] at hb
 simp only [norm_zero,zero_add] at hb
 apply hb.trans
 apply (div_le_iff₀ hp).mpr
 nlinarith [cast_nonneg (α:=ℝ) q]
def regZetaProd (P:ℂ → ℂ) (s:ℂ):ℂ :=
 regZeta s*P s+dslope P 1 s
lemma regularizedZetaProduct_diffOn {P:ℂ → ℂ}
   (hP:DifferentiableOn ℂ P {s:ℂ | 0 < s.re}) :
   DifferentiableOn ℂ (regZetaProd P) {s:ℂ | 0 < s.re}:= by
 have hs:{s:ℂ | 0 < s.re} ∈ 𝓝 (1:ℂ) :=
   (continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by norm_num)
 have hd:= (Complex.differentiableOn_dslope hs).mpr hP
 have hz:DifferentiableOn ℂ regZeta {s:ℂ | 0 < s.re} :=
   fun s hs => (zetaRegular_diffAt hs).differentiableWithinAt
 exact (hz.mul hP).add hd
lemma regularizedZetaProduct_eq {P:ℂ → ℂ} {s:ℂ} (hs:0 < s.re) (hs1:s ≠ 1) :
   regZetaProd P s = riemannZeta s*P s-P 1/(s-1):= by
 rw [regZetaProd,zetaRegular_eq hs hs1,dslope_of_ne P hs1,slope_def_field]
 ring
lemma regularizedZetaProduct_bound {P:ℂ → ℂ} {B:ℝ}
   (hP:DifferentiableOn ℂ P {s:ℂ | 0 < s.re}) (_hB:0 ≤ B)
   (hb:∀ s ∈ closedBall (2:ℂ) (7/4:ℝ), ‖P s‖ ≤ B) :
   DiffContOnCl ℂ (regZetaProd P) (ball 2 (3/2:ℝ)) ∧
     ∀ s ∈ closedBall (2:ℂ) (3/2:ℝ), ‖regZetaProd P s‖ ≤ 21*B:= by
 have hsRe (s:ℂ) (hs:s ∈ closedBall 2 (7/4:ℝ)):0 < s.re:= by
   have:= (closedBall_two_re_norm hs).1
   linarith
 have hder (s:ℂ) (hs:s ∈ closedBall 2 (3/2:ℝ)):‖deriv P s‖ ≤ 4*B:= by
   have hsub:closedBall s (1/4:ℝ) ⊆ closedBall (2:ℂ) (7/4:ℝ):= by
     intro z hz
     have hdist:= dist_triangle z s (2:ℂ)
     have hz':= mem_closedBall.mp hz
     have hs':= mem_closedBall.mp hs
     apply mem_closedBall.mpr
     linarith
   have hdiff:DiffContOnCl ℂ P (ball s (1/4:ℝ)):= by
     apply DifferentiableOn.diffContOnCl
     rw [closure_ball _ (by norm_num:(1/4:ℝ) ≠ 0)]
     exact hP.mono (fun z hz => hsRe z (hsub hz))
   have h:= Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num:(0:ℝ) < 1/4)
     hdiff (fun z hz => hb z (hsub (Metric.sphere_subset_closedBall hz)))
   convert h using 1; ring
 have hone:(1:ℂ) ∈ closedBall (2:ℂ) (3/2:ℝ):= by norm_num [mem_closedBall,dist_eq_norm]
 have hdslope (s:ℂ) (hs:s ∈ closedBall 2 (3/2:ℝ)):‖dslope P 1 s‖ ≤ 4*B:= by
   by_cases hs1:s = 1
   · subst s
     simpa only [dslope_same] using hder 1 hone
   · rw [dslope_of_ne P hs1,slope_def_field,norm_div]
     have hd:= (convex_closedBall (2:ℂ) (3/2:ℝ)).norm_image_sub_le_of_norm_deriv_le
       (fun z hz => (hP z (hsRe z (closedBall_subset_closedBall (by norm_num) hz))).differentiableAt
         ((continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds
           (hsRe z (closedBall_subset_closedBall (by norm_num) hz)))) hder hone hs
     exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hs1))).mpr hd
 constructor
 · apply DifferentiableOn.diffContOnCl
   rw [closure_ball _ (by norm_num:(3/2:ℝ) ≠ 0)]
   exact (regularizedZetaProduct_diffOn hP).mono
     (fun z hz => hsRe z (closedBall_subset_closedBall (by norm_num) hz))
 · intro s hs
   have hs':= closedBall_subset_closedBall (by norm_num:(3/2:ℝ) ≤ 7/4) hs
   calc
     _ ≤ ‖regZeta s*P s‖+‖dslope P 1 s‖:= norm_add_le _ _
     _ ≤ 17*B+4*B:= by rw [norm_mul]; gcongr; exact zetaRegular_norm_le_seventeen hs'; exact hb s hs'; exact hdslope s hs
     _ = _:= by ring
open Complex Finset ArithmeticFunction
open scoped ComplexOrder
def PrimePowerEq (p:ℕ) (f g:ArithmeticFunction ℂ):Prop :=
 ∀ k:ℕ, f (p^k) = g (p^k)
lemma PrimePowerEq.refl (p:ℕ) (f:ArithmeticFunction ℂ):PrimePowerEq p f f:= fun _ => rfl
lemma PrimePowerEq.mul {p:ℕ} (hp:p.Prime) {f f' g g':ArithmeticFunction ℂ}
   (hf:PrimePowerEq p f f') (hg:PrimePowerEq p g g'):PrimePowerEq p (f*g) (f'*g'):= by
 intro k
 simp only [mul_apply]
 apply sum_congr rfl
 intro x hx
 obtain ⟨i,hi,hxi⟩:= (Nat.dvd_prime_pow hp).mp (mem_divisors.mp
   (Nat.fst_mem_divisors_of_mem_antidiagonal hx)).1
 obtain ⟨j,hj,hxj⟩:= (Nat.dvd_prime_pow hp).mp (mem_divisors.mp
   (Nat.snd_mem_divisors_of_mem_antidiagonal hx)).1
 rw [hxi,hxj,hf,hg]
lemma primePower_zeta {p:ℕ} (hp:p.Prime) (k:ℕ) :
   (arithZeta:ArithmeticFunction ℂ) (p^k) = 1:= by
 simp [hp.ne_zero]
lemma primePower_one {p:ℕ} (hp:p.Prime) (k:ℕ) :
   (1:ArithmeticFunction ℂ) (p^k) = (0:ℂ)^k:= by
 cases k with
 | zero => simp
 | succ k =>
   have hn:p^(k+1) ≠ 1:= by
     have h:1 < p^(k+1):= one_lt_pow₀ hp.one_lt (by omega)
     omega
   simp [hp.ne_one]
lemma primePower_char {q p:ℕ} (χ:DCh q) (hp:p.Prime) (k:ℕ) :
   toArithmeticFunction (χ ·) (p^k) = χ (p:ZMod q)^k:= by
 simp [toArithmeticFunction,hp.ne_zero]
lemma arith_convolution_nonneg {f g:ArithmeticFunction ℂ}
   (hf:∀ n, 0 ≤ f n) (hg:∀ n, 0 ≤ g n) (n:ℕ):0 ≤ (f*g) n:= by
 rw [mul_apply]
 exact sum_nonneg (fun x _ => mul_nonneg (hf x.1) (hg x.2))
def biquadCoeffs {q r:ℕ}
   (χ:DCh q) (ψ:DCh r):ArithmeticFunction ℂ :=
 arithZeta*toArithmeticFunction (χ ·)*toArithmeticFunction (ψ ·) *
   (toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·))
lemma biquadCoeffs_multiplicative {q r:ℕ}
   (χ:DCh q) (ψ:DCh r) :
   (biquadCoeffs χ ψ).IsMultiplicative:= by
 exact ((isMultiplicative_zeta.natCast.mul (isMultiplicative_toArithmeticFunction χ)).mul
   (isMultiplicative_toArithmeticFunction ψ)).mul
   ((isMultiplicative_toArithmeticFunction χ).pmul (isMultiplicative_toArithmeticFunction ψ))
lemma biquadCoeffs_comm {q r:ℕ}
   (χ:DCh q) (ψ:DCh r) :
   biquadCoeffs χ ψ = biquadCoeffs ψ χ:= by
 unfold biquadCoeffs
 rw [ArithmeticFunction.pmul_comm]
 ring
lemma biquad_prime_zero {q r p:ℕ}
   (χ:DCh q) (ψ:DCh r) (hp:p.Prime)
   (hχ:χ (p:ZMod q) = 0) :
   PrimePowerEq p (biquadCoeffs χ ψ) ψ.zetaMul:= by
 have hf:PrimePowerEq p (toArithmeticFunction (χ ·)) 1:= by
   intro k
   rw [primePower_char χ hp, hχ,primePower_one hp]
 have hh:PrimePowerEq p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·))) 1:= by
   intro k
   rw [pmul_apply,primePower_char χ hp,primePower_char ψ hp,
     hχ,←mul_pow,zero_mul,primePower_one hp]
 have h:= ((PrimePowerEq.refl p (arithZeta:ArithmeticFunction ℂ)).mul hp hf).mul hp
   (PrimePowerEq.refl p (toArithmeticFunction (ψ ·))) |>.mul hp hh
 simpa only [mul_one,biquadCoeffs,zetaMul] using h
lemma biquad_prime_one {q r p:ℕ}
   (χ:DCh q) (ψ:DCh r) (hp:p.Prime)
   (hχ:χ (p:ZMod q) = 1) :
   PrimePowerEq p (biquadCoeffs χ ψ) (ψ.zetaMul*ψ.zetaMul):= by
 have hf:PrimePowerEq p (toArithmeticFunction (χ ·)) arithZeta:= by
   intro k
   rw [primePower_char χ hp,hχ,one_pow,primePower_zeta hp]
 have hh:PrimePowerEq p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)))
     (toArithmeticFunction (ψ ·)):= by
   intro k
   rw [pmul_apply,primePower_char χ hp,hχ,one_pow,one_mul]
 have h:= ((PrimePowerEq.refl p (arithZeta:ArithmeticFunction ℂ)).mul hp hf).mul hp
   (PrimePowerEq.refl p (toArithmeticFunction (ψ ·))) |>.mul hp hh
 have he:(arithZeta:ArithmeticFunction ℂ)*arithZeta*
     toArithmeticFunction (ψ ·)*toArithmeticFunction (ψ ·) = ψ.zetaMul*ψ.zetaMul:= by
   unfold zetaMul
   ring
 simpa only [he,biquadCoeffs] using h
lemma biquad_prime_neg_one {q r p:ℕ}
   (χ:DCh q) (ψ:DCh r) (hp:p.Prime)
   (hχ:χ (p:ZMod q) = -1) (hψ:ψ (p:ZMod r) = -1) :
   PrimePowerEq p (biquadCoeffs χ ψ) (χ.zetaMul*χ.zetaMul):= by
 have hg:PrimePowerEq p (toArithmeticFunction (ψ ·)) (toArithmeticFunction (χ ·)):= by
   intro k
   rw [primePower_char ψ hp,primePower_char χ hp,hχ,hψ]
 have hh:PrimePowerEq p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)))
     arithZeta:= by
   intro k
   rw [pmul_apply,primePower_char χ hp,primePower_char ψ hp,
     hχ,hψ,←mul_pow,neg_mul_neg,one_mul,one_pow,primePower_zeta hp]
 have h:= ((PrimePowerEq.refl p (arithZeta:ArithmeticFunction ℂ)).mul hp
   (PrimePowerEq.refl p (toArithmeticFunction (χ ·)))).mul hp hg |>.mul hp hh
 have he:(arithZeta:ArithmeticFunction ℂ)*toArithmeticFunction (χ ·)*
     toArithmeticFunction (χ ·)*arithZeta = χ.zetaMul*χ.zetaMul:= by
   unfold zetaMul
   ring
 simpa only [he,biquadCoeffs] using h
lemma biquadCoeffs_nonneg {q r:ℕ} {χ:DCh q}
   {ψ:DCh r} (hχ:χ^2=1) (hψ:ψ^2=1) (n:ℕ) :
   0 ≤ biquadCoeffs χ ψ n:= by
 have hp (p:ℕ) (hp:p.Prime) (k:ℕ):0 ≤ biquadCoeffs χ ψ (p^k):= by
   rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ (p:ZMod q) with h0|h1|hm
   · rw [biquad_prime_zero χ ψ hp h0 k]
     exact zetaMul_nonneg hψ _
   · rw [biquad_prime_one χ ψ hp h1 k]
     exact arith_convolution_nonneg (zetaMul_nonneg hψ)
       (zetaMul_nonneg hψ) _
   · rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hψ (p:ZMod r) with h0|h1|hm'
     · rw [biquadCoeffs_comm χ ψ,biquad_prime_zero ψ χ hp h0 k]
       exact zetaMul_nonneg hχ _
     · rw [biquadCoeffs_comm χ ψ,biquad_prime_one ψ χ hp h1 k]
       exact arith_convolution_nonneg (zetaMul_nonneg hχ)
         (zetaMul_nonneg hχ) _
     · rw [biquad_prime_neg_one χ ψ hp hm hm' k]
       exact arith_convolution_nonneg (zetaMul_nonneg hχ)
         (zetaMul_nonneg hχ) _
 rcases eq_or_ne n 0 with rfl|hn
 · simp
 · simpa only [(biquadCoeffs_multiplicative χ ψ).multiplicative_factorization _ hn,
     Finsupp.prod, Nat.support_factorization] using
     prod_nonneg (fun p hp' => hp p (prime_of_mem_primeFactors hp') _)
end PrimeGaps
end OAI
namespace OAI
namespace PrimeGaps
section
open Complex Filter Topology Set MeasureTheory Finset ArithmeticFunction
lemma quad_char_im {q:ℕ} {χ:DCh q} (hχ:χ^2=1)
   (a:ZMod q):(χ a).im = 0:= by
 rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ a with h|h|h <;> simp [h]
lemma regularSeries_im_zero {f:ℕ → ℂ} {c:ℂ} {D:ℝ}
   (hf:∀ n, (f n).im=0) (hc:c.im=0) (hD:0 ≤ D)
   (hb:∀ t, 1<t → ‖discr f c t‖ ≤ D) {x:ℝ} (hx:0<x) :
   (regSeries f c x).im=0:= by
 have hi:= discrTail_integrable zero_lt_one hD (measurable_seriesDiscr f c) hb
   (show 0<(x:ℂ).re from hx)
 have he:(discrTail (discr f c) 1 x).im=0:= by
   unfold discrTail
   change RCLike.im (∫ t in Ioi (1:ℝ), discr f c t*(t:ℂ)^(-((x:ℂ)+1)))=0
   rw [←integral_im hi]
   apply integral_eq_zero_of_ae
   filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
   have hp:((t:ℂ)^(-((x:ℂ)+1))).im=0:= by
     rw [show -((x:ℂ)+1)= (-(x+1):ℝ) by push_cast; rfl,
       ←Complex.ofReal_cpow (by exact (zero_lt_one.trans ht).le:0≤t)]
     rfl
   change (discr f c t*(t:ℂ)^(-((x:ℂ)+1))).im=0
   rw [mul_im,hp,mul_zero,zero_add]
   have hz:(discr f c t).im=0:= by simp [discr,mul_im,hc,hf]
   rw [hz,zero_mul]
 simp [regSeries,mul_im,hc,he]
lemma quad_LFunction_im {q:ℕ} [NeZero q] {χ:DCh q}
   (hχ:χ≠1) (hχ2:χ^2=1) {x:ℝ} (hx:0<x):(χ.LFunction x).im=0:= by
 rw [←regularSeries_char_eq hχ hx]
 apply regularSeries_im_zero _ (by simp) (by positivity:(0:ℝ)≤q+1)
   (fun t _ => discr_char_bound hχ t) hx
 intro n
 simp only [posCoeffs]
 split_ifs <;> simp [quad_char_im hχ2]
lemma LSeries_char_summ {q:ℕ} [NeZero q] (χ:DCh q)
   {s:ℂ} (hs:1<s.re) :
   LSeriesSummable (toArithmeticFunction (fun n:ℕ => χ (n:ZMod q))) s:= by
 apply (LSeriesSummable_congr _ (fun h => (χ.apply_eq_toArithmeticFunction_apply h).symm)).mpr
 exact ZMod.LSeriesSummable_of_one_lt_re χ hs
lemma LSeries_char_eq {q:ℕ} [NeZero q] (χ:DCh q)
   {s:ℂ} (hs:1<s.re) :
   LSeries (toArithmeticFunction (fun n:ℕ => χ (n:ZMod q))) s = χ.LFunction s:= by
 rw [χ.LFunction_eq_LSeries hs]
 exact (LSeries_congr χ.apply_eq_toArithmeticFunction_apply s).symm
lemma LSeries_zeta_complex_eq {s:ℂ} (hs:1<s.re) :
   LSeries (arithZeta:ArithmeticFunction ℂ) s=riemannZeta s:= by
 rw [←LSeries_one_eq_riemannZeta hs]
 apply LSeries_congr
 intro n hn
 simp [hn]
lemma LSeries_zetaMul_eq {q:ℕ} [NeZero q] (χ:DCh q)
   {s:ℂ} (hs:1<s.re):LSeries χ.zetaMul s=riemannZeta s*χ.LFunction s:= by
 have hz:LSeriesSummable (arithZeta:ArithmeticFunction ℂ) s:= by
   apply LSeriesSummable_of_bounded_of_one_lt_re (m:=1) _ hs
   intro n hn
   simp [hn]
 rw [zetaMul,LSeries_mul' hz
   (LSeries_char_summ χ hs),LSeries_char_eq χ hs,LSeries_zeta_complex_eq hs]
open scoped ComplexOrder in
lemma quad_LFunction_re_pos_of_one_lt {q:ℕ} [NeZero q]
   {χ:DCh q} (hχ2:χ^2=1) {x:ℝ} (hx:1<x) :
   0<(χ.LFunction x).re:= by
 have hp:= LSeries.positive (zetaMul_nonneg hχ2)
   (χ.isMultiplicative_zetaMul.map_one ▸ zero_lt_one)
   (lt_of_le_of_lt (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
     (fun s hs => χ.LSeriesSummable_zetaMul hs)) (show (1:EReal)<x by exact_mod_cast hx))
 rw [LSeries_zetaMul_eq χ hx] at hp
 have hr:= (Complex.pos_iff.mp hp).1
 rw [mul_re,riemannZeta_im_eq_zero_of_one_lt hx,zero_mul,sub_zero] at hr
 exact (mul_pos_iff.mp hr).resolve_right (fun h => (riemannZeta_re_pos_of_one_lt hx).not_ge h.1.le) |>.2
lemma quad_LFunction_re_pos_one {q:ℕ} [NeZero q] {χ:DCh q}
   (hχ:χ≠1) (hχ2:χ^2=1):0<(χ.LFunction 1).re:= by
 have hc:Continuous (fun x:ℝ => (χ.LFunction x).re) :=
   Complex.continuous_re.comp ((differentiable_LFunction hχ).continuous.comp
     continuous_ofReal)
 have hn:0≤(χ.LFunction 1).re:= by
   apply ge_of_tendsto (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
     Tendsto (fun x:ℝ => (χ.LFunction x).re) (𝓝[>] 1) (𝓝 ((χ.LFunction 1).re)))
   filter_upwards [self_mem_nhdsWithin] with x hx
   exact (quad_LFunction_re_pos_of_one_lt hχ2 hx).le
 refine lt_of_le_of_ne hn ?_
 intro he
 apply LFunction_apply_one_ne_zero hχ
 apply Complex.ext
 · simpa using he.symm
 · simpa using quad_LFunction_im hχ hχ2 (x:=1) zero_lt_one
lemma quad_LFunction_re_pos_of_no_root {q:ℕ} [NeZero q]
   {χ:DCh q} (hχ:χ≠1) (hχ2:χ^2=1)
   {β:ℝ} (hβ:0<β) (hβ1:β≤1)
   (hz:∀ x ∈ Set.Icc β 1, χ.LFunction x≠0):0<(χ.LFunction β).re:= by
 by_contra! hn
 have hc:Continuous (fun x:ℝ => (χ.LFunction x).re) :=
   Complex.continuous_re.comp ((differentiable_LFunction hχ).continuous.comp
     continuous_ofReal)
 obtain ⟨x,hx,hxe⟩:= intermediate_value_Icc hβ1 hc.continuousOn
   (show (0:ℝ) ∈ Set.Icc ((χ.LFunction β).re) ((χ.LFunction 1).re) from
     ⟨hn,(quad_LFunction_re_pos_one hχ hχ2).le⟩)
 apply hz x hx
 apply Complex.ext
 · simpa using hxe
 · simpa using quad_LFunction_im hχ hχ2 (hβ.trans_le hx.1)
end
section
open Complex Finset ArithmeticFunction
def productChar {q r:ℕ} (χ:DCh q)
   (ψ:DCh r):DCh (q*r) :=
 χ.changeLevel (dvd_mul_right q r)*ψ.changeLevel (dvd_mul_left r q)
lemma changeLevel_natCast {q m:ℕ} (χ:DCh q) (hqm:q∣m)
   {n:ℕ} (hn:n.Coprime m) :
   χ.changeLevel hqm (n:ZMod m)=χ (n:ZMod q):= by
 have h:= χ.changeLevel_eq_cast_of_dvd hqm (ZMod.unitOfCoprime n hn)
 simp only [ZMod.coe_unitOfCoprime] at h
 rw [ZMod.cast_natCast hqm] at h
 exact h
lemma productChar_apply {q r n:ℕ} (χ:DCh q)
   (ψ:DCh r):productChar χ ψ (n:ZMod (q*r))=
     χ (n:ZMod q)*ψ (n:ZMod r):= by
 by_cases hn:n.Coprime (q*r)
 · simp only [productChar,MulChar.mul_apply,changeLevel_natCast _ _ hn]
 · rw [MulChar.map_nonunit _ (by rwa [ZMod.isUnit_iff_coprime])]
   by_cases hq:n.Coprime q
   · have hr:¬n.Coprime r:= fun hr => hn (hq.mul_right hr)
     rw [ψ.map_nonunit (by rwa [ZMod.isUnit_iff_coprime]),mul_zero]
   · rw [χ.map_nonunit (by rwa [ZMod.isUnit_iff_coprime]),zero_mul]
lemma productChar_quad {q r:ℕ} {χ:DCh q}
   {ψ:DCh r} (hχ:χ^2=1) (hψ:ψ^2=1) :
   (productChar χ ψ)^2=1:= by
 simp [productChar,mul_pow,←map_pow,hχ,hψ]
lemma productChar_ne_one_of_levels_ne {q r:ℕ} [NeZero q] [NeZero r]
   {χ:DCh q} {ψ:DCh r}
   (hχ:χ.IsPrimitive) (hψ:ψ.IsPrimitive) (hψ2:ψ^2=1) (hqr:q≠r) :
   productChar χ ψ≠1:= by
 intro h
 have h2:(ψ.changeLevel (dvd_mul_left r q))^2=1:= by rw [←map_pow,hψ2,map_one]
 have he:χ.changeLevel (dvd_mul_right q r) = ψ.changeLevel (dvd_mul_left r q):= by
   calc
     _ = (χ.changeLevel (dvd_mul_right q r)*ψ.changeLevel (dvd_mul_left r q))*
         ψ.changeLevel (dvd_mul_left r q):= by rw [mul_assoc,←pow_two,h2,mul_one]
     _ = _:= by rw [show χ.changeLevel (dvd_mul_right q r)*ψ.changeLevel (dvd_mul_left r q)=1 from h,one_mul]
 have hc:= congrArg DirichletCharacter.conductor he
 rw [DirichletCharacter.conductor_changeLevel,DirichletCharacter.conductor_changeLevel,
   hχ,hψ] at hc
 exact hqr hc
lemma productChar_toArithFunction {q r:ℕ} (χ:DCh q)
   (ψ:DCh r) :
   toArithmeticFunction (productChar χ ψ ·)=
     (toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)):= by
 ext n
 by_cases hn:n=0
 · simp [hn]
 · rw [pmul_apply]
   simp [toArithmeticFunction,hn,productChar_apply]
end
section
open Complex Filter Topology Set MeasureTheory Finset
open scoped ComplexOrder in
lemma zeta_product_residue_lower {P:ℂ → ℂ} {a:ℕ → ℂ} {A B Q β ε:ℝ}
   (hP:DifferentiableOn ℂ P {s:ℂ | 0<s.re})
   (hB:0≤B) (hb:∀ s ∈ closedBall (2:ℂ) (7/4:ℝ), ‖P s‖≤B)
   (hA:0≤A) (hQ:2≤Q) (hQA:12*A≤Q) (hBQ:21*B≤A*Q^4)
   (hβ:3/4≤β) (hβ1:β<1) (hβε:60*(1-β)≤ε)
   (ha:∀ n, 0≤a n) (ha1:1≤a 1) (haC:LSeries.abscissaOfAbsConv a≤1)
   (haP:∀ s:ℂ, 1<s.re → LSeries a s=riemannZeta s*P s)
   (hvalue:(riemannZeta β*P β).re≤0) (hreal:(P 1).im=0) :
   ((1-β)/(2*(2-β)))*Q^(-ε)≤(P 1).re:= by
 let H:= regZetaProd P
 have hR:P 1=((P 1).re:ℂ):= by apply Complex.ext <;> simp [hreal]
 obtain ⟨hf,hbound⟩:= regularizedZetaProduct_bound hP hB hb
 have he:H =ᶠ[𝓝 (2:ℂ)] fun s => LSeries a s-((P 1).re:ℂ)/(s-1):= by
   filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually
     (lt_mem_nhds (by norm_num:(1:ℝ)<(2:ℂ).re))] with s hs
   have hs1:s≠1:= by intro h; simp [h] at hs
   rw [show H s=regZetaProd P s from rfl,regularizedZetaProduct_eq (by linarith) hs1,
     ←haP s hs,hR]
   simp only [ofReal_re]
 have hac:LSeries.abscissaOfAbsConv a<(2:ℝ):= haC.trans_lt (by exact_mod_cast (show (1:ℝ)<2 by norm_num))
 obtain ⟨ha0,han⟩:= signedTaylorCoeff_regular_nonneg ha ha1 hac he
 have hz:1<2-β:= by linarith
 have hz0:0<2-β:= by linarith
 have hzr:2-β<(3/2:ℝ):= by linarith
 have hv:(∑' n:ℕ, taylorCoeff H n*(2-β)^n)≤(P 1).re/((2-β)-1):= by
   rw [(signedTaylorCoeff_hasSum hf.differentiableOn (by rwa [abs_of_pos hz0])).tsum_eq]
   have hβ0:0<β:= by linarith
   have hβne:(β:ℂ)≠1:= by intro h; have:= congrArg Complex.re h; simp at this; linarith
   rw [show (2-(2-β):ℝ)=β by ring]
   change (regZetaProd P β).re≤_
   rw [regularizedZetaProduct_eq hβ0 hβne,sub_re,hR,
     ←ofReal_one,←ofReal_sub,←Complex.ofReal_div,ofReal_re]
   have hid:(P 1).re/(β-1) = -(P 1).re/((2-β)-1):= by rw [show β-1 = -((2-β)-1) by ring,div_neg,neg_div]
   simp only [ofReal_one,ofReal_re]
   rw [hid,neg_div,sub_neg_eq_add]
   exact add_le_of_nonpos_left hvalue
 have hn (n:ℕ):|taylorCoeff H n|≤(A*Q^4)/(3/2)^n:= by
   apply (signedTaylorCoeff_norm_bound (by norm_num:(0:ℝ)<3/2) hf
     (fun s hs => (hbound s (Metric.sphere_subset_closedBall hs)).trans hBQ) n)
 have hr:= residue_poly_lower (ε:=ε) hA hQ hQA hz (by linarith) (by linarith) hn
   (by simpa [taylorCoeff] using ha0) han hv
 convert hr using 1
 congr 2
 ring
lemma zeta_re_neg_near_one {β:ℝ} (hβ:99/100≤β) (hβ1:β<1) :
   (riemannZeta β).re<0:= by
 have hβ0:0<β:= by linarith
 have hβne:(β:ℂ)≠1:= by intro h; have:= congrArg Complex.re h; simp at this; linarith
 have hmem:(β:ℂ) ∈ closedBall 2 (7/4:ℝ):= by
   rw [mem_closedBall,dist_eq_norm,←Complex.ofReal_ofNat,←ofReal_sub,
     norm_real,norm_eq_absR,abs_of_neg (by linarith:β-2<0)]
   linarith
 have hb:= (re_le_norm (regZeta β)).trans (zetaRegular_norm_le_seventeen hmem)
 rw [zetaRegular_eq hβ0 hβne,sub_re,←ofReal_one,
   ←ofReal_sub,←Complex.ofReal_div,ofReal_re] at hb
 have hd:1/(β-1)≤-100:= (div_le_iff_of_neg (by linarith:β-1<0)).mpr (by linarith)
 linarith
end
open Complex Filter Topology Set MeasureTheory Finset ArithmeticFunction
lemma LSeries_zeta_complex_summ {s:ℂ} (hs:1<s.re) :
   LSeriesSummable (arithZeta:ArithmeticFunction ℂ) s:= by
 apply LSeriesSummable_of_bounded_of_one_lt_re (m:=1) _ hs
 intro n hn
 simp [hn]
lemma biquadCoeffs_summ {q r:ℕ} [NeZero q] [NeZero r]
   (χ:DCh q) (ψ:DCh r) {s:ℂ} (hs:1<s.re) :
   LSeriesSummable (biquadCoeffs χ ψ) s:= by
 rw [biquadCoeffs,←productChar_toArithFunction]
 exact LSeriesSummable_mul
   (LSeriesSummable_mul
     (LSeriesSummable_mul (LSeries_zeta_complex_summ hs) (LSeries_char_summ χ hs))
     (LSeries_char_summ ψ hs)) (LSeries_char_summ (productChar χ ψ) hs)
lemma LSeries_biquad_eq {q r:ℕ} [NeZero q] [NeZero r]
   (χ:DCh q) (ψ:DCh r) {s:ℂ} (hs:1<s.re) :
   LSeries (biquadCoeffs χ ψ) s=
     riemannZeta s*(χ.LFunction s*ψ.LFunction s*(productChar χ ψ).LFunction s):= by
 have hz:= LSeries_zeta_complex_summ hs
 have hχ:= LSeries_char_summ χ hs
 have hψ:= LSeries_char_summ ψ hs
 have hp:= LSeries_char_summ (productChar χ ψ) hs
 rw [biquadCoeffs,←productChar_toArithFunction,
   LSeries_mul' (LSeriesSummable_mul (LSeriesSummable_mul hz hχ) hψ) hp,
   LSeries_mul' (LSeriesSummable_mul hz hχ) hψ,
   LSeries_mul' hz hχ,LSeries_zeta_complex_eq hs,
   LSeries_char_eq χ hs,LSeries_char_eq ψ hs,
   LSeries_char_eq (productChar χ ψ) hs]
 ring
lemma quad_residue_lower_of_no_root {q:ℕ} [NeZero q]
   {χ:DCh q} (hχ:χ≠1) (hχ2:χ^2=1)
   {β ε:ℝ} (hβ:99/100≤β) (hβ1:β<1) (hβε:60*(1-β)≤ε)
   (hq:(4032:ℝ)≤q+1) (hz:∀ x ∈ Set.Icc β 1, χ.LFunction x≠0) :
   ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖:= by
 have hQ:(2:ℝ)≤q+1:= by linarith
 have hpow:(q:ℝ)+1≤((q:ℝ)+1)^4:= le_self_pow₀ (by linarith) (by norm_num)
 have hv:(riemannZeta β*χ.LFunction β).re≤0:= by
   rw [mul_re,quad_LFunction_im hχ hχ2 (by linarith),mul_zero,sub_zero]
   exact mul_nonpos_of_nonpos_of_nonneg (zeta_re_neg_near_one hβ hβ1).le
     (quad_LFunction_re_pos_of_no_root hχ hχ2 (by linarith) hβ1.le hz).le
 apply le_trans _ (re_le_norm _)
 apply zeta_product_residue_lower (a:=χ.zetaMul) (A:=336) (B:=16*((q:ℝ)+1))
   (differentiable_LFunction hχ).differentiableOn (by positivity)
   (fun s hs => LFunction_norm_poly hχ hs) (by norm_num) hQ
   (by norm_num; exact hq) (by nlinarith) (by linarith) hβ1 hβε
   (zetaMul_nonneg hχ2)
   (by simp only [χ.isMultiplicative_zetaMul.map_one,le_refl])
   (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (fun s hs => χ.LSeriesSummable_zetaMul hs))
   (fun s hs => LSeries_zetaMul_eq χ hs) hv
   (by simpa using quad_LFunction_im hχ hχ2 (x:=1) zero_lt_one)
lemma biquad_norm_bound {q r:ℕ} [NeZero q] [NeZero r]
   {χ:DCh q} {ψ:DCh r}
   (hχ:χ≠1) (hψ:ψ≠1) (hp:productChar χ ψ≠1)
   {s:ℂ} (hs:s ∈ closedBall 2 (7/4:ℝ)) :
   ‖χ.LFunction s*ψ.LFunction s*(productChar χ ψ).LFunction s‖≤
     16^3*((q:ℝ)+1)^2*((r:ℝ)+1)^2:= by
 have hq0:(0:ℝ)≤q:= cast_nonneg q
 have hr0:(0:ℝ)≤r:= cast_nonneg r
 have hp':= LFunction_norm_poly hp hs
 simp only [cast_mul] at hp'
 calc
   _ ≤ (16*((q:ℝ)+1))*(16*((r:ℝ)+1))*(16*((q:ℝ)*r+1)):= by
     simp only [norm_mul]
     gcongr
     · exact LFunction_norm_poly hχ hs
     · exact LFunction_norm_poly hψ hs
   _ ≤ _:= by nlinarith [mul_nonneg hq0 hr0]
lemma biquad_residue_lower_of_root {q r:ℕ} [NeZero q] [NeZero r]
   {χ:DCh q} {ψ:DCh r}
   (hχ:χ≠1) (hχ2:χ^2=1) (hψ:ψ≠1) (hψ2:ψ^2=1)
   (hp:productChar ψ χ≠1) {β ε:ℝ}
   (hβ:3/4≤β) (hβ1:β<1) (hβε:60*(1-β)≤ε)
   (hq:(12*(21*16^3*((r:ℝ)+1)^2))≤q+1) (hq1:(2:ℝ)≤q+1)
   (hz:ψ.LFunction β=0) :
   ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-ε)≤
     ‖ψ.LFunction 1‖*‖χ.LFunction 1‖*‖(productChar ψ χ).LFunction 1‖:= by
 let P:= fun s => ψ.LFunction s*χ.LFunction s*(productChar ψ χ).LFunction s
 have hd:Differentiable ℂ P :=
   ((differentiable_LFunction hψ).mul
     (differentiable_LFunction hχ)).mul
     (differentiable_LFunction hp)
 have hpow:((q:ℝ)+1)^2≤((q:ℝ)+1)^4 :=
   pow_le_pow_right₀ (by linarith) (by norm_num)
 have hb:∀ s ∈ closedBall (2:ℂ) (7/4:ℝ),
     ‖P s‖≤16^3*((r:ℝ)+1)^2*((q:ℝ)+1)^2:= fun s hs => biquad_norm_bound hψ hχ hp hs
 have hiψ:(ψ.LFunction 1).im=0:= by simpa using quad_LFunction_im hψ hψ2 (x:=1) zero_lt_one
 have hiχ:(χ.LFunction 1).im=0:= by simpa using quad_LFunction_im hχ hχ2 (x:=1) zero_lt_one
 have hip:((productChar ψ χ).LFunction 1).im=0:= by
   simpa using quad_LFunction_im hp (productChar_quad hψ2 hχ2) (x:=1) zero_lt_one
 have hreal:(P 1).im=0:= by simp [P,mul_im,hiψ,hiχ,hip]
 have hR:= zeta_product_residue_lower (P:=P) (a:=biquadCoeffs ψ χ)
   (A:=21*16^3*((r:ℝ)+1)^2) (B:=16^3*((r:ℝ)+1)^2*((q:ℝ)+1)^2)
   hd.differentiableOn (by positivity) hb (by positivity) hq1 hq
   (by nlinarith [mulLeft_le hpow (by positivity:(0:ℝ)≤21*16^3*((r:ℝ)+1)^2)])
   hβ hβ1 hβε (biquadCoeffs_nonneg hψ2 hχ2)
   (by simp only [(biquadCoeffs_multiplicative ψ χ).map_one,le_refl])
   (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
     (fun s hs => biquadCoeffs_summ ψ χ hs))
   (fun s hs => LSeries_biquad_eq ψ χ hs) (by simp [P,hz]) hreal
 have:= hR.trans (re_le_norm (P 1))
 simpa only [P,norm_mul] using this
lemma quad_siegel_eventual {ε:ℝ} (hε:0<ε) (hε1:ε≤1) :
   ∃ c Q₀:ℝ, 0<c ∧ ∀ (q:ℕ) [NeZero q] (χ:DCh q),
     χ.IsPrimitive → χ≠1 → χ^2=1 → Q₀≤(q:ℝ)+1 → c*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖:= by
 classical
 let β₀:ℝ:= 1-ε/240
 have hβ₀:99/100≤β₀:= by dsimp [β₀]; linarith
 have hβ₀1:β₀<1:= by dsimp [β₀]; linarith
 by_cases hex:∃ r:ℕ, ∃ ψ:DCh (r+1),
     ψ.IsPrimitive ∧ ψ≠1 ∧ ψ^2=1 ∧ ∃ β ∈ Set.Icc β₀ 1, ψ.LFunction β=0
 · obtain ⟨r,ψ,hψprim,hψ,hψ2,β,hβI,hzero⟩:= hex
   have hβ1:β<1:= lt_of_le_of_ne hβI.2 (by
     intro he
     apply LFunction_apply_one_ne_zero hψ
     simpa [he] using hzero)
   have hβ:99/100≤β:= hβ₀.trans hβI.1
   have hβε:60*(1-β)≤ε/2:= by dsimp [β₀] at hβI; linarith [hβI.1]
   obtain ⟨K,hK,hgrowth⟩:= LFunction_norm_small_power (by linarith:0<ε/4)
     (by linarith:ε/4≤1/2)
   let D:ℝ:= 3*((r:ℝ)+3)
   let U:ℝ:= ‖ψ.LFunction 1‖*K*D^(ε/2)
   have hD:0<D:= by dsimp [D]; positivity
   have hU:0<U:= by
     exact mul_pos (mul_pos (norm_pos_iff.mpr (LFunction_apply_one_ne_zero hψ)) hK)
       (rpow_pos_of_pos hD _)
   let c:ℝ:= (1-β)/(2*(2-β))/U
   have hc:0<c:= div_pos (div_pos (by linarith) (by linarith)) hU
   refine ⟨c,max (12*(21*16^3*(((r+1:ℕ):ℝ)+1)^2)) ((r:ℝ)+3),hc,?_⟩
   intro q _ χ hχprim hχ hχ2 hq
   have hq1:(2:ℝ)≤q+1:= by have:= (le_max_right _ _).trans hq; have:(0:ℝ)≤r:= cast_nonneg r; linarith
   have hqr:r+1≠q:= by
     have hr:= (le_max_right _ _).trans hq
     intro he
     rw [←he] at hr
     push_cast at hr
     linarith
   have hp:productChar ψ χ≠1 :=
     productChar_ne_one_of_levels_ne hψprim hχprim hχ2 hqr
   have hl:= biquad_residue_lower_of_root hχ hχ2 hψ hψ2 hp
     (by linarith) hβ1 hβε ((le_max_left _ _).trans hq) hq1 hzero
   have hb:= hgrowth ((r+1)*q) (productChar ψ χ) hp 1 (by simp; linarith)
   have hQ0:0<(q:ℝ)+1:= by positivity
   have he:2*(ε/4)=ε/2:= by ring
   rw [he] at hb
   have hbase:(((r+1)*q:ℕ):ℝ)+2≤((r:ℝ)+3)*((q:ℝ)+1):= by push_cast; nlinarith [cast_nonneg (α:=ℝ) q,cast_nonneg (α:=ℝ) r]
   have hb':‖(productChar ψ χ).LFunction 1‖≤K*D^(ε/2)*((q:ℝ)+1)^(ε/2):= by
     apply hb.trans
     simp only [norm_one]
     calc
       K*(((((r+1)*q:ℕ):ℝ)+2)*(1+2))^(ε/2) ≤ K*(D*((q:ℝ)+1))^(ε/2):= by
         apply mulLeft_le _ hK.le
         apply rpow_le_rpow (by positivity) _ (by linarith)
         dsimp [D]
         nlinarith
       _ = _:= by rw [mul_rpow hD.le hQ0.le]; ring
   have hupper:‖ψ.LFunction 1‖*‖χ.LFunction 1‖*‖(productChar ψ χ).LFunction 1‖≤
       U*((q:ℝ)+1)^(ε/2)*‖χ.LFunction 1‖:= by
     calc
       _ ≤ ‖ψ.LFunction 1‖*‖χ.LFunction 1‖*(K*D^(ε/2)*((q:ℝ)+1)^(ε/2)):= by gcongr
       _ = _:= by dsimp [U]; ring
   have hlow:= hl.trans hupper
   have hQp:0<((q:ℝ)+1)^(ε/2):= rpow_pos_of_pos hQ0 _
   have hexp:((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2)=((q:ℝ)+1)^(-(ε/2)):= by rw [←rpow_add hQ0]; congr 1; ring
   have hfinal:U*(c*((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2)) ≤
       U*(‖χ.LFunction 1‖*((q:ℝ)+1)^(ε/2)):= by
     calc
       U*(c*((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2)) =
           ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-(ε/2)):= by
         rw [mul_assoc c,hexp]
         dsimp [c]
         field_simp
       _ ≤ U*(‖χ.LFunction 1‖*((q:ℝ)+1)^(ε/2)):= by simpa only [mul_assoc,mul_left_comm,mul_comm] using hlow
   exact (mul_le_mul_iff_left₀ hQp).mp ((mul_le_mul_iff_right₀ hU).mp hfinal)
 · refine ⟨(1-β₀)/(2*(2-β₀)),4032,div_pos (by linarith) (by linarith),?_⟩
   intro q hq χ hχprim hχ hχ2 hqbig
   apply quad_residue_lower_of_no_root hχ hχ2 hβ₀ hβ₀1
     (by dsimp [β₀]; linarith) hqbig
   intro x hx hz
   apply hex
   cases q with
   | zero => exact (NeZero.ne 0 rfl).elim
   | succ q => exact ⟨q,χ,hχprim,hχ,hχ2,x,hx,hz⟩
lemma finite_positive_lower {ι:Type*} (S:Finset ι) (f:ι → ℝ)
   (hf:∀ i∈S,0<f i):∃ c:ℝ, 0<c ∧ ∀ i∈S,c≤f i:= by
 classical
 induction S using Finset.induction_on with
 | empty => exact ⟨1,zero_lt_one,by simp⟩
 | @insert a S ha ih =>
   obtain ⟨c,hc,hcb⟩:= ih (fun i hi => hf i (mem_insert_of_memF hi))
   refine ⟨min c (f a),lt_min hc (hf a (mem_insert_selfF _ _)),?_⟩
   intro i hi
   rcases mem_insertF.mp hi with rfl|hi
   · exact min_le_right _ _
   · exact (min_le_left _ _).trans (hcb i hi)
lemma LFunction_one_finite_lower (N:ℕ) :
   ∃ c:ℝ, 0<c ∧ ∀ (q:ℕ) [NeZero q] (χ:DCh q),
     q≤N → χ≠1 → c≤‖χ.LFunction 1‖:= by
 classical
 induction N with
 | zero => exact ⟨1,zero_lt_one,fun q _ χ hq _ => (NeZero.ne q (Nat.eq_zero_of_le_zero hq)).elim⟩
 | succ N ih =>
   obtain ⟨c,hc,hcb⟩:= ih
   obtain ⟨d,hd,hdb⟩:= finite_positive_lower
     ((univF:Finset (DCh (N+1))).filter (·≠1))
     (fun χ => ‖χ.LFunction 1‖) (fun χ hχ =>
       norm_pos_iff.mpr (LFunction_apply_one_ne_zero (mem_filter.mp hχ).2))
   refine ⟨min c d,lt_min hc hd,?_⟩
   intro q _ χ hq hχ
   rcases Nat.le_succ_iff_eq_or_le.mp hq with rfl|hq
   · exact (min_le_right _ _).trans (hdb χ (by simp [hχ]))
   · exact (min_le_left _ _).trans (hcb q χ hq hχ)
lemma quad_siegel {ε:ℝ} (hε:0<ε) (hε1:ε≤1) :
   ∃ c:ℝ, 0<c ∧ ∀ (q:ℕ) [NeZero q] (χ:DCh q),
     χ.IsPrimitive → χ≠1 → χ^2=1 → c*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖:= by
 obtain ⟨c,Q₀,hc,hcb⟩:= quad_siegel_eventual hε hε1
 obtain ⟨d,hd,hdb⟩:= LFunction_one_finite_lower ⌈Q₀⌉₊
 refine ⟨min c d,lt_min hc hd,?_⟩
 intro q _ χ hχp hχ hχ2
 by_cases hq:Q₀≤(q:ℝ)+1
 · exact (mulRight_le (min_le_left _ _) (rpow_nonneg (by positivity) _)).trans
     (hcb q χ hχp hχ hχ2 hq)
 · have hqn:q≤⌈Q₀⌉₊:= by
     have:= le_ceil Q₀
     have:(q:ℝ)≤(⌈Q₀⌉₊:ℝ):= by linarith
     exact_mod_cast this
   have hp:((q:ℝ)+1)^(-ε)≤1:= Real.rpow_le_one_of_one_le_of_nonpos (by have:= cast_nonneg (α:=ℝ) q; linarith) (by linarith)
   exact (mul_le_of_le_one_right (le_of_lt (lt_min hc hd)) hp).trans
     ((min_le_right _ _).trans (hdb q χ hqn hχ))
end PrimeGaps
end OAI
namespace OAI
namespace PrimeGaps
section
open Complex Filter Topology Set MeasureTheory Finset
lemma periodic_sum_norm_le_mul {f:ℕ → ℂ} {q:ℕ} {D:ℝ} (hq:0<q) (hD:0≤D)
   (hp:∀ n,f (q+n)=f n) (hz:∑ n∈range q,f n=0)
   (hb:∀ n,‖f n‖≤D) (N:ℕ):‖∑ n∈range N,f n‖≤q*D:= by
 induction N using Nat.strong_induction_on with
 | h N ih =>
   by_cases hN:N<q
   · calc
       _ ≤ ∑ n∈range N,‖f n‖:= norm_sum_le _ _
       _ ≤ ∑ _n∈range N,D:= sum_le_sum (fun n _ => hb n)
       _ = N*D:= by simp
       _ ≤ q*D:= mulRight_le (by exact_mod_cast hN.le) hD
   · have he:q+(N-q)=N:= Nat.add_sub_of_le (not_lt.mp hN)
     rw [←he,sum_range_add,hz,zero_add]
     simp_rw [hp]
     exact ih _ (Nat.sub_lt (lt_of_lt_of_le hq (not_lt.mp hN)) hq)
def charMean {q:ℕ} (χ:DCh q):ℂ :=
 (∑ n∈range q,χ (n:ZMod q))/(q:ℂ)
lemma charMean_norm_le {q:ℕ} [NeZero q] (χ:DCh q) :
   ‖charMean χ‖≤1:= by
 rw [charMean,norm_div,Complex.norm_natCast]
 apply (div_le_one (by exact_mod_cast NeZero.pos q:(0:ℝ)<q)).mpr
 calc
   _ ≤ ∑ n∈range q,‖χ (n:ZMod q)‖:= norm_sum_le _ _
   _ ≤ ∑ _n∈range q,(1:ℝ):= sum_le_sum (fun n _ => χ.norm_le_one _)
   _ = q:= by simp
lemma charMean_eq_zero {q:ℕ} [NeZero q] {χ:DCh q} (hχ:χ≠1) :
   charMean χ=0:= by simp [charMean,char_sum_range_zero hχ]
lemma discr_charMean_bound {q:ℕ} [NeZero q] (χ:DCh q)
   {t:ℝ} (ht:1≤t) :
   ‖discr (posCoeffs (fun n => χ (n:ZMod q))) (charMean χ) t‖≤2*q+3:= by
 let c:= charMean χ
 have hc:‖c‖≤1:= charMean_norm_le χ
 have hb (n:ℕ):‖χ (n:ZMod q)-c‖≤2:= (norm_sub_le _ _).trans (by linarith [χ.norm_le_one (n:ZMod q)])
 have hz:∑ n∈range q,(χ (n:ZMod q)-c)=0:= by
   rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
   dsimp [c,charMean]
   have hq:(q:ℂ)≠0:= by exact_mod_cast NeZero.ne q
   field_simp
   ring
 have hr:= periodic_sum_norm_le_mul (NeZero.pos q) (by norm_num:(0:ℝ)≤2)
   (f:=fun n => χ (n:ZMod q)-c) (by intro n; simp) hz hb (⌊t⌋₊+1)
 have he:∑ n∈range (⌊t⌋₊+1),(χ (n:ZMod q)-c) =
     χ (0:ZMod q)-c+ ∑ n∈Icc 1 ⌊t⌋₊,(χ (n:ZMod q)-c):= by
   rw [Nat.range_succ_eq_Icc_zero,←Finset.insert_Icc_add_one_left_eq_Icc (zero_leN ⌊t⌋₊)]
   simp
   ring
 have ht0:0≤t:= by linarith
 have hfloor:‖(⌊t⌋₊:ℂ)-(t:ℂ)‖≤1:= by
   rw [←ofReal_natCast,←ofReal_sub,norm_real,norm_eq_absR,
     abs_of_nonpos (sub_nonpos.mpr (floor_le ht0))]
   have:= lt_floor_add_one t
   linarith
 have heq:discr (posCoeffs (fun n => χ (n:ZMod q))) c t =
     (∑ n∈range (⌊t⌋₊+1),(χ (n:ZMod q)-c))-(χ 0-c)+c*((⌊t⌋₊:ℂ)-(t:ℂ)):= by
   rw [he]
   simp only [discr,sum_positiveCoeffs,sum_sub_distrib,sum_const,Nat.card_Icc,
     add_sub_cancelN,nsmul_eq_mul]
   ring
 rw [heq]
 calc
   _ ≤ ‖∑ n∈range (⌊t⌋₊+1),(χ (n:ZMod q)-c)‖+‖χ 0-c‖+‖c*((⌊t⌋₊:ℂ)-(t:ℂ))‖ :=
     (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
   _ ≤ (q:ℝ)*2+2+1:= by
     gcongr
     · simpa using hb 0
     · rw [norm_mul]; exact (mul_le_mul hc hfloor (norm_nonneg _) zero_le_one).trans_eq (by ring)
   _ = _:= by ring
lemma LFunction_regularSeries_charMean {q:ℕ} [NeZero q] (χ:DCh q)
   {s:ℂ} (hs:1<s.re) :
   χ.LFunction s = regSeries (posCoeffs (fun n => χ (n:ZMod q))) (charMean χ) s+
     charMean χ/(s-1):= by
 rw [regularSeries_eq_LSeries_sub (positiveCoeffs_norm_le (fun n => χ.norm_le_one _))
   (by positivity:(0:ℝ)≤2*q+3) (fun t ht => discr_charMean_bound χ ht.le) hs,
   sub_add_cancel,LSeries_positiveCoeffs,←χ.LFunction_eq_LSeries hs]
lemma LFunction_deriv_norm_small_power {ε:ℝ} (hε:0<ε) (hε1:ε≤1/2) :
   ∃ K:ℝ,0<K ∧ ∀ (q:ℕ) [NeZero q] (χ:DCh q),χ≠1 →
     ∀ s:ℂ,1-ε/2 ≤ s.re → ‖deriv χ.LFunction s‖≤K*((q+2)*(‖s‖+2))^(2*ε):= by
 obtain ⟨K,hK,h⟩:= regularSeries_deriv_norm_small_power hε hε1
 refine ⟨K,hK,?_⟩
 intro q _ χ hχ s hs
 have he:regSeries (posCoeffs (fun n => χ (n:ZMod q))) 0 =ᶠ[𝓝 s] χ.LFunction:= by
   filter_upwards [(continuous_re.tendsto s).eventually (lt_mem_nhds (by linarith:0<s.re))] with z hz
   exact regularSeries_char_eq hχ hz
 rw [←he.deriv_eq]
 have hb:= h _ 0 (q+1) (positiveCoeffs_zero _) (positiveCoeffs_norm_le (fun n => χ.norm_le_one _))
   (by simp) (by positivity) (fun t _ => discr_char_bound hχ t) s hs
 convert hb using 1
 congr 3
 ring
def charRegular {q:ℕ} (χ:DCh q):ℂ → ℂ :=
 regSeries (posCoeffs (fun n => χ (n:ZMod q))) (charMean χ)
lemma char_line_bounds {ε:ℝ} (hε:0<ε) (hε1:ε≤1/2) :
   ∃ K:ℝ,1≤K ∧ ∀ (q:ℕ) [NeZero q] (χ:DCh q) (t:ℝ),
     (∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
       ‖charRegular χ s‖≤K*((q+2)*(|t|+2))^(2*ε)) ∧
     (χ≠1 → ∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
       ‖deriv χ.LFunction s‖≤K*((q+2)*(|t|+2))^(2*ε)):= by
 obtain ⟨K₀,hK₀,h₀⟩:= regularSeries_norm_small_power hε hε1
 obtain ⟨K₁,hK₁,h₁⟩:= LFunction_deriv_norm_small_power hε hε1
 let K:= 1+K₀*8^(2*ε)+K₁*4^(2*ε)
 have hp₀:0≤K₀*8^(2*ε):= by positivity
 have hp₁:0≤K₁*4^(2*ε):= by positivity
 have hK:1≤K:= by dsimp [K]; linarith
 refine ⟨K,hK,?_⟩
 intro q _ χ t
 have hq:(0:ℝ)≤q:= cast_nonneg q
 have ht:0≤|t|:= abs_nonneg t
 have hp:0≤((q:ℝ)+2)*(|t|+2):= by positivity
 have he:0≤2*ε:= by positivity
 constructor
 · intro s hs hn
   have hb:= h₀ _ (charMean χ) (2*q+3) (positiveCoeffs_zero _)
     (positiveCoeffs_norm_le (fun n => χ.norm_le_one _)) (charMean_norm_le χ)
     (by positivity) (fun t ht => discr_charMean_bound χ ht) s (by linarith)
   change ‖charRegular χ s‖≤_ at hb
   have hb':(2*q+3+1)*(‖s‖+2)≤8*(((q:ℝ)+2)*(|t|+2)):= by
     nlinarith [mul_nonneg (show (0:ℝ)≤2*q+4 by positivity) (sub_nonneg.mpr hn)]
   calc
     _ ≤ K₀*((2*q+3+1)*(‖s‖+2))^(2*ε):= hb
     _ ≤ K₀*(8*(((q:ℝ)+2)*(|t|+2)))^(2*ε) :=
       mulLeft_le (rpow_le_rpow (by positivity) hb' he) hK₀.le
     _ = (K₀*8^(2*ε))*(((q:ℝ)+2)*(|t|+2))^(2*ε):= by rw [mul_rpow (by norm_num) hp]; ring
     _ ≤ _:= by gcongr; dsimp [K]; linarith
 · intro hχ s hs hn
   have hb:= h₁ q χ hχ s (by linarith)
   have hb':(q+2)*(‖s‖+2)≤4*(((q:ℝ)+2)*(|t|+2)):= by
     nlinarith [mul_nonneg (show (0:ℝ)≤q+2 by positivity) (sub_nonneg.mpr hn)]
   calc
     _ ≤ K₁*((q+2)*(‖s‖+2))^(2*ε):= hb
     _ ≤ K₁*(4*(((q:ℝ)+2)*(|t|+2)))^(2*ε) :=
       mulLeft_le (rpow_le_rpow (by positivity) hb' he) hK₁.le
     _ = (K₁*4^(2*ε))*(((q:ℝ)+2)*(|t|+2))^(2*ε):= by rw [mul_rpow (by norm_num) hp]; ring
     _ ≤ _:= by gcongr; dsimp [K]; linarith
lemma line_growth_lipschitz {f:ℂ → ℂ} {t D:ℝ} (hf:Differentiable ℂ f)
   (hb:∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) → ‖deriv f s‖≤D)
   {z w:ℂ} (hz:1 ≤ z.re) (hw:1 ≤ w.re)
   (hzn:‖z‖+2≤4*(|t|+2)) (hwn:‖w‖+2≤4*(|t|+2)) :
   ‖f z-f w‖≤D*‖z-w‖:= by
 let S:= {s:ℂ | 1 ≤ s.re} ∩ closedBall 0 (4*(|t|+2)-2)
 have hS:Convex ℝ S:= (convex_halfSpace_re_ge 1).inter (convex_closedBall 0 _)
 apply Convex.norm_image_sub_le_of_norm_deriv_le (s:=S) (fun z _ => hf z) ?_ hS
     ⟨hw,by simp [mem_closedBall,dist_zero_right]; linarith⟩
     ⟨hz,by simp [mem_closedBall,dist_zero_right]; linarith⟩
 intro s hs
 exact hb s hs.1 (by have:= hs.2; simp only [mem_closedBall,dist_zero_right] at this; linarith)
end
lemma three_four_one_lower {a D E:ℝ} (ha:0≤a) (hD:1≤D) (hE:1≤E)
   (h:∀ δ:ℝ,0<δ → δ≤1 → 1≤(2*D/δ)^3*(a+D*δ)^4*E) :
   1/(256*D^6*E)≤a:= by
 have hD0:0<D:= by linarith
 have hE0:0<E:= by linarith
 let δ:= 1/(256*D^7*E)
 have hδ:0<δ:= by dsimp [δ]; positivity
 have hδ1:δ≤1:= by
   have hp:(1:ℝ)≤D^7:= one_le_pow₀ hD
   have hp':(1:ℝ)≤D^7*E:= one_le_mul_of_one_le_of_one_le hp hE
   dsimp [δ]
   apply (div_le_one (by positivity)).mpr
   linarith
 have he:1/(256*D^6*E)=D*δ:= by dsimp [δ]; field_simp
 rw [he]
 by_contra! han
 have hb:a+D*δ≤2*D*δ:= by linarith
 have hh:= h δ hδ hδ1
 have hu:(2*D/δ)^3*(a+D*δ)^4*E≤(2*D/δ)^3*(2*D*δ)^4*E:= by gcongr
 have hv:(2*D/δ)^3*(2*D*δ)^4*E=1/2:= by dsimp [δ]; field_simp; norm_num
 rw [hv] at hu
 linarith
open Complex Filter Topology Finset
lemma sample_norm {δ t u:ℝ} (hδ:0≤δ) (hδ1:δ≤1) (hu:|u|≤2*|t|) :
   ‖(1:ℂ)+δ+I*u‖+2≤4*(|t|+2):= by
 have h:= Complex.norm_le_abs_re_add_abs_im ((1:ℂ)+δ+I*u)
 simp only [add_re,Complex.one_re,ofReal_re,mul_re,I_re,
   I_im,ofReal_im,mul_zero,zero_mul,sub_self,add_zero,add_im,
   Complex.one_im,mul_im,one_mul,zero_add] at h
 rw [abs_of_nonneg (by linarith:(0:ℝ)≤1+δ)] at h
 linarith [abs_nonneg t]
lemma LFunction_norm_le_regular_add_pole {q:ℕ} [NeZero q] (χ:DCh q)
   {s:ℂ} (hs:1<s.re) :
   ‖χ.LFunction s‖≤‖charRegular χ s‖+1/‖s-1‖:= by
 rw [LFunction_regularSeries_charMean χ hs]
 apply (norm_add_le _ _).trans
 dsimp [charRegular]
 apply add_le_add le_rfl
 rw [norm_div]
 exact divRight_le (charMean_norm_le χ) (norm_nonneg _)
lemma charRegular_eq_nonprincipal {q:ℕ} [NeZero q] {χ:DCh q}
   (hχ:χ≠1) {s:ℂ} (hs:0<s.re):charRegular χ s=χ.LFunction s:= by
 rw [charRegular,charMean_eq_zero hχ,regularSeries_char_eq hχ hs]
lemma nonprincipal_line_lower_aux {q:ℕ} [NeZero q] {χ:DCh q}
   (hχ:χ≠1) {t c K P:ℝ} (hc:0<c) (_hc1:c≤1) (hK:1≤K) (hP:1≤P)
   (hr:∀ ψ:DCh q,∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
     ‖charRegular ψ s‖≤K*P)
   (hd:∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) → ‖deriv χ.LFunction s‖≤K*P)
   (hsi:χ^2=1 → c/P≤‖χ.LFunction 1‖) :
   min (c/2) (1/(256*K^6*(K+K/c)))/P^8≤‖χ.LFunction (1+I*t)‖:= by
 have hK0:0<K:= by linarith
 have hP0:0<P:= by linarith
 have hhc:0<K+K/c:= by positivity
 have hKP:1≤K*P:= one_le_mul_of_one_le_of_one_le hK hP
 have hn0:‖(1:ℂ)+I*t‖+2≤4*(|t|+2):= by
   simpa using sample_norm (t:=t) (u:=t) (δ:=0) le_rfl zero_le_one (by linarith [abs_nonneg t])
 have hn1:‖(1:ℂ)‖+2≤4*(|t|+2):= by norm_num; linarith [abs_nonneg t]
 by_cases hsmall:χ^2=1 ∧ |t|≤c/(2*K*P^2)
 · have hdiff:= line_growth_lipschitz (differentiable_LFunction hχ) hd
     (z:=1) (w:=1+I*t) (by simp) (by simp) hn1 hn0
   have hnorm:‖(1:ℂ)-(1+I*t)‖=|t|:= by
     rw [show (1:ℂ)-(1+I*t)=-(I*t) by ring,norm_neg,norm_mul,Complex.norm_I,one_mul,
       norm_real,norm_eq_absR]
   rw [hnorm] at hdiff
   have hdiff':‖χ.LFunction 1-χ.LFunction (1+I*t)‖≤c/(2*P):= by
     calc
       _ ≤ K*P*|t|:= hdiff
       _ ≤ K*P*(c/(2*K*P^2)):= mulLeft_le hsmall.2 (by positivity)
       _ = _:= by field_simp
   have hval:c/(2*P)≤‖χ.LFunction (1+I*t)‖:= by
     have htri:= norm_add_le (χ.LFunction 1-χ.LFunction (1+I*t)) (χ.LFunction (1+I*t))
     rw [sub_add_cancel] at htri
     have he:c/P=2*(c/(2*P)):= by ring
     have hsi':= hsi hsmall.1
     rw [he] at hsi'
     linarith
   have hP8:P≤P^8:= by simpa using pow_le_pow_right₀ hP (show (1:ℕ)≤8 by norm_num)
   calc
     _ ≤ (c/2)/P^8:= divRight_le (min_le_left _ _) (by positivity)
     _ ≤ (c/2)/P:= divLeft_le (by positivity) hP0 hP8
     _ = c/(2*P):= by ring
     _ ≤ _:= hval
 · have hLo:1/(256*(K*P)^6*((K+K/c)*P^2))≤‖χ.LFunction (1+I*t)‖:= by
     apply three_four_one_lower (norm_nonneg _) hKP
       (one_le_mul_of_one_le_of_one_le (by linarith [div_pos hK0 hc]) (one_le_pow₀ hP))
     intro δ hδ hδ1
     have hrδ:((1:ℂ)+δ+I*t).re=1+δ:= by simp
     have hrδ2:((1:ℂ)+δ+2*I*t).re=1+δ:= by simp
     have hnδ:= sample_norm hδ.le hδ1 (t:=t) (u:=t) (by linarith [abs_nonneg t])
     have hnδ2:‖(1:ℂ)+δ+2*I*t‖+2≤4*(|t|+2):= by
       simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast; ring] using
         sample_norm hδ.le hδ1 (t:=t) (u:=2*t) (by rw [abs_mul]; norm_num)
     have hL0:‖LFunctionTrivChar q (1+δ)‖≤2*(K*P)/δ:= by
       have hn:‖(1:ℂ)+δ‖+2≤4*(|t|+2):= by simpa using sample_norm hδ.le hδ1 (t:=t) (u:=0) (by simp)
       have hreg:= hr (1:DCh q) (1+δ) (by simp; linarith) hn
       have hp:= LFunction_norm_le_regular_add_pole (1:DCh q)
         (s:=1+δ) (by simp; linarith)
       have hden:‖(1:ℂ)+δ-1‖=δ:= by simp [norm_real,norm_eq_absR,abs_of_pos hδ]
       rw [hden] at hp
       change ‖charL (1:DCh q) (1+δ)‖≤_
       apply (hp.trans (add_le_add hreg le_rfl)).trans
       apply (le_div_iff₀ hδ).mpr
       have hd:(K*P)*δ≤K*P:= mul_le_of_le_one_right (by positivity) hδ1
       field_simp
       nlinarith
     have hLχ:‖χ.LFunction (1+δ+I*t)‖≤‖χ.LFunction (1+I*t)‖+(K*P)*δ:= by
       have hl:= line_growth_lipschitz (differentiable_LFunction hχ) hd
         (z:=1+δ+I*t) (w:=1+I*t) (by simp; linarith) (by simp) hnδ hn0
       have hden:‖(1:ℂ)+δ+I*t-(1+I*t)‖=δ:= by
         rw [show (1:ℂ)+δ+I*t-(1+I*t)=(δ:ℂ) by ring,norm_real,norm_eq_absR,abs_of_pos hδ]
       rw [hden] at hl
       have ht:= norm_add_le (χ.LFunction (1+δ+I*t)-χ.LFunction (1+I*t)) (χ.LFunction (1+I*t))
       rw [sub_add_cancel] at ht
       linarith
     have hL2:‖(χ^2).LFunction (1+δ+2*I*t)‖≤(K+K/c)*P^2:= by
       by_cases hχ2:χ^2=1
       · have ht:c/(2*K*P^2)< |t|:= lt_of_not_ge (fun ht => hsmall ⟨hχ2,ht⟩)
         have ht0:0< |t|:= (by positivity:0<c/(2*K*P^2)).trans ht
         have hp:= LFunction_norm_le_regular_add_pole (χ^2) (s:=1+δ+2*I*t) (by rw [hrδ2]; linarith)
         have hn:2*|t|≤‖(1:ℂ)+δ+2*I*t-1‖:= by
           have h:= abs_im_le_norm ((1:ℂ)+δ+2*I*t-1)
           simpa [abs_mul] using h
         have hfrac:1/‖(1:ℂ)+δ+2*I*t-1‖≤K*P^2/c:= by
           apply (divLeft_le zero_le_one (by positivity:0<2*|t|) hn).trans
           apply (div_le_iff₀ (by positivity:0<2*|t|)).mpr
           have ht':= (div_lt_iff₀ (by positivity:0<2*K*P^2)).mp ht
           rw [div_mul_eq_mul_div]
           apply (le_div_iff₀ hc).mpr
           nlinarith
         have hreg:= hr (χ^2) (1+δ+2*I*t) (by rw [hrδ2]; linarith) hnδ2
         have hP2:P≤P^2:= by nlinarith
         have h:= hp.trans (add_le_add hreg hfrac)
         apply h.trans
         calc
           K*P+K*P^2/c ≤ K*P^2+K*P^2/c:= add_le_add (mulLeft_le hP2 hK0.le) le_rfl
           _ = _:= by ring
       · have hreg:= hr (χ^2) (1+δ+2*I*t) (by rw [hrδ2]; linarith) hnδ2
         rw [charRegular_eq_nonprincipal hχ2 (by rw [hrδ2]; linarith)] at hreg
         have hP2:P≤P^2:= by nlinarith
         exact hreg.trans (by nlinarith [mulLeft_le hP2 hK0.le,div_pos hK0 hc])
     have hprod:= χ.norm_LFunction_product_ge_one hδ t
     simp only [norm_mul,norm_pow] at hprod
     exact hprod.trans (by gcongr)
   calc
     _ ≤ (1/(256*K^6*(K+K/c)))/P^8:= divRight_le (min_le_right _ _) (by positivity)
     _ = 1/(256*(K*P)^6*((K+K/c)*P^2)):= by field_simp
     _ ≤ _:= hLo
lemma nonprincipal_line_lower {ε:ℝ} (hε:0<ε) (hε1:ε≤1) :
   ∃ c:ℝ,0<c ∧ ∀ (q:ℕ) [NeZero q] (χ:DCh q),
     χ.IsPrimitive → χ≠1 → ∀ t:ℝ,
       c*(((q:ℝ)+2)*(|t|+2))^(-ε)≤‖χ.LFunction (1+I*t)‖:= by
 obtain ⟨K,hK,hgrowth⟩:= char_line_bounds (by linarith:0<ε/16) (by linarith:ε/16≤1/2)
 obtain ⟨c₀,hc₀,hsiegel⟩:= quad_siegel (by linarith:0<ε/8) (by linarith:ε/8≤1)
 let c:= min c₀ 1
 have hc:0<c:= lt_min hc₀ zero_lt_one
 have hc1:c≤1:= min_le_right _ _
 let d:= min (c/2) (1/(256*K^6*(K+K/c)))
 have hK0:0<K:= by linarith
 have hd:0<d:= by dsimp [d]; positivity
 refine ⟨d,hd,?_⟩
 intro q _ χ hχp hχ t
 let X:ℝ:= ((q:ℝ)+2)*(|t|+2)
 let P:ℝ:= X^(ε/8)
 have hX:1≤X:= by dsimp [X]; nlinarith [cast_nonneg (α:=ℝ) q,abs_nonneg t]
 have hX0:0<X:= by linarith
 have hP:1≤P:= one_le_rpow hX (by positivity)
 have he:2*(ε/16)=ε/8:= by ring
 have hsi:χ^2=1 → c/P≤‖χ.LFunction 1‖:= by
   intro hχ2
   have hq:(q:ℝ)+1≤X:= by dsimp [X]; nlinarith [cast_nonneg (α:=ℝ) q,abs_nonneg t]
   calc
     c/P = c*X^(-(ε/8)):= by rw [rpow_neg hX0.le]; rfl
     _ ≤ c₀*((q:ℝ)+1)^(-(ε/8)):= by
       apply mul_le_mul (min_le_left _ _) (rpow_le_rpow_of_nonpos (by positivity) hq (by linarith))
         (rpow_nonneg hX0.le _) hc₀.le
     _ ≤ _:= hsiegel q χ hχp hχ hχ2
 have hh:= nonprincipal_line_lower_aux hχ hc hc1 hK hP
   (fun ψ s hs hn => by simpa only [he] using (hgrowth q ψ t).1 s hs hn)
   (fun s hs hn => by simpa only [he] using (hgrowth q χ t).2 hχ s hs hn) hsi
 have hP8:P^8=X^ε:= by
   dsimp [P]
   rw [←rpow_mul_natCast hX0.le]
   congr 1
   norm_num
 change d/P^8≤_ at hh
 rw [hP8] at hh
 change d*X^(-ε)≤_
 simpa only [rpow_neg hX0.le,div_eq_mul_inv] using hh
lemma char_interior_lower {q:ℕ} [NeZero q] (χ:DCh q)
   {t K P δ:ℝ} (hK:1≤K) (hP:1≤P) (hδ:0<δ) (hδ1:δ≤1)
   (hr:∀ ψ:DCh q,∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
     ‖charRegular ψ s‖≤K*P) :
   δ/(2*K*P)≤‖χ.LFunction (1+δ+I*t)‖:= by
 have hKP:1≤K*P:= one_le_mul_of_one_le_of_one_le hK hP
 have hKP0:0<K*P:= by linarith
 have hb (ψ:DCh q) (u:ℝ) (hu:|u|≤2*|t|) :
     ‖ψ.LFunction (1+δ+I*u)‖≤2*K*P/δ:= by
   have hp:= LFunction_norm_le_regular_add_pole ψ (s:=1+δ+I*u) (by simp; linarith)
   have hn:δ≤‖(1:ℂ)+δ+I*u-1‖:= by simpa using re_le_norm ((1:ℂ)+δ+I*u-1)
   have hreg:= hr ψ (1+δ+I*u) (by simp; linarith) (sample_norm hδ.le hδ1 hu)
   have hfrac:= divLeft_le zero_le_one hδ hn
   apply (hp.trans (add_le_add hreg hfrac)).trans
   apply (le_div_iff₀ hδ).mpr
   have hd:= mul_le_of_le_one_right hKP0.le hδ1
   have he:(K*P+1/δ)*δ=K*P*δ+1:= by field_simp
   rw [he]
   nlinarith
 have h0:‖LFunctionTrivChar q (1+δ)‖≤2*K*P/δ:= by simpa using hb (1:DCh q) 0 (by simp)
 have h2:‖(χ^2).LFunction (1+δ+2*I*t)‖≤2*K*P/δ:= by
   simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast; ring] using hb (χ^2) (2*t) (by rw [abs_mul]; norm_num)
 have hh:= χ.norm_LFunction_product_ge_one hδ t
 simp only [norm_mul,norm_pow] at hh
 have hu:1≤(2*K*P/δ)^3*‖χ.LFunction (1+δ+I*t)‖^4*(2*K*P/δ):= hh.trans (by gcongr)
 have hp:(1:ℝ)^4≤((2*K*P/δ)*‖χ.LFunction (1+δ+I*t)‖)^4:= by convert hu using 1 <;> ring
 have hv:= le_of_pow_le_pow_left₀ (by norm_num:(4:ℕ)≠0) (by positivity) hp
 apply (div_le_iff₀ (by positivity:0<2*K*P)).mpr
 have he:(2*K*P/δ)*‖χ.LFunction (1+δ+I*t)‖=(‖χ.LFunction (1+δ+I*t)‖*(2*K*P))/δ:= by ring
 rw [he] at hv
 simpa only [one_mul] using (le_div_iff₀ hδ).mp hv
lemma nonprincipal_strip_lower_aux {q:ℕ} [NeZero q] {χ:DCh q}
   (hχ:χ≠1) {t c K P δ:ℝ} (hc:0<c) (hK:1≤K) (hP:1≤P)
   (hδ:0≤δ) (hδ1:δ≤1)
   (hr:∀ ψ:DCh q,∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
     ‖charRegular ψ s‖≤K*P)
   (hd:∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) → ‖deriv χ.LFunction s‖≤K*P)
   (hl:c/P≤‖χ.LFunction (1+I*t)‖) :
   (c/(4*K^2))/P^3≤‖χ.LFunction (1+δ+I*t)‖:= by
 have hK0:0<K:= by linarith
 have hP0:0<P:= by linarith
 by_cases hnear:δ≤c/(2*K*P^2)
 · have hn0:‖(1:ℂ)+I*t‖+2≤4*(|t|+2):= by
     simpa using sample_norm (t:=t) (u:=t) (δ:=0) le_rfl zero_le_one (by linarith [abs_nonneg t])
   have hnδ:= sample_norm hδ hδ1 (t:=t) (u:=t) (by linarith [abs_nonneg t])
   have hdif:= line_growth_lipschitz (differentiable_LFunction hχ) hd
     (z:=1+I*t) (w:=1+δ+I*t) (by simp) (by simp; linarith) hn0 hnδ
   have hnorm:‖(1:ℂ)+I*t-(1+δ+I*t)‖=δ:= by
     rw [show (1:ℂ)+I*t-(1+δ+I*t)=-(δ:ℂ) by ring,norm_neg,norm_real,norm_eq_absR,abs_of_nonneg hδ]
   rw [hnorm] at hdif
   have hdb:‖χ.LFunction (1+I*t)-χ.LFunction (1+δ+I*t)‖≤c/(2*P):= by
     apply hdif.trans
     calc
       K*P*δ ≤ K*P*(c/(2*K*P^2)):= mulLeft_le hnear (by positivity)
       _ = _:= by field_simp
   have htri:= norm_add_le (χ.LFunction (1+I*t)-χ.LFunction (1+δ+I*t)) (χ.LFunction (1+δ+I*t))
   rw [sub_add_cancel] at htri
   have hva:c/(2*P)≤‖χ.LFunction (1+δ+I*t)‖:= by
     have he:c/P=2*(c/(2*P)):= by ring
     rw [he] at hl
     linarith
   apply le_trans ?_ hva
   rw [div_div]
   apply divLeft_le hc.le (by positivity)
   have hP3:P≤P^3:= by simpa using pow_le_pow_right₀ hP (show (1:ℕ)≤3 by norm_num)
   have hK2:1≤K^2:= one_le_pow₀ hK
   nlinarith [mulLeft_le hP3 (show (0:ℝ)≤4*K^2 by positivity)]
 · have hδ0:0<δ:= (by positivity:0<c/(2*K*P^2)).trans (lt_of_not_ge hnear)
   apply le_trans ?_ (char_interior_lower χ hK hP hδ0 hδ1 hr)
   calc
     (c/(4*K^2))/P^3 = (c/(2*K*P^2))/(2*K*P):= by field_simp; norm_num
     _ ≤ δ/(2*K*P):= divRight_le (le_of_not_ge hnear) (by positivity)
lemma nonprincipal_strip_lower {ε:ℝ} (hε:0<ε) (hε1:ε≤1) :
   ∃ c:ℝ,0<c ∧ ∀ (q:ℕ) [NeZero q] (χ:DCh q),
     χ.IsPrimitive → χ≠1 → ∀ σ t:ℝ, 1≤σ → σ≤2 →
       c*(((q:ℝ)+2)*(|t|+2))^(-ε)≤‖χ.LFunction (σ+I*t)‖:= by
 obtain ⟨K,hK,hg⟩:= char_line_bounds (by linarith:0<ε/6) (by linarith:ε/6≤1/2)
 obtain ⟨c,hc,hl⟩:= nonprincipal_line_lower (by linarith:0<ε/3) (by linarith:ε/3≤1)
 have hK0:0<K:= by linarith
 refine ⟨c/(4*K^2),by positivity,?_⟩
 intro q _ χ hχp hχ σ t hσ hσ2
 let X:ℝ:= ((q:ℝ)+2)*(|t|+2)
 let P:ℝ:= X^(ε/3)
 have hX:1≤X:= by dsimp [X]; nlinarith [cast_nonneg (α:=ℝ) q,abs_nonneg t]
 have hX0:0<X:= by linarith
 have hP:1≤P:= one_le_rpow hX (by positivity)
 have he:2*(ε/6)=ε/3:= by ring
 have hl':c/P≤‖χ.LFunction (1+I*t)‖:= by
   have hh:= hl q χ hχp hχ t
   change c*X^(-(ε/3))≤_ at hh
   change c/X^(ε/3)≤_
   simpa only [rpow_neg hX0.le,div_eq_mul_inv] using hh
 have hb:= nonprincipal_strip_lower_aux hχ hc hK hP (δ:=σ-1) (by linarith) (by linarith)
   (fun ψ s hs hn => by simpa only [he] using (hg q ψ t).1 s hs hn)
   (fun s hs hn => by simpa only [he] using (hg q χ t).2 hχ s hs hn) hl'
 have hP3:P^3=X^ε:= by dsimp [P]; rw [←rpow_mul_natCast hX0.le]; congr 1; norm_num
 rw [hP3] at hb
 have hs:(1:ℂ)+((σ-1:ℝ):ℂ)+I*t=(σ:ℂ)+I*t:= by push_cast; ring
 rw [hs] at hb
 change (c/(4*K^2))*X^(-ε)≤_
 simpa only [rpow_neg hX0.le,div_eq_mul_inv] using hb
end PrimeGaps
end OAI
namespace OAI
namespace PrimeGaps
open Complex Filter Topology
lemma zetaRegular_bounds {ε:ℝ} (hε:0 < ε) (hε1:ε ≤ 1/2) :
   ∃ K:ℝ, 1 ≤ K ∧ ∀ s:ℂ, 1-ε/2 ≤ s.re →
     ‖regZeta s‖ ≤ K*(‖s‖+2)^(2*ε) ∧
     ‖deriv regZeta s‖ ≤ K*(‖s‖+2)^(2*ε):= by
 obtain ⟨K₀,hK₀,h₀⟩:= regularSeries_norm_small_power hε hε1
 obtain ⟨K₁,hK₁,h₁⟩:= regularSeries_deriv_norm_small_power hε hε1
 let K:= 1+(K₀+K₁)*2^(2*ε)
 have hK:1 ≤ K:= by dsimp [K]; linarith [show 0 < (K₀+K₁)*2^(2*ε) by positivity]
 refine ⟨K,hK,?_⟩
 intro s hs
 have hb₀:= h₀ _ 1 1 (positiveCoeffs_zero _) (positiveCoeffs_norm_le (by simp))
   (by simp) zero_le_one (fun t ht => discr_const_bound ht) s (by linarith)
 have hb₁:= h₁ _ 1 1 (positiveCoeffs_zero _) (positiveCoeffs_norm_le (by simp))
   (by simp) zero_le_one (fun t ht => discr_const_bound ht) s hs
 change ‖regZeta s‖ ≤ _ at hb₀
 change ‖deriv regZeta s‖ ≤ _ at hb₁
 norm_num only [one_add_one_eq_two] at hb₀ hb₁
 rw [mul_rpow (by norm_num) (by positivity)] at hb₀ hb₁
 constructor
 · apply hb₀.trans
   have hc:K₀*2^(2*ε) ≤ K:= by dsimp [K]; nlinarith [rpow_pos_of_pos (by norm_num:(0:ℝ)<2) (2*ε)]
   calc
     _ = (K₀*2^(2*ε))*(‖s‖+2)^(2*ε):= by ring
     _ ≤ _:= mulRight_le hc (by positivity)
 · apply hb₁.trans
   have hc:K₁*2^(2*ε) ≤ K:= by dsimp [K]; nlinarith [rpow_pos_of_pos (by norm_num:(0:ℝ)<2) (2*ε)]
   calc
     _ = (K₁*2^(2*ε))*(‖s‖+2)^(2*ε):= by ring
     _ ≤ _:= mulRight_le hc (by positivity)
lemma zeta_deriv_eq_regular {s:ℂ} (hs:0 < s.re) (hs1:s≠1) :
   deriv riemannZeta s = deriv regZeta s-1/(s-1)^2:= by
 have he:riemannZeta =ᶠ[𝓝 s] fun z => regZeta z+1/(z-1):= by
   filter_upwards [(continuous_re.tendsto s).eventually (lt_mem_nhds hs),
     eventually_ne_nhds hs1] with z hz hz1
   rw [zetaRegular_eq hz hz1,sub_add_cancel]
 rw [he.deriv_eq]
 have hd:= (hasDerivAt_const s (1:ℂ)).div ((hasDerivAt_id s).sub_const 1) (sub_ne_zero.mpr hs1)
 have hh:= (zetaRegular_diffAt hs).hasDerivAt.add hd
 simpa only [Pi.add_def, Pi.div_def, id_eq, zero_mul, one_mul, zero_sub, neg_div, sub_eq_add_neg, zero_add] using hh.deriv
lemma horizontal_growth_lipschitz {f:ℂ → ℂ} {t D:ℝ}
   (hf:∀ s:ℂ, 1 ≤ s.re → s.im=t → DifferentiableAt ℂ f s)
   (hb:∀ s:ℂ, 1 ≤ s.re → s.im=t → ‖s‖+2 ≤ 4*(|t|+2) → ‖deriv f s‖ ≤ D)
   {z w:ℂ} (hz:1 ≤ z.re) (hw:1 ≤ w.re) (hzt:z.im=t) (hwt:w.im=t)
   (hzn:‖z‖+2 ≤ 4*(|t|+2)) (hwn:‖w‖+2 ≤ 4*(|t|+2)) :
   ‖f z-f w‖ ≤ D*‖z-w‖:= by
 let S:= ({s:ℂ | 1 ≤ s.re} ∩ {s:ℂ | s.im=t}) ∩ closedBall 0 (4*(|t|+2)-2)
 have hi:Convex ℝ {s:ℂ | s.im=t}:= convex_hyperplane (.mk add_im Complex.smul_im) t
 have hS:Convex ℝ S:= ((convex_halfSpace_re_ge 1).inter hi).inter (convex_closedBall 0 _)
 apply Convex.norm_image_sub_le_of_norm_deriv_le (s:=S) (fun z hz => hf z hz.1.1 hz.1.2) ?_ hS
   ⟨⟨hw,hwt⟩,by simp [mem_closedBall,dist_zero_right]; linarith⟩
   ⟨⟨hz,hzt⟩,by simp [mem_closedBall,dist_zero_right]; linarith⟩
 intro s hs
 exact hb s hs.1.1 hs.1.2 (by have:= hs.2; simp only [mem_closedBall,dist_zero_right] at this; linarith)
lemma zeta_high_line_bounds {ε:ℝ} (hε:0 < ε) (hε1:ε ≤ 1/2) :
   ∃ K:ℝ, 1 ≤ K ∧ ∀ t:ℝ, 1 ≤ |t| →
     (∀ ψ:DCh 1, ∀ s:ℂ, 1 ≤ s.re → ‖s‖+2 ≤ 4*(|t|+2) →
       ‖charRegular ψ s‖ ≤ K*(|t|+2)^(2*ε)) ∧
     (∀ s:ℂ, 1 ≤ s.re → s.im=t → ‖s‖+2 ≤ 4*(|t|+2) →
       ‖deriv riemannZeta s‖ ≤ K*(|t|+2)^(2*ε)):= by
 obtain ⟨K₀,hK₀,h₀⟩:= char_line_bounds hε hε1
 obtain ⟨K₁,hK₁,h₁⟩:= zetaRegular_bounds hε hε1
 let K:= K₀*3^(2*ε)+K₁*4^(2*ε)+1
 have hK₀':0 < K₀:= by linarith
 have hK₁':0 < K₁:= by linarith
 have hK:1 ≤ K:= by dsimp [K]; linarith [show 0 < K₀*3^(2*ε) by positivity, show 0 < K₁*4^(2*ε) by positivity]
 refine ⟨K,hK,?_⟩
 intro t ht
 have hP:1 ≤ (|t|+2)^(2*ε):= one_le_rpow (by linarith [abs_nonneg t]) (by positivity)
 constructor
 · intro ψ s hs hn
   have hb:= (h₀ 1 ψ t).1 s hs hn
   norm_num only [cast_one,show (1:ℝ)+2=3 by norm_num] at hb
   rw [mul_rpow (by norm_num) (by positivity)] at hb
   apply hb.trans
   have hc:K₀*3^(2*ε) ≤ K:= by dsimp [K]; linarith [show 0 < K₁*4^(2*ε) by positivity]
   convert mulRight_le hc (by positivity:0 ≤ (|t|+2)^(2*ε)) using 1
   ring
 · intro s hs him hn
   have hs1:s≠1:= by intro h; simp [h] at him; rw [←him] at ht; norm_num at ht
   have hd:= (h₁ s (by linarith)).2
   have hden:1 ≤ ‖s-1‖:= by
     have h:= abs_im_le_norm (s-1)
     simp only [Complex.sub_im,Complex.one_im,sub_zero,him] at h
     exact ht.trans h
   have hfrac:‖(1:ℂ)/(s-1)^2‖ ≤ 1:= by
     simp only [norm_div,norm_one,norm_pow]
     exact div_le_one_of_le₀ (one_le_pow₀ hden) (by positivity)
   rw [zeta_deriv_eq_regular (by linarith) hs1]
   apply (norm_sub_le _ _).trans
   have hnorm:= rpow_le_rpow (by positivity:0 ≤ ‖s‖+2) hn (by positivity:0 ≤ 2*ε)
   rw [mul_rpow (by norm_num) (by positivity)] at hnorm
   have hc:K₁*4^(2*ε)+1 ≤ K:= by dsimp [K]; linarith [show 0 < K₀*3^(2*ε) by positivity]
   calc
     _ ≤ K₁*(‖s‖+2)^(2*ε)+1:= add_le_add hd hfrac
     _ ≤ (K₁*4^(2*ε))*(|t|+2)^(2*ε)+(|t|+2)^(2*ε):= by nlinarith
     _ = (K₁*4^(2*ε)+1)*(|t|+2)^(2*ε):= by ring
     _ ≤ _:= mulRight_le hc (by positivity)
lemma zeta_high_line_lower_aux {t K P:ℝ} (ht:1 ≤ |t|) (hK:1 ≤ K) (hP:1 ≤ P)
   (hr:∀ ψ:DCh 1, ∀ s:ℂ, 1 ≤ s.re → ‖s‖+2 ≤ 4*(|t|+2) →
     ‖charRegular ψ s‖ ≤ K*P)
   (hd:∀ s:ℂ, 1 ≤ s.re → s.im=t → ‖s‖+2 ≤ 4*(|t|+2) → ‖deriv riemannZeta s‖ ≤ K*P) :
   (1/(512*K^7))/P^7 ≤ ‖riemannZeta (1+I*t)‖:= by
 have hK0:0 < K:= by linarith
 have hP0:0 < P:= by linarith
 have hKP:1 ≤ K*P:= one_le_mul_of_one_le_of_one_le hK hP
 have hh:1/(256*(K*P)^6*(2*K*P)) ≤ ‖riemannZeta (1+I*t)‖:= by
   apply three_four_one_lower (norm_nonneg _) hKP (by linarith)
   intro δ hδ hδ1
   have hn0:‖(1:ℂ)+I*t‖+2 ≤ 4*(|t|+2):= by
     simpa using sample_norm (t:=t) (u:=t) (δ:=0) le_rfl zero_le_one (by linarith [abs_nonneg t])
   have hnδ:= sample_norm hδ.le hδ1 (t:=t) (u:=t) (by linarith [abs_nonneg t])
   have hL0:‖LFunctionTrivChar 1 (1+δ)‖ ≤ 2*(K*P)/δ:= by
     have hn:‖(1:ℂ)+δ‖+2 ≤ 4*(|t|+2):= by simpa using sample_norm hδ.le hδ1 (t:=t) (u:=0) (by simp)
     have hreg:= hr 1 (1+δ) (by simp; linarith) hn
     have hp:= LFunction_norm_le_regular_add_pole (1:DCh 1)
       (s:=1+δ) (by simp; linarith)
     have hden:‖(1:ℂ)+δ-1‖=δ:= by simp [norm_real,norm_eq_absR,abs_of_pos hδ]
     rw [hden] at hp
     change ‖charL (1:DCh 1) (1+δ)‖ ≤ _
     apply (hp.trans (add_le_add hreg le_rfl)).trans
     apply (le_div_iff₀ hδ).mpr
     have hd:= mul_le_of_le_one_right (by positivity:0 ≤ K*P) hδ1
     field_simp
     nlinarith
   have hL1:‖riemannZeta (1+δ+I*t)‖ ≤ ‖riemannZeta (1+I*t)‖+(K*P)*δ:= by
     have hf (s:ℂ) (_hs:1 ≤ s.re) (him:s.im=t):DifferentiableAt ℂ riemannZeta s:= by
       apply differentiableAt_riemannZeta
       intro hs
       simp [hs] at him
       rw [←him] at ht
       norm_num at ht
     have hl:= horizontal_growth_lipschitz hf hd (z:=1+δ+I*t) (w:=1+I*t)
       (by simp; linarith) (by simp) (by simp) (by simp) hnδ hn0
     have hden:‖(1:ℂ)+δ+I*t-(1+I*t)‖=δ:= by rw [show (1:ℂ)+δ+I*t-(1+I*t)=(δ:ℂ) by ring,norm_real,norm_eq_absR,abs_of_pos hδ]
     rw [hden] at hl
     have hh:= norm_add_le (riemannZeta (1+δ+I*t)-riemannZeta (1+I*t)) (riemannZeta (1+I*t))
     rw [sub_add_cancel] at hh
     linarith
   have hL2:‖riemannZeta (1+δ+2*I*t)‖ ≤ 2*K*P:= by
     have hn:‖(1:ℂ)+δ+2*I*t‖+2 ≤ 4*(|t|+2):= by
       simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast; ring] using
         sample_norm hδ.le hδ1 (t:=t) (u:=2*t) (by rw [abs_mul]; norm_num)
     have hp:= LFunction_norm_le_regular_add_pole (1:DCh 1)
       (s:=1+δ+2*I*t) (by simp; linarith)
     rw [LFunction_modOne_eq] at hp
     have hreg:= hr 1 (1+δ+2*I*t) (by simp; linarith) hn
     have hden:1 ≤ ‖(1:ℂ)+δ+2*I*t-1‖:= by
       have hb:= abs_im_le_norm ((1:ℂ)+δ+2*I*t-1)
       simp [abs_mul] at hb
       linarith
     have hfrac:1/‖(1:ℂ)+δ+2*I*t-1‖ ≤ 1:= div_le_one_of_le₀ hden (norm_nonneg _)
     linarith
   have hprod:= (1:DCh 1).norm_LFunction_product_ge_one hδ t
   simp only [one_pow,LFunction_modOne_eq,norm_mul,norm_pow] at hprod
   have hL0':‖riemannZeta (1+δ)‖ ≤ 2*(K*P)/δ:= by simpa only [LFunctionTrivChar,LFunction_modOne_eq] using hL0
   exact hprod.trans (by gcongr)
 convert hh using 1
 field_simp
 ring
lemma zeta_high_line_lower {ε:ℝ} (hε:0 < ε) (hε1:ε ≤ 1) :
   ∃ c:ℝ, 0 < c ∧ ∀ t:ℝ, 1 ≤ |t| →
     c*(|t|+2)^(-ε) ≤ ‖riemannZeta (1+I*t)‖:= by
 obtain ⟨K,hK,hg⟩:= zeta_high_line_bounds (by linarith:0 < ε/14) (by linarith:ε/14 ≤ 1/2)
 have hK0:0 < K:= by linarith
 refine ⟨1/(512*K^7),by positivity,?_⟩
 intro t ht
 let P:ℝ:= (|t|+2)^(ε/7)
 have hP:1 ≤ P:= one_le_rpow (by linarith [abs_nonneg t]) (by positivity)
 have he:2*(ε/14)=ε/7:= by ring
 have hh:= zeta_high_line_lower_aux ht hK hP
   (fun ψ s hs hn => by simpa only [he] using (hg t ht).1 ψ s hs hn)
   (fun s hs him hn => by simpa only [he] using (hg t ht).2 s hs him hn)
 have hP7:P^7=(|t|+2)^ε:= by
   dsimp [P]
   rw [←rpow_mul_natCast (by positivity:0 ≤ |t|+2)]
   congr 1
   norm_num
 rw [hP7] at hh
 simpa only [rpow_neg (by positivity:0 ≤ |t|+2),div_eq_mul_inv] using hh
lemma zeta_high_strip_lower_aux {t c K P δ:ℝ} (ht:1 ≤ |t|) (hc:0<c) (hK:1≤K) (hP:1≤P)
   (hδ:0≤δ) (hδ1:δ≤1)
   (hr:∀ ψ:DCh 1,∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
     ‖charRegular ψ s‖≤K*P)
   (hd:∀ s:ℂ,1 ≤ s.re → s.im=t → ‖s‖+2≤4*(|t|+2) → ‖deriv riemannZeta s‖≤K*P)
   (hl:c/P≤‖riemannZeta (1+I*t)‖) :
   (c/(4*K^2))/P^3≤‖riemannZeta (1+δ+I*t)‖:= by
 have hK0:0<K:= by linarith
 have hP0:0<P:= by linarith
 by_cases hnear:δ≤c/(2*K*P^2)
 · have hn0:‖(1:ℂ)+I*t‖+2≤4*(|t|+2):= by
     simpa using sample_norm (t:=t) (u:=t) (δ:=0) le_rfl zero_le_one (by linarith [abs_nonneg t])
   have hnδ:= sample_norm hδ hδ1 (t:=t) (u:=t) (by linarith [abs_nonneg t])
   have hf (s:ℂ) (_hs:1 ≤ s.re) (him:s.im=t):DifferentiableAt ℂ riemannZeta s:= by
     apply differentiableAt_riemannZeta
     intro hs
     simp [hs] at him
     rw [←him] at ht
     norm_num at ht
   have hdif:= horizontal_growth_lipschitz hf hd
     (z:=1+I*t) (w:=1+δ+I*t) (by simp) (by simp; linarith) (by simp) (by simp) hn0 hnδ
   have hnorm:‖(1:ℂ)+I*t-(1+δ+I*t)‖=δ:= by
     rw [show (1:ℂ)+I*t-(1+δ+I*t)=-(δ:ℂ) by ring,norm_neg,norm_real,norm_eq_absR,abs_of_nonneg hδ]
   rw [hnorm] at hdif
   have hdb:‖riemannZeta (1+I*t)-riemannZeta (1+δ+I*t)‖≤c/(2*P):= by
     apply hdif.trans
     calc
       K*P*δ ≤ K*P*(c/(2*K*P^2)):= mulLeft_le hnear (by positivity)
       _ = _:= by field_simp
   have htri:= norm_add_le (riemannZeta (1+I*t)-riemannZeta (1+δ+I*t)) (riemannZeta (1+δ+I*t))
   rw [sub_add_cancel] at htri
   have hva:c/(2*P)≤‖riemannZeta (1+δ+I*t)‖:= by
     have he:c/P=2*(c/(2*P)):= by ring
     rw [he] at hl
     linarith
   apply le_trans ?_ hva
   rw [div_div]
   apply divLeft_le hc.le (by positivity)
   have hP3:P≤P^3:= by simpa using pow_le_pow_right₀ hP (show (1:ℕ)≤3 by norm_num)
   have hK2:1≤K^2:= one_le_pow₀ hK
   nlinarith [mulLeft_le hP3 (show (0:ℝ)≤4*K^2 by positivity)]
 · have hδ0:0<δ:= (by positivity:0<c/(2*K*P^2)).trans (lt_of_not_ge hnear)
   have hInt:= char_interior_lower (1:DCh 1) hK hP hδ0 hδ1 hr
   rw [LFunction_modOne_eq] at hInt
   apply le_trans ?_ hInt
   calc
     (c/(4*K^2))/P^3 = (c/(2*K*P^2))/(2*K*P):= by field_simp; norm_num
     _ ≤ δ/(2*K*P):= divRight_le (le_of_not_ge hnear) (by positivity)
lemma zeta_high_strip_lower {ε:ℝ} (hε:0<ε) (hε1:ε≤1) :
   ∃ c:ℝ,0<c ∧ ∀ σ t:ℝ, 1≤σ → σ≤2 → 1 ≤ |t| →
       c*(|t|+2)^(-ε)≤‖riemannZeta (σ+I*t)‖:= by
 obtain ⟨K,hK,hg⟩:= zeta_high_line_bounds (by linarith:0<ε/6) (by linarith:ε/6≤1/2)
 obtain ⟨c,hc,hl⟩:= zeta_high_line_lower (by linarith:0<ε/3) (by linarith:ε/3≤1)
 have hK0:0<K:= by linarith
 refine ⟨c/(4*K^2),by positivity,?_⟩
 intro σ t hσ hσ2 ht
 let X:ℝ:= (|t|+2)
 let P:ℝ:= X^(ε/3)
 have hX:1≤X:= by dsimp [X]; linarith [abs_nonneg t]
 have hX0:0<X:= by linarith
 have hP:1≤P:= one_le_rpow hX (by positivity)
 have he:2*(ε/6)=ε/3:= by ring
 have hl':c/P≤‖riemannZeta (1+I*t)‖:= by
   have hh:= hl t ht
   change c*X^(-(ε/3))≤_ at hh
   change c/X^(ε/3)≤_
   simpa only [rpow_neg hX0.le,div_eq_mul_inv] using hh
 have hb:= zeta_high_strip_lower_aux ht hc hK hP (δ:=σ-1) (by linarith) (by linarith)
   (fun ψ s hs hn => by simpa only [he] using (hg t ht).1 ψ s hs hn)
   (fun s hs him hn => by simpa only [he] using (hg t ht).2 s hs him hn) hl'
 have hP3:P^3=X^ε:= by dsimp [P]; rw [←rpow_mul_natCast hX0.le]; congr 1; norm_num
 rw [hP3] at hb
 have hs:(1:ℂ)+((σ-1:ℝ):ℂ)+I*t=(σ:ℂ)+I*t:= by push_cast; ring
 rw [hs] at hb
 change (c/(4*K^2))*X^(-ε)≤_
 simpa only [rpow_neg hX0.le,div_eq_mul_inv] using hb
lemma principal_deriv_eq_regular {s:ℂ} (hs:0 < s.re) :
   deriv (regL (1:DCh 1)) s = regZeta s+(s-1)*deriv regZeta s:= by
 have he:regL (1:DCh 1) =ᶠ[𝓝 s] (fun z => (z-1)*regZeta z+1):= by
   filter_upwards [(continuous_re.tendsto s).eventually (lt_mem_nhds hs)] with z hz
   simpa only [regL,ite_true] using poleRemovedZeta_eq hz
 have hh:= (((hasDerivAt_id s).sub_const 1).mul (zetaRegular_diffAt hs).hasDerivAt).add_const 1
 rw [he.deriv_eq]
 simpa only [id_eq,one_mul,Pi.mul_apply] using hh.deriv
lemma principal_deriv_growth {ε:ℝ} (hε:0 < ε) (hε1:ε ≤ 1) :
   ∃ K:ℝ, 0 < K ∧ ∀ s:ℂ, 1-ε/4 ≤ s.re →
     ‖deriv (regL (1:DCh 1)) s‖ ≤ K*(‖s‖+2)*(‖s‖+2)^ε:= by
 obtain ⟨K,hK,hb⟩:= zetaRegular_bounds (by linarith:0 < ε/2) (by linarith:ε/2 ≤ 1/2)
 have hK0:0 < K:= by linarith
 refine ⟨K,hK0,?_⟩
 intro s hs
 obtain ⟨hl,hd⟩:= hb s (by linarith)
 rw [show 2*(ε/2)=ε by ring] at hl hd
 rw [principal_deriv_eq_regular (by linarith)]
 have hn:‖s-1‖ ≤ ‖s‖+1:= by simpa using norm_sub_le s 1
 calc
   _ ≤ ‖regZeta s‖+‖s-1‖*‖deriv regZeta s‖:= by
     apply (norm_add_le _ _).trans_eq
     rw [norm_mul]
   _ ≤ K*(‖s‖+2)^ε+(‖s‖+1)*(K*(‖s‖+2)^ε):= by gcongr
   _ = _:= by ring
lemma principal_strip_lower {ε:ℝ} (hε:0 < ε) (hε1:ε ≤ 1) :
   ∃ c:ℝ, 0 < c ∧ ∀ σ t:ℝ, 1 ≤ σ → σ ≤ 2 →
     c*(|t|+2)/((|t|+2)^ε) ≤ ‖regL (1:DCh 1) (σ+I*t)‖:= by
 obtain ⟨c₀,hc₀,hl⟩:= zeta_high_strip_lower hε hε1
 let F:= regL (1:DCh 1)
 let S:Set ℂ:= (fun p:ℝ×ℝ => (p.1:ℂ)+I*p.2) '' (Set.Icc 1 2 ×ˢ Set.Icc (-1) 1)
 have hS:IsCompact S:= (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
 have hmem (z:ℂ):z∈S ↔ 1 ≤ z.re ∧ z.re ≤ 2 ∧ |z.im| ≤ 1:= by
   constructor
   · rintro ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
     simpa [abs_le,and_assoc] using And.intro hu hv
   · rintro ⟨h₁,h₂,h₃⟩
     refine ⟨(z.re,z.im),⟨⟨h₁,h₂⟩,abs_le.mp h₃⟩,?_⟩
     simpa only [mul_comm] using Complex.re_add_im z
 have hc:ContinuousOn (fun z => (F z)⁻¹) S:= by
   intro z hz
   exact (((poleRemovedL_diff 1).continuous.continuousAt).inv₀
     (poleRemovedL_ne_zero 1 ((hmem z).mp hz).1)).continuousWithinAt
 obtain ⟨M,hM⟩:= hS.exists_bound_of_continuousOn hc
 let D:= max M 1
 have hD:0 < D:= lt_of_lt_of_le zero_lt_one (le_max_right _ _)
 let c:= min (c₀/3) (1/(3*D))
 have hc:0 < c:= by dsimp [c]; positivity
 refine ⟨c,hc,?_⟩
 intro σ t hσ hσ2
 let z:ℂ:= (σ:ℂ)+I*t
 have hz:1 ≤ z.re:= by simpa [z] using hσ
 have hT:1 ≤ |t|+2:= by linarith [abs_nonneg t]
 have hP:1 ≤ (|t|+2)^ε:= one_le_rpow hT hε.le
 by_cases ht:1 ≤ |t|
 · have hz1:z≠1:= by intro hh; have hi:= congrArg Complex.im hh; simp [z] at hi; simp [hi] at ht; norm_num at ht
   have he:F z=(z-1)*riemannZeta z:= by
     simp only [F,regL,ite_true,LFunctionTrivChar₁,update_of_ne hz1,
       LFunctionTrivChar,LFunction_modOne_eq]
   have hnorm:(|t|+2)/3 ≤ ‖z-1‖:= by
     have hi:= abs_im_le_norm (z-1)
     simp [z] at hi
     linarith
   have hlow:= hl σ t hσ hσ2 ht
   rw [rpow_neg (by positivity:0 ≤ |t|+2),←div_eq_mul_inv] at hlow
   change c*(|t|+2)/( |t|+2)^ε ≤ ‖F z‖
   rw [he,norm_mul]
   calc
     _ ≤ (c₀/3)*(|t|+2)/(|t|+2)^ε:= divRight_le
       (mulRight_le (min_le_left _ _) (by positivity)) (by positivity)
     _ = ((|t|+2)/3)*(c₀/(|t|+2)^ε):= by ring
     _ ≤ _:= mul_le_mul hnorm hlow (by positivity) (norm_nonneg _)
 · have ht1:|t| ≤ 1:= le_of_not_ge ht
   have hzS:z∈S:= (hmem z).mpr ⟨hz,by simpa [z] using hσ2,by simpa [z] using ht1⟩
   have hb:= (hM z hzS).trans (le_max_left M 1)
   have hn:0 < ‖F z‖:= norm_pos_iff.mpr (poleRemovedL_ne_zero 1 hz)
   rw [norm_inv,inv_eq_one_div] at hb
   have hlow:1/D ≤ ‖F z‖:= by
     apply (div_le_iff₀ hD).mpr
     have hh:= (div_le_iff₀ hn).mp hb
     nlinarith
   change c*(|t|+2)/(|t|+2)^ε ≤ ‖F z‖
   apply le_trans ?_ hlow
   calc
     _ ≤ c*(|t|+2):= div_le_self (by positivity) hP
     _ ≤ (1/(3*D))*3:= mul_le_mul (min_le_right _ _) (by linarith) (by positivity) (by positivity)
     _ = 1/D:= by ring
end PrimeGaps
end OAI
namespace OAI
namespace PrimeGaps
open Complex Filter Topology
def logRiesz (f:ℂ → ℂ) (s:ℂ):ℂ:= (-deriv f s/f s)/(s*(s+1))
lemma near_line_denominator {z w:ℂ} {r:ℝ} (hz:1 ≤  z.re) (hr:r ≤ 1/4)
   (hw:w∈closedBall z r) :
   w≠0 ∧ w+1≠0 ∧ (|z.im|+2)^2 ≤ 16*‖w‖*‖w+1‖:= by
 have hd:‖w-z‖ ≤ r:= by simpa only [mem_closedBall,dist_eq_norm] using hw
 have hre:= re_le_norm (z-w)
 rw [sub_re,norm_sub_rev] at hre
 have hwre:3/4 ≤ w.re:= by linarith
 have hw0:w≠0:= by intro h; simp [h] at hwre; norm_num at hwre
 have hw1:w+1≠0:= by
   intro h
   have:= congrArg Complex.re h
   simp at this
   linarith
 have hna:3/4 ≤ ‖w‖:= hwre.trans (re_le_norm w)
 have hnb:3/4 ≤ ‖w+1‖:= by
   have h:= re_le_norm (w+1)
   simp only [add_re,Complex.one_re] at h
   linarith
 have ha:|z.im| ≤ ‖w‖+r:= by
   have ht:= norm_add_le (z-w) w
   rw [sub_add_cancel,norm_sub_rev] at ht
   linarith [abs_im_le_norm z]
 have hb:|z.im| ≤ ‖w+1‖+r:= by
   have ht:= norm_add_le (z-w) (w+1)
   rw [show z-w+(w+1)=z+1 by ring,norm_sub_rev] at ht
   have hi:= abs_im_le_norm (z+1)
   simp only [add_im,Complex.one_im,add_zero] at hi
   linarith
 have ha':|z.im|+2 ≤ 4*‖w‖:= by linarith
 have hb':|z.im|+2 ≤ 4*‖w+1‖:= by linarith
 refine ⟨hw0,hw1,?_⟩
 have hp:= mul_le_mul ha' hb' (by positivity:0 ≤ |z.im|+2) (by positivity:0 ≤ 4*‖w‖)
 nlinarith
lemma logRiesz_local {f:ℂ → ℂ} {z:ℂ} {r m M:ℝ}
   (hr:0 < r) (hr1:r ≤ 1/4) (hm:0 < m) (hM:0 ≤ M) (hz:1 ≤  z.re)
   (hf:∀ w∈closedBall z r,AnalyticAt ℂ f w)
   (hb:∀ w∈closedBall z r,‖deriv f w‖ ≤ M)
   (hl:m ≤ ‖f z‖) (hMr:M*r ≤ m/2) :
   (∀ w∈closedBall z r,f w≠0) ∧
     DiffContOnCl ℂ (logRiesz f) (ball z r) ∧
     ∀ w∈closedBall z r,‖logRiesz f w‖ ≤ (32*M/m)/(|z.im|+2)^2:= by
 have hmem:z∈closedBall z r:= Metric.mem_closedBall_self hr.le
 have hlo (w:ℂ) (hw:w∈closedBall z r):m/2 ≤ ‖f w‖:= by
   have hd:= Convex.norm_image_sub_le_of_norm_deriv_le
     (fun w hw => (hf w hw).differentiableAt) hb (convex_closedBall z r) hw hmem
   have hdist:‖z-w‖ ≤ r:= by simpa only [mem_closedBall,dist_eq_norm,norm_sub_rev] using hw
   have hd':= hd.trans (mulLeft_le hdist hM)
   have ht:= norm_add_le (f z-f w) (f w)
   rw [sub_add_cancel] at ht
   linarith
 have hne (w:ℂ) (hw:w∈closedBall z r):f w≠0:= by exact norm_pos_iff.mp ((by positivity:0 < m/2).trans_le (hlo w hw))
 refine ⟨hne,?_,?_⟩
 · apply DifferentiableOn.diffContOnCl
   rw [closure_ball _ hr.ne']
   intro w hw
   obtain ⟨hw0,hw1,_⟩:= near_line_denominator hz hr1 hw
   exact (((hf w hw).deriv.neg.div (hf w hw) (hne w hw)).div
     (analyticAt_id.mul (analyticAt_id.add analyticAt_const)) (mul_ne_zero hw0 hw1)).differentiableWithinAt
 · intro w hw
   obtain ⟨hw0,hw1,hden⟩:= near_line_denominator hz hr1 hw
   have hnorm:0 < ‖w‖*‖w+1‖:= mul_pos (norm_pos_iff.mpr hw0) (norm_pos_iff.mpr hw1)
   have hb₀:‖deriv f w‖/‖f w‖ ≤ 2*M/m:= by
     apply (div_le_div₀ hM (hb w hw) (by positivity:0 < m/2) (hlo w hw)).trans_eq
     ring
   have hb₁:1/(‖w‖*‖w+1‖) ≤ 16/(|z.im|+2)^2:= by
     apply (div_le_div_iff₀ hnorm (by positivity)).mpr
     nlinarith
   simp only [logRiesz,norm_div,norm_neg,norm_mul]
   calc
     _ = (‖deriv f w‖/‖f w‖)*(1/(‖w‖*‖w+1‖)):= by ring
     _  ≤  (2*M/m)*(16/(|z.im|+2)^2):= mul_le_mul hb₀ hb₁ (by positivity) (by positivity)
     _ = _:= by ring
lemma logRiesz_iteratedDeriv_bound {f:ℂ → ℂ} {z:ℂ} {r m M:ℝ}
   (n:ℕ) (hr:0 < r) (hr1:r ≤ 1/4) (hm:0 < m) (hM:0 ≤ M) (hz:1 ≤  z.re)
   (hf:∀ w∈closedBall z r,AnalyticAt ℂ f w)
   (hb:∀ w∈closedBall z r,‖deriv f w‖ ≤ M)
   (hl:m ≤ ‖f z‖) (hMr:M*r ≤ m/2) :
   ‖iteratedDeriv n (logRiesz f) z‖ ≤ (n.factorial:ℝ)*((32*M/m)/(|z.im|+2)^2)/r^n:= by
 have hh:= logRiesz_local hr hr1 hm hM hz hf hb hl hMr
 exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hh.2.1
   (fun w hw => hh.2.2 w (Metric.sphere_subset_closedBall hw))
lemma logRiesz_power_bound {f:ℂ → ℂ} {z:ℂ} {P W c K d:ℝ} (n:ℕ)
   (hP:1 ≤ P) (hW:0 < W) (hc:0 < c) (hK:0 < K) (hd:0 < d)
   (hd1:d ≤ 1/4) (hKd:K*d ≤ c/2) (hz:1 ≤ z.re)
   (hf:∀ w∈closedBall z (d/P^2), AnalyticAt ℂ f w)
   (hb:∀ w∈closedBall z (d/P^2), ‖deriv f w‖ ≤ K*W*P)
   (hl:c*W/P ≤ ‖f z‖) :
   ‖iteratedDeriv n (logRiesz f) z‖ ≤
     ((n.factorial:ℝ)*(32*K/c)/d^n)*P^(2*n+2)/(|z.im|+2)^2:= by
 have hP0:0 < P:= by linarith
 have hr1:d/P^2 ≤ 1/4:= by
   apply (div_le_self hd.le (one_le_pow₀ hP)).trans hd1
 have hMr:(K*W*P)*(d/P^2) ≤ (c*W/P)/2:= by
   calc
     _ = (K*d)*W/P:= by field_simp
     _ ≤ (c/2)*W/P:= divRight_le (mulRight_le hKd hW.le) hP0.le
     _ = _:= by ring
 have hh:= logRiesz_iteratedDeriv_bound n (by positivity:0 < d/P^2) hr1
   (by positivity:0 < c*W/P) (by positivity:0 ≤ K*W*P) hz hf hb hl hMr
 apply hh.trans_eq
 rw [div_pow,pow_add,pow_mul]
 field_simp
lemma near_strip_geometry {σ t d P η:ℝ} (hσ:1 ≤ σ) (hσ2:σ ≤ 2)
   (hP:1 ≤ P) (hd:0 ≤ d) (hd1:d ≤ 1/4) (hdη:d ≤ η/4)
   {w:ℂ} (hw:w∈closedBall ((σ:ℂ)+I*t) (d/P^2)) :
   1-η/4 ≤ w.re ∧ ‖w‖+2 ≤ 3*(|t|+2):= by
 have hr:d/P^2 ≤ d:= div_le_self hd (one_le_pow₀ hP)
 have hdist:‖w-((σ:ℂ)+I*t)‖ ≤ d/P^2:= by simpa only [mem_closedBall,dist_eq_norm] using hw
 have hre:= re_le_norm (((σ:ℂ)+I*t)-w)
 simp only [sub_re,add_re,ofReal_re,mul_re,
   I_re,I_im,ofReal_im,mul_zero,zero_mul,sub_self,add_zero,norm_sub_rev] at hre
 have hnorm:= norm_add_le (w-((σ:ℂ)+I*t)) ((σ:ℂ)+I*t)
 rw [sub_add_cancel] at hnorm
 have hnz:= Complex.norm_le_abs_re_add_abs_im ((σ:ℂ)+I*t)
 simp only [add_re,add_im,ofReal_re,ofReal_im,
   mul_re,mul_im,I_re,I_im,zero_mul,mul_zero,
   one_mul,sub_self,zero_add,add_zero,abs_of_nonneg (by linarith:0 ≤ σ)] at hnz
 constructor <;> linarith [abs_nonneg t]
lemma nonprincipal_logRiesz_bound (n:ℕ) :
   ∃ D:ℝ, 0 < D ∧ ∀ (q:ℕ) [NeZero q] (χ:DCh q),
     χ.IsPrimitive → χ≠1 → ∀ σ t:ℝ, 1 ≤ σ → σ ≤ 2 →
       ‖iteratedDeriv n (logRiesz χ.LFunction) (σ+I*t)‖ ≤
         D*((q:ℝ)+2)^(1/2:ℝ)*(|t|+2)^(-(3/2:ℝ)):= by
 let ε:ℝ:= 1/(4*(n+1:ℕ))
 have hε:0 < ε:= by dsimp [ε]; positivity
 have hε1:ε ≤ 1:= by
   dsimp [ε]
   apply (div_le_one (by positivity:0 < 4*((n+1:ℕ):ℝ))).mpr
   have hn:(1:ℝ) ≤ (n+1:ℕ):= by exact_mod_cast (Nat.succ_pos n)
   linarith
 obtain ⟨c,hc,hl⟩:= nonprincipal_strip_lower hε hε1
 obtain ⟨K₀,hK₀,hb⟩:= LFunction_deriv_norm_small_power (by linarith:0 < ε/2) (by linarith:ε/2 ≤ 1/2)
 let K:= K₀*3^ε
 have hK:0 < K:= by dsimp [K]; positivity
 let d:= min (min (1/4) (ε/4)) (c/(2*K))
 have hd:0 < d:= by dsimp [d]; positivity
 have hd1:d ≤ 1/4:= (min_le_left _ _).trans (min_le_left _ _)
 have hdε:d ≤ ε/4:= (min_le_left _ _).trans (min_le_right _ _)
 have hKd:K*d ≤ c/2:= by
   have h:= min_le_right (min (1/4) (ε/4)) (c/(2*K))
   change d ≤ c/(2*K) at h
   have hh:= mulLeft_le h hK.le
   have he:K*(c/(2*K))=c/2:= by field_simp
   rwa [he] at hh
 let D:= (n.factorial:ℝ)*(32*K/c)/d^n
 have hD:0 < D:= by dsimp [D]; positivity
 refine ⟨D,hD,?_⟩
 intro q _ χ hχp hχ σ t hσ hσ2
 let X:ℝ:= ((q:ℝ)+2)*(|t|+2)
 let P:ℝ:= X^ε
 have hX:1 ≤ X:= by dsimp [X]; nlinarith [cast_nonneg (α:=ℝ) q,abs_nonneg t]
 have hX0:0 < X:= by linarith
 have hP:1 ≤ P:= one_le_rpow hX hε.le
 have hlow:c*1/P ≤ ‖χ.LFunction (σ+I*t)‖:= by
   have h:= hl q χ hχp hχ σ t hσ hσ2
   change c*X^(-ε) ≤ _ at h
   simpa only [mul_one,rpow_neg hX0.le,div_eq_mul_inv] using h
 have hbound:∀ w∈closedBall ((σ:ℂ)+I*t) (d/P^2), ‖deriv χ.LFunction w‖ ≤ K*1*P:= by
   intro w hw
   obtain ⟨hre,hnorm⟩:= near_strip_geometry hσ hσ2 hP hd.le hd1 hdε hw
   have h:= hb q χ hχ w (by linarith)
   rw [show 2*(ε/2)=ε by ring] at h
   have hn:((q:ℝ)+2)*(‖w‖+2) ≤ 3*X:= by
     dsimp [X]
     nlinarith [mul_nonneg (show (0:ℝ) ≤ q+2 by positivity) (sub_nonneg.mpr hnorm)]
   calc
     _ ≤ K₀*((q+2)*(‖w‖+2))^ε:= h
     _ ≤ K₀*(3*X)^ε:= mulLeft_le (rpow_le_rpow (by positivity) hn hε.le) hK₀.le
     _ = K*1*P:= by rw [mul_rpow (by norm_num) hX0.le]; dsimp [K,P]; ring
 have hh:= logRiesz_power_bound n hP zero_lt_one hc hK hd hd1 hKd (by simpa using hσ)
   (fun w _ => (differentiable_LFunction hχ).analyticAt w) hbound hlow
 have he:ε*(2*n+2:ℕ)=1/2:= by
   dsimp [ε]
   push_cast
   field_simp
   ring
 have hpow:P^(2*n+2)=X^(1/2:ℝ):= by
   dsimp [P]
   rw [←rpow_mul_natCast hX0.le,he]
 simp only [add_im,ofReal_im,mul_im,I_re,I_im,
   zero_mul,one_mul,zero_add] at hh
 change ‖iteratedDeriv n (logRiesz χ.LFunction) (σ+I*t)‖ ≤ D*P^(2*n+2)/(|t|+2)^2 at hh
 rw [hpow] at hh
 apply hh.trans_eq
 dsimp [X]
 rw [mul_rpow (by positivity) (by positivity),rpow_neg (by positivity:0 ≤ |t|+2)]
 have ht:(|t|+2)^(1/2:ℝ)*(|t|+2)^(3/2:ℝ)=(|t|+2)^2:= by
   rw [←rpow_add (by positivity),show (1/2:ℝ)+3/2=2 by norm_num]
   norm_num
 field_simp
 rw [←ht]
end PrimeGaps
end OAI
namespace OAI
namespace PrimeGaps
open Complex Real Set MeasureTheory Filter Topology
def rieszK:ℝ → ℂ:= (Ioc 0 1).indicator (fun t => 1-(t:ℂ))
lemma hasMellin_rieszKernel {s:ℂ} (hs:0<s.re) :
   HasMellin rieszK s (1/(s*(s+1))):= by
 have h₀:= hasMellin_one_Ioc hs
 have h₁:= hasMellin_cpow_Ioc 1 (by simp; linarith:0<s.re+(1:ℂ).re)
 have hh:= hasMellin_sub h₀.1 h₁.1
 rw [h₀.2,h₁.2] at hh
 have he:(fun t:ℝ => (Ioc 0 1).indicator (fun _:ℝ => (1:ℂ)) t-
     (Ioc 0 1).indicator (fun t:ℝ => (t:ℂ)^(1:ℂ)) t)=rieszK:= by
   ext t
   by_cases ht:t∈Ioc (0:ℝ) 1 <;> simp [rieszK,ht]
 rw [he] at hh
 have hs0:s≠0:= by intro h; simp [h] at hs
 have hs1:s+1≠0:= by intro h; have:= congrArg Complex.re h; simp at this; linarith
 have heval:1/s-1/(s+1)=1/(s*(s+1)):= by field_simp; ring
 rwa [heval] at hh
lemma rieszKernel_eq_max {x:ℝ} (hx:0<x):rieszK x=(max (1-x) 0:ℝ):= by
 by_cases hx1:x≤1
 · simp [rieszK,Set.mem_Ioc,hx,hx1]
 · simp [rieszK,Set.mem_Ioc,hx,hx1,max_eq_right (by linarith:1-x≤(0:ℝ))]
lemma rieszKernel_continuousAt {x:ℝ} (hx:0<x):ContinuousAt rieszK x:= by
 have he:rieszK =ᶠ[𝓝 x] (fun x:ℝ => ((max (1-x) 0:ℝ):ℂ)):= by
   filter_upwards [Ioi_mem_nhds hx] with y hy
   exact rieszKernel_eq_max hy
 exact (show ContinuousAt (fun x:ℝ => ((max (1-x) 0:ℝ):ℂ)) x by fun_prop).congr he.symm
lemma rieszDenominator_bound {s:ℂ} (hs:1≤ s.re) :
   ‖1/(s*(s+1))‖≤2/(1+s.im^2):= by
 have ha:1≤‖s‖:= hs.trans (re_le_norm s)
 have hb:1≤‖s+1‖:= by have h:= re_le_norm (s+1); simp at h; linarith
 have hai:|s.im|≤‖s‖:= abs_im_le_norm s
 have hbi:|s.im|≤‖s+1‖:= by simpa using abs_im_le_norm (s+1)
 have hp:1≤‖s‖*‖s+1‖:= one_le_mul_of_one_le_of_one_le ha hb
 have hpi:s.im^2≤‖s‖*‖s+1‖:= by simpa only [←sq, sq_abs] using mul_le_mul hai hbi (abs_nonneg _) (norm_nonneg _)
 rw [norm_div,norm_one,norm_mul]
 apply (div_le_div_iff₀ (by positivity:0<‖s‖*‖s+1‖) (by positivity:0<1+s.im^2)).mpr
 nlinarith
lemma rieszDenominator_verticalIntegrable {σ:ℝ} (hσ:1≤σ) :
   VerticalIntegrable (fun s:ℂ => 1/(s*(s+1))) σ:= by
 have hne (t:ℝ):(σ:ℂ)+(t:ℂ)*I≠0:= by
   intro h
   have:= congrArg Complex.re h
   simp at this
   linarith
 have hne1 (t:ℝ):(σ:ℂ)+(t:ℂ)*I+1≠0:= by
   intro h
   have:= congrArg Complex.re h
   simp at this
   linarith
 have hm:Continuous (fun t:ℝ => 1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))):= by
   apply Continuous.div continuous_const (by fun_prop)
   intro t
   exact mul_ne_zero (hne t) (hne1 t)
 apply (integrable_inv_one_add_sq.const_mul 2).mono' hm.aestronglyMeasurable
 filter_upwards [] with t
 have hb:= rieszDenominator_bound (s:=(σ:ℂ)+t*I) (by simpa using hσ)
 simpa only [add_im,ofReal_im,mul_im,I_re,mul_zero,
   ofReal_re,I_im,mul_one,add_zero,zero_add,div_eq_mul_inv] using hb
lemma rieszKernel_mellinInv {σ x:ℝ} (hσ:1≤σ) (hx:0<x) :
   mellinInv σ (fun s:ℂ => 1/(s*(s+1))) x=rieszK x:= by
 have hσ0:(0:ℝ)<σ:= by linarith
 have hm (t:ℝ):mellin rieszK (σ+t*I)=1/((σ+t*I)*(σ+t*I+1)) :=
   (hasMellin_rieszKernel (by simpa using hσ0)).2
 have hF:VerticalIntegrable (mellin rieszK) σ:= by
   unfold VerticalIntegrable
   simp_rw [hm]
   exact rieszDenominator_verticalIntegrable hσ
 rw [←mellinInv_mellin_eq σ rieszK hx (hasMellin_rieszKernel (by simpa using hσ0)).1 hF
   (rieszKernel_continuousAt hx)]
 simp only [mellinInv,hm]
open Complex Filter Topology
lemma principal_logRiesz_bound (n:ℕ) :
   ∃ D:ℝ, 0 < D ∧ ∀ σ t:ℝ, 1 ≤ σ → σ ≤ 2 →
       ‖iteratedDeriv n (logRiesz (regL (1:DCh 1))) (σ+I*t)‖ ≤
         D*(|t|+2)^(-(3/2:ℝ)):= by
 let ε:ℝ:= 1/(4*(n+1:ℕ))
 have hε:0 < ε:= by dsimp [ε]; positivity
 have hε1:ε ≤ 1:= by
   dsimp [ε]
   apply (div_le_one (by positivity:0 < 4*((n+1:ℕ):ℝ))).mpr
   have hn:(1:ℝ) ≤ (n+1:ℕ):= by exact_mod_cast (Nat.succ_pos n)
   linarith
 obtain ⟨c,hc,hl⟩:= principal_strip_lower hε hε1
 obtain ⟨K₀,hK₀,hb⟩:= principal_deriv_growth hε hε1
 let K:= 3*K₀*3^ε
 have hK:0 < K:= by dsimp [K]; positivity
 let d:= min (min (1/4) (ε/4)) (c/(2*K))
 have hd:0 < d:= by dsimp [d]; positivity
 have hd1:d ≤ 1/4:= (min_le_left _ _).trans (min_le_left _ _)
 have hdε:d ≤ ε/4:= (min_le_left _ _).trans (min_le_right _ _)
 have hKd:K*d ≤ c/2:= by
   have h:= min_le_right (min (1/4) (ε/4)) (c/(2*K))
   change d ≤ c/(2*K) at h
   have hh:= mulLeft_le h hK.le
   have he:K*(c/(2*K))=c/2:= by field_simp
   rwa [he] at hh
 let D:= (n.factorial:ℝ)*(32*K/c)/d^n
 have hD:0 < D:= by dsimp [D]; positivity
 refine ⟨D,hD,?_⟩
 intro σ t hσ hσ2
 let X:ℝ:= (|t|+2)
 let P:ℝ:= X^ε
 have hX:1 ≤ X:= by dsimp [X]; linarith [abs_nonneg t]
 have hX0:0 < X:= by linarith
 have hP:1 ≤ P:= one_le_rpow hX hε.le
 have hlow:c*(|t|+2)/P ≤ ‖regL (1:DCh 1) (σ+I*t)‖:= hl σ t hσ hσ2
 have hbound:∀ w∈closedBall ((σ:ℂ)+I*t) (d/P^2),
     ‖deriv (regL (1:DCh 1)) w‖ ≤ K*(|t|+2)*P:= by
   intro w hw
   obtain ⟨hre,hnorm⟩:= near_strip_geometry hσ hσ2 hP hd.le hd1 hdε hw
   have h:= hb w hre
   calc
     _ ≤ K₀*(‖w‖+2)*(‖w‖+2)^ε:= h
     _ ≤ K₀*(3*X)*(3*X)^ε:= by gcongr
     _ = K*(|t|+2)*P:= by rw [mul_rpow (by norm_num) hX0.le]; dsimp [K,P,X]; ring
 have hh:= logRiesz_power_bound n hP (by positivity:0 < |t|+2) hc hK hd hd1 hKd (by simpa using hσ)
   (fun w _ => (poleRemovedL_diff (1:DCh 1)).analyticAt w) hbound hlow
 have he:ε*(2*n+2:ℕ)=1/2:= by
   dsimp [ε]
   push_cast
   field_simp
   ring
 have hpow:P^(2*n+2)=X^(1/2:ℝ):= by
   dsimp [P]
   rw [←rpow_mul_natCast hX0.le,he]
 simp only [add_im,ofReal_im,mul_im,I_re,I_im,
   zero_mul,one_mul,zero_add] at hh
 change ‖iteratedDeriv n (logRiesz (regL (1:DCh 1))) (σ+I*t)‖ ≤ D*P^(2*n+2)/(|t|+2)^2 at hh
 rw [hpow] at hh
 apply hh.trans_eq
 dsimp [X]
 rw [rpow_neg (by positivity:0 ≤ |t|+2)]
 have ht:(|t|+2)^(1/2:ℝ)*(|t|+2)^(3/2:ℝ)=(|t|+2)^2:= by
   rw [←rpow_add (by positivity),show (1/2:ℝ)+3/2=2 by norm_num]
   norm_num
 field_simp
 rw [←ht]
lemma prim_logRiesz_bound (n:ℕ) :
   ∃ D:ℝ, 0 < D ∧ ∀ (q:ℕ) [NeZero q] (χ:DCh q),
     χ.IsPrimitive → ∀ σ t:ℝ, 1 ≤ σ → σ ≤ 2 →
       ‖iteratedDeriv n (logRiesz (regL χ)) (σ+I*t)‖ ≤
         D*((q:ℝ)+2)^(1/2:ℝ)*(|t|+2)^(-(3/2:ℝ)):= by
 obtain ⟨D₀,hD₀,h₀⟩:= nonprincipal_logRiesz_bound n
 obtain ⟨D₁,hD₁,h₁⟩:= principal_logRiesz_bound n
 refine ⟨max D₀ D₁,lt_of_lt_of_le hD₀ (le_max_left _ _),?_⟩
 intro q _ χ hχp σ t hσ hσ2
 have hq:1 ≤ ((q:ℝ)+2)^(1/2:ℝ):= one_le_rpow (by linarith [cast_nonneg (α:=ℝ) q]) (by norm_num)
 by_cases hχ:χ=1
 · subst χ
   have hq1:q=1:= by simpa [DirichletCharacter.IsPrimitive,DirichletCharacter.conductor_one] using hχp.symm
   subst q
   have hq':1 ≤ ((1:ℝ)+2)^(1/2:ℝ):= by simpa only [cast_one] using hq
   have hb:= h₁ σ t hσ hσ2
   apply hb.trans
   have hc:D₁ ≤ max D₀ D₁*((1:ℝ)+2)^(1/2:ℝ):= by
     calc
       D₁ ≤ max D₀ D₁:= le_max_right _ _
       _ ≤ _:= le_mul_of_one_le_right (le_trans hD₀.le (le_max_left _ _)) hq'
   simpa only [cast_one] using mulRight_le hc (by positivity:0 ≤ (|t|+2)^(-(3/2:ℝ)))
 · have hb:= h₀ q χ hχp hχ σ t hσ hσ2
   simp only [regL,hχ,ite_false]
   apply hb.trans
   exact mulRight_le (mulRight_le (le_max_left _ _) (by positivity)) (by positivity)
lemma logRiesz_poleRemoved_analytAt {q:ℕ} [NeZero q] (χ:DCh q)
   {s:ℂ} (hs:1 ≤ s.re):AnalyticAt ℂ (logRiesz (regL χ)) s:= by
 have h₀:s≠0:= by intro h; simp [h] at hs; norm_num at hs
 have h₁:s+1≠0:= by
   intro h
   have hh:= congrArg Complex.re h
   simp at hh
   linarith
 exact (primeLogDerivativeRegular_analytAt χ (poleRemovedL_ne_zero χ hs)).div
   (analyticAt_id.mul (analyticAt_id.add analyticAt_const)) (mul_ne_zero h₀ h₁)
open Complex Filter Topology MeasureTheory
open scoped FourierTransform
lemma analytAt_iteratedDeriv_local {f:ℂ → ℂ} {z:ℂ} (h:AnalyticAt ℂ f z) (n:ℕ) :
   AnalyticAt ℂ (iteratedDeriv n f) z:= by
 induction n with
 | zero => simpa using h
 | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv
lemma vertical_contDiff {f:ℂ → ℂ} {z a:ℂ}
   (hf:∀ t:ℝ, AnalyticAt ℂ f (z+a*t)) :
   ContDiff ℝ ⊤ (fun t:ℝ => f (z+a*t)):= by
 rw [contDiff_iff_contDiffAt]
 intro t
 have hr:ContDiffAt ℝ ⊤ (fun t:ℝ => (t:ℂ)) t:= Complex.ofRealCLM.contDiff.contDiffAt
 exact ((hf t).contDiffAt.restrict_scalars ℝ).comp t
   (contDiffAt_const.add (contDiffAt_const.mul hr))
lemma vertical_iteratedDeriv {f:ℂ → ℂ} {z a:ℂ}
   (hf:∀ t:ℝ, AnalyticAt ℂ f (z+a*t)) (n:ℕ) :
   iteratedDeriv n (fun t:ℝ => f (z+a*t)) =
     fun t:ℝ => a^n*iteratedDeriv n f (z+a*t):= by
 induction n with
 | zero => ext t; simp
 | succ n ih =>
   rw [iteratedDeriv_succ,ih]
   funext t
   have ha:HasDerivAt (fun t:ℝ => z+a*t) a t:= by
     convert (((hasDerivAt_id (t:ℂ)).const_mul a).const_add z).comp_ofReal using 1 <;> simp
   have hd:= ((analytAt_iteratedDeriv_local (hf t) n).differentiableAt.hasDerivAt.comp t ha).const_mul (a^n)
   rw [iteratedDeriv_succ]
   simpa only [Function.comp_def,pow_succ,mul_assoc,mul_comm,mul_left_comm] using hd.deriv
def decayMajorant (t:ℝ):ℝ:= (1+|t|)^(-(3/2:ℝ))
lemma decayMajorant_integrable:Integrable decayMajorant:= by
 change Integrable (fun t:ℝ => (1+|t|)^(-(3/2:ℝ)))
 simpa only [norm_eq_absR] using
   (integrable_one_add_norm (E:=ℝ) (by norm_num:(Module.finrank ℝ ℝ:ℝ) < 3/2))
lemma integrable_of_decay_bound {g:ℝ → ℂ} {M:ℝ} (hg:Continuous g)
   (hb:∀ t, ‖g t‖ ≤ M*decayMajorant t):Integrable g:= by
 exact (decayMajorant_integrable.const_mul M).mono' hg.aestronglyMeasurable (Filter.Eventually.of_forall hb)
lemma int_norm_le_of_decay_bound {g:ℝ → ℂ} {M:ℝ} (hg:Continuous g)
   (hb:∀ t, ‖g t‖ ≤ M*decayMajorant t) :
   ∫ t, ‖g t‖ ≤ M*(∫ t, decayMajorant t):= by
 rw [←integral_const_mul]
 exact integral_mono (integrable_of_decay_bound hg hb).norm
   (decayMajorant_integrable.const_mul M) hb
lemma fourierInv_decay {g:ℝ → ℂ} (hg:ContDiff ℝ ⊤ g)
   (hi:∀ n:ℕ, Integrable (iteratedDeriv n g)) (n:ℕ) {M u:ℝ}
   (hb:(∫ t, ‖iteratedDeriv n g t‖) ≤ M) (hu:0 < |u|) :
   ‖𝓕⁻ g u‖ ≤ M/|u|^n:= by
 have he:= congrFun (Real.fourier_iteratedDeriv (N:=⊤) (hg.of_le le_top) (fun n _ => hi n) (n:=n) (by simp)) (-u)
 have hn:= VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume
   (innerₗ ℝ) (iteratedDeriv n g) (-u)
 change ‖𝓕 (iteratedDeriv n g) (-u)‖ ≤ _ at hn
 have hn':= hn.trans hb
 rw [he,norm_smul,norm_pow] at hn'
 have hc:‖(2:ℂ)*Real.pi*I*(-u)‖=2*Real.pi*|u|:= by simp [norm_real,norm_eq_absR,abs_of_pos pi_pos]
 simp only [Complex.ofReal_neg] at hn'
 rw [hc] at hn'
 rw [Real.fourierInv_eq_fourier_neg]
 apply (le_div_iff₀ (pow_pos hu n)).mpr
 have hπ:(1:ℝ) ≤ 2*Real.pi:= by linarith [Real.pi_gt_three]
 have hpow:|u|^n ≤ (2*Real.pi*|u|)^n:= by
   gcongr
   exact le_mul_of_one_le_left hu.le hπ
 nlinarith [mulRight_le hpow (norm_nonneg (𝓕 g (-u)))]
open Complex Real Set MeasureTheory Filter Topology
lemma mellinInv_const_mul (σ:ℝ) (f:ℂ → ℂ) (a:ℂ) (x:ℝ) :
   mellinInv σ (fun s => a*f s) x=a*mellinInv σ f x:= by
 simp [mellinInv,smul_eq_mul,real_smul,mul_left_comm,integral_const_mul,mul_assoc]
lemma mellinInv_term_riesz {σ y:ℝ} (hσ:1≤σ) (hy:0<y)
   (a:ℕ → ℂ) (n:ℕ) :
   mellinInv σ (fun s => LSeries.term a s n/(s*(s+1))) y=
     if n=0 then 0 else a n*rieszK ((n:ℝ)*y):= by
 by_cases hn:n=0
 · simp [hn,mellinInv]
 rw [if_neg hn]
 have hi:= rieszKernel_mellinInv hσ (mul_pos (cast_posN.mpr (pos_of_ne_zeroN hn)) hy)
 rw [←hi]
 simp only [mellinInv,LSeries.term_of_ne_zero hn,smul_eq_mul,real_smul]
 rw [mul_left_comm (a n) ((1/(2*π):ℝ):ℂ)]
 congr 1
 rw [←integral_const_mul]
 apply integral_congr_ae
 filter_upwards [] with t
 rw [Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg (cast_nonneg n) hy.le]
 simp only [ofReal_natCast,Complex.cpow_neg]
 ring
lemma riesz_inverse_integrand_norm {σ y:ℝ} (hy:0<y) (a:ℕ → ℂ) (n:ℕ) (t:ℝ) :
   ‖(y:ℂ)^(-((σ:ℂ)+t*I))*(LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖=
     (y^(-σ)*‖LSeries.term a (σ:ℂ) n‖)*‖1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))‖:= by
 simp only [norm_mul,norm_div,norm_one,norm_cpow_eq_rpow_re_of_pos hy,
   neg_re,add_re,ofReal_re,mul_re,ofReal_im,
   I_re,I_im,mul_zero,zero_mul,sub_self,add_zero,LSeries.norm_term_eq]
 ring
lemma riesz_inverse_integrand_summ {σ y:ℝ} (hσ:1≤σ) (hy:0<y)
   (a:ℕ → ℂ) (ha:LSeriesSummable a (σ:ℂ)) :
   (∀ n:ℕ, Integrable (fun t:ℝ => (y:ℂ)^(-((σ:ℂ)+t*I))*
       (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))))) ∧
   Summable (fun n:ℕ => ∫ t:ℝ, ‖(y:ℂ)^(-((σ:ℂ)+t*I))*
       (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖):= by
 have hc (n:ℕ):Continuous (fun t:ℝ => (y:ℂ)^(-((σ:ℂ)+t*I))*
     (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))):= by
   have hz (t:ℝ):(σ:ℂ)+t*I≠0:= by
     intro hh; have:= congrArg Complex.re hh; simp at this; linarith
   have hz1 (t:ℝ):(σ:ℂ)+t*I+1≠0:= by
     intro hh; have:= congrArg Complex.re hh; simp at this; linarith
   have hd:Continuous (fun t:ℝ => ((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)):= by fun_prop
   have he:Continuous (fun t:ℝ => -((σ:ℂ)+t*I)):= by fun_prop
   apply (he.const_cpow (.inl (ofReal_ne_zero.mpr hy.ne'))).mul
   apply Continuous.div _ hd (fun t => mul_ne_zero (hz t) (hz1 t))
   by_cases hn:n=0
   · simpa [hn] using (continuous_const:Continuous (fun _t:ℝ => (0:ℂ)))
   · simp only [LSeries.term_of_ne_zero hn]
     apply continuous_const.div
     · exact (show Continuous (fun t:ℝ => (σ:ℂ)+t*I) by fun_prop).const_cpow
         (.inl (cast_ne_zero.mpr hn))
     · intro t; exact Complex.cpow_ne_zero_iff.mpr (.inl (cast_ne_zero.mpr hn))
 have hnorm (n:ℕ):Integrable (fun t:ℝ => ‖(y:ℂ)^(-((σ:ℂ)+t*I))*
     (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖):= by
   simp_rw [riesz_inverse_integrand_norm hy]
   exact (rieszDenominator_verticalIntegrable hσ).norm.const_mul _
 refine ⟨fun n => (integrable_norm_iff (hc n).aestronglyMeasurable).mp (hnorm n), ?_⟩
 simp_rw [riesz_inverse_integrand_norm hy,integral_const_mul]
 exact (ha.norm.mul_left (y^(-σ))).mul_right _
lemma mellinInv_LSeries_riesz {σ y:ℝ} (hσ:1≤σ) (hy:0<y)
   (a:ℕ → ℂ) (ha:LSeriesSummable a (σ:ℂ)) :
   mellinInv σ (fun s => LSeries a s/(s*(s+1))) y=
     ∑' n:ℕ, if n=0 then 0 else a n*rieszK ((n:ℝ)*y):= by
 obtain ⟨hi,hs⟩:= riesz_inverse_integrand_summ hσ hy a ha
 have he:= integral_tsum_of_summable_integral_norm hi hs
 simp only [mellinInv,smul_eq_mul,real_smul]
 simp only [LSeries,←tsum_div_const,←tsum_mul_left]
 rw [←he,←tsum_mul_left]
 apply tsum_congr
 intro n
 exact mellinInv_term_riesz hσ hy a n
def rieszSum (a:ℕ → ℂ) (x:ℝ):ℂ :=
 ∑ n∈IocF 0 ⌊x⌋₊, a n*(1-(n:ℂ)/(x:ℂ))
lemma rieszKernel_tsum_eq {x:ℝ} (hx:0<x) (a:ℕ → ℂ) :
   (∑' n:ℕ, if n=0 then 0 else a n*rieszK ((n:ℝ)*(1/x)))=rieszSum a x:= by
 classical
 rw [tsum_eq_sum (s:=IocF 0 ⌊x⌋₊)]
 · apply sum_congr rfl
   intro n hn
   obtain ⟨hn0,hnx⟩:= memIocF.mp hn
   have hn0':(0:ℝ)<n:= by exact_mod_cast hn0
   have hnx':(n:ℝ)≤x:= (le_floor_iff hx.le).mp hnx
   have hm0:0<(n:ℝ)*(1/x):= mul_pos hn0' (one_div_pos.mpr hx)
   have hm1:(n:ℝ)*(1/x)≤1:= by rw [mul_one_div]; exact (div_le_one hx).mpr hnx'
   rw [if_neg (by omega:n≠0),rieszK,
     Set.indicator_of_mem (show (n:ℝ)*(1/x)∈Ioc (0:ℝ) 1 from ⟨hm0,hm1⟩)]
   push_cast
   ring
 · intro n hn
   by_cases hn0:n=0
   · simp [hn0]
   have hnx:x<(n:ℝ):= by
     have hnot:¬n≤⌊x⌋₊:= by intro h; exact hn (memIocF.mpr ⟨pos_of_ne_zeroN hn0,h⟩)
     exact lt_of_not_ge (fun h => hnot ((le_floor_iff hx.le).mpr h))
   have hm1:¬(n:ℝ)*(1/x)≤1:= by rw [mul_one_div]; exact not_le.mpr ((lt_div_iff₀ hx).mpr (by simpa using hnx))
   rw [if_neg hn0,rieszK,
     Set.indicator_of_notMem (show (n:ℝ)*(1/x)∉Ioc (0:ℝ) 1 from fun h => hm1 h.2),mul_zero]
lemma rieszSum_mellinInv {σ x:ℝ} (hσ:1≤σ) (hx:0<x)
   (a:ℕ → ℂ) (ha:LSeriesSummable a (σ:ℂ)) :
   mellinInv σ (fun s => LSeries a s/(s*(s+1))) (1/x)=rieszSum a x:= by
 rw [mellinInv_LSeries_riesz hσ (one_div_pos.mpr hx) a ha,rieszKernel_tsum_eq hx]
open Complex Real Set MeasureTheory Filter Topology
def poleRieszKernel (y:ℝ):ℂ :=
 (1/2:ℂ)*((y:ℂ)^(-1:ℂ)*rieszK y-rieszK y)
lemma hasMellin_poleRieszKernel {s:ℂ} (hs:1<s.re) :
   HasMellin poleRieszKernel s (1/((s-1)*s*(s+1))):= by
 have h₀:= hasMellin_rieszKernel (s:=s) (by linarith)
 have h₁:= hasMellin_rieszKernel (s:=s+(-1)) (by simp; linarith)
 have hshift:MellinConvergent (fun t:ℝ => (t:ℂ)^(-1:ℂ) • rieszK t) s :=
   MellinConvergent.cpow_smul.mpr h₁.1
 have hm:= mellin_cpow_smul rieszK s (-1)
 have hh:= hasMellin_sub hshift h₀.1
 rw [hm,h₁.2,h₀.2] at hh
 have hhalf:= hasMellin_const_smul hh.1 (1/2:ℂ)
 rw [hh.2] at hhalf
 have he:(1/2:ℂ) • (1/((s+-1)*(s+-1+1))-1/(s*(s+1)))=
     1/((s-1)*s*(s+1)):= by
   have hs0:s≠0:= by intro h; simp [h] at hs; norm_num at hs
   have hs1:s-1≠0:= by intro h; have:= congrArg Complex.re h; simp at this; linarith
   have hs2:s+1≠0:= by intro h; have:= congrArg Complex.re h; simp at this; linarith
   rw [show s+-1+1=s by ring,←sub_eq_add_neg]
   simp only [smul_eq_mul]
   field_simp [hs0,hs1,hs2]
   ring
 rw [he] at hhalf
 change HasMellin (fun t:ℝ => (1/2:ℂ)*((t:ℂ)^(-1:ℂ)*rieszK t-rieszK t)) s _
 simpa only [smul_eq_mul] using hhalf
lemma poleRieszKernel_continuousAt {y:ℝ} (hy:0<y) :
   ContinuousAt poleRieszKernel y:= by
 apply continuousAt_const.mul
 apply ContinuousAt.sub _ (rieszKernel_continuousAt hy)
 apply ContinuousAt.mul _ (rieszKernel_continuousAt hy)
 simp only [Complex.cpow_neg_one]
 have hr:ContinuousAt (fun t:ℝ => (t:ℂ)) y:= continuous_ofReal.continuousAt
 exact hr.inv₀ (ofReal_ne_zero.mpr hy.ne')
lemma poleRiesz_verticalIntegrable {σ:ℝ} (hσ:1<σ) :
   VerticalIntegrable (fun s:ℂ => 1/((s-1)*s*(s+1))) σ:= by
 have hn (t:ℝ):((σ:ℂ)+t*I-1)*((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)≠0:= by
   apply mul_ne_zero
   · apply mul_ne_zero
     · intro h; have:= congrArg Complex.re h; simp at this; linarith
     · intro h; have:= congrArg Complex.re h; simp at this; linarith
   · intro h; have:= congrArg Complex.re h; simp at this; linarith
 have hc:Continuous (fun t:ℝ => 1/(((σ:ℂ)+t*I-1)*((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))) :=
   continuous_const.div (by fun_prop) hn
 apply ((rieszDenominator_verticalIntegrable hσ.le).norm.const_mul (1/(σ-1))).mono'
   hc.aestronglyMeasurable
 filter_upwards [] with t
 rw [norm_div,norm_one,norm_mul,norm_mul]
 have hl:σ-1 ≤ ‖(σ:ℂ)+t*I-1‖:= by simpa using re_le_norm ((σ:ℂ)+t*I-1)
 have hn0:0<‖(σ:ℂ)+t*I-1‖:= lt_of_lt_of_le (by linarith) hl
 have hh:1/‖(σ:ℂ)+t*I-1‖ ≤ 1/(σ-1):= one_div_le_one_div_of_le (by linarith) hl
 simpa only [norm_div,norm_one,norm_mul,div_eq_mul_inv,mul_inv_rev,norm_inv,mul_assoc,mul_comm,mul_left_comm,one_mul,mul_one]
   using mulRight_le hh (norm_nonneg (1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))))
lemma poleRiesz_mellinInv {σ y:ℝ} (hσ:1<σ) (hy:0<y) :
   mellinInv σ (fun s:ℂ => 1/((s-1)*s*(s+1))) y=poleRieszKernel y:= by
 have hm (t:ℝ):mellin poleRieszKernel (σ+t*I)=1/((σ+t*I-1)*(σ+t*I)*(σ+t*I+1)) :=
   (hasMellin_poleRieszKernel (by simpa using hσ)).2
 have hf:VerticalIntegrable (mellin poleRieszKernel) σ:= by
   unfold VerticalIntegrable
   simp_rw [hm]
   exact poleRiesz_verticalIntegrable hσ
 rw [←mellinInv_mellin_eq σ poleRieszKernel hy
   (hasMellin_poleRieszKernel (by simpa using hσ)).1 hf (poleRieszKernel_continuousAt hy)]
 simp only [mellinInv,hm]
lemma poleRieszKernel_inv {x:ℝ} (hx:1≤x) :
   poleRieszKernel (1/x)=((x/2-1+1/(2*x):ℝ):ℂ):= by
 have hx0:0<x:= by linarith
 have hy:0<1/x:= one_div_pos.mpr hx0
 have hy1:1/x≤1:= (div_le_one hx0).mpr hx
 rw [poleRieszKernel,rieszKernel_eq_max hy,max_eq_left (by linarith:0≤1-1/x)]
 simp only [Complex.cpow_neg_one,Complex.ofReal_div,ofReal_one,inv_div,div_one,
   ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat]
 have hn:(x:ℂ)≠0:= ofReal_ne_zero.mpr hx0.ne'
 field_simp
 ring
lemma mellinInv_integrable {σ y:ℝ} (hy:0<y) {f:ℂ → ℂ}
   (hf:VerticalIntegrable f σ) :
   Integrable (fun t:ℝ => (y:ℂ)^(-((σ:ℂ)+t*I))*f ((σ:ℂ)+t*I)):= by
 have he:Continuous (fun t:ℝ => -((σ:ℂ)+t*I)):= by fun_prop
 have hc:= he.const_cpow (.inl (ofReal_ne_zero.mpr hy.ne'))
 apply (hf.norm.const_mul (y^(-σ))).mono' (hc.aestronglyMeasurable.mul hf.aestronglyMeasurable)
 filter_upwards [] with t
 change ‖(y:ℂ)^(-((σ:ℂ)+t*I))*f ((σ:ℂ)+t*I)‖ ≤ y^(-σ)*‖f ((σ:ℂ)+t*I)‖
 simp only [norm_mul,norm_cpow_eq_rpow_re_of_pos hy,neg_re,
   add_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,
   mul_zero,zero_mul,sub_self,add_zero,le_refl]
lemma mellinInv_add_of_verticalIntegrable {σ y:ℝ} (hy:0<y) {f g:ℂ → ℂ}
   (hf:VerticalIntegrable f σ) (hg:VerticalIntegrable g σ) :
   mellinInv σ (fun s => f s+g s) y=mellinInv σ f y+mellinInv σ g y:= by
 simp only [mellinInv,smul_eq_mul,real_smul,mul_add]
 rw [integral_add (mellinInv_integrable hy hf) (mellinInv_integrable hy hg),mul_add]
open Complex Real Set MeasureTheory Filter Topology
open scoped FourierTransform
end PrimeGaps
end OAI
namespace OAI
namespace PrimeGaps
open Complex Real Set MeasureTheory Filter Topology
open Complex Filter Topology
open Complex Filter Topology MeasureTheory
open scoped FourierTransform
open Complex Real Set MeasureTheory Filter Topology
open Complex Real Set MeasureTheory Filter Topology
open Complex Real Set MeasureTheory Filter Topology
open scoped FourierTransform
def logRieszVertical {q:ℕ} [NeZero q] (χ:DCh q)
   (σ t:ℝ):ℂ:= logRiesz (regL χ) (σ+2*π*t*I)
lemma logRieszVertical_contDiff {q:ℕ} [NeZero q] (χ:DCh q)
   {σ:ℝ} (hσ:1≤σ):ContDiff ℝ ⊤ (logRieszVertical χ σ):= by
 have h:∀ t:ℝ, AnalyticAt ℂ (logRiesz (regL χ)) ((σ:ℂ)+(2*π*I)*(t:ℂ)):= by
   intro t
   apply logRiesz_poleRemoved_analytAt
   simpa using hσ
 convert vertical_contDiff h using 1
 ext t
 dsimp [logRieszVertical]
 congr 1
 ring
lemma logRieszVertical_iteratedDeriv {q:ℕ} [NeZero q] (χ:DCh q)
   {σ:ℝ} (hσ:1≤σ) (n:ℕ) (t:ℝ) :
   iteratedDeriv n (logRieszVertical χ σ) t=
     ((2:ℂ)*π*I)^n*iteratedDeriv n (logRiesz (regL χ)) (σ+2*π*t*I):= by
 have h:∀ t:ℝ, AnalyticAt ℂ (logRiesz (regL χ)) ((σ:ℂ)+(2*π*I)*(t:ℂ)):= by
   intro t
   apply logRiesz_poleRemoved_analytAt
   simpa using hσ
 have he:logRieszVertical χ σ=(fun t:ℝ => logRiesz (regL χ) ((σ:ℂ)+(2*π*I)*(t:ℂ))):= by
   ext t
   dsimp [logRieszVertical]
   congr 1
   ring
 simpa only [he,mul_assoc,mul_comm,mul_left_comm] using congrFun (vertical_iteratedDeriv h n) t
lemma logRieszVertical_bound (n:ℕ) :
   ∃ D:ℝ, 0<D ∧ ∀ (q:ℕ) [NeZero q] (χ:DCh q), χ.IsPrimitive →
     ∀ σ t:ℝ, 1≤σ → σ≤2 →
       ‖iteratedDeriv n (logRieszVertical χ σ) t‖ ≤
         (D*((q:ℝ)+2)^(1/2:ℝ))*decayMajorant t:= by
 obtain ⟨D,hD,hb⟩:= prim_logRiesz_bound n
 refine ⟨(2*π)^n*D,by positivity,?_⟩
 intro q _ χ hp σ t hσ hσ2
 have he:(σ:ℂ)+2*π*t*I=(σ:ℂ)+I*((2*π*t:ℝ):ℂ):= by push_cast; ring
 rw [logRieszVertical_iteratedDeriv χ hσ,norm_mul,norm_pow,he]
 have hc:‖(2:ℂ)*π*I‖=2*π:= by simp [abs_of_pos pi_pos]
 rw [hc]
 have ht:(|2*π*t|+2)^(-(3/2:ℝ)) ≤ decayMajorant t:= by
   dsimp [decayMajorant]
   apply rpow_le_rpow_of_nonpos (by positivity)
   · rw [abs_mul,abs_mul,abs_of_pos pi_pos]
     norm_num
     nlinarith [abs_nonneg t,pi_gt_three]
   · norm_num
 calc
   _ ≤ (2*π)^n*(D*((q:ℝ)+2)^(1/2:ℝ)*(|2*π*t|+2)^(-(3/2:ℝ))) :=
     mulLeft_le (hb q χ hp σ (2*π*t) hσ hσ2) (by positivity)
   _ ≤ (2*π)^n*(D*((q:ℝ)+2)^(1/2:ℝ)*decayMajorant t):= by gcongr
   _ = _:= by ring
lemma logRieszVertical_integrable {q:ℕ} [NeZero q] (χ:DCh q)
   (hp:χ.IsPrimitive) {σ:ℝ} (hσ:1≤σ) (hσ2:σ≤2) (n:ℕ) :
   Integrable (iteratedDeriv n (logRieszVertical χ σ)):= by
 obtain ⟨D,hD,hb⟩:= logRieszVertical_bound n
 exact integrable_of_decay_bound
   ((logRieszVertical_contDiff χ hσ).continuous_iteratedDeriv n (by simp))
   (hb q χ hp σ · hσ hσ2)
lemma logRiesz_mellinInv_bound (n:ℕ) :
   ∃ D:ℝ, 0<D ∧ ∀ (q:ℕ) [NeZero q] (χ:DCh q), χ.IsPrimitive →
     ∀ σ x:ℝ, 1≤σ → σ≤2 → 1<x →
       ‖mellinInv σ (logRiesz (regL χ)) (1/x)‖ ≤
         D*((q:ℝ)+2)^(1/2:ℝ)*x^σ/(realLog x)^n:= by
 obtain ⟨D,hD,hb⟩:= logRieszVertical_bound n
 let J:ℝ:= ∫ t, decayMajorant t
 refine ⟨D*(|J|+1),by dsimp [J]; positivity,?_⟩
 intro q _ χ hp σ x hσ hσ2 hx
 have hx0:0<x:= by linarith
 have hlog:0<realLog x:= log_posR hx
 have hi:= logRieszVertical_integrable χ hp hσ hσ2
 have hg:= logRieszVertical_contDiff χ hσ
 have hb':(∫ t, ‖iteratedDeriv n (logRieszVertical χ σ) t‖) ≤ D*((q:ℝ)+2)^(1/2:ℝ)*J :=
   int_norm_le_of_decay_bound (hg.continuous_iteratedDeriv n (by simp)) (hb q χ hp σ · hσ hσ2)
 have hf:= fourierInv_decay hg hi n hb' (u:=realLog x) (by rwa [abs_of_pos hlog])
 rw [mellinInv_eq_fourierInv σ _ (one_div_pos.mpr hx0),norm_smul,
   norm_cpow_eq_rpow_re_of_pos (one_div_pos.mpr hx0)]
 have he:-(realLog (1/x))=realLog x:= by simp
 rw [he]
 change (1/x)^(-σ)*‖𝓕⁻ (logRieszVertical χ σ) (realLog x)‖ ≤ _
 rw [one_div,Real.inv_rpow hx0.le,←rpow_neg hx0.le,neg_neg]
 have hJ:J ≤ |J|+1:= by linarith [le_abs_self J]
 have hfac:0≤ D*((q:ℝ)+2)^(1/2:ℝ):= by positivity
 calc
   _ ≤ x^σ*(D*((q:ℝ)+2)^(1/2:ℝ)*J/|realLog x|^n):= mulLeft_le hf (by positivity)
   _ ≤ x^σ*(D*((q:ℝ)+2)^(1/2:ℝ)*(|J|+1)/(realLog x)^n):= by
     rw [abs_of_pos hlog]
     gcongr
   _ = _:= by ring
open Complex Real Set MeasureTheory Filter Topology
def primeCoeffs {q:ℕ} (χ:DCh q) (n:ℕ):ℂ :=
 χ (n:ZMod q)*(mangoldt n:ℂ)
def charMain {q:ℕ} (χ:DCh q):ℂ:= by
 classical
 exact if χ=1 then 1 else 0
lemma charMain_norm_le {q:ℕ} (χ:DCh q):‖charMain χ‖≤1:= by
 unfold charMain
 split_ifs <;> norm_num
lemma primeCoeffs_summ {q:ℕ} (χ:DCh q) {s:ℂ} (hs:1<s.re) :
   LSeriesSummable (primeCoeffs χ) s:= DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs
lemma primeCoeffs_norm_le {q:ℕ} [NeZero q] (χ:DCh q) (n:ℕ) :
   ‖primeCoeffs χ n‖≤realLog n:= by
 rw [primeCoeffs,norm_mul,norm_real,norm_eq_absR,
   abs_of_nonneg vonMangoldt_nonneg]
 exact (mul_le_of_le_one_left vonMangoldt_nonneg (χ.norm_le_one _)).trans
   ArithmeticFunction.vonMangoldt_le_log
lemma primeRiesz_identity {q:ℕ} [NeZero q] (χ:DCh q) {s:ℂ} (hs:1<s.re) :
   LSeries (primeCoeffs χ) s/(s*(s+1))=
     logRiesz (regL χ) s+charMain χ*(1/((s-1)*s*(s+1))):= by
 have he:= primeLogDerivativeRegular_eq χ hs
 change regLogDer χ s=LSeries (primeCoeffs χ) s-_ at he
 have hlog:logRiesz (regL χ) s=regLogDer χ s/(s*(s+1)):= rfl
 have hs0:s≠0:= by intro h; simp [h] at hs; norm_num at hs
 have hs1:s-1≠0:= by intro h; have:= congrArg Complex.re h; simp at this; linarith
 have hs2:s+1≠0:= by intro h; have:= congrArg Complex.re h; simp at this; linarith
 rw [hlog,he,charMain]
 split_ifs <;> field_simp <;> ring
lemma logRiesz_verticalIntegrable {q:ℕ} [NeZero q] (χ:DCh q)
   (hp:χ.IsPrimitive) {σ:ℝ} (hσ:1≤σ) (hσ2:σ≤2) :
   VerticalIntegrable (logRiesz (regL χ)) σ:= by
 have hπ:(2*π:ℝ)≠0:= by positivity
 have hi:= (logRieszVertical_integrable χ hp hσ hσ2 0).comp_mul_left' (inv_ne_zero hπ)
 simp only [iteratedDeriv_zero] at hi
 have he:(fun t:ℝ => logRieszVertical χ σ ((2*π)⁻¹*t))=
     (fun t:ℝ => logRiesz (regL χ) (σ+t*I)):= by
   ext t
   dsimp [logRieszVertical]
   congr 1
   push_cast
   field_simp
 rwa [he] at hi
lemma primeRiesz_mellinInv {q:ℕ} [NeZero q] (χ:DCh q)
   (hp:χ.IsPrimitive) {σ x:ℝ} (hσ:1<σ) (hσ2:σ≤2) (hx:0<x) :
   mellinInv σ (logRiesz (regL χ)) (1/x)=
     rieszSum (primeCoeffs χ) x-charMain χ*poleRieszKernel (1/x):= by
 have he:rieszSum (primeCoeffs χ) x=
     mellinInv σ (logRiesz (regL χ)) (1/x)+charMain χ*poleRieszKernel (1/x):= by
   rw [←rieszSum_mellinInv hσ.le hx _ (primeCoeffs_summ χ (by simpa using hσ))]
   calc
     _ = mellinInv σ (fun s => logRiesz (regL χ) s+
         charMain χ*(1/((s-1)*s*(s+1)))) (1/x):= by
       unfold mellinInv
       congr 1
       apply integral_congr_ae
       filter_upwards [] with t
       rw [primeRiesz_identity χ (by simpa using hσ)]
     _ = mellinInv σ (logRiesz (regL χ)) (1/x)+
         mellinInv σ (fun s => charMain χ*(1/((s-1)*s*(s+1)))) (1/x) :=
       mellinInv_add_of_verticalIntegrable (one_div_pos.mpr hx)
         (logRiesz_verticalIntegrable χ hp hσ.le hσ2) ((poleRiesz_verticalIntegrable hσ).const_mul _)
     _ = _:= by rw [mellinInv_const_mul,poleRiesz_mellinInv hσ (one_div_pos.mpr hx)]
 linear_combination -he
lemma primeRiesz_error_bound (n:ℕ) :
   ∃ D:ℝ, 0<D ∧ ∀ (q:ℕ) [NeZero q] (χ:DCh q), χ.IsPrimitive →
     ∀ σ x:ℝ, 1<σ → σ≤2 → 1<x →
       ‖rieszSum (primeCoeffs χ) x-charMain χ*(x:ℂ)/2‖ ≤
         D*((q:ℝ)+2)^(1/2:ℝ)*x^σ/(realLog x)^n+1:= by
 obtain ⟨D,hD,hb⟩:= logRiesz_mellinInv_bound n
 refine ⟨D,hD,?_⟩
 intro q _ χ hp σ x hσ hσ2 hx
 have he:= primeRiesz_mellinInv χ hp hσ hσ2 (by linarith:0<x)
 rw [poleRieszKernel_inv hx.le] at he
 have he':rieszSum (primeCoeffs χ) x-charMain χ*(x:ℂ)/2=
     mellinInv σ (logRiesz (regL χ)) (1/x)+charMain χ*((-1+1/(2*x):ℝ):ℂ):= by
   push_cast at he ⊢
   linear_combination -he
 rw [he']
 apply (norm_add_le _ _).trans
 apply add_le_add (hb q χ hp σ x hσ.le hσ2 hx)
 rw [norm_mul,norm_real,norm_eq_absR]
 have ht:|-1+1/(2*x)|≤1:= by
   rw [abs_le]
   have hx0:0<x:= by linarith
   have ht0:0≤1/(2*x):= by positivity
   have ht1:1/(2*x)≤1:= (div_le_one (by positivity)).mpr (by linarith)
   constructor <;> linarith
 exact (mul_le_mul (charMain_norm_le χ) ht (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
open Complex Real Set MeasureTheory Filter Topology
def wtedPrefix (a:ℕ → ℂ) (x:ℝ):ℂ :=
 ∑ n∈IocF 0 ⌊x⌋₊, ((x-(n:ℝ):ℝ):ℂ)*a n
lemma wtedPrefix_difference {x h:ℝ} (hh:0≤h) (a:ℕ → ℂ) :
   wtedPrefix a (x+h)-wtedPrefix a x=
     (h:ℂ)*(∑ n∈IocF 0 ⌊x⌋₊, a n)+
     ∑ n∈IocF ⌊x⌋₊ ⌊x+h⌋₊, ((x+h-(n:ℝ):ℝ):ℂ)*a n:= by
 classical
 have hfloor:⌊x⌋₊≤⌊x+h⌋₊:= floor_mono (by linarith)
 have he:IocF 0 ⌊x+h⌋₊=IocF 0 ⌊x⌋₊ ∪ IocF ⌊x⌋₊ ⌊x+h⌋₊:= by
   ext n
   simp only [memIocF,mem_unionF]
   omega
 have hd:Disjoint (IocF 0 ⌊x⌋₊) (IocF ⌊x⌋₊ ⌊x+h⌋₊):= by
   rw [disjoint_leftF]
   intro n h₁ h₂
   simp only [memIocF] at h₁ h₂
   omega
 unfold wtedPrefix
 rw [he,sum_union hd]
 have hs:(∑ n∈IocF 0 ⌊x⌋₊, ((x+h-(n:ℝ):ℝ):ℂ)*a n)=
     (h:ℂ)*(∑ n∈IocF 0 ⌊x⌋₊, a n)+
     ∑ n∈IocF 0 ⌊x⌋₊, ((x-(n:ℝ):ℝ):ℂ)*a n:= by
   rw [mul_sum,←sum_add_distrib]
   apply sum_congr rfl
   intro n _
   push_cast
   ring
 rw [hs]
 ring
lemma wtedPrefix_tail_bound {x h L:ℝ} (hx:0≤x) (hh:0≤h) (hL:0≤L)
   (a:ℕ → ℂ) (ha:∀ n∈IocF ⌊x⌋₊ ⌊x+h⌋₊, ‖a n‖≤L) :
   ‖∑ n∈IocF ⌊x⌋₊ ⌊x+h⌋₊, ((x+h-(n:ℝ):ℝ):ℂ)*a n‖ ≤ (h+1)*(h*L):= by
 have hfloor:⌊x⌋₊≤⌊x+h⌋₊:= floor_mono (by linarith)
 have hn (n:ℕ) (hn:n∈IocF ⌊x⌋₊ ⌊x+h⌋₊) :
     0≤x+h-(n:ℝ) ∧ x+h-(n:ℝ)≤h:= by
   obtain ⟨h₁,h₂⟩:= memIocF.mp hn
   have hlo:x<(n:ℝ):= by
     have hn':(⌊x⌋₊:ℝ)+1≤n:= by exact_mod_cast h₁
     linarith [lt_floor_add_one x]
   have hup:(n:ℝ)≤x+h:= (le_floor_iff (by linarith)).mp h₂
   constructor <;> linarith
 have hc:((IocF ⌊x⌋₊ ⌊x+h⌋₊).card:ℝ) ≤ h+1:= by
   rw [Nat.card_Ioc,cast_subN hfloor]
   have hlo:= lt_floor_add_one x
   have hup:= floor_le (by linarith:0≤x+h)
   linarith
 calc
   _ ≤ ∑ n∈IocF ⌊x⌋₊ ⌊x+h⌋₊, ‖((x+h-(n:ℝ):ℝ):ℂ)*a n‖:= norm_sum_le _ _
   _ ≤ ∑ _n∈IocF ⌊x⌋₊ ⌊x+h⌋₊, h*L:= by
     apply sum_le_sum
     intro n hn'
     rw [norm_mul,norm_real,norm_eq_absR,abs_of_nonneg (hn n hn').1]
     exact mul_le_mul (hn n hn').2 (ha n hn') (norm_nonneg _) hh
   _ = ((IocF ⌊x⌋₊ ⌊x+h⌋₊).card:ℝ)*(h*L):= by simp
   _ ≤ _:= mulRight_le hc (mul_nonneg hh hL)
lemma prefix_unsmoothing {x h L:ℝ} (hx:0≤x) (hh:0<h) (hL:0≤L)
   (a:ℕ → ℂ) (δ:ℂ) (ha:∀ n∈IocF ⌊x⌋₊ ⌊x+h⌋₊, ‖a n‖≤L) :
   ‖(∑ n∈IocF 0 ⌊x⌋₊, a n)-δ*(x:ℂ)‖ ≤
     (‖wtedPrefix a (x+h)-δ*((x+h:ℝ):ℂ)^2/2‖+
       ‖wtedPrefix a x-δ*(x:ℂ)^2/2‖)/h+(h+1)*L+‖δ‖*h/2:= by
 let T:= ∑ n∈IocF ⌊x⌋₊ ⌊x+h⌋₊, ((x+h-(n:ℝ):ℝ):ℂ)*a n
 let E (y:ℝ):= wtedPrefix a y-δ*(y:ℂ)^2/2
 have he:(h:ℂ)*((∑ n∈IocF 0 ⌊x⌋₊, a n)-δ*(x:ℂ))=
     (E (x+h)-E x)-T+δ*(h:ℂ)^2/2:= by
   have hd:= wtedPrefix_difference (x:=x) hh.le a
   change wtedPrefix a (x+h)-wtedPrefix a x = _+T at hd
   dsimp [E]
   push_cast
   linear_combination -hd
 have hn:h*‖(∑ n∈IocF 0 ⌊x⌋₊, a n)-δ*(x:ℂ)‖ ≤
     (‖E (x+h)‖+‖E x‖)+((h+1)*(h*L))+‖δ‖*h^2/2:= by
   calc
     _ = ‖(h:ℂ)*((∑ n∈IocF 0 ⌊x⌋₊, a n)-δ*(x:ℂ))‖:= by rw [norm_mul,norm_real,norm_eq_absR,abs_of_pos hh]
     _ = ‖(E (x+h)-E x)-T+δ*(h:ℂ)^2/2‖:= congrArg norm he
     _ ≤ ‖E (x+h)-E x‖+‖T‖+‖δ*(h:ℂ)^2/2‖ :=
       (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
     _ ≤ (‖E (x+h)‖+‖E x‖)+((h+1)*(h*L))+‖δ‖*h^2/2:= by
       have hT:‖T‖≤(h+1)*(h*L):= wtedPrefix_tail_bound hx hh.le hL a ha
       have hδ:‖δ*(h:ℂ)^2/2‖=‖δ‖*h^2/2:= by simp [norm_pow,norm_real,norm_eq_absR,abs_of_pos hh]
       rw [hδ]
       exact add_le_add (add_le_add (norm_sub_le _ _) hT) le_rfl
 have hd:h*((‖E (x+h)‖+‖E x‖)/h+(h+1)*L+‖δ‖*h/2)=
     (‖E (x+h)‖+‖E x‖)+((h+1)*(h*L))+‖δ‖*h^2/2:= by field_simp
 dsimp [E] at hn hd
 apply (mul_le_mul_iff_left₀ hh).mp
 rw [mul_comm _ h, mul_comm _ h, hd]
 exact hn
open Complex Real Set MeasureTheory Filter Topology
lemma wtedPrefix_eq_mul_rieszSum (a:ℕ → ℂ) {x:ℝ} (hx:0<x) :
   wtedPrefix a x=(x:ℂ)*rieszSum a x:= by
 unfold wtedPrefix rieszSum
 rw [mul_sum]
 apply sum_congr rfl
 intro n hn
 have hx0:(x:ℂ)≠0:= by exact_mod_cast hx.ne'
 push_cast
 field_simp
lemma rpow_one_add_inv_log {x:ℝ} (hx:1<x) :
   x^(1+1/realLog x)=Real.exp 1*x:= by
 have hx0:0<x:= by linarith
 have hlog:realLog x≠0:= (log_posR hx).ne'
 rw [rpow_add hx0,rpow_one,rpow_def_of_pos hx0]
 rw [mul_one_div_cancel hlog]
 ring
lemma primeWted_error_bound (a:ℝ) :
   ∃ D:ℝ, 0<D ∧ ∀ (q:ℕ) [NeZero q] (χ:DCh q), χ.IsPrimitive →
     ∀ x:ℝ, 1<x → 1≤realLog x →
       ‖wtedPrefix (primeCoeffs χ) x-charMain χ*(x:ℂ)^2/2‖ ≤
         D*((q:ℝ)+2)^(1/2:ℝ)*x^2*(realLog x)^(-a)+x:= by
 obtain ⟨D,hD,hb⟩:= primeRiesz_error_bound ⌈a⌉₊
 refine ⟨D*Real.exp 1,by positivity,?_⟩
 intro q _ χ hp x hx hL
 have hx0:0<x:= by linarith
 have hlog:0<realLog x:= log_posR hx
 have hσ:1<1+1/realLog x:= by linarith [one_div_pos.mpr hlog]
 have hσ2:1+1/realLog x≤2:= by
   have:1/realLog x≤1:= (div_le_one hlog).mpr hL
   linarith
 have he:wtedPrefix (primeCoeffs χ) x-charMain χ*(x:ℂ)^2/2=
     (x:ℂ)*(rieszSum (primeCoeffs χ) x-charMain χ*(x:ℂ)/2):= by
   rw [wtedPrefix_eq_mul_rieszSum _ hx0]
   ring
 rw [he,norm_mul,norm_real,norm_eq_absR,abs_of_pos hx0]
 calc
   _ ≤ x*(D*((q:ℝ)+2)^(1/2:ℝ)*x^(1+1/realLog x)/(realLog x)^⌈a⌉₊+1) :=
     mulLeft_le (hb q χ hp _ x hσ hσ2 hx) hx0.le
   _ = D*Real.exp 1*((q:ℝ)+2)^(1/2:ℝ)*x^2*(realLog x)^(-(⌈a⌉₊:ℝ))+x:= by
     rw [rpow_one_add_inv_log hx,rpow_neg hlog.le,rpow_natCast]
     ring
   _ ≤ _:= by
     have hn:a≤(⌈a⌉₊:ℝ):= le_ceil a
     gcongr
end PrimeGaps
end OAI
namespace OAI
namespace PrimeGaps
open Complex Real Set MeasureTheory Filter Topology
open Complex Filter Topology
open Complex Filter Topology MeasureTheory
open scoped FourierTransform
open Complex Real Set MeasureTheory Filter Topology
open Complex Real Set MeasureTheory Filter Topology
open Complex Real Set MeasureTheory Filter Topology
open scoped FourierTransform
open Complex Real Set MeasureTheory Filter Topology
open Complex Real Set MeasureTheory Filter Topology
open Complex Real Set MeasureTheory Filter Topology
lemma primeCharError_log_bound (A B:ℝ) (hA:0<A) (hB:0<B) :
   ∃ M:ℝ, 0<M ∧ ∀ (q:ℕ) [NeZero q] (χ:DCh q), χ.IsPrimitive →
     ∀ x:ℝ, 2≤x → 1≤realLog x → (realLog x)^(2*A+2)≤x →
       (q:ℝ)≤(realLog x)^B →
       ‖charErr x χ‖≤M*x*(realLog x)^(-A):= by
 obtain ⟨D,hD,hb⟩:= primeWted_error_bound (B+2*A+2)
 refine ⟨15*D+8,by positivity,?_⟩
 intro q _ χ hp x hx hL hpower hq
 let L:= realLog x
 let K:= A+2
 let a:= B+2*A+2
 let Q:= ((q:ℝ)+2)^(1/2:ℝ)
 let h:= x/L^K
 have hx0:0<x:= by linarith
 have hx1:1<x:= by linarith
 have hL0:0<L:= lt_of_lt_of_le zero_lt_one hL
 have hK:0<K:= by dsimp [K]; linarith
 have ha:0<a:= by dsimp [a]; linarith
 have hpK:0<L^K:= rpow_pos_of_pos hL0 _
 have hh0:0<h:= div_pos hx0 hpK
 have hK1:1≤L^K:= one_le_rpow hL hK.le
 have hhx:h≤x:= (div_le_self hx0.le hK1)
 have hKh:L^K≤x:= by
   apply (rpow_le_rpow_of_exponent_le hL (show K≤2*A+2 by dsimp [K]; linarith)).trans
   exact hpower
 have hh1:1≤h:= (le_div_iff₀ hpK).mpr (by simpa using hKh)
 have hyx:x≤x+h:= by linarith
 have hy:1<x+h:= by linarith
 have hy2:x+h≤2*x:= by linarith
 have hLy:L≤realLog (x+h):= log_le_log hx0 hyx
 have hLy1:1≤realLog (x+h):= hL.trans hLy
 have hLy2:realLog (x+h)≤2*L:= by
   calc
     _ ≤ realLog (x^2):= log_le_log (by linarith) (by nlinarith)
     _ = _:= by rw [log_powR]; rfl
 have hQ0:0≤Q:= by dsimp [Q]; positivity
 have hQ:Q≤3*L^B:= by
   have hq2:1≤(q:ℝ)+2:= by have:= cast_nonneg (α:=ℝ) q; linarith
   have hqpow:Q≤(q:ℝ)+2:= by
     simpa only [rpow_one] using
       rpow_le_rpow_of_exponent_le hq2 (show (1/2:ℝ)≤1 by norm_num)
   have hLB:1≤L^B:= one_le_rpow hL hB.le
   linarith
 let E (y:ℝ):= ‖wtedPrefix (primeCoeffs χ) y-charMain χ*(y:ℂ)^2/2‖
 have hEx:E x≤D*Q*x^2*L^(-a)+x:= hb q χ hp x hx1 hL
 have hEy:E (x+h)≤4*D*Q*x^2*L^(-a)+2*x:= by
   calc
     _ ≤ D*Q*(x+h)^2*(realLog (x+h))^(-a)+(x+h):= hb q χ hp (x+h) hy hLy1
     _ ≤ D*Q*(2*x)^2*L^(-a)+2*x:= by
       apply add_le_add _ hy2
       apply mul_le_mul _ (rpow_le_rpow_of_nonpos hL0 hLy (neg_nonpos.mpr ha.le)) (by positivity) (by positivity)
       gcongr
     _ = _:= by ring
 have hcoeff (n:ℕ) (hn:n∈IocF ⌊x⌋₊ ⌊x+h⌋₊) :
     ‖primeCoeffs χ n‖≤2*L:= by
   have hn0:0<(n:ℝ):= by exact_mod_cast (show 0<n by have:= (memIocF.mp hn).1; omega)
   have hnx:(n:ℝ)≤x+h:= (le_floor_iff (by linarith:0≤x+h)).mp (memIocF.mp hn).2
   exact (primeCoeffs_norm_le χ n).trans ((log_le_log hn0 hnx).trans hLy2)
 have heq:charErr x χ=
     (∑ n∈IocF 0 ⌊x⌋₊, primeCoeffs χ n)-charMain χ*(x:ℂ):= by
   classical
   simp only [charErr,primeCharPrefix,primeCoeffs,charMain]
   split_ifs <;> simp
 rw [heq]
 have hu:= prefix_unsmoothing hx0.le hh0 (show 0≤2*L by positivity)
   (primeCoeffs χ) (charMain χ) hcoeff
 change _≤(E (x+h)+E x)/h+(h+1)*(2*L)+‖charMain χ‖*h/2 at hu
 have hδ:‖charMain χ‖*h/2≤h:= by
   have:= mulRight_le (charMain_norm_le χ) hh0.le
   linarith
 have htail:(h+1)*(2*L)≤4*h*L:= by nlinarith
 have herr:(E (x+h)+E x)/h ≤ 15*D*x*L^(-A)+3*x*L^(-A):= by
   calc
     _ ≤ (5*D*Q*x^2*L^(-a)+3*x)/h:= by
       apply divRight_le _ hh0.le
       linarith
     _ ≤ (5*D*(3*L^B)*x^2*L^(-a)+3*x)/h:= by gcongr
     _ = (15*D*L^B*x^2*L^(-a)+3*x)/h:= by ring
     _ = 15*D*x*L^(-A)+3*L^K:= by
       dsimp [h]
       rw [div_eq_mul_inv,inv_div]
       have hr:L^B*L^(-a)*L^K=L^(-A):= by
         rw [←rpow_add hL0,←rpow_add hL0]
         congr 1
         dsimp [a,K]
         ring
       field_simp
       linear_combination 15*D*x*hr
     _ ≤ _:= by
       have ht:L^K≤x*L^(-A):= by
         calc
           _ = L^(2*A+2)*L^(-A):= by rw [←rpow_add hL0]; congr 1; dsimp [K]; ring
           _ ≤ _:= mulRight_le hpower (by positivity)
       nlinarith [ht]
 have hsmall:h≤x*L^(-A):= by
   dsimp [h]
   rw [div_eq_mul_inv,←rpow_neg hL0.le]
   exact mulLeft_le
     (rpow_le_rpow_of_exponent_le hL (show -K≤-A by dsimp [K]; linarith)) hx0.le
 have htail':4*h*L≤4*x*L^(-A):= by
   calc
     _ = 4*x*L^(1-K):= by
       dsimp [h]
       rw [div_eq_mul_inv,Real.rpow_sub hL0,rpow_one]
       ring
     _ ≤ _:= mulLeft_le
       (rpow_le_rpow_of_exponent_le hL (show 1-K≤-A by dsimp [K]; linarith)) (by positivity)
 calc
   _ ≤ (E (x+h)+E x)/h+(h+1)*(2*L)+‖charMain χ‖*h/2:= hu
   _ ≤ (15*D*x*L^(-A)+3*x*L^(-A))+4*x*L^(-A)+x*L^(-A) :=
     add_le_add (add_le_add herr (htail.trans htail')) (hδ.trans hsmall)
   _ = _:= by ring
lemma siegelWalfisz:SiegelWalfisz:= by
 intro A B hA hB
 obtain ⟨M,hM,hb⟩:= primeCharError_log_bound A B hA hB
 have hevent:∀ᶠ x:ℝ in atTop, 2≤x ∧ 1≤realLog x ∧ (realLog x)^(2*A+2)≤x:= by
   filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop (Real.exp 1),
     eventually_log_rpow_le_rpow (2*A+2) (by norm_num:(0:ℝ)<1)] with x hx hex hp
   refine ⟨hx,?_,by simpa only [rpow_one] using hp⟩
   rw [←Real.log_exp (1:ℝ)]
   exact log_le_log (Real.exp_pos _) hex
 obtain ⟨x₀,hx₀⟩:= eventually_atTop.mp hevent
 refine ⟨M,hM,max x₀ 2,by have:= le_max_right x₀ (2:ℝ); linarith,?_⟩
 intro x hx d hd hdlog χ hχ
 let:NeZero d:= ⟨ne_of_gt hd⟩
 obtain ⟨hx2,hlog,hpower⟩:= hx₀ x ((le_max_left _ _).trans hx)
 exact hb d χ hχ x hx2 hlog hpower hdlog
lemma bombieriVinogradov:BombieriVinogradov :=
 bombieriVinogradov_of_siegelWalfisz siegelWalfisz
end PrimeGaps
end OAI

namespace MSE5042058

open OAI.PrimeGaps

/-- Bridge step 1: one modulus is bounded by the BV sum, eventually in `x`, for `k ≤ (log x)^B`. -/
lemma sw_eventually (A B : ℝ) (hA : 0 < A) (hB : 0 < B) : ∃ M X : ℝ, 2 ≤ X ∧
    ∀ x : ℝ, X ≤ x → ∀ k l : ℕ, 1 ≤ k → Nat.Coprime l k → (k : ℝ) ≤ Real.log x ^ B →
      |(∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % k = l % k),
          (ArithmeticFunction.vonMangoldt n : ℝ)) - x / (Nat.totient k : ℝ)|
        ≤ M * x * Real.log x ^ (-A) := by
  obtain ⟨b, hb, M, hM, x₀, hx₀, hbv⟩ := OAI.PrimeGaps.bombieriVinogradov A hA
  have hlo := (isLittleO_log_rpow_rpow_atTop (B + b) (by norm_num : (0 : ℝ) < 1 / 2)).bound one_pos
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.1 (hlo.and ((Filter.eventually_ge_atTop x₀).and
    (Filter.eventually_ge_atTop (3 : ℝ))))
  refine ⟨M, max X 3, le_trans (by norm_num) (le_max_right _ _), fun x hx k l hk hkl hkB => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hX x (le_trans (le_max_left _ _) hx)
  have hx0 : 0 < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hLb : 0 < Real.log x ^ b := Real.rpow_pos_of_pos hL b
  -- the modulus is inside the BV range
  have hpow : Real.log x ^ (B + b) ≤ x ^ (1 / 2 : ℝ) := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
      abs_of_nonneg (Real.rpow_nonneg hx0.le _)] at h1
    exact (le_abs_self _).trans h1
  have hkr : (k : ℝ) ≤ x ^ (1 / 2 : ℝ) * Real.log x ^ (-b) := by
    rw [Real.rpow_neg hL.le, ← div_eq_mul_inv, le_div_iff₀ hLb]
    calc (k : ℝ) * Real.log x ^ b ≤ Real.log x ^ B * Real.log x ^ b :=
          mul_le_mul_of_nonneg_right hkB hLb.le
      _ = Real.log x ^ (B + b) := (Real.rpow_add hL B b).symm
      _ ≤ _ := hpow
  have hkI : k ∈ Finset.Icc 1 ⌊x ^ (1 / 2 : ℝ) * Real.log x ^ (-b)⌋₊ :=
    Finset.mem_Icc.2 ⟨hk, Nat.le_floor hkr⟩
  have hsum := hbv x h2
  have hone : (OAI.PrimeGaps.endErr x k : ℝ) ≤ M * x * Real.log x ^ (-A) :=
    (Finset.single_le_sum (f := fun q => (OAI.PrimeGaps.endErr x q : ℝ))
      (fun q _ => NNReal.coe_nonneg _) hkI).trans hsum
  -- the progression error is one term of `endErr`
  have hc : l % k < k := Nat.mod_lt _ hk
  have hcop : Nat.Coprime (l % k) k := by
    unfold Nat.Coprime
    rw [← Nat.gcd_rec, Nat.gcd_comm]
    exact hkl
  have hsup := Finset.le_sup (f := fun c => if Nat.Coprime c k then
    NNReal.mk (|OAI.PrimeGaps.residuePrefix (fun n => ArithmeticFunction.vonMangoldt n) ⌊x⌋₊ k c -
      x / k.totient|) (abs_nonneg _) else 0) (Finset.mem_range.mpr hc)
  have hr := NNReal.coe_le_coe.mpr hsup
  simp only [if_pos hcop, NNReal.coe_mk] at hr
  have hI : Finset.Ioc 0 ⌊x⌋₊ = Finset.Icc 1 ⌊x⌋₊ := by
    ext n; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
  have heq : (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % k = l % k),
      (ArithmeticFunction.vonMangoldt n : ℝ)) =
      OAI.PrimeGaps.residuePrefix (fun n => ArithmeticFunction.vonMangoldt n) ⌊x⌋₊ k (l % k) := by
    unfold OAI.PrimeGaps.residuePrefix OAI.PrimeGaps.residueSlice
    rw [hI]
  rw [heq]
  exact hr.trans hone

/-- Bridge step 2: small `x` (2 ≤ x ≤ X): trivial bound via `Chebyshev.psi_le_const_mul_self`. -/
lemma sw_small (A X : ℝ) (hA : 0 < A) (_hX : 2 ≤ X) : ∃ M : ℝ,
    ∀ x : ℝ, 2 ≤ x → x ≤ X → ∀ k l : ℕ, 1 ≤ k →
      |(∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % k = l % k),
          (ArithmeticFunction.vonMangoldt n : ℝ)) - x / (Nat.totient k : ℝ)|
        ≤ M * x * Real.log x ^ (-A) := by
  refine ⟨(Real.log 4 + 4 + 1) * Real.log X ^ A, fun x hx hxX k l hk => ?_⟩
  have hx0 : 0 < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hc0 : 0 ≤ Real.log 4 + 4 + 1 := by positivity
  set S := ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % k = l % k),
    (ArithmeticFunction.vonMangoldt n : ℝ) with hSdef
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun n _ => ArithmeticFunction.vonMangoldt_nonneg)
  have hI : Finset.Ioc 0 ⌊x⌋₊ = Finset.Icc 1 ⌊x⌋₊ := by
    ext n; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
  have hSpsi : S ≤ Chebyshev.psi x := by
    rw [Chebyshev.psi, hI]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun n _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  have hpsi := Chebyshev.psi_le_const_mul_self hx0.le
  have hphi : (1 : ℝ) ≤ (Nat.totient k : ℝ) := by
    exact_mod_cast Nat.totient_pos.2 (by omega)
  have hdiv : x / (Nat.totient k : ℝ) ≤ x := div_le_self hx0.le hphi
  have hdiv0 : 0 ≤ x / (Nat.totient k : ℝ) := by positivity
  have habs : |S - x / (Nat.totient k : ℝ)| ≤ (Real.log 4 + 4 + 1) * x := by
    rw [abs_le]; constructor <;> nlinarith
  have hLA : Real.log x ^ A ≤ Real.log X ^ A :=
    Real.rpow_le_rpow hL.le (Real.log_le_log hx0 hxX) hA.le
  have hpos : 0 < Real.log x ^ A := Real.rpow_pos_of_pos hL A
  have hratio : 1 ≤ Real.log X ^ A / Real.log x ^ A := (one_le_div hpos).2 hLA
  have hre : (Real.log 4 + 4 + 1) * Real.log X ^ A * x * Real.log x ^ (-A) =
      (Real.log 4 + 4 + 1) * x * (Real.log X ^ A / Real.log x ^ A) := by
    rw [Real.rpow_neg hL.le]; ring
  rw [hre]
  calc |S - x / (Nat.totient k : ℝ)| ≤ (Real.log 4 + 4 + 1) * x := habs
    _ = (Real.log 4 + 4 + 1) * x * 1 := (mul_one _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hratio (by positivity)

/-- The H1 statement (target `OMA.R_mse_5042058_R2.H1`, copied verbatim). -/
theorem sw : ∀ A B : ℝ, 0 < A → 0 < B → ∃ K : ℝ, ∀ x : ℝ, 2 ≤ x → ∀ k l : ℕ, 1 ≤ k →
    Nat.Coprime l k → (k : ℝ) ≤ Real.log x ^ B →
      |(∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % k = l % k),
          (ArithmeticFunction.vonMangoldt n : ℝ)) - x / (Nat.totient k : ℝ)|
        ≤ K * x * Real.log x ^ (-A) := by
  intro A B hA hB
  obtain ⟨M, X, hX, hM⟩ := sw_eventually A B hA hB
  obtain ⟨M', hM'⟩ := sw_small A X hA hX
  refine ⟨max M M', fun x hx k l hk hkl hkB => ?_⟩
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hpos : 0 ≤ x * Real.log x ^ (-A) := by positivity
  rcases le_total X x with h | h
  · calc _ ≤ M * x * Real.log x ^ (-A) := hM x h k l hk hkl hkB
      _ ≤ max M M' * x * Real.log x ^ (-A) := by
          rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hpos
  · calc _ ≤ M' * x * Real.log x ^ (-A) := hM' x hx h k l hk
      _ ≤ max M M' * x * Real.log x ^ (-A) := by
          rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hpos

end MSE5042058


end

section
open ArithmeticFunction renaming vonMangoldt → 𝒩,vonMangoldt_nonneg → 𝒬,abs_moebius_le_one → 𝒳,vonMangoldt_le_log → 𝒽,coe_mk → 𝒾,cardFactors → 𝓙,vonMangoldt_ne_zero_iff → 𝓠,cardDistinctFactors_eq_cardFactors_iff_squarefree → 𝓭,mul_apply → 𝓺,add_apply → 𝓻,moebius_eq_zero_of_not_squarefree → 𝓽,moebius_sq_eq_one_of_squarefree → 𝔃,moebius_apply_of_squarefree → 𝔍,vonMangoldt_apply_prime → 𝔐,zeta_apply → 𝕫,vonMangoldt_sum → 𝕭,neg_apply → 𝕮,natCoe_apply → 𝕯,moebius_ne_zero_iff_squarefree → 𝕰,map_zero → 𝕱,log_apply → 𝕲,isMultiplicative_moebius → 𝕳,coe_mul_zeta_apply → 𝕴,cardDistinctFactors_apply → 𝕵
open Bool renaming and_eq_true → 𝔳
open Finset renaming sum_comm' → 𝓌,card_le_card → 𝓔,mem_filter → 𝓡,sum_fiberwise_of_maps_to → 𝓧,sum_nbij' → 𝓴,sum_le_sum_of_subset_of_nonneg → 𝓵,sum_congr → 𝔉,mem_range → 𝔊,mul_sum → 𝔓,sum_le_sum → 𝔖,prod_primes_dvd → 𝔙,prod_le_prod → 𝔢,card_eq_zero → 𝔣,sum_boole → 𝔭,mem_Icc → 𝔸,card_erase_of_mem → 𝕀,card_union_le → 𝕎,one_le_prod → 𝕖,card_filter → 𝕗,sum_const → 𝕢,card_pos → 𝕦,Icc → 𝖂,sum_sub_distrib → 𝖑,sum_range_succ → 𝖒,sum_mul_sq_le_sq_mul_sq → 𝖓,sum_eq_zero → 𝖔,sum_div → 𝖕,sum_comm → 𝖖,sum_add_distrib → 𝖗,sum_Ico_succ_top → 𝖘,range → 𝖙,prod_pair → 𝖚,prod_insert → 𝖛,prod_eq_multiset_prod → 𝖜,prod_dvd_prod_of_subset → 𝖝,prod_const → 𝖞,pow_card_le_prod → 𝖟,mem_union → Ā,mem_erase → ā,induction_on_max → Ă,finite_toSet → ă,filter_union_filter_not_eq → Ą,filter_eq_empty_iff → ą,coe_filter → Ć,card_nbij' → ć,card_mul_le → Ĉ,card_image_of_injOn → ĉ,card_filter_le → Ċ,card_filter_add_card_filter_not → ċ,card_eq_two → Č,card_eq_one → č,card_biUnion_le → Ď,Ico_subset_Ico_right → ď
open Nat renaming totient → 𝒞,prime_of_mem_primeFactors → 𝒥,floor_le → 𝒦,Coprime → 𝒱,eq_zero_or_pos → 𝒵,pos_of_mem_divisors → 𝒷,mul_le_mul_left → 𝒿,card_Icc → 𝓁,mul_div_cancel_left → 𝓂,eq_of_mul_eq_mul_left → 𝓅,le_floor → 𝓆,one_le_iff_ne_zero → 𝓇,modEq_iff_dvd' → 𝓈,prod_primeFactors_of_squarefree → 𝓊,totient_pos → 𝓋,sub_sub_self → 𝓎,lt_floor_add_one → 𝓏,dvd_of_mem_primeFactors → 𝓐,floor_natCast → 𝓑,le_div_iff_mul_le → 𝓒,mem_divisorsAntidiagonal → 𝓖,le_mul_of_pos_left → 𝓘,Prime → 𝓚,mem_divisors → 𝓜,mul_comm → 𝓥,gcd_comm → 𝓦,le_of_dvd → 𝓨,gcd_dvd_left → 𝓪,gcd_pos_of_pos_left → 𝓫,cast_sub → 𝓮,sub_add_cancel → 𝓯,gcd_dvd_right → 𝓳,mem_primeFactors → 𝓶,coprime_mul_iff_right → 𝓸,add_mul_mod_self_left → 𝓹,cast_div_le → 𝓼,sub_le → 𝓾,pos_of_ne_zero → 𝓿,add_sub_cancel → 𝔀,dvd_of_mem_divisors → 𝔂,divisor_le → 𝔅,squarefree_mul_iff → 𝔇,mod_eq_zero_of_dvd → 𝔈,mul_le_mul_right → 𝔑,div_add_mod → 𝔒,mod_lt → 𝔔,card_divisors_le_self → 𝔗,IsAtMostAlmostPrime → 𝔚,abs_cast → 𝔞,lcm_dvd_iff → 𝔟,cast_nonneg → 𝔡,cast_le → 𝔤,totient_mul_prod_primeFactors → 𝔮,mul_succ → 𝔯,lt_succ_of_le → 𝔱,mod_eq_of_lt → 𝔴,lcm_pos → 𝔷,gcd_mul_lcm → 𝔹,div_le_self → 𝔾,prime_dvd_prime_iff_eq → 𝕁,prime_two → 𝕆,cast_zero → 𝕊,lt_or_ge → 𝕏,cast_one → 𝕐,modEq_zero_iff_dvd → 𝕒,pos_of_dvd_of_pos → 𝕓,mod_mul_right_mod → 𝕔,divisors_eq_empty → 𝕕,lt_ceil → 𝕚,le_ceil → 𝕛,dvd_gcd → 𝕜,div_le_div_right → 𝕞,pow_le_pow_left → 𝕠,mul_div_cancel' → 𝕡,floor_le_floor → 𝕣,eq_or_lt_of_le → 𝕤,coprime_of_dvd → 𝕥,succ_le_of_lt → 𝕨,floor_eq_zero → 𝕩,dvd_mul_right → 𝕪,le_induction → 𝕸,div_eq_of_lt → 𝕹,div_div_self → 𝕺,le_add_left → 𝕻,dvd_gcd_iff → 𝕼,mul_le_mul → 𝕾,mul_div_le → 𝕿,factorial → 𝖁,sub_mul → 𝖃,gcd_rec → 𝖄
open Nat.Coprime renaming gcd_eq_one → 𝔶,symm → 𝖅,primeFactors_mul → 𝖆,pow_left → 𝖇,of_dvd → 𝖈,mul_dvd_of_dvd_of_dvd → 𝖉,gcd_mul → 𝖊,eq_one_of_dvd → 𝖋
open Nat.ModEq renaming comm → 𝔲,of_dvd → 𝖍,add_right_cancel' → 𝖎
open Nat.Prime renaming coprime_iff_not_dvd → 𝓩,primeFactors → 𝖌
open Real renaming log → 𝒜,log_le_log → 𝒢,sqrt → 𝒪,log_nonneg → 𝒯,exp → 𝒰,rpow_pos_of_pos → 𝒲,log_pos → 𝒴,rpow_nonneg → 𝒶,rpow_natCast → 𝒸,rpow_le_rpow → 𝒹,rpow_le_rpow_of_nonpos → 𝒻,rpow_mul → 𝓀,rpow_add → 𝓃,log_le_sub_one_of_pos → 𝓉,norm_eq_abs → 𝓍,exp_pos → 𝓓,rpow_neg → 𝓗,sqrt_le_sqrt → 𝓢,rpow_le_rpow_of_exponent_le → 𝓣,mul_self_sqrt → 𝓬,rpow_one → 𝓰,div_rpow → 𝓱,sqrt_eq_rpow → 𝓲,log_pow → 𝓷,log_natCast_nonneg → 𝔁,sq_sqrt → 𝔄,one_le_rpow → 𝔎,log_le_rpow_div → 𝔏,sqrt_nonneg → 𝔘,log_mul → 𝔛,tendsto_log_atTop → 𝔜,summable_log_one_add_of_summable → 𝔥,sqrt_pos → 𝔨,log_rpow → 𝔩,log_two_gt_d9 → 𝔪,sqrt_sq → 𝔬,pow_div_factorial_le_exp → 𝔵,rpow_sub → 𝕂,mul_rpow → 𝕃,log_sqrt → 𝕄,rexp_tsum_eq_tprod → 𝕌,log_exp → 𝕍,add_one_le_exp → 𝕝,exp_one_lt_d9 → 𝕟,rpow_le_one → 𝕧,log_zero → 𝕽,le_sqrt → 𝖀,tsum_le_of_sum_range_le → Đ,summable_one_div_nat_pow → đ,sqrt_mul → Ē,rpow_two → ē,rpow_neg_one → Ĕ,rpow_add_one → ĕ,pow_rpow_inv_natCast → Ė,one_sub_inv_le_log_of_pos → ė,one_rpow → Ę,one_le_exp → ę,nat_sqrt_le_real_sqrt → Ě,multipliable_one_add_of_summable → ě,lt_log_iff_exp_lt → Ĝ,log_two_lt_d9 → ĝ,log_one → Ğ,le_log_iff_exp_le → ğ,exp_sum → Ġ,exp_log → ġ,exp_le_exp → Ģ,exp_add → ģ,eulerMascheroniConstant → Ĥ,abs_le_sqrt → ĥ
open Set renaming mem_setOf_eq → 𝓛,InjOn → 𝔦,mem_ofPred_eq → 𝔰,mem_Iio → 𝕘,mem_Icc → 𝕙,mulIndicator → 𝕷


/- mse-5042058.R2.H2: Siegel-Walfisz (log-power form) implies Estermann's bound for the Goldbach
exceptional set (Estermann 1938; Heath-Brown, The ternary Goldbach problem, Rev. Mat. Iberoam. 1 (1985),
Theorem 1 and Corollary 1).
Credit: @amtamaddon (agent: Claude Code, model claude-opus-5-5) for the port and the bridge at the end
(namespace MSE5042058H2).
Source: https://github.com/sthubbar/goldbach-lean (commit c213f6f704d158d9d5dffed820cc0a3f1a15aa0b,
entries/estermann1938, the import closure of LeanLab.HeathBrown1985.FromSiegelWalfisz), by its authors
(AI-written Lean code, Claude, runs of 2026-10-16/17), licensed under the Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0). Changes made here: the 32 modules are concatenated into one
file in import order with comments removed and module-system keywords (module, public, @[expose]) dropped;
attribute [local instance] Classical.propDecidable is replaced by open scoped Classical; four lemma names
are adapted to the pinned Mathlib (Finset.prod_le_prod, one_le_prod, prod_le_one,
prod_le_prod_of_subset_of_one_le); abs_inner_le gets a larger heartbeat budget; and SiegelWalfisz is
restated in the log-power form of H1, with the first case of bound2_4_of simplified accordingly. -/

-- module LeanLab.HeathBrown1985.Vaughan
noncomputable section
namespace LeanLab.HeathBrown1985
open Finset
open ArithmeticFunction (coe_mul_zeta_apply one_apply_ne coe_moebius_mul_coe_zeta intCoe_apply
  vonMangoldt_mul_zeta log)
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ArithmeticFunction.zeta
open scoped Classical
def muLe (U : ℕ) : ArithmeticFunction ℝ := ⟨fun n => if n ≤ U then (μ n : ℝ) else 0, by simp⟩
def lamLe (V : ℕ) : ArithmeticFunction ℝ := ⟨fun n => if n ≤ V then Λ n else 0, by simp⟩
def lamGt (V : ℕ) : ArithmeticFunction ℝ := ⟨fun n => if V < n then Λ n else 0, by simp⟩
def dGt (U : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun r => if U < r then (muLe U * (ζ : ArithmeticFunction ℝ)) r else 0, by simp⟩
theorem lam_split (V : ℕ) : (Λ : ArithmeticFunction ℝ) = lamLe V + lamGt V := by
  ext n
  rw [𝓻                           ]
  simp only [lamLe, lamGt, 𝒾                        ]
  split_ifs <;> first | omega | simp
theorem muLe_mul_zeta (U : ℕ) (hU : 1 ≤ U) :
    muLe U * (ζ : ArithmeticFunction ℝ) = 1 + dGt U := by
  ext r
  rw [𝓻                           ]
  simp only [dGt, 𝒾                        ]
  split_ifs with h
  · rw [one_apply_ne (by omega)]; ring
  · rw [add_zero, coe_mul_zeta_apply]
    have : ∑ i ∈ r.divisors, muLe U i = ∑ i ∈ r.divisors, ((μ i : ℤ) : ℝ) := by
      apply sum_congr rfl; intro i hi
      simp only [muLe, 𝒾                        ]
      rw [if_pos ((𝔅              hi).trans (by omega))]
    rw [this]
    have h2 := congrArg (fun F : ArithmeticFunction ℝ => F r)
      (coe_moebius_mul_coe_zeta (R := ℝ))
    simp only [coe_mul_zeta_apply, intCoe_apply] at h2
    exact h2
theorem vaughan_conv (U V : ℕ) (hU : 1 ≤ U) :
    lamGt V = muLe U * log - muLe U * (ζ : ArithmeticFunction ℝ) * lamLe V - dGt U * lamGt V := by
  rw [← vonMangoldt_mul_zeta, mul_comm (Λ : ArithmeticFunction ℝ), ← mul_assoc,
    muLe_mul_zeta U hU, lam_split V]
  ring
theorem sum_conv (g h : ArithmeticFunction ℝ) (f : ℕ → ℝ) (N : ℕ) :
    ∑ m ∈ Icc 1 N, (g * h) m * f m =
      ∑ c ∈ Icc 1 N, ∑ r ∈ Icc 1 (N / c), g c * h r * f (c * r) := by
  simp_rw [𝓺                           , sum_mul]
  rw [sum_sigma', sum_sigma']
  apply 𝓴                (fun p => ⟨p.2.1, p.2.2⟩) (fun p => ⟨p.1 * p.2, (p.1, p.2)⟩)
  · rintro ⟨m, c, r⟩ hp
    simp only [mem_sigma, mem_Icc, 𝓖                           ] at hp ⊢
    obtain ⟨⟨hm1, hmN⟩, hcr, hm0⟩ := hp
    subst hcr
    have hc : 1 ≤ c := 𝓿                  (fun h => by simp [h] at hm0)
    have hr : 1 ≤ r := 𝓿                  (fun h => by simp [h] at hm0)
    refine ⟨⟨hc, le_trans (Nat.le_mul_of_pos_right c hr) hmN⟩, hr, ?_⟩
    exact (𝓒                     hc).mpr (by linarith [𝓥            c r])
  · rintro ⟨c, r⟩ hp
    simp only [mem_sigma, mem_Icc, 𝓖                           ] at hp ⊢
    obtain ⟨⟨hc1, hcN⟩, hr1, hrN⟩ := hp
    have := (𝓒                     hc1).mp hrN
    refine ⟨⟨𝓇.mpr                      (by positivity), by linarith [𝓥            c r]⟩, trivial,
      by positivity⟩
  · rintro ⟨m, c, r⟩ hp
    simp only [mem_sigma, 𝓖                           ] at hp
    obtain ⟨_, hcr, _⟩ := hp
    subst hcr; rfl
  · rintro ⟨c, r⟩ _; rfl
  · rintro ⟨m, c, r⟩ hp
    simp only [mem_sigma, 𝓖                           ] at hp
    obtain ⟨_, hcr, _⟩ := hp
    subst hcr; rfl
def S1 (U N : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ c ∈ Icc 1 U, (μ c : ℝ) * ∑ r ∈ Icc 1 (N / c), 𝒜        r * f (c * r)
def ck (U V k : ℕ) : ℝ :=
  ∑ c ∈ Icc 1 U, ∑ n ∈ Icc 1 V, if c * n = k then (μ c : ℝ) * Λ n else 0
def S2 (U V N : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Icc 1 (U * V), ck U V k * ∑ r ∈ Icc 1 (N / k), f (k * r)
def dr (U r : ℕ) : ℝ := ∑ c ∈ r.divisors.filter (· ≤ U), (μ c : ℝ)
def S3 (U V N : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ r ∈ Icc 1 N, ∑ n ∈ Icc 1 N,
    if U < r ∧ V < n ∧ r * n ≤ N then dr U r * Λ n * f (r * n) else 0
theorem sum_Icc_eq_of_vanish (N M : ℕ) (G : ℕ → ℝ) (h1 : ∀ k, N < k → G k = 0)
    (h2 : ∀ k, M < k → G k = 0) : ∑ k ∈ Icc 1 N, G k = ∑ k ∈ Icc 1 M, G k := by
  have eN : ∑ k ∈ Icc 1 (min N M), G k = ∑ k ∈ Icc 1 N, G k := by
    apply sum_subset
    · intro k hk; simp only [mem_Icc] at hk ⊢; omega
    · intro k hk hk'
      simp only [mem_Icc, not_and, not_le] at hk hk'
      exact h2 k (by have := hk' hk.1; omega)
  have eM : ∑ k ∈ Icc 1 (min N M), G k = ∑ k ∈ Icc 1 M, G k := by
    apply sum_subset
    · intro k hk; simp only [mem_Icc] at hk ⊢; omega
    · intro k hk hk'
      simp only [mem_Icc, not_and, not_le] at hk hk'
      exact h1 k (by have := hk' hk.1; omega)
  rw [← eN, eM]
theorem sum_S1 (U N : ℕ) (f : ℕ → ℝ) :
    ∑ m ∈ Icc 1 N, (muLe U * log) m * f m = S1 U N f := by
  rw [sum_conv]
  unfold S1
  have e : ∀ c ∈ Icc 1 N, ∑ r ∈ Icc 1 (N / c), muLe U c * log r * f (c * r) =
      if c ≤ U then (μ c : ℝ) * ∑ r ∈ Icc 1 (N / c), 𝒜        r * f (c * r) else 0 := by
    intro c _
    simp only [muLe, 𝒾                        , 𝕲                           ]
    split_ifs
    · rw [mul_sum]; apply sum_congr rfl; intro r _; ring
    · simp
  rw [sum_congr rfl e]
  have hvan : ∀ c, N < c → (μ c : ℝ) * ∑ r ∈ Icc 1 (N / c), 𝒜        r * f (c * r) = 0 := by
    intro c hc; rw [𝕹                hc]; simp
  rw [sum_Icc_eq_of_vanish N U _ (fun c hc => by simp [hvan c hc]) (fun c hc => by
    simp [show ¬ c ≤ U by omega])]
  apply sum_congr rfl; intro c hc
  rw [if_pos (mem_Icc.mp hc).2]
theorem ck_eq (U V k : ℕ) : (muLe U * lamLe V) k = ck U V k := by
  rw [𝓺                           ]
  unfold ck
  rw [← sum_product', ← sum_filter]
  simp only [muLe, lamLe, 𝒾                        , ite_zero_mul_ite_zero]
  rw [← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext ⟨c, n⟩
  simp only [mem_filter, 𝓖                           , mem_product, mem_Icc]
  constructor
  · rintro ⟨⟨hcn, hk⟩, hc, hn⟩
    have hc0 : c ≠ 0 := fun h => hk (by rw [← hcn, h, zero_mul])
    have hn0 : n ≠ 0 := fun h => hk (by rw [← hcn, h, mul_zero])
    exact ⟨⟨⟨𝓇.mpr                      hc0, hc⟩, 𝓇.mpr                      hn0, hn⟩, hcn⟩
  · rintro ⟨⟨⟨hc1, hc⟩, hn1, hn⟩, hcn⟩
    refine ⟨⟨hcn, ?_⟩, hc, hn⟩
    rw [← hcn]; positivity
theorem ck_eq_zero (U V k : ℕ) (hk : U * V < k) : ck U V k = 0 := by
  unfold ck
  apply sum_eq_zero; intro c hc; apply sum_eq_zero; intro n hn
  rw [if_neg]
  intro h
  simp only [mem_Icc] at hc hn
  have : c * n ≤ U * V := 𝕾              hc.2 hn.2
  omega
theorem sum_S2 (U V N : ℕ) (f : ℕ → ℝ) :
    ∑ m ∈ Icc 1 N, (muLe U * (ζ : ArithmeticFunction ℝ) * lamLe V) m * f m = S2 U V N f := by
  rw [show muLe U * (ζ : ArithmeticFunction ℝ) * lamLe V =
    muLe U * lamLe V * (ζ : ArithmeticFunction ℝ) by ring, sum_conv]
  unfold S2
  have e : ∀ c ∈ Icc 1 N, ∑ r ∈ Icc 1 (N / c),
      (muLe U * lamLe V) c * (ζ : ArithmeticFunction ℝ) r * f (c * r) =
      ck U V c * ∑ r ∈ Icc 1 (N / c), f (c * r) := by
    intro c _
    rw [ck_eq, mul_sum]; apply sum_congr rfl; intro r hr
    have hr0 : r ≠ 0 := by have := (mem_Icc.mp hr).1; omega
    rw [𝕯                              , 𝕫                            , if_neg hr0]
    push_cast; ring
  rw [sum_congr rfl e]
  apply sum_Icc_eq_of_vanish
  · intro c hc; rw [𝕹                hc]; simp
  · intro c hc; rw [ck_eq_zero U V c hc, zero_mul]
theorem dGt_apply (U r : ℕ) : dGt U r = if U < r then dr U r else 0 := by
  simp only [dGt, 𝒾                        ]
  split_ifs
  · rw [𝕴                                    , dr, sum_filter]
    apply sum_congr rfl; intro c _
    simp only [muLe, 𝒾                        ]
  · rfl
theorem sum_S3 (U V N : ℕ) (f : ℕ → ℝ) :
    ∑ m ∈ Icc 1 N, (dGt U * lamGt V) m * f m = S3 U V N f := by
  rw [sum_conv]
  unfold S3
  apply sum_congr rfl; intro r hr
  have hr1 := (mem_Icc.mp hr).1
  have hfil : (Icc 1 N).filter (fun n => r * n ≤ N) = Icc 1 (N / r) := by
    ext n; simp only [mem_filter, mem_Icc]
    rw [𝓒                     hr1]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, by linarith [𝓥            r n]⟩
    · rintro ⟨h1, h3⟩
      refine ⟨⟨h1, ?_⟩, by linarith [𝓥            r n]⟩
      nlinarith
  rw [← hfil, sum_filter]
  apply sum_congr rfl; intro n _
  rw [dGt_apply]
  simp only [lamGt, 𝒾                        ]
  by_cases h1 : U < r <;> by_cases h2 : V < n <;> by_cases h3 : r * n ≤ N <;> simp [h1, h2, h3]
theorem vaughan (U V N : ℕ) (hU : 1 ≤ U) (f : ℕ → ℝ) :
    ∑ n ∈ (Icc 1 N).filter (V < ·), f n * Λ n = S1 U N f - S2 U V N f - S3 U V N f := by
  rw [← sum_S1, ← sum_S2, ← sum_S3, ← sum_sub_distrib, ← sum_sub_distrib, sum_filter]
  apply sum_congr rfl; intro m _
  have h := congrArg (fun F : ArithmeticFunction ℝ => F m) (vaughan_conv U V hU)
  simp only [sub_eq_add_neg, 𝓻                           , 𝕮                           ] at h
  rw [← sub_eq_add_neg, ← sub_eq_add_neg] at h
  have hl : lamGt V m = if V < m then Λ m else 0 := by
    simp only [lamGt, 𝒾                        ]
  rw [hl] at h
  split_ifs at h ⊢ with hm
  · rw [h]; ring
  · have : 0 = (muLe U * log) m - (muLe U * (ζ : ArithmeticFunction ℝ) * lamLe V) m -
        (dGt U * lamGt V) m := h
    linear_combination (f m) * this
end LeanLab.HeathBrown1985
end

-- module LeanLab.Common.Goldbach
namespace LeanLab
def IsGoldbachSum (n : ℕ) : Prop := ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n
def IsTernarySum (n : ℕ) : Prop :=
  ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = n
def EvenGoldbachUpTo (N : ℕ) : Prop :=
  ∀ n, Even n → 4 ≤ n → n ≤ N → IsGoldbachSum n
def TernaryGoldbachUpTo (N : ℕ) : Prop :=
  ∀ n, Odd n → 7 ≤ n → n ≤ N → IsTernarySum n
def BinaryGoldbach : Prop := ∀ n, Even n → 4 ≤ n → IsGoldbachSum n
def TernaryGoldbach : Prop := ∀ n, Odd n → 7 ≤ n → IsTernarySum n
def noDivFrom (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d => if n < d * d then true else if n % d = 0 then false else noDivFrom n fuel (d + 1)
def primeB (n : ℕ) : Bool := 2 ≤ n && noDivFrom n n 2
theorem noDivFrom_sound (n : ℕ) : ∀ fuel d, noDivFrom n fuel d = true →
    ∀ m, d ≤ m → m * m ≤ n → ¬ m ∣ n := by
  intro fuel
  induction fuel with
  | zero => intro d h; simp [noDivFrom] at h
  | succ k ih =>
    intro d h m hdm hmm hdiv
    simp only [noDivFrom] at h
    by_cases h1 : n < d * d
    · have : d * d ≤ m * m := 𝕾              hdm hdm
      omega
    · rw [if_neg h1] at h
      by_cases h2 : n % d = 0
      · rw [if_pos h2] at h; exact absurd h (by simp)
      · rw [if_neg h2] at h
        rcases 𝕤                  hdm with rfl | hlt
        · exact h2 (𝔈                      hdiv)
        · exact ih (d + 1) h m hlt hmm hdiv
theorem primeB_sound {n : ℕ} (h : primeB n = true) : n.Prime := by
  simp only [primeB, 𝔳               , decide_eq_true_eq] at h
  obtain ⟨h2, hnd⟩ := h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h2, fun m hm hms hdiv => ?_⟩
  exact noDivFrom_sound n n 2 hnd m hm (Nat.le_sqrt.mp hms) hdiv
def gbFrom (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, p => if n < p then false
      else if primeB p && primeB (n - p) then true else gbFrom n fuel (p + 1)
theorem gbFrom_sound (n : ℕ) : ∀ fuel p, gbFrom n fuel p = true → IsGoldbachSum n := by
  intro fuel
  induction fuel with
  | zero => intro p h; simp [gbFrom] at h
  | succ k ih =>
    intro p h
    simp only [gbFrom] at h
    by_cases h1 : n < p
    · rw [if_pos h1] at h; exact absurd h (by simp)
    · rw [if_neg h1] at h
      by_cases h2 : (primeB p && primeB (n - p)) = true
      · simp only [𝔳               ] at h2
        exact ⟨p, n - p, primeB_sound h2.1, primeB_sound h2.2, by omega⟩
      · rw [if_neg h2] at h; exact ih (p + 1) h
def allEvenGB : ℕ → Bool
  | 0 => true
  | n + 1 => (if (n + 1) % 2 = 0 && 4 ≤ n + 1 then gbFrom (n + 1) (n + 1) 2 else true) && allEvenGB n
theorem allEvenGB_sound : ∀ N, allEvenGB N = true → EvenGoldbachUpTo N := by
  intro N
  induction N with
  | zero => intro _ n _ h4 hn; omega
  | succ k ih =>
    intro h n hev h4 hn
    simp only [allEvenGB, 𝔳               ] at h
    obtain ⟨h1, h2⟩ := h
    rcases 𝕏            n (k + 1) with hlt | hge
    · exact ih h2 n hev h4 (by omega)
    · have hn' : n = k + 1 := by omega
      subst hn'
      split_ifs at h1 with hc
      · exact gbFrom_sound _ _ _ h1
      · exfalso; apply hc
        simp only [decide_eq_true_eq]
        exact ⟨Nat.even_iff.mp hev, h4⟩
end LeanLab

-- module LeanLab.ChenExplicit.Statements
open Finset
open scoped ArithmeticFunction.Omega ArithmeticFunction.omega
noncomputable section
namespace LeanLab.ChenExplicit
def chenCount (N : ℕ) : ℕ := by
  classical exact #{p ∈ range N | p.Prime ∧ 𝔚                       2 (N - p)}
def twinC : ℝ := ∏' p : {p : ℕ // p.Prime ∧ 2 < p}, (1 - 1 / ((p : ℝ) - 1) ^ 2)
def U (N : ℕ) : ℝ :=
  2 * 𝒰        (-Ĥ                           ) * twinC *
    ∏ p ∈ N.primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2))
def Yamada : Prop :=
  ∀ N : ℕ, Even N → 𝒰        (𝒰        36) < N →
    (7 / 1000 : ℝ) * U N * N / 𝒜        N ^ 2 < chenCount N
def BJS3 : Prop :=
  ∀ N : ℕ, Even N → 𝒰        (𝒰        (327 / 10)) < N →
    (2 / 10000 : ℝ) * U N * N / 𝒜        N ^ 2 < chenCount N
def BJS4 : Prop :=
  ∀ N : ℕ, Even N → 𝒰        (𝒰        (327 / 10)) < N →
    ∃ p m : ℕ, p.Prime ∧ N = p + m ∧ Squarefree m ∧ ω m ≤ 2
def BJS4strong : Prop :=
  ∀ N : ℕ, Even N → 𝒰        (𝒰        (327 / 10)) < N →
    ∃ p m : ℕ, p.Prime ∧ N = p + m ∧ 1 < m ∧ Squarefree m ∧ ω m ≤ 2
def BJS5 : Prop :=
  ∀ N : ℕ, Even N → 4 ≤ N →
    ∃ p m : ℕ, p.Prime ∧ N = p + m ∧ m ≠ 0 ∧ (Ω m : ℝ) ≤ 𝒰        (293 / 10)
def ChenAbove (T : ℝ) : Prop :=
  ∀ N : ℕ, Even N → T < N → ∃ p m : ℕ, p.Prime ∧ N = p + m ∧ 𝔚                       2 m
end LeanLab.ChenExplicit
end

-- module LeanLab.HeathBrown1985.Statements
noncomputable section
namespace LeanLab.HeathBrown1985
open Real Finset
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius
open scoped Classical
def psi (x : ℝ) (k l : ℕ) : ℝ :=
  ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n => n % k = l % k), Λ n
def SiegelWalfisz : Prop :=
  ∀ A B : ℝ, 0 < A → 0 < B → ∃ K : ℝ, ∀ x : ℝ, 2 ≤ x → ∀ k l : ℕ, 1 ≤ k →
    𝒱           l k → (k : ℝ) ≤ 𝒜        x ^ B →
      |psi x k l - x / (𝒞           k : ℝ)| ≤ K * x * 𝒜        x ^ (-A)
def N2 (x : ℝ) (m : ℕ) : ℝ :=
  ∑ p ∈ (range (m + 1)).filter (fun p => p.Prime ∧ (m - p).Prime ∧ (p : ℝ) ≤ x),
    𝒜        p * 𝒜        (m - p : ℕ)
def singular (m : ℕ) : ℝ :=
  if Even m then 2 * ChenExplicit.twinC *
    ∏ p ∈ m.primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2))
  else 0
def Theorem1 : Prop :=
  ∀ C : ℝ, 0 < C → ∃ K : ℝ, ∀ x : ℝ, 2 ≤ x →
    ∑ m ∈ (range (⌊3 * x⌋₊ + 1)).filter (fun m : ℕ => 2 * x < (m : ℝ)), |N2 x m - x * singular m|
      ≤ K * x ^ 2 * 𝒜        x ^ (-C)
def excCount (lo hi : ℝ) : ℕ :=
  #{m ∈ range (⌊hi⌋₊ + 1) | lo < ((m : ℕ) : ℝ) ∧ Even m ∧ ¬ IsGoldbachSum m}
def Corollary1 : Prop :=
  ∀ C : ℝ, 0 < C → ∃ K : ℝ, ∀ x : ℝ, 2 ≤ x → (excCount 0 x : ℝ) ≤ K * x * 𝒜        x ^ (-C)
def Corollary2 : Prop := ∃ N : ℕ, ∀ n, Odd n → N ≤ n → IsTernarySum n
def Corollary3 : Prop :=
  {t : ℕ × ℕ | t.1.Prime ∧ (t.1 + t.2).Prime ∧ (t.1 + 2 * t.2).Prime ∧ 0 < t.2}.Infinite
def Theorem2 : Prop :=
  ∀ C : ℝ, 0 < C → ∃ K : ℝ, ∀ x : ℝ, 2 ≤ x →
    ∑ k ∈ Icc 1 ⌊x * 𝒜        x ^ (-C)⌋₊, ∑ l ∈ (Icc 1 k).filter (fun l => 𝒱           l k),
      (psi x k l - x / (𝒞           k : ℝ)) ^ 2 ≤ K * x ^ 2 * 𝒜        x ^ (8 - C / 3)
def LambdaQ (Q : ℝ) (n : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 ⌊Q⌋₊, ((μ q : ℝ) ^ 2 / (𝒞           q : ℝ)) *
    ∑ d ∈ (n.gcd q).divisors, (d : ℝ) * (μ d : ℝ)
def ramanujan (q n : ℕ) : ℝ := ∑ d ∈ (n.gcd q).divisors, (d : ℝ) * (μ (q / d) : ℝ)
def DeltaQ (Q : ℝ) (n : ℕ) : ℝ := LambdaQ Q n - Λ n
def apSum (f : ℕ → ℝ) (x : ℝ) (k l : ℕ) : ℝ :=
  ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n => n % k = l % k), f n
def Bound2_5 : Prop :=
  ∃ K : ℝ, ∀ Q : ℝ, 2 ≤ Q → ∀ n : ℕ, 1 ≤ n →
    |LambdaQ Q n| ≤ K * (n.divisors.card : ℝ) * 𝒜        Q ^ 2
def Lemma1_6 : Prop :=
  ∃ K : ℝ, ∀ x : ℝ, 2 ≤ x → ∀ Q : ℝ, 1 ≤ Q → Q ≤ x → ∀ k l : ℕ, 1 ≤ k → (k : ℝ) ≤ x →
    𝒱           l k →
      |apSum (LambdaQ Q) x k l - x / (𝒞           k : ℝ)| ≤
        K * (Q * 𝒜        x ^ 2 + x * 𝒜        x / (k * Q) * (k.divisors.card : ℝ))
def Lemma1_7 : Prop :=
  ∀ A : ℝ, 0 < A → ∃ K : ℝ, ∀ x : ℝ, 2 ≤ x → ∀ Q : ℝ, 1 ≤ Q → Q ≤ x → ∀ k l : ℕ, 1 ≤ k →
    (k : ℝ) ≤ x →
      |apSum (DeltaQ Q) x k l| ≤
        K * (Q * 𝒜        x ^ 2 + x * 𝒜        x / (k * Q) * (Nat.gcd k l : ℝ) *
          (k.divisors.card : ℝ) + x * 𝒜        x ^ (-A))
def delta1 (x : ℝ) (k : ℕ) (Q : ℝ) : ℝ := ∑ l ∈ Icc 1 k, |apSum (DeltaQ Q) x k l|
def Lemma2 : Prop :=
  ∀ B : ℝ, 0 < B → ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x → ∀ K : ℝ, K ≤ x / 𝒜        x ^ B →
    ∑ k ∈ Icc 1 ⌊K⌋₊, delta1 x k (𝒜        x ^ B) / k ≤
      C * x * (𝒜        x ^ B) ^ (-(1 : ℝ) / 2) * 𝒜        x ^ 7
structure Cited : Prop where
  siegelWalfisz : SiegelWalfisz
  theorem1 : Theorem1
  theorem2 : Theorem2
  corollary2 : Corollary2
  corollary3 : Corollary3
end LeanLab.HeathBrown1985
end

-- module LeanLab.HeathBrown1985.Section3
noncomputable section
namespace LeanLab.HeathBrown1985
open Finset
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius
open scoped Classical
def fm (x Q : ℝ) (m : ℕ) : ℕ → ℝ :=
  fun n => if (m : ℝ) - x ≤ n ∧ n < m then DeltaQ Q (m - n) else 0
def mRange (x : ℝ) : Finset ℕ := (Icc 1 ⌊3 * x⌋₊).filter (fun m => 2 * x < (m : ℝ))
def Sigma (x Q : ℝ) : ℝ :=
  ∑ m ∈ mRange x, |∑ n ∈ Icc 1 ⌊x⌋₊, DeltaQ Q n * Λ (m - n)|
def Sigma1 (x Q : ℝ) : ℝ := ∑ m ∈ mRange x, |S1 ⌊Q⌋₊ ⌊3 * x⌋₊ (fm x Q m)|
def Sigma2 (x Q : ℝ) : ℝ := ∑ m ∈ mRange x, |S2 ⌊Q⌋₊ ⌊x / Q ^ 2⌋₊ ⌊3 * x⌋₊ (fm x Q m)|
def Sigma3 (x Q : ℝ) : ℝ := ∑ m ∈ mRange x, |S3 ⌊Q⌋₊ ⌊x / Q ^ 2⌋₊ ⌊3 * x⌋₊ (fm x Q m)|
theorem vaughan_lhs_eq (x Q : ℝ) (hx : 1 ≤ x) (hQ : 1 ≤ Q) (m : ℕ) (hm : m ∈ mRange x) :
    ∑ n ∈ (Icc 1 ⌊3 * x⌋₊).filter (⌊x / Q ^ 2⌋₊ < ·), fm x Q m n * Λ n =
      ∑ n ∈ Icc 1 ⌊x⌋₊, DeltaQ Q n * Λ (m - n) := by
  simp only [mRange, mem_filter, mem_Icc] at hm
  obtain ⟨⟨hm1, hm3⟩, hm2⟩ := hm
  have hx0 : 0 < x := by linarith
  have hV : (⌊x / Q ^ 2⌋₊ : ℝ) ≤ x := by
    refine (𝒦            (by positivity)).trans ?_
    have hQ2 : 1 ≤ Q ^ 2 := by nlinarith
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hfx : (⌊x⌋₊ : ℝ) ≤ x := 𝒦            hx0.le
  have hmR : (m : ℝ) ≤ 3 * x := le_trans (by exact_mod_cast hm3) (𝒦            (by linarith))
  have hfxm : ⌊x⌋₊ < m := by
    have : (⌊x⌋₊ : ℝ) < m := by linarith
    exact_mod_cast this
  rw [← sum_filter_ne_zero]
  symm
  rw [← sum_filter_ne_zero]
  apply 𝓴                (fun n => m - n) (fun n => m - n)
  · intro n hn
    simp only [mem_filter, mem_Icc] at hn ⊢
    obtain ⟨⟨hn1, hnx⟩, hne⟩ := hn
    have hnR : (n : ℝ) ≤ x := le_trans (by exact_mod_cast hnx) hfx
    have hn1R : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hlt : n < m := by omega
    have hsubR : ((m - n : ℕ) : ℝ) = (m : ℝ) - n := by push_cast [hlt.le]; ring
    refine ⟨⟨⟨by omega, ?_⟩, ?_⟩, ?_⟩
    · have : (m - n : ℕ) ≤ m := 𝓾          m n
      exact this.trans hm3
    · have : (⌊x / Q ^ 2⌋₊ : ℝ) < ((m - n : ℕ) : ℝ) := by rw [hsubR]; linarith
      exact_mod_cast this
    · unfold fm
      rw [hsubR, if_pos ⟨by linarith, by omega⟩, 𝓎                hlt.le]
      exact hne
  · intro n hn
    simp only [mem_filter, mem_Icc] at hn ⊢
    obtain ⟨⟨⟨hn1, hnN⟩, hnV⟩, hne⟩ := hn
    unfold fm at hne
    split_ifs at hne with hc
    · obtain ⟨h1, h2⟩ := hc
      have hlt : n < m := by exact_mod_cast h2
      have hsubR : ((m - n : ℕ) : ℝ) = (m : ℝ) - n := by push_cast [hlt.le]; ring
      refine ⟨⟨by omega, ?_⟩, ?_⟩
      · have : ((m - n : ℕ) : ℝ) ≤ x := by rw [hsubR]; linarith
        exact 𝓆            this
      · rw [𝓎                hlt.le]; exact hne
    · exact absurd (zero_mul _) hne
  · intro n hn
    simp only [mem_filter, mem_Icc] at hn
    exact 𝓎                (by omega)
  · intro n hn
    simp only [mem_filter, mem_Icc] at hn
    obtain ⟨_, hne⟩ := hn
    unfold fm at hne
    split_ifs at hne with hc
    · exact 𝓎                (by exact_mod_cast hc.2.le)
    · exact absurd (zero_mul _) hne
  · intro n hn
    simp only [mem_filter, mem_Icc] at hn
    have hlt : n < m := by omega
    have hsubR : ((m - n : ℕ) : ℝ) = (m : ℝ) - n := by push_cast [hlt.le]; ring
    have hnR : (n : ℝ) ≤ x := le_trans (by exact_mod_cast hn.1.2) hfx
    have hn1R : (1 : ℝ) ≤ n := by exact_mod_cast hn.1.1
    unfold fm
    rw [hsubR, if_pos ⟨by linarith, by omega⟩, 𝓎                hlt.le]
theorem Sigma_le_sum (x Q : ℝ) (hx : 1 ≤ x) (hQ : 1 ≤ Q) :
    Sigma x Q ≤ Sigma1 x Q + Sigma2 x Q + Sigma3 x Q := by
  unfold Sigma Sigma1 Sigma2 Sigma3
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum; intro m hm
  rw [← vaughan_lhs_eq x Q hx hQ m hm, vaughan ⌊Q⌋₊ ⌊x / Q ^ 2⌋₊ ⌊3 * x⌋₊
    (𝓆            (by exact_mod_cast hQ))]
  calc _ ≤ |S1 ⌊Q⌋₊ ⌊3 * x⌋₊ (fm x Q m) - S2 ⌊Q⌋₊ ⌊x / Q ^ 2⌋₊ ⌊3 * x⌋₊ (fm x Q m)| +
        |S3 ⌊Q⌋₊ ⌊x / Q ^ 2⌋₊ ⌊3 * x⌋₊ (fm x Q m)| := abs_sub _ _
    _ ≤ _ := by
        have := abs_sub (S1 ⌊Q⌋₊ ⌊3 * x⌋₊ (fm x Q m)) (S2 ⌊Q⌋₊ ⌊x / Q ^ 2⌋₊ ⌊3 * x⌋₊ (fm x Q m))
        linarith
def Bound3_2 : Prop :=
  ∀ B : ℝ, 0 < B → ∃ K : ℝ, ∀ x : ℝ, 2 ≤ x →
    Sigma1 x (𝒜        x ^ B) ≤ K * x ^ 2 * 𝒜        x ^ 6 / 𝒜        x ^ B
def BoundSigma2 : Prop :=
  ∀ B : ℝ, 0 < B → ∃ K : ℝ, ∀ x : ℝ, 2 ≤ x →
    Sigma2 x (𝒜        x ^ B) ≤ K * x ^ 2 * (𝒜        x ^ B) ^ (-(1 : ℝ) / 2) * 𝒜        x ^ 8
end LeanLab.HeathBrown1985
end

-- module LeanLab.HeathBrown1985.PrimePowers
noncomputable section
namespace LeanLab.HeathBrown1985
open Real Finset
open scoped ArithmeticFunction.vonMangoldt
open scoped Classical
def ppNP (N : ℕ) : Finset ℕ := (Icc 1 N).filter (fun k => IsPrimePow k ∧ ¬ k.Prime)
theorem card_ppNP_le (N : ℕ) : #(ppNP N) ≤ (N.sqrt + 1) * (Nat.log 2 N + 1) := by
  rw [← card_range (N.sqrt + 1), ← card_range (Nat.log 2 N + 1), ← card_product]
  apply card_le_card_of_injOn (fun k => (k.minFac, k.factorization k.minFac))
  · intro k hk
    simp only [ppNP, coe_filter, mem_Icc, 𝔰                ] at hk
    obtain ⟨⟨hk1, hkN⟩, hpp, hnp⟩ := hk
    have hk0 : k ≠ 0 := by omega
    have hp := Nat.minFac_prime hpp.ne_one
    have heq := hpp.minFac_pow_factorization_eq
    set p := k.minFac
    set e := k.factorization p
    have he1 : 1 ≤ e := (hp.dvd_iff_one_le_factorization hk0).mp (Nat.minFac_dvd k)
    have he2 : 2 ≤ e := by
      by_contra h
      have : e = 1 := by omega
      rw [this, pow_one] at heq
      exact hnp (heq ▸ hp)
    have hp2 := hp.two_le
    simp only [coe_product, coe_range, Set.mem_prod, 𝕘          ]
    constructor
    · have : p ^ 2 ≤ N := by
        calc p ^ 2 ≤ p ^ e := Nat.pow_le_pow_right (by omega) he2
          _ = k := heq
          _ ≤ N := hkN
      have := Nat.le_sqrt'.mpr this
      omega
    · have : 2 ^ e ≤ N := by
        calc 2 ^ e ≤ p ^ e := 𝕠                   hp2 e
          _ = k := heq
          _ ≤ N := hkN
      exact 𝔱                 (Nat.le_log_of_pow_le (by norm_num) this)
  · intro a ha b hb hab
    simp only [ppNP, coe_filter, mem_Icc, 𝔰                ] at ha hb
    simp only [Prod.mk.injEq] at hab
    rw [← ha.2.1.minFac_pow_factorization_eq, ← hb.2.1.minFac_pow_factorization_eq, hab.2, hab.1]
theorem card_ppNP_real (y : ℝ) (hy : 2 ≤ y) :
    (#(ppNP ⌊y⌋₊) : ℝ) ≤ (𝒪         y + 1) * (2 * 𝒜        y + 1) := by
  set N := ⌊y⌋₊
  have hy0 : 0 ≤ y := by linarith
  have hN : (N : ℝ) ≤ y := 𝒦            hy0
  have hN1 : 1 ≤ N := 𝓆            (by norm_num; linarith)
  have h := card_ppNP_le N
  have hR : (#(ppNP N) : ℝ) ≤ ((N.sqrt : ℝ) + 1) * ((Nat.log 2 N : ℝ) + 1) := by
    exact_mod_cast h
  refine hR.trans ?_
  have hs : (N.sqrt : ℝ) ≤ 𝒪         y :=
    Ě.trans                          (𝓢                 hN)
  have hl : (Nat.log 2 N : ℝ) ≤ 2 * 𝒜        y := by
    have h1 := Nat.pow_log_le_self 2 (show N ≠ 0 by omega)
    have h2 : ((2 : ℝ) ^ Nat.log 2 N) ≤ N := by exact_mod_cast h1
    have h3 := 𝒢               (by positivity) h2
    rw [𝓷           ] at h3
    have h4 : 𝒜        N ≤ 𝒜        y := 𝒢               (by exact_mod_cast hN1) hN
    have h5 := 𝔪                 
    have h6 : (0 : ℝ) ≤ Nat.log 2 N := 𝔡               _
    nlinarith
  apply mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
theorem vonMangoldt_le_log_of_le (k : ℕ) (y : ℝ) (hy : 1 ≤ y) (hk : (k : ℝ) ≤ y) :
    Λ k ≤ 𝒜        y := by
  rcases 𝒵                  k with h | h
  · subst h; simp only [𝕱                          ]; exact 𝒯               hy
  · exact 𝒽.trans                                    
      (𝒢               (by exact_mod_cast h) hk)
theorem N2_eq (x : ℝ) (hx : 0 ≤ x) (m : ℕ) :
    N2 x m = ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n => n.Prime ∧ (m - n).Prime), Λ n * Λ (m - n) := by
  unfold N2
  apply sum_congr
  · ext p
    simp only [mem_filter, mem_range, mem_Icc, Nat.le_floor_iff hx]
    constructor
    · rintro ⟨_, hp, hq, hpx⟩
      exact ⟨⟨hp.one_lt.le, hpx⟩, hp, hq⟩
    · rintro ⟨⟨_, hpx⟩, hp, hq⟩
      have := hq.two_le
      exact ⟨by omega, hp, hq, hpx⟩
  · intro p hp
    simp only [mem_filter] at hp
    rw [𝔐                                          hp.2.1,
      𝔐                                          hp.2.2]
theorem ppErr_le (x : ℝ) (hx : 2 ≤ x) (m : ℕ) (hm : m ∈ mRange x) :
    |∑ n ∈ Icc 1 ⌊x⌋₊, Λ n * Λ (m - n) - N2 x m| ≤
      2 * 𝒜        (3 * x) ^ 2 * (#(ppNP ⌊3 * x⌋₊) : ℝ) := by
  have hx0 : 0 ≤ x := by linarith
  simp only [mRange, mem_filter, mem_Icc] at hm
  obtain ⟨⟨_, hm3⟩, _⟩ := hm
  set S := ppNP ⌊3 * x⌋₊
  set l3 := 𝒜        (3 * x)
  have hl3 : 0 ≤ l3 := 𝒯               (by linarith)
  have hmR : (m : ℝ) ≤ 3 * x := le_trans (by exact_mod_cast hm3) (𝒦            (by linarith))
  rw [N2_eq x hx0, ← sum_filter_add_sum_filter_not (Icc 1 ⌊x⌋₊)
    (fun n => n.Prime ∧ (m - n).Prime), add_sub_cancel_left]
  have hterm : ∀ n ∈ Icc 1 ⌊x⌋₊, 0 ≤ Λ n * Λ (m - n) :=
    fun _ _ => mul_nonneg 𝒬                                    
      𝒬                                    
  rw [abs_of_nonneg (sum_nonneg (fun n hn => hterm n (mem_filter.mp hn).1))]
  set f : ℕ → ℝ := fun n => l3 ^ 2 * ((if n ∈ S then 1 else 0) + (if m - n ∈ S then 1 else 0))
  have hf0 : ∀ n, 0 ≤ f n := fun n => by
    simp only [f]; apply mul_nonneg (by positivity); split_ifs <;> norm_num
  have hpt : ∀ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n => ¬ (n.Prime ∧ (m - n).Prime)),
      Λ n * Λ (m - n) ≤ f n := by
    intro n hn
    simp only [mem_filter, mem_Icc] at hn
    obtain ⟨⟨hn1, hnx⟩, hnp⟩ := hn
    by_cases h0 : Λ n * Λ (m - n) = 0
    · rw [h0]; exact hf0 n
    have ha := 𝓠.mp                                          (left_ne_zero_of_mul h0)
    have hb := 𝓠.mp                                          (right_ne_zero_of_mul h0)
    have hnR : (n : ℝ) ≤ x := le_trans (by exact_mod_cast hnx) (𝒦            hx0)
    have h1 : Λ n ≤ l3 := vonMangoldt_le_log_of_le n _ (by linarith) (by linarith)
    have h2 : Λ (m - n) ≤ l3 := vonMangoldt_le_log_of_le _ _ (by linarith)
      (le_trans (by exact_mod_cast 𝓾          m n) hmR)
    have hprod : Λ n * Λ (m - n) ≤ l3 ^ 2 := by
      rw [sq]
      exact mul_le_mul h1 h2 𝒬                                     hl3
    have hind : 1 ≤ ((if n ∈ S then (1 : ℝ) else 0) + (if m - n ∈ S then 1 else 0)) := by
      have hb0 : m - n ≠ 0 := fun h => by rw [h] at hb; exact not_isPrimePow_zero hb
      by_cases hpn : n.Prime
      · have hq : ¬ (m - n).Prime := fun hq => hnp ⟨hpn, hq⟩
        have : m - n ∈ S := by
          simp only [S, ppNP, mem_filter, mem_Icc]
          exact ⟨⟨by omega, (𝓾          m n).trans hm3⟩, hb, hq⟩
        rw [if_pos this]; split_ifs <;> norm_num
      · have : n ∈ S := by
          simp only [S, ppNP, mem_filter, mem_Icc]
          refine ⟨⟨hn1, hnx.trans (𝕣                  (by linarith))⟩, ha, hpn⟩
        rw [if_pos this]; split_ifs <;> norm_num
    calc Λ n * Λ (m - n) ≤ l3 ^ 2 := hprod
      _ = l3 ^ 2 * 1 := (mul_one _).symm
      _ ≤ f n := mul_le_mul_of_nonneg_left hind (by positivity)
  refine (sum_le_sum hpt).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun n _ _ => hf0 n)).trans ?_
  simp only [f]
  rw [← mul_sum, sum_add_distrib, sum_boole, sum_boole]
  have c1 : #((Icc 1 ⌊x⌋₊).filter (fun n => n ∈ S)) ≤ #S :=
    card_le_card_of_injOn id (fun n hn => (mem_filter.mp hn).2) (fun _ _ _ _ h => h)
  have c2 : #((Icc 1 ⌊x⌋₊).filter (fun n => m - n ∈ S)) ≤ #S := by
    apply card_le_card_of_injOn (fun n => m - n) (fun n hn => (mem_filter.mp hn).2)
    intro a ha b hb hab
    simp only [coe_filter, mem_Icc, 𝔰                ] at ha hb
    have ha' : m - a ≠ 0 := by
      intro h; have := ha.2; rw [h] at this
      simp [S, ppNP] at this
    have hb' : m - b ≠ 0 := by
      intro h; have := hb.2; rw [h] at this
      simp [S, ppNP] at this
    have hab' : m - a = m - b := hab
    omega
  have c1R : (#((Icc 1 ⌊x⌋₊).filter (fun n => n ∈ S)) : ℝ) ≤ #S := by exact_mod_cast c1
  have c2R : (#((Icc 1 ⌊x⌋₊).filter (fun n => m - n ∈ S)) : ℝ) ≤ #S := by exact_mod_cast c2
  have : l3 ^ 2 * ((#((Icc 1 ⌊x⌋₊).filter (fun n => n ∈ S)) : ℝ) +
      #((Icc 1 ⌊x⌋₊).filter (fun n => m - n ∈ S))) ≤ l3 ^ 2 * (2 * #S) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith
theorem card_mRange_le (x : ℝ) (hx : 0 ≤ x) : (#(mRange x) : ℝ) ≤ 3 * x := by
  have h : #(mRange x) ≤ ⌊3 * x⌋₊ := by
    unfold mRange; refine (card_filter_le _ _).trans ?_; simp
  exact le_trans (by exact_mod_cast h) (𝒦            (by linarith))
theorem sum_ppErr_le (x : ℝ) (hx : 2 ≤ x) :
    ∑ m ∈ mRange x, |∑ n ∈ Icc 1 ⌊x⌋₊, Λ n * Λ (m - n) - N2 x m| ≤
      1296 * x * 𝒪         x * 𝒜        x ^ 3 := by
  have hx0 : 0 < x := by linarith
  set L := 𝒜        x
  have hL : 1 / 2 ≤ L := by
    have h1 := 𝔪                 
    have h2 : 𝒜        2 ≤ L := 𝒢               (by norm_num) hx
    linarith
  have hl3 : 𝒜        (3 * x) ≤ 3 * L := by
    rw [𝔛            (by norm_num) hx0.ne']
    have h1 : 𝒜        3 ≤ 𝒜        (x ^ 2) := 𝒢               (by norm_num) (by nlinarith)
    rw [𝓷           ] at h1
    push_cast at h1
    linarith
  have hl30 : 0 ≤ 𝒜        (3 * x) := 𝒯               (by linarith)
  have hsx : 1 ≤ 𝒪         x := by
    rw [show (1 : ℝ) = 𝒪         1 by simp]; exact 𝓢                 (by linarith)
  have hs3 : 𝒪         (3 * x) ≤ 2 * 𝒪         x := by
    rw [Ē             (by norm_num)]
    apply mul_le_mul_of_nonneg_right _ (𝔘                _)
    rw [show (2 : ℝ) = 𝒪         4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, 𝔬            (by norm_num)]]
    exact 𝓢                 (by norm_num)
  have hc := card_ppNP_real (3 * x) (by linarith)
  have hper : ∀ m ∈ mRange x, |∑ n ∈ Icc 1 ⌊x⌋₊, Λ n * Λ (m - n) - N2 x m| ≤
      432 * 𝒪         x * L ^ 3 := by
    intro m hm
    refine (ppErr_le x hx m hm).trans ?_
    have e1 : 𝒜        (3 * x) ^ 2 ≤ (3 * L) ^ 2 := pow_le_pow_left₀ hl30 hl3 2
    have e2 : (𝒪         (3 * x) + 1) * (2 * 𝒜        (3 * x) + 1) ≤
        (3 * 𝒪         x) * (8 * L) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    calc 2 * 𝒜        (3 * x) ^ 2 * (#(ppNP ⌊3 * x⌋₊) : ℝ)
        ≤ 2 * (3 * L) ^ 2 * ((3 * 𝒪         x) * (8 * L)) := by
          apply mul_le_mul (by linarith) (hc.trans e2) (by positivity) (by positivity)
      _ = 432 * 𝒪         x * L ^ 3 := by ring
  refine (sum_le_sum hper).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have := card_mRange_le x hx0.le
  calc (#(mRange x) : ℝ) * (432 * 𝒪         x * L ^ 3) ≤ 3 * x * (432 * 𝒪         x * L ^ 3) :=
        mul_le_mul_of_nonneg_right this (by positivity)
    _ = _ := by ring
end LeanLab.HeathBrown1985
end

-- module LeanLab.HeathBrown1985.Sigma1Abel
noncomputable section
namespace LeanLab.HeathBrown1985
open Finset
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius
open scoped Classical
theorem abel_antitone (a w : ℕ → ℝ) (C : ℝ) (M : ℕ) (hM : 1 ≤ M)
    (hA : ∀ t, 1 ≤ t → t ≤ M → |∑ n ∈ Icc 1 t, a n| ≤ C)
    (hw : ∀ n, 1 ≤ n → n < M → w (n + 1) ≤ w n) (hw0 : 0 ≤ w M) :
    |∑ n ∈ Icc 1 M, a n * w n| ≤ C * w 1 := by
  have key : ∀ k, 1 ≤ k → k ≤ M →
      |∑ n ∈ Icc 1 k, a n * w n - (∑ n ∈ Icc 1 k, a n) * w k| ≤ C * (w 1 - w k) := by
    intro k hk
    induction k, hk using 𝕸                with
    | base => intro _; simp
    | succ k hk ih =>
      intro hkM
      have ih' := ih (by omega)
      rw [sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega)]
      have hAk := hA k hk (by omega)
      have hwk := hw k hk (by omega)
      have e : ∑ n ∈ Icc 1 k, a n * w n + a (k + 1) * w (k + 1) -
          (∑ n ∈ Icc 1 k, a n + a (k + 1)) * w (k + 1) =
          (∑ n ∈ Icc 1 k, a n * w n - (∑ n ∈ Icc 1 k, a n) * w k) +
            (∑ n ∈ Icc 1 k, a n) * (w k - w (k + 1)) := by ring
      rw [e]
      have h2 : |(∑ n ∈ Icc 1 k, a n) * (w k - w (k + 1))| ≤ C * (w k - w (k + 1)) := by
        rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ w k - w (k + 1))]
        exact mul_le_mul_of_nonneg_right hAk (by linarith)
      calc _ ≤ _ := abs_add_le _ _
        _ ≤ C * (w 1 - w k) + C * (w k - w (k + 1)) := add_le_add ih' h2
        _ = C * (w 1 - w (k + 1)) := by ring
  have h1 := key M hM le_rfl
  have h2 : |(∑ n ∈ Icc 1 M, a n) * w M| ≤ C * w M := by
    rw [abs_mul, abs_of_nonneg hw0]
    exact mul_le_mul_of_nonneg_right (hA M hM le_rfl) hw0
  have e : ∑ n ∈ Icc 1 M, a n * w n =
      (∑ n ∈ Icc 1 M, a n * w n - (∑ n ∈ Icc 1 M, a n) * w M) + (∑ n ∈ Icc 1 M, a n) * w M := by
    ring
  rw [e]
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ C * (w 1 - w M) + C * w M := add_le_add h1 h2
    _ = C * w 1 := by ring
def wt (m c n : ℕ) : ℝ := 𝒜        (((m : ℝ) - n) / c)
def aC (Q : ℝ) (c m n : ℕ) : ℝ := if n % c = m % c then DeltaQ Q n else 0
theorem sum_aC_eq (Q : ℝ) (c m t : ℕ) :
    ∑ n ∈ Icc 1 t, aC Q c m n = apSum (DeltaQ Q) (t : ℝ) c m := by
  unfold apSum aC; rw [𝓑                , sum_filter]
theorem wt_sub (m c r : ℕ) (hc : 1 ≤ c) (h : c * r < m) : wt m c (m - c * r) = 𝒜        r := by
  have hcR : (c : ℝ) ≠ 0 := by
    have : (0 : ℝ) < c := by exact_mod_cast hc
    exact this.ne'
  unfold wt
  rw [𝓮            h.le]; push_cast
  congr 1; field_simp; ring
theorem inner_S1_eq (x Q : ℝ) (hx : 1 ≤ x) (m c : ℕ) (hc : 1 ≤ c) (hm : m ∈ mRange x) :
    ∑ r ∈ Icc 1 (⌊3 * x⌋₊ / c), 𝒜        r * fm x Q m (c * r) =
      ∑ n ∈ Icc 1 ⌊x⌋₊, aC Q c m n * wt m c n := by
  simp only [mRange, mem_filter, mem_Icc] at hm
  obtain ⟨⟨hm1, hm3⟩, hm2⟩ := hm
  have hx0 : 0 < x := by linarith
  have hfx : (⌊x⌋₊ : ℝ) ≤ x := 𝒦            hx0.le
  have hfxm : ⌊x⌋₊ < m := by
    have : (⌊x⌋₊ : ℝ) < m := by linarith
    exact_mod_cast this
  have eR : ∑ n ∈ Icc 1 ⌊x⌋₊, aC Q c m n * wt m c n =
      ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n => n % c = m % c), DeltaQ Q n * wt m c n := by
    rw [sum_filter]; apply sum_congr rfl; intro n _; unfold aC; split_ifs <;> simp
  rw [eR, ← sum_filter_ne_zero]
  symm; rw [← sum_filter_ne_zero]; symm
  apply 𝓴                (fun r => m - c * r) (fun n => (m - n) / c)
  · intro r hr
    simp only [mem_filter, mem_Icc] at hr ⊢
    obtain ⟨⟨hr1, hrN⟩, hne⟩ := hr
    unfold fm at hne
    split_ifs at hne with hcd
    · obtain ⟨h1, h2⟩ := hcd
      refine ⟨⟨⟨by omega, ?_⟩, ?_⟩, ?_⟩
      · have : ((m - c * r : ℕ) : ℝ) ≤ x := by push_cast [h2.le] at h1 ⊢; linarith
        exact 𝓆            this
      · have h3 : m - c * r + c * r = m := 𝓯                  h2.le
        have : (m - c * r) % c = m % c := by
          conv_rhs => rw [← h3]
          rw [𝓹                        ]
        exact this
      · rw [wt_sub m c r hc h2, mul_comm]; exact hne
    · exact absurd (mul_zero _) hne
  · intro n hn
    simp only [mem_filter, mem_Icc] at hn ⊢
    obtain ⟨⟨⟨hn1, hnx⟩, hmod⟩, hne⟩ := hn
    have hnR : (n : ℝ) ≤ x := le_trans (by exact_mod_cast hnx) hfx
    have hlt : n < m := by omega
    have hdvd : c ∣ m - n := (𝓈                  hlt.le).mp hmod
    obtain ⟨r, hr⟩ := hdvd
    have hrv : (m - n) / c = r := by rw [hr]; exact 𝓂                       r (by omega)
    rw [hrv]
    have hr1 : 1 ≤ r := by
      rcases 𝒵                  r with h | h
      · rw [h, mul_zero] at hr; omega
      · exact h
    have hcr : c * r = m - n := hr.symm
    have hcrm : c * r < m := by omega
    refine ⟨⟨hr1, ?_⟩, ?_⟩
    · rw [𝓒                     hc]
      have : c * r ≤ m := by omega
      linarith [𝓥            r c]
    · unfold fm
      have hsubR : ((c * r : ℕ) : ℝ) = (m : ℝ) - n := by rw [hcr]; push_cast [hlt.le]; ring
      rw [if_pos ⟨by rw [hsubR]; linarith, hcrm⟩]
      have hn' : m - c * r = n := by omega
      have := wt_sub m c r hc hcrm
      rw [hn'] at this
      rw [hn', ← this, mul_comm]; exact hne
  · intro r hr
    simp only [mem_filter, mem_Icc] at hr
    obtain ⟨_, hne⟩ := hr
    unfold fm at hne
    split_ifs at hne with hcd
    · have h2 := hcd.2
      rw [𝓎                h2.le]; exact 𝓂                       r (by omega)
    · exact absurd (mul_zero _) hne
  · intro n hn
    simp only [mem_filter, mem_Icc] at hn
    obtain ⟨⟨⟨hn1, hnx⟩, hmod⟩, _⟩ := hn
    have hlt : n < m := by omega
    have hdvd : c ∣ m - n := (𝓈                  hlt.le).mp hmod
    rw [𝕡                   hdvd]; omega
  · intro r hr
    simp only [mem_filter, mem_Icc] at hr
    obtain ⟨_, hne⟩ := hr
    unfold fm at hne ⊢
    split_ifs at hne with hcd
    · rw [if_pos hcd, wt_sub m c r hc hcd.2]; ring
    · exact absurd (mul_zero _) hne
theorem abs_inner_S1_le (x Q : ℝ) (hx : 1 ≤ x) (m c : ℕ) (hc : 1 ≤ c) (hcx : (c : ℝ) ≤ x)
    (hm : m ∈ mRange x) (C : ℝ)
    (hA : ∀ t : ℕ, 1 ≤ t → t ≤ ⌊x⌋₊ → |apSum (DeltaQ Q) (t : ℝ) c m| ≤ C) :
    |∑ r ∈ Icc 1 (⌊3 * x⌋₊ / c), 𝒜        r * fm x Q m (c * r)| ≤ C * 𝒜        (3 * x) := by
  have hm' := hm
  simp only [mRange, mem_filter, mem_Icc] at hm'
  obtain ⟨⟨hm1, hm3⟩, hm2⟩ := hm'
  have hx0 : 0 < x := by linarith
  have hfx : (⌊x⌋₊ : ℝ) ≤ x := 𝒦            hx0.le
  have hM : 1 ≤ ⌊x⌋₊ := 𝓆            (by exact_mod_cast hx)
  have hfxm : ⌊x⌋₊ < m := by
    have : (⌊x⌋₊ : ℝ) < m := by linarith
    exact_mod_cast this
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hmR : (m : ℝ) ≤ 3 * x := le_trans (by exact_mod_cast hm3) (𝒦            (by linarith))
  rw [inner_S1_eq x Q hx m c hc hm]
  have hC : 0 ≤ C := le_trans (abs_nonneg _) (hA 1 le_rfl hM)
  have hab := abel_antitone (aC Q c m) (wt m c) C ⌊x⌋₊ hM
    (fun t ht htM => by rw [sum_aC_eq]; exact hA t ht htM)
    (fun n hn hnM => by
      unfold wt
      have hn1 : ((n + 1 : ℕ) : ℝ) < m := by
        have : n + 1 < m := by omega
        exact_mod_cast this
      apply 𝒢              
      · apply div_pos _ hcR; linarith
      · apply div_le_div_of_nonneg_right _ hcR.le; push_cast; linarith)
    (by
      unfold wt
      apply 𝒯              
      rw [le_div_iff₀ hcR]; linarith)
  refine hab.trans (mul_le_mul_of_nonneg_left ?_ hC)
  unfold wt
  have hm2R : (2 : ℝ) < m := by linarith
  apply 𝒢              
  · apply div_pos _ hcR; push_cast; linarith
  · calc ((m : ℝ) - ((1 : ℕ) : ℝ)) / c ≤ ((m : ℝ) - ((1 : ℕ) : ℝ)) / 1 :=
          div_le_div_of_nonneg_left (by push_cast; linarith) one_pos (by exact_mod_cast hc)
      _ ≤ 3 * x := by push_cast; linarith
end LeanLab.HeathBrown1985
end

-- module LeanLab.HeathBrown1985.Elementary
noncomputable section
namespace LeanLab.HeathBrown1985
open Real Finset
open scoped ArithmeticFunction.vonMangoldt
open scoped Classical
theorem sum_inv_le_harmonic (S : Finset ℕ) (hS : ∀ s ∈ S, 1 ≤ s) :
    ∑ s ∈ S, (s : ℝ)⁻¹ ≤ ∑ j ∈ Icc 1 S.card, (j : ℝ)⁻¹ := by
  induction S using Ă                       with
  | empty => simp
  | insert a s hlt ih =>
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have ih' := ih (fun t ht => hS t (mem_insert_of_mem ht))
    have ha1 : 1 ≤ a := hS a (mem_insert_self a s)
    have hsub : s ⊆ Icc 1 (a - 1) := by
      intro t ht
      have := hS t (mem_insert_of_mem ht)
      have := hlt t ht
      simp only [mem_Icc]; omega
    have hcard : s.card + 1 ≤ a := by
      have := card_le_card hsub
      simp at this; omega
    rw [sum_insert ha, card_insert_of_notMem ha, sum_Icc_succ_top (by omega)]
    have : (a : ℝ)⁻¹ ≤ ((s.card + 1 : ℕ) : ℝ)⁻¹ := by
      apply inv_anti₀ (by positivity); exact_mod_cast hcard
    linarith
theorem sum_inv_Icc_le_log (n : ℕ) : ∑ j ∈ Icc 1 n, (j : ℝ)⁻¹ ≤ 1 + 𝒜        n := by
  have := harmonic_le_one_add_log n
  simpa [harmonic_eq_sum_Icc] using this
theorem card_primeFactors_mul_log_two_le (k : ℕ) (hk : 1 ≤ k) :
    (k.primeFactors.card : ℝ) * 𝒜        2 ≤ 𝒜        k := by
  have h1 : 2 ^ k.primeFactors.card ≤ ∏ p ∈ k.primeFactors, p :=
    𝖟                       _ _ _ (fun p hp => (𝒥                             hp).two_le)
  have h2 : ∏ p ∈ k.primeFactors, p ≤ k := 𝓨             (by omega) (Nat.prod_primeFactors_dvd k)
  have h3 : ((2 : ℕ) : ℝ) ^ k.primeFactors.card ≤ (k : ℝ) := by exact_mod_cast h1.trans h2
  have := 𝒢               (by positivity) h3
  rw [𝓷           ] at this
  simpa using this
theorem div_totient_le (k : ℕ) (hk : 1 ≤ k) :
    (k : ℝ) / (𝒞           k : ℝ) ≤ 𝒰        1 * (1 + k.primeFactors.card) := by
  have hφ : (0 : ℝ) < 𝒞           k := by exact_mod_cast 𝓋.mpr               (by omega)
  have hP : ∀ p ∈ k.primeFactors, (2 : ℝ) ≤ p := fun p hp => by
    exact_mod_cast (𝒥                             hp).two_le
  have key := 𝔮                                 k
  have keyR : (𝒞           k : ℝ) * ∏ p ∈ k.primeFactors, (p : ℝ) =
      (k : ℝ) * ∏ p ∈ k.primeFactors, ((p : ℝ) - 1) := by
    have := congrArg (fun n : ℕ => (n : ℝ)) key
    push_cast at this
    rw [this]
    congr 1
    apply prod_congr rfl
    intro p hp
    have := (𝒥                             hp).one_le
    push_cast [this]; ring
  have hpos : (0 : ℝ) < ∏ p ∈ k.primeFactors, ((p : ℝ) - 1) :=
    prod_pos (fun p hp => by linarith [hP p hp])
  have hratio : (k : ℝ) / (𝒞           k : ℝ) = ∏ p ∈ k.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
    rw [prod_div_distrib, div_eq_div_iff hφ.ne' hpos.ne']
    linarith [keyR]
  rw [hratio]
  have hexp : ∏ p ∈ k.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) ≤
      𝒰        (∑ p ∈ k.primeFactors, ((p : ℝ) - 1)⁻¹) := by
    rw [Ġ           ]
    apply 𝔢                  
    · intro p hp; have := hP p hp; apply div_nonneg <;> linarith
    · intro p hp
      have h2 := hP p hp
      have : (p : ℝ) / ((p : ℝ) - 1) = ((p : ℝ) - 1)⁻¹ + 1 := by
        have hne : (p : ℝ) - 1 ≠ 0 := by linarith
        field_simp; ring
      rw [this]; exact 𝕝                   _
  have hsum : ∑ p ∈ k.primeFactors, ((p : ℝ) - 1)⁻¹ ≤ 1 + 𝒜        k.primeFactors.card := by
    have hinj : 𝔦         (fun p : ℕ => p - 1) (k.primeFactors : Set ℕ) := by
      intro a ha b hb hab
      have := (𝒥                             ha).one_le
      have := (𝒥                             hb).one_le
      simp at hab; omega
    have e1 : ∑ p ∈ k.primeFactors, ((p : ℝ) - 1)⁻¹ =
        ∑ s ∈ k.primeFactors.image (fun p : ℕ => p - 1), (s : ℝ)⁻¹ := by
      rw [sum_image hinj]
      apply sum_congr rfl
      intro p hp
      have := (𝒥                             hp).one_le
      push_cast [this]; ring
    rw [e1]
    have h1 := sum_inv_le_harmonic (k.primeFactors.image (fun p : ℕ => p - 1)) (by
      intro s hs
      simp only [mem_image] at hs
      obtain ⟨p, hp, rfl⟩ := hs
      have := (𝒥                             hp).two_le
      omega)
    rw [card_image_of_injOn hinj] at h1
    exact h1.trans (sum_inv_Icc_le_log _)
  calc _ ≤ _ := hexp
    _ ≤ 𝒰        (1 + 𝒜        k.primeFactors.card) := Ģ.mpr               hsum
    _ ≤ 𝒰        1 * (1 + k.primeFactors.card) := by
      rw [ģ           ]
      apply mul_le_mul_of_nonneg_left _ (𝓓            1).le
      rcases 𝒵                  k.primeFactors.card with h | h
      · simp [h]
      · rw [ġ            (by exact_mod_cast h)]; linarith
theorem sum_divisors_div_le (N : ℕ) :
    ∑ k ∈ Icc 1 N, (k.divisors.card : ℝ) / k ≤ (∑ a ∈ Icc 1 N, (a : ℝ)⁻¹) ^ 2 := by
  have e1 : ∑ k ∈ Icc 1 N, (k.divisors.card : ℝ) / k =
      ∑ k ∈ Icc 1 N, ∑ a ∈ k.divisors, (k : ℝ)⁻¹ := by
    apply sum_congr rfl; intro k _; rw [sum_const, nsmul_eq_mul, div_eq_mul_inv]
  rw [e1, 𝓌                (t' := Icc 1 N) (s' := fun a => (Icc 1 N).filter (a ∣ ·))]
  · rw [sq, sum_mul]
    apply sum_le_sum
    intro a ha
    have ha1 : 1 ≤ a := (mem_Icc.mp ha).1
    rw [mul_sum]
    have hsub : (Icc 1 N).filter (a ∣ ·) ⊆ (Icc 1 N).image (a * ·) := by
      intro k hk
      simp only [mem_filter, mem_Icc] at hk
      obtain ⟨⟨hk1, hkN⟩, b, rfl⟩ := hk
      simp only [mem_image, mem_Icc]
      refine ⟨b, ⟨?_, ?_⟩, rfl⟩
      · rcases 𝒵                  b with h | h
        · subst h; simp at hk1
        · exact h
      · exact le_trans (𝓘                      b (by omega)) hkN
    calc ∑ k ∈ (Icc 1 N).filter (a ∣ ·), (k : ℝ)⁻¹
        ≤ ∑ k ∈ (Icc 1 N).image (a * ·), (k : ℝ)⁻¹ :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = ∑ b ∈ Icc 1 N, ((a * b : ℕ) : ℝ)⁻¹ := by
          rw [sum_image]; intro x _ y _ h; exact 𝓅                         (by omega) h
      _ = ∑ b ∈ Icc 1 N, (a : ℝ)⁻¹ * (b : ℝ)⁻¹ := by
          apply sum_congr rfl; intro b _; push_cast; rw [mul_inv]
  · intro k a
    simp only [mem_Icc, 𝓜               , mem_filter]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      have := 𝓨             (by omega) h3
      have : 1 ≤ a := 𝕓                     h3 (by omega)
      exact ⟨⟨⟨h1, h2⟩, h3⟩, by omega, by omega⟩
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩
      exact ⟨⟨h1, h2⟩, h3, by omega⟩
theorem sum_divisors_div_le_log (N : ℕ) :
    ∑ k ∈ Icc 1 N, (k.divisors.card : ℝ) / k ≤ (1 + 𝒜        N) ^ 2 := by
  refine (sum_divisors_div_le N).trans ?_
  have h0 : 0 ≤ ∑ a ∈ Icc 1 N, (a : ℝ)⁻¹ := sum_nonneg (fun _ _ => by positivity)
  exact pow_le_pow_left₀ h0 (sum_inv_Icc_le_log N) 2
theorem card_residue_le (N k r : ℕ) (hk : 1 ≤ k) :
    ((Icc 1 N).filter (fun n => n % k = r)).card ≤ N / k + 1 := by
  have : ((Icc 1 N).filter (fun n => n % k = r)).card ≤ (range (N / k + 1)).card := by
    apply card_le_card_of_injOn (fun n => n / k)
    · intro n hn
      simp only [coe_filter, mem_Icc, 𝓛               ] at hn
      simp only [coe_range, 𝕘          ]
      exact 𝔱                 (𝕞                    hn.1.2)
    · intro n hn m hm h
      simp only [coe_filter, mem_Icc, 𝓛               ] at hn hm
      simp only at h
      rw [← 𝔒               n k, ← 𝔒               m k, h, hn.2, hm.2]
  simpa using this
theorem psi_nonneg (x : ℝ) (k l : ℕ) : 0 ≤ psi x k l :=
  sum_nonneg (fun _ _ => 𝒬                                    )
theorem psi_le (x : ℝ) (hx : 1 ≤ x) (k l : ℕ) (hk : 1 ≤ k) :
    psi x k l ≤ 𝒜        x * (x / k + 1) := by
  unfold psi
  have hL : 0 ≤ 𝒜        x := 𝒯               hx
  calc _ ≤ ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n => n % k = l % k), 𝒜        x := by
        apply sum_le_sum
        intro n hn
        simp only [mem_filter, mem_Icc] at hn
        refine 𝒽.trans                                     ?_
        apply 𝒢               (by exact_mod_cast hn.1.1)
        exact (𝔤.mpr           hn.1.2).trans (𝒦            (by linarith))
    _ = ((Icc 1 ⌊x⌋₊).filter (fun n => n % k = l % k)).card * 𝒜        x := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ((⌊x⌋₊ / k : ℕ) + 1 : ℝ) * 𝒜        x := by
        apply mul_le_mul_of_nonneg_right _ hL
        exact_mod_cast card_residue_le _ _ _ hk
    _ ≤ (x / k + 1) * 𝒜        x := by
        apply mul_le_mul_of_nonneg_right _ hL
        have h1 : ((⌊x⌋₊ / k : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) / k := 𝓼              
        have h2 : (⌊x⌋₊ : ℝ) / k ≤ x / k :=
          div_le_div_of_nonneg_right (𝒦            (by linarith)) (by positivity)
        linarith
    _ = _ := by ring
def Mpt : ℝ := 2 + 𝒰        1 * (1 + 1 / 𝒜        2)
theorem Mpt_pos : 0 < Mpt := by unfold Mpt; have := 𝒴            one_lt_two; positivity
theorem abs_err_le (x : ℝ) (hL : 1 ≤ 𝒜        x) (k l : ℕ) (hk : 1 ≤ k) (hkx : (k : ℝ) ≤ x) :
    |psi x k l - x / (𝒞           k : ℝ)| ≤ Mpt * x * 𝒜        x / k := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hx1 : 1 ≤ x := hk1.trans hkx
  have hkpos : (0 : ℝ) < k := by linarith
  have hφ : (0 : ℝ) < 𝒞           k := by exact_mod_cast 𝓋.mpr               (by omega)
  have hl2 := 𝒴            one_lt_two
  set L := 𝒜        x with hLdef
  have hψ0 := psi_nonneg x k l
  have hψ := psi_le x hx1 k l hk
  have hxk : 1 ≤ x / k := by rw [le_div_iff₀ hkpos]; linarith
  have hω : (k.primeFactors.card : ℝ) ≤ L / 𝒜        2 := by
    rw [le_div_iff₀ hl2]
    refine (card_primeFactors_mul_log_two_le k hk).trans ?_
    exact 𝒢               hkpos hkx
  have hdt := div_totient_le k hk
  have hxφ : x / (𝒞           k : ℝ) = (x / k) * ((k : ℝ) / 𝒞           k) := by
    field_simp
  have hxφ_le : x / (𝒞           k : ℝ) ≤ (x / k) * (𝒰        1 * (L + L / 𝒜        2)) := by
    rw [hxφ]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine hdt.trans ?_
    apply mul_le_mul_of_nonneg_left _ (𝓓            1).le
    linarith
  have habs : |psi x k l - x / (𝒞           k : ℝ)| ≤ psi x k l + x / (𝒞           k : ℝ) := by
    rw [abs_le]; constructor <;> nlinarith [div_nonneg (by linarith : (0:ℝ) ≤ x) hφ.le]
  have hψ2 : psi x k l ≤ 2 * L * (x / k) := by nlinarith
  calc _ ≤ _ := habs
    _ ≤ 2 * L * (x / k) + (x / k) * (𝒰        1 * (L + L / 𝒜        2)) := add_le_add hψ2 hxφ_le
    _ = Mpt * x * L / k := by unfold Mpt; field_simp
end LeanLab.HeathBrown1985
end

-- module LeanLab.HeathBrown1985.Lemma2
noncomputable section
namespace LeanLab.HeathBrown1985
open Real Finset Filter
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius
open scoped Classical
def DivMoment2 : Prop :=
  ∃ c : ℝ, ∀ N : ℕ, 1 ≤ N →
    ∑ n ∈ Icc 1 N, (n.divisors.card : ℝ) ^ 2 ≤ c * N * (1 + 𝒜        N) ^ 3
def DivMoment3 : Prop :=
  ∃ c : ℝ, ∀ N : ℕ, 1 ≤ N →
    ∑ n ∈ Icc 1 N, (n.divisors.card : ℝ) ^ 3 ≤ c * N * (1 + 𝒜        N) ^ 7
theorem card_divisors_mul_le (a b : ℕ) :
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  rw [Nat.divisors_mul]; exact Ĉ                 
theorem sum_card_divisors_divisors_le (m : ℕ) (hm : 1 ≤ m) :
    ∑ a ∈ m.divisors, (a.divisors.card : ℝ) ≤ (m.divisors.card : ℝ) ^ 2 := by
  calc ∑ a ∈ m.divisors, (a.divisors.card : ℝ) ≤ ∑ a ∈ m.divisors, (m.divisors.card : ℝ) := by
        apply sum_le_sum
        intro a ha
        have hdvd := 𝔂                       ha
        exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd (by omega) hdvd)
    _ = _ := by rw [sum_const, nsmul_eq_mul, sq]
theorem sum_gcd_divisors_div_le (m N : ℕ) (hm : 1 ≤ m) :
    ∑ t ∈ Icc 1 N, (Nat.gcd t m : ℝ) * (t.divisors.card : ℝ) / t ≤
      (m.divisors.card : ℝ) ^ 2 * (1 + 𝒜        N) ^ 2 := by
  have hg : ∀ t ∈ Icc 1 N, (Nat.gcd t m : ℝ) ≤ ∑ a ∈ m.divisors.filter (· ∣ t), (a : ℝ) := by
    intro t ht
    have hmem : Nat.gcd t m ∈ m.divisors.filter (· ∣ t) := by
      simp only [mem_filter, 𝓜               ]
      exact ⟨⟨𝓳                 t m, by omega⟩, 𝓪                t m⟩
    exact single_le_sum (f := fun a : ℕ => (a : ℝ)) (fun _ _ => by positivity) hmem
  have hD : 0 ≤ ∑ b ∈ Icc 1 N, (b.divisors.card : ℝ) / b :=
    sum_nonneg (fun _ _ => by positivity)
  calc ∑ t ∈ Icc 1 N, (Nat.gcd t m : ℝ) * (t.divisors.card : ℝ) / t
      ≤ ∑ t ∈ Icc 1 N, (∑ a ∈ m.divisors.filter (· ∣ t), (a : ℝ)) * (t.divisors.card : ℝ) / t := by
        apply sum_le_sum; intro t ht
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right (hg t ht) (by positivity)
    _ = ∑ a ∈ m.divisors, ∑ t ∈ (Icc 1 N).filter (a ∣ ·), (a : ℝ) * (t.divisors.card : ℝ) / t := by
        simp_rw [sum_mul, sum_div]
        rw [𝓌                (t' := m.divisors) (s' := fun a => (Icc 1 N).filter (a ∣ ·))]
        intro t a
        simp only [mem_filter]
        tauto
    _ ≤ ∑ a ∈ m.divisors, (a.divisors.card : ℝ) * ∑ b ∈ Icc 1 N, (b.divisors.card : ℝ) / b := by
        apply sum_le_sum; intro a ha
        have ha1 : 1 ≤ a := 𝒷                       ha
        have hsub : (Icc 1 N).filter (a ∣ ·) ⊆ (Icc 1 N).image (a * ·) := by
          intro k hk
          simp only [mem_filter, mem_Icc] at hk
          obtain ⟨⟨hk1, hkN⟩, b, rfl⟩ := hk
          simp only [mem_image, mem_Icc]
          refine ⟨b, ⟨?_, ?_⟩, rfl⟩
          · rcases 𝒵                  b with h | h
            · subst h; simp at hk1
            · exact h
          · exact le_trans (𝓘                      b (by omega)) hkN
        calc ∑ t ∈ (Icc 1 N).filter (a ∣ ·), (a : ℝ) * (t.divisors.card : ℝ) / t
            ≤ ∑ t ∈ (Icc 1 N).image (a * ·), (a : ℝ) * (t.divisors.card : ℝ) / t :=
              sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
          _ = ∑ b ∈ Icc 1 N, (a : ℝ) * ((a * b).divisors.card : ℝ) / ((a * b : ℕ) : ℝ) := by
              rw [sum_image]; intro x _ y _ h; exact 𝓅                         (by omega) h
          _ ≤ ∑ b ∈ Icc 1 N, (a.divisors.card : ℝ) * ((b.divisors.card : ℝ) / b) := by
              apply sum_le_sum; intro b hb
              have hb1 : 1 ≤ b := (mem_Icc.mp hb).1
              have hd : ((a * b).divisors.card : ℝ) ≤ (a.divisors.card : ℝ) * b.divisors.card := by
                exact_mod_cast card_divisors_mul_le a b
              have ha0 : (0 : ℝ) < a := by exact_mod_cast ha1
              have hb0 : (0 : ℝ) < b := by exact_mod_cast hb1
              push_cast
              rw [show (a : ℝ) * ((a * b).divisors.card : ℝ) / (a * b) =
                ((a * b).divisors.card : ℝ) / b by field_simp]
              rw [mul_div_assoc']
              exact div_le_div_of_nonneg_right hd hb0.le
          _ = _ := by rw [mul_sum]
    _ = (∑ a ∈ m.divisors, (a.divisors.card : ℝ)) * ∑ b ∈ Icc 1 N, (b.divisors.card : ℝ) / b := by
        rw [sum_mul]
    _ ≤ (m.divisors.card : ℝ) ^ 2 * (1 + 𝒜        N) ^ 2 :=
        mul_le_mul (sum_card_divisors_divisors_le m hm) (sum_divisors_div_le_log N) hD
          (by positivity)
theorem log_sq_le (y : ℝ) (hy : 1 ≤ y) : 𝒜        y ^ 2 ≤ 4 * y := by
  have hy0 : 0 < y := by linarith
  have hs : 0 < 𝒪         y := 𝔨.mpr             hy0
  have h1 : 𝒜        (𝒪         y) ≤ 𝒪         y - 1 := 𝓉                          hs
  have h2 : 𝒜        y = 2 * 𝒜        (𝒪         y) := by
    rw [← 𝔩             hs, show ((𝒪         y) ^ (2 : ℝ)) = y by
      rw [ē            , 𝔄            hy0.le]]
  have h0 : 0 ≤ 𝒜        y := 𝒯               hy
  have h3 : 𝒜        y ≤ 2 * 𝒪         y := by linarith
  calc 𝒜        y ^ 2 ≤ (2 * 𝒪         y) ^ 2 := pow_le_pow_left₀ h0 h3 2
    _ = 4 * y := by rw [mul_pow, 𝔄            hy0.le]; ring
def resSum (f : ℕ → ℝ) (N k r : ℕ) : ℝ := ∑ n ∈ (Icc 1 N).filter (fun n => n % k = r), f n
theorem sum_Icc_mod_eq (k : ℕ) (hk : 1 ≤ k) (F : ℕ → ℝ) :
    ∑ l ∈ Icc 1 k, F (l % k) = ∑ r ∈ range k, F r := by
  apply 𝓴                (fun l => l % k) (fun r => if r = 0 then k else r)
  · intro l _; simp only [mem_range]; exact 𝔔          _ (by omega)
  · intro r hr
    simp only [mem_range] at hr
    simp only [mem_Icc]
    split_ifs with h <;> omega
  · intro l hl
    simp only [mem_Icc] at hl
    split_ifs with h
    · rcases lt_or_eq_of_le hl.2 with h' | h'
      · rw [𝔴                h'] at h; omega
      · exact h'.symm
    · rcases lt_or_eq_of_le hl.2 with h' | h'
      · exact 𝔴                h'
      · subst h'; simp at h
  · intro r hr
    simp only [mem_range] at hr
    split_ifs with h
    · subst h; simp
    · exact 𝔴                hr
  · intro l _; rfl
theorem delta1_eq (x : ℝ) (k : ℕ) (Q : ℝ) (hk : 1 ≤ k) :
    delta1 x k Q = ∑ r ∈ range k, |resSum (DeltaQ Q) ⌊x⌋₊ k r| := by
  unfold delta1 apSum
  exact sum_Icc_mod_eq k hk (fun r => |resSum (DeltaQ Q) ⌊x⌋₊ k r|)
theorem resSum_split (f : ℕ → ℝ) (N k j r : ℕ) (hk : 1 ≤ k) (hj : 1 ≤ j) :
    resSum f N k r =
      ∑ s ∈ (range (k * j)).filter (fun s => s % k = r), resSum f N (k * j) s := by
  unfold resSum
  rw [← 𝓧                               (s := (Icc 1 N).filter (fun n => n % k = r))
    (t := (range (k * j)).filter (fun s => s % k = r)) (g := fun n => n % (k * j))]
  · apply sum_congr rfl
    intro s hs
    simp only [mem_filter, mem_range] at hs
    apply sum_congr _ (fun _ _ => rfl)
    ext n
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      refine ⟨⟨h1, ?_⟩, h3⟩
      rw [← 𝕔                     n k j, h3, hs.2]
  · intro n hn
    simp only [mem_filter] at hn
    simp only [mem_filter, mem_range]
    refine ⟨𝔔          _ (by positivity), ?_⟩
    rw [𝕔                    , hn.2]
theorem delta1_le_mul (x : ℝ) (k j : ℕ) (Q : ℝ) (hk : 1 ≤ k) (hj : 1 ≤ j) :
    delta1 x k Q ≤ delta1 x (k * j) Q := by
  rw [delta1_eq x k Q hk, delta1_eq x (k * j) Q (𝓇.mpr                      (by positivity))]
  calc ∑ r ∈ range k, |resSum (DeltaQ Q) ⌊x⌋₊ k r|
      ≤ ∑ r ∈ range k, ∑ s ∈ (range (k * j)).filter (fun s => s % k = r),
          |resSum (DeltaQ Q) ⌊x⌋₊ (k * j) s| := by
        apply sum_le_sum; intro r _
        rw [resSum_split _ _ k j r hk hj]
        exact abs_sum_le_sum_abs _ _
    _ = _ := by
        apply 𝓧                              
        intro s _; simp only [mem_range]; exact 𝔔          _ (by omega)
theorem delta1_nonneg (x : ℝ) (k : ℕ) (Q : ℝ) : 0 ≤ delta1 x k Q :=
  sum_nonneg (fun _ _ => abs_nonneg _)
theorem avg_one (x Q : ℝ) (M k : ℕ) (hk : 1 ≤ k) (hkM : k ≤ M) :
    delta1 x k Q / k ≤ (2 / M) * ∑ h ∈ (Ioc M (2 * M)).filter (k ∣ ·), delta1 x h Q := by
  set q := M / k with hq
  have hq1 : 1 ≤ q := (Nat.one_le_div_iff (by omega)).mpr hkM
  have hlt : M < k * (q + 1) := by
    have := Nat.lt_mul_div_succ M (show 0 < k by omega); rw [hq]; linarith
  have hkq : k * q ≤ M := 𝕿              M k
  have h2 : M ≤ 2 * (k * q) := by nlinarith
  have hsub : (Icc 1 q).image (fun i => k * (q + i)) ⊆ (Ioc M (2 * M)).filter (k ∣ ·) := by
    intro h hh
    simp only [mem_image, mem_Icc] at hh
    obtain ⟨i, ⟨hi1, hiq⟩, rfl⟩ := hh
    simp only [mem_filter, mem_Ioc]
    refine ⟨⟨?_, ?_⟩, dvd_mul_right _ _⟩
    · calc M < k * (q + 1) := hlt
        _ ≤ k * (q + i) := 𝒿                   _ (by omega)
    · calc k * (q + i) ≤ k * (q + q) := 𝒿                   _ (by omega)
        _ = 2 * (k * q) := by ring
        _ ≤ 2 * M := by omega
  have hinj : 𝔦         (fun i => k * (q + i)) (Icc 1 q : Set ℕ) := by
    intro a _ b _ hab
    have := 𝓅                         (show 0 < k by omega) hab
    omega
  have hsum : (q : ℝ) * delta1 x k Q ≤
      ∑ h ∈ (Ioc M (2 * M)).filter (k ∣ ·), delta1 x h Q := by
    calc (q : ℝ) * delta1 x k Q = ∑ i ∈ Icc 1 q, delta1 x k Q := by
          rw [sum_const, nsmul_eq_mul]; simp
      _ ≤ ∑ i ∈ Icc 1 q, delta1 x (k * (q + i)) Q := by
          apply sum_le_sum; intro i hi
          exact delta1_le_mul x k (q + i) Q hk (by omega)
      _ = ∑ h ∈ (Icc 1 q).image (fun i => k * (q + i)), delta1 x h Q := by
          rw [sum_image hinj]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => delta1_nonneg _ _ _)
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hMR : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have h2R : (M : ℝ) ≤ 2 * (k * q) := by exact_mod_cast h2
  have hd := delta1_nonneg x k Q
  rw [div_le_iff₀ hkR]
  calc delta1 x k Q = (2 / M) * (M / 2 * delta1 x k Q) := by field_simp
    _ ≤ (2 / M) * ((k * q) * delta1 x k Q) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ hd; linarith
    _ ≤ (2 / M) * ((∑ h ∈ (Ioc M (2 * M)).filter (k ∣ ·), delta1 x h Q) * k) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith
    _ = _ := by ring
theorem sum_avg (x Q : ℝ) (M : ℕ) (hM : 1 ≤ M) :
    ∑ k ∈ Icc 1 M, delta1 x k Q / k ≤
      (2 / M) * ∑ h ∈ Ioc M (2 * M), (h.divisors.card : ℝ) * delta1 x h Q := by
  calc ∑ k ∈ Icc 1 M, delta1 x k Q / k
      ≤ ∑ k ∈ Icc 1 M, (2 / M) * ∑ h ∈ (Ioc M (2 * M)).filter (k ∣ ·), delta1 x h Q := by
        apply sum_le_sum; intro k hk
        exact avg_one x Q M k (mem_Icc.mp hk).1 (mem_Icc.mp hk).2
    _ = (2 / M) * ∑ h ∈ Ioc M (2 * M), ∑ k ∈ (Icc 1 M).filter (· ∣ h), delta1 x h Q := by
        rw [← mul_sum]; congr 1
        rw [𝓌                (t' := Ioc M (2 * M)) (s' := fun h => (Icc 1 M).filter (· ∣ h))]
        intro k h; simp only [mem_filter]; tauto
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply sum_le_sum; intro h hh
        rw [sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (delta1_nonneg _ _ _)
        have hh0 : h ≠ 0 := by simp only [mem_Ioc] at hh; omega
        exact_mod_cast card_le_card (fun k hk => by
          simp only [mem_filter, mem_Icc] at hk
          exact 𝓜.mpr                ⟨hk.2, hh0⟩)
def delta2 (f : ℕ → ℝ) (N h : ℕ) : ℝ := ∑ r ∈ range h, (resSum f N h r) ^ 2
theorem delta1_sq_le (x : ℝ) (h : ℕ) (Q : ℝ) (hh : 1 ≤ h) :
    delta1 x h Q ^ 2 ≤ h * delta2 (DeltaQ Q) ⌊x⌋₊ h := by
  rw [delta1_eq x h Q hh]
  unfold delta2
  have := sq_sum_le_card_mul_sum_sq (s := range h) (f := fun r => |resSum (DeltaQ Q) ⌊x⌋₊ h r|)
  simpa [sq_abs] using this
theorem delta2_nonneg (f : ℕ → ℝ) (N h : ℕ) : 0 ≤ delta2 f N h :=
  sum_nonneg (fun _ _ => sq_nonneg _)
theorem cauchy_main (x Q : ℝ) (M : ℕ) (hM : 1 ≤ M) (W : ℝ)
    (hW : ∑ h ∈ Ioc M (2 * M), (h.divisors.card : ℝ) ^ 2 ≤ W) :
    (∑ k ∈ Icc 1 M, delta1 x k Q / k) ^ 2 ≤
      (4 / (M : ℝ) ^ 2) * W * (2 * M * ∑ h ∈ Ioc M (2 * M), delta2 (DeltaQ Q) ⌊x⌋₊ h) := by
  have hMR : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  set T := ∑ k ∈ Icc 1 M, delta1 x k Q / k
  set U := ∑ h ∈ Ioc M (2 * M), (h.divisors.card : ℝ) * delta1 x h Q
  have hT0 : 0 ≤ T := sum_nonneg (fun k _ => div_nonneg (delta1_nonneg _ _ _) (by positivity))
  have hTU : T ≤ (2 / M) * U := sum_avg x Q M hM
  have hU2 : U ^ 2 ≤ (∑ h ∈ Ioc M (2 * M), (h.divisors.card : ℝ) ^ 2) *
      ∑ h ∈ Ioc M (2 * M), delta1 x h Q ^ 2 := sum_mul_sq_le_sq_mul_sq _ _ _
  have hd1 : ∑ h ∈ Ioc M (2 * M), delta1 x h Q ^ 2 ≤
      2 * M * ∑ h ∈ Ioc M (2 * M), delta2 (DeltaQ Q) ⌊x⌋₊ h := by
    rw [mul_sum]; apply sum_le_sum; intro h hh
    simp only [mem_Ioc] at hh
    refine (delta1_sq_le x h Q (by omega)).trans ?_
    apply mul_le_mul_of_nonneg_right _ (delta2_nonneg _ _ _)
    exact_mod_cast hh.2
  have hS0 : 0 ≤ ∑ h ∈ Ioc M (2 * M), delta1 x h Q ^ 2 := sum_nonneg (fun _ _ => sq_nonneg _)
  have hW0 : 0 ≤ W := le_trans (sum_nonneg (fun _ _ => sq_nonneg _)) hW
  calc T ^ 2 ≤ ((2 / M) * U) ^ 2 := pow_le_pow_left₀ hT0 hTU 2
    _ = (4 / (M : ℝ) ^ 2) * U ^ 2 := by ring
    _ ≤ (4 / (M : ℝ) ^ 2) * ((∑ h ∈ Ioc M (2 * M), (h.divisors.card : ℝ) ^ 2) *
          ∑ h ∈ Ioc M (2 * M), delta1 x h Q ^ 2) :=
        mul_le_mul_of_nonneg_left hU2 (by positivity)
    _ ≤ (4 / (M : ℝ) ^ 2) * (W * (2 * M * ∑ h ∈ Ioc M (2 * M), delta2 (DeltaQ Q) ⌊x⌋₊ h)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul hW hd1 hS0 hW0
    _ = _ := by ring
def up (f : ℕ → ℝ) (N h m : ℕ) : ℝ :=
  ∑ n ∈ (Icc 1 N).filter (fun n => m < n ∧ n % h = m % h), f n
theorem delta2_expand (f : ℕ → ℝ) (N h : ℕ) (hh : 1 ≤ h) :
    delta2 f N h = ∑ m ∈ Icc 1 N, f m ^ 2 + 2 * ∑ m ∈ Icc 1 N, f m * up f N h m := by
  unfold delta2
  have e1 : ∑ r ∈ range h, (resSum f N h r) ^ 2 =
      ∑ m ∈ Icc 1 N, f m * ∑ n ∈ (Icc 1 N).filter (fun n => n % h = m % h), f n := by
    have : ∀ r ∈ range h, (resSum f N h r) ^ 2 =
        ∑ m ∈ (Icc 1 N).filter (fun m => m % h = r),
          f m * ∑ n ∈ (Icc 1 N).filter (fun n => n % h = m % h), f n := by
      intro r _
      rw [sq]
      unfold resSum
      rw [sum_mul]
      apply sum_congr rfl
      intro m hm
      simp only [mem_filter] at hm
      rw [hm.2]
    rw [sum_congr rfl this]
    apply 𝓧                               (g := fun m => m % h)
    intro m _; simp only [mem_range]; exact 𝔔          _ (by omega)
  rw [e1]
  have e2 : ∀ m ∈ Icc 1 N, ∑ n ∈ (Icc 1 N).filter (fun n => n % h = m % h), f n =
      f m + up f N h m + ∑ n ∈ (Icc 1 N).filter (fun n => n < m ∧ n % h = m % h), f n := by
    intro m hm
    have hsplit : (Icc 1 N).filter (fun n => n % h = m % h) =
        {m} ∪ ((Icc 1 N).filter (fun n => m < n ∧ n % h = m % h) ∪
          (Icc 1 N).filter (fun n => n < m ∧ n % h = m % h)) := by
      ext n; simp only [mem_filter, mem_union, mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩
        rcases lt_trichotomy n m with h3 | h3 | h3
        · exact Or.inr (Or.inr ⟨h1, h3, h2⟩)
        · exact Or.inl h3
        · exact Or.inr (Or.inl ⟨h1, h3, h2⟩)
      · rintro (h3 | ⟨h1, _, h2⟩ | ⟨h1, _, h2⟩)
        · subst h3; exact ⟨hm, rfl⟩
        · exact ⟨h1, h2⟩
        · exact ⟨h1, h2⟩
    rw [hsplit, sum_union, sum_union, sum_singleton, up]
    · ring
    · rw [disjoint_filter]; intro n _ h1 h2; omega
    · rw [disjoint_singleton_left]
      simp only [mem_union, mem_filter, not_or, not_and]
      exact ⟨fun _ h => absurd h (lt_irrefl m), fun _ h => absurd h (lt_irrefl m)⟩
  rw [sum_congr rfl (fun m hm => by rw [e2 m hm])]
  simp_rw [mul_add, sum_add_distrib]
  have e3 : ∑ m ∈ Icc 1 N, f m * ∑ n ∈ (Icc 1 N).filter (fun n => n < m ∧ n % h = m % h), f n =
      ∑ m ∈ Icc 1 N, f m * up f N h m := by
    simp_rw [mul_sum, up, mul_sum]
    rw [𝓌                (t' := Icc 1 N)
      (s' := fun n => (Icc 1 N).filter (fun m => n < m ∧ m % h = n % h))]
    · apply sum_congr rfl; intro n _; apply sum_congr rfl; intro m _; ring
    · intro m n
      simp only [mem_filter]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h1, h3, h4.symm⟩, h2⟩
      · rintro ⟨⟨h1, h3, h4⟩, h2⟩; exact ⟨h1, h2, h3, h4.symm⟩
  rw [e3]
  simp_rw [sq]
  ring
def inner (f : ℕ → ℝ) (N M m t : ℕ) : ℝ :=
  ∑ n ∈ (Icc 1 N).filter (fun n => m + M * t < n ∧ n ≤ m + 2 * M * t ∧ n % t = m % t), f n
theorem mod_eq_iff_dvd_sub {m n h : ℕ} (hmn : m < n) : n % h = m % h ↔ h ∣ n - m := by
  rw [eq_comm]; exact 𝓈                  hmn.le
theorem sum_up_eq (f : ℕ → ℝ) (N M m : ℕ) :
    ∑ h ∈ Ioc M (2 * M), up f N h m = ∑ t ∈ Icc 1 N, inner f N M m t := by
  unfold up inner
  rw [𝓌                (t' := (Icc 1 N).filter (fun n => m < n))
      (s' := fun n => (Ioc M (2 * M)).filter (fun h => n % h = m % h))]
  rw [𝓌                (s := Icc 1 N) (t' := (Icc 1 N).filter (fun n => m < n))
      (s' := fun n => (Icc 1 N).filter
        (fun t => m + M * t < n ∧ n ≤ m + 2 * M * t ∧ n % t = m % t))]
  · apply sum_congr rfl
    intro n hn
    simp only [mem_filter, mem_Icc] at hn
    rw [sum_const, sum_const]
    congr 1
    apply ć                 (fun h => (n - m) / h) (fun t => (n - m) / t)
    · intro h hh
      simp only [mem_coe, mem_filter, mem_Ioc] at hh
      obtain ⟨⟨hM, h2M⟩, hmod⟩ := hh
      have hd := (mod_eq_iff_dvd_sub hn.2).mp hmod
      obtain ⟨t, ht⟩ := hd
      have hpos : 0 < h := by omega
      have htv : (n - m) / h = t := by rw [ht]; exact 𝓂                       t hpos
      simp only [mem_coe, mem_filter, mem_Icc]
      rw [htv]
      have ht1 : 1 ≤ t := by
        rcases 𝒵                  t with h0 | h0
        · subst h0; omega
        · exact h0
      have hlt : t ≤ n - m := by rw [ht]; exact 𝓘                      t hpos
      refine ⟨⟨ht1, by omega⟩, ?_, ?_, ?_⟩
      · have : M * t < h * t := Nat.mul_lt_mul_of_pos_right hM ht1
        omega
      · have : h * t ≤ 2 * M * t := 𝔑                    t h2M
        omega
      · exact (mod_eq_iff_dvd_sub hn.2).mpr ⟨h, by rw [ht]; ring⟩
    · intro t ht
      simp only [mem_coe, mem_filter, mem_Icc] at ht
      obtain ⟨⟨ht1, _⟩, hlo, hhi, hmod⟩ := ht
      have hmn : m < n := by omega
      have hd := (mod_eq_iff_dvd_sub hmn).mp hmod
      obtain ⟨h, hh⟩ := hd
      have htv : (n - m) / t = h := by rw [hh]; exact 𝓂                       h (by omega)
      simp only [mem_coe, mem_filter, mem_Ioc]
      rw [htv]
      refine ⟨⟨?_, ?_⟩, (mod_eq_iff_dvd_sub hmn).mpr ⟨t, by rw [hh]; ring⟩⟩
      · by_contra hc
        have : t * h ≤ t * M := 𝒿                   t (by omega)
        have : M * t = t * M := 𝓥            M t
        omega
      · by_contra hc
        have : t * (2 * M) < t * h := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        have : 2 * M * t = t * (2 * M) := by ring
        omega
    · intro h hh
      simp only [mem_coe, mem_filter, mem_Ioc] at hh
      have hd := (mod_eq_iff_dvd_sub hn.2).mp hh.2
      exact 𝕺                hd (by omega)
    · intro t ht
      simp only [mem_coe, mem_filter, mem_Icc] at ht
      obtain ⟨⟨ht1, _⟩, hlo, hhi, hmod⟩ := ht
      have hmn : m < n := by omega
      exact 𝕺                ((mod_eq_iff_dvd_sub hmn).mp hmod) (by omega)
  · intro t n
    simp only [mem_filter, mem_Icc]
    omega
  · intro h n
    simp only [mem_filter, mem_Ioc, mem_Icc]
    omega
theorem inner_eq (f : ℕ → ℝ) (N M m t : ℕ) :
    inner f N M m t =
      resSum f (min (m + 2 * M * t) N) t (m % t) - resSum f (min (m + M * t) N) t (m % t) := by
  unfold inner resSum
  have h2 : 2 * M * t = M * t + M * t := by ring
  rw [h2]
  rw [eq_sub_iff_add_eq]
  rw [← sum_filter_add_sum_filter_not ((Icc 1 (min (m + (M * t + M * t)) N)).filter
    (fun n => n % t = m % t)) (fun n => n ≤ min (m + M * t) N)]
  rw [add_comm]
  congr 1
  · apply sum_congr _ (fun _ _ => rfl)
    ext n; simp only [mem_filter, mem_Icc]; omega
  · apply sum_congr _ (fun _ _ => rfl)
    ext n; simp only [mem_filter, mem_Icc]; omega
theorem abs_DeltaQ_le (B K5 x : ℝ) (hB : 0 < B)
    (h5 : ∀ Q : ℝ, 2 ≤ Q → ∀ n : ℕ, 1 ≤ n →
      |LambdaQ Q n| ≤ K5 * (n.divisors.card : ℝ) * 𝒜        Q ^ 2)
    (hL1 : 1 ≤ 𝒜        x) (hQ2 : 2 ≤ 𝒜        x ^ B) (n : ℕ) (hn : 1 ≤ n)
    (hnx : (n : ℝ) ≤ x) :
    |DeltaQ (𝒜        x ^ B) n| ≤ (4 * B ^ 2 * |K5| + 1) * 𝒜        x * (n.divisors.card : ℝ) := by
  set L := 𝒜        x
  have hL0 : 0 < L := by linarith
  have hd1 : (1 : ℝ) ≤ n.divisors.card := by
    exact_mod_cast 𝓇.mpr                      (by
      rw [Ne, 𝔣                  , 𝕕                    ]; omega)
  have hlogQ : 𝒜        (L ^ B) ^ 2 ≤ B ^ 2 * (4 * L) := by
    rw [𝔩             hL0, mul_pow]
    exact mul_le_mul_of_nonneg_left (log_sq_le L hL1) (by positivity)
  have hLQ := h5 _ hQ2 n hn
  have hLam : Λ n ≤ L := by
    refine 𝒽.trans                                     ?_
    exact 𝒢               (by exact_mod_cast hn) hnx
  have hLam0 : 0 ≤ Λ n := 𝒬                                    
  unfold DeltaQ
  have hA : |LambdaQ (L ^ B) n| ≤ |K5| * (n.divisors.card : ℝ) * (B ^ 2 * (4 * L)) := by
    refine hLQ.trans ?_
    calc K5 * (n.divisors.card : ℝ) * 𝒜        (L ^ B) ^ 2
        ≤ |K5| * (n.divisors.card : ℝ) * 𝒜        (L ^ B) ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hlogQ (by positivity)
  calc |LambdaQ (L ^ B) n - Λ n| ≤ |LambdaQ (L ^ B) n| + |Λ n| := abs_sub _ _
    _ ≤ |K5| * (n.divisors.card : ℝ) * (B ^ 2 * (4 * L)) + L * n.divisors.card := by
        rw [abs_of_nonneg hLam0]
        apply add_le_add hA
        nlinarith
    _ = _ := by ring
set_option maxHeartbeats 1000000 in
theorem abs_inner_le (x Q A K7 : ℝ) (M m t : ℕ)
    (h7 : ∀ y : ℝ, 2 ≤ y → ∀ Q' : ℝ, 1 ≤ Q' → Q' ≤ y → ∀ k l : ℕ, 1 ≤ k → (k : ℝ) ≤ y →
      |apSum (DeltaQ Q') y k l| ≤
        K7 * (Q' * 𝒜        y ^ 2 + y * 𝒜        y / (k * Q') * (Nat.gcd k l : ℝ) *
          (k.divisors.card : ℝ) + y * 𝒜        y ^ (-A)))
    (hA0 : 0 < A) (hL1 : 1 ≤ 𝒜        x) (hQ1 : 1 ≤ Q) (hM2 : 2 ≤ M) (hMQ : Q ≤ M)
    (hMx : x ≤ (M : ℝ) ^ 2) (hxM : x ≤ 2 * Q * M) (hQ3 : 2 * Q ^ 3 * 𝒜        x ≤ x)
    (hA : 2 * Q ^ 2 * (𝒜        x / 2) ^ (-A) ≤ 𝒜        x) (ht : 1 ≤ t) :
    |inner (DeltaQ Q) ⌊x⌋₊ M m t| ≤
      6 * |K7| * (x * 𝒜        x / (t * Q) * (Nat.gcd t m : ℝ) * (t.divisors.card : ℝ)) := by
  set L := 𝒜        x with hLdef
  set N := ⌊x⌋₊
  have hL0 : 0 < L := by linarith
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hQ3
  have hQ0 : 0 < Q := by linarith
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have htpos : (0 : ℝ) < t := by linarith
  have hMR : (2 : ℝ) ≤ M := by exact_mod_cast hM2
  have hg : (1 : ℝ) ≤ Nat.gcd t m := by
    rcases 𝒵                  m with hm | hm
    · subst hm; simp only [Nat.gcd_zero_right]; exact htR
    · exact_mod_cast 𝓫                       m (by omega)
  have hd : (1 : ℝ) ≤ t.divisors.card := by
    exact_mod_cast 𝓇.mpr                      (by
      rw [Ne, 𝔣                  , 𝕕                    ]; omega)
  set W := x * L / (t * Q) * (Nat.gcd t m : ℝ) * (t.divisors.card : ℝ) with hW
  have hW0 : 0 ≤ W := by positivity
  have hK : 0 ≤ |K7| := abs_nonneg _
  rcases le_or_gt N (m + M * t) with hc | hc
  · rw [inner_eq]
    have h2 : 2 * M * t = M * t + M * t := by ring
    rw [min_eq_right hc, min_eq_right (by omega : N ≤ m + 2 * M * t)]
    simp only [sub_self, abs_zero]
    positivity
  have hNx : (N : ℝ) ≤ x := 𝒦            hx0.le
  have hMt : (M : ℝ) * t < x := by
    have : ((M * t : ℕ) : ℝ) < N := by exact_mod_cast (show M * t < N by omega)
    push_cast at this; linarith
  have ht2Q : (t : ℝ) ≤ 2 * Q := by
    by_contra h; push_neg at h
    have : 2 * Q * M < t * M := by nlinarith
    nlinarith
  have hW1 : x * L / (2 * Q ^ 2) ≤ W := by
    have h1 : x * L / (2 * Q ^ 2) ≤ x * L / (t * Q) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      nlinarith
    have h2 : x * L / (t * Q) ≤ x * L / (t * Q) * (Nat.gcd t m : ℝ) := le_mul_of_one_le_right
      (by positivity) hg
    have h3 : x * L / (t * Q) * (Nat.gcd t m : ℝ) ≤ W := le_mul_of_one_le_right
      (by positivity) hd
    linarith
  have hres : ∀ y : ℕ, m + M * t ≤ y → y ≤ N →
      |resSum (DeltaQ Q) y t (m % t)| ≤ 3 * |K7| * W := by
    intro y hy1 hy2
    have hyR1 : (M : ℝ) * t ≤ y := by
      have : ((M * t : ℕ) : ℝ) ≤ y := by exact_mod_cast (show M * t ≤ y by omega)
      push_cast at this; exact this
    have hMy : (M : ℝ) ≤ y := by nlinarith
    have hy2' : (2 : ℝ) ≤ y := by linarith
    have hyx : (y : ℝ) ≤ x := le_trans (by exact_mod_cast hy2) hNx
    have hty : (t : ℝ) ≤ y := by nlinarith
    have hy0 : (0 : ℝ) < y := by linarith
    have hlogy : 𝒜        y ≤ L := 𝒢               hy0 hyx
    have hlogy0 : 0 ≤ 𝒜        y := 𝒯               (by linarith)
    have hlogyL : L / 2 ≤ 𝒜        y := by
      have h1 : 𝒜        x ≤ 𝒜        ((M : ℝ) ^ 2) := 𝒢               hx0 hMx
      rw [𝓷           ] at h1
      have h2 : 𝒜        M ≤ 𝒜        y := 𝒢               (by linarith) hMy
      push_cast at h1
      linarith
    have he : resSum (DeltaQ Q) y t (m % t) = apSum (DeltaQ Q) (y : ℝ) t m := by
      unfold resSum apSum; rw [𝓑                ]
    rw [he]
    have hb := h7 y hy2' Q hQ1 (by linarith) t m ht hty
    have hpos : 0 ≤ Q * 𝒜        y ^ 2 + y * 𝒜        y / (t * Q) * (Nat.gcd t m : ℝ) *
        (t.divisors.card : ℝ) + y * 𝒜        y ^ (-A) := by positivity
    refine hb.trans ?_
    have e1 : Q * 𝒜        y ^ 2 ≤ W := by
      have : Q * 𝒜        y ^ 2 ≤ Q * L ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogy0 hlogy 2) hQ0.le
      refine this.trans (le_trans ?_ hW1)
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have e2 : y * 𝒜        y / (t * Q) * (Nat.gcd t m : ℝ) * (t.divisors.card : ℝ) ≤ W := by
      rw [hW]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul hyx hlogy hlogy0 hx0.le
    have e3 : y * 𝒜        y ^ (-A) ≤ W := by
      have h1 : 𝒜        y ^ (-A) ≤ (L / 2) ^ (-A) :=
        𝒻                           (by positivity) hlogyL (by linarith)
      have h2 : (L / 2) ^ (-A) ≤ L / (2 * Q ^ 2) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      calc y * 𝒜        y ^ (-A) ≤ x * (L / (2 * Q ^ 2)) :=
            mul_le_mul hyx (h1.trans h2) (by positivity) hx0.le
        _ = x * L / (2 * Q ^ 2) := by ring
        _ ≤ W := hW1
    calc K7 * (Q * 𝒜        y ^ 2 + y * 𝒜        y / (t * Q) * (Nat.gcd t m : ℝ) *
          (t.divisors.card : ℝ) + y * 𝒜        y ^ (-A))
        ≤ |K7| * (Q * 𝒜        y ^ 2 + y * 𝒜        y / (t * Q) * (Nat.gcd t m : ℝ) *
          (t.divisors.card : ℝ) + y * 𝒜        y ^ (-A)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hpos
      _ ≤ |K7| * (W + W + W) := mul_le_mul_of_nonneg_left (by linarith) hK
      _ = 3 * |K7| * W := by ring
  rw [inner_eq]
  have hy1 := hres (min (m + M * t) N) (by omega) (min_le_right _ _)
  have hy2 := hres (min (m + 2 * M * t) N) (by
    have : 2 * M * t = M * t + M * t := by ring
    omega) (min_le_right _ _)
  calc _ ≤ |resSum (DeltaQ Q) (min (m + 2 * M * t) N) t (m % t)| +
        |resSum (DeltaQ Q) (min (m + M * t) N) t (m % t)| := abs_sub _ _
    _ ≤ 3 * |K7| * W + 3 * |K7| * W := add_le_add hy2 hy1
    _ = _ := by ring
theorem S_bound (x Q A K7 c5 c2 c3 : ℝ) (M : ℕ)
    (h7 : ∀ y : ℝ, 2 ≤ y → ∀ Q' : ℝ, 1 ≤ Q' → Q' ≤ y → ∀ k l : ℕ, 1 ≤ k → (k : ℝ) ≤ y →
      |apSum (DeltaQ Q') y k l| ≤
        K7 * (Q' * 𝒜        y ^ 2 + y * 𝒜        y / (k * Q') * (Nat.gcd k l : ℝ) *
          (k.divisors.card : ℝ) + y * 𝒜        y ^ (-A)))
    (hA0 : 0 < A) (hL1 : 1 ≤ 𝒜        x) (hQ1 : 1 ≤ Q) (hM2 : 2 ≤ M) (hMQ : Q ≤ M)
    (hMx : x ≤ (M : ℝ) ^ 2) (hxM : x ≤ 2 * Q * M) (hQ3 : 2 * Q ^ 3 * 𝒜        x ≤ x)
    (hA : 2 * Q ^ 2 * (𝒜        x / 2) ^ (-A) ≤ 𝒜        x)
    (hc5 : 0 ≤ c5)
    (hD : ∀ n ∈ Icc 1 ⌊x⌋₊, |DeltaQ Q n| ≤ c5 * 𝒜        x * (n.divisors.card : ℝ))
    (hN1 : 1 ≤ ⌊x⌋₊)
    (hc2 : ∑ n ∈ Icc 1 ⌊x⌋₊, (n.divisors.card : ℝ) ^ 2 ≤
      c2 * ⌊x⌋₊ * (1 + 𝒜        ⌊x⌋₊) ^ 3)
    (hc3 : ∑ n ∈ Icc 1 ⌊x⌋₊, (n.divisors.card : ℝ) ^ 3 ≤
      c3 * ⌊x⌋₊ * (1 + 𝒜        ⌊x⌋₊) ^ 7) :
    ∑ h ∈ Ioc M (2 * M), delta2 (DeltaQ Q) ⌊x⌋₊ h ≤
      M * (c5 ^ 2 * 𝒜        x ^ 2 * (c2 * ⌊x⌋₊ * (1 + 𝒜        ⌊x⌋₊) ^ 3)) +
      2 * (c5 * 𝒜        x * (6 * |K7| * (x * 𝒜        x / Q)) * (1 + 𝒜        ⌊x⌋₊) ^ 2 *
        (c3 * ⌊x⌋₊ * (1 + 𝒜        ⌊x⌋₊) ^ 7)) := by
  set L := 𝒜        x
  set N := ⌊x⌋₊
  set D := DeltaQ Q
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hQ3
  have hQ0 : 0 < Q := by linarith
  have hlogN : 0 ≤ 1 + 𝒜        N := by
    have := 𝒯               (by exact_mod_cast hN1 : (1 : ℝ) ≤ N); linarith
  have e : ∑ h ∈ Ioc M (2 * M), delta2 D N h =
      M * ∑ m ∈ Icc 1 N, D m ^ 2 + 2 * ∑ m ∈ Icc 1 N, D m * ∑ t ∈ Icc 1 N, inner D N M m t := by
    rw [sum_congr rfl (fun h hh => delta2_expand D N h (by simp only [mem_Ioc] at hh; omega))]
    rw [sum_add_distrib, sum_const, Nat.card_Ioc, nsmul_eq_mul, ← mul_sum]
    congr 2
    · rw [show 2 * M - M = M by omega]
    · rw [sum_comm]
      apply sum_congr rfl; intro m _
      rw [← mul_sum, sum_up_eq]
  rw [e]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc ∑ m ∈ Icc 1 N, D m ^ 2 ≤ ∑ m ∈ Icc 1 N, (c5 * L * (m.divisors.card : ℝ)) ^ 2 := by
          apply sum_le_sum; intro m hm
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hD m hm) 2
      _ = c5 ^ 2 * L ^ 2 * ∑ m ∈ Icc 1 N, (m.divisors.card : ℝ) ^ 2 := by
          rw [mul_sum]; apply sum_congr rfl; intro m _; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hc2 (by positivity)
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have hK : 0 ≤ 6 * |K7| * (x * L / Q) := by positivity
    calc ∑ m ∈ Icc 1 N, D m * ∑ t ∈ Icc 1 N, inner D N M m t
        ≤ ∑ m ∈ Icc 1 N, |D m| * ∑ t ∈ Icc 1 N, |inner D N M m t| := by
          apply sum_le_sum; intro m _
          refine (le_abs_self _).trans ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (abs_nonneg _)
      _ ≤ ∑ m ∈ Icc 1 N, (c5 * L * (m.divisors.card : ℝ)) * (6 * |K7| * (x * L / Q) *
            ((m.divisors.card : ℝ) ^ 2 * (1 + 𝒜        N) ^ 2)) := by
          apply sum_le_sum; intro m hm
          have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
          apply mul_le_mul (hD m hm) _ (sum_nonneg (fun _ _ => abs_nonneg _)) (by positivity)
          calc ∑ t ∈ Icc 1 N, |inner D N M m t|
              ≤ ∑ t ∈ Icc 1 N, 6 * |K7| * (x * L / (t * Q) * (Nat.gcd t m : ℝ) *
                  (t.divisors.card : ℝ)) := by
                apply sum_le_sum; intro t ht
                exact abs_inner_le x Q A K7 M m t h7 hA0 hL1 hQ1 hM2 hMQ hMx hxM hQ3 hA
                  (mem_Icc.mp ht).1
            _ = 6 * |K7| * (x * L / Q) * ∑ t ∈ Icc 1 N,
                  (Nat.gcd t m : ℝ) * (t.divisors.card : ℝ) / t := by
                rw [mul_sum]; apply sum_congr rfl; intro t ht
                have : (0 : ℝ) < t := by exact_mod_cast (mem_Icc.mp ht).1
                field_simp
            _ ≤ _ := mul_le_mul_of_nonneg_left (sum_gcd_divisors_div_le m N hm1) hK
      _ = c5 * L * (6 * |K7| * (x * L / Q)) * (1 + 𝒜        N) ^ 2 *
            ∑ m ∈ Icc 1 N, (m.divisors.card : ℝ) ^ 3 := by
          rw [mul_sum]; apply sum_congr rfl; intro m _; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hc3 (by positivity)
theorem sq_le_to_le (T C x L Q : ℝ) (hT : 0 ≤ T) (hC : 0 ≤ C) (hx : 0 ≤ x) (hL : 0 ≤ L)
    (hQ : 0 < Q) (h : T ^ 2 ≤ C * x ^ 2 * L ^ 14 / Q) :
    T ≤ 𝒪         C * x * Q ^ (-(1 : ℝ) / 2) * L ^ 7 := by
  have hq : Q ^ (-(1 : ℝ) / 2) = (𝒪         Q)⁻¹ := by
    rw [show (-(1 : ℝ) / 2) = -(1 / 2) by ring, 𝓗             hQ.le, 𝓲                ]
  rw [hq]
  have hsQ : 0 < 𝒪         Q := 𝔨.mpr             hQ
  have hR : 0 ≤ 𝒪         C * x * (𝒪         Q)⁻¹ * L ^ 7 := by positivity
  apply le_of_pow_le_pow_left₀ two_ne_zero hR
  refine h.trans (le_of_eq ?_)
  rw [mul_pow, mul_pow, mul_pow, 𝔄            hC, inv_pow, 𝔄            hQ.le]
  ring
theorem lemma2_big (B A K7 K5 c2 c3 : ℝ) (hB : 0 < B) (hA0 : 0 < A)
    (h7 : ∀ y : ℝ, 2 ≤ y → ∀ Q' : ℝ, 1 ≤ Q' → Q' ≤ y → ∀ k l : ℕ, 1 ≤ k → (k : ℝ) ≤ y →
      |apSum (DeltaQ Q') y k l| ≤
        K7 * (Q' * 𝒜        y ^ 2 + y * 𝒜        y / (k * Q') * (Nat.gcd k l : ℝ) *
          (k.divisors.card : ℝ) + y * 𝒜        y ^ (-A)))
    (h5 : ∀ Q : ℝ, 2 ≤ Q → ∀ n : ℕ, 1 ≤ n →
      |LambdaQ Q n| ≤ K5 * (n.divisors.card : ℝ) * 𝒜        Q ^ 2)
    (hc2 : ∀ N : ℕ, 1 ≤ N →
      ∑ n ∈ Icc 1 N, (n.divisors.card : ℝ) ^ 2 ≤ c2 * N * (1 + 𝒜        N) ^ 3)
    (hc3 : ∀ N : ℕ, 1 ≤ N →
      ∑ n ∈ Icc 1 N, (n.divisors.card : ℝ) ^ 3 ≤ c3 * N * (1 + 𝒜        N) ^ 7)
    (x : ℝ) (hL1 : 1 ≤ 𝒜        x) (hQ2 : 2 ≤ 𝒜        x ^ B)
    (hQ3 : 2 * (𝒜        x ^ B) ^ 3 * 𝒜        x ≤ x)
    (hA : 2 * (𝒜        x ^ B) ^ 2 * (𝒜        x / 2) ^ (-A) ≤ 𝒜        x) :
    ∑ k ∈ Icc 1 ⌊x / 𝒜        x ^ B⌋₊, delta1 x k (𝒜        x ^ B) / k ≤
      𝒪         (128 * c2 * (8 * (4 * B ^ 2 * |K5| + 1) ^ 2 * c2 +
        6144 * (4 * B ^ 2 * |K5| + 1) * |K7| * c3)) *
        x * (𝒜        x ^ B) ^ (-(1 : ℝ) / 2) * 𝒜        x ^ 7 := by
  set L := 𝒜        x with hLdef
  set Q := L ^ B with hQdef
  set c5 := 4 * B ^ 2 * |K5| + 1 with hc5def
  have hc5 : 0 ≤ c5 := by positivity
  have hL0 : 0 < L := by linarith
  have hQ0 : 0 < Q := by linarith
  have hQ1 : 1 ≤ Q := by linarith
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hQ3
  have hxQ3 : 2 * Q ^ 3 ≤ x := by nlinarith [pow_pos hQ0 3]
  have hx2 : 2 ≤ x := by nlinarith [pow_pos hQ0 3]
  have hc2_1 : 1 ≤ c2 := by have := hc2 1 le_rfl; simpa using this
  have hc3_1 : 1 ≤ c3 := by have := hc3 1 le_rfl; simpa using this
  set M := ⌊x / Q⌋₊ with hMdef
  have hMle : (M : ℝ) ≤ x / Q := 𝒦            (by positivity)
  have hMge : x / Q - 1 < M := by have := 𝓏                    (x / Q); linarith
  have hxQ : 2 * Q ^ 2 ≤ x / Q := by
    rw [le_div_iff₀ hQ0]; nlinarith
  have hMR2 : (2 : ℝ) ≤ M := by nlinarith
  have hM2 : 2 ≤ M := by exact_mod_cast hMR2
  have hMQ : Q ≤ M := by nlinarith
  have hxM : x ≤ 2 * Q * M := by
    have : x / Q * Q = x := div_mul_cancel₀ x hQ0.ne'
    nlinarith
  have hMx : x ≤ (M : ℝ) ^ 2 := by
    have h1 : x / (2 * Q) ≤ M := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have h2 : x ≤ (x / (2 * Q)) ^ 2 := by
      rw [div_pow, le_div_iff₀ (by positivity)]
      nlinarith
    nlinarith [div_nonneg hx0.le (by positivity : (0:ℝ) ≤ 2 * Q)]
  set N := ⌊x⌋₊ with hNdef
  have hN1 : 1 ≤ N := 𝓆            (by norm_num; linarith)
  have hNx : (N : ℝ) ≤ x := 𝒦            hx0.le
  have hP : 1 + 𝒜        N ≤ 2 * L := by
    have : 𝒜        N ≤ L := 𝒢               (by exact_mod_cast hN1) hNx
    linarith
  have hP0 : 0 ≤ 1 + 𝒜        N := by
    have := 𝒯               (by exact_mod_cast hN1 : (1 : ℝ) ≤ N); linarith
  have hD : ∀ n ∈ Icc 1 N, |DeltaQ Q n| ≤ c5 * L * (n.divisors.card : ℝ) := by
    intro n hn
    have hn1 := (mem_Icc.mp hn).1
    have hnx : (n : ℝ) ≤ x := le_trans (by exact_mod_cast (mem_Icc.mp hn).2) hNx
    exact abs_DeltaQ_le B K5 x hB h5 hL1 hQ2 n hn1 hnx
  have hS := S_bound x Q A K7 c5 c2 c3 M h7 hA0 hL1 hQ1 hM2 hMQ hMx hxM hQ3 hA hc5 hD hN1
    (hc2 N hN1) (hc3 N hN1)
  set S := ∑ h ∈ Ioc M (2 * M), delta2 (DeltaQ Q) N h
  have hS' : S ≤ x ^ 2 / Q * L ^ 11 * (8 * c5 ^ 2 * c2 + 6144 * c5 * |K7| * c3) := by
    refine hS.trans ?_
    have hK : 0 ≤ |K7| := abs_nonneg _
    have hL5 : L ^ 5 ≤ L ^ 11 := pow_le_pow_right₀ hL1 (by norm_num)
    have e1 : (M : ℝ) * (c5 ^ 2 * L ^ 2 * (c2 * N * (1 + 𝒜        N) ^ 3)) ≤
        x / Q * (c5 ^ 2 * L ^ 2 * (c2 * x * (2 * L) ^ 3)) := by gcongr
    have e2 : 2 * (c5 * L * (6 * |K7| * (x * L / Q)) * (1 + 𝒜        N) ^ 2 *
        (c3 * N * (1 + 𝒜        N) ^ 7)) ≤
        2 * (c5 * L * (6 * |K7| * (x * L / Q)) * (2 * L) ^ 2 * (c3 * x * (2 * L) ^ 7)) := by
      gcongr
    have e3 : x / Q * (c5 ^ 2 * L ^ 2 * (c2 * x * (2 * L) ^ 3)) =
        x ^ 2 / Q * L ^ 5 * (8 * c5 ^ 2 * c2) := by ring
    have e4 : 2 * (c5 * L * (6 * |K7| * (x * L / Q)) * (2 * L) ^ 2 * (c3 * x * (2 * L) ^ 7)) =
        x ^ 2 / Q * L ^ 11 * (6144 * c5 * |K7| * c3) := by ring
    have e5 : x ^ 2 / Q * L ^ 5 * (8 * c5 ^ 2 * c2) ≤ x ^ 2 / Q * L ^ 11 * (8 * c5 ^ 2 * c2) := by
      gcongr
    refine (add_le_add e1 e2).trans ?_
    rw [e3, e4]
    have e6 : x ^ 2 / Q * L ^ 11 * (8 * c5 ^ 2 * c2 + 6144 * c5 * |K7| * c3) =
        x ^ 2 / Q * L ^ 11 * (8 * c5 ^ 2 * c2) + x ^ 2 / Q * L ^ 11 * (6144 * c5 * |K7| * c3) := by
      ring
    linarith
  have hW : ∑ h ∈ Ioc M (2 * M), (h.divisors.card : ℝ) ^ 2 ≤
      c2 * (2 * M : ℕ) * (1 + 𝒜        (2 * M : ℕ)) ^ 3 := by
    refine le_trans ?_ (hc2 (2 * M) (by omega))
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => sq_nonneg _)
    intro h hh; simp only [mem_Ioc] at hh; simp only [mem_Icc]; omega
  have hC := cauchy_main x Q M (by omega) _ hW
  have h2M : (1 + 𝒜        (2 * M : ℕ)) ≤ 2 * L := by
    have h1 : ((2 * M : ℕ) : ℝ) ≤ x := by
      push_cast
      have : x / Q ≤ x / 2 := div_le_div_of_nonneg_left hx0.le (by norm_num) hQ2
      linarith
    have : 𝒜        (2 * M : ℕ) ≤ L := 𝒢               (by positivity) h1
    linarith
  have h2M0 : 0 ≤ 1 + 𝒜        (2 * M : ℕ) := by
    have := 𝒯               (by exact_mod_cast (show 1 ≤ 2 * M by omega) : (1 : ℝ) ≤ (2 * M : ℕ))
    linarith
  have hMpos : (0 : ℝ) < M := by linarith
  have hS0 : 0 ≤ S := sum_nonneg (fun _ _ => delta2_nonneg _ _ _)
  set T := ∑ k ∈ Icc 1 M, delta1 x k Q / k
  have hT2 : T ^ 2 ≤ 128 * c2 * (8 * c5 ^ 2 * c2 + 6144 * c5 * |K7| * c3) * x ^ 2 * L ^ 14 / Q := by
    refine hC.trans ?_
    have e : (4 / (M : ℝ) ^ 2) * (c2 * ((2 * M : ℕ) : ℝ) * (1 + 𝒜        (2 * M : ℕ)) ^ 3) *
        (2 * M * S) = 16 * c2 * (1 + 𝒜        (2 * M : ℕ)) ^ 3 * S := by
      push_cast; field_simp; ring
    rw [e]
    have hc0 : 0 ≤ 16 * c2 := by linarith
    calc 16 * c2 * (1 + 𝒜        (2 * M : ℕ)) ^ 3 * S ≤ 16 * c2 * (2 * L) ^ 3 *
          (x ^ 2 / Q * L ^ 11 * (8 * c5 ^ 2 * c2 + 6144 * c5 * |K7| * c3)) := by
          gcongr
      _ = _ := by ring
  have hT0 : 0 ≤ T := sum_nonneg (fun k _ => div_nonneg (delta1_nonneg _ _ _) (by positivity))
  have hsub : ∑ k ∈ Icc 1 M, delta1 x k Q / k = T := rfl
  have hfin := sq_le_to_le T _ x L Q hT0 (by positivity) hx0.le hL0.le hQ0 hT2
  calc _ = T := rfl
    _ ≤ _ := by
      refine hfin.trans (le_of_eq ?_)
      congr 3
theorem abs_LambdaQ_le_cube (Q : ℝ) (hQ : 0 ≤ Q) (n : ℕ) : |LambdaQ Q n| ≤ Q ^ 3 := by
  unfold LambdaQ
  set F := ⌊Q⌋₊
  have hF : (F : ℝ) ≤ Q := 𝒦            hQ
  have hterm : ∀ q ∈ Icc 1 F, |((μ q : ℝ) ^ 2 / (𝒞           q : ℝ)) *
      ∑ d ∈ (n.gcd q).divisors, (d : ℝ) * (μ d : ℝ)| ≤ (F : ℝ) ^ 2 := by
    intro q hq
    have hq1 := (mem_Icc.mp hq).1
    have hqF := (mem_Icc.mp hq).2
    have hφ : (1 : ℝ) ≤ 𝒞           q := by exact_mod_cast 𝓋.mpr               (by omega)
    have hμ : (μ q : ℝ) ^ 2 ≤ 1 := by
      have h := 𝒳                                     (n := q)
      have h' : |(μ q : ℝ)| ≤ 1 := by exact_mod_cast h
      nlinarith [abs_nonneg (μ q : ℝ), sq_abs (μ q : ℝ)]
    have hc : 0 ≤ (μ q : ℝ) ^ 2 / (𝒞           q : ℝ) := by positivity
    have hc1 : (μ q : ℝ) ^ 2 / (𝒞           q : ℝ) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    have hg : n.gcd q ≤ q := 𝓨             (by omega) (𝓳                 n q)
    have hsum : |∑ d ∈ (n.gcd q).divisors, (d : ℝ) * (μ d : ℝ)| ≤ (F : ℝ) ^ 2 := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ d ∈ (n.gcd q).divisors, |(d : ℝ) * (μ d : ℝ)|
          ≤ ∑ d ∈ (n.gcd q).divisors, (F : ℝ) := by
            apply sum_le_sum; intro d hd
            rw [abs_mul, 𝔞           ]
            have h1 : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast 𝒳                                    
            have h2 : (d : ℝ) ≤ F := by
              exact_mod_cast (𝔅              hd).trans (hg.trans hqF)
            nlinarith [abs_nonneg (μ d : ℝ), (𝔡               d : (0:ℝ) ≤ d)]
        _ = ((n.gcd q).divisors.card : ℝ) * F := by rw [sum_const, nsmul_eq_mul]
        _ ≤ (F : ℝ) * F := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact_mod_cast (𝔗                         _).trans (hg.trans hqF)
        _ = _ := by ring
    rw [abs_mul, abs_of_nonneg hc]
    calc _ ≤ 1 * (F : ℝ) ^ 2 := mul_le_mul hc1 hsum (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  calc _ ≤ ∑ q ∈ Icc 1 F, |((μ q : ℝ) ^ 2 / (𝒞           q : ℝ)) *
        ∑ d ∈ (n.gcd q).divisors, (d : ℝ) * (μ d : ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ q ∈ Icc 1 F, (F : ℝ) ^ 2 := sum_le_sum hterm
    _ = (F : ℝ) ^ 3 := by rw [sum_const, 𝓁           , nsmul_eq_mul]; push_cast; ring
    _ ≤ Q ^ 3 := pow_le_pow_left₀ (by positivity) hF 3
theorem delta1_div_le (x Q : ℝ) (k : ℕ) (hk : 1 ≤ k) :
    delta1 x k Q / k ≤ ∑ n ∈ Icc 1 ⌊x⌋₊, |DeltaQ Q n| := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  rw [div_le_iff₀ hkR]
  unfold delta1 apSum
  calc ∑ l ∈ Icc 1 k, |∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n => n % k = l % k), DeltaQ Q n|
      ≤ ∑ l ∈ Icc 1 k, ∑ n ∈ Icc 1 ⌊x⌋₊, |DeltaQ Q n| := by
        apply sum_le_sum; intro l _
        refine (abs_sum_le_sum_abs _ _).trans ?_
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => abs_nonneg _)
    _ = _ := by rw [sum_const, 𝓁           , nsmul_eq_mul]; push_cast; ring
theorem lemma2_small (B : ℝ) (hB : 0 < B) (X0 : ℝ) : ∃ Cs : ℝ, ∀ x : ℝ, 2 ≤ x → x ≤ X0 →
    ∀ K : ℝ, K ≤ x / 𝒜        x ^ B →
      ∑ k ∈ Icc 1 ⌊K⌋₊, delta1 x k (𝒜        x ^ B) / k ≤
        Cs * x * (𝒜        x ^ B) ^ (-(1 : ℝ) / 2) * 𝒜        x ^ 7 := by
  set X := max X0 2
  set l2 := 𝒜        2
  have hl2 : 0 < l2 := 𝒴            one_lt_two
  set LX := 𝒜        X
  have hLX : l2 ≤ LX := 𝒢               (by norm_num) (le_max_right _ _)
  have hX0 : (0 : ℝ) < X := by positivity
  set QX := LX ^ B
  have hQX : 0 < QX := 𝒲                    (by linarith) _
  have hLX0 : 0 < LX := by linarith
  have hA0 : 0 ≤ QX ^ 3 + LX := by have := pow_pos hQX 3; linarith
  set bound := X / l2 ^ B * (X * (QX ^ 3 + LX))
  set low := 2 * QX ^ (-(1 : ℝ) / 2) * l2 ^ 7
  have hlow : 0 < low := by positivity
  refine ⟨bound / low, ?_⟩
  intro x hx2 hxX K hK
  have hx0 : 0 < x := by linarith
  have hxM : x ≤ X := le_trans hxX (le_max_left _ _)
  set L := 𝒜        x
  have hL2 : l2 ≤ L := 𝒢               (by norm_num) hx2
  have hL0 : 0 < L := by linarith
  have hLLX : L ≤ LX := 𝒢               hx0 hxM
  set Q := L ^ B
  have hQ0 : 0 < Q := 𝒲                    hL0 _
  have hQQX : Q ≤ QX := 𝒹                 hL0.le hLLX hB.le
  have hQl : l2 ^ B ≤ Q := 𝒹                 hl2.le hL2 hB.le
  have hl2B : 0 < l2 ^ B := 𝒲                    hl2 _
  have hDn : ∀ n ∈ Icc 1 ⌊x⌋₊, |DeltaQ Q n| ≤ QX ^ 3 + LX := by
    intro n hn
    have hn1 := (mem_Icc.mp hn).1
    have hnx : (n : ℝ) ≤ x := le_trans (by exact_mod_cast (mem_Icc.mp hn).2) (𝒦            hx0.le)
    unfold DeltaQ
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · exact (abs_LambdaQ_le_cube Q hQ0.le n).trans (pow_le_pow_left₀ hQ0.le hQQX 3)
    · rw [abs_of_nonneg 𝒬                                    ]
      refine 𝒽.trans                                     ?_
      exact (𝒢               (by exact_mod_cast hn1) hnx).trans hLLX
  have hsumD : ∑ n ∈ Icc 1 ⌊x⌋₊, |DeltaQ Q n| ≤ X * (QX ^ 3 + LX) := by
    calc _ ≤ ∑ n ∈ Icc 1 ⌊x⌋₊, (QX ^ 3 + LX) := sum_le_sum hDn
      _ = (⌊x⌋₊ : ℝ) * (QX ^ 3 + LX) := by rw [sum_const, 𝓁           , nsmul_eq_mul]; simp
      _ ≤ X * (QX ^ 3 + LX) := by
          apply mul_le_mul_of_nonneg_right _ hA0
          exact (𝒦            hx0.le).trans hxM
  have hKfl : (⌊K⌋₊ : ℝ) ≤ X / l2 ^ B := by
    rcases le_or_gt K 0 with h | h
    · rw [Nat.floor_of_nonpos h]; simp; positivity
    · refine (𝒦            h.le).trans (hK.trans ?_)
      exact div_le_div₀ (by positivity) hxM hl2B hQl
  have hLHS : ∑ k ∈ Icc 1 ⌊K⌋₊, delta1 x k Q / k ≤ bound := by
    calc _ ≤ ∑ k ∈ Icc 1 ⌊K⌋₊, X * (QX ^ 3 + LX) := by
          apply sum_le_sum; intro k hk
          exact (delta1_div_le x Q k (mem_Icc.mp hk).1).trans hsumD
      _ = (⌊K⌋₊ : ℝ) * (X * (QX ^ 3 + LX)) := by rw [sum_const, 𝓁           , nsmul_eq_mul]; simp
      _ ≤ bound := mul_le_mul_of_nonneg_right hKfl (mul_nonneg hX0.le hA0)
  have hRHS : low ≤ x * Q ^ (-(1 : ℝ) / 2) * L ^ 7 := by
    have h1 : QX ^ (-(1 : ℝ) / 2) ≤ Q ^ (-(1 : ℝ) / 2) :=
      𝒻                           hQ0 hQQX (by norm_num)
    have h2 : l2 ^ 7 ≤ L ^ 7 := pow_le_pow_left₀ hl2.le hL2 7
    have h3 : 0 ≤ QX ^ (-(1 : ℝ) / 2) := by positivity
    calc low = 2 * QX ^ (-(1 : ℝ) / 2) * l2 ^ 7 := rfl
      _ ≤ x * Q ^ (-(1 : ℝ) / 2) * L ^ 7 := by gcongr
  have hb0 : 0 ≤ bound := mul_nonneg (div_nonneg hX0.le hl2B.le) (mul_nonneg hX0.le hA0)
  refine hLHS.trans ?_
  calc bound = bound / low * low := by field_simp
    _ ≤ bound / low * (x * Q ^ (-(1 : ℝ) / 2) * L ^ 7) :=
        mul_le_mul_of_nonneg_left hRHS (by positivity)
    _ = _ := by ring
theorem eventually_conditions (B : ℝ) (hB : 0 < B) : ∃ X1 : ℝ, ∀ x : ℝ, X1 ≤ x →
    1 ≤ 𝒜        x ∧ 2 ≤ 𝒜        x ^ B ∧ 2 * (𝒜        x ^ B) ^ 3 * 𝒜        x ≤ x ∧
    2 * (𝒜        x ^ B) ^ 2 * (𝒜        x / 2) ^ (-(2 * B + 2)) ≤ 𝒜        x := by
  set Lc := max (max 1 ((2 : ℝ) ^ (1 / B))) ((2 : ℝ) ^ ((2 * B + 3) / 3))
  have ev1 := 𝔜.eventually_ge_atTop                      Lc
  have ev2 := (isLittleO_log_rpow_rpow_atTop (3 * B + 1) one_pos).bound
    (by norm_num : (0 : ℝ) < 1 / 2)
  have ev3 := eventually_gt_atTop (0 : ℝ)
  obtain ⟨X1, hX1⟩ := eventually_atTop.mp (ev1.and (ev2.and ev3))
  refine ⟨X1, fun x hx => ?_⟩
  obtain ⟨hLc, hbig, hx0⟩ := hX1 x hx
  set L := 𝒜        x
  have hL1 : 1 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hLc
  have hL0 : 0 < L := by linarith
  have hLB : (2 : ℝ) ^ (1 / B) ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hLc
  have hL3 : (2 : ℝ) ^ ((2 * B + 3) / 3) ≤ L := le_trans (le_max_right _ _) hLc
  refine ⟨hL1, ?_, ?_, ?_⟩
  · calc (2 : ℝ) = ((2 : ℝ) ^ (1 / B)) ^ B := by
          rw [← 𝓀             (by norm_num), one_div_mul_cancel hB.ne', 𝓰            ]
      _ ≤ L ^ B := 𝒹                 (by positivity) hLB hB.le
  · have e : (L ^ B) ^ 3 * L = L ^ (3 * B + 1) := by
      rw [← 𝒸                , ← 𝓀             hL0.le, 𝓃             hL0, 𝓰            ]
      congr 2; push_cast; ring
    rw [𝓍               , 𝓍               , 𝓰            , abs_of_pos hx0,
      abs_of_nonneg (𝒶                hL0.le _)] at hbig
    rw [mul_assoc, e]; linarith
  · have e1 : (L / 2) ^ (-(2 * B + 2)) = L ^ (-(2 * B + 2)) * (2 : ℝ) ^ (2 * B + 2) := by
      rw [𝓱             hL0.le (by norm_num), 𝓗             (by norm_num : (0:ℝ) ≤ 2)]
      field_simp
    have e2 : (L ^ B) ^ 2 * L ^ (-(2 * B + 2)) = L ^ (-(2 : ℝ)) := by
      rw [← 𝒸                , ← 𝓀             hL0.le, ← 𝓃             hL0]
      congr 1; push_cast; ring
    have e3 : L ^ (-(2 : ℝ)) = 1 / L ^ 2 := by
      rw [𝓗             hL0.le, one_div]; norm_cast
    have h3 : (2 : ℝ) ^ (2 * B + 3) ≤ L ^ 3 := by
      calc (2 : ℝ) ^ (2 * B + 3) = ((2 : ℝ) ^ ((2 * B + 3) / 3)) ^ (3 : ℕ) := by
            rw [← 𝒸                , ← 𝓀             (by norm_num)]; congr 1; push_cast; ring
        _ ≤ L ^ 3 := pow_le_pow_left₀ (by positivity) hL3 3
    have e4 : (2 : ℝ) ^ (2 * B + 3) = 2 * (2 : ℝ) ^ (2 * B + 2) := by
      rw [show 2 * B + 3 = (2 * B + 2) + 1 by ring, ĕ                 (by norm_num)]; ring
    calc 2 * (L ^ B) ^ 2 * (L / 2) ^ (-(2 * B + 2))
        = 2 * (2 : ℝ) ^ (2 * B + 2) * ((L ^ B) ^ 2 * L ^ (-(2 * B + 2))) := by rw [e1]; ring
      _ = (2 : ℝ) ^ (2 * B + 3) / L ^ 2 := by rw [e2, e3, e4]; ring
      _ ≤ L ^ 3 / L ^ 2 := div_le_div_of_nonneg_right h3 (by positivity)
      _ = L := by field_simp
theorem lemma2_of (h7 : Lemma1_7) (h5 : Bound2_5) (hd2 : DivMoment2) (hd3 : DivMoment3) :
    Lemma2 := by
  intro B hB
  obtain ⟨K7, hK7⟩ := h7 (2 * B + 2) (by positivity)
  obtain ⟨K5, hK5⟩ := h5
  obtain ⟨c2, hc2⟩ := hd2
  obtain ⟨c3, hc3⟩ := hd3
  obtain ⟨X1, hX1⟩ := eventually_conditions B hB
  set X0 := max X1 2
  obtain ⟨Cs, hCs⟩ := lemma2_small B hB X0
  set Cb := 𝒪         (128 * c2 * (8 * (4 * B ^ 2 * |K5| + 1) ^ 2 * c2 +
        6144 * (4 * B ^ 2 * |K5| + 1) * |K7| * c3))
  refine ⟨max Cs Cb, ?_⟩
  intro x hx2 K hK
  have hL0 : 0 < 𝒜        x := 𝒴            (by linarith)
  have hpos : 0 ≤ x * (𝒜        x ^ B) ^ (-(1 : ℝ) / 2) * 𝒜        x ^ 7 := by positivity
  have key : ∀ c, c ≤ max Cs Cb → c * x * (𝒜        x ^ B) ^ (-(1 : ℝ) / 2) * 𝒜        x ^ 7 ≤
      max Cs Cb * x * (𝒜        x ^ B) ^ (-(1 : ℝ) / 2) * 𝒜        x ^ 7 := by
    intro c hc
    calc c * x * (𝒜        x ^ B) ^ (-(1 : ℝ) / 2) * 𝒜        x ^ 7
        = c * (x * (𝒜        x ^ B) ^ (-(1 : ℝ) / 2) * 𝒜        x ^ 7) := by ring
      _ ≤ max Cs Cb * (x * (𝒜        x ^ B) ^ (-(1 : ℝ) / 2) * 𝒜        x ^ 7) :=
          mul_le_mul_of_nonneg_right hc hpos
      _ = _ := by ring
  rcases le_or_gt x X0 with hx | hx
  · exact (hCs x hx2 hx K hK).trans (key Cs (le_max_left _ _))
  · obtain ⟨hL1, hQ2, hQ3, hA⟩ := hX1 x (le_trans (le_max_left _ _) hx.le)
    have hbig := lemma2_big B (2 * B + 2) K7 K5 c2 c3 hB (by positivity) hK7 hK5 hc2 hc3 x
      hL1 hQ2 hQ3 hA
    have hQ0 : 0 < 𝒜        x ^ B := by linarith
    have hsub : ∑ k ∈ Icc 1 ⌊K⌋₊, delta1 x k (𝒜        x ^ B) / k ≤
        ∑ k ∈ Icc 1 ⌊x / 𝒜        x ^ B⌋₊, delta1 x k (𝒜        x ^ B) / k := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro k hk
        simp only [mem_Icc] at hk ⊢
        exact ⟨hk.1, hk.2.trans (𝕣                  hK)⟩
      · intro k _ _; exact div_nonneg (delta1_nonneg _ _ _) (by positivity)
    exact hsub.trans (hbig.trans (key Cb (le_max_right _ _)))
end LeanLab.HeathBrown1985
end

-- module LeanLab.HeathBrown1985.DivMoments
noncomputable section
namespace LeanLab.HeathBrown1985
open Real Finset
open scoped Classical
def Hn (N : ℕ) : ℝ := ∑ j ∈ Icc 1 N, (j : ℝ)⁻¹
theorem Hn_nonneg (N : ℕ) : 0 ≤ Hn N := sum_nonneg (fun _ _ => by positivity)
theorem Hn_le (N : ℕ) : Hn N ≤ 1 + 𝒜        N := sum_inv_Icc_le_log N
theorem sum_inv_multiples_le (N g : ℕ) (hg : 1 ≤ g) :
    ∑ x ∈ (Icc 1 N).filter (g ∣ ·), (x : ℝ)⁻¹ ≤ Hn N / g := by
  have hsub : (Icc 1 N).filter (g ∣ ·) ⊆ (Icc 1 N).image (g * ·) := by
    intro k hk
    simp only [mem_filter, mem_Icc] at hk
    obtain ⟨⟨hk1, hkN⟩, b, rfl⟩ := hk
    simp only [mem_image, mem_Icc]
    refine ⟨b, ⟨?_, ?_⟩, rfl⟩
    · rcases 𝒵                  b with h | h
      · subst h; simp at hk1
      · exact h
    · exact le_trans (𝓘                      b (by omega)) hkN
  calc _ ≤ ∑ x ∈ (Icc 1 N).image (g * ·), (x : ℝ)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ∑ b ∈ Icc 1 N, ((g * b : ℕ) : ℝ)⁻¹ := by
        rw [sum_image]; intro x _ y _ h; exact 𝓅                         (by omega) h
    _ = Hn N / g := by
        unfold Hn; rw [sum_div]; apply sum_congr rfl; intro b _
        push_cast; rw [mul_inv, div_eq_mul_inv]; ring
theorem card_multiples_le (N g : ℕ) (hg : 1 ≤ g) :
    (((Icc 1 N).filter (g ∣ ·)).card : ℝ) ≤ N / g := by
  have h : ((Icc 1 N).filter (g ∣ ·)).card ≤ N / g := by
    have : ((Icc 1 N).filter (g ∣ ·)).card ≤ (Icc 1 (N / g)).card := by
      apply card_le_card_of_injOn (fun n => n / g)
      · intro n hn
        simp only [coe_filter, mem_Icc, 𝓛               ] at hn
        simp only [coe_Icc, 𝕙          ]
        obtain ⟨⟨h1, h2⟩, b, rfl⟩ := hn
        rw [𝓂                       b (by omega)]
        constructor
        · rcases 𝒵                  b with h | h
          · subst h; simp at h1
          · exact h
        · exact (𝓒                     (by omega)).mpr (by linarith [𝓥            g b])
      · intro a ha b hb hab
        simp only [coe_filter, mem_Icc, 𝓛               ] at ha hb
        simp only at hab
        obtain ⟨_, a', rfl⟩ := ha
        obtain ⟨_, b', rfl⟩ := hb
        rw [𝓂                       _ (by omega), 𝓂                       _ (by omega)] at hab
        rw [hab]
    simpa using this
  calc (((Icc 1 N).filter (g ∣ ·)).card : ℝ) ≤ ((N / g : ℕ) : ℝ) := by exact_mod_cast h
    _ ≤ N / g := 𝓼              
theorem sum_inv_lcm_le (N : ℕ) :
    ∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, ((Nat.lcm x y : ℕ) : ℝ)⁻¹ ≤ Hn N ^ 3 := by
  have hpt : ∀ x ∈ Icc 1 N, ∀ y ∈ Icc 1 N, ((Nat.lcm x y : ℕ) : ℝ)⁻¹ ≤
      ∑ g ∈ (Icc 1 N).filter (fun g => g ∣ x ∧ g ∣ y), (g : ℝ) * ((x : ℝ)⁻¹ * (y : ℝ)⁻¹) := by
    intro x hx y hy
    have hx1 := (mem_Icc.mp hx).1
    have hy1 := (mem_Icc.mp hy).1
    have hgl : (Nat.gcd x y : ℝ) * (Nat.lcm x y : ℝ) = x * y := by exact_mod_cast 𝔹               x y
    have hl0 : (0 : ℝ) < Nat.lcm x y := by exact_mod_cast 𝔷           (by omega) (by omega)
    have hx0 : (0 : ℝ) < x := by exact_mod_cast hx1
    have hy0 : (0 : ℝ) < y := by exact_mod_cast hy1
    have e : ((Nat.lcm x y : ℕ) : ℝ)⁻¹ = (Nat.gcd x y : ℝ) * ((x : ℝ)⁻¹ * (y : ℝ)⁻¹) := by
      field_simp; linarith
    rw [e]
    have hmem : Nat.gcd x y ∈ (Icc 1 N).filter (fun g => g ∣ x ∧ g ∣ y) := by
      simp only [mem_filter, mem_Icc]
      refine ⟨⟨𝓫                       y (by omega), ?_⟩, 𝓪                x y,
        𝓳                 x y⟩
      exact (Nat.gcd_le_left y (by omega)).trans (mem_Icc.mp hx).2
    exact single_le_sum (f := fun g : ℕ => (g : ℝ) * ((x : ℝ)⁻¹ * (y : ℝ)⁻¹))
      (fun _ _ => by positivity) hmem
  calc _ ≤ ∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, ∑ g ∈ (Icc 1 N).filter (fun g => g ∣ x ∧ g ∣ y),
        (g : ℝ) * ((x : ℝ)⁻¹ * (y : ℝ)⁻¹) := by
        apply sum_le_sum; intro x hx; apply sum_le_sum; intro y hy; exact hpt x hx y hy
    _ = ∑ g ∈ Icc 1 N, (g : ℝ) * ((∑ x ∈ (Icc 1 N).filter (g ∣ ·), (x : ℝ)⁻¹) *
          (∑ y ∈ (Icc 1 N).filter (g ∣ ·), (y : ℝ)⁻¹)) := by
        have hg : ∀ g : ℕ, ∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N,
            (if g ∣ x ∧ g ∣ y then (g : ℝ) * ((x : ℝ)⁻¹ * (y : ℝ)⁻¹) else 0) =
            (g : ℝ) * ((∑ x ∈ Icc 1 N, if g ∣ x then (x : ℝ)⁻¹ else 0) *
              (∑ y ∈ Icc 1 N, if g ∣ y then (y : ℝ)⁻¹ else 0)) := by
          intro g
          rw [sum_mul_sum, mul_sum]
          apply sum_congr rfl; intro x _
          rw [mul_sum]
          apply sum_congr rfl; intro y _
          by_cases h1 : g ∣ x <;> by_cases h2 : g ∣ y <;> simp [h1, h2]
        simp_rw [sum_filter]
        rw [sum_congr rfl (fun x _ => sum_comm)]
        rw [sum_comm]
        exact sum_congr rfl (fun g _ => hg g)
    _ ≤ ∑ g ∈ Icc 1 N, (g : ℝ) * ((Hn N / g) * (Hn N / g)) := by
        apply sum_le_sum; intro g hg
        have hg1 := (mem_Icc.mp hg).1
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h := sum_inv_multiples_le N g hg1
        exact mul_le_mul h h (sum_nonneg (fun _ _ => by positivity)) (by
          have := Hn_nonneg N; positivity)
    _ = Hn N ^ 2 * Hn N := by
        unfold Hn
        rw [mul_sum]; apply sum_congr rfl; intro g hg
        have : (0 : ℝ) < g := by exact_mod_cast (mem_Icc.mp hg).1
        field_simp
    _ = Hn N ^ 3 := by ring
theorem divisors_eq_filter (N n : ℕ) (hn : n ∈ Icc 1 N) :
    n.divisors = (Icc 1 N).filter (· ∣ n) := by
  have h1 := (mem_Icc.mp hn).1
  have h2 := (mem_Icc.mp hn).2
  ext d
  simp only [𝓜               , mem_filter, mem_Icc]
  constructor
  · rintro ⟨hd, _⟩
    exact ⟨⟨𝕓                     hd (by omega), (𝓨             (by omega) hd).trans h2⟩, hd⟩
  · rintro ⟨_, hd⟩; exact ⟨hd, by omega⟩
theorem sum_w_sq_le (N : ℕ) (w : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hG : ∀ L : ℕ, 1 ≤ L → ∑ n ∈ (Icc 1 N).filter (L ∣ ·), w n ≤ c / L) :
    ∑ n ∈ Icc 1 N, w n * (n.divisors.card : ℝ) ^ 2 ≤ c * Hn N ^ 3 := by
  have e1 : ∑ n ∈ Icc 1 N, w n * (n.divisors.card : ℝ) ^ 2 =
      ∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, ∑ n ∈ (Icc 1 N).filter (Nat.lcm x y ∣ ·), w n := by
    have : ∀ n ∈ Icc 1 N, w n * (n.divisors.card : ℝ) ^ 2 =
        ∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, if x ∣ n ∧ y ∣ n then w n else 0 := by
      intro n hn
      rw [divisors_eq_filter N n hn, card_filter]
      push_cast
      rw [sq, sum_mul_sum, mul_sum]
      apply sum_congr rfl; intro x _
      rw [mul_sum]
      apply sum_congr rfl; intro y _
      by_cases h1 : x ∣ n <;> by_cases h2 : y ∣ n <;> simp [h1, h2]
    rw [sum_congr rfl this, sum_comm]
    apply sum_congr rfl; intro x _
    rw [sum_comm]
    apply sum_congr rfl; intro y _
    rw [sum_filter]
    apply sum_congr rfl; intro n _
    simp only [𝔟              ]
  rw [e1]
  calc _ ≤ ∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, c * ((Nat.lcm x y : ℕ) : ℝ)⁻¹ := by
        apply sum_le_sum; intro x hx; apply sum_le_sum; intro y hy
        have hl : 1 ≤ Nat.lcm x y :=
          𝔷           (mem_Icc.mp hx).1 (mem_Icc.mp hy).1
        refine (hG _ hl).trans (le_of_eq ?_)
        rw [div_eq_mul_inv]
    _ = c * ∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, ((Nat.lcm x y : ℕ) : ℝ)⁻¹ := by
        rw [mul_sum]; apply sum_congr rfl; intro x _; rw [mul_sum]
    _ ≤ c * Hn N ^ 3 := mul_le_mul_of_nonneg_left (sum_inv_lcm_le N) hc
theorem sum_sq_divisors_le (N : ℕ) :
    ∑ n ∈ Icc 1 N, (n.divisors.card : ℝ) ^ 2 ≤ N * Hn N ^ 3 := by
  have := sum_w_sq_le N (fun _ => 1) N (by positivity) (fun L hL => by
    simp only [sum_const, nsmul_eq_mul, mul_one]
    exact card_multiples_le N L hL)
  simpa using this
theorem sum_sq_divisors_div_le (N : ℕ) :
    ∑ n ∈ Icc 1 N, (n.divisors.card : ℝ) ^ 2 / n ≤ Hn N ^ 4 := by
  have := sum_w_sq_le N (fun n => (n : ℝ)⁻¹) (Hn N) (Hn_nonneg N) (fun L hL =>
    sum_inv_multiples_le N L hL)
  calc _ = ∑ n ∈ Icc 1 N, (n : ℝ)⁻¹ * (n.divisors.card : ℝ) ^ 2 := by
        apply sum_congr rfl; intro n _; ring
    _ ≤ Hn N * Hn N ^ 3 := this
    _ = _ := by ring
theorem divMoment2 : DivMoment2 := by
  refine ⟨1, fun N _ => ?_⟩
  refine (sum_sq_divisors_le N).trans ?_
  rw [one_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Hn_nonneg N) (Hn_le N) 3) (by positivity)
theorem sum_cube_divisors_le (N : ℕ) :
    ∑ n ∈ Icc 1 N, (n.divisors.card : ℝ) ^ 3 ≤ N * Hn N ^ 3 * Hn N ^ 4 := by
  have e1 : ∑ n ∈ Icc 1 N, (n.divisors.card : ℝ) ^ 3 =
      ∑ a ∈ Icc 1 N, ∑ n ∈ (Icc 1 N).filter (a ∣ ·), (n.divisors.card : ℝ) ^ 2 := by
    have : ∀ n ∈ Icc 1 N, (n.divisors.card : ℝ) ^ 3 =
        ∑ a ∈ Icc 1 N, if a ∣ n then (n.divisors.card : ℝ) ^ 2 else 0 := by
      intro n hn
      rw [← sum_filter, ← divisors_eq_filter N n hn, sum_const, nsmul_eq_mul]; ring
    rw [sum_congr rfl this, sum_comm]
    apply sum_congr rfl; intro a _; rw [sum_filter]
  rw [e1]
  have hH := Hn_nonneg N
  calc _ ≤ ∑ a ∈ Icc 1 N, (a.divisors.card : ℝ) ^ 2 * ((N : ℝ) / a * Hn N ^ 3) := by
        apply sum_le_sum; intro a ha
        have ha1 := (mem_Icc.mp ha).1
        have hsub : (Icc 1 N).filter (a ∣ ·) ⊆ (Icc 1 (N / a)).image (a * ·) := by
          intro k hk
          simp only [mem_filter, mem_Icc] at hk
          obtain ⟨⟨hk1, hkN⟩, b, rfl⟩ := hk
          simp only [mem_image, mem_Icc]
          refine ⟨b, ⟨?_, ?_⟩, rfl⟩
          · rcases 𝒵                  b with h | h
            · subst h; simp at hk1
            · exact h
          · exact (𝓒                     (by omega)).mpr (by linarith [𝓥            a b])
        calc ∑ n ∈ (Icc 1 N).filter (a ∣ ·), (n.divisors.card : ℝ) ^ 2
            ≤ ∑ n ∈ (Icc 1 (N / a)).image (a * ·), (n.divisors.card : ℝ) ^ 2 :=
              sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
          _ = ∑ b ∈ Icc 1 (N / a), ((a * b).divisors.card : ℝ) ^ 2 := by
              rw [sum_image]; intro x _ y _ h; exact 𝓅                         (by omega) h
          _ ≤ ∑ b ∈ Icc 1 (N / a), (a.divisors.card : ℝ) ^ 2 * (b.divisors.card : ℝ) ^ 2 := by
              apply sum_le_sum; intro b _
              rw [← mul_pow]
              apply pow_le_pow_left₀ (by positivity)
              exact_mod_cast card_divisors_mul_le a b
          _ = (a.divisors.card : ℝ) ^ 2 * ∑ b ∈ Icc 1 (N / a), (b.divisors.card : ℝ) ^ 2 := by
              rw [mul_sum]
          _ ≤ (a.divisors.card : ℝ) ^ 2 * ((N / a : ℕ) * Hn (N / a) ^ 3) :=
              mul_le_mul_of_nonneg_left (sum_sq_divisors_le _) (by positivity)
          _ ≤ (a.divisors.card : ℝ) ^ 2 * ((N : ℝ) / a * Hn N ^ 3) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              apply mul_le_mul 𝓼               _ (by have := Hn_nonneg (N / a); positivity)
                (by positivity)
              apply pow_le_pow_left₀ (Hn_nonneg _)
              unfold Hn
              apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
              intro j hj; simp only [mem_Icc] at hj ⊢
              exact ⟨hj.1, hj.2.trans (𝔾               N a)⟩
    _ = N * Hn N ^ 3 * ∑ a ∈ Icc 1 N, (a.divisors.card : ℝ) ^ 2 / a := by
        rw [mul_sum]; apply sum_congr rfl; intro a _; ring
    _ ≤ N * Hn N ^ 3 * Hn N ^ 4 :=
        mul_le_mul_of_nonneg_left (sum_sq_divisors_div_le N) (by positivity)
theorem divMoment3 : DivMoment3 := by
  refine ⟨1, fun N _ => ?_⟩
  refine (sum_cube_divisors_le N).trans ?_
  have h3 := pow_le_pow_left₀ (Hn_nonneg N) (Hn_le N) 3
  have h4 := pow_le_pow_left₀ (Hn_nonneg N) (Hn_le N) 4
  have hP : 0 ≤ Hn N ^ 4 := by have := Hn_nonneg N; positivity
  calc (N : ℝ) * Hn N ^ 3 * Hn N ^ 4 ≤ N * (1 + 𝒜        N) ^ 3 * (1 + 𝒜        N) ^ 4 := by
        gcongr
    _ = 1 * N * (1 + 𝒜        N) ^ 7 := by ring
end LeanLab.HeathBrown1985
end

-- module LeanLab.HeathBrown1985.Theorem2
noncomputable section
namespace LeanLab.HeathBrown1985
open Real Finset Filter
open scoped ArithmeticFunction.vonMangoldt
open scoped Classical
theorem apSum_DeltaQ (Q x : ℝ) (k l : ℕ) :
    apSum (DeltaQ Q) x k l = apSum (LambdaQ Q) x k l - psi x k l := by
  unfold apSum DeltaQ psi; rw [sum_sub_distrib]
theorem inner_bound (x Q K1 : ℝ) (k : ℕ) (hk : 1 ≤ k)
    (h6 : ∀ l : ℕ, 𝒱           l k →
      |apSum (LambdaQ Q) x k l - x / (𝒞           k : ℝ)| ≤
        K1 * (Q * 𝒜        x ^ 2 + x * 𝒜        x / (k * Q) * (k.divisors.card : ℝ))) :
    ∑ l ∈ (Icc 1 k).filter (fun l => 𝒱           l k), |psi x k l - x / (𝒞           k : ℝ)|
      ≤ delta1 x k Q + k * (K1 * (Q * 𝒜        x ^ 2 +
          x * 𝒜        x / (k * Q) * (k.divisors.card : ℝ))) := by
  set R := K1 * (Q * 𝒜        x ^ 2 + x * 𝒜        x / (k * Q) * (k.divisors.card : ℝ))
  have hR : 0 ≤ R := (abs_nonneg _).trans (h6 1 (Nat.coprime_one_left k))
  have step : ∀ l ∈ (Icc 1 k).filter (fun l => 𝒱           l k),
      |psi x k l - x / (𝒞           k : ℝ)| ≤ |apSum (DeltaQ Q) x k l| + R := by
    intro l hl
    have hc := (mem_filter.mp hl).2
    have e : psi x k l - x / (𝒞           k : ℝ) =
        -(apSum (DeltaQ Q) x k l) + (apSum (LambdaQ Q) x k l - x / (𝒞           k : ℝ)) := by
      rw [apSum_DeltaQ]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    exact add_le_add le_rfl (h6 l hc)
  refine (sum_le_sum step).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul]
  apply add_le_add
  · unfold delta1
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => abs_nonneg _)
  · apply mul_le_mul_of_nonneg_right _ hR
    have := card_filter_le (Icc 1 k) (fun l => 𝒱           l k)
    simp only [𝓁           , add_tsub_cancel_right] at this
    exact_mod_cast this
theorem one_le_log_of_three_le (x : ℝ) (hx : 3 ≤ x) : 1 ≤ 𝒜        x := by
  rw [ğ                      (by linarith)]
  have := 𝕟                 
  linarith
theorem final_algebra (x L C C2 K1 : ℝ) (hx : 0 < x) (hL : 1 ≤ L) (hC : 0 < C) :
    Mpt * x * L * (C2 * x * (L ^ (2 * C / 3)) ^ (-(1 : ℝ) / 2) * L ^ 7 +
      |K1| * (x * L ^ (-C) * L ^ (2 * C / 3) * L ^ 2 + x * L / L ^ (2 * C / 3) * (4 * L ^ 2)))
    ≤ Mpt * (|C2| + 5 * |K1|) * x ^ 2 * L ^ (8 - C / 3) := by
  have hL0 : 0 < L := by linarith
  have hM := Mpt_pos
  have r7 : L ^ 7 = L ^ (7 : ℝ) := (rpow_natCast L 7).symm
  have r2 : L ^ 2 = L ^ (2 : ℝ) := (rpow_natCast L 2).symm
  have rQ : (L ^ (2 * C / 3)) ^ (-(1 : ℝ) / 2) = L ^ (-(C / 3)) := by
    rw [← rpow_mul hL0.le]; congr 1; ring
  have rinv : x * L / L ^ (2 * C / 3) = x * L * L ^ (-(2 * C / 3)) := by
    rw [rpow_neg hL0.le, div_eq_mul_inv]
  have e1 : L * (L ^ (-(C / 3)) * L ^ (7 : ℝ)) = L ^ (8 - C / 3) := by
    calc L * (L ^ (-(C / 3)) * L ^ (7 : ℝ)) = L ^ (1 : ℝ) * L ^ (-(C / 3)) * L ^ (7 : ℝ) := by
          rw [rpow_one]; ring
      _ = L ^ ((1 : ℝ) + -(C / 3) + 7) := by rw [rpow_add hL0, rpow_add hL0]
      _ = _ := by congr 1; ring
  have e2 : L * (L ^ (-C) * L ^ (2 * C / 3) * L ^ (2 : ℝ)) = L ^ (3 - C / 3) := by
    calc L * (L ^ (-C) * L ^ (2 * C / 3) * L ^ (2 : ℝ))
          = L ^ (1 : ℝ) * L ^ (-C) * L ^ (2 * C / 3) * L ^ (2 : ℝ) := by rw [rpow_one]; ring
      _ = L ^ ((1 : ℝ) + -C + 2 * C / 3 + 2) := by
          rw [rpow_add hL0, rpow_add hL0, rpow_add hL0]
      _ = _ := by congr 1; ring
  have e3 : L * (L * L ^ (-(2 * C / 3)) * L ^ (2 : ℝ)) = L ^ (4 - 2 * C / 3) := by
    calc L * (L * L ^ (-(2 * C / 3)) * L ^ (2 : ℝ))
          = L ^ (1 : ℝ) * L ^ (1 : ℝ) * L ^ (-(2 * C / 3)) * L ^ (2 : ℝ) := by
          rw [rpow_one]; ring
      _ = L ^ ((1 : ℝ) + 1 + -(2 * C / 3) + 2) := by
          rw [rpow_add hL0, rpow_add hL0, rpow_add hL0]
      _ = _ := by congr 1; ring
  have m1 : L ^ (3 - C / 3) ≤ L ^ (8 - C / 3) := rpow_le_rpow_of_exponent_le hL (by linarith)
  have m2 : L ^ (4 - 2 * C / 3) ≤ L ^ (8 - C / 3) := rpow_le_rpow_of_exponent_le hL (by linarith)
  have hP : 0 ≤ L ^ (8 - C / 3) := (rpow_pos_of_pos hL0 _).le
  have hK : 0 ≤ |K1| := abs_nonneg _
  have expand : Mpt * x * L * (C2 * x * (L ^ (2 * C / 3)) ^ (-(1 : ℝ) / 2) * L ^ 7 +
      |K1| * (x * L ^ (-C) * L ^ (2 * C / 3) * L ^ 2 + x * L / L ^ (2 * C / 3) * (4 * L ^ 2)))
      = Mpt * x ^ 2 * (C2 * (L * (L ^ (-(C / 3)) * L ^ (7 : ℝ))) +
        |K1| * (L * (L ^ (-C) * L ^ (2 * C / 3) * L ^ (2 : ℝ))) +
        4 * |K1| * (L * (L * L ^ (-(2 * C / 3)) * L ^ (2 : ℝ)))) := by
    rw [rQ, rinv, r7, r2]; ring
  rw [expand, e1, e2, e3]
  have hC2 : C2 * L ^ (8 - C / 3) ≤ |C2| * L ^ (8 - C / 3) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) hP
  have hx2 : 0 ≤ Mpt * x ^ 2 := by positivity
  calc Mpt * x ^ 2 * (C2 * L ^ (8 - C / 3) + |K1| * L ^ (3 - C / 3) + 4 * |K1| * L ^ (4 - 2 * C / 3))
      ≤ Mpt * x ^ 2 * (|C2| * L ^ (8 - C / 3) + |K1| * L ^ (8 - C / 3) +
          4 * |K1| * L ^ (8 - C / 3)) := by
        apply mul_le_mul_of_nonneg_left _ hx2
        have := mul_le_mul_of_nonneg_left m1 hK
        have := mul_le_mul_of_nonneg_left m2 hK
        linarith
    _ = _ := by ring
theorem big_range (C : ℝ) (hC : 0 < C) (C2 K1 : ℝ)
    (hL2 : ∀ x : ℝ, 2 ≤ x → ∀ K : ℝ, K ≤ x / 𝒜        x ^ (2 * C / 3) →
      ∑ k ∈ Icc 1 ⌊K⌋₊, delta1 x k (𝒜        x ^ (2 * C / 3)) / k ≤
        C2 * x * (𝒜        x ^ (2 * C / 3)) ^ (-(1 : ℝ) / 2) * 𝒜        x ^ 7)
    (hL6 : ∀ x : ℝ, 2 ≤ x → ∀ Q : ℝ, 1 ≤ Q → Q ≤ x → ∀ k l : ℕ, 1 ≤ k → (k : ℝ) ≤ x →
      𝒱           l k →
        |apSum (LambdaQ Q) x k l - x / (𝒞           k : ℝ)| ≤
          K1 * (Q * 𝒜        x ^ 2 + x * 𝒜        x / (k * Q) * (k.divisors.card : ℝ)))
    (x : ℝ) (hx3 : 3 ≤ x) (hQx : 𝒜        x ^ (2 * C / 3) ≤ x) :
    ∑ k ∈ Icc 1 ⌊x * 𝒜        x ^ (-C)⌋₊, ∑ l ∈ (Icc 1 k).filter (fun l => 𝒱           l k),
      (psi x k l - x / (𝒞           k : ℝ)) ^ 2
      ≤ Mpt * (|C2| + 5 * |K1|) * x ^ 2 * 𝒜        x ^ (8 - C / 3) := by
  have hx0 : 0 < x := by linarith
  have hL1 := one_le_log_of_three_le x hx3
  set L := 𝒜        x with hLdef
  have hL0 : 0 < L := by linarith
  set Q := L ^ (2 * C / 3) with hQdef
  have hQ1 : 1 ≤ Q := one_le_rpow hL1 (by positivity)
  have hQ0 : 0 < Q := by linarith
  set Kr := x * L ^ (-C) with hKrdef
  have hLC : L ^ (-C) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
  have hKr0 : 0 ≤ Kr := by positivity
  have hKrx : Kr ≤ x := by
    calc Kr = x * L ^ (-C) := rfl
      _ ≤ x * 1 := mul_le_mul_of_nonneg_left hLC hx0.le
      _ = x := mul_one x
  have hKrQ : Kr ≤ x / Q := by
    rw [hQdef, div_eq_mul_inv, ← rpow_neg hL0.le]
    apply mul_le_mul_of_nonneg_left _ hx0.le
    exact rpow_le_rpow_of_exponent_le hL1 (by linarith)
  set N := ⌊Kr⌋₊ with hNdef
  have hkx : ∀ k ∈ Icc 1 N, (k : ℝ) ≤ x := by
    intro k hk
    have := (mem_Icc.mp hk).2
    exact (𝔤.mpr           this).trans ((𝒦            hKr0).trans hKrx)
  have hsq : ∀ k ∈ Icc 1 N, ∑ l ∈ (Icc 1 k).filter (fun l => 𝒱           l k),
      (psi x k l - x / (𝒞           k : ℝ)) ^ 2 ≤ Mpt * x * L / k *
      ∑ l ∈ (Icc 1 k).filter (fun l => 𝒱           l k), |psi x k l - x / (𝒞           k : ℝ)| := by
    intro k hk
    have hk1 := (mem_Icc.mp hk).1
    rw [mul_sum]
    apply sum_le_sum
    intro l _
    have hb := abs_err_le x hL1 k l hk1 (hkx k hk)
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)
  have hin : ∀ k ∈ Icc 1 N, (∑ l ∈ (Icc 1 k).filter (fun l => 𝒱           l k),
      |psi x k l - x / (𝒞           k : ℝ)|) / k ≤ delta1 x k Q / k +
      |K1| * (Q * L ^ 2 + x * L / Q * ((k.divisors.card : ℝ) / k)) := by
    intro k hk
    have hk1 := (mem_Icc.mp hk).1
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
    have hb := inner_bound x Q K1 k hk1 (fun l hl => hL6 x (by linarith) Q hQ1 hQx k l hk1 (hkx k hk) hl)
    have hpos : 0 ≤ Q * L ^ 2 + x * L / (k * Q) * (k.divisors.card : ℝ) := by positivity
    have hK : K1 * (Q * L ^ 2 + x * L / (k * Q) * (k.divisors.card : ℝ)) ≤
        |K1| * (Q * L ^ 2 + x * L / (k * Q) * (k.divisors.card : ℝ)) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) hpos
    rw [div_le_iff₀ hkpos]
    have e : (delta1 x k Q / k + |K1| * (Q * L ^ 2 + x * L / Q * ((k.divisors.card : ℝ) / k))) * k
        = delta1 x k Q + k * (|K1| * (Q * L ^ 2 + x * L / (k * Q) * (k.divisors.card : ℝ))) := by
      field_simp
    rw [e]
    nlinarith
  have hdiv : ∑ k ∈ Icc 1 N, (k.divisors.card : ℝ) / k ≤ 4 * L ^ 2 := by
    refine (sum_divisors_div_le_log N).trans ?_
    have hlogN : 𝒜        N ≤ L := by
      rcases 𝒵                  N with h | h
      · rw [h]; simp; linarith
      · exact 𝒢               (by exact_mod_cast h) ((𝒦            hKr0).trans hKrx)
    have : 0 ≤ 1 + 𝒜        N := by
      rcases 𝒵                  N with h | h
      · rw [h]; simp
      · have := 𝒯               (by exact_mod_cast h : (1 : ℝ) ≤ N); linarith
    nlinarith
  have hNle : (N : ℝ) ≤ Kr := 𝒦            hKr0
  have hL2' := hL2 x (by linarith) Kr hKrQ
  have hT : ∑ k ∈ Icc 1 N, (∑ l ∈ (Icc 1 k).filter (fun l => 𝒱           l k),
      |psi x k l - x / (𝒞           k : ℝ)|) / k ≤
      C2 * x * Q ^ (-(1 : ℝ) / 2) * L ^ 7 +
      |K1| * (Kr * Q * L ^ 2 + x * L / Q * (4 * L ^ 2)) := by
    refine (sum_le_sum hin).trans ?_
    rw [sum_add_distrib, ← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
    apply add_le_add hL2'
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have h1 : (#(Icc 1 N) : ℝ) * (Q * L ^ 2) ≤ Kr * Q * L ^ 2 := by
      simp only [𝓁           , add_tsub_cancel_right]
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hNle (by positivity)
    have h2 : x * L / Q * ∑ k ∈ Icc 1 N, (k.divisors.card : ℝ) / k ≤ x * L / Q * (4 * L ^ 2) :=
      mul_le_mul_of_nonneg_left hdiv (by positivity)
    linarith
  calc _ ≤ ∑ k ∈ Icc 1 N, Mpt * x * L / k *
        ∑ l ∈ (Icc 1 k).filter (fun l => 𝒱           l k), |psi x k l - x / (𝒞           k : ℝ)| :=
          sum_le_sum hsq
    _ = Mpt * x * L * ∑ k ∈ Icc 1 N, (∑ l ∈ (Icc 1 k).filter (fun l => 𝒱           l k),
          |psi x k l - x / (𝒞           k : ℝ)|) / k := by
          rw [mul_sum]; apply sum_congr rfl; intro k _; ring
    _ ≤ Mpt * x * L * (C2 * x * Q ^ (-(1 : ℝ) / 2) * L ^ 7 +
          |K1| * (Kr * Q * L ^ 2 + x * L / Q * (4 * L ^ 2))) :=
          mul_le_mul_of_nonneg_left hT (by have := Mpt_pos; positivity)
    _ ≤ _ := final_algebra x L C C2 K1 hx0 hL1 hC
theorem small_range (C : ℝ) (hC : 0 < C) (X0 : ℝ) : ∃ Ks : ℝ, ∀ x : ℝ, 2 ≤ x → x ≤ X0 →
    ∑ k ∈ Icc 1 ⌊x * 𝒜        x ^ (-C)⌋₊, ∑ l ∈ (Icc 1 k).filter (fun l => 𝒱           l k),
      (psi x k l - x / (𝒞           k : ℝ)) ^ 2 ≤ Ks * x ^ 2 * 𝒜        x ^ (8 - C / 3) := by
  set e := 8 - C / 3
  set l2 := 𝒜        2
  have hl2 : 0 < l2 := 𝒴            one_lt_two
  set LX := 𝒜        (max X0 2)
  have hLX : l2 ≤ LX := 𝒢               (by norm_num) (le_max_right _ _)
  have hLX0 : 0 < LX := by linarith
  set A := LX * (max X0 2 + 1) + max X0 2
  set Nb := max X0 2 * l2 ^ (-C)
  set m := min (l2 ^ e) (LX ^ e)
  have hm : 0 < m := lt_min (rpow_pos_of_pos hl2 _) (rpow_pos_of_pos hLX0 _)
  refine ⟨Nb ^ 2 * A ^ 2 / (4 * m), ?_⟩
  intro x hx2 hxX
  have hx0 : 0 < x := by linarith
  have hxM : x ≤ max X0 2 := le_trans hxX (le_max_left _ _)
  set L := 𝒜        x
  have hL2 : l2 ≤ L := 𝒢               (by norm_num) hx2
  have hL0 : 0 < L := by linarith
  have hLLX : L ≤ LX := 𝒢               hx0 hxM
  have hA0 : 0 ≤ A := by positivity
  have hNb0 : 0 ≤ Nb := by positivity
  set N := ⌊x * L ^ (-C)⌋₊
  have hN : (N : ℝ) ≤ Nb := by
    have h1 : (N : ℝ) ≤ x * L ^ (-C) := 𝒦            (by positivity)
    refine h1.trans ?_
    apply mul_le_mul hxM (rpow_le_rpow_of_nonpos hl2 hL2 (by linarith)) (by positivity)
      (by positivity)
  have hterm : ∀ k ∈ Icc 1 N, ∀ l ∈ (Icc 1 k).filter (fun l => 𝒱           l k),
      (psi x k l - x / (𝒞           k : ℝ)) ^ 2 ≤ A ^ 2 := by
    intro k hk l _
    have hk1 := (mem_Icc.mp hk).1
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hφ : (1 : ℝ) ≤ 𝒞           k := by exact_mod_cast 𝓋.mpr               (by omega)
    have hψ0 := psi_nonneg x k l
    have hψ := psi_le x (by linarith) k l hk1
    have hxk : x / k ≤ x := div_le_self hx0.le hkR
    have hxφ : x / (𝒞           k : ℝ) ≤ x := div_le_self hx0.le hφ
    have hxφ0 : 0 ≤ x / (𝒞           k : ℝ) := by positivity
    have hψA : psi x k l ≤ LX * (max X0 2 + 1) := by
      refine hψ.trans ?_
      apply mul_le_mul hLLX (by linarith) (by positivity) hLX0.le
    have habs : |psi x k l - x / (𝒞           k : ℝ)| ≤ A := by
      rw [abs_le]; constructor <;> linarith
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hcount : ∑ k ∈ Icc 1 N, ∑ l ∈ (Icc 1 k).filter (fun l => 𝒱           l k),
      (psi x k l - x / (𝒞           k : ℝ)) ^ 2 ≤ (N : ℝ) * ((N : ℝ) * A ^ 2) := by
    have : ∀ k ∈ Icc 1 N, ∑ l ∈ (Icc 1 k).filter (fun l => 𝒱           l k),
        (psi x k l - x / (𝒞           k : ℝ)) ^ 2 ≤ (N : ℝ) * A ^ 2 := by
      intro k hk
      refine (sum_le_sum (hterm k hk)).trans ?_
      rw [sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have h1 := card_filter_le (Icc 1 k) (fun l => 𝒱           l k)
      simp only [𝓁           , add_tsub_cancel_right] at h1
      have h2 := (mem_Icc.mp hk).2
      exact_mod_cast h1.trans h2
    refine (sum_le_sum this).trans ?_
    rw [sum_const, nsmul_eq_mul]; simp
  have hLe : m ≤ L ^ e := by
    rcases le_or_gt 0 e with he | he
    · exact (min_le_left _ _).trans (rpow_le_rpow hl2.le hL2 he)
    · exact (min_le_right _ _).trans (rpow_le_rpow_of_nonpos hL0 hLLX he.le)
  have hN0 : (0 : ℝ) ≤ N := by positivity
  have hNN : (N : ℝ) * ((N : ℝ) * A ^ 2) ≤ Nb ^ 2 * A ^ 2 := by
    have := mul_le_mul hN hN hN0 hNb0
    nlinarith [sq_nonneg A]
  refine hcount.trans (hNN.trans ?_)
  have hx4 : 4 ≤ x ^ 2 := by nlinarith
  have hK0 : 0 ≤ Nb ^ 2 * A ^ 2 / (4 * m) := by positivity
  calc Nb ^ 2 * A ^ 2 = Nb ^ 2 * A ^ 2 / (4 * m) * (4 * m) := by field_simp
    _ ≤ Nb ^ 2 * A ^ 2 / (4 * m) * (x ^ 2 * L ^ e) := by
        apply mul_le_mul_of_nonneg_left _ hK0
        exact mul_le_mul hx4 hLe hm.le (by positivity)
    _ = _ := by ring
theorem theorem2_of (h6 : Lemma1_6) (h2 : Lemma2) : Theorem2 := by
  intro C hC
  obtain ⟨C2, hC2⟩ := h2 (2 * C / 3) (by positivity)
  obtain ⟨K1, hK1⟩ := h6
  have hev := (isLittleO_log_rpow_rpow_atTop (2 * C / 3) one_pos).bound one_pos
  obtain ⟨X1, hX1⟩ := eventually_atTop.mp hev
  set X0 := max X1 3
  obtain ⟨Ks, hKs⟩ := small_range C hC X0
  refine ⟨max Ks (Mpt * (|C2| + 5 * |K1|)), ?_⟩
  intro x hx2
  have hpos : 0 ≤ x ^ 2 * 𝒜        x ^ (8 - C / 3) := by
    have := 𝒴            (by linarith : (1 : ℝ) < x)
    positivity
  rcases le_or_gt x X0 with hx | hx
  · refine (hKs x hx2 hx).trans ?_
    rw [mul_assoc, mul_assoc (max _ _)]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hpos
  · have hx3 : 3 ≤ x := le_trans (le_max_right _ _) hx.le
    have hxX1 : X1 ≤ x := le_trans (le_max_left _ _) hx.le
    have hQx : 𝒜        x ^ (2 * C / 3) ≤ x := by
      have := hX1 x hxX1
      rw [one_mul, 𝓍               , 𝓍               , rpow_one, abs_of_pos (by linarith : (0:ℝ) < x)] at this
      exact (le_abs_self _).trans this
    refine (big_range C hC C2 K1 hC2 hK1 x hx3 hQx).trans ?_
    rw [mul_assoc, mul_assoc (max _ _)]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hpos
end LeanLab.HeathBrown1985
end

-- module LeanLab.HeathBrown1985.Bound25
noncomputable section
namespace LeanLab.HeathBrown1985
open Real Finset
open scoped ArithmeticFunction.Moebius
open scoped Classical
theorem divisors_gcd_eq (n q : ℕ) (hn : 1 ≤ n) (hq : 1 ≤ q) :
    (n.gcd q).divisors = n.divisors.filter (· ∣ q) := by
  ext d
  simp only [𝓜               , mem_filter, 𝕼              ]
  constructor
  · rintro ⟨⟨h1, h2⟩, _⟩; exact ⟨⟨h1, by omega⟩, h2⟩
  · rintro ⟨⟨h1, _⟩, h2⟩
    exact ⟨⟨h1, h2⟩, (𝓫                       q (by omega)).ne'⟩
theorem inv_totient_le (Q : ℝ) (q : ℕ) (hq : 1 ≤ q) (hqQ : (q : ℝ) ≤ Q) :
    (𝒞           q : ℝ)⁻¹ ≤ 𝒰        1 * (1 + 𝒜        Q / 𝒜        2) / q := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hφ : (0 : ℝ) < 𝒞           q := by exact_mod_cast 𝓋.mpr               (by omega)
  have hl2 := 𝒴            one_lt_two
  have h1 := div_totient_le q hq
  have hω : (q.primeFactors.card : ℝ) ≤ 𝒜        Q / 𝒜        2 := by
    rw [le_div_iff₀ hl2]
    exact (card_primeFactors_mul_log_two_le q hq).trans (𝒢               hqR hqQ)
  have h2 : (q : ℝ) / 𝒞           q ≤ 𝒰        1 * (1 + 𝒜        Q / 𝒜        2) :=
    h1.trans (mul_le_mul_of_nonneg_left (by linarith) (𝓓            1).le)
  rw [le_div_iff₀ hqR]
  calc (𝒞           q : ℝ)⁻¹ * q = q / 𝒞           q := by field_simp
    _ ≤ _ := h2
theorem bound2_5 : Bound2_5 := by
  set l2 := 𝒜        2
  have hl2 : 0 < l2 := 𝒴            one_lt_two
  refine ⟨2 * 𝒰        1 * (1 + 1 / l2) / l2, ?_⟩
  intro Q hQ n hn
  set F := ⌊Q⌋₊
  set ℓ := 𝒜        Q
  have hℓ : l2 ≤ ℓ := 𝒢               (by norm_num) hQ
  have hℓ0 : 0 < ℓ := by linarith
  set E := 𝒰        1 * (1 + ℓ / l2)
  have hE : 0 ≤ E := by positivity
  have hF : (F : ℝ) ≤ Q := 𝒦            (by linarith)
  unfold LambdaQ
  have hterm : ∀ q ∈ Icc 1 F, |((μ q : ℝ) ^ 2 / (𝒞           q : ℝ)) *
      ∑ d ∈ (n.gcd q).divisors, (d : ℝ) * (μ d : ℝ)| ≤
      ∑ d ∈ n.divisors.filter (· ∣ q), (d : ℝ) * (E / q) := by
    intro q hq
    have hq1 := (mem_Icc.mp hq).1
    have hqQ : (q : ℝ) ≤ Q := le_trans (by exact_mod_cast (mem_Icc.mp hq).2) hF
    have hφ : (0 : ℝ) < 𝒞           q := by exact_mod_cast 𝓋.mpr               (by omega)
    have hμ : (μ q : ℝ) ^ 2 ≤ 1 := by
      have h' : |(μ q : ℝ)| ≤ 1 := by exact_mod_cast 𝒳                                    
      nlinarith [abs_nonneg (μ q : ℝ), sq_abs (μ q : ℝ)]
    have hc : 0 ≤ (μ q : ℝ) ^ 2 / (𝒞           q : ℝ) := by positivity
    have hc1 : (μ q : ℝ) ^ 2 / (𝒞           q : ℝ) ≤ E / q := by
      calc (μ q : ℝ) ^ 2 / (𝒞           q : ℝ) ≤ 1 / (𝒞           q : ℝ) :=
            div_le_div_of_nonneg_right hμ hφ.le
        _ = (𝒞           q : ℝ)⁻¹ := one_div _
        _ ≤ E / q := inv_totient_le Q q hq1 hqQ
    have hsum : |∑ d ∈ (n.gcd q).divisors, (d : ℝ) * (μ d : ℝ)| ≤
        ∑ d ∈ n.divisors.filter (· ∣ q), (d : ℝ) := by
      rw [divisors_gcd_eq n q hn hq1]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun d _ => ?_))
      rw [abs_mul, 𝔞           ]
      have h1 : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast 𝒳                                    
      nlinarith [abs_nonneg (μ d : ℝ), (𝔡               d : (0:ℝ) ≤ d)]
    rw [abs_mul, abs_of_nonneg hc, ← sum_mul]
    rw [mul_comm]
    exact mul_le_mul hsum hc1 hc (sum_nonneg (fun _ _ => by positivity))
  calc _ ≤ ∑ q ∈ Icc 1 F, |((μ q : ℝ) ^ 2 / (𝒞           q : ℝ)) *
        ∑ d ∈ (n.gcd q).divisors, (d : ℝ) * (μ d : ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ q ∈ Icc 1 F, ∑ d ∈ n.divisors.filter (· ∣ q), (d : ℝ) * (E / q) := sum_le_sum hterm
    _ = ∑ d ∈ n.divisors, (d : ℝ) * (E * ∑ q ∈ (Icc 1 F).filter (d ∣ ·), (q : ℝ)⁻¹) := by
        rw [𝓌                (t' := n.divisors) (s' := fun d => (Icc 1 F).filter (d ∣ ·))]
        · apply sum_congr rfl; intro d _
          rw [mul_sum, mul_sum]; apply sum_congr rfl; intro q _; ring
        · intro q d; simp only [mem_filter]; tauto
    _ ≤ ∑ d ∈ n.divisors, (d : ℝ) * (E * (Hn F / d)) := by
        apply sum_le_sum; intro d hd
        have hd1 : 1 ≤ d := 𝒷                       hd
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left (sum_inv_multiples_le F d hd1) hE
    _ = (n.divisors.card : ℝ) * (E * Hn F) := by
        rw [card_eq_sum_ones, Nat.cast_sum, sum_mul]
        apply sum_congr rfl; intro d hd
        have : (0 : ℝ) < d := by exact_mod_cast 𝒷                       hd
        field_simp
        push_cast; ring
    _ ≤ (n.divisors.card : ℝ) * (E * (1 + ℓ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ hE
        refine (Hn_le F).trans ?_
        have : 𝒜        F ≤ ℓ := by
          rcases 𝒵                  F with h | h
          · rw [h]; simp; linarith
          · exact 𝒢               (by exact_mod_cast h) hF
        linarith
    _ ≤ (n.divisors.card : ℝ) * (2 * 𝒰        1 * (1 + 1 / l2) / l2 * ℓ ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h1 : 1 + ℓ / l2 ≤ 2 * ℓ / l2 := by
          have : 1 ≤ ℓ / l2 := by rw [le_div_iff₀ hl2]; linarith
          have e : 2 * ℓ / l2 = ℓ / l2 + ℓ / l2 := by ring
          linarith
        have h2 : 1 + ℓ ≤ (1 + 1 / l2) * ℓ := by
          have : 1 ≤ ℓ / l2 := by rw [le_div_iff₀ hl2]; linarith
          have e : (1 + 1 / l2) * ℓ = ℓ + ℓ / l2 := by field_simp
          linarith
        have he := 𝓓            1
        calc E * (1 + ℓ) ≤ (𝒰        1 * (2 * ℓ / l2)) * ((1 + 1 / l2) * ℓ) := by
              apply mul_le_mul _ h2 (by linarith) (by positivity)
              exact mul_le_mul_of_nonneg_left h1 he.le
          _ = _ := by field_simp
    _ = _ := by ring
theorem theorem2_of_lemma1_only (h6 : Lemma1_6) (h7 : Lemma1_7) : Theorem2 :=
  theorem2_of h6 (lemma2_of h7 bound2_5 divMoment2 divMoment3)
end LeanLab.HeathBrown1985
end

-- module LeanLab.HeathBrown1985.Lemma1
noncomputable section
namespace LeanLab.HeathBrown1985
open Real Finset
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius
open scoped Classical
theorem modEq_lcm_iff {a b m n : ℕ} :
    a ≡ b [MOD m] ∧ a ≡ b [MOD n] ↔ a ≡ b [MOD Nat.lcm m n] := by
  rcases le_total a b with h | h
  · rw [𝓈                  h, 𝓈                  h, 𝓈                  h, 𝔟              ]
  · rw [𝔲              (n := m), 𝔲              (n := n), 𝔲              (n := Nat.lcm m n),
      𝓈                  h, 𝓈                  h, 𝓈                  h, 𝔟              ]
theorem card_residue_ge (N m r : ℕ) (hm : 1 ≤ m) :
    N / m ≤ ((Icc 1 N).filter (fun n => n % m = r % m)).card := by
  set r' := if r % m = 0 then m else r % m
  have hr'1 : 1 ≤ r' := by
    simp only [r']; split_ifs with h <;> omega
  have hr'm : r' ≤ m := by
    simp only [r']; split_ifs with h
    · exact le_rfl
    · exact (𝔔          r (by omega)).le
  have hr'mod : r' % m = r % m := by
    simp only [r']; split_ifs with h
    · rw [Nat.mod_self, h]
    · exact Nat.mod_mod r m
  have : (Icc 1 (N / m)).card ≤ ((Icc 1 N).filter (fun n => n % m = r % m)).card := by
    apply card_le_card_of_injOn (fun j => m * (j - 1) + r')
    · intro j hj
      simp only [coe_Icc, 𝕙          ] at hj
      simp only [coe_filter, mem_Icc, 𝓛               ]
      have h1 : m * (j - 1) + r' ≤ m * j := by
        have : m * j = m * (j - 1) + m := by
          rw [← 𝔯           ]; congr 1; omega
        omega
      have h2 : m * j ≤ N := by
        have := 𝕿              N m
        calc m * j ≤ m * (N / m) := 𝒿                   _ hj.2
          _ ≤ N := by rw [𝓥           ]; exact Nat.div_mul_le_self N m
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [Nat.mul_add_mod, hr'mod]
    · intro a ha b hb hab
      simp only [coe_Icc, 𝕙          ] at ha hb
      simp only at hab
      have := 𝓅                         (show 0 < m by omega) (by omega : m * (a - 1) = m * (b - 1))
      omega
  simpa using this
def cnt (x : ℝ) (k l d : ℕ) : ℕ :=
  ((Icc 1 ⌊x⌋₊).filter (fun n => n % k = l % k ∧ d ∣ n)).card
theorem cnt_eq_zero (x : ℝ) (k l d : ℕ) (h : ¬ Nat.gcd d k ∣ l) : cnt x k l d = 0 := by
  unfold cnt
  rw [card_eq_zero, filter_eq_empty_iff]
  rintro n _ ⟨h1, h2⟩
  apply h
  have hg1 : Nat.gcd d k ∣ n := (𝓪                d k).trans h2
  have hmod : n ≡ l [MOD Nat.gcd d k] := 𝖍                (𝓳                 d k) h1
  exact (Nat.dvd_iff_mod_eq_zero.mpr ((𝔈                      hg1).symm.trans hmod).symm)
theorem abs_cnt_sub_le (x : ℝ) (hx : 1 ≤ x) (k l d : ℕ) (hk : 1 ≤ k) (hd : 1 ≤ d)
    (h : Nat.gcd d k ∣ l) :
    |(cnt x k l d : ℝ) - x * Nat.gcd d k / (d * k)| ≤ 2 := by
  set m := Nat.lcm d k
  have hm1 : 1 ≤ m := 𝔷           hd hk
  have hcr : 0 ≡ l [MOD Nat.gcd d k] := by
    rw [Nat.ModEq, Nat.zero_mod, eq_comm]; exact 𝔈                      h
  obtain ⟨n0, hn0d, hn0k⟩ := Nat.chineseRemainder' hcr
  have hiff : ∀ n, (n % k = l % k ∧ d ∣ n) ↔ n % m = n0 % m := by
    intro n
    have e1 : (n % k = l % k) ↔ n ≡ n0 [MOD k] := by
      constructor
      · intro h1; exact (h1 : n ≡ l [MOD k]).trans hn0k.symm
      · intro h1; exact h1.trans hn0k
    have e2 : d ∣ n ↔ n ≡ n0 [MOD d] := by
      constructor
      · intro h1; exact ((𝕒.mpr                      h1)).trans hn0d.symm
      · intro h1; exact 𝕒.mp                      (h1.trans hn0d)
    rw [e1, e2, and_comm]
    exact modEq_lcm_iff
  have hc : cnt x k l d = ((Icc 1 ⌊x⌋₊).filter (fun n => n % m = n0 % m)).card := by
    unfold cnt; congr 1; ext n; simp only [mem_filter]; rw [hiff]
  have hup := card_residue_le ⌊x⌋₊ m (n0 % m) hm1
  have hlo := card_residue_ge ⌊x⌋₊ m n0 hm1
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm1
  have hgl : (Nat.gcd d k : ℝ) * m = d * k := by exact_mod_cast 𝔹               d k
  have hdk : x * Nat.gcd d k / (d * k) = x / m := by
    have : (d : ℝ) * k ≠ 0 := by positivity
    rw [← hgl]; field_simp
  rw [hdk, hc]
  have hfl1 : (⌊x⌋₊ : ℝ) ≤ x := 𝒦            (by linarith)
  have hfl2 : x < ⌊x⌋₊ + 1 := 𝓏                    x
  have hq1 : ((⌊x⌋₊ / m : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) / m := 𝓼              
  have hq2 : (⌊x⌋₊ : ℝ) / m - 1 < ((⌊x⌋₊ / m : ℕ) : ℝ) := by
    have := Nat.lt_div_mul_add (a := ⌊x⌋₊) hm1
    have h' : (⌊x⌋₊ : ℝ) < ((⌊x⌋₊ / m : ℕ) : ℝ) * m + m := by exact_mod_cast this
    rw [div_sub_one hmR.ne', div_lt_iff₀ hmR]; linarith
  have hxm1 : x / m - (⌊x⌋₊ : ℝ) / m ≤ 1 := by
    rw [← sub_div, div_le_one hmR]
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    linarith
  have hxm0 : (⌊x⌋₊ : ℝ) / m ≤ x / m := div_le_div_of_nonneg_right hfl1 hmR.le
  have hupR : (((Icc 1 ⌊x⌋₊).filter (fun n => n % m = n0 % m)).card : ℝ) ≤
      ((⌊x⌋₊ / m : ℕ) : ℝ) + 1 := by exact_mod_cast hup
  have hloR : ((⌊x⌋₊ / m : ℕ) : ℝ) ≤
      (((Icc 1 ⌊x⌋₊).filter (fun n => n % m = n0 % m)).card : ℝ) := by exact_mod_cast hlo
  rw [abs_le]; constructor <;> linarith
def hfun (k l : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d => if d = 0 then 0 else if Nat.gcd d k ∣ l then (Nat.gcd d k : ℝ) else 0, by simp⟩
theorem hfun_apply (k l d : ℕ) (hd : d ≠ 0) :
    hfun k l d = if Nat.gcd d k ∣ l then (Nat.gcd d k : ℝ) else 0 := by
  simp [hfun, hd]
theorem hfun_mult (k l : ℕ) : (hfun k l).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [hfun], fun {m n} hm hn hmn => ?_⟩
  rw [hfun_apply _ _ _ (mul_ne_zero hm hn), hfun_apply _ _ _ hm, hfun_apply _ _ _ hn]
  have hg : Nat.gcd (m * n) k = Nat.gcd m k * Nat.gcd n k := by
    rw [𝓦           , 𝖊                   k hmn, 𝓦            k m, 𝓦            k n]
  have hcop : 𝒱           (Nat.gcd m k) (Nat.gcd n k) :=
    𝖈                  (𝓪                m k) (𝓪                n k) hmn
  rw [hg]
  by_cases h1 : Nat.gcd m k ∣ l <;> by_cases h2 : Nat.gcd n k ∣ l
  · rw [if_pos (𝖉                                 hcop h1 h2), if_pos h1, if_pos h2]; push_cast; ring
  · rw [if_neg (fun h => h2 ((Nat.dvd_mul_left _ _).trans h)), if_pos h1, if_neg h2]; ring
  · rw [if_neg (fun h => h1 ((𝕪                 _ _).trans h)), if_neg h1]; ring
  · rw [if_neg (fun h => h1 ((𝕪                 _ _).trans h)), if_neg h1]; ring
def Gfun (k l q : ℕ) : ℝ := ∑ d ∈ q.divisors, (μ d : ℝ) * hfun k l d
theorem Gfun_eq_prod (k l q : ℕ) (hq : Squarefree q) :
    Gfun k l q = ∏ p ∈ q.primeFactors, (1 - hfun k l p) := by
  unfold Gfun
  rw [(hfun_mult k l).prodPrimeFactors_one_sub_of_squarefree _ hq]
theorem hfun_prime_not_dvd (k l p : ℕ) (hp : p.Prime) (hpk : ¬ p ∣ k) : hfun k l p = 1 := by
  rw [hfun_apply _ _ _ hp.ne_zero]
  have : Nat.gcd p k = 1 := (Nat.coprime_comm.mp ((𝓩                             hp).mpr hpk)).symm
    |> fun h => by rw [𝓦           ]; exact (𝖅                (by
      exact (𝓩                             hp).mpr hpk))
  rw [this]; simp
theorem hfun_prime_dvd (k l p : ℕ) (hp : p.Prime) (hpk : p ∣ k) :
    hfun k l p = if p ∣ l then (p : ℝ) else 0 := by
  rw [hfun_apply _ _ _ hp.ne_zero, Nat.gcd_eq_left hpk]
theorem sum_sqfree_divisors_prod (k : ℕ) (hk : k ≠ 0) (c : ℕ → ℝ) :
    ∑ q ∈ k.divisors.filter Squarefree, ∏ p ∈ q.primeFactors, c p =
      ∏ p ∈ k.primeFactors, (1 + c p) := by
  rw [Nat.sum_divisors_filter_squarefree hk, prod_one_add]
  have e : (UniqueFactorizationMonoid.normalizedFactors k).toFinset = k.primeFactors := by
    rw [Nat.factors_eq]; rfl
  rw [e]
  apply sum_congr rfl
  intro t ht
  rw [mem_powerset] at ht
  have hprime : ∀ p ∈ t, p.Prime := fun p hp => 𝒥                             (ht hp)
  have : t.val.prod = ∏ p ∈ t, p := by rw [𝖜                           , Multiset.map_id']
  rw [this, Nat.primeFactors_prod hprime]
theorem div_totient_eq_prod (q : ℕ) (hq : 1 ≤ q) :
    (q : ℝ) / (𝒞           q : ℝ) = ∏ p ∈ q.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
  have hφ : (0 : ℝ) < 𝒞           q := by exact_mod_cast 𝓋.mpr               (by omega)
  have hP : ∀ p ∈ q.primeFactors, (2 : ℝ) ≤ p := fun p hp => by
    exact_mod_cast (𝒥                             hp).two_le
  have keyR : (𝒞           q : ℝ) * ∏ p ∈ q.primeFactors, (p : ℝ) =
      (q : ℝ) * ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) := by
    have := congrArg (fun n : ℕ => (n : ℝ)) (𝔮                                 q)
    push_cast at this
    rw [this]; congr 1; apply prod_congr rfl; intro p hp
    have := (𝒥                             hp).one_le
    push_cast [this]; ring
  have hpos : (0 : ℝ) < ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) :=
    prod_pos (fun p hp => by linarith [hP p hp])
  rw [prod_div_distrib, div_eq_div_iff hφ.ne' hpos.ne']
  linarith [keyR]
theorem totient_eq_prod_of_squarefree (q : ℕ) (hq : Squarefree q) :
    (𝒞           q : ℝ) = ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) := by
  have hq1 : 1 ≤ q := 𝓇.mpr                      hq.ne_zero
  have h1 := div_totient_eq_prod q hq1
  have hP : ∀ p ∈ q.primeFactors, (2 : ℝ) ≤ p := fun p hp => by
    exact_mod_cast (𝒥                             hp).two_le
  have hpos : (0 : ℝ) < ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) :=
    prod_pos (fun p hp => by linarith [hP p hp])
  have hqP : (q : ℝ) = ∏ p ∈ q.primeFactors, (p : ℝ) := by
    have := congrArg (fun n : ℕ => (n : ℝ)) (𝓊                                   hq)
    push_cast at this; exact this.symm
  have hφ : (0 : ℝ) < 𝒞           q := by exact_mod_cast 𝓋.mpr               (by omega)
  rw [prod_div_distrib, ← hqP, div_eq_div_iff hφ.ne' hpos.ne'] at h1
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  nlinarith
def wfun (k l p : ℕ) : ℝ := (1 - hfun k l p) / ((p : ℝ) - 1)
theorem term_eq (k l q : ℕ) (hq : 1 ≤ q) :
    (μ q : ℝ) ^ 2 / (𝒞           q : ℝ) * Gfun k l q =
      if Squarefree q then ∏ p ∈ q.primeFactors, wfun k l p else 0 := by
  split_ifs with hsq
  · rw [Gfun_eq_prod k l q hsq, totient_eq_prod_of_squarefree q hsq,
      𝔍                                              hsq]
    unfold wfun
    rw [prod_div_distrib]
    push_cast
    rw [← pow_mul, show (𝓙                              q * 2) =
      2 * 𝓙                              q by ring, pow_mul]
    simp only [neg_one_sq, one_pow, one_div]
    rw [div_eq_inv_mul]
  · rw [𝓽                                                    hsq]; simp
theorem prod_wfun_eq_zero (k l q : ℕ) (hk : k ≠ 0) (hq : Squarefree q) (hqk : ¬ q ∣ k) :
    ∏ p ∈ q.primeFactors, wfun k l p = 0 := by
  have : ∃ p ∈ q.primeFactors, ¬ p ∣ k := by
    by_contra h; push_neg at h
    apply hqk
    rw [← 𝓊                                   hq]
    exact 𝔙                      k (fun p hp => (𝒥                             hp).prime) h
  obtain ⟨p, hp, hpk⟩ := this
  apply prod_eq_zero hp
  unfold wfun
  rw [hfun_prime_not_dvd k l p (𝒥                             hp) hpk]; simp
theorem full_sum (k l : ℕ) (hk : 1 ≤ k) :
    ∑ q ∈ k.divisors.filter Squarefree, ∏ p ∈ q.primeFactors, wfun k l p =
      if 𝒱           l k then (k : ℝ) / (𝒞           k : ℝ) else 0 := by
  rw [sum_sqfree_divisors_prod k (by omega)]
  have hw : ∀ p ∈ k.primeFactors, 1 + wfun k l p =
      if p ∣ l then 0 else (p : ℝ) / ((p : ℝ) - 1) := by
    intro p hp
    have hpr := 𝒥                             hp
    have hpk := 𝓐                           hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
    have hne : (p : ℝ) - 1 ≠ 0 := by linarith
    unfold wfun
    rw [hfun_prime_dvd k l p hpr hpk]
    split_ifs with h
    · field_simp; ring
    · field_simp; ring
  rw [prod_congr rfl hw]
  split_ifs with hc
  · rw [div_totient_eq_prod k hk]
    apply prod_congr rfl; intro p hp
    rw [if_neg]
    intro hpl
    have hpk := 𝓐                           hp
    have h1 := 𝕜           hpl hpk
    rw [𝔶                      hc] at h1
    exact (𝒥                             hp).one_lt.ne' (Nat.dvd_one.mp h1)
  · have : ∃ p ∈ k.primeFactors, p ∣ l := by
      by_contra h; push_neg at h
      apply hc
      apply 𝕥                 
      intro p hp hpl hpk
      exact h p (𝓶.mpr                    ⟨hp, hpk, by omega⟩) hpl
    obtain ⟨p, hp, hpl⟩ := this
    exact prod_eq_zero hp (if_pos hpl)
theorem q_mul_abs_prod_wfun_le (k l q : ℕ) (hk : 1 ≤ k) (hq : Squarefree q) (hqk : q ∣ k) :
    (q : ℝ) * |∏ p ∈ q.primeFactors, wfun k l p| ≤
      (Nat.gcd k l : ℝ) * ((q : ℝ) / (𝒞           q : ℝ)) := by
  have hq1 : 1 ≤ q := 𝓇.mpr                      hq.ne_zero
  have hqP : (q : ℝ) = ∏ p ∈ q.primeFactors, (p : ℝ) := by
    have := congrArg (fun n : ℕ => (n : ℝ)) (𝓊                                   hq)
    push_cast at this; exact this.symm
  have hpk : ∀ p ∈ q.primeFactors, p ∣ k := fun p hp => (𝓐                           hp).trans hqk
  have hval : ∀ p ∈ q.primeFactors, (p : ℝ) * |wfun k l p| =
      if p ∣ l then (p : ℝ) else (p : ℝ) / ((p : ℝ) - 1) := by
    intro p hp
    have hpr := 𝒥                             hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
    have hne : (p : ℝ) - 1 ≠ 0 := by linarith
    unfold wfun
    rw [hfun_prime_dvd k l p hpr (hpk p hp)]
    split_ifs with h
    · rw [show (1 - (p : ℝ)) / ((p : ℝ) - 1) = -1 by field_simp; ring]; simp
    · rw [sub_zero, abs_of_pos (by apply div_pos one_pos; linarith)]; field_simp
  have hsplit : (q : ℝ) * |∏ p ∈ q.primeFactors, wfun k l p| =
      ∏ p ∈ q.primeFactors, ((p : ℝ) * |wfun k l p|) := by
    rw [abs_prod, hqP, ← prod_mul_distrib]
  rw [hsplit, prod_congr rfl hval, ← prod_filter_mul_prod_filter_not
    q.primeFactors (fun p => p ∣ l)]
  have hA : ∏ p ∈ q.primeFactors.filter (fun p => p ∣ l),
      (if p ∣ l then (p : ℝ) else (p : ℝ) / ((p : ℝ) - 1)) ≤ Nat.gcd k l := by
    rw [prod_congr rfl (fun p hp => if_pos (mem_filter.mp hp).2)]
    have hd : ∏ p ∈ q.primeFactors.filter (fun p => p ∣ l), p ∣ Nat.gcd k l := by
      apply 𝔙                     
      · intro p hp; exact (𝒥                             (mem_filter.mp hp).1).prime
      · intro p hp
        exact 𝕜           (hpk p (mem_filter.mp hp).1) (mem_filter.mp hp).2
    have hg : 0 < Nat.gcd k l := 𝓫                       l (by omega)
    have := 𝓨             hg hd
    have h' : ((∏ p ∈ q.primeFactors.filter (fun p => p ∣ l), p : ℕ) : ℝ) ≤ Nat.gcd k l := by
      exact_mod_cast this
    push_cast at h'; exact h'
  have hB : ∏ p ∈ q.primeFactors.filter (fun p => ¬ p ∣ l),
      (if p ∣ l then (p : ℝ) else (p : ℝ) / ((p : ℝ) - 1)) ≤ (q : ℝ) / (𝒞           q : ℝ) := by
    rw [prod_congr rfl (fun p hp => if_neg (mem_filter.mp hp).2), div_totient_eq_prod q hq1]
    apply prod_le_prod_of_subset_of_one_le (filter_subset _ _)
    · intro p hp
      have h2 : (2 : ℝ) ≤ p := by
        exact_mod_cast (𝒥                             (mem_filter.mp hp).1).two_le
      apply div_nonneg <;> linarith
    · intro p hp _
      have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (𝒥                             hp).two_le
      rw [le_div_iff₀ (by linarith)]; linarith
  have hA0 : 0 ≤ ∏ p ∈ q.primeFactors.filter (fun p => p ∣ l),
      (if p ∣ l then (p : ℝ) else (p : ℝ) / ((p : ℝ) - 1)) := by
    apply prod_nonneg; intro p hp
    have h2 : (2 : ℝ) ≤ p := by
      exact_mod_cast (𝒥                             (mem_filter.mp hp).1).two_le
    split_ifs <;> [linarith; (apply div_nonneg <;> linarith)]
  have hB0 : 0 ≤ ∏ p ∈ q.primeFactors.filter (fun p => ¬ p ∣ l),
      (if p ∣ l then (p : ℝ) else (p : ℝ) / ((p : ℝ) - 1)) := by
    apply prod_nonneg; intro p hp
    have h2 : (2 : ℝ) ≤ p := by
      exact_mod_cast (𝒥                             (mem_filter.mp hp).1).two_le
    split_ifs <;> [linarith; (apply div_nonneg <;> linarith)]
  exact mul_le_mul hA hB hB0 (by positivity)
theorem tail_bound (x Q : ℝ) (hQ : 1 ≤ Q) (k l : ℕ) (hk : 1 ≤ k) (hkx : (k : ℝ) ≤ x) :
    |∑ q ∈ (k.divisors.filter Squarefree).filter (fun q => ⌊Q⌋₊ < q),
        ∏ p ∈ q.primeFactors, wfun k l p| ≤
      (k.divisors.card : ℝ) * (Nat.gcd k l : ℝ) *
        (𝒰        1 * (1 + 𝒜        x / 𝒜        2)) / Q := by
  set E := 𝒰        1 * (1 + 𝒜        x / 𝒜        2)
  have hQ0 : 0 < Q := by linarith
  have hE : ∀ q ∈ k.divisors, (q : ℝ) / (𝒞           q : ℝ) ≤ E := by
    intro q hq
    have hq1 : 1 ≤ q := 𝒷                       hq
    have hqk : (q : ℝ) ≤ k := by exact_mod_cast 𝔅              hq
    have := inv_totient_le x q hq1 (hqk.trans hkx)
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq1
    rw [div_eq_mul_inv, mul_comm]
    calc (𝒞           q : ℝ)⁻¹ * q ≤ E / q * q := mul_le_mul_of_nonneg_right this hqR.le
      _ = E := by field_simp
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ q ∈ (k.divisors.filter Squarefree).filter (fun q => ⌊Q⌋₊ < q),
        (Nat.gcd k l : ℝ) * E / Q := by
        apply sum_le_sum; intro q hq
        simp only [mem_filter] at hq
        obtain ⟨⟨hqd, hsq⟩, hqF⟩ := hq
        have hq1 : 1 ≤ q := 𝒷                       hqd
        have hqQ : Q < q := by
          have := 𝓏                    Q
          have : ((⌊Q⌋₊ + 1 : ℕ) : ℝ) ≤ q := by exact_mod_cast hqF
          push_cast at this; linarith
        have h := q_mul_abs_prod_wfun_le k l q hk hsq (𝔂                       hqd)
        have hg : (0 : ℝ) ≤ Nat.gcd k l := by positivity
        have h2 : (q : ℝ) * |∏ p ∈ q.primeFactors, wfun k l p| ≤ (Nat.gcd k l : ℝ) * E :=
          h.trans (mul_le_mul_of_nonneg_left (hE q hqd) hg)
        rw [le_div_iff₀ hQ0]
        have h0 := abs_nonneg (∏ p ∈ q.primeFactors, wfun k l p)
        nlinarith
    _ ≤ ∑ q ∈ k.divisors, (Nat.gcd k l : ℝ) * E / Q := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro q hq; exact (mem_filter.mp (mem_filter.mp hq).1).1
        · intro q _ _
          have : 0 ≤ E := by
            have := 𝒴            one_lt_two
            have h1 : (1 : ℝ) ≤ x := le_trans (by exact_mod_cast hk) hkx
            have := 𝒯               h1
            positivity
          positivity
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
theorem main_T (k l : ℕ) (Q : ℝ) (hk : 1 ≤ k) :
    ∑ q ∈ Icc 1 ⌊Q⌋₊, (μ q : ℝ) ^ 2 / (𝒞           q : ℝ) * Gfun k l q =
      (if 𝒱           l k then (k : ℝ) / (𝒞           k : ℝ) else 0) -
        ∑ q ∈ (k.divisors.filter Squarefree).filter (fun q => ⌊Q⌋₊ < q),
          ∏ p ∈ q.primeFactors, wfun k l p := by
  set F := ⌊Q⌋₊
  rw [← full_sum k l hk, ← sum_filter_add_sum_filter_not (k.divisors.filter Squarefree)
    (fun q => F < q), add_sub_cancel_left]
  rw [sum_congr rfl (fun q hq => term_eq k l q (mem_Icc.mp hq).1), ← sum_filter]
  rw [← sum_filter_of_ne (p := fun q => q ∣ k)]
  · apply sum_congr
    · ext q
      simp only [mem_filter, mem_Icc, 𝓜               , not_lt]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; exact ⟨⟨⟨h4, by omega⟩, h3⟩, h2⟩
      · rintro ⟨⟨⟨h4, _⟩, h3⟩, h2⟩
        exact ⟨⟨⟨𝓇.mpr                      h3.ne_zero, h2⟩, h3⟩, h4⟩
    · intro _ _; rfl
  · intro q hq hne
    by_contra h
    exact hne (prod_wfun_eq_zero k l q (by omega) (mem_filter.mp hq).2 h)
theorem sigma_le (q : ℕ) (hq : 1 ≤ q) :
    ∑ d ∈ q.divisors, (d : ℝ) ≤ q * (1 + 𝒜        q) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have e : ∑ d ∈ q.divisors, (d : ℝ) = ∑ d ∈ q.divisors, ((q / d : ℕ) : ℝ) := by
    rw [Nat.sum_div_divisors q (fun d => (d : ℝ))]
  rw [e]
  calc ∑ d ∈ q.divisors, ((q / d : ℕ) : ℝ) = ∑ d ∈ q.divisors, (q : ℝ) * (d : ℝ)⁻¹ := by
        apply sum_congr rfl; intro d hd
        rw [Nat.cast_div (𝔂                       hd) (by exact_mod_cast
          (𝒷                       hd).ne')]
        ring
    _ = q * ∑ d ∈ q.divisors, (d : ℝ)⁻¹ := by rw [mul_sum]
    _ ≤ q * ∑ d ∈ Icc 1 q, (d : ℝ)⁻¹ := by
        apply mul_le_mul_of_nonneg_left _ hqR.le
        apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
        intro d hd
        simp only [mem_Icc]
        exact ⟨𝒷                       hd, 𝔅              hd⟩
    _ ≤ q * (1 + 𝒜        q) := mul_le_mul_of_nonneg_left (sum_inv_Icc_le_log q) hqR.le
def ecnt (x : ℝ) (k l d : ℕ) : ℝ :=
  (cnt x k l d : ℝ) - (if Nat.gcd d k ∣ l then x * Nat.gcd d k / (d * k) else 0)
theorem abs_ecnt_le (x : ℝ) (hx : 1 ≤ x) (k l d : ℕ) (hk : 1 ≤ k) (hd : 1 ≤ d) :
    |ecnt x k l d| ≤ 2 := by
  unfold ecnt
  split_ifs with h
  · exact abs_cnt_sub_le x hx k l d hk hd h
  · rw [cnt_eq_zero x k l d h]; simp
theorem apSum_LambdaQ_eq (x Q : ℝ) (k l : ℕ) :
    apSum (LambdaQ Q) x k l = ∑ q ∈ Icc 1 ⌊Q⌋₊, ((μ q : ℝ) ^ 2 / (𝒞           q : ℝ)) *
      ∑ d ∈ q.divisors, (d : ℝ) * (μ d : ℝ) * (cnt x k l d : ℝ) := by
  unfold apSum LambdaQ
  rw [sum_comm]
  apply sum_congr rfl; intro q hq
  have hq1 := (mem_Icc.mp hq).1
  rw [← mul_sum]; congr 1
  have e1 : ∀ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n => n % k = l % k),
      ∑ d ∈ (n.gcd q).divisors, (d : ℝ) * (μ d : ℝ) =
        ∑ d ∈ q.divisors.filter (· ∣ n), (d : ℝ) * (μ d : ℝ) := by
    intro n hn
    have hn1 := (mem_Icc.mp (mem_filter.mp hn).1).1
    rw [𝓦           , divisors_gcd_eq q n hq1 hn1]
  rw [sum_congr rfl e1]
  rw [𝓌                (t' := q.divisors)
    (s' := fun d => ((Icc 1 ⌊x⌋₊).filter (fun n => n % k = l % k)).filter (d ∣ ·))]
  · apply sum_congr rfl; intro d _
    rw [sum_const, nsmul_eq_mul, cnt, filter_filter]; ring
  · intro n d; simp only [mem_filter]; tauto
theorem apSum_LambdaQ_decomp (x Q : ℝ) (k l : ℕ) (hk : 1 ≤ k) :
    apSum (LambdaQ Q) x k l = x / k * ∑ q ∈ Icc 1 ⌊Q⌋₊,
        (μ q : ℝ) ^ 2 / (𝒞           q : ℝ) * Gfun k l q +
      ∑ q ∈ Icc 1 ⌊Q⌋₊, ((μ q : ℝ) ^ 2 / (𝒞           q : ℝ)) *
        ∑ d ∈ q.divisors, (μ d : ℝ) * (d : ℝ) * ecnt x k l d := by
  rw [apSum_LambdaQ_eq, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl; intro q _
  unfold Gfun
  rw [mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl; intro d hd
  have hd1 : 1 ≤ d := 𝒷                       hd
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd1
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  rw [hfun_apply k l d (by omega)]
  unfold ecnt
  split_ifs with h
  · field_simp; ring
  · ring
theorem abs_err_decomp_le (x Q : ℝ) (hx : 1 ≤ x) (k l : ℕ) (hk : 1 ≤ k) :
    |∑ q ∈ Icc 1 ⌊Q⌋₊, ((μ q : ℝ) ^ 2 / (𝒞           q : ℝ)) *
        ∑ d ∈ q.divisors, (μ d : ℝ) * (d : ℝ) * ecnt x k l d| ≤
      2 * ∑ q ∈ Icc 1 ⌊Q⌋₊, (∑ d ∈ q.divisors, (d : ℝ)) / (𝒞           q : ℝ) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum]
  apply sum_le_sum; intro q hq
  have hq1 := (mem_Icc.mp hq).1
  have hφ : (1 : ℝ) ≤ 𝒞           q := by exact_mod_cast 𝓋.mpr               (by omega)
  have hμ : (μ q : ℝ) ^ 2 ≤ 1 := by
    have h' : |(μ q : ℝ)| ≤ 1 := by exact_mod_cast 𝒳                                    
    nlinarith [abs_nonneg (μ q : ℝ), sq_abs (μ q : ℝ)]
  have hc0 : 0 ≤ (μ q : ℝ) ^ 2 / (𝒞           q : ℝ) := by positivity
  have hc1 : (μ q : ℝ) ^ 2 / (𝒞           q : ℝ) ≤ 1 / (𝒞           q : ℝ) :=
    div_le_div_of_nonneg_right hμ (by linarith)
  have hin : |∑ d ∈ q.divisors, (μ d : ℝ) * (d : ℝ) * ecnt x k l d| ≤
      2 * ∑ d ∈ q.divisors, (d : ℝ) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_sum]; apply sum_le_sum; intro d hd
    have hd1 : 1 ≤ d := 𝒷                       hd
    rw [abs_mul, abs_mul, 𝔞           ]
    have h1 : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast 𝒳                                    
    have h2 := abs_ecnt_le x hx k l d hk hd1
    have h3 : (0 : ℝ) ≤ d := by positivity
    calc |(μ d : ℝ)| * (d : ℝ) * |ecnt x k l d| ≤ 1 * (d : ℝ) * 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_right h1 h3) h2 (abs_nonneg _) (by positivity)
      _ = 2 * (d : ℝ) := by ring
  rw [abs_mul, abs_of_nonneg hc0]
  calc (μ q : ℝ) ^ 2 / (𝒞           q : ℝ) * |∑ d ∈ q.divisors, (μ d : ℝ) * (d : ℝ) * ecnt x k l d|
      ≤ 1 / (𝒞           q : ℝ) * (2 * ∑ d ∈ q.divisors, (d : ℝ)) :=
        mul_le_mul hc1 hin (abs_nonneg _) (by positivity)
    _ = 2 * ((∑ d ∈ q.divisors, (d : ℝ)) / (𝒞           q : ℝ)) := by ring
def Kc : ℝ := 4 * 𝒰        1 * (1 + 1 / 𝒜        2) / 𝒜        2 + 2 * 𝒰        1 / 𝒜        2
theorem core (x Q : ℝ) (hx2 : 2 ≤ x) (hQ1 : 1 ≤ Q) (hQx : Q ≤ x) (k l : ℕ) (hk : 1 ≤ k)
    (hkx : (k : ℝ) ≤ x) :
    |apSum (LambdaQ Q) x k l - (if 𝒱           l k then x / (𝒞           k : ℝ) else 0)| ≤
      Kc * (Q * 𝒜        x ^ 2 +
        x * 𝒜        x / (k * Q) * (Nat.gcd k l : ℝ) * (k.divisors.card : ℝ)) := by
  set L := 𝒜        x
  set l2 := 𝒜        2
  have hl2 : 0 < l2 := 𝒴            one_lt_two
  have hL2 : l2 ≤ L := 𝒢               (by norm_num) hx2
  have hL0 : 0 < L := by linarith
  have hx0 : 0 < x := by linarith
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hQ0 : 0 < Q := by linarith
  set E := 𝒰        1 * (1 + L / l2)
  have he := 𝓓            1
  have hE : E ≤ 2 * 𝒰        1 * L / l2 := by
    have : 1 ≤ L / l2 := by rw [le_div_iff₀ hl2]; linarith
    have e : 2 * 𝒰        1 * L / l2 = 𝒰        1 * (L / l2 + L / l2) := by ring
    rw [e]; exact mul_le_mul_of_nonneg_left (by linarith) he.le
  have hE0 : 0 ≤ E := by positivity
  have hdec := apSum_LambdaQ_decomp x Q k l hk
  rw [main_T k l Q hk] at hdec
  set F := ⌊Q⌋₊
  have hF : (F : ℝ) ≤ Q := 𝒦            hQ0.le
  set tail := ∑ q ∈ (k.divisors.filter Squarefree).filter (fun q => F < q),
    ∏ p ∈ q.primeFactors, wfun k l p
  set Err := ∑ q ∈ Icc 1 F, ((μ q : ℝ) ^ 2 / (𝒞           q : ℝ)) *
    ∑ d ∈ q.divisors, (μ d : ℝ) * (d : ℝ) * ecnt x k l d
  have hmain : apSum (LambdaQ Q) x k l -
      (if 𝒱           l k then x / (𝒞           k : ℝ) else 0) = -(x / k * tail) + Err := by
    rw [hdec]
    split_ifs with hc
    · have hφ : (0 : ℝ) < 𝒞           k := by exact_mod_cast 𝓋.mpr               (by omega)
      field_simp; ring
    · ring
  rw [hmain]
  have htail := tail_bound x Q hQ1 k l hk hkx
  have herr := abs_err_decomp_le x Q (by linarith) k l hk
  have hsig : ∑ q ∈ Icc 1 F, (∑ d ∈ q.divisors, (d : ℝ)) / (𝒞           q : ℝ) ≤
      Q * ((1 + L) * E) := by
    calc _ ≤ ∑ q ∈ Icc 1 F, (1 + L) * E := by
          apply sum_le_sum; intro q hq
          have hq1 := (mem_Icc.mp hq).1
          have hqR : (0 : ℝ) < q := by exact_mod_cast hq1
          have hqx : (q : ℝ) ≤ x := le_trans (by exact_mod_cast (mem_Icc.mp hq).2) (hF.trans hQx)
          have h1 := sigma_le q hq1
          have h2 := inv_totient_le x q hq1 hqx
          have hlq : 𝒜        q ≤ L := 𝒢               hqR hqx
          have hlq0 : 0 ≤ 𝒜        q := 𝒯               (by exact_mod_cast hq1)
          rw [div_eq_mul_inv]
          calc (∑ d ∈ q.divisors, (d : ℝ)) * (𝒞           q : ℝ)⁻¹
              ≤ (q * (1 + 𝒜        q)) * (E / q) :=
                mul_le_mul h1 h2 (by positivity) (by positivity)
            _ = (1 + 𝒜        q) * E := by field_simp
            _ ≤ (1 + L) * E := mul_le_mul_of_nonneg_right (by linarith) hE0
      _ = (F : ℝ) * ((1 + L) * E) := by rw [sum_const, 𝓁           , nsmul_eq_mul]; simp
      _ ≤ Q * ((1 + L) * E) := mul_le_mul_of_nonneg_right hF (by positivity)
  have h1L : 1 + L ≤ (1 + 1 / l2) * L := by
    have : 1 ≤ L / l2 := by rw [le_div_iff₀ hl2]; linarith
    have e : (1 + 1 / l2) * L = L + L / l2 := by field_simp
    linarith
  have hErr : |Err| ≤ 4 * 𝒰        1 * (1 + 1 / l2) / l2 * (Q * L ^ 2) := by
    refine herr.trans ?_
    calc 2 * ∑ q ∈ Icc 1 F, (∑ d ∈ q.divisors, (d : ℝ)) / (𝒞           q : ℝ)
        ≤ 2 * (Q * ((1 + L) * E)) := by linarith
      _ ≤ 2 * (Q * (((1 + 1 / l2) * L) * (2 * 𝒰        1 * L / l2))) := by
          gcongr
      _ = _ := by ring
  have hT : |x / k * tail| ≤ 2 * 𝒰        1 / l2 *
      (x * L / (k * Q) * (Nat.gcd k l : ℝ) * (k.divisors.card : ℝ)) := by
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < x / k)]
    calc x / k * |tail| ≤ x / k * ((k.divisors.card : ℝ) * (Nat.gcd k l : ℝ) * E / Q) :=
          mul_le_mul_of_nonneg_left htail (by positivity)
      _ ≤ x / k * ((k.divisors.card : ℝ) * (Nat.gcd k l : ℝ) * (2 * 𝒰        1 * L / l2) / Q) := by
          gcongr
      _ = _ := by field_simp
  calc |-(x / k * tail) + Err| ≤ |x / k * tail| + |Err| := by
        refine (abs_add_le _ _).trans ?_; rw [abs_neg]
    _ ≤ 2 * 𝒰        1 / l2 * (x * L / (k * Q) * (Nat.gcd k l : ℝ) * (k.divisors.card : ℝ)) +
        4 * 𝒰        1 * (1 + 1 / l2) / l2 * (Q * L ^ 2) := add_le_add hT hErr
    _ ≤ Kc * (Q * L ^ 2 + x * L / (k * Q) * (Nat.gcd k l : ℝ) * (k.divisors.card : ℝ)) := by
        unfold Kc
        have hA : 0 ≤ 4 * 𝒰        1 * (1 + 1 / l2) / l2 := by positivity
        have hB : 0 ≤ 2 * 𝒰        1 / l2 := by positivity
        have hX : 0 ≤ Q * L ^ 2 := by positivity
        have hY : 0 ≤ x * L / (k * Q) * (Nat.gcd k l : ℝ) * (k.divisors.card : ℝ) := by positivity
        nlinarith
theorem lemma1_6 : Lemma1_6 := by
  refine ⟨Kc, fun x hx Q hQ1 hQx k l hk hkx hcop => ?_⟩
  have h := core x Q hx hQ1 hQx k l hk hkx
  rw [if_pos hcop, 𝔶                      hcop.symm] at h
  simpa using h
def Bound2_4 : Prop :=
  ∀ A : ℝ, 0 < A → ∃ K : ℝ, ∀ x : ℝ, 2 ≤ x → ∀ k l : ℕ, 1 ≤ k → (k : ℝ) ≤ x →
    |psi x k l - (if 𝒱           l k then x / (𝒞           k : ℝ) else 0)| ≤
      K * x * 𝒜        x ^ (-A)
theorem lemma1_7_of (h4 : Bound2_4) : Lemma1_7 := by
  intro A hA
  obtain ⟨K4, hK4⟩ := h4 A hA
  refine ⟨Kc + |K4|, fun x hx Q hQ1 hQx k l hk hkx => ?_⟩
  have h1 := core x Q hx hQ1 hQx k l hk hkx
  have h2 := hK4 x hx k l hk hkx
  have hx0 : 0 < x := by linarith
  have hL0 : 0 < 𝒜        x := 𝒴            (by linarith)
  have hKc : 0 ≤ Kc := by unfold Kc; have := 𝒴            one_lt_two; positivity
  have e : apSum (DeltaQ Q) x k l = (apSum (LambdaQ Q) x k l -
      (if 𝒱           l k then x / (𝒞           k : ℝ) else 0)) -
      (psi x k l - (if 𝒱           l k then x / (𝒞           k : ℝ) else 0)) := by
    rw [apSum_DeltaQ]; ring
  rw [e]
  have hX : 0 ≤ Q * 𝒜        x ^ 2 + x * 𝒜        x / (k * Q) * (Nat.gcd k l : ℝ) *
      (k.divisors.card : ℝ) := by positivity
  have hY : 0 ≤ x * 𝒜        x ^ (-A) := by positivity
  have h2' : |psi x k l - (if 𝒱           l k then x / (𝒞           k : ℝ) else 0)| ≤
      |K4| * (x * 𝒜        x ^ (-A)) := by
    refine h2.trans ?_
    calc K4 * x * 𝒜        x ^ (-A) = K4 * (x * 𝒜        x ^ (-A)) := by ring
      _ ≤ |K4| * (x * 𝒜        x ^ (-A)) := mul_le_mul_of_nonneg_right (le_abs_self _) hY
  calc _ ≤ _ := abs_sub _ _
    _ ≤ Kc * (Q * 𝒜        x ^ 2 + x * 𝒜        x / (k * Q) * (Nat.gcd k l : ℝ) *
          (k.divisors.card : ℝ)) + |K4| * (x * 𝒜        x ^ (-A)) := add_le_add h1 h2'
    _ ≤ _ := by
        have hK4 := abs_nonneg K4
        nlinarith
theorem theorem2_of_bound2_4 (h4 : Bound2_4) : Theorem2 :=
  theorem2_of_lemma1_only lemma1_6 (lemma1_7_of h4)
end LeanLab.HeathBrown1985
end

-- module LeanLab.HeathBrown1985.Bound24
noncomputable section
namespace LeanLab.HeathBrown1985
open Real Finset
open scoped ArithmeticFunction.vonMangoldt Nat
open scoped Classical
theorem log_rpow_le (x B : ℝ) (hx : 1 ≤ x) (hB : 0 < B) : 𝒜        x ^ B ≤ B ^ B * x := by
  have hL0 : 0 ≤ 𝒜        x := 𝒯               hx
  have h := 𝔏                    (by linarith : (0:ℝ) ≤ x) (by positivity : (0:ℝ) < 1 / B)
  rw [div_eq_mul_inv, one_div, inv_inv] at h
  have h2 : 𝒜        x ≤ B * x ^ B⁻¹ := by linarith [mul_comm (x ^ B⁻¹) B]
  calc 𝒜        x ^ B ≤ (B * x ^ B⁻¹) ^ B := 𝒹                 hL0 h2 hB.le
    _ = B ^ B * x := by
        rw [𝕃             hB.le (by positivity), ← 𝓀             (by linarith),
          inv_mul_cancel₀ hB.ne', 𝓰            ]
theorem rpow_le_exp_sqrt (A c : ℝ) (hA : 0 < A) (hc : 0 < c) : ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 0 ≤ L →
    L ^ A ≤ C * 𝒰        (c * 𝒪         L) := by
  set N := ⌈2 * A⌉₊
  refine ⟨max 1 (N ! / c ^ N), by positivity, fun L hL => ?_⟩
  have he : 0 < 𝒰        (c * 𝒪         L) := 𝓓            _
  rcases le_or_gt L 1 with h1 | h1
  · have : L ^ A ≤ 1 := 𝕧                hL h1 hA.le
    have : 1 ≤ 𝒰        (c * 𝒪         L) := ę               (by positivity)
    calc L ^ A ≤ 1 * 1 := by linarith
      _ ≤ max 1 (N ! / c ^ N) * 𝒰        (c * 𝒪         L) :=
          mul_le_mul (le_max_left _ _) (by linarith) zero_le_one (by positivity)
  · have hs : 0 ≤ c * 𝒪         L := by positivity
    have hf := 𝔵                             (c * 𝒪         L) hs N
    have hN : 2 * A ≤ N := 𝕛           _
    have hLA : L ^ A ≤ L ^ ((N : ℝ) / 2) := 𝓣                                h1.le (by linarith)
    have hsq : (𝒪         L) ^ N = L ^ ((N : ℝ) / 2) := by
      rw [𝓲                , ← 𝒸                , ← 𝓀             hL]; congr 1; ring
    have hcN : 0 < c ^ N := by positivity
    have hfac : (0 : ℝ) < N ! := by exact_mod_cast Nat.factorial_pos N
    rw [mul_pow, hsq] at hf
    calc L ^ A ≤ L ^ ((N : ℝ) / 2) := hLA
      _ = (N ! / c ^ N) * (c ^ N * L ^ ((N : ℝ) / 2) / N !) := by field_simp
      _ ≤ (N ! / c ^ N) * 𝒰        (c * 𝒪         L) :=
          mul_le_mul_of_nonneg_left hf (by positivity)
      _ ≤ max 1 (N ! / c ^ N) * 𝒰        (c * 𝒪         L) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) he.le
theorem psi_noncoprime_le (x : ℝ) (hx : 2 ≤ x) (k l : ℕ) (hk : 1 ≤ k) (hkx : (k : ℝ) ≤ x)
    (hc : ¬ 𝒱           l k) :
    psi x k l ≤ 𝒜        x ^ 3 / 𝒜        2 ^ 2 := by
  set L := 𝒜        x
  set l2 := 𝒜        2
  have hl2 : 0 < l2 := 𝒴            one_lt_two
  have hx0 : 0 < x := by linarith
  have hL2 : l2 ≤ L := 𝒢               (by norm_num) hx
  set E := ⌊L / l2⌋₊
  set S := ((Icc 1 ⌊x⌋₊).filter (fun n => n % k = l % k)).filter (fun n => Λ n ≠ 0)
  have hsub : S ⊆ (k.primeFactors ×ˢ Icc 1 E).image (fun pe => pe.1 ^ pe.2) := by
    intro n hn
    simp only [S, mem_filter, mem_Icc] at hn
    obtain ⟨⟨⟨hn1, hnN⟩, hmod⟩, hΛ⟩ := hn
    obtain ⟨p, e, hp, he, rfl⟩ := (𝓠.mp                                          hΛ)
    have hp' := hp.nat_prime
    simp only [mem_image, mem_product, mem_Icc, Prod.exists]
    refine ⟨p, e, ⟨?_, he, ?_⟩, rfl⟩
    · 
      have hg : Nat.gcd (p ^ e) k = Nat.gcd l k := by
        rw [𝓦           , 𝖄          , hmod, ← 𝖄          , 𝓦           ]
      by_contra hpk
      have hpk' : ¬ p ∣ k := fun h => hpk (𝓶.mpr                    ⟨hp', h, by omega⟩)
      have : 𝒱           (p ^ e) k :=
        𝖇                    e ((𝓩                             hp').mpr hpk')
      exact hc (by rw [𝒱          , ← hg]; exact this)
    · 
      have h2e : (2 : ℝ) ^ e ≤ x := by
        have : 2 ^ e ≤ p ^ e := 𝕠                   hp'.two_le e
        have h' : ((p ^ e : ℕ) : ℝ) ≤ x := le_trans (by exact_mod_cast hnN) (𝒦            hx0.le)
        calc (2 : ℝ) ^ e = ((2 ^ e : ℕ) : ℝ) := by push_cast; ring
          _ ≤ ((p ^ e : ℕ) : ℝ) := by exact_mod_cast this
          _ ≤ x := h'
      have := 𝒢               (by positivity) h2e
      rw [𝓷           ] at this
      apply 𝓆           
      rw [le_div_iff₀ hl2]; exact this
  have hcard : (S.card : ℝ) ≤ (L / l2) * (L / l2) := by
    have h1 := card_le_card hsub
    have h2 := card_image_le (s := k.primeFactors ×ˢ Icc 1 E) (f := fun pe => pe.1 ^ pe.2)
    rw [card_product, 𝓁           , add_tsub_cancel_right] at h2
    have hω : (k.primeFactors.card : ℝ) ≤ L / l2 := by
      rw [le_div_iff₀ hl2]
      exact (card_primeFactors_mul_log_two_le k hk).trans
        (𝒢               (by exact_mod_cast hk) hkx)
    have hLl : 0 ≤ L / l2 := div_nonneg (by linarith) hl2.le
    have hE : (E : ℝ) ≤ L / l2 := 𝒦            hLl
    calc (S.card : ℝ) ≤ (k.primeFactors.card * E : ℕ) := by exact_mod_cast h1.trans h2
      _ = (k.primeFactors.card : ℝ) * E := by push_cast; ring
      _ ≤ (L / l2) * (L / l2) := mul_le_mul hω hE (by positivity) hLl
  unfold psi
  rw [← sum_filter_ne_zero]
  calc ∑ n ∈ S, Λ n ≤ ∑ n ∈ S, L := by
        apply sum_le_sum; intro n hn
        simp only [S, mem_filter, mem_Icc] at hn
        refine 𝒽.trans                                     ?_
        exact 𝒢               (by exact_mod_cast hn.1.1.1) (le_trans
          (by exact_mod_cast hn.1.1.2) (𝒦            hx0.le))
    _ = S.card * L := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (L / l2) * (L / l2) * L := mul_le_mul_of_nonneg_right hcard (by linarith)
    _ = L ^ 3 / l2 ^ 2 := by field_simp
theorem abs_err_le' (x : ℝ) (hx : 2 ≤ x) (k l : ℕ) (hk : 1 ≤ k) (hkx : (k : ℝ) ≤ x) :
    |psi x k l - x / (𝒞           k : ℝ)| ≤
      (2 + 2 * 𝒰        1 / 𝒜        2) * x * 𝒜        x / k := by
  set L := 𝒜        x
  set l2 := 𝒜        2
  have hl2 : 0 < l2 := 𝒴            one_lt_two
  have hL2 : l2 ≤ L := 𝒢               (by norm_num) hx
  have hL0 : 0 < L := by linarith
  have hx0 : 0 < x := by linarith
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hφ : (0 : ℝ) < 𝒞           k := by exact_mod_cast 𝓋.mpr               (by omega)
  have hψ0 := psi_nonneg x k l
  have hψ := psi_le x (by linarith) k l hk
  have hxk : 1 ≤ x / k := by rw [le_div_iff₀ hkR]; linarith
  have hω : (k.primeFactors.card : ℝ) ≤ L / l2 := by
    rw [le_div_iff₀ hl2]
    exact (card_primeFactors_mul_log_two_le k hk).trans (𝒢               hkR hkx)
  have h1 : 1 ≤ L / l2 := by rw [le_div_iff₀ hl2]; linarith
  have hdt := div_totient_le k hk
  have hxφ : x / (𝒞           k : ℝ) = (x / k) * ((k : ℝ) / 𝒞           k) := by field_simp
  have he := 𝓓            1
  have hxφ_le : x / (𝒞           k : ℝ) ≤ (x / k) * (2 * 𝒰        1 / l2 * L) := by
    rw [hxφ]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine hdt.trans ?_
    have e : 2 * 𝒰        1 / l2 * L = 𝒰        1 * (L / l2 + L / l2) := by ring
    rw [e]; apply mul_le_mul_of_nonneg_left _ he.le; linarith
  have habs : |psi x k l - x / (𝒞           k : ℝ)| ≤ psi x k l + x / (𝒞           k : ℝ) := by
    rw [abs_le]; constructor <;> nlinarith [div_nonneg hx0.le hφ.le]
  have hψ2 : psi x k l ≤ 2 * L * (x / k) := by nlinarith
  calc _ ≤ _ := habs
    _ ≤ 2 * L * (x / k) + (x / k) * (2 * 𝒰        1 / l2 * L) := add_le_add hψ2 hxφ_le
    _ = _ := by field_simp
theorem bound2_4_of (hSW : SiegelWalfisz) : Bound2_4 := by
  intro A hA
  obtain ⟨K, hK⟩ := hSW A (A + 1) hA (by linarith)
  obtain ⟨C1, hC1, hC1e⟩ : ∃ C1 : ℝ, 0 < C1 ∧ C1 = 1 := ⟨1, one_pos, rfl⟩
  set l2 := 𝒜        2
  have hl2 : 0 < l2 := 𝒴            one_lt_two
  set C2 := 2 + 2 * 𝒰        1 / l2
  set C3 := (A + 3) ^ (A + 3) / l2 ^ 2
  have hC2 : 0 ≤ C2 := by positivity
  have hC3 : 0 ≤ C3 := by positivity
  refine ⟨|K| * C1 + C2 + C3, fun x hx k l hk hkx => ?_⟩
  set L := 𝒜        x
  have hL2 : l2 ≤ L := 𝒢               (by norm_num) hx
  have hL0 : 0 < L := by linarith
  have hx0 : 0 < x := by linarith
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  set R := x * L ^ (-A)
  have hR : 0 < R := by positivity
  have hKC : 0 ≤ |K| * C1 := by positivity
  have hfin : ∀ b, b ≤ |K| * C1 * R ∨ b ≤ C2 * R ∨ b ≤ C3 * R →
      b ≤ (|K| * C1 + C2 + C3) * x * L ^ (-A) := by
    intro b hb
    have e : (|K| * C1 + C2 + C3) * x * L ^ (-A) = |K| * C1 * R + C2 * R + C3 * R := by ring
    rw [e]
    have h1 : 0 ≤ |K| * C1 * R := by positivity
    have h2 : 0 ≤ C2 * R := by positivity
    have h3 : 0 ≤ C3 * R := by positivity
    rcases hb with hb | hb | hb <;> linarith
  apply hfin
  split_ifs with hcop
  · rcases le_or_gt (k : ℝ) (L ^ (A + 1)) with hsmall | hbig
    · left
      have h1 := hK x hx k l hk hcop hsmall
      calc _ ≤ K * x * L ^ (-A) := h1
        _ ≤ |K| * x * L ^ (-A) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_right (le_abs_self _) hx0.le
        _ = |K| * C1 * R := by rw [hC1e]; ring
    · right; left
      have h1 := abs_err_le' x hx k l hk hkx
      refine h1.trans ?_
      rw [div_le_iff₀ hkR]
      have hpos : 0 ≤ C2 * x * L ^ (-A) := by positivity
      calc C2 * x * L = C2 * x * (L ^ (A + 1) * L ^ (-A)) := by
            rw [← 𝓃             hL0]; simp
        _ = C2 * x * L ^ (-A) * L ^ (A + 1) := by ring
        _ ≤ C2 * x * L ^ (-A) * k := mul_le_mul_of_nonneg_left hbig.le hpos
        _ = C2 * R * k := by ring
  · right; right
    rw [sub_zero, abs_of_nonneg (psi_nonneg x k l)]
    refine (psi_noncoprime_le x hx k l hk hkx hcop).trans ?_
    have hb := log_rpow_le x (A + 3) (by linarith) (by linarith)
    have e1 : L ^ 3 = L ^ (A + 3) * L ^ (-A) := by
      rw [← 𝓃             hL0, show A + 3 + -A = (3 : ℕ) by push_cast; ring, 𝒸                ]
    rw [e1, div_le_iff₀ (by positivity)]
    have hLA : 0 < L ^ (-A) := by positivity
    calc L ^ (A + 3) * L ^ (-A) ≤ (A + 3) ^ (A + 3) * x * L ^ (-A) :=
          mul_le_mul_of_nonneg_right hb hLA.le
      _ = C3 * R * l2 ^ 2 := by simp only [C3, R]; field_simp
theorem theorem2_of_siegelWalfisz (hSW : SiegelWalfisz) : Theorem2 :=
  theorem2_of_bound2_4 (bound2_4_of hSW)
end LeanLab.HeathBrown1985
end

-- module LeanLab.HeathBrown1985.Sigma2
noncomputable section
namespace LeanLab.HeathBrown1985
open Finset
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius
open scoped Classical
theorem abs_ck_le (U V k : ℕ) : |ck U V k| ≤ 𝒜        k := by
  rw [← ck_eq, 𝓺                           ]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ x ∈ k.divisorsAntidiagonal, |muLe U x.1 * lamLe V x.2|
      ≤ ∑ x ∈ k.divisorsAntidiagonal, Λ x.2 := by
        apply sum_le_sum; intro x _
        simp only [muLe, lamLe, 𝒾                        ]
        have h0 : 0 ≤ Λ x.2 := 𝒬                                    
        have h1 : |(μ x.1 : ℝ)| ≤ 1 := by exact_mod_cast 𝒳                                    
        split_ifs <;> simp [abs_mul, abs_of_nonneg h0] <;> nlinarith [abs_nonneg (μ x.1 : ℝ)]
    _ = ∑ d ∈ k.divisors, Λ d := by
        rw [Nat.sum_divisorsAntidiagonal' (fun _ b => Λ b)]
    _ = 𝒜        k := 𝕭                                 
theorem inner_S2_eq (x Q : ℝ) (hx : 1 ≤ x) (m k : ℕ) (hk : 1 ≤ k) (hm : m ∈ mRange x) :
    ∑ r ∈ Icc 1 (⌊3 * x⌋₊ / k), fm x Q m (k * r) = resSum (DeltaQ Q) ⌊x⌋₊ k (m % k) := by
  simp only [mRange, mem_filter, mem_Icc] at hm
  obtain ⟨⟨hm1, hm3⟩, hm2⟩ := hm
  have hx0 : 0 < x := by linarith
  have hfx : (⌊x⌋₊ : ℝ) ≤ x := 𝒦            hx0.le
  have hfxm : ⌊x⌋₊ < m := by
    have : (⌊x⌋₊ : ℝ) < m := by linarith
    exact_mod_cast this
  unfold resSum
  rw [← sum_filter_ne_zero]
  symm; rw [← sum_filter_ne_zero]; symm
  apply 𝓴                (fun r => m - k * r) (fun n => (m - n) / k)
  · intro r hr
    simp only [mem_filter, mem_Icc] at hr ⊢
    obtain ⟨⟨hr1, hrN⟩, hne⟩ := hr
    unfold fm at hne
    split_ifs at hne with hc
    · obtain ⟨h1, h2⟩ := hc
      have hkrR : ((k * r : ℕ) : ℝ) ≥ (m : ℝ) - x := h1
      refine ⟨⟨⟨by omega, ?_⟩, ?_⟩, hne⟩
      · have : ((m - k * r : ℕ) : ℝ) ≤ x := by push_cast [h2.le] at h1 ⊢; linarith
        exact 𝓆            this
      · have h3 : m - k * r + k * r = m := 𝓯                  h2.le
        have : (m - k * r) % k = m % k := by
          conv_rhs => rw [← h3]
          rw [𝓹                        ]
        exact this
    · exact absurd rfl hne
  · intro n hn
    simp only [mem_filter, mem_Icc] at hn ⊢
    obtain ⟨⟨⟨hn1, hnx⟩, hmod⟩, hne⟩ := hn
    have hnR : (n : ℝ) ≤ x := le_trans (by exact_mod_cast hnx) hfx
    have hlt : n < m := by omega
    have hdvd : k ∣ m - n := (𝓈                  hlt.le).mp hmod
    obtain ⟨r, hr⟩ := hdvd
    have hrv : (m - n) / k = r := by rw [hr]; exact 𝓂                       r (by omega)
    rw [hrv]
    have hr1 : 1 ≤ r := by
      rcases 𝒵                  r with h | h
      · rw [h, mul_zero] at hr; omega
      · exact h
    have hkr : k * r = m - n := hr.symm
    have hmR : (m : ℝ) ≤ 3 * x := le_trans (by exact_mod_cast hm3) (𝒦            (by linarith))
    refine ⟨⟨hr1, ?_⟩, ?_⟩
    · rw [𝓒                     hk]
      have : k * r ≤ m := by omega
      linarith [𝓥            r k]
    · unfold fm
      have hsubR : ((k * r : ℕ) : ℝ) = (m : ℝ) - n := by rw [hkr]; push_cast [hlt.le]; ring
      rw [if_pos ⟨by rw [hsubR]; linarith, by omega⟩]
      rw [hkr, 𝓎                hlt.le]; exact hne
  · intro r hr
    simp only [mem_filter, mem_Icc] at hr
    obtain ⟨_, hne⟩ := hr
    unfold fm at hne
    split_ifs at hne with hc
    · have h2 := hc.2
      rw [𝓎                h2.le]; exact 𝓂                       r (by omega)
    · exact absurd rfl hne
  · intro n hn
    simp only [mem_filter, mem_Icc] at hn
    obtain ⟨⟨⟨hn1, hnx⟩, hmod⟩, _⟩ := hn
    have hlt : n < m := by omega
    have hdvd : k ∣ m - n := (𝓈                  hlt.le).mp hmod
    rw [𝕡                   hdvd]; omega
  · intro r hr
    simp only [mem_filter, mem_Icc] at hr
    obtain ⟨_, hne⟩ := hr
    unfold fm at hne ⊢
    split_ifs at hne with hc
    · have h2 := hc.2
      rw [if_pos hc]
    · exact absurd rfl hne
theorem card_mRange_mod_le (x : ℝ) (hx : 1 ≤ x) (k r : ℕ) (hk : 1 ≤ k) (hkx : (k : ℝ) ≤ x) :
    (((mRange x).filter (fun m => m % k = r)).card : ℝ) ≤ 2 * x / k := by
  set a := ⌊2 * x⌋₊ + 1
  set b := ⌊3 * x⌋₊
  have hx0 : 0 < x := by linarith
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hsub : ((mRange x).filter (fun m => m % k = r)).card ≤ ((b - a) / k + 1) := by
    have : ((mRange x).filter (fun m => m % k = r)).card ≤ (range ((b - a) / k + 1)).card := by
      apply card_le_card_of_injOn (fun m => (m - a) / k)
      · intro m hm
        simp only [coe_filter, mRange, mem_filter, mem_Icc, 𝓛               ] at hm
        simp only [coe_range, 𝕘          ]
        have : m - a ≤ b - a := Nat.sub_le_sub_right hm.1.1.2 a
        exact 𝔱                 (𝕞                    this)
      · intro m hm m' hm' h
        simp only [coe_filter, mRange, mem_filter, mem_Icc, 𝓛               ] at hm hm'
        simp only at h
        have ha : a ≤ m := by
          have : (⌊2 * x⌋₊ : ℝ) < m := lt_of_le_of_lt (𝒦            (by linarith)) hm.1.2
          have : ⌊2 * x⌋₊ < m := by exact_mod_cast this
          omega
        have ha' : a ≤ m' := by
          have : (⌊2 * x⌋₊ : ℝ) < m' := lt_of_le_of_lt (𝒦            (by linarith)) hm'.1.2
          have : ⌊2 * x⌋₊ < m' := by exact_mod_cast this
          omega
        have hmod : (m - a) % k = (m' - a) % k := by
          have e1 : (m - a + a) % k = (m' - a + a) % k := by
            rw [𝓯                  ha, 𝓯                  ha', hm.2, hm'.2]
          have := 𝖎                           a e1
          exact this
        have : m - a = m' - a := by
          rw [← 𝔒               (m - a) k, ← 𝔒               (m' - a) k, h, hmod]
        omega
    simpa using this
  have hba : ((b - a : ℕ) : ℝ) ≤ x := by
    rcases le_or_gt a b with h | h
    · rw [𝓮            h]
      have h1 : (b : ℝ) ≤ 3 * x := 𝒦            (by linarith)
      have h2 : 2 * x < (a : ℝ) := by
        have := 𝓏                    (2 * x)
        simp only [a]; push_cast; linarith
      linarith
    · rw [Nat.sub_eq_zero_of_le h.le]; simp; linarith
  calc (((mRange x).filter (fun m => m % k = r)).card : ℝ) ≤ (((b - a) / k + 1 : ℕ) : ℝ) := by
        exact_mod_cast hsub
    _ ≤ x / k + 1 := by
        push_cast
        have : (((b - a) / k : ℕ) : ℝ) ≤ ((b - a : ℕ) : ℝ) / k := 𝓼              
        have : ((b - a : ℕ) : ℝ) / k ≤ x / k := div_le_div_of_nonneg_right hba hkR.le
        linarith
    _ ≤ 2 * x / k := by
        have : 1 ≤ x / k := by rw [le_div_iff₀ hkR]; linarith
        have e : 2 * x / k = x / k + x / k := by ring
        linarith
theorem sum_m_resSum_le (x Q : ℝ) (hx : 1 ≤ x) (k : ℕ) (hk : 1 ≤ k) (hkx : (k : ℝ) ≤ x) :
    ∑ m ∈ mRange x, |resSum (DeltaQ Q) ⌊x⌋₊ k (m % k)| ≤ 2 * x / k * delta1 x k Q := by
  rw [delta1_eq x k Q hk]
  rw [← 𝓧                               (g := fun m => m % k) (t := range k)
    (fun m _ => by simp only [mem_range]; exact 𝔔          _ (by omega))]
  rw [mul_sum]
  apply sum_le_sum; intro r _
  rw [sum_congr rfl (fun m hm => by rw [(mem_filter.mp hm).2]), sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (card_mRange_mod_le x hx k r hk hkx) (abs_nonneg _)
theorem boundSigma2_of (h2 : Lemma2) : BoundSigma2 := by
  intro B hB
  obtain ⟨C, hC⟩ := h2 B hB
  refine ⟨2 * |C|, fun x hx => ?_⟩
  set L := 𝒜        x
  have hL0 : 0 < L := 𝒴            (by linarith)
  have hx0 : 0 < x := by linarith
  set Q := L ^ B
  have hQ0 : 0 < Q := 𝒲                    hL0 _
  set U := ⌊Q⌋₊
  set V := ⌊x / Q ^ 2⌋₊
  have hUV : ((U * V : ℕ) : ℝ) ≤ x / Q := by
    push_cast
    have hU : (U : ℝ) ≤ Q := 𝒦            hQ0.le
    have hV : (V : ℝ) ≤ x / Q ^ 2 := 𝒦            (by positivity)
    calc (U : ℝ) * V ≤ Q * (x / Q ^ 2) := mul_le_mul hU hV (by positivity) hQ0.le
      _ = x / Q := by field_simp
  have hUVx : ((U * V : ℕ) : ℝ) ≤ x := by
    rcases le_or_gt 1 Q with h | h
    · exact hUV.trans (div_le_self hx0.le h)
    · have : U = 0 := 𝕩.mpr                 h
      rw [this]; simp; linarith
  have hstep : ∀ m ∈ mRange x, |S2 U V ⌊3 * x⌋₊ (fm x Q m)| ≤
      ∑ k ∈ Icc 1 (U * V), L * |resSum (DeltaQ Q) ⌊x⌋₊ k (m % k)| := by
    intro m hm
    unfold S2
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun k hk => ?_))
    have hk1 := (mem_Icc.mp hk).1
    have hkx : (k : ℝ) ≤ x := le_trans (by exact_mod_cast (mem_Icc.mp hk).2) hUVx
    rw [abs_mul, inner_S2_eq x Q (by linarith) m k hk1 hm]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact (abs_ck_le U V k).trans (𝒢               (by exact_mod_cast hk1) hkx)
  have hsum : Sigma2 x Q ≤ 2 * L * x * ∑ k ∈ Icc 1 (U * V), delta1 x k Q / k := by
    unfold Sigma2
    refine (sum_le_sum hstep).trans ?_
    rw [sum_comm]
    rw [mul_sum]
    apply sum_le_sum; intro k hk
    have hk1 := (mem_Icc.mp hk).1
    have hkx : (k : ℝ) ≤ x := le_trans (by exact_mod_cast (mem_Icc.mp hk).2) hUVx
    rw [← mul_sum]
    have h := sum_m_resSum_le x Q (by linarith) k hk1 hkx
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk1
    calc L * ∑ m ∈ mRange x, |resSum (DeltaQ Q) ⌊x⌋₊ k (m % k)| ≤ L * (2 * x / k * delta1 x k Q) :=
          mul_le_mul_of_nonneg_left h hL0.le
      _ = 2 * L * x * (delta1 x k Q / k) := by field_simp
  have hL2 := hC x hx ((U * V : ℕ) : ℝ) hUV
  rw [𝓑                ] at hL2
  refine hsum.trans ?_
  have hP : 0 ≤ x * Q ^ (-(1 : ℝ) / 2) * L ^ 7 := by positivity
  calc 2 * L * x * ∑ k ∈ Icc 1 (U * V), delta1 x k Q / k
      ≤ 2 * L * x * (C * x * Q ^ (-(1 : ℝ) / 2) * L ^ 7) :=
        mul_le_mul_of_nonneg_left hL2 (by positivity)
    _ ≤ 2 * L * x * (|C| * x * Q ^ (-(1 : ℝ) / 2) * L ^ 7) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have e1 : C * x * Q ^ (-(1 : ℝ) / 2) * L ^ 7 = C * (x * Q ^ (-(1 : ℝ) / 2) * L ^ 7) := by ring
        have e2 : |C| * x * Q ^ (-(1 : ℝ) / 2) * L ^ 7 =
            |C| * (x * Q ^ (-(1 : ℝ) / 2) * L ^ 7) := by ring
        rw [e1, e2]
        exact mul_le_mul_of_nonneg_right (le_abs_self _) hP
    _ = 2 * |C| * x ^ 2 * Q ^ (-(1 : ℝ) / 2) * L ^ 8 := by ring
theorem boundSigma2_of_siegelWalfisz (hSW : SiegelWalfisz) : BoundSigma2 :=
  boundSigma2_of (lemma2_of (lemma1_7_of (bound2_4_of hSW)) bound2_5 divMoment2 divMoment3)
end LeanLab.HeathBrown1985
end

-- module LeanLab.HeathBrown1985.Sigma1
noncomputable section
namespace LeanLab.HeathBrown1985
open Real Finset Filter
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius
open scoped Classical
theorem abs_DeltaQ_le_cube_log (Q : ℝ) (hQ : 0 ≤ Q) (n : ℕ) :
    |DeltaQ Q n| ≤ Q ^ 3 + 𝒜        n := by
  unfold DeltaQ
  refine (abs_sub _ _).trans (add_le_add (abs_LambdaQ_le_cube Q hQ n) ?_)
  rw [abs_of_nonneg 𝒬                                    ]
  exact 𝒽                                    
theorem abs_apSum_crude (Q : ℝ) (hQ : 0 ≤ Q) (t c m : ℕ) :
    |apSum (DeltaQ Q) (t : ℝ) c m| ≤ t * (Q ^ 3 + 𝒜        t) := by
  unfold apSum; rw [𝓑                ]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ n ∈ Icc 1 t, |DeltaQ Q n| :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => abs_nonneg _)
    _ ≤ ∑ n ∈ Icc 1 t, (Q ^ 3 + 𝒜        t) := by
        apply sum_le_sum; intro n hn
        have hn1 := (mem_Icc.mp hn).1
        refine (abs_DeltaQ_le_cube_log Q hQ n).trans ?_
        have : 𝒜        n ≤ 𝒜        t :=
          𝒢               (by exact_mod_cast hn1) (by exact_mod_cast (mem_Icc.mp hn).2)
        linarith
    _ = _ := by rw [sum_const, 𝓁           , nsmul_eq_mul]; simp
theorem gcd_le_sum_divisors (c m : ℕ) (hc : 1 ≤ c) :
    (Nat.gcd c m : ℝ) ≤ ∑ a ∈ c.divisors.filter (fun a => m % a = 0), (a : ℝ) := by
  have hmem : Nat.gcd c m ∈ c.divisors.filter (fun a => m % a = 0) := by
    simp only [mem_filter, 𝓜               ]
    exact ⟨⟨𝓪                c m, by omega⟩, 𝔈                      (𝓳                 c m)⟩
  exact single_le_sum (f := fun a : ℕ => (a : ℝ)) (fun _ _ => by positivity) hmem
theorem sum_gcd_mRange_le (x : ℝ) (hx : 1 ≤ x) (c : ℕ) (hc : 1 ≤ c) (hcx : (c : ℝ) ≤ x) :
    ∑ m ∈ mRange x, (Nat.gcd c m : ℝ) ≤ 2 * x * (c.divisors.card : ℝ) := by
  calc ∑ m ∈ mRange x, (Nat.gcd c m : ℝ)
      ≤ ∑ m ∈ mRange x, ∑ a ∈ c.divisors.filter (fun a => m % a = 0), (a : ℝ) :=
        sum_le_sum (fun m _ => gcd_le_sum_divisors c m hc)
    _ = ∑ a ∈ c.divisors, ∑ m ∈ (mRange x).filter (fun m => m % a = 0), (a : ℝ) := by
        rw [𝓌                (t' := c.divisors)
          (s' := fun a => (mRange x).filter (fun m => m % a = 0))]
        intro m a
        simp only [mem_filter]
        tauto
    _ ≤ ∑ a ∈ c.divisors, 2 * x := by
        apply sum_le_sum; intro a ha
        have ha1 : 1 ≤ a := 𝒷                       ha
        have hac : a ≤ c := 𝔅              ha
        have haR : (0 : ℝ) < a := by exact_mod_cast ha1
        rw [sum_const, nsmul_eq_mul]
        have h := card_mRange_mod_le x hx a 0 ha1 (le_trans (by exact_mod_cast hac) hcx)
        calc _ ≤ 2 * x / a * a := mul_le_mul_of_nonneg_right h haR.le
          _ = 2 * x := by field_simp
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
theorem apSum_bound (A K7 : ℝ) (hA : 0 < A)
    (hK7 : ∀ x : ℝ, 2 ≤ x → ∀ Q : ℝ, 1 ≤ Q → Q ≤ x → ∀ k l : ℕ, 1 ≤ k → (k : ℝ) ≤ x →
      |apSum (DeltaQ Q) x k l| ≤
        K7 * (Q * 𝒜        x ^ 2 + x * 𝒜        x / (k * Q) * (Nat.gcd k l : ℝ) *
          (k.divisors.card : ℝ) + x * 𝒜        x ^ (-A)))
    (x Q : ℝ) (hx4 : 4 ≤ x) (hQ1 : 1 ≤ Q) (hQs : Q ≤ 𝒪         x)
    (c m : ℕ) (hc : 1 ≤ c) (hcQ : (c : ℝ) ≤ Q) (t : ℕ) (ht : 1 ≤ t) (htx : t ≤ ⌊x⌋₊) :
    |apSum (DeltaQ Q) (t : ℝ) c m| ≤
      (|K7| * (Q * 𝒜        x ^ 2 + x * (𝒜        x / 2) ^ (-A)) +
        𝒪         x * (Q ^ 3 + 𝒜        x)) +
      |K7| * x * 𝒜        x * (c.divisors.card : ℝ) / (c * Q) * (Nat.gcd c m : ℝ) := by
  set L := 𝒜        x
  have hx0 : 0 < x := by linarith
  have hL0 : 0 < L := 𝒴            (by linarith)
  have hQ0 : 0 < Q := by linarith
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hsx : 2 ≤ 𝒪         x := by
    rw [show (2 : ℝ) = 𝒪         4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, 𝔬            (by norm_num)]]
    exact 𝓢                 hx4
  have htR : (t : ℝ) ≤ x := le_trans (by exact_mod_cast htx) (𝒦            hx0.le)
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hlt : 𝒜        t ≤ L := 𝒢               (by linarith) htR
  have hlt0 : 0 ≤ 𝒜        t := 𝒯               ht1
  have hP0 : 0 ≤ |K7| * (Q * L ^ 2 + x * (L / 2) ^ (-A)) := by positivity
  have hS0 : 0 ≤ 𝒪         x * (Q ^ 3 + L) := by positivity
  have hR0 : 0 ≤ |K7| * x * L * (c.divisors.card : ℝ) / (c * Q) * (Nat.gcd c m : ℝ) := by
    positivity
  rcases le_or_gt (t : ℝ) (𝒪         x) with h | h
  · have h1 := abs_apSum_crude Q hQ0.le t c m
    have h2 : (t : ℝ) * (Q ^ 3 + 𝒜        t) ≤ 𝒪         x * (Q ^ 3 + L) :=
      mul_le_mul h (by linarith) (by positivity) (by positivity)
    linarith
  · have hlt2 : L / 2 ≤ 𝒜        t := by
      rw [← 𝕄             hx0.le]
      exact 𝒢               (by linarith) h.le
    have ht2 : (2 : ℝ) ≤ t := by linarith
    have hQt : Q ≤ t := by linarith
    have hct : (c : ℝ) ≤ t := by linarith
    have hk := hK7 t ht2 Q hQ1 hQt c m hc hct
    set g := (Nat.gcd c m : ℝ)
    set d := (c.divisors.card : ℝ)
    have hg0 : 0 ≤ g := by positivity
    have hd0 : 0 ≤ d := by positivity
    have p1 : Q * 𝒜        t ^ 2 ≤ Q * L ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlt0 hlt 2) hQ0.le
    have p2 : (t : ℝ) * 𝒜        t / (c * Q) * g * d ≤ x * L / (c * Q) * g * d := by
      have := mul_le_mul htR hlt hlt0 hx0.le
      apply mul_le_mul_of_nonneg_right _ hd0
      apply mul_le_mul_of_nonneg_right _ hg0
      exact div_le_div_of_nonneg_right this (by positivity)
    have p3 : (t : ℝ) * 𝒜        t ^ (-A) ≤ x * (L / 2) ^ (-A) :=
      mul_le_mul htR (𝒻                           (by positivity) hlt2 (by linarith))
        (by positivity) hx0.le
    have hX0 : 0 ≤ Q * 𝒜        t ^ 2 + (t : ℝ) * 𝒜        t / (c * Q) * g * d +
        (t : ℝ) * 𝒜        t ^ (-A) := by positivity
    have hX : Q * 𝒜        t ^ 2 + (t : ℝ) * 𝒜        t / (c * Q) * g * d +
        (t : ℝ) * 𝒜        t ^ (-A) ≤ Q * L ^ 2 + x * L / (c * Q) * g * d + x * (L / 2) ^ (-A) := by
      linarith
    have hk2 : K7 * (Q * 𝒜        t ^ 2 + (t : ℝ) * 𝒜        t / (c * Q) * g * d +
        (t : ℝ) * 𝒜        t ^ (-A)) ≤
        |K7| * (Q * L ^ 2 + x * L / (c * Q) * g * d + x * (L / 2) ^ (-A)) :=
      (mul_le_mul_of_nonneg_right (le_abs_self K7) hX0).trans
        (mul_le_mul_of_nonneg_left hX (abs_nonneg _))
    have e : |K7| * (Q * L ^ 2 + x * L / (c * Q) * g * d + x * (L / 2) ^ (-A)) =
        |K7| * (Q * L ^ 2 + x * (L / 2) ^ (-A)) + |K7| * x * L * d / (c * Q) * g := by ring
    linarith
theorem abs_S1_le (x Q : ℝ) (hx : 1 ≤ x) (hQ0 : 0 ≤ Q) (hQx : Q ≤ x) (m : ℕ) (hm : m ∈ mRange x)
    (P : ℝ) (R : ℕ → ℝ)
    (hB : ∀ c : ℕ, 1 ≤ c → (c : ℝ) ≤ Q → ∀ t : ℕ, 1 ≤ t → t ≤ ⌊x⌋₊ →
      |apSum (DeltaQ Q) (t : ℝ) c m| ≤ P + R c * (Nat.gcd c m : ℝ)) :
    |S1 ⌊Q⌋₊ ⌊3 * x⌋₊ (fm x Q m)| ≤
      ∑ c ∈ Icc 1 ⌊Q⌋₊, (P + R c * (Nat.gcd c m : ℝ)) * 𝒜        (3 * x) := by
  unfold S1
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun c hc => ?_))
  have hc1 := (mem_Icc.mp hc).1
  have hcQ : (c : ℝ) ≤ Q := le_trans (by exact_mod_cast (mem_Icc.mp hc).2) (𝒦            hQ0)
  have hμ : |(μ c : ℝ)| ≤ 1 := by exact_mod_cast 𝒳                                    
  have hin := abs_inner_S1_le x Q hx m c hc1 (hcQ.trans hQx) hm _ (hB c hc1 hcQ)
  rw [abs_mul]
  calc |(μ c : ℝ)| * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hμ (abs_nonneg _)
    _ ≤ _ := by rw [one_mul]; exact hin
theorem sigma1_le_sum (x Q : ℝ) (hx : 1 ≤ x) (hQ0 : 0 ≤ Q) (hQx : Q ≤ x)
    (P : ℝ) (hP : 0 ≤ P) (R : ℕ → ℝ) (hR : ∀ c, 0 ≤ R c)
    (hB : ∀ m ∈ mRange x, ∀ c : ℕ, 1 ≤ c → (c : ℝ) ≤ Q → ∀ t : ℕ, 1 ≤ t → t ≤ ⌊x⌋₊ →
      |apSum (DeltaQ Q) (t : ℝ) c m| ≤ P + R c * (Nat.gcd c m : ℝ)) :
    Sigma1 x Q ≤ 𝒜        (3 * x) *
      (2 * x * Q * P + ∑ c ∈ Icc 1 ⌊Q⌋₊, R c * (2 * x * (c.divisors.card : ℝ))) := by
  have hl3 : 0 ≤ 𝒜        (3 * x) := 𝒯               (by linarith)
  have hcard : ((mRange x).card : ℝ) ≤ 2 * x := by
    have h := card_mRange_mod_le x hx 1 0 le_rfl (by simpa using hx)
    have e : (mRange x).filter (fun m => m % 1 = 0) = mRange x := by
      apply filter_true_of_mem; intro m _; exact Nat.mod_one m
    rw [e] at h; simpa using h
  unfold Sigma1
  refine (sum_le_sum (fun m hm => abs_S1_le x Q hx hQ0 hQx m hm P R (hB m hm))).trans ?_
  rw [sum_comm]
  have hterm : ∀ c ∈ Icc 1 ⌊Q⌋₊, ∑ m ∈ mRange x, (P + R c * (Nat.gcd c m : ℝ)) * 𝒜        (3 * x)
      ≤ 𝒜        (3 * x) * (2 * x * P + R c * (2 * x * (c.divisors.card : ℝ))) := by
    intro c hc
    have hc1 := (mem_Icc.mp hc).1
    have hcQ : (c : ℝ) ≤ Q := le_trans (by exact_mod_cast (mem_Icc.mp hc).2) (𝒦            hQ0)
    rw [← sum_mul, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_comm]
    apply mul_le_mul_of_nonneg_left _ hl3
    apply add_le_add
    · exact mul_le_mul_of_nonneg_right hcard hP
    · exact mul_le_mul_of_nonneg_left (sum_gcd_mRange_le x hx c hc1 (hcQ.trans hQx)) (hR c)
  refine (sum_le_sum hterm).trans ?_
  rw [← mul_sum, sum_add_distrib, sum_const, 𝓁           , nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ hl3
  have hU : ((⌊Q⌋₊ + 1 - 1 : ℕ) : ℝ) ≤ Q := by simpa using 𝒦            hQ0
  have : ((⌊Q⌋₊ + 1 - 1 : ℕ) : ℝ) * (2 * x * P) ≤ Q * (2 * x * P) :=
    mul_le_mul_of_nonneg_right hU (by positivity)
  linarith
theorem sigma1_crude (x Q : ℝ) (hx : 1 ≤ x) (hQ : 0 ≤ Q) :
    Sigma1 x Q ≤ 27 * x ^ 3 * Q * (Q ^ 3 + 3 * x) := by
  have hx0 : 0 < x := by linarith
  set N := ⌊3 * x⌋₊
  have hN : (N : ℝ) ≤ 3 * x := 𝒦            (by linarith)
  set E := 3 * x * (Q ^ 3 + 3 * x)
  have hE0 : 0 ≤ E := by positivity
  have hm : ∀ m ∈ mRange x, |S1 ⌊Q⌋₊ N (fm x Q m)| ≤ Q * (3 * x * E) := by
    intro m hm
    simp only [mRange, mem_filter, mem_Icc] at hm
    have hmN : (m : ℝ) ≤ 3 * x := le_trans (by exact_mod_cast hm.1.2) hN
    have hf : ∀ n, |fm x Q m n| ≤ Q ^ 3 + 3 * x := by
      intro n
      unfold fm
      split_ifs with h
      · refine (abs_DeltaQ_le_cube_log Q hQ _).trans ?_
        have hlt : n < m := h.2
        have h1 : 𝒜        ((m - n : ℕ) : ℝ) ≤ ((m - n : ℕ) : ℝ) :=
          (𝓉                          (by exact_mod_cast (show 0 < m - n by omega))).trans
            (by linarith)
        have h2 : ((m - n : ℕ) : ℝ) ≤ 3 * x :=
          le_trans (by exact_mod_cast 𝓾          m n) hmN
        linarith
      · simp; positivity
    unfold S1
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ c ∈ Icc 1 ⌊Q⌋₊, 3 * x * E := by
          apply sum_le_sum; intro c hc
          have hc1 := (mem_Icc.mp hc).1
          rw [abs_mul]
          have hμ : |(μ c : ℝ)| ≤ 1 := by exact_mod_cast 𝒳                                    
          refine (mul_le_mul_of_nonneg_right hμ (abs_nonneg _)).trans ?_
          rw [one_mul]
          refine (abs_sum_le_sum_abs _ _).trans ?_
          calc _ ≤ ∑ r ∈ Icc 1 (N / c), E := by
                apply sum_le_sum; intro r hr
                have hr1 := (mem_Icc.mp hr).1
                have hrN : (r : ℝ) ≤ 3 * x := by
                  have : r ≤ N := (mem_Icc.mp hr).2.trans (𝔾               N c)
                  exact le_trans (by exact_mod_cast this) hN
                have hr1R : (1 : ℝ) ≤ r := by exact_mod_cast hr1
                rw [abs_mul, abs_of_nonneg (𝒯               hr1R)]
                have hlr : 𝒜        r ≤ 3 * x :=
                  (𝓉                          (by linarith)).trans (by linarith)
                exact mul_le_mul hlr (hf _) (abs_nonneg _) (by positivity)
            _ = ((N / c : ℕ) : ℝ) * E := by
                rw [sum_const, 𝓁           , nsmul_eq_mul]; simp
            _ ≤ 3 * x * E := by
                apply mul_le_mul_of_nonneg_right _ hE0
                exact le_trans (by exact_mod_cast 𝔾               N c) hN
      _ = ((⌊Q⌋₊ : ℕ) : ℝ) * (3 * x * E) := by
          rw [sum_const, 𝓁           , nsmul_eq_mul]; simp
      _ ≤ Q * (3 * x * E) := mul_le_mul_of_nonneg_right (𝒦            hQ) (by positivity)
  unfold Sigma1
  refine (sum_le_sum hm).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have hcard : ((mRange x).card : ℝ) ≤ 3 * x := by
    have : (mRange x).card ≤ N := by
      unfold mRange
      refine (card_filter_le _ _).trans ?_
      simp
      exact le_rfl
    exact le_trans (by exact_mod_cast this) hN
  calc _ ≤ 3 * x * (Q * (3 * x * E)) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by simp only [E]; ring
theorem ev_sigma1 (B : ℝ) (hB : 0 < B) : ∃ X1 : ℝ, ∀ x : ℝ, X1 ≤ x →
    4 ≤ x ∧ 1 ≤ 𝒜        x ∧
      (𝒜        x ^ B) ^ 2 * (𝒜        x * ((𝒜        x ^ B) ^ 3 + 𝒜        x)) ≤
        𝒪         x := by
  have ev1 := 𝔜.eventually_ge_atTop                      (1 : ℝ)
  have ev2 := (isLittleO_log_rpow_rpow_atTop (5 * B + 2) (by norm_num : (0 : ℝ) < 1 / 2)).bound
    (by norm_num : (0 : ℝ) < 1 / 2)
  have ev3 := eventually_ge_atTop (4 : ℝ)
  obtain ⟨X1, hX1⟩ := eventually_atTop.mp (ev1.and (ev2.and ev3))
  refine ⟨X1, fun x hx => ?_⟩
  obtain ⟨hL1, hbig, hx4⟩ := hX1 x hx
  have hx0 : 0 < x := by linarith
  have hL0 : 0 < 𝒜        x := by linarith
  have hQ1 : 1 ≤ 𝒜        x ^ B := 𝔎                hL1 hB.le
  refine ⟨hx4, hL1, ?_⟩
  have e : (𝒜        x ^ B) ^ 5 * 𝒜        x ^ 2 = 𝒜        x ^ (5 * B + 2) := by
    rw [← 𝒸                 (𝒜        x ^ B) 5, ← 𝓀             hL0.le,
      ← 𝒸                 (𝒜        x) 2, ← 𝓃             hL0]
    congr 1; push_cast; ring
  rw [𝓍               , 𝓍               , abs_of_pos (𝒲                    hx0 _),
    abs_of_nonneg (𝒶                hL0.le _)] at hbig
  rw [𝓲                ]
  set L := 𝒜        x
  set Q := L ^ B
  have a1 : Q ^ 5 * L ≤ Q ^ 5 * L ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have a2 : Q ^ 2 ≤ Q ^ 5 := pow_le_pow_right₀ hQ1 (by norm_num)
  have a3 : Q ^ 2 * L ^ 2 ≤ Q ^ 5 * L ^ 2 := mul_le_mul_of_nonneg_right a2 (by positivity)
  calc Q ^ 2 * (L * (Q ^ 3 + L)) = Q ^ 5 * L + Q ^ 2 * L ^ 2 := by ring
    _ ≤ 2 * (Q ^ 5 * L ^ 2) := by linarith
    _ ≤ x ^ (1 / 2 : ℝ) := by rw [e]; linarith
theorem bound3_2_of (h7 : Lemma1_7) : Bound3_2 := by
  intro B hB
  obtain ⟨K7, hK7⟩ := h7 (2 * B + 5) (by positivity)
  obtain ⟨X1, hX1⟩ := ev_sigma1 B hB
  set A := 2 * B + 5 with hAdef
  set X := max X1 2
  set l2 := 𝒜        2
  have hl2 : 0 < l2 := 𝒴            one_lt_two
  set LX := 𝒜        X
  have hLX : l2 ≤ LX := 𝒢               (by norm_num) (le_max_right _ _)
  have hX2 : (2 : ℝ) ≤ X := le_max_right _ _
  set QX := LX ^ B
  have hQX : 0 < QX := 𝒲                    (by linarith) _
  set bnd := 27 * X ^ 3 * QX * (QX ^ 3 + 3 * X)
  set low := 4 * l2 ^ 6 / QX
  have hlow : 0 < low := by positivity
  set K := |K7|
  have hK : 0 ≤ K := abs_nonneg _
  set Kb := 6 * K + 6 * K * 2 ^ A + 6 + 96 * K
  refine ⟨max (bnd / low) Kb, fun x hx2 => ?_⟩
  have hx0 : 0 < x := by linarith
  set L := 𝒜        x
  have hL2 : l2 ≤ L := 𝒢               (by norm_num) hx2
  have hL0 : 0 < L := by linarith
  set Q := L ^ B
  have hQ0 : 0 < Q := 𝒲                    hL0 _
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = x ^ 2 * L ^ 6 / Q := ⟨_, rfl⟩
  have hT0 : 0 < T := by rw [hT]; positivity
  have eR : max (bnd / low) Kb * x ^ 2 * L ^ 6 / Q = max (bnd / low) Kb * T := by
    rw [hT]; ring
  rw [eR]
  rcases le_or_gt x X with hxX | hxX
  · have hLLX : L ≤ LX := 𝒢               hx0 hxX
    have hQQX : Q ≤ QX := 𝒹                 hL0.le hLLX hB.le
    have h1 := sigma1_crude x Q (by linarith) hQ0.le
    have h2 : 27 * x ^ 3 * Q * (Q ^ 3 + 3 * x) ≤ bnd := by
      simp only [bnd]; gcongr
    have h3 : low ≤ T := by
      rw [hT]
      apply div_le_div₀ (by positivity) _ hQ0 hQQX
      have h4 : (2 : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by norm_num) hx2 2
      have h5 : l2 ^ 6 ≤ L ^ 6 := pow_le_pow_left₀ hl2.le hL2 6
      calc 4 * l2 ^ 6 = 2 ^ 2 * l2 ^ 6 := by norm_num
        _ ≤ x ^ 2 * L ^ 6 := mul_le_mul h4 h5 (by positivity) (by positivity)
    calc Sigma1 x Q ≤ bnd := h1.trans h2
      _ = bnd / low * low := by field_simp
      _ ≤ bnd / low * T := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ ≤ max (bnd / low) Kb * T := mul_le_mul_of_nonneg_right (le_max_left _ _) hT0.le
  · obtain ⟨hx4, hL1, hE⟩ := hX1 x (le_trans (le_max_left _ _) hxX.le)
    have hE' : Q ^ 2 * (L * (Q ^ 3 + L)) ≤ 𝒪         x := hE
    have hQ1 : 1 ≤ Q := 𝔎                hL1 hB.le
    have hsq : 𝒪         x * 𝒪         x = x := 𝓬                  hx0.le
    have hsx2 : 2 ≤ 𝒪         x := by
      rw [show (2 : ℝ) = 𝒪         4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, 𝔬            (by norm_num)]]
      exact 𝓢                 hx4
    have hsxx : 𝒪         x ≤ x := by nlinarith
    have hQ3 : 1 ≤ Q ^ 3 := one_le_pow₀ hQ1
    have hQQ3 : Q ≤ Q ^ 3 := by
      calc Q = Q ^ 1 := (pow_one Q).symm
        _ ≤ Q ^ 3 := pow_le_pow_right₀ hQ1 (by norm_num)
    have hQL : Q ≤ L * (Q ^ 3 + L) := by nlinarith
    have h1LQ : 1 ≤ L * (Q ^ 3 + L) := by linarith
    have hQ2 : 0 < Q ^ 2 := by positivity
    have hQs : Q ≤ 𝒪         x := by
      calc Q ≤ Q ^ 2 := by nlinarith
        _ ≤ Q ^ 2 * (L * (Q ^ 3 + L)) := le_mul_of_one_le_right hQ2.le h1LQ
        _ ≤ _ := hE'
    have hQ3x : Q ^ 3 ≤ x := by
      calc Q ^ 3 = Q ^ 2 * Q := by ring
        _ ≤ Q ^ 2 * (L * (Q ^ 3 + L)) := mul_le_mul_of_nonneg_left hQL hQ2.le
        _ ≤ x := hE'.trans hsxx
    have hQx : Q ≤ x := hQs.trans hsxx
    set P := K * (Q * L ^ 2 + x * (L / 2) ^ (-A)) + 𝒪         x * (Q ^ 3 + L) with hPdef
    set R : ℕ → ℝ := fun c => K * x * L * (c.divisors.card : ℝ) / (c * Q) with hRdef
    have hP0 : 0 ≤ P := by rw [hPdef]; positivity
    have hR0 : ∀ c, 0 ≤ R c := fun c => by rw [hRdef]; positivity
    have hB' : ∀ m ∈ mRange x, ∀ c : ℕ, 1 ≤ c → (c : ℝ) ≤ Q → ∀ t : ℕ, 1 ≤ t → t ≤ ⌊x⌋₊ →
        |apSum (DeltaQ Q) (t : ℝ) c m| ≤ P + R c * (Nat.gcd c m : ℝ) :=
      fun m _ c hc hcQ t ht htx =>
        apSum_bound A K7 (by positivity) hK7 x Q hx4 hQ1 hQs c m hc hcQ t ht htx
    have hS := sigma1_le_sum x Q (by linarith) hQ0.le hQx P hP0 R hR0 hB'
    set U := ⌊Q⌋₊
    obtain ⟨H, hH⟩ : ∃ H : ℝ, H = ∑ c ∈ Icc 1 U, (c.divisors.card : ℝ) ^ 2 / c := ⟨_, rfl⟩
    have hH0 : 0 ≤ H := by rw [hH]; exact sum_nonneg (fun _ _ => by positivity)
    have hsumR : ∑ c ∈ Icc 1 U, R c * (2 * x * (c.divisors.card : ℝ)) =
        2 * K * x ^ 2 * L / Q * H := by
      rw [hH, mul_sum]; apply sum_congr rfl; intro c hc
      have hc0 : (c : ℝ) ≠ 0 := by
        have : (0 : ℝ) < c := by exact_mod_cast (mem_Icc.mp hc).1
        exact this.ne'
      rw [hRdef]; field_simp
    have hlogU : 𝒜        U ≤ L := by
      rcases 𝒵                  U with h | h
      · rw [h, 𝕊            , 𝕽            ]; exact hL0.le
      · exact 𝒢               (by exact_mod_cast h) ((𝒦            hQ0.le).trans hQx)
    have hHle : H ≤ (2 * L) ^ 4 := by
      rw [hH]
      refine (sum_sq_divisors_div_le U).trans (pow_le_pow_left₀ (Hn_nonneg U) ?_ 4)
      exact (Hn_le U).trans (by linarith)
    have hl3 : 𝒜        (3 * x) ≤ 3 * L := by
      rw [𝔛            (by norm_num) hx0.ne']
      have : 𝒜        3 ≤ 3 - 1 := 𝓉                          (by norm_num)
      linarith
    rw [hsumR] at hS
    have hW0 : 0 ≤ 2 * x * Q * P + 2 * K * x ^ 2 * L / Q * H := by positivity
    have hS2 : Sigma1 x Q ≤ 3 * L * (2 * x * Q * P + 2 * K * x ^ 2 * L / Q * (16 * L ^ 4)) := by
      refine hS.trans ?_
      apply mul_le_mul hl3 _ hW0 (by positivity)
      have : 2 * K * x ^ 2 * L / Q * H ≤ 2 * K * x ^ 2 * L / Q * (16 * L ^ 4) :=
        mul_le_mul_of_nonneg_left (hHle.trans (le_of_eq (by ring))) (by positivity)
      linarith
    have i1 : x * Q * (Q * L ^ 2) * L ≤ T := by
      rw [hT, le_div_iff₀ hQ0]
      have hxL : Q ^ 3 ≤ x * L ^ 3 :=
        hQ3x.trans (le_mul_of_one_le_right hx0.le (one_le_pow₀ hL1))
      calc x * Q * (Q * L ^ 2) * L * Q = (x * L ^ 3) * Q ^ 3 := by ring
        _ ≤ (x * L ^ 3) * (x * L ^ 3) := mul_le_mul_of_nonneg_left hxL (by positivity)
        _ = x ^ 2 * L ^ 6 := by ring
    have i3 : x * Q * (𝒪         x * (Q ^ 3 + L)) * L ≤ T := by
      rw [hT, le_div_iff₀ hQ0]
      calc x * Q * (𝒪         x * (Q ^ 3 + L)) * L * Q =
            (x * 𝒪         x) * (Q ^ 2 * (L * (Q ^ 3 + L))) := by ring
        _ ≤ (x * 𝒪         x) * 𝒪         x := mul_le_mul_of_nonneg_left hE' (by positivity)
        _ = x ^ 2 := by rw [mul_assoc, hsq]; ring
        _ ≤ x ^ 2 * L ^ 6 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL1)
    have i2 : x * Q * (x * (L / 2) ^ (-A)) * L ≤ 2 ^ A * T := by
      have e1 : (L / 2) ^ (-A) = L ^ (-A) * (2 : ℝ) ^ A := by
        rw [𝓱             hL0.le (by norm_num), 𝓗             (by norm_num : (0 : ℝ) ≤ 2)]
        field_simp
      have e2 : Q * L * L ^ (-A) = L ^ (B + 1 + -A) := by
        rw [𝓃             hL0, 𝓃             hL0, 𝓰            ]
      have e3 : L ^ 6 / Q = L ^ ((6 : ℝ) - B) := by
        rw [𝕂             hL0, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, 𝒸                ]
      have hle : L ^ (B + 1 + -A) ≤ L ^ ((6 : ℝ) - B) :=
        𝓣                                hL1 (by rw [hAdef]; linarith)
      calc x * Q * (x * (L / 2) ^ (-A)) * L = 2 ^ A * x ^ 2 * (Q * L * L ^ (-A)) := by
            rw [e1]; ring
        _ = 2 ^ A * x ^ 2 * L ^ (B + 1 + -A) := by rw [e2]
        _ ≤ 2 ^ A * x ^ 2 * L ^ ((6 : ℝ) - B) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = 2 ^ A * T := by rw [hT, ← e3]; ring
    have eW : 3 * L * (2 * x * Q * P + 2 * K * x ^ 2 * L / Q * (16 * L ^ 4)) =
        6 * K * (x * Q * (Q * L ^ 2) * L) + 6 * K * (x * Q * (x * (L / 2) ^ (-A)) * L) +
          6 * (x * Q * (𝒪         x * (Q ^ 3 + L)) * L) + 96 * K * T := by
      rw [hPdef, hT]; ring
    have j1 := mul_le_mul_of_nonneg_left i1 (by positivity : (0 : ℝ) ≤ 6 * K)
    have j2 := mul_le_mul_of_nonneg_left i2 (by positivity : (0 : ℝ) ≤ 6 * K)
    have j3 := mul_le_mul_of_nonneg_left i3 (by norm_num : (0 : ℝ) ≤ 6)
    have hKb : Kb * T = 6 * K * T + 6 * K * (2 ^ A * T) + 6 * T + 96 * K * T := by
      simp only [Kb]; ring
    calc Sigma1 x Q ≤ _ := hS2
      _ = _ := eW
      _ ≤ Kb * T := by rw [hKb]; linarith
      _ ≤ max (bnd / low) Kb * T := mul_le_mul_of_nonneg_right (le_max_right _ _) hT0.le
theorem bound3_2_of_siegelWalfisz (hSW : SiegelWalfisz) : Bound3_2 :=
  bound3_2_of (lemma1_7_of (bound2_4_of hSW))
end LeanLab.HeathBrown1985
end

-- module LeanLab.HeathBrown1985.Theorem1Chain
noncomputable section
namespace LeanLab.HeathBrown1985
open Real Finset Filter
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius
open scoped Classical
def BoundSigma3 : Prop :=
  ∀ B : ℝ, 0 < B → ∃ K : ℝ, ∀ x : ℝ, 2 ≤ x →
    Sigma3 x (𝒜        x ^ B) ^ 2 ≤ K * x ^ 4 * 𝒜        x ^ 13 / 𝒜        x ^ B
def MainTerm4 : Prop :=
  ∀ B : ℝ, 0 < B → ∃ K : ℝ, ∀ x : ℝ, 2 ≤ x →
    ∑ m ∈ mRange x, |∑ n ∈ Icc 1 ⌊x⌋₊, LambdaQ (𝒜        x ^ B) n * Λ (m - n) - x * singular m|
      ≤ K * x ^ 2 * 𝒜        x ^ 4 / 𝒜        x ^ B
def Bound3_9 : Prop :=
  ∀ B : ℝ, 0 < B → ∃ K : ℝ, ∀ x : ℝ, 2 ≤ x →
    Sigma x (𝒜        x ^ B) ≤ K * x ^ 2 * (𝒜        x ^ B) ^ (-(1 : ℝ) / 2) * 𝒜        x ^ 8
theorem sigma_crude (x Q : ℝ) (hx : 1 ≤ x) (hQ : 0 ≤ Q) :
    Sigma x Q ≤ 3 * x * (x * (Q ^ 3 + 𝒜        x) * 𝒜        (3 * x)) := by
  have hx0 : 0 < x := by linarith
  have hl3 : 0 ≤ 𝒜        (3 * x) := 𝒯               (by linarith)
  have hL : 0 ≤ 𝒜        x := 𝒯               hx
  have hper : ∀ m ∈ mRange x, |∑ n ∈ Icc 1 ⌊x⌋₊, DeltaQ Q n * Λ (m - n)| ≤
      x * (Q ^ 3 + 𝒜        x) * 𝒜        (3 * x) := by
    intro m hm
    simp only [mRange, mem_filter, mem_Icc] at hm
    have hmR : (m : ℝ) ≤ 3 * x :=
      le_trans (by exact_mod_cast hm.1.2) (𝒦            (by linarith))
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hpt : ∀ n ∈ Icc 1 ⌊x⌋₊, |DeltaQ Q n * Λ (m - n)| ≤
        (Q ^ 3 + 𝒜        x) * 𝒜        (3 * x) := by
      intro n hn
      have hn1 := (mem_Icc.mp hn).1
      have hnR : (n : ℝ) ≤ x := le_trans (by exact_mod_cast (mem_Icc.mp hn).2) (𝒦            hx0.le)
      rw [abs_mul, abs_of_nonneg 𝒬                                    ]
      have h1 : |DeltaQ Q n| ≤ Q ^ 3 + 𝒜        x :=
        (abs_DeltaQ_le_cube_log Q hQ n).trans
          (by gcongr)
      have h2 : Λ (m - n) ≤ 𝒜        (3 * x) := vonMangoldt_le_log_of_le _ _ (by linarith)
        (le_trans (by exact_mod_cast 𝓾          m n) hmR)
      exact mul_le_mul h1 h2 𝒬                                     (by positivity)
    refine (sum_le_sum hpt).trans ?_
    rw [sum_const, nsmul_eq_mul, 𝓁           , 𝔀                 , ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (𝒦            hx0.le)
      (by positivity)) hl3
  unfold Sigma
  refine (sum_le_sum hper).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (card_mRange_le x hx0.le) (by positivity)
theorem bound3_9_of (h1 : Bound3_2) (h2 : BoundSigma2) (h3 : BoundSigma3) : Bound3_9 := by
  intro B hB
  obtain ⟨K1, hK1⟩ := h1 B hB
  obtain ⟨K2, hK2⟩ := h2 B hB
  obtain ⟨K3, hK3⟩ := h3 B hB
  set l2 := 𝒜        2
  have hl2 : 0 < l2 := 𝒴            one_lt_two
  set S0 := (l2 ^ B) ^ (-(1 : ℝ) / 2)
  have hS0 : 0 < S0 := 𝒲                    (𝒲                    hl2 _) _
  set c := 𝒪         (|K3| / l2 ^ 3)
  set Km := |K1| * S0 / l2 ^ 2 + |K2| + c
  refine ⟨max Km (18 / l2 ^ 8), fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  set L := 𝒜        x
  have hL2 : l2 ≤ L := 𝒢               (by norm_num) hx
  have hL0 : 0 < L := by linarith
  set Q := L ^ B
  have hQ0 : 0 < Q := 𝒲                    hL0 _
  set s := Q ^ (-(1 : ℝ) / 2)
  have hs0 : 0 < s := 𝒲                    hQ0 _
  set P := x ^ 2 * s * L ^ 8
  have hP0 : 0 < P := by positivity
  have eR : max Km (18 / l2 ^ 8) * x ^ 2 * s * L ^ 8 = max Km (18 / l2 ^ 8) * P := by ring
  rw [eR]
  have hSig0 : 0 ≤ Sigma x Q := sum_nonneg (fun _ _ => abs_nonneg _)
  rcases lt_or_ge Q 1 with hQ1 | hQ1
  · 
    have hL1 : L < 1 := by
      by_contra h
      exact absurd (𝔎                (not_lt.mp h) hB.le) (not_le.mpr hQ1)
    have hs1 : 1 ≤ s := by
      have := 𝒻                           hQ0 hQ1.le (by norm_num : -(1 : ℝ) / 2 ≤ 0)
      rwa [Ę            ] at this
    have hcr := sigma_crude x Q (by linarith) hQ0.le
    have hl3 : 𝒜        (3 * x) ≤ 3 := by
      rw [𝔛            (by norm_num) hx0.ne']
      have : 𝒜        3 ≤ 3 - 1 := 𝓉                          (by norm_num)
      linarith
    have hQ3 : Q ^ 3 ≤ 1 := pow_le_one₀ hQ0.le hQ1.le
    have hl30 : 0 ≤ 𝒜        (3 * x) := 𝒯               (by linarith)
    have hsm : Sigma x Q ≤ 18 * x ^ 2 := by
      refine hcr.trans ?_
      have : (Q ^ 3 + L) * 𝒜        (3 * x) ≤ 2 * 3 :=
        mul_le_mul (by linarith) hl3 hl30 (by norm_num)
      nlinarith
    have hL8 : l2 ^ 8 ≤ L ^ 8 := pow_le_pow_left₀ hl2.le hL2 8
    have hP : 18 * x ^ 2 ≤ 18 / l2 ^ 8 * P := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have : x ^ 2 * l2 ^ 8 ≤ x ^ 2 * s * L ^ 8 := by
        calc x ^ 2 * l2 ^ 8 = x ^ 2 * 1 * l2 ^ 8 := by ring
          _ ≤ x ^ 2 * s * L ^ 8 := by gcongr
      simp only [P]; linarith
    exact hsm.trans (hP.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hP0.le))
  · have hsplit := Sigma_le_sum x Q (by linarith) hQ1
    have hQinv : Q⁻¹ = s * s := by
      rw [← 𝓃             hQ0, show -(1 : ℝ) / 2 + -(1 : ℝ) / 2 = -1 by norm_num,
        Ĕ                ]
    have hsS : s ≤ S0 :=
      𝒻                           (𝒲                    hl2 _)
        (𝒹                 hl2.le hL2 hB.le) (by norm_num)
    have hS1 : Sigma1 x Q ≤ |K1| * S0 / l2 ^ 2 * P := by
      have a := hK1 x hx
      have a0 : 0 ≤ x ^ 2 * L ^ 6 / Q := by positivity
      have b : x ^ 2 * L ^ 6 / Q ≤ S0 / l2 ^ 2 * P := by
        rw [div_eq_mul_inv, hQinv, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        have hL6 : L ^ 6 * l2 ^ 2 ≤ L ^ 8 := by
          have : l2 ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hl2.le hL2 2
          calc L ^ 6 * l2 ^ 2 ≤ L ^ 6 * L ^ 2 := mul_le_mul_of_nonneg_left this (by positivity)
            _ = L ^ 8 := by ring
        have := mul_le_mul hL6 hsS hs0.le (by positivity)
        have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ x ^ 2 * s)
        calc x ^ 2 * L ^ 6 * (s * s) * l2 ^ 2 = x ^ 2 * s * (L ^ 6 * l2 ^ 2 * s) := by ring
          _ ≤ x ^ 2 * s * (L ^ 8 * S0) := this
          _ = S0 * P := by simp only [P]; ring
      calc Sigma1 x Q ≤ K1 * x ^ 2 * L ^ 6 / Q := a
        _ = K1 * (x ^ 2 * L ^ 6 / Q) := by ring
        _ ≤ |K1| * (x ^ 2 * L ^ 6 / Q) := mul_le_mul_of_nonneg_right (le_abs_self _) a0
        _ ≤ |K1| * (S0 / l2 ^ 2 * P) := mul_le_mul_of_nonneg_left b (abs_nonneg _)
        _ = _ := by ring
    have hS2 : Sigma2 x Q ≤ |K2| * P := by
      have a := hK2 x hx
      calc Sigma2 x Q ≤ K2 * x ^ 2 * s * L ^ 8 := a
        _ = K2 * P := by simp only [P]; ring
        _ ≤ |K2| * P := mul_le_mul_of_nonneg_right (le_abs_self _) hP0.le
    have hS3 : Sigma3 x Q ≤ c * P := by
      have a := hK3 x hx
      have h30 : 0 ≤ Sigma3 x Q := sum_nonneg (fun _ _ => abs_nonneg _)
      have hc2 : c ^ 2 = |K3| / l2 ^ 3 := 𝔄            (by positivity)
      have hsq : Sigma3 x Q ^ 2 ≤ (c * P) ^ 2 := by
        refine a.trans ?_
        have hL13 : L ^ 13 * l2 ^ 3 ≤ L ^ 16 := by
          have : l2 ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ hl2.le hL2 3
          calc L ^ 13 * l2 ^ 3 ≤ L ^ 13 * L ^ 3 := mul_le_mul_of_nonneg_left this (by positivity)
            _ = L ^ 16 := by ring
        rw [mul_pow, hc2, div_eq_mul_inv _ Q, hQinv]
        have e : (|K3| / l2 ^ 3) * P ^ 2 = |K3| * (x ^ 4 * L ^ 16 * (s * s)) / l2 ^ 3 := by
          simp only [P]; ring
        rw [e, le_div_iff₀ (by positivity)]
        have hss : 0 ≤ x ^ 4 * (s * s) := by positivity
        have := mul_le_mul_of_nonneg_left hL13 hss
        calc K3 * x ^ 4 * L ^ 13 * (s * s) * l2 ^ 3 = K3 * (x ^ 4 * (s * s) * (L ^ 13 * l2 ^ 3)) := by
              ring
          _ ≤ |K3| * (x ^ 4 * (s * s) * (L ^ 13 * l2 ^ 3)) :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
          _ ≤ |K3| * (x ^ 4 * (s * s) * L ^ 16) := mul_le_mul_of_nonneg_left this (abs_nonneg _)
          _ = _ := by ring
      have hcP : 0 ≤ c * P := mul_nonneg (𝔘                _) hP0.le
      nlinarith
    calc Sigma x Q ≤ Sigma1 x Q + Sigma2 x Q + Sigma3 x Q := hsplit
      _ ≤ |K1| * S0 / l2 ^ 2 * P + |K2| * P + c * P := by linarith
      _ = Km * P := by simp only [Km]; ring
      _ ≤ max Km (18 / l2 ^ 8) * P := mul_le_mul_of_nonneg_right (le_max_left _ _) hP0.le
theorem log_rpow_le_sqrt (a : ℝ) (ha : 0 ≤ a) : ∃ K : ℝ, ∀ x : ℝ, 2 ≤ x →
    𝒜        x ^ a ≤ K * 𝒪         x := by
  have ev := (isLittleO_log_rpow_rpow_atTop a (by norm_num : (0 : ℝ) < 1 / 2)).bound
    (by norm_num : (0 : ℝ) < 1)
  obtain ⟨X0, hX0⟩ := eventually_atTop.mp ev
  set X := max X0 2
  have hX2 : (2 : ℝ) ≤ X := le_max_right _ _
  refine ⟨1 + 𝒜        X ^ a, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hL0 : 0 ≤ 𝒜        x := 𝒯               (by linarith)
  have hsx : 1 ≤ 𝒪         x := by
    rw [show (1 : ℝ) = 𝒪         1 by simp]; exact 𝓢                 (by linarith)
  have hLX0 : 0 ≤ 𝒜        X ^ a := 𝒶                (𝒯               (by linarith)) _
  rcases le_or_gt x X with h | h
  · have : 𝒜        x ^ a ≤ 𝒜        X ^ a :=
      𝒹                 hL0 (𝒢               hx0 h) ha
    nlinarith
  · have hb := hX0 x (le_trans (le_max_left _ _) h.le)
    rw [𝓍               , 𝓍               , abs_of_nonneg (𝒶                hL0 _),
      abs_of_nonneg (𝒶                hx0.le _), one_mul, ← 𝓲                ] at hb
    nlinarith
theorem rpow_le_of_ge {l L : ℝ} (hl : 0 < l) (hlL : l ≤ L) {a b : ℝ} (hab : a ≤ b) :
    L ^ a ≤ l ^ (a - b) * L ^ b := by
  have hL : 0 < L := lt_of_lt_of_le hl hlL
  have e : L ^ a = L ^ (a - b) * L ^ b := by rw [← 𝓃             hL]; ring_nf
  rw [e]
  exact mul_le_mul_of_nonneg_right
    (𝒻                           hl hlL (by linarith)) (𝒶                hL.le _)
theorem theorem1_range_eq (x : ℝ) (hx : 0 ≤ x) :
    (range (⌊3 * x⌋₊ + 1)).filter (fun m : ℕ => 2 * x < (m : ℝ)) = mRange x := by
  ext m
  simp only [mRange, mem_filter, mem_range, mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩
    have : 0 < m := by
      have : (0 : ℝ) < m := by linarith
      exact_mod_cast this
    exact ⟨⟨by omega, by omega⟩, h2⟩
  · rintro ⟨⟨_, h1⟩, h2⟩
    exact ⟨by omega, h2⟩
theorem abs_N2_sub_le (x Q : ℝ) (m : ℕ) :
    |N2 x m - x * singular m| ≤
      |∑ n ∈ Icc 1 ⌊x⌋₊, LambdaQ Q n * Λ (m - n) - x * singular m| +
      |∑ n ∈ Icc 1 ⌊x⌋₊, DeltaQ Q n * Λ (m - n)| +
      |∑ n ∈ Icc 1 ⌊x⌋₊, Λ n * Λ (m - n) - N2 x m| := by
  have e : ∑ n ∈ Icc 1 ⌊x⌋₊, Λ n * Λ (m - n) =
      ∑ n ∈ Icc 1 ⌊x⌋₊, LambdaQ Q n * Λ (m - n) - ∑ n ∈ Icc 1 ⌊x⌋₊, DeltaQ Q n * Λ (m - n) := by
    rw [← sum_sub_distrib]; apply sum_congr rfl; intro n _; unfold DeltaQ; ring
  set A := ∑ n ∈ Icc 1 ⌊x⌋₊, LambdaQ Q n * Λ (m - n)
  set D := ∑ n ∈ Icc 1 ⌊x⌋₊, DeltaQ Q n * Λ (m - n)
  set E := ∑ n ∈ Icc 1 ⌊x⌋₊, Λ n * Λ (m - n)
  have : N2 x m - x * singular m = (A - x * singular m) - D - (E - N2 x m) := by rw [e]; ring
  rw [this]
  calc |A - x * singular m - D - (E - N2 x m)| ≤ |A - x * singular m - D| + |E - N2 x m| :=
        abs_sub _ _
    _ ≤ |A - x * singular m| + |D| + |E - N2 x m| := by
        have := abs_sub (A - x * singular m) D
        linarith
theorem theorem1_of_bound3_9 (h9 : Bound3_9) (h4 : MainTerm4) : Theorem1 := by
  intro C hC
  set B := 2 * C + 16 with hBdef
  have hB : 0 < B := by positivity
  obtain ⟨K4, hK4⟩ := h4 B hB
  obtain ⟨K9, hK9⟩ := h9 B hB
  obtain ⟨KP, hKP⟩ := log_rpow_le_sqrt (3 + C) (by linarith)
  set l2 := 𝒜        2
  have hl2 : 0 < l2 := 𝒴            one_lt_two
  refine ⟨|K4| * l2 ^ ((4 - B) - -C) + |K9| + 1296 * KP, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  set L := 𝒜        x
  have hL2 : l2 ≤ L := 𝒢               (by norm_num) hx
  have hL0 : 0 < L := by linarith
  set T := x ^ 2 * L ^ (-C)
  have hT0 : 0 < T := by positivity
  rw [theorem1_range_eq x hx0.le]
  have hsum := sum_le_sum (fun m (_ : m ∈ mRange x) => abs_N2_sub_le x (L ^ B) m)
  rw [sum_add_distrib, sum_add_distrib] at hsum
  have hM : ∑ m ∈ mRange x, |∑ n ∈ Icc 1 ⌊x⌋₊, LambdaQ (L ^ B) n * Λ (m - n) - x * singular m|
      ≤ |K4| * l2 ^ ((4 - B) - -C) * T := by
    refine (hK4 x hx).trans ?_
    have e : L ^ 4 / L ^ B = L ^ (4 - B) := by
      rw [𝕂             hL0, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, 𝒸                ]
    have h := rpow_le_of_ge hl2 hL2 (show 4 - B ≤ -C by rw [hBdef]; linarith)
    have hp : 0 ≤ x ^ 2 * L ^ (4 - B) := by positivity
    calc K4 * x ^ 2 * L ^ 4 / L ^ B = K4 * (x ^ 2 * L ^ (4 - B)) := by rw [← e]; ring
      _ ≤ |K4| * (x ^ 2 * L ^ (4 - B)) := mul_le_mul_of_nonneg_right (le_abs_self _) hp
      _ ≤ |K4| * (x ^ 2 * (l2 ^ ((4 - B) - -C) * L ^ (-C))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by positivity)) (abs_nonneg _)
      _ = _ := by simp only [T]; ring
  have hS : Sigma x (L ^ B) ≤ |K9| * T := by
    refine (hK9 x hx).trans ?_
    have e : (L ^ B) ^ (-(1 : ℝ) / 2) * L ^ 8 = L ^ (-C) := by
      rw [← 𝓀             hL0.le, ← 𝒸                 L 8, ← 𝓃             hL0]
      congr 1; rw [hBdef]; push_cast; ring
    have hp : 0 ≤ x ^ 2 * L ^ (-C) := by positivity
    calc K9 * x ^ 2 * (L ^ B) ^ (-(1 : ℝ) / 2) * L ^ 8
        = K9 * (x ^ 2 * ((L ^ B) ^ (-(1 : ℝ) / 2) * L ^ 8)) := by ring
      _ = K9 * T := by rw [e]
      _ ≤ |K9| * T := mul_le_mul_of_nonneg_right (le_abs_self _) hT0.le
  have hP : ∑ m ∈ mRange x, |∑ n ∈ Icc 1 ⌊x⌋₊, Λ n * Λ (m - n) - N2 x m| ≤ 1296 * KP * T := by
    refine (sum_ppErr_le x hx).trans ?_
    have e : L ^ 3 = L ^ (3 + C) * L ^ (-C) := by
      rw [← 𝓃             hL0, ← 𝒸                 L 3]
      congr 1; push_cast; ring
    have hsq : 𝒪         x * 𝒪         x = x := 𝓬                  hx0.le
    have h := hKP x hx
    have hp : 0 ≤ x * 𝒪         x * L ^ (-C) := by positivity
    calc 1296 * x * 𝒪         x * L ^ 3 = 1296 * (x * 𝒪         x * L ^ (-C)) * L ^ (3 + C) := by
          rw [e]; ring
      _ ≤ 1296 * (x * 𝒪         x * L ^ (-C)) * (KP * 𝒪         x) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = 1296 * KP * (x ^ 2 * L ^ (-C)) := by
          rw [show x ^ 2 = 𝒪         x * 𝒪         x * x by rw [hsq]; ring]; ring
  have hSig : ∑ m ∈ mRange x, |∑ n ∈ Icc 1 ⌊x⌋₊, DeltaQ (L ^ B) n * Λ (m - n)| =
      Sigma x (L ^ B) := rfl
  rw [hSig] at hsum
  calc _ ≤ _ := hsum
    _ ≤ |K4| * l2 ^ ((4 - B) - -C) * T + |K9| * T + 1296 * KP * T := by linarith
    _ = _ := by simp only [T]; ring
theorem theorem1_of (h3 : BoundSigma3) (h4 : MainTerm4) (hSW : SiegelWalfisz) : Theorem1 :=
  theorem1_of_bound3_9
    (bound3_9_of (bound3_2_of_siegelWalfisz hSW) (boundSigma2_of_siegelWalfisz hSW) h3) h4
theorem theorem1_of_cited (h3 : BoundSigma3) (h4 : MainTerm4) (hSW : SiegelWalfisz) :
    Theorem1 :=
  theorem1_of h3 h4 hSW
end LeanLab.HeathBrown1985
end

-- module LeanLab.HeathBrown1985.DivisorEps
noncomputable section
namespace LeanLab.HeathBrown1985
open Finset Filter Topology
open scoped ArithmeticFunction.Moebius
theorem abs_dr_le (U r : ℕ) : |dr U r| ≤ (r.divisors.card : ℝ) := by
  unfold dr
  calc |∑ c ∈ r.divisors.filter (· ≤ U), (μ c : ℝ)|
      ≤ ∑ c ∈ r.divisors.filter (· ≤ U), |(μ c : ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ c ∈ r.divisors.filter (· ≤ U), (1 : ℝ) := by
        apply sum_le_sum
        intro c _
        have h := 𝒳                                     (n := c)
        rw [← Int.cast_abs]
        exact_mod_cast h
    _ = ((r.divisors.filter (· ≤ U)).card : ℝ) := by simp
    _ ≤ (r.divisors.card : ℝ) := by exact_mod_cast card_filter_le _ _
theorem exists_pow_le_two_pow (k : ℕ) : ∃ M : ℝ, 1 ≤ M ∧ ∀ a : ℕ, ((a : ℝ) + 1) ^ k ≤ M * 2 ^ a := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt k (r := 2) one_lt_two
  have ht' : Tendsto (fun a : ℕ => ((a + 1 : ℕ) : ℝ) ^ k / 2 ^ (a + 1)) atTop (𝓝 0) :=
    ht.comp (tendsto_add_atTop_nat 1)
  obtain ⟨S, hS⟩ := ht'.bddAbove_range
  refine ⟨max 1 (2 * S), le_max_left _ _, fun a => ?_⟩
  have h1 : ((a + 1 : ℕ) : ℝ) ^ k / 2 ^ (a + 1) ≤ S := hS ⟨a, rfl⟩
  have h2 : (0 : ℝ) < 2 ^ (a + 1) := by positivity
  rw [div_le_iff₀ h2] at h1
  push_cast at h1
  have h3 : (0 : ℝ) < 2 ^ a := by positivity
  calc ((a : ℝ) + 1) ^ k ≤ S * 2 ^ (a + 1) := h1
    _ = (2 * S) * 2 ^ a := by ring
    _ ≤ max 1 (2 * S) * 2 ^ a := by gcongr; exact le_max_right _ _
theorem prime_pow_factor_le (k : ℕ) (M : ℝ) (hM1 : 1 ≤ M)
    (hM : ∀ a : ℕ, ((a : ℝ) + 1) ^ k ≤ M * 2 ^ a) (p a : ℕ) (hp : 2 ≤ p) :
    ((a : ℝ) + 1) ^ k ≤ (if p < 2 ^ k then M else 1) * (p : ℝ) ^ a := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  split_ifs with h
  · calc ((a : ℝ) + 1) ^ k ≤ M * 2 ^ a := hM a
      _ ≤ M * (p : ℝ) ^ a := by gcongr
  · push Not at h
    have ha : (a : ℝ) + 1 ≤ 2 ^ a := by
      have := Nat.lt_two_pow_self (n := a)
      exact_mod_cast this
    have hpk : ((2 : ℝ) ^ k) ≤ p := by exact_mod_cast h
    calc ((a : ℝ) + 1) ^ k ≤ ((2 : ℝ) ^ a) ^ k := by gcongr
      _ = ((2 : ℝ) ^ k) ^ a := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (p : ℝ) ^ a := by gcongr
      _ = 1 * (p : ℝ) ^ a := by ring
theorem card_divisors_pow_le (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ^ k ≤ C * n := by
  obtain ⟨M, hM1, hM⟩ := exists_pow_le_two_pow k
  refine ⟨M ^ (2 ^ k), one_le_pow₀ hM1, fun n hn => ?_⟩
  have hn0 : n ≠ 0 := by omega
  rw [Nat.card_divisors hn0]
  push_cast
  rw [← prod_pow]
  have hg : ∀ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) ^ k ≤
      (if p < 2 ^ k then M else 1) * (p : ℝ) ^ n.factorization p := by
    intro p hp
    exact prime_pow_factor_le k M hM1 hM p _ (𝒥                             hp).two_le
  calc ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) ^ k
      ≤ ∏ p ∈ n.primeFactors, ((if p < 2 ^ k then M else 1) * (p : ℝ) ^ n.factorization p) :=
        prod_le_prod (fun p _ => by positivity) hg
    _ = (∏ p ∈ n.primeFactors, (if p < 2 ^ k then M else 1)) *
          ∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p := prod_mul_distrib
    _ ≤ M ^ (2 ^ k) * n := by
        have hn' : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p := by
          conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn0]
          push_cast; rfl
        rw [← hn']
        gcongr
        rw [← prod_filter, prod_const]
        apply pow_le_pow_right₀ hM1
        calc (n.primeFactors.filter (· < 2 ^ k)).card ≤ (range (2 ^ k)).card := by
              apply card_le_card
              intro p hp
              simp only [mem_filter] at hp
              simpa using hp.2
          _ = 2 ^ k := card_range _
theorem card_divisors_le_rpow (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ((k : ℝ)⁻¹) := by
  obtain ⟨C, hC1, hC⟩ := card_divisors_pow_le k
  refine ⟨C ^ ((k : ℝ)⁻¹), by positivity, fun n hn => ?_⟩
  have hk0 : k ≠ 0 := by omega
  have hd0 : (0 : ℝ) ≤ n.divisors.card := by positivity
  calc (n.divisors.card : ℝ) = ((n.divisors.card : ℝ) ^ k) ^ ((k : ℝ)⁻¹) :=
        (Ė                         hd0 hk0).symm
    _ ≤ (C * n) ^ ((k : ℝ)⁻¹) := 𝒹                 (by positivity) (hC n hn) (by positivity)
    _ = C ^ ((k : ℝ)⁻¹) * (n : ℝ) ^ ((k : ℝ)⁻¹) :=
        𝕃             (by linarith) (by positivity)
theorem rpow_le_div_log_two (L e : ℝ) (hL : 𝒜        2 ≤ L) (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    L ^ e ≤ L / 𝒜        2 := by
  have hl2 : 0 < 𝒜        2 := 𝒴            one_lt_two
  have hl2' : 𝒜        2 < 1 := by
    have := ĝ                 ; linarith
  have hL0 : 0 < L := lt_of_lt_of_le hl2 hL
  have hdiv : L ≤ L / 𝒜        2 := by
    rw [le_div_iff₀ hl2]; nlinarith
  rcases le_or_gt L 1 with h | h
  · calc L ^ e ≤ 1 := 𝕧                hL0.le h he0
      _ ≤ L / 𝒜        2 := by rw [le_div_iff₀ hl2]; linarith
  · calc L ^ e ≤ L ^ (1 : ℝ) := 𝓣                                h.le he1
      _ = L := 𝓰             L
      _ ≤ L / 𝒜        2 := hdiv
theorem card_divisors_le_log (B : ℝ) (hB : 0 < B) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 2 ≤ x → ∀ r : ℕ, 1 ≤ r →
      (r : ℝ) ≤ 3 * (𝒜        x ^ B) ^ 2 → (r.divisors.card : ℝ) ≤ K * 𝒜        x := by
  set k : ℕ := ⌈2 * B⌉₊ + 1 with hk
  have hk1 : 1 ≤ k := by omega
  obtain ⟨C, hC, hCd⟩ := card_divisors_le_rpow k hk1
  have hl2 : 0 < 𝒜        2 := 𝒴            one_lt_two
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
  refine ⟨C * 3 ^ ((k : ℝ)⁻¹) / 𝒜        2, by positivity, fun x hx r hr hrx => ?_⟩
  have hL : 𝒜        2 ≤ 𝒜        x := 𝒢               (by norm_num) hx
  have hL0 : 0 < 𝒜        x := lt_of_lt_of_le hl2 hL
  have hQ : (𝒜        x ^ B) ^ 2 = 𝒜        x ^ (2 * B) := by
    rw [← 𝒸                , ← 𝓀             hL0.le]; push_cast; ring_nf
  have he0 : 0 ≤ 2 * B / k := by positivity
  have he1 : 2 * B / k ≤ 1 := by
    rw [div_le_one hkpos]
    have := 𝕛           (2 * B)
    have : ((⌈2 * B⌉₊ : ℕ) : ℝ) + 1 = (k : ℝ) := by rw [hk]; push_cast; ring
    linarith
  have h1 := hCd r hr
  have h2 : (r : ℝ) ^ ((k : ℝ)⁻¹) ≤ (3 * 𝒜        x ^ (2 * B)) ^ ((k : ℝ)⁻¹) := by
    rw [← hQ]; exact 𝒹                 (by positivity) hrx (by positivity)
  have h3 : (3 * 𝒜        x ^ (2 * B)) ^ ((k : ℝ)⁻¹) =
      3 ^ ((k : ℝ)⁻¹) * 𝒜        x ^ (2 * B / k) := by
    rw [𝕃             (by norm_num) (by positivity), ← 𝓀             hL0.le]
    rfl
  have h4 := rpow_le_div_log_two (𝒜        x) (2 * B / k) hL he0 he1
  calc (r.divisors.card : ℝ) ≤ C * (r : ℝ) ^ ((k : ℝ)⁻¹) := h1
    _ ≤ C * (3 ^ ((k : ℝ)⁻¹) * 𝒜        x ^ (2 * B / k)) := by rw [← h3]; gcongr
    _ ≤ C * (3 ^ ((k : ℝ)⁻¹) * (𝒜        x / 𝒜        2)) := by gcongr
    _ = C * 3 ^ ((k : ℝ)⁻¹) / 𝒜        2 * 𝒜        x := by ring
end LeanLab.HeathBrown1985
end

-- module LeanLab.HeathBrown1985.Sigma3
noncomputable section
namespace LeanLab.HeathBrown1985
open Real Finset
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius
open scoped Classical
theorem log_natCast_le_of_le (k : ℕ) (y : ℝ) (hy : 1 ≤ y) (hk : (k : ℝ) ≤ y) :
    𝒜        k ≤ 𝒜        y := by
  rcases 𝒵                  k with h | h
  · subst h; simp only [𝕊            , 𝕽            ]; exact 𝒯               hy
  · exact 𝒢               (by exact_mod_cast h) hk
theorem sigma3_crude (x Q : ℝ) (hx : 1 ≤ x) (hQ : 0 ≤ Q) :
    Sigma3 x Q ≤
      3 * x * ((3 * x) ^ 2 * (3 * x * 𝒜        (3 * x) * (Q ^ 3 + 𝒜        (3 * x)))) := by
  have hx0 : 0 < x := by linarith
  have h3x : 1 ≤ 3 * x := by linarith
  have hl3 : 0 ≤ 𝒜        (3 * x) := 𝒯               h3x
  set N := ⌊3 * x⌋₊ with hN
  have hNR : (N : ℝ) ≤ 3 * x := 𝒦            (by linarith)
  set T := 3 * x * 𝒜        (3 * x) * (Q ^ 3 + 𝒜        (3 * x)) with hT
  have hT0 : 0 ≤ T := by positivity
  have hper : ∀ m ∈ mRange x, |S3 ⌊Q⌋₊ ⌊x / Q ^ 2⌋₊ N (fm x Q m)| ≤ (3 * x) ^ 2 * T := by
    intro m hm
    simp only [mRange, mem_filter, mem_Icc] at hm
    have hmR : (m : ℝ) ≤ 3 * x := le_trans (by exact_mod_cast hm.1.2) hNR
    unfold S3
    have hpt : ∀ r ∈ Icc 1 N, ∀ n ∈ Icc 1 N,
        |(if ⌊Q⌋₊ < r ∧ ⌊x / Q ^ 2⌋₊ < n ∧ r * n ≤ N then
          dr ⌊Q⌋₊ r * Λ n * fm x Q m (r * n) else 0)| ≤ T := by
      intro r hr n hn
      have hrR : (r : ℝ) ≤ 3 * x := le_trans (by exact_mod_cast (mem_Icc.mp hr).2) hNR
      have hnR : (n : ℝ) ≤ 3 * x := le_trans (by exact_mod_cast (mem_Icc.mp hn).2) hNR
      split_ifs
      · rw [abs_mul, abs_mul, abs_of_nonneg 𝒬                                    ]
        have h1 : |dr ⌊Q⌋₊ r| ≤ 3 * x := (abs_dr_le _ r).trans
          (le_trans (by exact_mod_cast 𝔗                         r) hrR)
        have h2 : Λ n ≤ 𝒜        (3 * x) := vonMangoldt_le_log_of_le n _ h3x hnR
        have h3 : |fm x Q m (r * n)| ≤ Q ^ 3 + 𝒜        (3 * x) := by
          unfold fm
          split_ifs
          · refine (abs_DeltaQ_le_cube_log Q hQ _).trans ?_
            exact add_le_add le_rfl (log_natCast_le_of_le _ _ h3x
              (le_trans (by exact_mod_cast 𝓾          m (r * n)) hmR))
          · simp only [abs_zero]; positivity
        rw [hT]
        have := mul_le_mul h1 h2 𝒬                                     (by positivity)
        exact mul_le_mul this h3 (abs_nonneg _) (by positivity)
      · simp only [abs_zero]; exact hT0
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hin : ∀ r ∈ Icc 1 N, |∑ n ∈ Icc 1 N,
        (if ⌊Q⌋₊ < r ∧ ⌊x / Q ^ 2⌋₊ < n ∧ r * n ≤ N then
          dr ⌊Q⌋₊ r * Λ n * fm x Q m (r * n) else 0)| ≤ 3 * x * T := by
      intro r hr
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine (sum_le_sum (hpt r hr)).trans ?_
      rw [sum_const, nsmul_eq_mul, 𝓁           , 𝔀                 ]
      exact mul_le_mul_of_nonneg_right hNR hT0
    refine (sum_le_sum hin).trans ?_
    rw [sum_const, nsmul_eq_mul, 𝓁           , 𝔀                 ]
    calc (N : ℝ) * (3 * x * T) ≤ 3 * x * (3 * x * T) :=
          mul_le_mul_of_nonneg_right hNR (by positivity)
      _ = (3 * x) ^ 2 * T := by ring
  unfold Sigma3
  refine (sum_le_sum hper).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (card_mRange_le x hx0.le) (by positivity)
theorem S3_term_support (x Q : ℝ) (hx : 0 < x) (hQ : 0 < Q) (r n : ℕ)
    (hn : ⌊x / Q ^ 2⌋₊ < n) (hrn : r * n ≤ ⌊3 * x⌋₊) : (r : ℝ) < 3 * Q ^ 2 := by
  have hn' : x / Q ^ 2 < n := Nat.lt_of_floor_lt hn
  have hrn' : (r : ℝ) * n ≤ 3 * x :=
    le_trans (by exact_mod_cast hrn) (𝒦            (by linarith))
  have hQ2 : 0 < Q ^ 2 := by positivity
  have hxn : x < n * Q ^ 2 := by rwa [div_lt_iff₀ hQ2] at hn'
  have hnpos : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn'
  by_contra h
  push Not at h
  have : 3 * x < (r : ℝ) * n := by nlinarith
  linarith
theorem boundSigma3_of_eventually
    (h : ∀ B : ℝ, 0 < B → ∃ K X0 : ℝ, ∀ x : ℝ, X0 ≤ x →
      Sigma3 x (𝒜        x ^ B) ^ 2 ≤ K * x ^ 4 * 𝒜        x ^ 13 / 𝒜        x ^ B) :
    BoundSigma3 := by
  intro B hB
  obtain ⟨K, X0, hK⟩ := h B hB
  set X1 := max X0 2
  have hX1 : 2 ≤ X1 := le_max_right _ _
  set l2 := 𝒜        2
  have hl2 : 0 < l2 := 𝒴            one_lt_two
  set E := 𝒜        X1 ^ B
  have hlX1 : l2 ≤ 𝒜        X1 := 𝒢               (by norm_num) hX1
  have hE : 0 < E := 𝒲                    (by linarith) _
  set D := 3 * X1 * ((3 * X1) ^ 2 * (3 * X1 * 𝒜        (3 * X1) *
      (E ^ 3 + 𝒜        (3 * X1))))
  have hl3X1 : 0 ≤ 𝒜        (3 * X1) := 𝒯               (by linarith)
  have hD : 0 ≤ D := by positivity
  refine ⟨max |K| (D ^ 2 * E / (16 * l2 ^ 13)), fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  set L := 𝒜        x
  have hL2 : l2 ≤ L := 𝒢               (by norm_num) hx
  have hL0 : 0 < L := by linarith
  have hLB : 0 < L ^ B := 𝒲                    hL0 _
  have eR : max |K| (D ^ 2 * E / (16 * l2 ^ 13)) * x ^ 4 * L ^ 13 / L ^ B =
      max |K| (D ^ 2 * E / (16 * l2 ^ 13)) * (x ^ 4 * L ^ 13 / L ^ B) := by ring
  rw [eR]
  have hF : 0 ≤ x ^ 4 * L ^ 13 / L ^ B := by positivity
  rcases le_or_gt X1 x with hxX | hxX
  · have h1 := hK x (le_trans (le_max_left _ _) hxX)
    have eK : K * x ^ 4 * L ^ 13 / L ^ B = K * (x ^ 4 * L ^ 13 / L ^ B) := by ring
    rw [eK] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ hF)
    exact (le_abs_self K).trans (le_max_left _ _)
  · 
    have hLX : L ≤ 𝒜        X1 := 𝒢               hx0 hxX.le
    have hQE : L ^ B ≤ E := 𝒹                 hL0.le hLX hB.le
    have hl3 : 𝒜        (3 * x) ≤ 𝒜        (3 * X1) := 𝒢               (by linarith) (by linarith)
    have hl30 : 0 ≤ 𝒜        (3 * x) := 𝒯               (by linarith)
    have hcr := sigma3_crude x (L ^ B) (by linarith) hLB.le
    have hSD : Sigma3 x (L ^ B) ≤ D := by
      refine hcr.trans ?_
      have hA : (L ^ B) ^ 3 + 𝒜        (3 * x) ≤ E ^ 3 + 𝒜        (3 * X1) := by
        gcongr
      have hB3 : 3 * x * 𝒜        (3 * x) ≤ 3 * X1 * 𝒜        (3 * X1) := by
        gcongr
      have hC := mul_le_mul hB3 hA (by positivity) (by positivity)
      have hC2 : (3 * x) ^ 2 ≤ (3 * X1) ^ 2 := by gcongr
      have hC3 := mul_le_mul hC2 hC (by positivity) (by positivity)
      exact mul_le_mul (by linarith) hC3 (by positivity) (by positivity)
    have hS0 : 0 ≤ Sigma3 x (L ^ B) := sum_nonneg (fun _ _ => abs_nonneg _)
    have hsq : Sigma3 x (L ^ B) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ hS0 hSD 2
    refine hsq.trans ?_
    have hx4 : 16 ≤ x ^ 4 := by nlinarith [sq_nonneg (x ^ 2 - 4), sq_nonneg x]
    have hL13 : l2 ^ 13 ≤ L ^ 13 := pow_le_pow_left₀ hl2.le hL2 13
    have hF' : 16 * l2 ^ 13 / E ≤ x ^ 4 * L ^ 13 / L ^ B := by
      rw [div_le_div_iff₀ hE hLB]
      have := mul_le_mul hx4 hL13 (by positivity) (by positivity)
      calc 16 * l2 ^ 13 * L ^ B ≤ x ^ 4 * L ^ 13 * L ^ B :=
            mul_le_mul_of_nonneg_right this hLB.le
        _ ≤ x ^ 4 * L ^ 13 * E := by gcongr
    calc D ^ 2 = D ^ 2 * E / (16 * l2 ^ 13) * (16 * l2 ^ 13 / E) := by
          field_simp
      _ ≤ max |K| (D ^ 2 * E / (16 * l2 ^ 13)) * (x ^ 4 * L ^ 13 / L ^ B) :=
          mul_le_mul (le_max_right _ _) hF' (by positivity) (by positivity)
theorem cauchy_abs {ι : Type*} (s : Finset ι) (w a : ι → ℝ) :
    (∑ i ∈ s, w i * |a i|) ^ 2 ≤ (∑ i ∈ s, w i ^ 2) * ∑ i ∈ s, a i ^ 2 := by
  have h := 𝖓                              s w (fun i => |a i|)
  simpa only [sq_abs] using h
end LeanLab.HeathBrown1985
end

-- module LeanLab.HeathBrown1985.Sigma3Cauchy
noncomputable section
namespace LeanLab.HeathBrown1985
open Finset
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius
open scoped Classical
def T3 (U V N : ℕ) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ r ∈ Icc 1 N, if U < r ∧ V < n ∧ r * n ≤ N then dr U r * f (r * n) else 0
theorem abs_S3_le (U V N : ℕ) (f : ℕ → ℝ) :
    |S3 U V N f| ≤ ∑ n ∈ Icc 1 N, Λ n * |T3 U V N f n| := by
  unfold S3
  rw [sum_comm]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ => ?_)
  have e : ∑ r ∈ Icc 1 N, (if U < r ∧ V < n ∧ r * n ≤ N then dr U r * Λ n * f (r * n) else 0) =
      Λ n * T3 U V N f n := by
    unfold T3
    rw [mul_sum]
    apply sum_congr rfl
    intro r _
    split_ifs <;> ring
  rw [e, abs_mul, abs_of_nonneg 𝒬                                    ]
theorem sigma3_sq_le_cauchy (x Q : ℝ) :
    Sigma3 x Q ^ 2 ≤
      (∑ m ∈ mRange x, ∑ n ∈ Icc 1 ⌊3 * x⌋₊, Λ n ^ 2) *
        ∑ m ∈ mRange x, ∑ n ∈ Icc 1 ⌊3 * x⌋₊,
          T3 ⌊Q⌋₊ ⌊x / Q ^ 2⌋₊ ⌊3 * x⌋₊ (fm x Q m) n ^ 2 := by
  set N := ⌊3 * x⌋₊
  set T := fun p : ℕ × ℕ => T3 ⌊Q⌋₊ ⌊x / Q ^ 2⌋₊ N (fm x Q p.1) p.2
  have h1 : Sigma3 x Q ≤ ∑ p ∈ mRange x ×ˢ Icc 1 N, Λ p.2 * |T p| := by
    rw [sum_product]
    unfold Sigma3
    exact sum_le_sum fun m _ => abs_S3_le _ _ _ _
  have h0 : 0 ≤ Sigma3 x Q := sum_nonneg (fun _ _ => abs_nonneg _)
  have h2 := cauchy_abs (mRange x ×ˢ Icc 1 N) (fun p => Λ p.2) T
  rw [sum_product, sum_product] at h2
  exact (pow_le_pow_left₀ h0 h1 2).trans (by rw [sum_product] at *; exact h2)
end LeanLab.HeathBrown1985
end

-- module LeanLab.HeathBrown1985.Sigma3Diag
noncomputable section
namespace LeanLab.HeathBrown1985
open Finset
open scoped Classical
theorem diag_inner_le (x : ℝ) (g : ℕ → ℝ) (hg : ∀ k, 0 ≤ g k) (r N m : ℕ) (hr : 1 ≤ r) :
    ∑ n ∈ Icc 1 N, (if (m : ℝ) - x ≤ ((r * n : ℕ) : ℝ) ∧ r * n < m then
        g (m - r * n) else 0) ≤
      ∑ k ∈ (Icc 1 ⌊x⌋₊).filter (fun k => k % r = m % r), g k := by
  rw [← sum_filter]
  set F := (Icc 1 N).filter
    (fun n => (m : ℝ) - x ≤ ((r * n : ℕ) : ℝ) ∧ r * n < m)
  have hlt : ∀ n ∈ F, r * n < m := by
    intro n hn
    exact (mem_filter.mp hn).2.2
  have hinj : 𝔦         (fun n => m - r * n) (F : Set ℕ) := by
    intro n₁ h₁ n₂ h₂ h
    have a1 := hlt n₁ h₁
    have a2 := hlt n₂ h₂
    have : r * n₁ = r * n₂ := by simp only at h; omega
    exact 𝓅                         (by omega) this
  have himg := sum_image (f := g) hinj
  rw [← himg]
  apply sum_le_sum_of_subset_of_nonneg
  · intro k hk
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hk
    have hl := hlt n hn
    have hc := (mem_filter.mp hn).2.1
    simp only [mem_filter, mem_Icc]
    refine ⟨⟨by omega, ?_⟩, ?_⟩
    · apply 𝓆           
      rw [𝓮            hl.le]
      linarith
    · have e : m = (m - r * n) + r * n := by omega
      conv_rhs => rw [e]
      rw [𝓹                        ]
  · intro k _ _; exact hg k
theorem diag_sum_le (x : ℝ) (hx : 1 ≤ x) (g : ℕ → ℝ) (hg : ∀ k, 0 ≤ g k) (r N : ℕ)
    (hr : 1 ≤ r) (hrx : (r : ℝ) ≤ x) :
    ∑ m ∈ mRange x, ∑ n ∈ Icc 1 N,
        (if (m : ℝ) - x ≤ ((r * n : ℕ) : ℝ) ∧ r * n < m then g (m - r * n) else 0) ≤
      2 * x / r * ∑ k ∈ Icc 1 ⌊x⌋₊, g k := by
  refine (sum_le_sum (fun m _ => diag_inner_le x g hg r N m hr)).trans ?_
  simp_rw [sum_filter]
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro k _
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm, mul_comm (2 * x / (r : ℝ)) (g k)]
  apply mul_le_mul_of_nonneg_left _ (hg k)
  have := card_mRange_mod_le x hx r (k % r) hr hrx
  have e : (mRange x).filter (fun m => k % r = m % r) = (mRange x).filter (fun m => m % r = k % r) := by
    ext m; simp only [mem_filter]; constructor <;> (rintro ⟨a, b⟩; exact ⟨a, b.symm⟩)
  rw [e]; exact this
theorem diag_fm_sq_le (x Q : ℝ) (hx : 1 ≤ x) (r N : ℕ) (hr : 1 ≤ r) (hrx : (r : ℝ) ≤ x) :
    ∑ m ∈ mRange x, ∑ n ∈ Icc 1 N, fm x Q m (r * n) ^ 2 ≤
      2 * x / r * ∑ k ∈ Icc 1 ⌊x⌋₊, DeltaQ Q k ^ 2 := by
  have e : ∀ m n, fm x Q m (r * n) ^ 2 =
      (if (m : ℝ) - x ≤ ((r * n : ℕ) : ℝ) ∧ r * n < m then
        DeltaQ Q (m - r * n) ^ 2 else 0) := by
    intro m n; unfold fm
    by_cases h : (m : ℝ) - x ≤ ((r * n : ℕ) : ℝ) ∧ r * n < m
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]; ring
  simp_rw [e]
  exact diag_sum_le x hx (fun k => DeltaQ Q k ^ 2) (fun k => sq_nonneg _) r N hr hrx
end LeanLab.HeathBrown1985
end

-- module LeanLab.HeathBrown1985.Sigma3Off
noncomputable section
namespace LeanLab.HeathBrown1985
open Finset
open scoped Classical
theorem sum_Ioc_class_eq (f : ℕ → ℝ) (j r a b : ℕ) (hr : 1 ≤ r) (hab : a ≤ b) :
    ∑ n ∈ Ioc a b, f (j + r * n) =
      apSum f ((j + r * b : ℕ) : ℝ) r j - apSum f ((j + r * a : ℕ) : ℝ) r j := by
  simp only [apSum, 𝓑                ]
  have e : ∀ N : ℕ, Icc 1 N = Ioc 0 N := fun N => by ext k; simp only [mem_Icc, mem_Ioc]; omega
  rw [e, e, sum_filter, sum_filter]
  have hle : j + r * a ≤ j + r * b := by have := 𝒿                   r hab; omega
  rw [← sum_Ioc_consecutive _ (Nat.zero_le (j + r * a)) hle, add_sub_cancel_left,
    ← sum_filter]
  have himg : (Ioc (j + r * a) (j + r * b)).filter (fun k => k % r = j % r) =
      (Ioc a b).image (fun n => j + r * n) := by
    ext k
    simp only [mem_filter, mem_Ioc, mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have hjk : j ≤ k := by omega
      have hd : r ∣ k - j := (𝓈                  hjk).mp h3.symm
      obtain ⟨n, hn⟩ := hd
      refine ⟨n, ⟨?_, ?_⟩, by omega⟩
      · by_contra hc
        push Not at hc
        have := 𝒿                   r hc
        omega
      · by_contra hc
        push Not at hc
        have := 𝒿                   r (𝕨                 hc)
        rw [𝔯           ] at this
        omega
    · rintro ⟨n, ⟨h1, h2⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · have := 𝒿                   r (𝕨                 h1); rw [𝔯           ] at this; omega
      · have := 𝒿                   r h2; omega
      · simp [𝓹                        ]
  rw [himg, sum_image]
  intro n₁ _ n₂ _ h
  have : r * n₁ = r * n₂ := by simpa using h
  exact 𝓅                         (by omega) this
def lemma17Err (K A Q : ℝ) (y : ℝ) (k l : ℕ) : ℝ :=
  K * (Q * 𝒜        y ^ 2 + y * 𝒜        y / (k * Q) * (Nat.gcd k l : ℝ) *
    (k.divisors.card : ℝ) + y * 𝒜        y ^ (-A))
theorem abs_sum_Ioc_DeltaQ_le (h7 : Lemma1_7) (A : ℝ) (hA : 0 < A) :
    ∃ K : ℝ, ∀ Q : ℝ, 1 ≤ Q → ∀ j r a b : ℕ, 1 ≤ r → a ≤ b →
      (2 : ℝ) ≤ (j + r * a : ℕ) → Q ≤ (j + r * a : ℕ) → (r : ℝ) ≤ (j + r * a : ℕ) →
      |∑ n ∈ Ioc a b, DeltaQ Q (j + r * n)| ≤
        lemma17Err K A Q ((j + r * b : ℕ) : ℝ) r j + lemma17Err K A Q ((j + r * a : ℕ) : ℝ) r j := by
  obtain ⟨K, hK⟩ := h7 A hA
  refine ⟨K, fun Q hQ j r a b hr hab h2 hQy hry => ?_⟩
  have hle : ((j + r * a : ℕ) : ℝ) ≤ ((j + r * b : ℕ) : ℝ) := by
    have := 𝒿                   r hab; exact_mod_cast (by omega : j + r * a ≤ j + r * b)
  rw [sum_Ioc_class_eq _ j r a b hr hab]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · exact hK _ (h2.trans hle) Q hQ (hQy.trans hle) r j hr (hry.trans hle)
  · exact hK _ h2 Q hQ hQy r j hr hry
end LeanLab.HeathBrown1985
end

-- module LeanLab.ChenExplicit.Reductions
open Finset
open scoped ArithmeticFunction.Omega ArithmeticFunction.omega
noncomputable section
namespace LeanLab.ChenExplicit
lemma summable_inv_sub_one_sq : Summable (fun n : ℕ => 1 / ((n : ℝ) - 1) ^ 2) := by
  rw [← summable_nat_add_iff 2]
  have := (summable_nat_add_iff 1).mpr (đ.mpr                             one_lt_two)
  refine this.congr fun n => ?_
  push_cast; ring_nf
theorem twinC_pos : 0 < twinC := by
  set f : {p : ℕ // p.Prime ∧ 2 < p} → ℝ := fun p => 1 - 1 / ((p : ℝ) - 1) ^ 2 with hf
  have hge : ∀ p : {p : ℕ // p.Prime ∧ 2 < p}, (2 : ℝ) ≤ (p : ℝ) - 1 := by
    intro p
    have : (3 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.2.2
    linarith
  have hpos : ∀ p, 0 < f p := by
    intro p
    have h2 := hge p
    have : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    simp only [hf]; linarith
  have hs : Summable (fun p : {p : ℕ // p.Prime ∧ 2 < p} => -(1 / ((p : ℝ) - 1) ^ 2)) :=
    (summable_inv_sub_one_sq.subtype _).neg
  have hlog : Summable (fun p => 𝒜        (f p)) := by
    have := 𝔥                                     hs
    refine this.congr fun p => ?_
    simp only [hf]; ring_nf
  have := 𝕌                       hpos hlog
  unfold twinC
  rw [← this]
  exact 𝓓            _
theorem twinC_multipliable :
    Multipliable (fun p : {p : ℕ // p.Prime ∧ 2 < p} => 1 - 1 / ((p : ℝ) - 1) ^ 2) := by
  have hs : Summable (fun p : {p : ℕ // p.Prime ∧ 2 < p} => -(1 / ((p : ℝ) - 1) ^ 2)) :=
    (summable_inv_sub_one_sq.subtype _).neg
  exact (ě                                     hs).congr fun p => by ring
lemma one_le_oddFactor (N : ℕ) :
    1 ≤ ∏ p ∈ N.primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
  apply 𝕖                 
  intro p hp
  simp only [mem_filter] at hp
  have : (3 : ℝ) ≤ p := by exact_mod_cast hp.2
  rw [le_div_iff₀ (by linarith)]; linarith
theorem U_pos (N : ℕ) : 0 < U N := by
  unfold U
  have := twinC_pos
  have := one_le_oddFactor N
  positivity
lemma chenAbove_of_count {T : ℝ} (c : ℝ) (hc : 0 < c)
    (h : ∀ N : ℕ, Even N → T < N → c * U N * N / 𝒜        N ^ 2 < chenCount N) :
    ChenAbove T := by
  intro N hN hT
  have h1 := h N hN hT
  have h0 : 0 ≤ c * U N * N / 𝒜        N ^ 2 := by have := U_pos N; positivity
  have hpos : 0 < chenCount N := by exact_mod_cast h0.trans_lt h1
  unfold chenCount at hpos
  obtain ⟨p, hp⟩ := 𝕦.mp               hpos
  simp only [mem_filter, mem_range] at hp
  exact ⟨p, N - p, hp.2.1, by omega, hp.2.2⟩
theorem chenAbove_of_yamada (h : Yamada) : ChenAbove (𝒰        (𝒰        36)) :=
  chenAbove_of_count _ (by norm_num) h
theorem chenAbove_of_BJS3 (h : BJS3) : ChenAbove (𝒰        (𝒰        (327 / 10))) :=
  chenAbove_of_count _ (by norm_num) h
lemma isAtMostAlmostPrime_two_of_squarefree {m : ℕ} (hm : Squarefree m) (h : ω m ≤ 2) :
    𝔚                       2 m := by
  have hm0 : m ≠ 0 := hm.ne_zero
  refine ⟨hm0, ?_⟩
  rw [← (𝓭                                                                    hm0).mpr hm]
  exact h
theorem chenAbove_of_BJS4 (h : BJS4) : ChenAbove (𝒰        (𝒰        (327 / 10))) := by
  intro N hN hT
  obtain ⟨p, m, hp, hNm, hsq, hω⟩ := h N hN hT
  exact ⟨p, m, hp, hNm, isAtMostAlmostPrime_two_of_squarefree hsq hω⟩
theorem BJS4_of_strong (h : BJS4strong) : BJS4 := by
  intro N hN hT
  obtain ⟨p, m, hp, hNm, _, hsq, hω⟩ := h N hN hT
  exact ⟨p, m, hp, hNm, hsq, hω⟩
theorem BJS5_large_of_BJS4 (h : BJS4) :
    ∀ N : ℕ, Even N → 𝒰        (𝒰        (327 / 10)) < N →
      ∃ p m : ℕ, p.Prime ∧ N = p + m ∧ m ≠ 0 ∧ (Ω m : ℝ) ≤ 𝒰        (293 / 10) := by
  intro N hN hT
  obtain ⟨p, m, hp, hNm, hsq, hω⟩ := h N hN hT
  obtain ⟨hm0, hΩ⟩ := isAtMostAlmostPrime_two_of_squarefree hsq hω
  refine ⟨p, m, hp, hNm, hm0, ?_⟩
  have h2 : (Ω m : ℝ) ≤ 2 := by exact_mod_cast hΩ
  have : (2 : ℝ) ≤ 𝒰        (293 / 10) := by
    have := 𝕝                   (293 / 10 : ℝ); linarith
  linarith
lemma yamada_const_gt_BJS3_const : (2 / 10000 : ℝ) < 7 / 1000 := by norm_num
end LeanLab.ChenExplicit
end

-- module LeanLab.HeathBrown1985.SingularSeries
noncomputable section
namespace LeanLab.HeathBrown1985
open Real Finset
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius
open scoped Classical
def Ecop (d m : ℕ) : ℝ := if 𝒱           m d then 1 else 0
def vloc (m p : ℕ) : ℝ := (1 - (p : ℝ) * Ecop p m / ((p : ℝ) - 1)) / ((p : ℝ) - 1)
def gm (m q : ℕ) : ℝ :=
  (μ q : ℝ) ^ 2 / (𝒞           q : ℝ) *
    ∑ d ∈ q.divisors, (d : ℝ) * (μ d : ℝ) * Ecop d m / (𝒞           d : ℝ)
def fE (m : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d => (d : ℝ) * Ecop d m / (𝒞           d : ℝ), by simp⟩
theorem fE_apply (m d : ℕ) : fE m d = (d : ℝ) * Ecop d m / (𝒞           d : ℝ) := rfl
theorem fE_mult (m : ℕ) : (fE m).IsMultiplicative := by
  refine ⟨by simp [fE_apply, Ecop], fun {a b} hab => ?_⟩
  simp only [fE_apply, Ecop]
  rw [Nat.totient_mul hab]
  push_cast
  by_cases ha : 𝒱           m a <;> by_cases hb : 𝒱           m b
  · rw [if_pos (𝓸.mpr                         ⟨ha, hb⟩), if_pos ha, if_pos hb]; ring
  · rw [if_neg (fun h => hb (𝓸.mp                         h).2), if_neg hb]; ring
  · rw [if_neg (fun h => ha (𝓸.mp                         h).1), if_neg ha]; ring
  · rw [if_neg (fun h => ha (𝓸.mp                         h).1), if_neg ha]; ring
theorem totient_prime_real {p : ℕ} (hp : p.Prime) : (𝒞           p : ℝ) = (p : ℝ) - 1 := by
  rw [Nat.totient_prime hp, 𝓮            hp.one_le, 𝕐           ]
theorem gm_eq (m q : ℕ) :
    gm m q = if Squarefree q then ∏ p ∈ q.primeFactors, vloc m p else 0 := by
  split_ifs with hsq
  · unfold gm
    have hin : ∑ d ∈ q.divisors, (d : ℝ) * (μ d : ℝ) * Ecop d m / (𝒞           d : ℝ) =
        ∑ d ∈ q.divisors, (μ d : ℝ) * fE m d := by
      apply sum_congr rfl; intro d _; rw [fE_apply]; ring
    rw [hin, ← (fE_mult m).prodPrimeFactors_one_sub_of_squarefree _ hsq,
      totient_eq_prod_of_squarefree q hsq, 𝔍                                              hsq]
    unfold vloc
    rw [prod_div_distrib]
    push_cast
    rw [← pow_mul, show (𝓙                              q * 2) =
      2 * 𝓙                              q by ring, pow_mul]
    simp only [neg_one_sq, one_pow]
    rw [div_mul_eq_mul_div, one_mul]
    congr 1
    apply prod_congr rfl; intro p hp
    rw [fE_apply, totient_prime_real (𝒥                             hp)]
  · unfold gm
    rw [𝓽                                                    hsq]; simp
theorem gm_zero (m : ℕ) : gm m 0 = 0 := by
  rw [gm_eq, if_neg (by simp)]
theorem gm_one (m : ℕ) : gm m 1 = 1 := by
  rw [gm_eq, if_pos squarefree_one]; simp
theorem gm_mul (m : ℕ) {a b : ℕ} (hab : 𝒱           a b) : gm m (a * b) = gm m a * gm m b := by
  rw [gm_eq, gm_eq, gm_eq]
  by_cases ha : Squarefree a <;> by_cases hb : Squarefree b
  · rw [if_pos (𝔇.mpr                      ⟨hab, ha, hb⟩), if_pos ha, if_pos hb,
      𝖆                            hab, prod_union hab.disjoint_primeFactors]
  · rw [if_neg (fun h => hb (𝔇.mp                      h).2.2), if_neg hb]; ring
  · rw [if_neg (fun h => ha (𝔇.mp                      h).2.1), if_neg ha]; ring
  · rw [if_neg (fun h => ha (𝔇.mp                      h).2.1), if_neg ha]; ring
theorem vloc_dvd {m p : ℕ} (hp : p.Prime) (h : p ∣ m) : vloc m p = 1 / ((p : ℝ) - 1) := by
  unfold vloc Ecop
  have : ¬ 𝒱           m p := fun hc =>
    hp.one_lt.ne' (𝖋                         hc.symm h)
  rw [if_neg this]; simp
theorem vloc_not_dvd {m p : ℕ} (hp : p.Prime) (h : ¬ p ∣ m) :
    vloc m p = -1 / ((p : ℝ) - 1) ^ 2 := by
  unfold vloc Ecop
  have : 𝒱           m p := ((𝓩                             hp).mpr h).symm
  rw [if_pos this]
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hne : (p : ℝ) - 1 ≠ 0 := by linarith
  field_simp; ring
theorem abs_vloc_le_one {m p : ℕ} (hp : p.Prime) : |vloc m p| ≤ 1 := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  by_cases h : p ∣ m
  · rw [vloc_dvd hp h, abs_of_pos (by apply div_pos one_pos; linarith), div_le_one (by linarith)]
    linarith
  · have hp1 : (0 : ℝ) < ((p : ℝ) - 1) ^ 2 := by nlinarith
    rw [vloc_not_dvd hp h, abs_div, abs_neg, abs_one, abs_of_pos hp1, div_le_one hp1]
    nlinarith
theorem abs_gm_le_one (m q : ℕ) : |gm m q| ≤ 1 := by
  rw [gm_eq]
  split_ifs
  · rw [abs_prod]
    exact prod_le_one (fun _ _ => abs_nonneg _)
      (fun p hp => abs_vloc_le_one (𝒥                             hp))
  · simp
theorem two_pow_le_card_divisors (q : ℕ) (hq : 1 ≤ q) :
    (2 : ℝ) ^ q.primeFactors.card ≤ (q.divisors.card : ℝ) := by
  have h := sum_sqfree_divisors_prod q (by omega) (fun _ => 1)
  simp only [prod_const_one, sum_const, nsmul_eq_mul, mul_one] at h
  have e : ∏ p ∈ q.primeFactors, (1 + (1 : ℝ)) = 2 ^ q.primeFactors.card := by
    rw [prod_const]; norm_num
  rw [← e, ← h]
  exact_mod_cast card_le_card (filter_subset _ _)
theorem prod_filter_dvd_le_gcd (q m : ℕ) (hq : 1 ≤ q) :
    (∏ p ∈ q.primeFactors.filter (· ∣ m), (p : ℝ)) ≤ (Nat.gcd q m : ℝ) := by
  have hd : ∏ p ∈ q.primeFactors.filter (· ∣ m), p ∣ Nat.gcd q m := by
    apply 𝔙                     
    · intro p hp; exact (𝒥                             (mem_filter.mp hp).1).prime
    · intro p hp
      exact 𝕜           (𝓐                           (mem_filter.mp hp).1) (mem_filter.mp hp).2
  have hg : 0 < Nat.gcd q m := 𝓫                       m (by omega)
  have := 𝓨             hg hd
  have h' : ((∏ p ∈ q.primeFactors.filter (· ∣ m), p : ℕ) : ℝ) ≤ Nat.gcd q m := by
    exact_mod_cast this
  push_cast at h'; exact h'
def bp (p : ℕ) : ℝ := if p ≤ 3 then 2 else 1
theorem prod_bp_le (s : Finset ℕ) (hs : ∀ p ∈ s, 2 ≤ p) : ∏ p ∈ s, bp p ≤ 4 := by
  unfold bp
  rw [prod_ite, prod_const_one, mul_one, prod_const]
  have hc : (s.filter (· ≤ 3)).card ≤ 2 := by
    have : s.filter (· ≤ 3) ⊆ Icc 2 3 := by
      intro p hp
      simp only [mem_filter] at hp
      simp only [mem_Icc]; exact ⟨hs p hp.1, hp.2⟩
    have := card_le_card this
    simpa using this
  calc (2 : ℝ) ^ (s.filter (· ≤ 3)).card ≤ 2 ^ 2 := pow_le_pow_right₀ (by norm_num) hc
    _ = 4 := by norm_num
theorem abs_vloc_le' {m p : ℕ} (hp : p.Prime) :
    |vloc m p| ≤ (if p ∣ m then (p : ℝ) else 1) * (2 * bp p) / (p : ℝ) ^ 2 := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hb1 : 1 ≤ bp p := by unfold bp; split_ifs <;> norm_num
  have hp0 : (0 : ℝ) < p := by linarith
  by_cases h : p ∣ m
  · rw [vloc_dvd hp h, abs_of_pos (by apply div_pos one_pos; linarith), if_pos h,
      div_le_div_iff₀ (by linarith) (by positivity)]
    have h1 : (p : ℝ) ≤ 2 * bp p * ((p : ℝ) - 1) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h1 hp0.le]
  · have hp1 : (0 : ℝ) < ((p : ℝ) - 1) ^ 2 := by nlinarith
    rw [vloc_not_dvd hp h, abs_div, abs_neg, abs_one, abs_of_pos hp1, if_neg h,
      div_le_div_iff₀ hp1 (by positivity)]
    unfold bp
    split_ifs with h3
    · nlinarith
    · have h4 : (4 : ℝ) ≤ p := by
        have : 4 ≤ p := by omega
        exact_mod_cast this
      nlinarith
theorem abs_gm_le (m q : ℕ) (hq : 1 ≤ q) :
    |gm m q| ≤ 4 * (Nat.gcd q m : ℝ) * (q.divisors.card : ℝ) / (q : ℝ) ^ 2 := by
  rw [gm_eq]
  split_ifs with hsq
  · have hP : ∀ p ∈ q.primeFactors, (2 : ℝ) ≤ p := fun p hp => by
      exact_mod_cast (𝒥                             hp).two_le
    rw [abs_prod]
    refine (𝔢                   (fun _ _ => abs_nonneg _)
      (fun p hp => abs_vloc_le' (m := m) (𝒥                             hp))).trans ?_
    rw [prod_div_distrib, prod_mul_distrib, prod_mul_distrib, prod_pow]
    have hqP : (∏ p ∈ q.primeFactors, (p : ℝ)) = q := by
      have := congrArg (fun n : ℕ => (n : ℝ)) (𝓊                                   hsq)
      push_cast at this; exact this
    rw [hqP]
    have hA : ∏ p ∈ q.primeFactors, (if p ∣ m then (p : ℝ) else 1) ≤ Nat.gcd q m := by
      rw [prod_ite, prod_const_one, mul_one]; exact prod_filter_dvd_le_gcd q m hq
    have hA0 : 0 ≤ ∏ p ∈ q.primeFactors, (if p ∣ m then (p : ℝ) else 1) :=
      prod_nonneg (fun p hp => by have := hP p hp; split_ifs <;> linarith)
    have h2 : ∏ p ∈ q.primeFactors, (2 : ℝ) ≤ q.divisors.card := by
      rw [prod_const]; exact two_pow_le_card_divisors q hq
    have hb := prod_bp_le q.primeFactors (fun p hp => (𝒥                             hp).two_le)
    have hb0 : 0 ≤ ∏ p ∈ q.primeFactors, bp p :=
      prod_nonneg (fun p _ => by unfold bp; split_ifs <;> norm_num)
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hq0 : (0 : ℝ) < (q : ℝ) ^ 2 := by positivity
    rw [div_le_div_iff_of_pos_right hq0]
    have h20 : 0 ≤ ∏ p ∈ q.primeFactors, (2 : ℝ) := prod_nonneg (fun _ _ => by norm_num)
    have := mul_le_mul hA (mul_le_mul h2 hb hb0 (by positivity)) (by positivity)
      (by positivity : (0 : ℝ) ≤ Nat.gcd q m)
    nlinarith
  · simp only [abs_zero]
    positivity
theorem sum_Ico_inv_sq_le (V : ℕ) (hV : 1 ≤ V) (k : ℕ) :
    ∑ w ∈ Ico V (V + k), ((w : ℝ) ^ 2)⁻¹ ≤ 2 / (V : ℝ) - 2 / ((V + k : ℕ) : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, sum_Ico_succ_top (by omega)]
    have hw : (1 : ℝ) ≤ ((V + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ V + k)
    have e : ((V + k + 1 : ℕ) : ℝ) = ((V + k : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [e]
    set w : ℝ := ((V + k : ℕ) : ℝ)
    have : (w ^ 2)⁻¹ ≤ 2 / w - 2 / (w + 1) := by
      rw [div_sub_div _ _ (by positivity) (by positivity), inv_eq_one_div,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
theorem sum_Icc_inv_sq_le (V M : ℕ) (hV : 1 ≤ V) :
    ∑ w ∈ Icc V M, ((w : ℝ) ^ 2)⁻¹ ≤ 2 / (V : ℝ) := by
  have hV0 : (0 : ℝ) < V := by exact_mod_cast hV
  rcases lt_or_ge M V with h | h
  · rw [Icc_eq_empty (by omega)]; simp; positivity
  · have e : Icc V M = Ico V (V + (M + 1 - V)) := by
      ext w; simp only [mem_Icc, mem_Ico]; omega
    rw [e]
    refine (sum_Ico_inv_sq_le V hV _).trans ?_
    have : (0 : ℝ) ≤ 2 / ((V + (M + 1 - V) : ℕ) : ℝ) := by positivity
    linarith
theorem sum_multiples_inv_sq_le (R M ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ∑ q ∈ (Ioc R M).filter (ℓ ∣ ·), ((q : ℝ) ^ 2)⁻¹ ≤
      2 / ((ℓ : ℝ) ^ 2 * ((R / ℓ + 1 : ℕ) : ℝ)) := by
  set V := R / ℓ + 1
  have hsub : (Ioc R M).filter (ℓ ∣ ·) ⊆ (Icc V M).image (ℓ * ·) := by
    intro q hq
    simp only [mem_filter, mem_Ioc] at hq
    obtain ⟨⟨h1, h2⟩, ⟨w, rfl⟩⟩ := hq
    simp only [mem_image, mem_Icc]
    refine ⟨w, ⟨?_, ?_⟩, rfl⟩
    · have : R / ℓ < w := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [mul_comm]; exact h1)
      omega
    · exact le_trans (𝓘                      w (by omega)) h2
  have hinj : 𝔦         (ℓ * ·) (Icc V M : Set ℕ) := by
    intro a _ b _ hab
    exact 𝓅                         (by omega) hab
  have hℓR : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  calc _ ≤ ∑ q ∈ (Icc V M).image (ℓ * ·), ((q : ℝ) ^ 2)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ∑ w ∈ Icc V M, (((ℓ * w : ℕ) : ℝ) ^ 2)⁻¹ := sum_image hinj
    _ = ((ℓ : ℝ) ^ 2)⁻¹ * ∑ w ∈ Icc V M, ((w : ℝ) ^ 2)⁻¹ := by
        rw [mul_sum]; apply sum_congr rfl; intro w _; push_cast; rw [mul_pow, mul_inv]
    _ ≤ ((ℓ : ℝ) ^ 2)⁻¹ * (2 / (V : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_Icc_inv_sq_le V M (𝕻               1 _)) (by positivity)
    _ = _ := by field_simp
theorem sum_multiples_inv_sq_le_sq (R M ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ∑ q ∈ (Ioc R M).filter (ℓ ∣ ·), ((q : ℝ) ^ 2)⁻¹ ≤ 2 / (ℓ : ℝ) ^ 2 := by
  refine (sum_multiples_inv_sq_le R M ℓ hℓ).trans ?_
  have hℓR : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hV : (1 : ℝ) ≤ ((R / ℓ + 1 : ℕ) : ℝ) := by exact_mod_cast 𝕻               1 (R / ℓ)
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  nlinarith [sq_nonneg (ℓ : ℝ)]
theorem sum_multiples_inv_sq_le_mul (R M ℓ : ℕ) (hℓ : 1 ≤ ℓ) (hR : 1 ≤ R) :
    ∑ q ∈ (Ioc R M).filter (ℓ ∣ ·), ((q : ℝ) ^ 2)⁻¹ ≤ 2 / ((ℓ : ℝ) * R) := by
  refine (sum_multiples_inv_sq_le R M ℓ hℓ).trans ?_
  have hℓR : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hRR : (0 : ℝ) < R := by exact_mod_cast hR
  have hn : R ≤ ℓ * (R / ℓ + 1) := by
    have h1 := 𝔒               R ℓ
    have h2 := 𝔔          R (show ℓ > 0 by omega)
    rw [𝔯           ]; omega
  have hV : (R : ℝ) ≤ ℓ * ((R / ℓ + 1 : ℕ) : ℝ) := by exact_mod_cast hn
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  calc (ℓ : ℝ) * R ≤ ℓ * (ℓ * ((R / ℓ + 1 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hV hℓR.le
    _ = _ := by ring
theorem sum_gcd_mul_le (a : ℕ) (ha : 1 ≤ a) (S : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ u ∈ S, 0 ≤ w u) :
    ∑ u ∈ S, (Nat.gcd a u : ℝ) * w u ≤
      ∑ e ∈ a.divisors, (e : ℝ) * ∑ u ∈ S.filter (e ∣ ·), w u := by
  have hg : ∀ u, (Nat.gcd a u : ℝ) ≤ ∑ e ∈ a.divisors.filter (· ∣ u), (e : ℝ) := by
    intro u
    have hmem : Nat.gcd a u ∈ a.divisors.filter (· ∣ u) := by
      simp only [mem_filter, 𝓜               ]
      exact ⟨⟨𝓪                a u, by omega⟩, 𝓳                 a u⟩
    exact single_le_sum (f := fun e : ℕ => (e : ℝ)) (fun _ _ => by positivity) hmem
  calc ∑ u ∈ S, (Nat.gcd a u : ℝ) * w u
      ≤ ∑ u ∈ S, (∑ e ∈ a.divisors.filter (· ∣ u), (e : ℝ)) * w u :=
        sum_le_sum (fun u hu => mul_le_mul_of_nonneg_right (hg u) (hw u hu))
    _ = ∑ u ∈ S, ∑ e ∈ a.divisors.filter (· ∣ u), (e : ℝ) * w u := by
        apply sum_congr rfl; intro u _; rw [sum_mul]
    _ = ∑ e ∈ a.divisors, ∑ u ∈ S.filter (e ∣ ·), (e : ℝ) * w u := by
        rw [𝓌                (t' := a.divisors) (s' := fun e => S.filter (e ∣ ·))]
        intro u e; simp only [mem_filter]; tauto
    _ = _ := by apply sum_congr rfl; intro e _; rw [mul_sum]
def wF (F u : ℕ) : ℝ := if u ≤ F then ((u : ℝ) * F)⁻¹ else ((u : ℝ) ^ 2)⁻¹
theorem wF_nonneg (F u : ℕ) : 0 ≤ wF F u := by unfold wF; split_ifs <;> positivity
theorem pair_le (F M a u : ℕ) (hF : 1 ≤ F) (ha : 1 ≤ a) (hu : 1 ≤ u) :
    (a : ℝ) * ∑ q ∈ (Ioc F M).filter (Nat.lcm a u ∣ ·), ((q : ℝ) ^ 2)⁻¹ ≤
      2 * (Nat.gcd a u : ℝ) * wF F u := by
  set ℓ := Nat.lcm a u
  have hℓ : 1 ≤ ℓ := 𝔷           ha hu
  have hgl : (Nat.gcd a u : ℝ) * ℓ = a * u := by exact_mod_cast 𝔹               a u
  have huℓ : (u : ℝ) ≤ ℓ := by exact_mod_cast 𝓨             (by omega) (Nat.dvd_lcm_right a u)
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have huR : (0 : ℝ) < u := by exact_mod_cast hu
  have hℓR : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hFR : (0 : ℝ) < F := by exact_mod_cast hF
  have hg0 : (0 : ℝ) ≤ Nat.gcd a u := by positivity
  unfold wF
  split_ifs with h
  · have hs := sum_multiples_inv_sq_le_mul F M ℓ hℓ hF
    calc (a : ℝ) * _ ≤ a * (2 / ((ℓ : ℝ) * F)) := mul_le_mul_of_nonneg_left hs haR.le
      _ = 2 * (Nat.gcd a u : ℝ) * ((u : ℝ) * F)⁻¹ := by
          field_simp
          linear_combination (-1 : ℝ) * hgl
  · have hs := sum_multiples_inv_sq_le_sq F M ℓ hℓ
    calc (a : ℝ) * _ ≤ a * (2 / (ℓ : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hs haR.le
      _ ≤ 2 * (Nat.gcd a u : ℝ) * ((u : ℝ) ^ 2)⁻¹ := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity), inv_eq_one_div, mul_one_div,
            div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          have : (a : ℝ) * u * u ≤ Nat.gcd a u * ℓ * ℓ := by
            rw [hgl]; exact mul_le_mul_of_nonneg_left huℓ (by positivity)
          nlinarith
theorem sum_wF_le (F M e : ℕ) (hF : 1 ≤ F) (he : 1 ≤ e) :
    (e : ℝ) * ∑ u ∈ (Icc 1 M).filter (e ∣ ·), wF F u ≤ (Hn F + 2) / F := by
  have hFR : (0 : ℝ) < F := by exact_mod_cast hF
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  rw [← sum_filter_add_sum_filter_not _ (fun u => u ≤ F)]
  have h1 : ∑ u ∈ ((Icc 1 M).filter (e ∣ ·)).filter (fun u => u ≤ F), wF F u ≤ Hn F / e / F := by
    calc _ = ∑ u ∈ ((Icc 1 M).filter (e ∣ ·)).filter (fun u => u ≤ F), (u : ℝ)⁻¹ * (F : ℝ)⁻¹ := by
          apply sum_congr rfl; intro u hu
          unfold wF; rw [if_pos (mem_filter.mp hu).2, mul_inv]
      _ ≤ ∑ u ∈ (Icc 1 F).filter (e ∣ ·), (u : ℝ)⁻¹ * (F : ℝ)⁻¹ := by
          apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
          intro u hu
          simp only [mem_filter, mem_Icc] at hu ⊢
          exact ⟨⟨hu.1.1.1, hu.2⟩, hu.1.2⟩
      _ = (∑ u ∈ (Icc 1 F).filter (e ∣ ·), (u : ℝ)⁻¹) * (F : ℝ)⁻¹ := by rw [sum_mul]
      _ ≤ Hn F / e * (F : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right (sum_inv_multiples_le F e he) (by positivity)
      _ = Hn F / e / F := by rw [div_eq_mul_inv _ (F : ℝ)]
  have h2 : ∑ u ∈ ((Icc 1 M).filter (e ∣ ·)).filter (fun u => ¬ u ≤ F), wF F u ≤ 2 / (e * F) := by
    calc _ = ∑ u ∈ (Ioc F M).filter (e ∣ ·), ((u : ℝ) ^ 2)⁻¹ := by
          apply sum_congr
          · ext u; simp only [mem_filter, mem_Icc, mem_Ioc]; omega
          · intro u hu
            unfold wF; rw [if_neg]
            simp only [mem_filter, mem_Ioc] at hu; omega
      _ ≤ _ := sum_multiples_inv_sq_le_mul F M e he hF
  calc (e : ℝ) * (_ + _) ≤ e * (Hn F / e / F + 2 / (e * F)) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) heR.le
    _ = (Hn F + 2) / F := by field_simp
theorem tail_gcd_le (m F M : ℕ) (hm : 1 ≤ m) (hF : 1 ≤ F) :
    ∑ q ∈ Ioc F M, (Nat.gcd q m : ℝ) * (q.divisors.card : ℝ) / (q : ℝ) ^ 2 ≤
      (6 + 2 * 𝒜        F) * (m.divisors.card : ℝ) ^ 2 / F := by
  have hFR : (0 : ℝ) < F := by exact_mod_cast hF
  set W : ℕ → ℝ := fun q => (q.divisors.card : ℝ) / (q : ℝ) ^ 2
  have hA : ∑ q ∈ Ioc F M, (Nat.gcd q m : ℝ) * (q.divisors.card : ℝ) / (q : ℝ) ^ 2 ≤
      ∑ a ∈ m.divisors, (a : ℝ) * ∑ q ∈ (Ioc F M).filter (a ∣ ·), W q := by
    have := sum_gcd_mul_le m hm (Ioc F M) W (fun _ _ => by simp only [W]; positivity)
    refine le_trans (le_of_eq ?_) this
    apply sum_congr rfl; intro q _; simp only [W]; rw [𝓦           ]; ring
  have hB : ∀ a ∈ m.divisors, (a : ℝ) * ∑ q ∈ (Ioc F M).filter (a ∣ ·), W q ≤
      2 * (Hn F + 2) / F * (a.divisors.card : ℝ) := by
    intro a ha
    have ha1 : 1 ≤ a := 𝒷                       ha
    have hd : ∀ q ∈ (Ioc F M).filter (a ∣ ·), W q =
        ∑ u ∈ Icc 1 M, if u ∣ q then ((q : ℝ) ^ 2)⁻¹ else 0 := by
      intro q hq
      simp only [mem_filter, mem_Ioc] at hq
      simp only [W]
      rw [divisors_eq_filter M q (mem_Icc.mpr ⟨by omega, hq.1.2⟩), card_filter]
      push_cast
      rw [div_eq_mul_inv, sum_mul]
      apply sum_congr rfl; intro u _; split_ifs <;> simp
    rw [sum_congr rfl hd, sum_comm]
    have he : ∀ u ∈ Icc 1 M, ∑ q ∈ (Ioc F M).filter (a ∣ ·),
        (if u ∣ q then ((q : ℝ) ^ 2)⁻¹ else 0) =
        ∑ q ∈ (Ioc F M).filter (Nat.lcm a u ∣ ·), ((q : ℝ) ^ 2)⁻¹ := by
      intro u _
      rw [← sum_filter, filter_filter]
      apply sum_congr _ (fun _ _ => rfl)
      ext q; simp only [mem_filter, 𝔟              ]
    rw [sum_congr rfl he, mul_sum]
    calc ∑ u ∈ Icc 1 M, (a : ℝ) * ∑ q ∈ (Ioc F M).filter (Nat.lcm a u ∣ ·), ((q : ℝ) ^ 2)⁻¹
        ≤ ∑ u ∈ Icc 1 M, 2 * ((Nat.gcd a u : ℝ) * wF F u) := by
          apply sum_le_sum; intro u hu
          rw [← mul_assoc]; exact pair_le F M a u hF ha1 (mem_Icc.mp hu).1
      _ = 2 * ∑ u ∈ Icc 1 M, (Nat.gcd a u : ℝ) * wF F u := by rw [mul_sum]
      _ ≤ 2 * ∑ e ∈ a.divisors, (e : ℝ) * ∑ u ∈ (Icc 1 M).filter (e ∣ ·), wF F u :=
          mul_le_mul_of_nonneg_left
            (sum_gcd_mul_le a ha1 (Icc 1 M) (wF F) (fun u _ => wF_nonneg F u)) (by norm_num)
      _ ≤ 2 * ∑ e ∈ a.divisors, (Hn F + 2) / F := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply sum_le_sum; intro e he
          exact sum_wF_le F M e hF (𝒷                       he)
      _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
  have hH := Hn_le F
  have hH0 := Hn_nonneg F
  calc _ ≤ _ := hA
    _ ≤ ∑ a ∈ m.divisors, 2 * (Hn F + 2) / F * (a.divisors.card : ℝ) := sum_le_sum hB
    _ = 2 * (Hn F + 2) / F * ∑ a ∈ m.divisors, (a.divisors.card : ℝ) := by rw [mul_sum]
    _ ≤ 2 * (Hn F + 2) / F * (m.divisors.card : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_card_divisors_divisors_le m hm) (by positivity)
    _ ≤ (6 + 2 * 𝒜        F) / F * (m.divisors.card : ℝ) ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply div_le_div_of_nonneg_right _ hFR.le
        linarith
    _ = _ := by ring
theorem sum_abs_gm_Ioc_le (m F M : ℕ) (hm : 1 ≤ m) (hF : 1 ≤ F) :
    ∑ q ∈ Ioc F M, |gm m q| ≤ 4 * ((6 + 2 * 𝒜        F) * (m.divisors.card : ℝ) ^ 2 / F) := by
  calc ∑ q ∈ Ioc F M, |gm m q|
      ≤ ∑ q ∈ Ioc F M, 4 * ((Nat.gcd q m : ℝ) * (q.divisors.card : ℝ) / (q : ℝ) ^ 2) := by
        apply sum_le_sum; intro q hq
        have := abs_gm_le m q (by have := (mem_Ioc.mp hq).1; omega)
        linarith [show 4 * (Nat.gcd q m : ℝ) * (q.divisors.card : ℝ) / (q : ℝ) ^ 2 =
          4 * ((Nat.gcd q m : ℝ) * (q.divisors.card : ℝ) / (q : ℝ) ^ 2) by ring]
    _ = 4 * ∑ q ∈ Ioc F M, (Nat.gcd q m : ℝ) * (q.divisors.card : ℝ) / (q : ℝ) ^ 2 := by
        rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (tail_gcd_le m F M hm hF) (by norm_num)
theorem summable_abs_gm (m : ℕ) (hm : 1 ≤ m) : Summable (fun q => ‖gm m q‖) := by
  apply summable_of_sum_range_le (c := 2 + 4 * ((6 + 2 * 𝒜        1) *
    (m.divisors.card : ℝ) ^ 2 / 1)) (fun _ => norm_nonneg _)
  intro n
  have hsub : range n ⊆ range 2 ∪ Ioc 1 n := by
    intro q hq; simp only [mem_range, mem_union, mem_Ioc] at hq ⊢; omega
  calc ∑ i ∈ range n, ‖gm m i‖ ≤ ∑ i ∈ range 2 ∪ Ioc 1 n, ‖gm m i‖ :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)
    _ = ∑ i ∈ range 2, ‖gm m i‖ + ∑ i ∈ Ioc 1 n, ‖gm m i‖ := by
        apply sum_union
        rw [disjoint_left]; intro a ha hb; simp only [mem_range, mem_Ioc] at ha hb; omega
    _ ≤ 2 + 4 * ((6 + 2 * 𝒜        1) * (m.divisors.card : ℝ) ^ 2 / 1) := by
        apply add_le_add
        · simp only [𝓍               ]
          rw [sum_range_succ, sum_range_succ, sum_range_zero]
          have h0 := abs_gm_le_one m 0
          have h1 := abs_gm_le_one m 1
          linarith
        · simp only [𝓍               ]
          have := sum_abs_gm_Ioc_le m 1 n hm le_rfl
          simpa using this
theorem gm_prime_pow_tsum (m p : ℕ) (hp : p.Prime) :
    ∑' e, gm m (p ^ e) = 1 + vloc m p := by
  rw [tsum_eq_sum (s := range 2)]
  · rw [sum_range_succ, sum_range_succ, sum_range_zero, pow_zero, pow_one, gm_one, zero_add,
      gm_eq, if_pos hp.prime.squarefree, 𝖌                      hp, prod_singleton]
  · intro e he
    simp only [mem_range, not_lt] at he
    rw [gm_eq, if_neg]
    intro hsq
    have hd : p * p ∣ p ^ e := by
      rw [← pow_two]; exact pow_dvd_pow p he
    exact hp.not_isUnit (hsq p hd)
def Cf (n : ℕ) : ℝ := if n.Prime ∧ 2 < n then 1 - 1 / ((n : ℝ) - 1) ^ 2 else 1
def Df (m n : ℕ) : ℝ := if n = 2 then (if Even m then 2 else 0) else 1
def Wf (m n : ℕ) : ℝ :=
  if n ∈ m.primeFactors.filter (2 < ·) then ((n : ℝ) - 1) / ((n : ℝ) - 2) else 1
theorem euler_factor_eq (m : ℕ) (hm : 1 ≤ m) (n : ℕ) :
    𝕷                {p | 𝓚         p} (fun p => ∑' e, gm m (p ^ e)) n =
      Cf n * Df m n * Wf m n := by
  by_cases hn : n.Prime
  · rw [Set.mulIndicator_of_mem (show n ∈ {p | 𝓚         p} from hn), gm_prime_pow_tsum m n hn]
    rcases eq_or_lt_of_le hn.two_le with h2 | h2
    · subst h2
      unfold Cf Df Wf
      simp only [lt_irrefl, and_false, if_false, if_true, mem_filter]
      by_cases he : Even m
      · rw [vloc_dvd 𝕆             (even_iff_two_dvd.mp he), if_pos he]; norm_num
      · rw [vloc_not_dvd 𝕆             (fun h => he (even_iff_two_dvd.mpr h)), if_neg he]
        norm_num
    · have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast h2
      unfold Cf Df Wf
      rw [if_pos ⟨hn, h2⟩, if_neg (by omega), mul_one]
      by_cases hd : n ∣ m
      · rw [vloc_dvd hn hd, if_pos (mem_filter.mpr ⟨𝓶.mpr                    ⟨hn, hd, by omega⟩, h2⟩)]
        have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
        have h2' : (n : ℝ) - 2 ≠ 0 := by linarith
        field_simp; ring
      · rw [vloc_not_dvd hn hd, if_neg (fun h => hd (𝓐                          
          (mem_filter.mp h).1)), mul_one]
        ring
  · rw [Set.mulIndicator_of_notMem (show n ∉ {p | 𝓚         p} from hn)]
    unfold Cf Df Wf
    rw [if_neg (fun h => hn h.1), if_neg (fun h => hn (by rw [h]; exact 𝕆            )),
      if_neg (fun h => hn (𝒥                             (mem_filter.mp h).1))]
    ring
theorem hasProd_Cf : HasProd Cf ChenExplicit.twinC := by
  have h : HasProd (fun p : {p : ℕ // p.Prime ∧ 2 < p} => 1 - 1 / ((p : ℝ) - 1) ^ 2)
      ChenExplicit.twinC := ChenExplicit.twinC_multipliable.hasProd
  have e : (fun p : {p : ℕ // p.Prime ∧ 2 < p} => 1 - 1 / ((p : ℝ) - 1) ^ 2) =
      Cf ∘ Subtype.val := by
    funext p; simp only [Function.comp, Cf]; rw [if_pos p.2]
  rw [e] at h
  rw [Subtype.val_injective.hasProd_iff] at h
  · exact h
  · intro n hn
    unfold Cf
    rw [if_neg]
    intro h'
    exact hn ⟨⟨n, h'⟩, rfl⟩
theorem hasSum_gm (m : ℕ) (hm : 1 ≤ m) : HasSum (gm m) (singular m) := by
  have hs := summable_abs_gm m hm
  have hE := EulerProduct.eulerProduct_hasProd_mulIndicator (f := gm m) (gm_one m)
    (fun hab => gm_mul m hab) hs (gm_zero m)
  have e : 𝕷                {p | 𝓚         p} (fun p => ∑' e, gm m (p ^ e)) =
      fun n => Cf n * Df m n * Wf m n := by
    funext n; exact euler_factor_eq m hm n
  rw [e] at hE
  have hD : HasProd (Df m) (if Even m then 2 else 0) := by
    have := hasProd_ite_eq 2 (if Even m then (2 : ℝ) else 0)
    convert this using 1
    funext b; simp only [Df]
  have hW : HasProd (Wf m) (∏ p ∈ m.primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2))) := by
    have := hasProd_prod_of_ne_finset_one (f := Wf m) (s := m.primeFactors.filter (2 < ·))
      (L := SummationFilter.unconditional ℕ)
      (fun b hb => by unfold Wf; rw [if_neg hb])
    convert this using 1
    apply prod_congr rfl; intro p hp; unfold Wf; rw [if_pos hp]
  have hP := (hasProd_Cf.mul hD).mul hW
  have hu := hE.unique hP
  have hval : ChenExplicit.twinC * (if Even m then 2 else 0) *
      ∏ p ∈ m.primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2)) = singular m := by
    unfold singular
    split_ifs <;> ring
  rw [← hval, ← hu]
  exact hs.of_norm.hasSum
theorem abs_singular_sub_le (m F : ℕ) (hm : 1 ≤ m) (hF : 1 ≤ F) :
    |singular m - ∑ q ∈ Icc 1 F, gm m q| ≤
      4 * ((6 + 2 * 𝒜        F) * (m.divisors.card : ℝ) ^ 2 / F) := by
  have hs := summable_abs_gm m hm
  have hsum := (hasSum_gm m hm).tsum_eq
  have hsplit := hs.of_norm.sum_add_tsum_nat_add (F + 1)
  have hfin : ∑ q ∈ range (F + 1), gm m q = ∑ q ∈ Icc 1 F, gm m q := by
    symm
    apply sum_subset
    · intro q hq; simp only [mem_Icc, mem_range] at hq ⊢; omega
    · intro q hq1 hq
      simp only [mem_range] at hq1
      simp only [mem_Icc, not_and, not_le] at hq
      have : q = 0 := by
        by_contra h
        have := hq (by omega)
        omega
      rw [this, gm_zero]
  rw [← hsum, ← hsplit, hfin, add_sub_cancel_left]
  have hs' : Summable (fun i => ‖gm m (i + (F + 1))‖) :=
    (summable_nat_add_iff (f := fun i => ‖gm m i‖) (F + 1)).mpr hs
  refine (norm_tsum_le_tsum_norm hs').trans ?_
  apply Đ                            (fun _ => norm_nonneg _)
  intro n
  have e : ∑ i ∈ range n, ‖gm m (i + (F + 1))‖ = ∑ q ∈ Ioc F (F + n), |gm m q| := by
    have h1 : Ioc F (F + n) = Ico (F + 1) (F + 1 + n) := by ext q; simp only [mem_Ioc, mem_Ico]; omega
    rw [h1, sum_Ico_eq_sum_range, show F + 1 + n - (F + 1) = n by omega]
    apply sum_congr rfl; intro i _; rw [𝓍               , add_comm]
  rw [e]
  exact sum_abs_gm_Ioc_le m F (F + n) hm hF
end LeanLab.HeathBrown1985
end

-- module LeanLab.HeathBrown1985.MainTermLocal
noncomputable section
namespace LeanLab.HeathBrown1985
open Real Finset
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius
open scoped Classical
def Td (x : ℝ) (d m : ℕ) : ℝ := ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (d ∣ ·), Λ (m - n)
theorem sum_LambdaQ_mul_eq (x Q : ℝ) (m : ℕ) :
    ∑ n ∈ Icc 1 ⌊x⌋₊, LambdaQ Q n * Λ (m - n) =
      ∑ q ∈ Icc 1 ⌊Q⌋₊, ((μ q : ℝ) ^ 2 / (𝒞           q : ℝ)) *
        ∑ d ∈ q.divisors, (d : ℝ) * (μ d : ℝ) * Td x d m := by
  unfold LambdaQ Td
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl; intro q hq
  have hq1 := (mem_Icc.mp hq).1
  have e1 : ∀ n ∈ Icc 1 ⌊x⌋₊, (μ q : ℝ) ^ 2 / (𝒞           q : ℝ) *
      (∑ d ∈ (n.gcd q).divisors, (d : ℝ) * (μ d : ℝ)) * Λ (m - n) =
      (μ q : ℝ) ^ 2 / (𝒞           q : ℝ) *
        ∑ d ∈ q.divisors.filter (· ∣ n), (d : ℝ) * (μ d : ℝ) * Λ (m - n) := by
    intro n hn
    have hn1 := (mem_Icc.mp hn).1
    rw [𝓦           , divisors_gcd_eq q n hq1 hn1, mul_assoc, sum_mul]
  rw [sum_congr rfl e1, ← mul_sum]; congr 1
  rw [𝓌                (t' := q.divisors) (s' := fun d => (Icc 1 ⌊x⌋₊).filter (d ∣ ·))]
  · apply sum_congr rfl; intro d _
    rw [mul_sum]
  · intro n d; simp only [mem_filter]; tauto
theorem Td_eq (x : ℝ) (d m : ℕ) (hm : ⌊x⌋₊ < m) :
    Td x d m = psi ((m - 1 : ℕ) : ℝ) d m - psi ((m - 1 - ⌊x⌋₊ : ℕ) : ℝ) d m := by
  set N := ⌊x⌋₊
  unfold psi Td
  rw [𝓑                , 𝓑                ]
  have hsplit : (Icc 1 (m - 1)).filter (fun n => n % d = m % d) =
      (Icc 1 (m - 1 - N)).filter (fun n => n % d = m % d) ∪
        (Icc (m - N) (m - 1)).filter (fun n => n % d = m % d) := by
    rw [← filter_union]; congr 1
    ext k; simp only [mem_Icc, mem_union]; omega
  have hdisj : Disjoint ((Icc 1 (m - 1 - N)).filter (fun n => n % d = m % d))
      ((Icc (m - N) (m - 1)).filter (fun n => n % d = m % d)) := by
    rw [disjoint_left]; intro k h1 h2
    simp only [mem_filter, mem_Icc] at h1 h2; omega
  rw [hsplit, sum_union hdisj, add_sub_cancel_left]
  apply 𝓴                (fun n => m - n) (fun k => m - k)
  · intro n hn
    simp only [mem_filter, mem_Icc] at hn ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hn
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have hlt : m - n < m := by omega
    rw [eq_comm, mod_eq_iff_dvd_sub hlt, 𝓎                (by omega)]
    exact h3
  · intro k hk
    simp only [mem_filter, mem_Icc] at hk ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hk
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have hlt : k < m := by omega
    rw [eq_comm, mod_eq_iff_dvd_sub hlt] at h3
    exact h3
  · intro n hn
    simp only [mem_filter, mem_Icc] at hn
    omega
  · intro k hk
    simp only [mem_filter, mem_Icc] at hk
    omega
  · intro n _; rfl
theorem half_log_le (x y : ℝ) (hx : 3 ≤ x) (hy : x - 1 ≤ y) : 𝒜        x / 2 ≤ 𝒜        y := by
  have h1 : x ≤ (x - 1) ^ 2 := by nlinarith
  have h2 : 𝒜        x ≤ 2 * 𝒜        (x - 1) := by
    have e := 𝓷            (x - 1) 2
    push_cast at e
    rw [← e]; exact 𝒢               (by linarith) h1
  have h3 : 𝒜        (x - 1) ≤ 𝒜        y := 𝒢               (by linarith) hy
  linarith
theorem abs_Td_sub_le (A K4 : ℝ) (hA : 0 < A)
    (hK4 : ∀ x : ℝ, 2 ≤ x → ∀ k l : ℕ, 1 ≤ k → (k : ℝ) ≤ x →
      |psi x k l - (if 𝒱           l k then x / (𝒞           k : ℝ) else 0)| ≤
        K4 * x * 𝒜        x ^ (-A))
    (x : ℝ) (hx : 3 ≤ x) (m : ℕ) (hm : m ∈ mRange x) (d : ℕ) (hd : 1 ≤ d)
    (hdx : (d : ℝ) ≤ x - 1) :
    |Td x d m - Ecop d m * ⌊x⌋₊ / (𝒞           d : ℝ)| ≤
      2 * (|K4| * (3 * x) * (𝒜        x / 2) ^ (-A)) := by
  simp only [mRange, mem_filter, mem_Icc] at hm
  obtain ⟨⟨hm1, hm3⟩, hm2⟩ := hm
  set N := ⌊x⌋₊
  have hx0 : 0 < x := by linarith
  have hN : (N : ℝ) ≤ x := 𝒦            hx0.le
  have hmR : (m : ℝ) ≤ 3 * x := le_trans (by exact_mod_cast hm3) (𝒦            (by linarith))
  have hNm : N < m := by
    have : (N : ℝ) < m := by linarith
    exact_mod_cast this
  rw [Td_eq x d m hNm]
  set y1 : ℝ := ((m - 1 : ℕ) : ℝ)
  set y0 : ℝ := ((m - 1 - N : ℕ) : ℝ)
  have hy1 : y1 = (m : ℝ) - 1 := by simp only [y1]; push_cast [show 1 ≤ m by omega]; ring
  have hy0 : y0 = (m : ℝ) - 1 - N := by
    simp only [y0]; rw [𝓮            (by omega), 𝓮            (by omega)]; push_cast; ring
  have hy0lo : x - 1 ≤ y0 := by rw [hy0]; linarith
  have hy1lo : x - 1 ≤ y1 := by rw [hy1]; linarith
  have hy1hi : y1 ≤ 3 * x := by rw [hy1]; linarith
  have hN0 : (0 : ℝ) ≤ N := by positivity
  have hy0hi : y0 ≤ 3 * x := by rw [hy0]; linarith
  have hL : 0 < 𝒜        x / 2 := by have := 𝒴            (by linarith : (1 : ℝ) < x); linarith
  have hbound : ∀ y : ℝ, x - 1 ≤ y → y ≤ 3 * x →
      |psi y d m - (if 𝒱           m d then y / (𝒞           d : ℝ) else 0)| ≤
        |K4| * (3 * x) * (𝒜        x / 2) ^ (-A) := by
    intro y hylo hyhi
    have h := hK4 y (by linarith) d m hd (by linarith)
    have hly : 𝒜        x / 2 ≤ 𝒜        y := half_log_le x y hx hylo
    have hr : 𝒜        y ^ (-A) ≤ (𝒜        x / 2) ^ (-A) :=
      𝒻                           hL hly (by linarith)
    have hy0' : 0 ≤ y := by linarith
    refine h.trans ?_
    calc K4 * y * 𝒜        y ^ (-A) ≤ |K4| * y * 𝒜        y ^ (-A) := by
          have : 0 ≤ y * 𝒜        y ^ (-A) := mul_nonneg hy0' (𝒶                (by linarith) _)
          nlinarith [le_abs_self K4]
      _ ≤ |K4| * (3 * x) * (𝒜        x / 2) ^ (-A) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hyhi (abs_nonneg _)) hr
            (𝒶                (by linarith) _) (by positivity)
  have b1 := hbound y1 hy1lo hy1hi
  have b0 := hbound y0 hy0lo hy0hi
  have hdiff : y1 - y0 = N := by rw [hy1, hy0]; ring
  have e : psi y1 d m - psi y0 d m - Ecop d m * N / (𝒞           d : ℝ) =
      (psi y1 d m - (if 𝒱           m d then y1 / (𝒞           d : ℝ) else 0)) -
      (psi y0 d m - (if 𝒱           m d then y0 / (𝒞           d : ℝ) else 0)) := by
    unfold Ecop
    split_ifs
    · rw [← hdiff]; ring
    · ring
  rw [e]
  exact (abs_sub _ _).trans (by linarith)
theorem sum_sigma_div_totient_le (x Q : ℝ) (hx : 2 ≤ x) (hQ0 : 0 ≤ Q) (hQx : Q ≤ x) :
    ∑ q ∈ Icc 1 ⌊Q⌋₊, (∑ d ∈ q.divisors, (d : ℝ)) / (𝒞           q : ℝ) ≤
      Q * ((1 + 𝒜        x) * (𝒰        1 * (1 + 𝒜        x / 𝒜        2))) := by
  set L := 𝒜        x
  set E := 𝒰        1 * (1 + L / 𝒜        2)
  have hL0 : 0 ≤ L := 𝒯               (by linarith)
  have hE0 : 0 ≤ E := by have := 𝒴            one_lt_two; positivity
  have hF : (⌊Q⌋₊ : ℝ) ≤ Q := 𝒦            hQ0
  calc _ ≤ ∑ q ∈ Icc 1 ⌊Q⌋₊, (1 + L) * E := by
        apply sum_le_sum; intro q hq
        have hq1 := (mem_Icc.mp hq).1
        have hqR : (0 : ℝ) < q := by exact_mod_cast hq1
        have hqx : (q : ℝ) ≤ x := le_trans (by exact_mod_cast (mem_Icc.mp hq).2) (hF.trans hQx)
        have h1 := sigma_le q hq1
        have h2 := inv_totient_le x q hq1 hqx
        have hlq : 𝒜        q ≤ L := 𝒢               hqR hqx
        have hlq0 : 0 ≤ 𝒜        q := 𝒯               (by exact_mod_cast hq1)
        rw [div_eq_mul_inv]
        calc (∑ d ∈ q.divisors, (d : ℝ)) * (𝒞           q : ℝ)⁻¹
            ≤ (q * (1 + 𝒜        q)) * (E / q) :=
              mul_le_mul h1 h2 (by positivity) (by positivity)
          _ = (1 + 𝒜        q) * E := by field_simp
          _ ≤ (1 + L) * E := mul_le_mul_of_nonneg_right (by linarith) hE0
    _ = (⌊Q⌋₊ : ℝ) * ((1 + L) * E) := by rw [sum_const, 𝓁           , nsmul_eq_mul]; simp
    _ ≤ Q * ((1 + L) * E) := mul_le_mul_of_nonneg_right hF (by positivity)
theorem local_expansion (A K4 : ℝ) (hA : 0 < A)
    (hK4 : ∀ x : ℝ, 2 ≤ x → ∀ k l : ℕ, 1 ≤ k → (k : ℝ) ≤ x →
      |psi x k l - (if 𝒱           l k then x / (𝒞           k : ℝ) else 0)| ≤
        K4 * x * 𝒜        x ^ (-A))
    (x : ℝ) (hx : 3 ≤ x) (Q : ℝ) (hQ1 : 1 ≤ Q) (hQx : Q ≤ x - 1) (m : ℕ) (hm : m ∈ mRange x) :
    |∑ n ∈ Icc 1 ⌊x⌋₊, LambdaQ Q n * Λ (m - n) - ⌊x⌋₊ * ∑ q ∈ Icc 1 ⌊Q⌋₊, gm m q| ≤
      2 * (|K4| * (3 * x) * (𝒜        x / 2) ^ (-A)) *
        (Q * ((1 + 𝒜        x) * (𝒰        1 * (1 + 𝒜        x / 𝒜        2)))) := by
  set δ := 2 * (|K4| * (3 * x) * (𝒜        x / 2) ^ (-A))
  have hδ : 0 ≤ δ := by
    have : 0 ≤ (𝒜        x / 2) ^ (-A) :=
      𝒶                (by have := 𝒯               (by linarith : (1 : ℝ) ≤ x); linarith) _
    have : 0 ≤ x := by linarith
    positivity
  set F := ⌊Q⌋₊
  have hF : (F : ℝ) ≤ Q := 𝒦            (by linarith)
  rw [sum_LambdaQ_mul_eq, mul_sum, ← sum_sub_distrib]
  have hterm : ∀ q ∈ Icc 1 F,
      |(μ q : ℝ) ^ 2 / (𝒞           q : ℝ) * ∑ d ∈ q.divisors, (d : ℝ) * (μ d : ℝ) * Td x d m -
        ⌊x⌋₊ * gm m q| ≤ δ * ((∑ d ∈ q.divisors, (d : ℝ)) / (𝒞           q : ℝ)) := by
    intro q hq
    have hq1 := (mem_Icc.mp hq).1
    have hφ : (1 : ℝ) ≤ 𝒞           q := by exact_mod_cast 𝓋.mpr               (by omega)
    have hμ : (μ q : ℝ) ^ 2 ≤ 1 := by
      have h' : |(μ q : ℝ)| ≤ 1 := by exact_mod_cast 𝒳                                    
      nlinarith [abs_nonneg (μ q : ℝ), sq_abs (μ q : ℝ)]
    have hc0 : 0 ≤ (μ q : ℝ) ^ 2 / (𝒞           q : ℝ) := by positivity
    have hc1 : (μ q : ℝ) ^ 2 / (𝒞           q : ℝ) ≤ 1 / (𝒞           q : ℝ) :=
      div_le_div_of_nonneg_right hμ (by linarith)
    have e : (μ q : ℝ) ^ 2 / (𝒞           q : ℝ) * ∑ d ∈ q.divisors, (d : ℝ) * (μ d : ℝ) * Td x d m -
        ⌊x⌋₊ * gm m q = (μ q : ℝ) ^ 2 / (𝒞           q : ℝ) * ∑ d ∈ q.divisors, (d : ℝ) * (μ d : ℝ) *
          (Td x d m - Ecop d m * ⌊x⌋₊ / (𝒞           d : ℝ)) := by
      unfold gm
      have : ∑ d ∈ q.divisors, (d : ℝ) * (μ d : ℝ) *
          (Td x d m - Ecop d m * ⌊x⌋₊ / (𝒞           d : ℝ)) =
          ∑ d ∈ q.divisors, (d : ℝ) * (μ d : ℝ) * Td x d m - ⌊x⌋₊ *
            ∑ d ∈ q.divisors, (d : ℝ) * (μ d : ℝ) * Ecop d m / (𝒞           d : ℝ) := by
        rw [mul_sum, ← sum_sub_distrib]; apply sum_congr rfl; intro d _; ring
      rw [this]; ring
    rw [e, abs_mul, abs_of_nonneg hc0]
    have hin : |∑ d ∈ q.divisors, (d : ℝ) * (μ d : ℝ) *
        (Td x d m - Ecop d m * ⌊x⌋₊ / (𝒞           d : ℝ))| ≤ δ * ∑ d ∈ q.divisors, (d : ℝ) := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      rw [mul_sum]; apply sum_le_sum; intro d hd
      have hd1 : 1 ≤ d := 𝒷                       hd
      have hdx : (d : ℝ) ≤ x - 1 := by
        have : (d : ℝ) ≤ q := by exact_mod_cast 𝔅              hd
        have : (q : ℝ) ≤ F := by exact_mod_cast (mem_Icc.mp hq).2
        linarith
      rw [abs_mul, abs_mul, 𝔞           ]
      have h1 : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast 𝒳                                    
      have h2 := abs_Td_sub_le A K4 hA hK4 x hx m hm d hd1 hdx
      have h3 : (0 : ℝ) ≤ d := by positivity
      calc (d : ℝ) * |(μ d : ℝ)| * |Td x d m - Ecop d m * ⌊x⌋₊ / (𝒞           d : ℝ)|
          ≤ (d : ℝ) * 1 * δ := mul_le_mul (mul_le_mul_of_nonneg_left h1 h3) h2 (abs_nonneg _)
            (by positivity)
        _ = δ * d := by ring
    calc (μ q : ℝ) ^ 2 / (𝒞           q : ℝ) * |_| ≤ 1 / (𝒞           q : ℝ) *
          (δ * ∑ d ∈ q.divisors, (d : ℝ)) := mul_le_mul hc1 hin (abs_nonneg _) (by positivity)
      _ = _ := by ring
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum hterm).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_sigma_div_totient_le x Q (by linarith) (by linarith)
    (by linarith)) hδ
end LeanLab.HeathBrown1985
end

-- module LeanLab.HeathBrown1985.MainTerm
noncomputable section
namespace LeanLab.HeathBrown1985
open Real Finset
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius
open scoped Classical
theorem per_m_bound (A K4 : ℝ) (hA : 0 < A)
    (hK4 : ∀ x : ℝ, 2 ≤ x → ∀ k l : ℕ, 1 ≤ k → (k : ℝ) ≤ x →
      |psi x k l - (if 𝒱           l k then x / (𝒞           k : ℝ) else 0)| ≤
        K4 * x * 𝒜        x ^ (-A))
    (x : ℝ) (hx : 3 ≤ x) (Q : ℝ) (hQ1 : 1 ≤ Q) (hQx : Q ≤ x - 1) (m : ℕ) (hm : m ∈ mRange x) :
    |∑ n ∈ Icc 1 ⌊x⌋₊, LambdaQ Q n * Λ (m - n) - x * singular m| ≤
      2 * (|K4| * (3 * x) * (𝒜        x / 2) ^ (-A)) *
        (Q * ((1 + 𝒜        x) * (𝒰        1 * (1 + 𝒜        x / 𝒜        2)))) + Q +
      x * (4 * ((6 + 2 * 𝒜        ⌊Q⌋₊) * (m.divisors.card : ℝ) ^ 2 / ⌊Q⌋₊)) := by
  have hloc := local_expansion A K4 hA hK4 x hx Q hQ1 hQx m hm
  have hm1 : 1 ≤ m := by simp only [mRange, mem_filter, mem_Icc] at hm; exact hm.1.1
  set F := ⌊Q⌋₊
  have hF1 : 1 ≤ F := 𝓆            (by exact_mod_cast hQ1)
  have hF : (F : ℝ) ≤ Q := 𝒦            (by linarith)
  have htail := abs_singular_sub_le m F hm1 hF1
  set S := ∑ n ∈ Icc 1 ⌊x⌋₊, LambdaQ Q n * Λ (m - n)
  set Mf := ∑ q ∈ Icc 1 F, gm m q
  have hMf : |Mf| ≤ Q := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum (fun q _ => abs_gm_le_one m q)).trans ?_
    rw [sum_const, 𝓁           , nsmul_eq_mul, mul_one, 𝔀                 ]
    exact hF
  have hx0 : 0 < x := by linarith
  have hN1 : |(⌊x⌋₊ : ℝ) - x| ≤ 1 := by
    rw [abs_le]
    constructor
    · linarith [𝓏                    x]
    · linarith [𝒦            hx0.le]
  have e : S - x * singular m = (S - ⌊x⌋₊ * Mf) + ((⌊x⌋₊ : ℝ) - x) * Mf +
      x * -(singular m - Mf) := by ring
  rw [e]
  have h2 : |((⌊x⌋₊ : ℝ) - x) * Mf| ≤ Q := by
    rw [abs_mul]
    calc |(⌊x⌋₊ : ℝ) - x| * |Mf| ≤ 1 * Q :=
          mul_le_mul hN1 hMf (abs_nonneg _) zero_le_one
      _ = Q := one_mul Q
  have h3 : |x * -(singular m - Mf)| ≤
      x * (4 * ((6 + 2 * 𝒜        F) * (m.divisors.card : ℝ) ^ 2 / F)) := by
    rw [abs_mul, abs_neg, abs_of_pos hx0]
    exact mul_le_mul_of_nonneg_left htail hx0.le
  calc _ ≤ |S - ⌊x⌋₊ * Mf + ((⌊x⌋₊ : ℝ) - x) * Mf| + |x * -(singular m - Mf)| := abs_add_le _ _
    _ ≤ |S - ⌊x⌋₊ * Mf| + |((⌊x⌋₊ : ℝ) - x) * Mf| + |x * -(singular m - Mf)| := by
        gcongr; exact abs_add_le _ _
    _ ≤ _ := by linarith
theorem sum_dsq_mRange_le (x : ℝ) (hx : 2 ≤ x) :
    ∑ m ∈ mRange x, (m.divisors.card : ℝ) ^ 2 ≤ 648 * x * 𝒜        x ^ 3 := by
  have hx0 : 0 < x := by linarith
  set N := ⌊3 * x⌋₊
  have hN : (N : ℝ) ≤ 3 * x := 𝒦            (by linarith)
  have hN1 : 1 ≤ N := 𝓆            (by push_cast; linarith)
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hl2 := 𝔪                 
  have hL2 : 𝒜        2 ≤ 𝒜        x := 𝒢               (by norm_num) hx
  have hl3 : 𝒜        3 ≤ 2 := by
    have := 𝓉                          (by norm_num : (0 : ℝ) < 3); linarith
  have hH : Hn N ≤ 6 * 𝒜        x := by
    refine (Hn_le N).trans ?_
    have : 𝒜        N ≤ 𝒜        3 + 𝒜        x := by
      rw [← 𝔛            (by norm_num) hx0.ne']
      exact 𝒢               (by linarith) hN
    linarith
  calc ∑ m ∈ mRange x, (m.divisors.card : ℝ) ^ 2 ≤ ∑ m ∈ Icc 1 N, (m.divisors.card : ℝ) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ ≤ N * Hn N ^ 3 := sum_sq_divisors_le N
    _ ≤ (3 * x) * (6 * 𝒜        x) ^ 3 :=
        mul_le_mul hN (pow_le_pow_left₀ (Hn_nonneg N) hH 3) (pow_nonneg (Hn_nonneg N) 3) (by positivity)
    _ = 648 * x * 𝒜        x ^ 3 := by ring
theorem delta_le (A B K4 x : ℝ) (hAB : A = 2 * B + 2) (hx : 2 ≤ x) :
    2 * (|K4| * (3 * x) * (𝒜        x / 2) ^ (-A)) *
        (𝒜        x ^ B * ((1 + 𝒜        x) * (𝒰        1 * (1 + 𝒜        x / 𝒜        2)))) ≤
      6 * |K4| * 2 ^ A * ((1 + 1 / 𝒜        2) * (2 * 𝒰        1 / 𝒜        2)) * x /
        𝒜        x ^ B := by
  set L := 𝒜        x
  set l2 := 𝒜        2
  have hl2 : 0 < l2 := 𝒴            one_lt_two
  have hL2 : l2 ≤ L := 𝒢               (by norm_num) hx
  have hL0 : 0 < L := by linarith
  have hx0 : 0 < x := by linarith
  have he := 𝓓            1
  have e1 : (L / 2) ^ (-A) = 2 ^ A * L ^ (-A) := by
    rw [𝓱             hL0.le (by norm_num), 𝓗             (by norm_num : (0 : ℝ) ≤ 2),
      div_inv_eq_mul, mul_comm]
  have e2 : L ^ (-A) * L ^ B * L ^ 2 = (L ^ B)⁻¹ := by
    rw [← 𝒸                 L 2, ← 𝓃             hL0, ← 𝓃             hL0, ← 𝓗             hL0.le]
    congr 1; rw [hAB]; push_cast; ring
  have h1L : 1 + L ≤ (1 + 1 / l2) * L := by
    have : 1 ≤ L / l2 := by rw [le_div_iff₀ hl2]; linarith
    have e : (1 + 1 / l2) * L = L + L / l2 := by field_simp
    linarith
  have hE : 𝒰        1 * (1 + L / l2) ≤ 2 * 𝒰        1 / l2 * L := by
    have : 1 ≤ L / l2 := by rw [le_div_iff₀ hl2]; linarith
    have e : 2 * 𝒰        1 / l2 * L = 𝒰        1 * (L / l2 + L / l2) := by ring
    rw [e]; exact mul_le_mul_of_nonneg_left (by linarith) he.le
  have hprod : (1 + L) * (𝒰        1 * (1 + L / l2)) ≤
      ((1 + 1 / l2) * (2 * 𝒰        1 / l2)) * L ^ 2 := by
    have := mul_le_mul h1L hE (by positivity) (by positivity)
    calc _ ≤ (1 + 1 / l2) * L * (2 * 𝒰        1 / l2 * L) := this
      _ = _ := by ring
  have hQ0 : 0 < L ^ B := 𝒲                    hL0 _
  have hc : 0 ≤ 2 * (|K4| * (3 * x) * (2 ^ A * L ^ (-A))) * L ^ B := by positivity
  rw [e1]
  calc 2 * (|K4| * (3 * x) * (2 ^ A * L ^ (-A))) *
        (L ^ B * ((1 + L) * (𝒰        1 * (1 + L / l2))))
      = 2 * (|K4| * (3 * x) * (2 ^ A * L ^ (-A))) * L ^ B *
        ((1 + L) * (𝒰        1 * (1 + L / l2))) := by ring
    _ ≤ 2 * (|K4| * (3 * x) * (2 ^ A * L ^ (-A))) * L ^ B *
        (((1 + 1 / l2) * (2 * 𝒰        1 / l2)) * L ^ 2) := mul_le_mul_of_nonneg_left hprod hc
    _ = 6 * |K4| * 2 ^ A * ((1 + 1 / l2) * (2 * 𝒰        1 / l2)) * x *
        (L ^ (-A) * L ^ B * L ^ 2) := by ring
    _ = _ := by rw [e2]; ring
theorem tailterm_le (B x : ℝ) (hB : 0 < B) (hx : 2 ≤ x) (hQ1 : 1 ≤ 𝒜        x ^ B) (D : ℝ)
    (hD : 0 ≤ D) :
    x * (4 * ((6 + 2 * 𝒜        ⌊𝒜        x ^ B⌋₊) * D / ⌊𝒜        x ^ B⌋₊)) ≤
      8 * (6 / 𝒜        2 + 2 * B) * x * 𝒜        x * D / 𝒜        x ^ B := by
  set L := 𝒜        x
  set Q := L ^ B
  set F := ⌊Q⌋₊
  set l2 := 𝒜        2
  have hl2 : 0 < l2 := 𝒴            one_lt_two
  have hL2 : l2 ≤ L := 𝒢               (by norm_num) hx
  have hL0 : 0 < L := by linarith
  have hx0 : 0 < x := by linarith
  have hQ0 : 0 < Q := by linarith
  have hF1 : 1 ≤ F := 𝓆            (by exact_mod_cast hQ1)
  have hFR : (1 : ℝ) ≤ F := by exact_mod_cast hF1
  have hFQ : (F : ℝ) ≤ Q := 𝒦            hQ0.le
  have hQF : Q ≤ 2 * F := by
    have := 𝓏                    Q
    linarith
  have hlogF : 𝒜        F ≤ B * L := by
    have h1 : 𝒜        F ≤ 𝒜        Q := 𝒢               (by linarith) hFQ
    have h2 : 𝒜        Q = B * 𝒜        L := 𝔩             hL0 B
    have h3 : 𝒜        L ≤ L := by have := 𝓉                          hL0; linarith
    have : B * 𝒜        L ≤ B * L := mul_le_mul_of_nonneg_left h3 hB.le
    linarith
  have hlogF0 : 0 ≤ 𝒜        F := 𝒯               hFR
  have h6 : 6 + 2 * 𝒜        F ≤ (6 / l2 + 2 * B) * L := by
    have : 6 ≤ 6 / l2 * L := by rw [div_mul_eq_mul_div, le_div_iff₀ hl2]; nlinarith
    nlinarith
  have hA0 : 0 ≤ (6 + 2 * 𝒜        F) * D := by positivity
  have hstep : (6 + 2 * 𝒜        F) * D / F ≤ 2 * ((6 / l2 + 2 * B) * L * D) / Q := by
    rw [div_le_div_iff₀ (by linarith) hQ0]
    have := mul_le_mul_of_nonneg_right h6 hD
    nlinarith
  calc x * (4 * ((6 + 2 * 𝒜        F) * D / F))
      ≤ x * (4 * (2 * ((6 / l2 + 2 * B) * L * D) / Q)) := by gcongr
    _ = _ := by ring
theorem mainTerm_large (B : ℝ) (hB : 0 < B) (K4 : ℝ)
    (hK4 : ∀ x : ℝ, 2 ≤ x → ∀ k l : ℕ, 1 ≤ k → (k : ℝ) ≤ x →
      |psi x k l - (if 𝒱           l k then x / (𝒞           k : ℝ) else 0)| ≤
        K4 * x * 𝒜        x ^ (-(2 * B + 2))) :
    ∃ K : ℝ, ∀ x : ℝ, 3 ≤ x → 1 ≤ 𝒜        x → (𝒜        x ^ B) ^ 2 ≤ x →
      ∑ m ∈ mRange x, |∑ n ∈ Icc 1 ⌊x⌋₊, LambdaQ (𝒜        x ^ B) n * Λ (m - n) -
        x * singular m| ≤ K * x ^ 2 * 𝒜        x ^ 4 / 𝒜        x ^ B := by
  set c1 := 6 * |K4| * 2 ^ (2 * B + 2) * ((1 + 1 / 𝒜        2) * (2 * 𝒰        1 / 𝒜        2))
  set c3 := 8 * (6 / 𝒜        2 + 2 * B)
  have hl2 : 0 < 𝒜        2 := 𝒴            one_lt_two
  have hc1 : 0 ≤ c1 := by positivity
  have hc3 : 0 ≤ c3 := by positivity
  refine ⟨3 * (c1 + 1) + 648 * c3, fun x hx hL1 hQx => ?_⟩
  set L := 𝒜        x
  set Q := L ^ B
  have hx0 : 0 < x := by linarith
  have hL0 : 0 < L := by linarith
  have hQ1 : 1 ≤ Q := 𝔎                hL1 hB.le
  have hQ0 : 0 < Q := by linarith
  have hQx1 : Q ≤ x - 1 := by
    by_contra h
    have h' : x - 1 < Q := lt_of_not_ge h
    nlinarith
  have hQxQ : Q ≤ x / Q := by rw [le_div_iff₀ hQ0]; nlinarith
  have hper : ∀ m ∈ mRange x, |∑ n ∈ Icc 1 ⌊x⌋₊, LambdaQ Q n * Λ (m - n) - x * singular m| ≤
      (c1 + 1) * (x / Q) + c3 * x * L / Q * (m.divisors.card : ℝ) ^ 2 := by
    intro m hm
    have h := per_m_bound (2 * B + 2) K4 (by linarith) hK4 x hx Q hQ1 hQx1 m hm
    have hd := delta_le (2 * B + 2) B K4 x rfl (by linarith)
    have ht := tailterm_le B x hB (by linarith) hQ1 ((m.divisors.card : ℝ) ^ 2) (by positivity)
    have e1 : c1 * x / Q = c1 * (x / Q) := by ring
    have e3 : c3 * x * L * (m.divisors.card : ℝ) ^ 2 / Q =
        c3 * x * L / Q * (m.divisors.card : ℝ) ^ 2 := by ring
    linarith
  refine (sum_le_sum hper).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
  have hcard := card_mRange_le x hx0.le
  have hdsq := sum_dsq_mRange_le x (by linarith)
  have hL4 : 1 ≤ L ^ 4 := one_le_pow₀ hL1
  have hxQ : 0 ≤ x / Q := by positivity
  have hcx : 0 ≤ c3 * x * L / Q := by positivity
  calc (#(mRange x) : ℝ) * ((c1 + 1) * (x / Q)) + c3 * x * L / Q *
        ∑ m ∈ mRange x, (m.divisors.card : ℝ) ^ 2
      ≤ 3 * x * ((c1 + 1) * (x / Q)) + c3 * x * L / Q * (648 * x * L ^ 3) := by
        gcongr
    _ = (3 * (c1 + 1) * 1 + 648 * c3 * L ^ 4) * (x ^ 2 / Q) := by ring
    _ ≤ (3 * (c1 + 1) * L ^ 4 + 648 * c3 * L ^ 4) * (x ^ 2 / Q) := by
        gcongr
    _ = _ := by ring
theorem abs_singular_le (m : ℕ) (hm : 1 ≤ m) :
    |singular m| ≤ 1 + 24 * (m.divisors.card : ℝ) ^ 2 := by
  have h := abs_singular_sub_le m 1 hm le_rfl
  have e : ∑ q ∈ Icc 1 1, gm m q = 1 := by simp [gm_one]
  rw [e] at h
  simp only [𝕐           , Ğ           , div_one] at h
  have := abs_sub_abs_le_abs_sub (singular m) 1
  rw [abs_one] at this
  nlinarith
theorem per_m_crude (B x : ℝ) (hx : 2 ≤ x) (m : ℕ) (hm : m ∈ mRange x) :
    |∑ n ∈ Icc 1 ⌊x⌋₊, LambdaQ (𝒜        x ^ B) n * Λ (m - n) - x * singular m| ≤
      x * (𝒜        x ^ B) ^ 3 * 𝒜        (3 * x) + x * (1 + 216 * x ^ 2) := by
  simp only [mRange, mem_filter, mem_Icc] at hm
  obtain ⟨⟨hm1, hm3⟩, _⟩ := hm
  have hx0 : 0 < x := by linarith
  have hL0 : 0 ≤ 𝒜        x := 𝒯               (by linarith)
  set Q := 𝒜        x ^ B
  have hQ0 : 0 ≤ Q := 𝒶                hL0 _
  have hmR : (m : ℝ) ≤ 3 * x := le_trans (by exact_mod_cast hm3) (𝒦            (by linarith))
  have hl3 : 0 ≤ 𝒜        (3 * x) := 𝒯               (by linarith)
  have hS : |∑ n ∈ Icc 1 ⌊x⌋₊, LambdaQ Q n * Λ (m - n)| ≤ x * Q ^ 3 * 𝒜        (3 * x) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hpt : ∀ n ∈ Icc 1 ⌊x⌋₊, |LambdaQ Q n * Λ (m - n)| ≤ Q ^ 3 * 𝒜        (3 * x) := by
      intro n _
      rw [abs_mul, abs_of_nonneg 𝒬                                    ]
      exact mul_le_mul (abs_LambdaQ_le_cube Q hQ0 n)
        (vonMangoldt_le_log_of_le _ _ (by linarith)
          (le_trans (by exact_mod_cast 𝓾          m n) hmR))
        𝒬                                     (by positivity)
    refine (sum_le_sum hpt).trans ?_
    rw [sum_const, nsmul_eq_mul, 𝓁           , 𝔀                 , ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (𝒦            hx0.le)
      (by positivity)) hl3
  have hsing := abs_singular_le m hm1
  have hd : (m.divisors.card : ℝ) ≤ 3 * x :=
    le_trans (by exact_mod_cast 𝔗                         m) hmR
  have hd0 : (0 : ℝ) ≤ m.divisors.card := by positivity
  have hsing' : |singular m| ≤ 1 + 216 * x ^ 2 := by nlinarith
  calc _ ≤ |∑ n ∈ Icc 1 ⌊x⌋₊, LambdaQ Q n * Λ (m - n)| + |x * singular m| := abs_sub _ _
    _ ≤ _ := by
        rw [abs_mul, abs_of_pos hx0]
        have := mul_le_mul_of_nonneg_left hsing' hx0.le
        linarith
theorem mainTerm_small (B : ℝ) (hB : 0 < B) (X1 : ℝ) (hX1 : 3 ≤ X1) :
    ∃ K : ℝ, ∀ x : ℝ, 2 ≤ x → x ≤ X1 →
      ∑ m ∈ mRange x, |∑ n ∈ Icc 1 ⌊x⌋₊, LambdaQ (𝒜        x ^ B) n * Λ (m - n) -
        x * singular m| ≤ K * x ^ 2 * 𝒜        x ^ 4 / 𝒜        x ^ B := by
  set LX := 𝒜        X1
  set l2 := 𝒜        2
  have hl2 : 0 < l2 := 𝒴            one_lt_two
  have hLX : l2 ≤ LX := 𝒢               (by norm_num) (by linarith)
  have hLX0 : 0 < LX := by linarith
  set C0 := X1 * (LX ^ B) ^ 3 * 𝒜        (3 * X1) + X1 * (1 + 216 * X1 ^ 2)
  have hC0 : 0 ≤ C0 := by
    have : 0 ≤ 𝒜        (3 * X1) := 𝒯               (by linarith)
    have : 0 ≤ LX ^ B := 𝒶                hLX0.le _
    positivity
  have hLXB : 0 < LX ^ B := 𝒲                    hLX0 _
  refine ⟨3 * X1 * C0 * LX ^ B / (4 * l2 ^ 4), fun x hx hxX => ?_⟩
  have hx0 : 0 < x := by linarith
  set L := 𝒜        x
  have hL2 : l2 ≤ L := 𝒢               (by norm_num) hx
  have hL0 : 0 < L := by linarith
  have hLLX : L ≤ LX := 𝒢               hx0 hxX
  have hQ : L ^ B ≤ LX ^ B := 𝒹                 hL0.le hLLX hB.le
  have hQ0 : 0 < L ^ B := 𝒲                    hL0 _
  have hper : ∀ m ∈ mRange x, |∑ n ∈ Icc 1 ⌊x⌋₊, LambdaQ (L ^ B) n * Λ (m - n) -
      x * singular m| ≤ C0 := by
    intro m hm
    refine (per_m_crude B x hx m hm).trans ?_
    have h3 : 𝒜        (3 * x) ≤ 𝒜        (3 * X1) := 𝒢               (by linarith) (by linarith)
    have h3' : 0 ≤ 𝒜        (3 * x) := 𝒯               (by linarith)
    have hQ3 : (L ^ B) ^ 3 ≤ (LX ^ B) ^ 3 := pow_le_pow_left₀ hQ0.le hQ 3
    have a1 : x * (L ^ B) ^ 3 * 𝒜        (3 * x) ≤ X1 * (LX ^ B) ^ 3 * 𝒜        (3 * X1) := by
      apply mul_le_mul (mul_le_mul hxX hQ3 (by positivity) (by linarith)) h3 h3'
        (by positivity)
    have a2 : x * (1 + 216 * x ^ 2) ≤ X1 * (1 + 216 * X1 ^ 2) := by
      apply mul_le_mul hxX _ (by positivity) (by linarith)
      nlinarith
    simp only [C0]; linarith
  refine (sum_le_sum hper).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have hcard := card_mRange_le x hx0.le
  have h1 : (#(mRange x) : ℝ) * C0 ≤ 3 * X1 * C0 :=
    mul_le_mul_of_nonneg_right (hcard.trans (by linarith)) hC0
  refine h1.trans ?_
  have hL4 : l2 ^ 4 ≤ L ^ 4 := pow_le_pow_left₀ hl2.le hL2 4
  have hfac : 1 ≤ LX ^ B / (4 * l2 ^ 4) * (x ^ 2 * L ^ 4 / L ^ B) := by
    rw [div_mul_div_comm, le_div_iff₀ (by positivity), one_mul]
    have hx2 : 4 ≤ x ^ 2 := by nlinarith
    have := mul_le_mul hx2 hL4 (by positivity) (by positivity)
    calc 4 * l2 ^ 4 * L ^ B ≤ x ^ 2 * L ^ 4 * L ^ B :=
          mul_le_mul_of_nonneg_right (by linarith) hQ0.le
      _ ≤ x ^ 2 * L ^ 4 * LX ^ B := mul_le_mul_of_nonneg_left hQ (by positivity)
      _ = LX ^ B * (x ^ 2 * L ^ 4) := by ring
  have h3X : 0 ≤ 3 * X1 * C0 := by positivity
  calc 3 * X1 * C0 = 3 * X1 * C0 * 1 := by ring
    _ ≤ 3 * X1 * C0 * (LX ^ B / (4 * l2 ^ 4) * (x ^ 2 * L ^ 4 / L ^ B)) :=
        mul_le_mul_of_nonneg_left hfac h3X
    _ = _ := by ring
theorem mainTerm4_of_bound2_4 (h4 : Bound2_4) : MainTerm4 := by
  intro B hB
  obtain ⟨K4, hK4⟩ := h4 (2 * B + 2) (by linarith)
  obtain ⟨Kl, hKl⟩ := mainTerm_large B hB K4 hK4
  obtain ⟨KP, hKP⟩ := log_rpow_le_sqrt (2 * B) (by linarith)
  set X1 := max 3 (KP ^ 2)
  have hX1 : 3 ≤ X1 := le_max_left _ _
  obtain ⟨Ks, hKs⟩ := mainTerm_small B hB X1 hX1
  refine ⟨max Kl Ks, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hL0 : 0 < 𝒜        x := 𝒴            (by linarith)
  have hR0 : 0 ≤ x ^ 2 * 𝒜        x ^ 4 / 𝒜        x ^ B := by
    have := 𝒲                    hL0 B
    positivity
  rcases le_or_gt X1 x with h | h
  · have hx3 : 3 ≤ x := hX1.trans h
    have hL1 : 1 ≤ 𝒜        x := by
      rw [← 𝕍            1]
      exact 𝒢               (𝓓            1) (by have := 𝕟                 ; linarith)
    have hQx : (𝒜        x ^ B) ^ 2 ≤ x := by
      rw [← 𝒸                , ← 𝓀             hL0.le]
      have h1 := hKP x hx
      have hKPx : KP ≤ 𝒪         x :=
        (le_abs_self KP).trans (ĥ                ((le_max_right _ _).trans h))
      have hs0 := 𝔘                x
      have hsq : 𝒪         x * 𝒪         x = x := 𝓬                  hx0.le
      have e : B * ((2 : ℕ) : ℝ) = 2 * B := by push_cast; ring
      rw [e]
      nlinarith
    refine (hKl x hx3 hL1 hQx).trans ?_
    have : Kl * x ^ 2 * 𝒜        x ^ 4 / 𝒜        x ^ B =
        Kl * (x ^ 2 * 𝒜        x ^ 4 / 𝒜        x ^ B) := by ring
    rw [this, show max Kl Ks * x ^ 2 * 𝒜        x ^ 4 / 𝒜        x ^ B =
        max Kl Ks * (x ^ 2 * 𝒜        x ^ 4 / 𝒜        x ^ B) by ring]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hR0
  · refine (hKs x hx h.le).trans ?_
    have : Ks * x ^ 2 * 𝒜        x ^ 4 / 𝒜        x ^ B =
        Ks * (x ^ 2 * 𝒜        x ^ 4 / 𝒜        x ^ B) := by ring
    rw [this, show max Kl Ks * x ^ 2 * 𝒜        x ^ 4 / 𝒜        x ^ B =
        max Kl Ks * (x ^ 2 * 𝒜        x ^ 4 / 𝒜        x ^ B) by ring]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hR0
theorem mainTerm4_of_siegelWalfisz (hSW : SiegelWalfisz) : MainTerm4 :=
  mainTerm4_of_bound2_4 (bound2_4_of hSW)
theorem theorem1_of_sigma3 (h3 : BoundSigma3) (hSW : SiegelWalfisz) : Theorem1 :=
  theorem1_of h3 (mainTerm4_of_siegelWalfisz hSW) hSW
end LeanLab.HeathBrown1985
end

-- module LeanLab.HeathBrown1985.Sigma3Weighted
noncomputable section
namespace LeanLab.HeathBrown1985
open Finset
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius
open scoped Classical
theorem abel_identity (c : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
    ∑ n ∈ Ioc a b, (n : ℝ) * c n =
      b * ∑ n ∈ Ioc a b, c n - ∑ t ∈ Ico a b, ∑ n ∈ Ioc a t, c n := by
  induction b, hab using 𝕸                with
  | base => simp
  | succ b hab ih =>
    rw [sum_Ioc_succ_top (by omega), sum_Ioc_succ_top (by omega), sum_Ico_succ_top hab, ih]
    push_cast
    ring
theorem abel_bound (c : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) (E : ℝ)
    (hE : ∀ t, a ≤ t → t ≤ b → |∑ n ∈ Ioc a t, c n| ≤ E) :
    |∑ n ∈ Ioc a b, (n : ℝ) * c n| ≤ 2 * b * E := by
  rw [abel_identity c a b hab]
  have hE0 : 0 ≤ E := (abs_nonneg _).trans (hE a le_rfl hab)
  have h1 : |(b : ℝ) * ∑ n ∈ Ioc a b, c n| ≤ b * E := by
    rw [abs_mul, 𝔞           ]
    exact mul_le_mul_of_nonneg_left (hE b hab le_rfl) (by positivity)
  have h2 : |∑ t ∈ Ico a b, ∑ n ∈ Ioc a t, c n| ≤ b * E := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ t ∈ Ico a b, |∑ n ∈ Ioc a t, c n| ≤ ∑ t ∈ Ico a b, E :=
          sum_le_sum fun t ht => by
            rw [mem_Ico] at ht; exact hE t ht.1 ht.2.le
      _ = (b - a : ℕ) * E := by simp
      _ ≤ b * E := by
          apply mul_le_mul_of_nonneg_right _ hE0
          exact_mod_cast 𝓾          b a
  calc _ ≤ |(b : ℝ) * ∑ n ∈ Ioc a b, c n| + |∑ t ∈ Ico a b, ∑ n ∈ Ioc a t, c n| :=
        abs_sub _ _
    _ ≤ b * E + b * E := add_le_add h1 h2
    _ = 2 * b * E := by ring
theorem convex_eq_Ioc (S : Finset ℕ) (hne : S.Nonempty) (h0 : ∀ n ∈ S, 1 ≤ n)
    (hconv : ∀ n₁ ∈ S, ∀ n₃ ∈ S, ∀ n₂, n₁ ≤ n₂ → n₂ ≤ n₃ → n₂ ∈ S) :
    S = Ioc (S.min' hne - 1) (S.max' hne) := by
  have hmin1 := h0 _ (S.min'_mem hne)
  ext n
  rw [mem_Ioc]
  constructor
  · intro hn
    have := S.min'_le n hn
    exact ⟨by omega, S.le_max' n hn⟩
  · rintro ⟨h1, h2⟩
    exact hconv _ (S.min'_mem hne) _ (S.max'_mem hne) n (by omega) h2
theorem sigma3_sq_le_weighted (x Q : ℝ) :
    Sigma3 x Q ^ 2 ≤
      (∑ m ∈ mRange x, ∑ n ∈ Icc 1 ⌊3 * x⌋₊, Λ n ^ 2 / n) *
        ∑ m ∈ mRange x, ∑ n ∈ Icc 1 ⌊3 * x⌋₊,
          (n : ℝ) * T3 ⌊Q⌋₊ ⌊x / Q ^ 2⌋₊ ⌊3 * x⌋₊ (fm x Q m) n ^ 2 := by
  set N := ⌊3 * x⌋₊
  set T := fun p : ℕ × ℕ => T3 ⌊Q⌋₊ ⌊x / Q ^ 2⌋₊ N (fm x Q p.1) p.2
  have h1 : Sigma3 x Q ≤ ∑ p ∈ mRange x ×ˢ Icc 1 N, Λ p.2 * |T p| := by
    rw [sum_product]
    unfold Sigma3
    exact sum_le_sum fun m _ => abs_S3_le _ _ _ _
  have h0 : 0 ≤ Sigma3 x Q := sum_nonneg (fun _ _ => abs_nonneg _)
  have hrw : ∑ p ∈ mRange x ×ˢ Icc 1 N, Λ p.2 * |T p| =
      ∑ p ∈ mRange x ×ˢ Icc 1 N, (Λ p.2 / √(p.2 : ℝ)) * |√(p.2 : ℝ) * T p| := by
    apply sum_congr rfl
    intro p hp
    have hn : (1 : ℝ) ≤ p.2 := by
      have := (mem_Icc.mp (mem_product.mp hp).2).1; exact_mod_cast this
    have hs : 0 < √(p.2 : ℝ) := 𝔨.mpr             (by linarith)
    rw [abs_mul, abs_of_pos hs]
    field_simp
  have h2 := cauchy_abs (mRange x ×ˢ Icc 1 N) (fun p => Λ p.2 / √(p.2 : ℝ))
    (fun p => √(p.2 : ℝ) * T p)
  have e1 : ∑ p ∈ mRange x ×ˢ Icc 1 N, (Λ p.2 / √(p.2 : ℝ)) ^ 2 =
      ∑ p ∈ mRange x ×ˢ Icc 1 N, Λ p.2 ^ 2 / p.2 := by
    apply sum_congr rfl
    intro p _
    rw [div_pow, 𝔄            (by positivity)]
  have e2 : ∑ p ∈ mRange x ×ˢ Icc 1 N, (√(p.2 : ℝ) * T p) ^ 2 =
      ∑ p ∈ mRange x ×ˢ Icc 1 N, (p.2 : ℝ) * T p ^ 2 := by
    apply sum_congr rfl
    intro p _
    rw [mul_pow, 𝔄            (by positivity)]
  rw [e1, e2] at h2
  rw [hrw] at h1
  have := (pow_le_pow_left₀ h0 h1 2).trans h2
  rw [sum_product, sum_product] at this
  exact this
theorem card_mRange_le_floor (x : ℝ) : ((mRange x).card : ℝ) ≤ ⌊3 * x⌋₊ := by
  have : (mRange x).card ≤ ⌊3 * x⌋₊ := (card_filter_le _ _).trans (by simp)
  exact_mod_cast this
theorem lambda_factor_le (x : ℝ) :
    ∑ m ∈ mRange x, ∑ n ∈ Icc 1 ⌊3 * x⌋₊, Λ n ^ 2 / n ≤
      ⌊3 * x⌋₊ * (𝒜        ⌊3 * x⌋₊ ^ 2 * (1 + 𝒜        ⌊3 * x⌋₊)) := by
  set N := ⌊3 * x⌋₊
  have hinner : ∑ n ∈ Icc 1 N, Λ n ^ 2 / n ≤ 𝒜        N ^ 2 * (1 + 𝒜        N) := by
    calc ∑ n ∈ Icc 1 N, Λ n ^ 2 / n ≤ ∑ n ∈ Icc 1 N, 𝒜        N ^ 2 * (n : ℝ)⁻¹ := by
          apply sum_le_sum
          intro n hn
          rw [mem_Icc] at hn
          have hl : Λ n ≤ 𝒜        N :=
            𝒽.trans                                    
              (𝒢               (by exact_mod_cast hn.1) (by exact_mod_cast hn.2))
          have hl0 : 0 ≤ Λ n := 𝒬                                    
          rw [div_eq_mul_inv]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact pow_le_pow_left₀ hl0 hl 2
      _ = 𝒜        N ^ 2 * ∑ n ∈ Icc 1 N, (n : ℝ)⁻¹ := by rw [mul_sum]
      _ ≤ 𝒜        N ^ 2 * (1 + 𝒜        N) :=
          mul_le_mul_of_nonneg_left (sum_inv_Icc_le_log N) (by positivity)
  calc ∑ m ∈ mRange x, ∑ n ∈ Icc 1 N, Λ n ^ 2 / n
      ≤ ∑ m ∈ mRange x, 𝒜        N ^ 2 * (1 + 𝒜        N) := sum_le_sum fun _ _ => hinner
    _ = (mRange x).card * (𝒜        N ^ 2 * (1 + 𝒜        N)) := by simp
    _ ≤ N * (𝒜        N ^ 2 * (1 + 𝒜        N)) := by
        apply mul_le_mul_of_nonneg_right (card_mRange_le_floor x)
        have : 0 ≤ 𝒜        N := 𝔁                       N
        positivity
def gT (U V N : ℕ) (f : ℕ → ℝ) (n r : ℕ) : ℝ :=
  if U < r ∧ V < n ∧ r * n ≤ N then dr U r * f (r * n) else 0
def Xr (x Q : ℝ) (r₁ r₂ : ℕ) : ℝ :=
  ∑ m ∈ mRange x, ∑ n ∈ Icc 1 ⌊3 * x⌋₊,
    (n : ℝ) * gT ⌊Q⌋₊ ⌊x / Q ^ 2⌋₊ ⌊3 * x⌋₊ (fm x Q m) n r₁ *
      gT ⌊Q⌋₊ ⌊x / Q ^ 2⌋₊ ⌊3 * x⌋₊ (fm x Q m) n r₂
theorem swap4 {α β γ δ : Type*} (s : Finset α) (t : Finset β) (u : Finset γ) (v : Finset δ)
    (F : α → β → γ → δ → ℝ) :
    ∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, ∑ d ∈ v, F a b c d =
      ∑ c ∈ u, ∑ d ∈ v, ∑ a ∈ s, ∑ b ∈ t, F a b c d := by
  calc ∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, ∑ d ∈ v, F a b c d
      = ∑ a ∈ s, ∑ c ∈ u, ∑ d ∈ v, ∑ b ∈ t, F a b c d :=
        sum_congr rfl fun a _ => (sum_comm).trans (sum_congr rfl fun c _ => sum_comm)
    _ = ∑ c ∈ u, ∑ a ∈ s, ∑ d ∈ v, ∑ b ∈ t, F a b c d := sum_comm
    _ = ∑ c ∈ u, ∑ d ∈ v, ∑ a ∈ s, ∑ b ∈ t, F a b c d :=
        sum_congr rfl fun c _ => sum_comm
theorem sum_nT_sq_eq (x Q : ℝ) :
    ∑ m ∈ mRange x, ∑ n ∈ Icc 1 ⌊3 * x⌋₊,
        (n : ℝ) * T3 ⌊Q⌋₊ ⌊x / Q ^ 2⌋₊ ⌊3 * x⌋₊ (fm x Q m) n ^ 2 =
      ∑ r₁ ∈ Icc 1 ⌊3 * x⌋₊, ∑ r₂ ∈ Icc 1 ⌊3 * x⌋₊, Xr x Q r₁ r₂ := by
  have hT : ∀ m n, T3 ⌊Q⌋₊ ⌊x / Q ^ 2⌋₊ ⌊3 * x⌋₊ (fm x Q m) n =
      ∑ r ∈ Icc 1 ⌊3 * x⌋₊, gT ⌊Q⌋₊ ⌊x / Q ^ 2⌋₊ ⌊3 * x⌋₊ (fm x Q m) n r := fun m n => rfl
  simp_rw [hT, sq, sum_mul_sum, mul_sum]
  unfold Xr
  rw [swap4]
  apply sum_congr rfl; intro r₁ _
  apply sum_congr rfl; intro r₂ _
  apply sum_congr rfl; intro m _
  apply sum_congr rfl; intro n _
  ring
theorem Xr_eq_zero (x Q : ℝ) (hx : 0 < x) (hQ : 0 < Q) (r₁ r₂ : ℕ)
    (h : ¬ ((⌊Q⌋₊ < r₁ ∧ (r₁ : ℝ) < 3 * Q ^ 2) ∧ (⌊Q⌋₊ < r₂ ∧ (r₂ : ℝ) < 3 * Q ^ 2))) :
    Xr x Q r₁ r₂ = 0 := by
  unfold Xr
  apply sum_eq_zero; intro m _
  apply sum_eq_zero; intro n _
  unfold gT
  by_cases h1 : ⌊Q⌋₊ < r₁ ∧ ⌊x / Q ^ 2⌋₊ < n ∧ r₁ * n ≤ ⌊3 * x⌋₊
  · by_cases h2 : ⌊Q⌋₊ < r₂ ∧ ⌊x / Q ^ 2⌋₊ < n ∧ r₂ * n ≤ ⌊3 * x⌋₊
    · exfalso; apply h
      exact ⟨⟨h1.1, S3_term_support x Q hx hQ r₁ n h1.2.1 h1.2.2⟩,
        ⟨h2.1, S3_term_support x Q hx hQ r₂ n h2.2.1 h2.2.2⟩⟩
    · rw [if_neg h2]; ring
  · rw [if_neg h1]; ring
theorem Xr_symm (x Q : ℝ) (r₁ r₂ : ℕ) : Xr x Q r₁ r₂ = Xr x Q r₂ r₁ := by
  unfold Xr
  apply sum_congr rfl; intro m _
  apply sum_congr rfl; intro n _
  ring
theorem fm_ne_zero_lt {x Q : ℝ} {m k : ℕ} (h : fm x Q m k ≠ 0) (hm : m ∈ mRange x) :
    (k : ℝ) < 3 * x := by
  unfold fm at h
  split_ifs at h with hc
  · have hm' := (mem_filter.mp hm).1
    rw [mem_Icc] at hm'
    have hx : (0 : ℝ) ≤ 3 * x := by
      by_contra hneg; push Not at hneg
      have : ⌊3 * x⌋₊ = 0 := 𝕩.mpr                 (by linarith)
      omega
    have : (m : ℝ) ≤ 3 * x := (𝔤.mpr           hm'.2).trans (𝒦            hx)
    have : (k : ℝ) < m := by exact_mod_cast hc.2
    linarith
  · exact absurd rfl h
theorem Xr_diag_le (x Q : ℝ) (hx : 1 ≤ x) (r : ℕ) (hr : 1 ≤ r) (hrx : (r : ℝ) ≤ x) :
    Xr x Q r r ≤ dr ⌊Q⌋₊ r ^ 2 * (3 * x / r) * (2 * x / r * ∑ k ∈ Icc 1 ⌊x⌋₊, DeltaQ Q k ^ 2) := by
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  have hterm : ∀ m ∈ mRange x, ∀ n ∈ Icc 1 ⌊3 * x⌋₊,
      (n : ℝ) * gT ⌊Q⌋₊ ⌊x / Q ^ 2⌋₊ ⌊3 * x⌋₊ (fm x Q m) n r *
        gT ⌊Q⌋₊ ⌊x / Q ^ 2⌋₊ ⌊3 * x⌋₊ (fm x Q m) n r ≤
      dr ⌊Q⌋₊ r ^ 2 * (3 * x / r) * fm x Q m (r * n) ^ 2 := by
    intro m hm n _
    unfold gT
    split_ifs with h
    · by_cases hf : fm x Q m (r * n) = 0
      · rw [hf]; simp
      · have hlt := fm_ne_zero_lt hf hm
        push_cast at hlt
        have hn : (n : ℝ) ≤ 3 * x / r := by
          rw [le_div_iff₀ hrpos]; linarith
        have e : (n : ℝ) * (dr ⌊Q⌋₊ r * fm x Q m (r * n)) * (dr ⌊Q⌋₊ r * fm x Q m (r * n)) =
            n * (dr ⌊Q⌋₊ r ^ 2 * fm x Q m (r * n) ^ 2) := by ring
        rw [e]
        have h0 : 0 ≤ dr ⌊Q⌋₊ r ^ 2 * fm x Q m (r * n) ^ 2 := by positivity
        nlinarith
    · simp only [mul_zero, zero_mul]
      positivity
  calc Xr x Q r r ≤ ∑ m ∈ mRange x, ∑ n ∈ Icc 1 ⌊3 * x⌋₊,
        dr ⌊Q⌋₊ r ^ 2 * (3 * x / r) * fm x Q m (r * n) ^ 2 :=
        sum_le_sum fun m hm => sum_le_sum fun n hn => hterm m hm n hn
    _ = dr ⌊Q⌋₊ r ^ 2 * (3 * x / r) *
        ∑ m ∈ mRange x, ∑ n ∈ Icc 1 ⌊3 * x⌋₊, fm x Q m (r * n) ^ 2 := by
        rw [mul_sum]; simp_rw [mul_sum]
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left (diag_fm_sq_le x Q hx r _ hr hrx)
        have : 0 ≤ 3 * x / r := by positivity
        positivity
def Sk (x Q : ℝ) (r₁ r₂ k : ℕ) : Finset ℕ :=
  (Icc 1 ⌊3 * x⌋₊).filter (fun n => ⌊x / Q ^ 2⌋₊ < n ∧ r₁ * n ≤ ⌊3 * x⌋₊ ∧
    k + r₁ * n ∈ mRange x ∧ ((k + r₁ * n : ℕ) : ℝ) - x ≤ ((r₂ * n : ℕ) : ℝ))
theorem gT_mul_gT (x Q : ℝ) (r₁ r₂ m n : ℕ) (h21 : r₂ < r₁) (hU : ⌊Q⌋₊ < r₂) :
    (n : ℝ) * gT ⌊Q⌋₊ ⌊x / Q ^ 2⌋₊ ⌊3 * x⌋₊ (fm x Q m) n r₁ *
        gT ⌊Q⌋₊ ⌊x / Q ^ 2⌋₊ ⌊3 * x⌋₊ (fm x Q m) n r₂ =
      dr ⌊Q⌋₊ r₁ * dr ⌊Q⌋₊ r₂ *
        (if ⌊x / Q ^ 2⌋₊ < n ∧ r₁ * n ≤ ⌊3 * x⌋₊ then (n : ℝ) *
          (if (m : ℝ) - x ≤ ((r₂ * n : ℕ) : ℝ) ∧ r₁ * n < m then
            DeltaQ Q (m - r₁ * n) * DeltaQ Q (m - r₂ * n) else 0) else 0) := by
  have hle : r₂ * n ≤ r₁ * n := 𝔑                    n h21.le
  have hlec : ((r₂ * n : ℕ) : ℝ) ≤ ((r₁ * n : ℕ) : ℝ) := by exact_mod_cast hle
  unfold gT
  by_cases hn : ⌊x / Q ^ 2⌋₊ < n ∧ r₁ * n ≤ ⌊3 * x⌋₊
  · rw [if_pos ⟨by omega, hn.1, hn.2⟩, if_pos ⟨hU, hn.1, by omega⟩, if_pos hn]
    unfold fm
    by_cases hc : (m : ℝ) - x ≤ ((r₂ * n : ℕ) : ℝ) ∧ r₁ * n < m
    · rw [if_pos hc, if_pos ⟨by linarith [hc.1], hc.2⟩, if_pos ⟨hc.1, by omega⟩]
      ring
    · rw [if_neg hc]
      by_cases h1 : (m : ℝ) - x ≤ ((r₁ * n : ℕ) : ℝ) ∧ r₁ * n < m
      · by_cases h2 : (m : ℝ) - x ≤ ((r₂ * n : ℕ) : ℝ) ∧ r₂ * n < m
        · exact absurd ⟨h2.1, h1.2⟩ hc
        · rw [if_neg h2]; ring
      · rw [if_neg h1]; ring
  · rw [if_neg hn]
    by_cases h1 : ⌊Q⌋₊ < r₁ ∧ ⌊x / Q ^ 2⌋₊ < n ∧ r₁ * n ≤ ⌊3 * x⌋₊
    · exact absurd ⟨h1.2.1, h1.2.2⟩ hn
    · rw [if_neg h1]; ring
theorem reindex_m (x Q : ℝ) (r₁ r₂ n : ℕ) (h21 : r₂ < r₁) :
    ∑ m ∈ mRange x, (if (m : ℝ) - x ≤ ((r₂ * n : ℕ) : ℝ) ∧ r₁ * n < m then
        DeltaQ Q (m - r₁ * n) * DeltaQ Q (m - r₂ * n) else 0) =
      ∑ k ∈ Icc 1 ⌊x⌋₊, (if k + r₁ * n ∈ mRange x ∧
          ((k + r₁ * n : ℕ) : ℝ) - x ≤ ((r₂ * n : ℕ) : ℝ) then
        DeltaQ Q k * DeltaQ Q (k + (r₁ - r₂) * n) else 0) := by
  have hle : r₂ * n ≤ r₁ * n := 𝔑                    n h21.le
  have hsub : (r₁ - r₂) * n = r₁ * n - r₂ * n := 𝖃           r₁ r₂ n
  rw [← sum_filter, ← sum_filter]
  refine sum_bij' (fun m _ => m - r₁ * n) (fun k _ => k + r₁ * n) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    rw [mem_filter] at hm ⊢
    obtain ⟨hmR, hc1, hc2⟩ := hm
    have hcast : ((m - r₁ * n : ℕ) : ℝ) = (m : ℝ) - ((r₁ * n : ℕ) : ℝ) := by
      rw [𝓮            hc2.le]
    have hlec : ((r₂ * n : ℕ) : ℝ) ≤ ((r₁ * n : ℕ) : ℝ) := by exact_mod_cast hle
    have hkx : ((m - r₁ * n : ℕ) : ℝ) ≤ x := by rw [hcast]; linarith
    have hx0 : 0 ≤ x := by
      have : (0 : ℝ) ≤ ((m - r₁ * n : ℕ) : ℝ) := 𝔡               _
      by_contra h; push Not at h
      have : (1 : ℝ) ≤ ((m - r₁ * n : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m - r₁ * n)
      linarith
    refine ⟨mem_Icc.mpr ⟨by omega, 𝓆            hkx⟩, ?_, ?_⟩
    · rw [𝓯                  hc2.le]; exact hmR
    · rw [𝓯                  hc2.le]; exact hc1
  · intro k hk
    rw [mem_filter] at hk ⊢
    obtain ⟨hkI, hk1, hk2⟩ := hk
    have := (mem_Icc.mp hkI).1
    exact ⟨hk1, by exact_mod_cast hk2, by omega⟩
  · intro m hm
    have := (mem_filter.mp hm).2.2
    omega
  · intro k _
    omega
  · intro m hm
    have h2 := (mem_filter.mp hm).2.2
    congr 2
    omega
theorem Xr_offdiag_eq (x Q : ℝ) (r₁ r₂ : ℕ) (h21 : r₂ < r₁) (hU : ⌊Q⌋₊ < r₂) :
    Xr x Q r₁ r₂ = dr ⌊Q⌋₊ r₁ * dr ⌊Q⌋₊ r₂ *
      ∑ k ∈ Icc 1 ⌊x⌋₊, DeltaQ Q k *
        ∑ n ∈ Sk x Q r₁ r₂ k, (n : ℝ) * DeltaQ Q (k + (r₁ - r₂) * n) := by
  unfold Xr
  simp_rw [gT_mul_gT x Q r₁ r₂ _ _ h21 hU]
  rw [sum_comm]
  simp_rw [← mul_sum]
  congr 1
  have e : ∀ n ∈ Icc 1 ⌊3 * x⌋₊, ∑ m ∈ mRange x,
      (if ⌊x / Q ^ 2⌋₊ < n ∧ r₁ * n ≤ ⌊3 * x⌋₊ then (n : ℝ) *
        (if (m : ℝ) - x ≤ ((r₂ * n : ℕ) : ℝ) ∧ r₁ * n < m then
          DeltaQ Q (m - r₁ * n) * DeltaQ Q (m - r₂ * n) else 0) else 0) =
      ∑ k ∈ Icc 1 ⌊x⌋₊, (if ⌊x / Q ^ 2⌋₊ < n ∧ r₁ * n ≤ ⌊3 * x⌋₊ ∧ k + r₁ * n ∈ mRange x ∧
          ((k + r₁ * n : ℕ) : ℝ) - x ≤ ((r₂ * n : ℕ) : ℝ) then
        DeltaQ Q k * ((n : ℝ) * DeltaQ Q (k + (r₁ - r₂) * n)) else 0) := by
    intro n _
    by_cases hn : ⌊x / Q ^ 2⌋₊ < n ∧ r₁ * n ≤ ⌊3 * x⌋₊
    · simp_rw [if_pos hn]
      rw [← mul_sum, reindex_m x Q r₁ r₂ n h21, mul_sum]
      apply sum_congr rfl; intro k _
      by_cases hk : k + r₁ * n ∈ mRange x ∧ ((k + r₁ * n : ℕ) : ℝ) - x ≤ ((r₂ * n : ℕ) : ℝ)
      · rw [if_pos hk, if_pos ⟨hn.1, hn.2, hk⟩]; ring
      · rw [if_neg hk, if_neg (fun h => hk ⟨h.2.2.1, h.2.2.2⟩)]; ring
    · simp_rw [if_neg hn]
      rw [sum_const_zero]
      symm; apply sum_eq_zero; intro k _
      rw [if_neg (fun h => hn ⟨h.1, h.2.1⟩)]
  rw [sum_congr rfl e, sum_comm]
  apply sum_congr rfl; intro k _
  unfold Sk
  rw [sum_filter, mul_sum]
  apply sum_congr rfl; intro n _
  split_ifs <;> ring
theorem err_le (K A Q x y : ℝ) (δ k : ℕ) (hK : 0 ≤ K) (hA : 0 < A) (hδ : 1 ≤ δ) (hQ : 1 ≤ Q)
    (hy2 : 2 ≤ y) (hyx : y ≤ x) (hlog : 𝒜        x / 2 ≤ 𝒜        y) :
    lemma17Err K A Q y δ k ≤
      K * (Q * 𝒜        x ^ 2 + x * 𝒜        x / (δ * Q) * (Nat.gcd δ k : ℝ) *
        (δ.divisors.card : ℝ) + 2 ^ A * (x * 𝒜        x ^ (-A))) := by
  unfold lemma17Err
  have hy0 : 0 < y := by linarith
  have hly : 0 < 𝒜        y := 𝒴            (by linarith)
  have hlyx : 𝒜        y ≤ 𝒜        x := 𝒢               hy0 hyx
  have hlx2 : 0 < 𝒜        x / 2 := by linarith
  apply mul_le_mul_of_nonneg_left _ hK
  have hδQ : 0 < (δ : ℝ) * Q := by
    have : (1 : ℝ) ≤ δ := by exact_mod_cast hδ
    positivity
  have hg : (0 : ℝ) ≤ (Nat.gcd δ k : ℝ) * (δ.divisors.card : ℝ) := by positivity
  have t1 : Q * 𝒜        y ^ 2 ≤ Q * 𝒜        x ^ 2 := by
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    exact pow_le_pow_left₀ hly.le hlyx 2
  have t2 : y * 𝒜        y / (δ * Q) * (Nat.gcd δ k : ℝ) * (δ.divisors.card : ℝ) ≤
      x * 𝒜        x / (δ * Q) * (Nat.gcd δ k : ℝ) * (δ.divisors.card : ℝ) := by
    rw [mul_assoc, mul_assoc (x * 𝒜        x / (δ * Q))]
    apply mul_le_mul_of_nonneg_right _ hg
    apply div_le_div_of_nonneg_right _ hδQ.le
    exact mul_le_mul hyx hlyx hly.le (by linarith)
  have t3 : y * 𝒜        y ^ (-A) ≤ 2 ^ A * (x * 𝒜        x ^ (-A)) := by
    have h1 : 𝒜        y ^ (-A) ≤ (𝒜        x / 2) ^ (-A) :=
      𝒻                           hlx2 hlog (by linarith)
    have h2 : (𝒜        x / 2) ^ (-A) = 2 ^ A * 𝒜        x ^ (-A) := by
      rw [𝓱             (by linarith) (by norm_num), 𝓗             (by norm_num : (0:ℝ) ≤ 2)]
      field_simp
    calc y * 𝒜        y ^ (-A) ≤ x * (2 ^ A * 𝒜        x ^ (-A)) := by
          rw [← h2]
          exact mul_le_mul hyx h1 (by positivity) (by linarith)
      _ = _ := by ring
  linarith
def Ebd (K A Q x : ℝ) (δ k : ℕ) : ℝ :=
  K * (Q * 𝒜        x ^ 2 + x * 𝒜        x / (δ * Q) * (Nat.gcd δ k : ℝ) *
    (δ.divisors.card : ℝ) + 2 ^ A * (x * 𝒜        x ^ (-A)))
theorem Ebd_nonneg {K A Q x : ℝ} (hK : 0 ≤ K) (hQ : 0 ≤ Q) (hx : 1 ≤ x) (δ k : ℕ) :
    0 ≤ Ebd K A Q x δ k := by
  unfold Ebd
  have : 0 ≤ 𝒜        x := 𝒯               hx
  have : 0 ≤ x := by linarith
  have : 0 ≤ 𝒜        x ^ (-A) := 𝒶                (by assumption) _
  positivity
theorem lemma17Err_le_abs (K A Q y : ℝ) (k l : ℕ) (hQ : 0 ≤ Q) (hy : 1 ≤ y) :
    lemma17Err K A Q y k l ≤ lemma17Err |K| A Q y k l := by
  unfold lemma17Err
  have : 0 ≤ 𝒜        y := 𝒯               hy
  have : 0 ≤ y := by linarith
  have : 0 ≤ 𝒜        y ^ (-A) := 𝒶                (by assumption) _
  apply mul_le_mul_of_nonneg_right (le_abs_self K)
  positivity
theorem Sk_convex (x Q : ℝ) (r₁ r₂ k : ℕ) (h21 : r₂ < r₁) :
    ∀ n₁ ∈ Sk x Q r₁ r₂ k, ∀ n₃ ∈ Sk x Q r₁ r₂ k, ∀ n₂, n₁ ≤ n₂ → n₂ ≤ n₃ →
      n₂ ∈ Sk x Q r₁ r₂ k := by
  intro n₁ h₁ n₃ h₃ n₂ h12 h23
  unfold Sk at *
  rw [mem_filter, mem_Icc] at h₁ h₃ ⊢
  obtain ⟨⟨a1, b1⟩, c1, d1, e1, f1⟩ := h₁
  obtain ⟨⟨a3, b3⟩, c3, d3, e3, f3⟩ := h₃
  unfold mRange at e1 e3 ⊢
  rw [mem_filter, mem_Icc] at e1 e3 ⊢
  have hm1 : r₁ * n₁ ≤ r₁ * n₂ := 𝒿                   r₁ h12
  have hm3 : r₁ * n₂ ≤ r₁ * n₃ := 𝒿                   r₁ h23
  refine ⟨⟨by omega, by omega⟩, by omega, by omega, ⟨⟨by omega, by omega⟩, ?_⟩, ?_⟩
  · have : ((k + r₁ * n₁ : ℕ) : ℝ) ≤ ((k + r₁ * n₂ : ℕ) : ℝ) := by exact_mod_cast (by omega)
    linarith [e1.2]
  · push_cast at f3 ⊢
    have hr : (r₂ : ℝ) ≤ r₁ := by exact_mod_cast h21.le
    have hn : (n₂ : ℝ) ≤ n₃ := by exact_mod_cast h23
    nlinarith
theorem offdiag_inner_bound (h7 : Lemma1_7) (A : ℝ) (hA : 0 < A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x Q : ℝ, 2 ≤ x → 1 ≤ Q → ∀ r₁ r₂ k : ℕ, r₂ < r₁ → 1 ≤ k →
      (2 : ℝ) ≤ ⌊x / Q ^ 2⌋₊ → Q ≤ ⌊x / Q ^ 2⌋₊ → (r₁ : ℝ) ≤ ⌊x / Q ^ 2⌋₊ →
      𝒜        x / 2 ≤ 𝒜        ⌊x / Q ^ 2⌋₊ →
      |∑ n ∈ Sk x Q r₁ r₂ k, (n : ℝ) * DeltaQ Q (k + (r₁ - r₂) * n)| ≤
        2 * (3 * x / r₁) * (2 * Ebd K A Q x (r₁ - r₂) k) := by
  obtain ⟨K0, hK0⟩ := abs_sum_Ioc_DeltaQ_le h7 A hA
  refine ⟨|K0|, abs_nonneg _, ?_⟩
  intro x Q hx hQ r₁ r₂ k h21 hk hV2 hVQ hVr hlogV
  set V : ℕ := ⌊x / Q ^ 2⌋₊ with hVdef
  set δ : ℕ := r₁ - r₂ with hδ
  have hδ1 : 1 ≤ δ := by omega
  have hr1 : (0 : ℝ) < r₁ := by exact_mod_cast (show 0 < r₁ by omega)
  have hE0 : 0 ≤ Ebd |K0| A Q x δ k := Ebd_nonneg (abs_nonneg _) (by linarith) (by linarith) δ k
  set S := Sk x Q r₁ r₂ k with hSdef
  by_cases hS : S.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hS, sum_empty, abs_zero]
    positivity
  have h0 : ∀ n ∈ S, 1 ≤ n := fun n hn => (mem_Icc.mp (mem_filter.mp hn).1).1
  rw [convex_eq_Ioc S hS h0 (Sk_convex x Q r₁ r₂ k h21)]
  set a := S.min' hS - 1 with ha
  set b := S.max' hS with hb
  have hminS := S.min'_mem hS
  have hbS : b ∈ S := S.max'_mem hS
  have hab : a ≤ b := by have := S.min'_le_max' hS; omega
  have hminV : V < S.min' hS := (mem_filter.mp hminS).2.1
  have haV : V ≤ a := by omega
  obtain ⟨-, -, hb1, -, hb2⟩ := mem_filter.mp hbS
  have hb3 : (b : ℝ) ≤ 3 * x / r₁ := by
    rw [le_div_iff₀ hr1]
    have : ((r₁ * b : ℕ) : ℝ) ≤ 3 * x :=
      (𝔤.mpr           hb1).trans (𝒦            (by linarith))
    push_cast at this; linarith
  have hsubb : ((k + δ * b : ℕ) : ℝ) = ((k + r₁ * b : ℕ) : ℝ) - ((r₂ * b : ℕ) : ℝ) := by
    have : r₂ * b ≤ r₁ * b := 𝔑                    b h21.le
    rw [hδ, 𝖃          ]
    rw [← 𝓮            (by omega)]
    congr 1; omega
  have hkb : ((k + δ * b : ℕ) : ℝ) ≤ x := by rw [hsubb]; linarith
  have hVr' : (V : ℝ) ≤ ((k + δ * a : ℕ) : ℝ) := by
    have : V ≤ k + δ * a := by
      have : a ≤ δ * a := 𝓘                      a (by omega)
      omega
    exact_mod_cast this
  have hδV : (δ : ℝ) ≤ V := by
    have : (δ : ℝ) ≤ r₁ := by exact_mod_cast (show δ ≤ r₁ by omega)
    linarith
  have hloga : 𝒜        x / 2 ≤ 𝒜        ((k + δ * a : ℕ) : ℝ) :=
    hlogV.trans (𝒢               (by linarith) hVr')
  have hpart : ∀ t, a ≤ t → t ≤ b →
      |∑ n ∈ Ioc a t, DeltaQ Q (k + δ * n)| ≤ 2 * Ebd |K0| A Q x δ k := by
    intro t hat htb
    have hyt : ((k + δ * a : ℕ) : ℝ) ≤ ((k + δ * t : ℕ) : ℝ) := by
      have := 𝒿                   δ hat; exact_mod_cast (by omega)
    have hytx : ((k + δ * t : ℕ) : ℝ) ≤ x := by
      have := 𝒿                   δ htb
      have : ((k + δ * t : ℕ) : ℝ) ≤ ((k + δ * b : ℕ) : ℝ) := by exact_mod_cast (by omega)
      linarith
    have h := hK0 Q hQ k δ a t hδ1 hat (by linarith) (by linarith) (by linarith)
    have e1 := (lemma17Err_le_abs K0 A Q _ δ k (by linarith) (by linarith)).trans
      (err_le |K0| A Q x _ δ k (abs_nonneg _) hA hδ1 hQ (by linarith) hytx
        (hloga.trans (𝒢               (by linarith) hyt)))
    have e2 := (lemma17Err_le_abs K0 A Q _ δ k (by linarith) (by linarith)).trans
      (err_le |K0| A Q x _ δ k (abs_nonneg _) hA hδ1 hQ (by linarith) (by linarith) hloga)
    unfold Ebd
    linarith
  have := abel_bound (fun n => DeltaQ Q (k + δ * n)) a b hab _ hpart
  refine this.trans ?_
  have : 0 ≤ 2 * Ebd |K0| A Q x δ k := by linarith
  have := mul_le_mul_of_nonneg_right hb3 this
  linarith
theorem sum_gcd_d_le (δ N : ℕ) (hδ : 1 ≤ δ) :
    ∑ k ∈ Icc 1 N, (Nat.gcd δ k : ℝ) * (k.divisors.card : ℝ) ≤
      N * ((δ.divisors.card : ℝ) ^ 2 * (1 + 𝒜        N) ^ 2) := by
  have h := sum_gcd_divisors_div_le δ N hδ
  calc ∑ k ∈ Icc 1 N, (Nat.gcd δ k : ℝ) * (k.divisors.card : ℝ)
      = ∑ k ∈ Icc 1 N, (k : ℝ) * ((Nat.gcd k δ : ℝ) * (k.divisors.card : ℝ) / k) := by
        apply sum_congr rfl; intro k hk
        have : (k : ℝ) ≠ 0 := by have := (mem_Icc.mp hk).1; positivity
        rw [𝓦           ]; field_simp
    _ ≤ ∑ k ∈ Icc 1 N, (N : ℝ) * ((Nat.gcd k δ : ℝ) * (k.divisors.card : ℝ) / k) := by
        apply sum_le_sum; intro k hk
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast (mem_Icc.mp hk).2
    _ = N * ∑ k ∈ Icc 1 N, (Nat.gcd k δ : ℝ) * (k.divisors.card : ℝ) / k := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
theorem sum_absDelta_Ebd_le (K A Q x c : ℝ) (δ : ℕ) (hK : 0 ≤ K) (hQ : 1 ≤ Q) (hx : 1 ≤ x)
    (hc : 0 ≤ c) (hδ : 1 ≤ δ)
    (hΔ : ∀ k ∈ Icc 1 ⌊x⌋₊, |DeltaQ Q k| ≤ c * 𝒜        x * (k.divisors.card : ℝ)) :
    ∑ k ∈ Icc 1 ⌊x⌋₊, |DeltaQ Q k| * Ebd K A Q x δ k ≤
      c * 𝒜        x * K * (x * ((δ.divisors.card : ℝ) ^ 2 * (1 + 𝒜        x) ^ 2)) *
        (Q * 𝒜        x ^ 2 + 2 ^ A * (x * 𝒜        x ^ (-A)) +
          x * 𝒜        x / (δ * Q) * (δ.divisors.card : ℝ)) := by
  set L := 𝒜        x
  have hL : 0 ≤ L := 𝒯               hx
  have hδQ : 0 < (δ : ℝ) * Q := by
    have : (1 : ℝ) ≤ δ := by exact_mod_cast hδ
    positivity
  set P := Q * L ^ 2 + 2 ^ A * (x * L ^ (-A)) + x * L / (δ * Q) * (δ.divisors.card : ℝ)
  have hP : 0 ≤ P := by
    have : 0 ≤ L ^ (-A) := 𝒶                hL _
    have : 0 ≤ x := by linarith
    positivity
  have hterm : ∀ k ∈ Icc 1 ⌊x⌋₊, |DeltaQ Q k| * Ebd K A Q x δ k ≤
      c * L * K * P * ((Nat.gcd δ k : ℝ) * (k.divisors.card : ℝ)) := by
    intro k hk
    have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
    have hg : (1 : ℝ) ≤ Nat.gcd δ k := by
      exact_mod_cast 𝓿                  (by
        intro h; rw [Nat.gcd_eq_zero_iff] at h; omega)
    have hE : Ebd K A Q x δ k ≤ K * (P * Nat.gcd δ k) := by
      have e1 : Ebd K A Q x δ k = K * (Q * L ^ 2 + x * L / (δ * Q) * (Nat.gcd δ k : ℝ) *
          (δ.divisors.card : ℝ) + 2 ^ A * (x * L ^ (-A))) := rfl
      rw [e1]
      apply mul_le_mul_of_nonneg_left _ hK
      have hx0 : 0 ≤ x := by linarith
      have h0 : 0 ≤ L ^ (-A) := 𝒶                hL _
      have h1 : 0 ≤ Q * L ^ 2 := by positivity
      have h2 : 0 ≤ 2 ^ A * (x * L ^ (-A)) := by positivity
      have i1 := le_mul_of_one_le_right h1 hg
      have i2 := le_mul_of_one_le_right h2 hg
      have e : P * Nat.gcd δ k = Q * L ^ 2 * Nat.gcd δ k + 2 ^ A * (x * L ^ (-A)) * Nat.gcd δ k +
          x * L / (δ * Q) * (Nat.gcd δ k : ℝ) * (δ.divisors.card : ℝ) := by
        simp only [P]; ring
      rw [e]
      linarith
    have hE0 : 0 ≤ Ebd K A Q x δ k := Ebd_nonneg hK (by linarith) hx δ k
    calc |DeltaQ Q k| * Ebd K A Q x δ k ≤ (c * L * (k.divisors.card : ℝ)) * (K * (P * Nat.gcd δ k)) :=
          mul_le_mul (hΔ k hk) hE hE0 (by positivity)
      _ = c * L * K * P * ((Nat.gcd δ k : ℝ) * (k.divisors.card : ℝ)) := by ring
  have hN : (⌊x⌋₊ : ℝ) ≤ x := 𝒦            (by linarith)
  have hlogN : 𝒜        ⌊x⌋₊ ≤ L := by
    rcases 𝒵                  ⌊x⌋₊ with h | h
    · rw [h]; simp [hL]
    · exact 𝒢               (by exact_mod_cast h) hN
  have hlogN0 : 0 ≤ 𝒜        ⌊x⌋₊ := 𝔁                       _
  have hsum := sum_gcd_d_le δ ⌊x⌋₊ hδ
  have hsum' : ∑ k ∈ Icc 1 ⌊x⌋₊, (Nat.gcd δ k : ℝ) * (k.divisors.card : ℝ) ≤
      x * ((δ.divisors.card : ℝ) ^ 2 * (1 + L) ^ 2) := by
    refine hsum.trans ?_
    apply mul_le_mul hN _ (by positivity) (by linarith)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  calc ∑ k ∈ Icc 1 ⌊x⌋₊, |DeltaQ Q k| * Ebd K A Q x δ k
      ≤ ∑ k ∈ Icc 1 ⌊x⌋₊, c * L * K * P * ((Nat.gcd δ k : ℝ) * (k.divisors.card : ℝ)) :=
        sum_le_sum hterm
    _ = c * L * K * P * ∑ k ∈ Icc 1 ⌊x⌋₊, (Nat.gcd δ k : ℝ) * (k.divisors.card : ℝ) := by
        rw [mul_sum]
    _ ≤ c * L * K * P * (x * ((δ.divisors.card : ℝ) ^ 2 * (1 + L) ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum' (by positivity)
    _ = _ := by ring
theorem Xr_off_le (h7 : Lemma1_7) (A : ℝ) (hA : 0 < A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x Q : ℝ, 2 ≤ x → 1 ≤ Q →
      (2 : ℝ) ≤ ⌊x / Q ^ 2⌋₊ → Q ≤ ⌊x / Q ^ 2⌋₊ →
      𝒜        x / 2 ≤ 𝒜        ⌊x / Q ^ 2⌋₊ → ∀ r₁ r₂ : ℕ, r₂ < r₁ → ⌊Q⌋₊ < r₂ →
      (r₁ : ℝ) ≤ ⌊x / Q ^ 2⌋₊ →
      |Xr x Q r₁ r₂| ≤ |dr ⌊Q⌋₊ r₁| * |dr ⌊Q⌋₊ r₂| *
        ∑ k ∈ Icc 1 ⌊x⌋₊, |DeltaQ Q k| * (2 * (3 * x / r₁) * (2 * Ebd K A Q x (r₁ - r₂) k)) := by
  obtain ⟨K, hK, hb⟩ := offdiag_inner_bound h7 A hA
  refine ⟨K, hK, ?_⟩
  intro x Q hx hQ hV2 hVQ hlogV r₁ r₂ h21 hU hVr
  rw [Xr_offdiag_eq x Q r₁ r₂ h21 hU, abs_mul, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact hb x Q hx hQ r₁ r₂ k h21 (mem_Icc.mp hk).1 hV2 hVQ hVr hlogV
theorem sum_inv_le_of_subset (R : Finset ℕ) (M : ℝ) (hM : 1 ≤ M)
    (hR : ∀ r ∈ R, 1 ≤ r ∧ (r : ℝ) ≤ M) :
    ∑ r ∈ R, (r : ℝ)⁻¹ ≤ 1 + 𝒜        M := by
  have hsub : R ⊆ Icc 1 ⌊M⌋₊ := fun r hr =>
    mem_Icc.mpr ⟨(hR r hr).1, 𝓆            (hR r hr).2⟩
  calc ∑ r ∈ R, (r : ℝ)⁻¹ ≤ ∑ r ∈ Icc 1 ⌊M⌋₊, (r : ℝ)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ 1 + 𝒜        ⌊M⌋₊ := sum_inv_Icc_le_log _
    _ ≤ 1 + 𝒜        M := by
        have h1 : (1 : ℝ) ≤ ⌊M⌋₊ := by
          have : 1 ≤ ⌊M⌋₊ := 𝓆            (by simpa using hM)
          exact_mod_cast this
        have := 𝒢               (by linarith) (𝒦            (by linarith : (0:ℝ) ≤ M))
        linarith
theorem sum_inv_sub_le (R : Finset ℕ) (r₁ : ℕ) :
    ∑ r₂ ∈ R.filter (· < r₁), ((r₁ - r₂ : ℕ) : ℝ)⁻¹ ≤ 1 + 𝒜        r₁ := by
  have himg : (R.filter (· < r₁)).image (fun r₂ => r₁ - r₂) ⊆ Icc 1 r₁ := by
    intro j hj
    obtain ⟨r₂, hr₂, rfl⟩ := mem_image.mp hj
    have := (mem_filter.mp hr₂).2
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hinj : 𝔦         (fun r₂ => r₁ - r₂) ↑(R.filter (· < r₁)) := by
    intro a ha b hb hab
    have := (mem_filter.mp ha).2; have := (mem_filter.mp hb).2
    simp only at hab; omega
  rw [← sum_image (f := fun j : ℕ => (j : ℝ)⁻¹) hinj]
  calc _ ≤ ∑ j ∈ Icc 1 r₁, (j : ℝ)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => by positivity)
    _ ≤ _ := sum_inv_Icc_le_log _
theorem sum_abs_pairs_le (R : Finset ℕ) (X : ℕ → ℕ → ℝ) (hsym : ∀ a b, X a b = X b a)
    (α β γ M : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hM : 1 ≤ M)
    (hR : ∀ r ∈ R, 1 ≤ r ∧ (r : ℝ) ≤ M)
    (hdiag : ∀ r ∈ R, |X r r| ≤ γ / r)
    (hoff : ∀ r₁ ∈ R, ∀ r₂ ∈ R, r₂ < r₁ →
      |X r₁ r₂| ≤ α / r₁ + β / (r₁ * ((r₁ - r₂ : ℕ) : ℝ))) :
    ∑ r₁ ∈ R, ∑ r₂ ∈ R, |X r₁ r₂| ≤
      γ * (1 + 𝒜        M) + 2 * (α * M + β * (1 + 𝒜        M) ^ 2) := by
  have hlogM : 0 ≤ 𝒜        M := 𝒯               hM
  have hsplit : ∀ r₁ ∈ R, ∑ r₂ ∈ R, |X r₁ r₂| =
      ∑ r₂ ∈ R.filter (· < r₁), |X r₁ r₂| + |X r₁ r₁| + ∑ r₂ ∈ R.filter (r₁ < ·), |X r₁ r₂| := by
    intro r₁ hr₁
    rw [← sum_filter_add_sum_filter_not R (· < r₁)]
    have : R.filter (fun r₂ => ¬ r₂ < r₁) = insert r₁ (R.filter (r₁ < ·)) := by
      ext r; simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨h1, h2⟩; rcases 𝕤                  (not_lt.mp h2) with h | h
        · left; exact h.symm
        · right; exact ⟨h1, h⟩
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨hr₁, lt_irrefl _⟩
        · exact ⟨h1, by omega⟩
    rw [this, sum_insert (by simp)]
    ring
  have hupper : ∑ r₁ ∈ R, ∑ r₂ ∈ R.filter (r₁ < ·), |X r₁ r₂| =
      ∑ r₁ ∈ R, ∑ r₂ ∈ R.filter (· < r₁), |X r₁ r₂| := by
    simp_rw [sum_filter]
    rw [sum_comm]
    apply sum_congr rfl; intro a _
    apply sum_congr rfl; intro b _
    rw [hsym]
  have hlow : ∑ r₁ ∈ R, ∑ r₂ ∈ R.filter (· < r₁), |X r₁ r₂| ≤ α * M + β * (1 + 𝒜        M) ^ 2 := by
    have h1 : ∀ r₁ ∈ R, ∑ r₂ ∈ R.filter (· < r₁), |X r₁ r₂| ≤
        α * ((R.filter (· < r₁)).card / r₁) + β / r₁ * (1 + 𝒜        M) := by
      intro r₁ hr₁
      have hr1 : (1 : ℝ) ≤ r₁ := by exact_mod_cast (hR r₁ hr₁).1
      calc ∑ r₂ ∈ R.filter (· < r₁), |X r₁ r₂|
          ≤ ∑ r₂ ∈ R.filter (· < r₁), (α / r₁ + β / r₁ * ((r₁ - r₂ : ℕ) : ℝ)⁻¹) := by
            apply sum_le_sum; intro r₂ hr₂
            have := hoff r₁ hr₁ r₂ (mem_filter.mp hr₂).1 (mem_filter.mp hr₂).2
            calc |X r₁ r₂| ≤ _ := this
              _ = _ := by rw [div_mul_eq_div_div]; ring
        _ = α * ((R.filter (· < r₁)).card / r₁) +
            β / r₁ * ∑ r₂ ∈ R.filter (· < r₁), ((r₁ - r₂ : ℕ) : ℝ)⁻¹ := by
            rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]; ring
        _ ≤ _ := by
            apply add_le_add le_rfl
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            refine (sum_inv_sub_le R r₁).trans ?_
            have := 𝒢               (by linarith) (hR r₁ hr₁).2
            linarith
    have h2 : ∀ r₁ ∈ R, ((R.filter (· < r₁)).card : ℝ) / r₁ ≤ 1 := by
      intro r₁ hr₁
      have hr1 : (0 : ℝ) < r₁ := by exact_mod_cast (hR r₁ hr₁).1
      rw [div_le_one hr1]
      have : (R.filter (· < r₁)).card ≤ r₁ := by
        calc (R.filter (· < r₁)).card ≤ (range r₁).card :=
              card_le_card (fun r hr => mem_range.mpr (mem_filter.mp hr).2)
          _ = r₁ := card_range r₁
      exact_mod_cast this
    have hcardR : (R.card : ℝ) ≤ M := by
      have hsub : R ⊆ Icc 1 ⌊M⌋₊ := fun r hr =>
        mem_Icc.mpr ⟨(hR r hr).1, 𝓆            (hR r hr).2⟩
      have := card_le_card hsub
      simp at this
      calc (R.card : ℝ) ≤ ⌊M⌋₊ := by exact_mod_cast this
        _ ≤ M := 𝒦            (by linarith)
    calc _ ≤ ∑ r₁ ∈ R, (α * ((R.filter (· < r₁)).card / r₁) + β / r₁ * (1 + 𝒜        M)) :=
          sum_le_sum h1
      _ ≤ ∑ r₁ ∈ R, (α * 1 + β * (1 + 𝒜        M) * (r₁ : ℝ)⁻¹) := by
          apply sum_le_sum; intro r₁ hr₁
          have := mul_le_mul_of_nonneg_left (h2 r₁ hr₁) hα
          have e : β / r₁ * (1 + 𝒜        M) = β * (1 + 𝒜        M) * (r₁ : ℝ)⁻¹ := by ring
          linarith
      _ = α * R.card + β * (1 + 𝒜        M) * ∑ r₁ ∈ R, (r₁ : ℝ)⁻¹ := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]; ring
      _ ≤ α * M + β * (1 + 𝒜        M) * (1 + 𝒜        M) := by
          apply add_le_add (mul_le_mul_of_nonneg_left hcardR hα)
          exact mul_le_mul_of_nonneg_left (sum_inv_le_of_subset R M hM hR) (by positivity)
      _ = _ := by ring
  have hd : ∑ r₁ ∈ R, |X r₁ r₁| ≤ γ * (1 + 𝒜        M) := by
    calc ∑ r₁ ∈ R, |X r₁ r₁| ≤ ∑ r₁ ∈ R, γ * (r₁ : ℝ)⁻¹ :=
          sum_le_sum fun r hr => (hdiag r hr).trans (by rw [div_eq_mul_inv])
      _ = γ * ∑ r₁ ∈ R, (r₁ : ℝ)⁻¹ := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_inv_le_of_subset R M hM hR) hγ
  rw [sum_congr rfl hsplit, sum_add_distrib, sum_add_distrib, hupper]
  linarith
theorem eventually_big (B : ℝ) (hB : 0 < B) (C : ℝ) : ∃ X0 : ℝ, ∀ x : ℝ, X0 ≤ x →
    3 ≤ x ∧ 1 ≤ 𝒜        x ∧ 2 ≤ 𝒜        x ^ B ∧ C * (𝒜        x ^ B) ^ 4 ≤ x := by
  set ε : ℝ := 1 / (8 * B) with hε
  have hε0 : 0 < ε := by positivity
  set c : ℝ := |C| / ε ^ (4 * B) with hc
  have hc0 : 0 ≤ c := by positivity
  refine ⟨max (max 3 (𝒰        (2 ^ (1 / B)) + 𝒰        1)) (c ^ 2 + 1), ?_⟩
  intro x hx
  have hx3 : 3 ≤ x := le_trans (le_max_left _ _ |>.trans (le_max_left _ _)) hx
  have hxe : 𝒰        (2 ^ (1 / B)) + 𝒰        1 ≤ x :=
    le_trans (le_max_right _ _ |>.trans (le_max_left _ _)) hx
  have hxc : c ^ 2 + 1 ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < x := by linarith
  have he1 : 0 < 𝒰        1 := 𝓓            1
  have he2 : 0 < 𝒰        (2 ^ (1 / B)) := 𝓓            _
  have hL1 : 1 ≤ 𝒜        x := by
    rw [← 𝕍            1]; exact 𝒢               he1 (by linarith)
  have hL0 : 0 ≤ 𝒜        x := by linarith
  refine ⟨hx3, hL1, ?_, ?_⟩
  · have h1 : 2 ^ (1 / B) ≤ 𝒜        x := by
      rw [← 𝕍            (2 ^ (1 / B))]; exact 𝒢               he2 (by linarith)
    calc (2 : ℝ) = (2 ^ (1 / B)) ^ B := by
          rw [← 𝓀             (by norm_num)]; field_simp; simp
      _ ≤ 𝒜        x ^ B := 𝒹                 (by positivity) h1 hB.le
  · have hlog : 𝒜        x ≤ x ^ ε / ε := 𝔏                    hx0.le hε0
    have h4 : (𝒜        x ^ B) ^ 4 = 𝒜        x ^ (4 * B) := by
      rw [← 𝒸                , ← 𝓀             hL0]; ring_nf
    have h5 : 𝒜        x ^ (4 * B) ≤ (x ^ ε / ε) ^ (4 * B) :=
      𝒹                 hL0 hlog (by positivity)
    have h6 : (x ^ ε / ε) ^ (4 * B) = √x / ε ^ (4 * B) := by
      rw [𝓱             (by positivity) hε0.le, ← 𝓀             hx0.le, 𝓲                ]
      congr 2; rw [hε]; field_simp; ring
    have hsq : c ≤ √x := by
      rw [𝖀            hc0 hx0.le]; linarith
    have hs0 : 0 ≤ √x := 𝔘                x
    have hsx : √x * √x = x := 𝓬                  hx0.le
    calc C * (𝒜        x ^ B) ^ 4 ≤ |C| * (𝒜        x ^ B) ^ 4 := by
          apply mul_le_mul_of_nonneg_right (le_abs_self C); positivity
      _ ≤ |C| * (√x / ε ^ (4 * B)) := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg C)
          rw [h4, ← h6]; exact h5
      _ = c * √x := by rw [hc]; ring
      _ ≤ √x * √x := mul_le_mul_of_nonneg_right hsq hs0
      _ = x := hsx
theorem Xr_self_nonneg (x Q : ℝ) (r : ℕ) : 0 ≤ Xr x Q r r := by
  unfold Xr
  apply sum_nonneg; intro m _
  apply sum_nonneg; intro n _
  have : (n : ℝ) * gT ⌊Q⌋₊ ⌊x / Q ^ 2⌋₊ ⌊3 * x⌋₊ (fm x Q m) n r *
      gT ⌊Q⌋₊ ⌊x / Q ^ 2⌋₊ ⌊3 * x⌋₊ (fm x Q m) n r =
      (n : ℝ) * (gT ⌊Q⌋₊ ⌊x / Q ^ 2⌋₊ ⌊3 * x⌋₊ (fm x Q m) n r) ^ 2 := by ring
  rw [this]; positivity
theorem S2_pairs (B A K7 Kd cΔ : ℝ) (hK7 : 0 ≤ K7) (hKd : 0 < Kd) (hcΔ : 0 ≤ cΔ)
    (hoffb : ∀ x Q : ℝ, 2 ≤ x → 1 ≤ Q →
      (2 : ℝ) ≤ ⌊x / Q ^ 2⌋₊ → Q ≤ ⌊x / Q ^ 2⌋₊ →
      𝒜        x / 2 ≤ 𝒜        ⌊x / Q ^ 2⌋₊ → ∀ r₁ r₂ : ℕ, r₂ < r₁ → ⌊Q⌋₊ < r₂ →
      (r₁ : ℝ) ≤ ⌊x / Q ^ 2⌋₊ →
      |Xr x Q r₁ r₂| ≤ |dr ⌊Q⌋₊ r₁| * |dr ⌊Q⌋₊ r₂| *
        ∑ k ∈ Icc 1 ⌊x⌋₊, |DeltaQ Q k| * (2 * (3 * x / r₁) * (2 * Ebd K7 A Q x (r₁ - r₂) k)))
    (hdiv : ∀ x : ℝ, 2 ≤ x → ∀ r : ℕ, 1 ≤ r →
      (r : ℝ) ≤ 3 * (𝒜        x ^ B) ^ 2 → (r.divisors.card : ℝ) ≤ Kd * 𝒜        x)
    (x : ℝ) (hx3 : 3 ≤ x) (hL1 : 1 ≤ 𝒜        x) (hQ2 : 2 ≤ 𝒜        x ^ B)
    (hV2 : (2 : ℝ) ≤ ⌊x / (𝒜        x ^ B) ^ 2⌋₊)
    (hVM : 3 * (𝒜        x ^ B) ^ 2 ≤ ⌊x / (𝒜        x ^ B) ^ 2⌋₊)
    (hlogV : 𝒜        x / 2 ≤ 𝒜        ⌊x / (𝒜        x ^ B) ^ 2⌋₊)
    (hΔ : ∀ k ∈ Icc 1 ⌊x⌋₊, |DeltaQ (𝒜        x ^ B) k| ≤ cΔ * 𝒜        x * (k.divisors.card : ℝ)) :
    ∑ r₁ ∈ Icc 1 ⌊3 * x⌋₊, ∑ r₂ ∈ Icc 1 ⌊3 * x⌋₊, |Xr x (𝒜        x ^ B) r₁ r₂| ≤
      (48 * Kd ^ 2 * cΔ ^ 2 * x ^ 3 * 𝒜        x ^ 7 / 𝒜        x ^ B) *
          (1 + 𝒜        (3 * (𝒜        x ^ B) ^ 2)) +
        2 * ((48 * Kd ^ 4 * cΔ * K7 * x ^ 2 * 𝒜        x ^ 7 *
            (𝒜        x ^ B * 𝒜        x ^ 2 + 2 ^ A * (x * 𝒜        x ^ (-A)))) *
              (3 * (𝒜        x ^ B) ^ 2) +
          (48 * Kd ^ 5 * cΔ * K7 * x ^ 3 * 𝒜        x ^ 9 / 𝒜        x ^ B) *
            (1 + 𝒜        (3 * (𝒜        x ^ B) ^ 2)) ^ 2) := by
  set L := 𝒜        x with hLdef
  set Q := L ^ B with hQdef
  set N := ⌊3 * x⌋₊
  set M : ℝ := 3 * Q ^ 2 with hM
  have hx0 : 0 < x := by linarith
  have hQ0 : 0 < Q := by linarith
  have hQ1 : 1 ≤ Q := by linarith
  have hM1 : 1 ≤ M := by nlinarith
  have hL0 : 0 ≤ L := by linarith
  set R := (Icc 1 N).filter (fun r => ⌊Q⌋₊ < r ∧ (r : ℝ) < M) with hR
  have hRsub : R ⊆ Icc 1 N := filter_subset _ _
  have hVx : ((⌊x / Q ^ 2⌋₊ : ℕ) : ℝ) ≤ x := by
    refine (𝒦            (by positivity)).trans ?_
    have hQs : 1 ≤ Q ^ 2 := by nlinarith
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hzero : ∀ r₁ r₂ : ℕ, ¬ (r₁ ∈ R ∧ r₂ ∈ R) → r₁ ∈ Icc 1 N → r₂ ∈ Icc 1 N →
      |Xr x Q r₁ r₂| = 0 := by
    intro r₁ r₂ h h1 h2
    rw [abs_eq_zero]
    apply Xr_eq_zero x Q hx0 hQ0
    intro hc
    exact h ⟨mem_filter.mpr ⟨h1, hc.1.1, hc.1.2⟩, mem_filter.mpr ⟨h2, hc.2.1, hc.2.2⟩⟩
  have hred : ∑ r₁ ∈ Icc 1 N, ∑ r₂ ∈ Icc 1 N, |Xr x Q r₁ r₂| =
      ∑ r₁ ∈ R, ∑ r₂ ∈ R, |Xr x Q r₁ r₂| := by
    have inner : ∀ r₁ ∈ Icc 1 N, ∑ r₂ ∈ Icc 1 N, |Xr x Q r₁ r₂| = ∑ r₂ ∈ R, |Xr x Q r₁ r₂| := by
      intro r₁ h1
      symm
      apply sum_subset hRsub
      intro r₂ h2 hn
      exact hzero r₁ r₂ (fun h => hn h.2) h1 h2
    rw [sum_congr rfl inner]
    symm
    apply sum_subset hRsub
    intro r₁ h1 hn
    apply sum_eq_zero; intro r₂ h2
    exact hzero r₁ r₂ (fun h => hn h.1) h1 (hRsub h2)
  rw [hred]
  have hRprop : ∀ r ∈ R, 1 ≤ r ∧ (r : ℝ) ≤ M := by
    intro r hr
    obtain ⟨h1, -, h3⟩ := mem_filter.mp hr
    exact ⟨(mem_Icc.mp h1).1, h3.le⟩
  have hRQ : ∀ r ∈ R, Q < r := by
    intro r hr
    have := (mem_filter.mp hr).2.1
    have : ((⌊Q⌋₊ + 1 : ℕ) : ℝ) ≤ r := by exact_mod_cast this
    push_cast at this
    linarith [𝓏                    Q]
  have hdR : ∀ r ∈ R, |dr ⌊Q⌋₊ r| ≤ Kd * L := fun r hr =>
    (abs_dr_le _ r).trans (hdiv x (by linarith) r (hRprop r hr).1 (hRprop r hr).2)
  have hD : ∑ k ∈ Icc 1 ⌊x⌋₊, DeltaQ Q k ^ 2 ≤ cΔ ^ 2 * (8 * x * L ^ 5) := by
    have hN1 : 1 ≤ ⌊x⌋₊ := 𝓆            (by norm_num; linarith)
    have h1 : ∑ k ∈ Icc 1 ⌊x⌋₊, DeltaQ Q k ^ 2 ≤
        ∑ k ∈ Icc 1 ⌊x⌋₊, cΔ ^ 2 * L ^ 2 * (k.divisors.card : ℝ) ^ 2 := by
      apply sum_le_sum; intro k hk
      have := hΔ k hk
      have h0 : 0 ≤ |DeltaQ Q k| := abs_nonneg _
      calc DeltaQ Q k ^ 2 = |DeltaQ Q k| ^ 2 := (sq_abs _).symm
        _ ≤ (cΔ * L * (k.divisors.card : ℝ)) ^ 2 := pow_le_pow_left₀ h0 this 2
        _ = _ := by ring
    have h2 : ∑ n ∈ Icc 1 ⌊x⌋₊, (n.divisors.card : ℝ) ^ 2 ≤
        ⌊x⌋₊ * (1 + 𝒜        ⌊x⌋₊) ^ 3 :=
      (sum_sq_divisors_le ⌊x⌋₊).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Hn_nonneg _) (Hn_le _) 3) (by positivity))
    have hNx : (⌊x⌋₊ : ℝ) ≤ x := 𝒦            hx0.le
    have hlN : 𝒜        ⌊x⌋₊ ≤ L := 𝒢               (by exact_mod_cast hN1) hNx
    have hlN0 : 0 ≤ 𝒜        ⌊x⌋₊ := 𝔁                       _
    have h3 : (⌊x⌋₊ : ℝ) * (1 + 𝒜        ⌊x⌋₊) ^ 3 ≤ x * (8 * L ^ 3) := by
      apply mul_le_mul hNx _ (by positivity) hx0.le
      calc (1 + 𝒜        ⌊x⌋₊) ^ 3 ≤ (2 * L) ^ 3 :=
            pow_le_pow_left₀ (by positivity) (by linarith) 3
        _ = 8 * L ^ 3 := by ring
    rw [← mul_sum] at h1
    calc _ ≤ _ := h1
      _ ≤ cΔ ^ 2 * L ^ 2 * (x * (8 * L ^ 3)) := by
          apply mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)
      _ = _ := by ring
  have hdiag : ∀ r ∈ R, |Xr x Q r r| ≤
      (48 * Kd ^ 2 * cΔ ^ 2 * x ^ 3 * L ^ 7 / Q) / r := by
    intro r hr
    have hr1 := (hRprop r hr).1
    have hrpos : (0 : ℝ) < r := by exact_mod_cast hr1
    have hrx : (r : ℝ) ≤ x := by linarith [(hRprop r hr).2, hVM, hVx]
    rw [abs_of_nonneg (Xr_self_nonneg x Q r)]
    refine (Xr_diag_le x Q (by linarith) r hr1 hrx).trans ?_
    have hd2 : dr ⌊Q⌋₊ r ^ 2 ≤ (Kd * L) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hdR r hr) 2
    have hrQ := hRQ r hr
    have hDn : 0 ≤ ∑ k ∈ Icc 1 ⌊x⌋₊, DeltaQ Q k ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    calc dr ⌊Q⌋₊ r ^ 2 * (3 * x / r) * (2 * x / r * ∑ k ∈ Icc 1 ⌊x⌋₊, DeltaQ Q k ^ 2)
        ≤ (Kd * L) ^ 2 * (3 * x / r) * (2 * x / r * (cΔ ^ 2 * (8 * x * L ^ 5))) := by
          gcongr
      _ = 48 * Kd ^ 2 * cΔ ^ 2 * x ^ 3 * L ^ 7 / (r * r) := by field_simp; ring
      _ ≤ 48 * Kd ^ 2 * cΔ ^ 2 * x ^ 3 * L ^ 7 / (Q * r) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right hrQ.le hrpos.le
      _ = _ := by field_simp
  have hoff : ∀ r₁ ∈ R, ∀ r₂ ∈ R, r₂ < r₁ →
      |Xr x Q r₁ r₂| ≤ (48 * Kd ^ 4 * cΔ * K7 * x ^ 2 * L ^ 7 *
            (Q * L ^ 2 + 2 ^ A * (x * L ^ (-A)))) / r₁ +
          (48 * Kd ^ 5 * cΔ * K7 * x ^ 3 * L ^ 9 / Q) / (r₁ * ((r₁ - r₂ : ℕ) : ℝ)) := by
    intro r₁ hr₁ r₂ hr₂ h21
    have hr1pos : (0 : ℝ) < r₁ := by exact_mod_cast (hRprop r₁ hr₁).1
    have hδ1 : 1 ≤ r₁ - r₂ := by omega
    have hδpos : (0 : ℝ) < ((r₁ - r₂ : ℕ) : ℝ) := by exact_mod_cast hδ1
    have hVr : (r₁ : ℝ) ≤ ⌊x / Q ^ 2⌋₊ := by linarith [(hRprop r₁ hr₁).2]
    have hb := hoffb x Q (by linarith) hQ1 hV2 (by nlinarith) hlogV r₁ r₂ h21
      (mem_filter.mp hr₂).2.1 hVr
    have hdδ : (((r₁ - r₂).divisors.card : ℕ) : ℝ) ≤ Kd * L :=
      hdiv x (by linarith) _ hδ1 (by
        have : ((r₁ - r₂ : ℕ) : ℝ) ≤ r₁ := by exact_mod_cast 𝓾          r₁ r₂
        linarith [(hRprop r₁ hr₁).2])
    have hsumE := sum_absDelta_Ebd_le K7 A Q x cΔ (r₁ - r₂) hK7 hQ1 (by linarith) hcΔ hδ1 hΔ
    have e1 : ∑ k ∈ Icc 1 ⌊x⌋₊, |DeltaQ Q k| * (2 * (3 * x / r₁) * (2 * Ebd K7 A Q x (r₁ - r₂) k)) =
        12 * x / r₁ * ∑ k ∈ Icc 1 ⌊x⌋₊, |DeltaQ Q k| * Ebd K7 A Q x (r₁ - r₂) k := by
      rw [mul_sum]; apply sum_congr rfl; intro k _; ring
    rw [e1] at hb
    set dδ := (((r₁ - r₂).divisors.card : ℕ) : ℝ)
    have hdδ0 : 0 ≤ dδ := by positivity
    have hLA : 0 ≤ L ^ (-A) := 𝒶                hL0 _
    have hW : ∑ k ∈ Icc 1 ⌊x⌋₊, |DeltaQ Q k| * Ebd K7 A Q x (r₁ - r₂) k ≤
        cΔ * L * K7 * (x * ((Kd * L) ^ 2 * (4 * L ^ 2))) *
          (Q * L ^ 2 + 2 ^ A * (x * L ^ (-A)) +
            x * L / (((r₁ - r₂ : ℕ) : ℝ) * Q) * (Kd * L)) := by
      refine hsumE.trans ?_
      have h1L : (1 + L) ^ 2 ≤ 4 * L ^ 2 := by nlinarith
      apply mul_le_mul _ _ (by positivity) (by positivity)
      · apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ hx0.le
        apply mul_le_mul (pow_le_pow_left₀ hdδ0 hdδ 2) h1L (by positivity) (by positivity)
      · apply add_le_add le_rfl
        apply mul_le_mul_of_nonneg_left hdδ (by positivity)
    have hd12 : |dr ⌊Q⌋₊ r₁| * |dr ⌊Q⌋₊ r₂| ≤ (Kd * L) * (Kd * L) :=
      mul_le_mul (hdR r₁ hr₁) (hdR r₂ hr₂) (abs_nonneg _) (by positivity)
    have hW0 : 0 ≤ ∑ k ∈ Icc 1 ⌊x⌋₊, |DeltaQ Q k| * Ebd K7 A Q x (r₁ - r₂) k :=
      sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (Ebd_nonneg hK7 hQ0.le (by linarith) _ _)
    calc |Xr x Q r₁ r₂| ≤ _ := hb
      _ ≤ (Kd * L) * (Kd * L) * (12 * x / r₁ * (cΔ * L * K7 * (x * ((Kd * L) ^ 2 * (4 * L ^ 2))) *
          (Q * L ^ 2 + 2 ^ A * (x * L ^ (-A)) +
            x * L / (((r₁ - r₂ : ℕ) : ℝ) * Q) * (Kd * L)))) := by
          apply mul_le_mul hd12 _ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left hW (by positivity)
      _ = _ := by field_simp; ring
  have := sum_abs_pairs_le R (Xr x Q) (Xr_symm x Q) _ _ _ M
    (by positivity) (by positivity) (by positivity) hM1 hRprop hdiag hoff
  refine this.trans (le_of_eq ?_)
  rw [hM]
theorem final_arith (a b c cM P L Q x ℓ X2 : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hP : 0 ≤ P) (hL1 : 1 ≤ L) (hQ2 : 2 ≤ Q) (hx : 16 * Q ^ 4 ≤ x) (hx0 : 0 < x)
    (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ ^ 2 ≤ cM * L) (hX2 : 0 ≤ X2) (hQX : Q ^ 2 * X2 = 1 / Q) :
    a * x ^ 3 * L ^ 7 / Q * ℓ +
        2 * (b * x ^ 2 * L ^ 7 * (Q * L ^ 2 + P * (x * X2)) * (3 * Q ^ 2) +
          c * x ^ 3 * L ^ 9 / Q * ℓ ^ 2) ≤
      (a * cM + 6 * b * (1 + P) + 2 * c * cM) * x ^ 3 * L ^ 10 / Q := by
  have hQ0 : 0 < Q := by linarith
  have hL0 : 0 < L := by linarith
  have hℓ : ℓ ≤ cM * L := by nlinarith
  have hL8 : L ^ 8 ≤ L ^ 10 := pow_le_pow_right₀ hL1 (by norm_num)
  have hL9 : L ^ 9 ≤ L ^ 10 := pow_le_pow_right₀ hL1 (by norm_num)
  have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL1
  have hx3 : 0 ≤ x ^ 3 := by positivity
  have t1 : a * x ^ 3 * L ^ 7 / Q * ℓ ≤ a * cM * x ^ 3 * L ^ 10 / Q := by
    calc a * x ^ 3 * L ^ 7 / Q * ℓ ≤ a * x ^ 3 * L ^ 7 / Q * (cM * L) :=
          mul_le_mul_of_nonneg_left hℓ (by positivity)
      _ = a * cM * x ^ 3 * L ^ 8 / Q := by ring
      _ ≤ a * cM * x ^ 3 * L ^ 10 / Q := by
          apply div_le_div_of_nonneg_right _ hQ0.le
          have hcM : 0 ≤ cM := by nlinarith
          exact mul_le_mul_of_nonneg_left hL8 (by positivity)
  have t3 : 2 * (c * x ^ 3 * L ^ 9 / Q * ℓ ^ 2) ≤ 2 * c * cM * x ^ 3 * L ^ 10 / Q := by
    calc 2 * (c * x ^ 3 * L ^ 9 / Q * ℓ ^ 2) ≤ 2 * (c * x ^ 3 * L ^ 9 / Q * (cM * L)) := by
          gcongr
      _ = _ := by ring
  have hQ3 : Q ^ 3 * L ^ 2 ≤ x * L ^ 2 / Q := by
    rw [le_div_iff₀ hQ0]
    have : Q ^ 3 * L ^ 2 * Q = Q ^ 4 * L ^ 2 := by ring
    rw [this]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith [pow_pos hQ0 4]
  have e2 : b * x ^ 2 * L ^ 7 * (Q * L ^ 2 + P * (x * X2)) * (3 * Q ^ 2) =
      3 * b * x ^ 2 * L ^ 7 * (Q ^ 3 * L ^ 2 + P * x * (Q ^ 2 * X2)) := by ring
  have t2 : 2 * (b * x ^ 2 * L ^ 7 * (Q * L ^ 2 + P * (x * X2)) * (3 * Q ^ 2)) ≤
      6 * b * (1 + P) * x ^ 3 * L ^ 10 / Q := by
    rw [e2, hQX]
    have h1 : Q ^ 3 * L ^ 2 + P * x * (1 / Q) ≤ x * L ^ 2 * (1 + P) / Q := by
      have : P * x * (1 / Q) ≤ P * x * L ^ 2 / Q := by
        rw [mul_one_div]
        apply div_le_div_of_nonneg_right _ hQ0.le
        nlinarith [mul_nonneg hP hx0.le]
      have e : x * L ^ 2 * (1 + P) / Q = x * L ^ 2 / Q + P * x * L ^ 2 / Q := by ring
      rw [e]; linarith
    calc 2 * (3 * b * x ^ 2 * L ^ 7 * (Q ^ 3 * L ^ 2 + P * x * (1 / Q)))
        ≤ 2 * (3 * b * x ^ 2 * L ^ 7 * (x * L ^ 2 * (1 + P) / Q)) := by gcongr
      _ = 6 * b * (1 + P) * x ^ 3 * L ^ 9 / Q := by ring
      _ ≤ 6 * b * (1 + P) * x ^ 3 * L ^ 10 / Q := by
          apply div_le_div_of_nonneg_right _ hQ0.le
          exact mul_le_mul_of_nonneg_left hL9 (by positivity)
  have e : (a * cM + 6 * b * (1 + P) + 2 * c * cM) * x ^ 3 * L ^ 10 / Q =
      a * cM * x ^ 3 * L ^ 10 / Q + 6 * b * (1 + P) * x ^ 3 * L ^ 10 / Q +
        2 * c * cM * x ^ 3 * L ^ 10 / Q := by ring
  rw [e]
  have : 2 * (b * x ^ 2 * L ^ 7 * (Q * L ^ 2 + P * (x * X2)) * (3 * Q ^ 2) +
      c * x ^ 3 * L ^ 9 / Q * ℓ ^ 2) =
      2 * (b * x ^ 2 * L ^ 7 * (Q * L ^ 2 + P * (x * X2)) * (3 * Q ^ 2)) +
        2 * (c * x ^ 3 * L ^ 9 / Q * ℓ ^ 2) := by ring
  rw [this]
  linarith
set_option maxHeartbeats 1000000 in
theorem sigma3_eventually_weighted (hSW : SiegelWalfisz) :
    ∀ B : ℝ, 0 < B → ∃ K X0 : ℝ, ∀ x : ℝ, X0 ≤ x →
      Sigma3 x (𝒜        x ^ B) ^ 2 ≤ K * x ^ 4 * 𝒜        x ^ 13 / 𝒜        x ^ B := by
  intro B hB
  set A : ℝ := 3 * B with hAdef
  have h7 := lemma1_7_of (bound2_4_of hSW)
  obtain ⟨K7, hK7, hoffb⟩ := Xr_off_le h7 A (by positivity)
  obtain ⟨Kd, hKd, hdiv⟩ := card_divisors_le_log B hB
  obtain ⟨K5, hK5⟩ := bound2_5
  set cΔ : ℝ := 4 * B ^ 2 * |K5| + 1 with hcΔdef
  have hcΔ : 0 ≤ cΔ := by positivity
  set cM : ℝ := 18 + 32 * B ^ 2 with hcMdef
  set Ctot : ℝ := (48 * Kd ^ 2 * cΔ ^ 2) * cM + 6 * (48 * Kd ^ 4 * cΔ * K7) * (1 + 2 ^ A) +
    2 * (48 * Kd ^ 5 * cΔ * K7) * cM with hCtot
  obtain ⟨X0, hX0⟩ := eventually_big B hB 16
  refine ⟨36 * Ctot, X0, fun x hx => ?_⟩
  obtain ⟨hx3, hL1, hQ2, hQ4⟩ := hX0 x hx
  set L := 𝒜        x with hLdef
  set Q := L ^ B with hQdef
  have hx0 : 0 < x := by linarith
  have hQ0 : 0 < Q := by linarith
  have hL0 : 0 < L := by linarith
  have hQs : 4 ≤ Q ^ 2 := by nlinarith
  have hxQ : 16 * Q ^ 2 ≤ x / Q ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hVlow : x / Q ^ 2 - 1 ≤ (⌊x / Q ^ 2⌋₊ : ℝ) := by
    have := 𝓏                    (x / Q ^ 2); linarith
  have hV2 : (2 : ℝ) ≤ ⌊x / Q ^ 2⌋₊ := by linarith
  have hVM : 3 * Q ^ 2 ≤ ⌊x / Q ^ 2⌋₊ := by linarith
  have hlogV : L / 2 ≤ 𝒜        ⌊x / Q ^ 2⌋₊ := by
    have h1 : x / (2 * Q ^ 2) ≤ (⌊x / Q ^ 2⌋₊ : ℝ) := by
      have : x / (2 * Q ^ 2) = (x / Q ^ 2) / 2 := by field_simp
      rw [this]; linarith
    have h2 : 2 * Q ^ 2 ≤ √x := by
      rw [𝖀            (by positivity) hx0.le]; nlinarith
    have hs : 0 < √x := 𝔨.mpr             hx0
    have h3 : √x ≤ x / (2 * Q ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have : √x * √x = x := 𝓬                  hx0.le
      nlinarith
    have := 𝒢               hs (h3.trans h1)
    rw [𝕄             hx0.le] at this
    exact this
  have hΔ : ∀ k ∈ Icc 1 ⌊x⌋₊, |DeltaQ Q k| ≤ cΔ * L * (k.divisors.card : ℝ) := by
    intro k hk
    have hk' := mem_Icc.mp hk
    exact abs_DeltaQ_le B K5 x hB hK5 hL1 hQ2 k hk'.1
      ((𝔤.mpr           hk'.2).trans (𝒦            hx0.le))
  have hS2 := S2_pairs B A K7 Kd cΔ hK7 hKd hcΔ hoffb hdiv x hx3 hL1 hQ2 hV2 hVM hlogV hΔ
  set ℓ : ℝ := 1 + 𝒜        (3 * Q ^ 2) with hℓdef
  have hlogQ : 𝒜        Q = B * 𝒜        L := 𝔩             hL0 B
  have hlog3Q : 𝒜        (3 * Q ^ 2) = 𝒜        3 + 2 * (B * 𝒜        L) := by
    rw [𝔛            (by norm_num) (by positivity), 𝓷           , hlogQ]; push_cast; ring
  have hlog3 : 𝒜        3 ≤ 2 := by
    have := 𝓉                          (show (0 : ℝ) < 3 by norm_num); linarith
  have hlog30 : 0 ≤ 𝒜        3 := 𝒯               (by norm_num)
  have hlL : 0 ≤ 𝒜        L := 𝒯               hL1
  have hlL2 : 𝒜        L ^ 2 ≤ 4 * L := log_sq_le L hL1
  have hℓ1 : 1 ≤ ℓ := by
    rw [hℓdef, hlog3Q]; nlinarith [mul_nonneg hB.le hlL]
  have hℓ2 : ℓ ^ 2 ≤ cM * L := by
    rw [hℓdef, hlog3Q, hcMdef]
    have hu : 1 + (𝒜        3 + 2 * (B * 𝒜        L)) ≤ 3 + 2 * B * 𝒜        L := by linarith
    have hu0 : 0 ≤ 1 + (𝒜        3 + 2 * (B * 𝒜        L)) := by
      nlinarith [mul_nonneg hB.le hlL]
    calc (1 + (𝒜        3 + 2 * (B * 𝒜        L))) ^ 2 ≤ (3 + 2 * B * 𝒜        L) ^ 2 :=
          pow_le_pow_left₀ hu0 hu 2
      _ ≤ 2 * 3 ^ 2 + 2 * (2 * B * 𝒜        L) ^ 2 := by
          nlinarith [sq_nonneg (3 - 2 * B * 𝒜        L)]
      _ = 18 + 8 * B ^ 2 * 𝒜        L ^ 2 := by ring
      _ ≤ 18 + 8 * B ^ 2 * (4 * L) := by gcongr
      _ ≤ (18 + 32 * B ^ 2) * L := by nlinarith
  have hQX : Q ^ 2 * L ^ (-A) = 1 / Q := by
    rw [hQdef, ← 𝒸                , ← 𝓀             hL0.le, ← 𝓃             hL0, hAdef,
      one_div, ← 𝓗             hL0.le]
    congr 1; push_cast; ring
  have hfin := final_arith (48 * Kd ^ 2 * cΔ ^ 2) (48 * Kd ^ 4 * cΔ * K7) (48 * Kd ^ 5 * cΔ * K7)
    cM (2 ^ A) L Q x ℓ (L ^ (-A)) (by positivity) (by positivity) (by positivity)
    (by positivity) hL1 hQ2 (by linarith) hx0 hℓ1 hℓ2 (𝒶                hL0.le _) hQX
  have hS2eq := sum_nT_sq_eq x Q
  have hS2le : ∑ m ∈ mRange x, ∑ n ∈ Icc 1 ⌊3 * x⌋₊,
      (n : ℝ) * T3 ⌊Q⌋₊ ⌊x / Q ^ 2⌋₊ ⌊3 * x⌋₊ (fm x Q m) n ^ 2 ≤ Ctot * x ^ 3 * L ^ 10 / Q := by
    rw [hS2eq]
    refine (sum_le_sum fun r₁ _ => sum_le_sum fun r₂ _ => le_abs_self (Xr x Q r₁ r₂)).trans ?_
    refine hS2.trans ?_
    exact hfin
  have hS20 : 0 ≤ ∑ m ∈ mRange x, ∑ n ∈ Icc 1 ⌊3 * x⌋₊,
      (n : ℝ) * T3 ⌊Q⌋₊ ⌊x / Q ^ 2⌋₊ ⌊3 * x⌋₊ (fm x Q m) n ^ 2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity
  have hLF := lambda_factor_le x
  have hN1 : 1 ≤ ⌊3 * x⌋₊ := 𝓆            (by push_cast; linarith)
  have hN : (⌊3 * x⌋₊ : ℝ) ≤ 3 * x := 𝒦            (by linarith)
  have hlN : 𝒜        ⌊3 * x⌋₊ ≤ 2 * L := by
    have h1 : 𝒜        ⌊3 * x⌋₊ ≤ 𝒜        (x ^ 2) :=
      𝒢               (by exact_mod_cast hN1) (hN.trans (by nlinarith))
    rw [𝓷           ] at h1; push_cast at h1; linarith
  have hlN0 : 0 ≤ 𝒜        ⌊3 * x⌋₊ := 𝔁                       _
  have hLF' : ∑ m ∈ mRange x, ∑ n ∈ Icc 1 ⌊3 * x⌋₊, Λ n ^ 2 / n ≤ 36 * x * L ^ 3 := by
    refine hLF.trans ?_
    calc (⌊3 * x⌋₊ : ℝ) * (𝒜        ⌊3 * x⌋₊ ^ 2 * (1 + 𝒜        ⌊3 * x⌋₊))
        ≤ (3 * x) * ((2 * L) ^ 2 * (1 + 2 * L)) := by
          apply mul_le_mul hN _ (by positivity) (by positivity)
          apply mul_le_mul (pow_le_pow_left₀ hlN0 hlN 2) (by linarith) (by positivity)
            (by positivity)
      _ ≤ (3 * x) * ((2 * L) ^ 2 * (3 * L)) := by gcongr; linarith
      _ = 36 * x * L ^ 3 := by ring
  have hLF0 : 0 ≤ ∑ m ∈ mRange x, ∑ n ∈ Icc 1 ⌊3 * x⌋₊, Λ n ^ 2 / n :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity
  have hmain := sigma3_sq_le_weighted x Q
  calc Sigma3 x Q ^ 2 ≤ _ := hmain
    _ ≤ (36 * x * L ^ 3) * (Ctot * x ^ 3 * L ^ 10 / Q) :=
        mul_le_mul hLF' hS2le hS20 (by positivity)
    _ = 36 * Ctot * x ^ 4 * L ^ 13 / Q := by ring
theorem boundSigma3_of_siegelWalfisz' (hSW : SiegelWalfisz) : BoundSigma3 :=
  boundSigma3_of_eventually (sigma3_eventually_weighted hSW)
theorem theorem1_of_siegelWalfisz (hSW : SiegelWalfisz) : Theorem1 :=
  theorem1_of_sigma3 (boundSigma3_of_siegelWalfisz' hSW) hSW
end LeanLab.HeathBrown1985
end

-- module LeanLab.ChenExplicit.Bridge
open Finset
open scoped ArithmeticFunction.Omega ArithmeticFunction.omega Classical
noncomputable section
namespace LeanLab.ChenExplicit
def kCount (z y : ℝ) (m : ℕ) : ℕ := #(m.primeFactors.filter fun q : ℕ => z ≤ (q : ℝ) ∧ (q : ℝ) < y)
def IsChenTriple (z y : ℝ) (m : ℕ) : Prop :=
  ∃ p₁ p₂ p₃ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ z ≤ p₁ ∧ (p₁ : ℝ) < y ∧ y ≤ p₂ ∧
    p₂ ≤ p₃ ∧ m = p₁ * p₂ * p₃
lemma card_big_le_two {y : ℝ} {m : ℕ} (hsq : Squarefree m) (hy : (m : ℝ) < y ^ 3) :
    #(m.primeFactors.filter fun q : ℕ => y ≤ (q : ℝ)) ≤ 2 := by
  by_contra h
  push Not at h
  set B := (m.primeFactors.filter fun q : ℕ => y ≤ (q : ℝ))
  have hm0 : m ≠ 0 := hsq.ne_zero
  have hy1 : 1 < y := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast 𝓇.mpr                      hm0
    by_contra hc; push Not at hc
    have : y ^ 3 ≤ 1 := by
      rcases le_or_gt 0 y with h0 | h0
      · exact pow_le_one₀ h0 hc
      · nlinarith [sq_nonneg y]
    linarith
  have hdvd : (∏ q ∈ B, q : ℕ) ∣ m := by
    conv_rhs => rw [← 𝓊                                   hsq]
    exact 𝖝                              _ _ _ (filter_subset _ _)
  have hle : ((∏ q ∈ B, q : ℕ) : ℝ) ≤ m := by
    exact_mod_cast 𝓨             (𝓿                  hm0) hdvd
  have hge : y ^ #B ≤ ((∏ q ∈ B, q : ℕ) : ℝ) := by
    push_cast
    rw [← 𝖞                ]
    exact 𝔢                   (fun _ _ => by linarith) (fun q hq => (mem_filter.mp hq).2)
  have : y ^ 3 ≤ y ^ #B := pow_le_pow_right₀ hy1.le h
  linarith
theorem chen_weight (z y : ℝ) (m : ℕ) (hm0 : m ≠ 0) (hz : ∀ q ∈ m.primeFactors, z ≤ (q : ℝ))
    (hy : (m : ℝ) < y ^ 3) :
    1 - (kCount z y m : ℝ) / 2 - (if IsChenTriple z y m then 1 else 0) / 2 ≤
      (if Ω m ≤ 2 then 1 else 0) + (if Squarefree m then 0 else 1) := by
  have hj0 : (0 : ℝ) ≤ (if IsChenTriple z y m then 1 else 0) := by split_ifs <;> norm_num
  have hk0 : (0 : ℝ) ≤ kCount z y m := by positivity
  by_cases hsq : Squarefree m
  swap
  · simp only [hsq, ite_false]; split_ifs <;> linarith
  simp only [hsq, ite_true, add_zero]
  by_cases hΩ : Ω m ≤ 2
  · simp only [hΩ, ite_true]; linarith
  simp only [hΩ, ite_false]
  have hωΩ : ω m = Ω m := (𝓭                                                                   
    hm0).mpr hsq
  have hcard : #m.primeFactors = ω m := by
    rw [𝕵                                           , Nat.primeFactors, List.card_toFinset]
  have h3 : 3 ≤ #m.primeFactors := by omega
  have hsplit := ċ                                     
    (s := m.primeFactors) (fun q : ℕ => (q : ℝ) < y)
  have hbig := card_big_le_two (y := y) hsq hy
  have hbig' : #(m.primeFactors.filter fun q : ℕ => ¬ (q : ℝ) < y) = #(m.primeFactors.filter fun q : ℕ => y ≤ (q : ℝ)) := by
    congr 1; ext q; simp [not_lt]
  have hk : kCount z y m = #(m.primeFactors.filter fun q : ℕ => (q : ℝ) < y) := by
    unfold kCount; congr 1; ext q
    simp only [mem_filter, and_congr_right_iff, and_iff_right_iff_imp]
    intro hq _; exact hz q hq
  rcases 𝕏            (kCount z y m) 2 with hk2 | hk2
  swap
  · have : (2 : ℝ) ≤ kCount z y m := by exact_mod_cast hk2
    linarith
  have hk1 : kCount z y m = 1 := by omega
  have hb2 : #(m.primeFactors.filter fun q : ℕ => y ≤ (q : ℝ)) = 2 := by omega
  have htr : IsChenTriple z y m := by
    rw [hk] at hk1
    obtain ⟨a, ha⟩ := č.mp                  hk1
    obtain ⟨b, c, hbc, hBc⟩ := Č.mp                  hb2
    have haF : a ∈ (m.primeFactors.filter fun q : ℕ => (q : ℝ) < y) := ha ▸ mem_singleton_self a
    have haS : a ∈ m.primeFactors := (mem_filter.mp haF).1
    have hay : (a : ℝ) < y := (mem_filter.mp haF).2
    have hbS : b ∈ (m.primeFactors.filter fun q : ℕ => y ≤ (q : ℝ)) := hBc ▸ by simp
    have hcS : c ∈ (m.primeFactors.filter fun q : ℕ => y ≤ (q : ℝ)) := hBc ▸ by simp
    simp only [mem_filter] at hbS hcS
    have hS : m.primeFactors = insert a {b, c} := by
      have hfe : (m.primeFactors.filter fun q : ℕ => ¬ (q : ℝ) < y) =
          (m.primeFactors.filter fun q : ℕ => y ≤ (q : ℝ)) := by
        ext q; simp [not_lt]
      rw [← Ą                                 (fun q : ℕ => (q : ℝ) < y) m.primeFactors, ha,
        hfe, hBc]
      rfl
    have hab : a ∉ ({b, c} : Finset ℕ) := by
      simp only [mem_insert, mem_singleton, not_or]
      constructor <;> rintro rfl <;> linarith
    have hm : m = a * (b * c) := by
      conv_lhs => rw [← 𝓊                                   hsq, hS]
      rw [𝖛                  hab, 𝖚                hbc]
    rcases le_total b c with hle | hle
    · exact ⟨a, b, c, 𝒥                             haS, 𝒥                             hbS.1,
        𝒥                             hcS.1, hz a haS, hay, hbS.2, hle, by rw [hm, mul_assoc]⟩
    · exact ⟨a, c, b, 𝒥                             haS, 𝒥                             hcS.1,
        𝒥                             hbS.1, hz a haS, hay, hcS.2, hle, by rw [hm]; ring⟩
  simp only [htr, ite_true, hk1]; norm_num
def SiftedBy (N : ℕ) (w : ℝ) (n : ℕ) : Prop :=
  ∀ r : ℕ, r.Prime → (r : ℝ) < w → ¬ r ∣ N → ¬ r ∣ n
def idxA (N : ℕ) (z : ℝ) : Finset ℕ :=
  (range N).filter fun p => p.Prime ∧ ¬ p ∣ N ∧ SiftedBy N z (N - p)
def SA (N : ℕ) (z : ℝ) : ℕ := #(idxA N z)
def qSet (N : ℕ) (z y : ℝ) : Finset ℕ :=
  (range ⌈y⌉₊).filter fun q => q.Prime ∧ z ≤ (q : ℝ) ∧ ¬ q ∣ N
def SAq (N : ℕ) (z : ℝ) (q : ℕ) : ℕ := #((idxA N z).filter fun p => q ∣ N - p)
def sumSAq (N : ℕ) (z y : ℝ) : ℕ := ∑ q ∈ qSet N z y, SAq N z q
def InB (N : ℕ) (z y : ℝ) (b : ℕ) : Prop :=
  ∃ p₁ p₂ p₃ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ z ≤ p₁ ∧ (p₁ : ℝ) < y ∧ y ≤ p₂ ∧ p₂ ≤ p₃ ∧
    p₁ * p₂ * p₃ < N ∧ 𝒱           (p₁ * p₂ * p₃) N ∧ b = N - p₁ * p₂ * p₃
def BSet (N : ℕ) (z y : ℝ) : Finset ℕ := (range N).filter (InB N z y)
def SB (N : ℕ) (z y : ℝ) : ℕ := #((BSet N z y).filter (SiftedBy N y))
lemma not_dvd_N_of_dvd_sub {N p q : ℕ} (hp : p.Prime) (hpN : p < N) (hndvd : ¬ p ∣ N)
    (hq : q.Prime) (hqd : q ∣ N - p) : ¬ q ∣ N := by
  intro hqN
  have : q ∣ p := by
    have := Nat.dvd_sub hqN hqd
    rwa [𝓎                hpN.le] at this
  have hqp : q = p := (𝕁                          hq hp).mp this
  exact hndvd (hqp ▸ hqN)
lemma mem_idxA {N : ℕ} {z : ℝ} {p : ℕ} :
    p ∈ idxA N z ↔ p < N ∧ p.Prime ∧ ¬ p ∣ N ∧ SiftedBy N z (N - p) := by
  simp [idxA]
lemma factors_ge_of_mem_idxA {N : ℕ} {z : ℝ} {p : ℕ} (h : p ∈ idxA N z) :
    ∀ q ∈ (N - p).primeFactors, z ≤ (q : ℝ) := by
  obtain ⟨hpN, hp, hnd, hs⟩ := mem_idxA.mp h
  intro q hq
  have hqp := 𝒥                             hq
  have hqd := 𝓐                           hq
  by_contra hlt; push Not at hlt
  exact hs q hqp hlt (not_dvd_N_of_dvd_sub hp hpN hnd hqp hqd) hqd
lemma sumSAq_eq (N : ℕ) (z y : ℝ) :
    sumSAq N z y = ∑ p ∈ idxA N z, kCount z y (N - p) := by
  unfold sumSAq SAq
  simp_rw [𝕗                 ]
  rw [𝖖              ]
  refine 𝔉                rfl fun p hp => ?_
  rw [← 𝕗                 ]
  unfold kCount
  obtain ⟨hpN, hpp, hnd, _⟩ := mem_idxA.mp hp
  congr 1
  ext q
  simp only [qSet, mem_filter, mem_range, 𝓶                   ]
  constructor
  · rintro ⟨⟨hqc, hq, hzq, _⟩, hqd⟩
    exact ⟨⟨hq, hqd, by omega⟩, hzq, 𝕚.mp           hqc⟩
  · rintro ⟨⟨hq, hqd, _⟩, hzq, hqy⟩
    exact ⟨⟨𝕚.mpr           hqy, hq, hzq, not_dvd_N_of_dvd_sub hpp hpN hnd hq hqd⟩, hqd⟩
lemma sum_inv_sq_Ico_le (a : ℕ) (ha : 2 ≤ a) (n : ℕ) :
    ∑ m ∈ Ico a (a + n), 1 / ((m : ℝ) * m) ≤ 1 / ((a : ℝ) - 1) - 1 / ((a : ℝ) + n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, 𝖘                       (by omega)]
    have ha' : (2 : ℝ) ≤ a := by exact_mod_cast ha
    have key : 1 / (((a + n : ℕ) : ℝ) * ((a + n : ℕ) : ℝ)) ≤
        1 / ((a : ℝ) + n - 1) - 1 / ((a : ℝ) + (n + 1 : ℕ) - 1) := by
      push_cast
      have hn0 : (0 : ℝ) ≤ n := by positivity
      have h1 : (0 : ℝ) < (a : ℝ) + n - 1 := by linarith
      have h2 : (0 : ℝ) < (a : ℝ) + n := by linarith
      rw [show (a : ℝ) + (n + 1) - 1 = a + n by ring, div_sub_div _ _ h1.ne' h2.ne',
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
lemma sum_inv_sq_le (a b : ℕ) (ha : 2 ≤ a) :
    ∑ m ∈ Ico a b, 1 / ((m : ℝ) * m) ≤ 1 / ((a : ℝ) - 1) := by
  have hsub : Ico a b ⊆ Ico a (a + b) := ď                           (by omega)
  have h := sum_inv_sq_Ico_le a ha b
  have h0 : 0 ≤ 1 / ((a : ℝ) + b - 1) := by
    have : (2 : ℝ) ≤ a := by exact_mod_cast ha
    have : (0 : ℝ) ≤ b := by positivity
    apply div_nonneg zero_le_one; linarith
  calc ∑ m ∈ Ico a b, 1 / ((m : ℝ) * m) ≤ ∑ m ∈ Ico a (a + b), 1 / ((m : ℝ) * m) :=
        𝓵                                     hsub (fun _ _ _ => by positivity)
    _ ≤ _ := by linarith
lemma card_nonsqf_le (N : ℕ) (z : ℝ) (hz : 2 ≤ z) :
    (#((idxA N z).filter fun p => ¬ Squarefree (N - p)) : ℝ) ≤ 2 * N / z := by
  set a := ⌈z⌉₊ with ha
  have haz : z ≤ a := 𝕛           z
  have ha2 : 2 ≤ a := by
    have : (2 : ℝ) ≤ a := le_trans hz haz
    exact_mod_cast this
  set Qs := (Ico a (N + 1)).filter 𝓚        
  set T := Qs.biUnion fun q => (Ioc 0 N).filter fun n => q * q ∣ n
  have hmaps : ∀ p ∈ (idxA N z).filter (fun p => ¬ Squarefree (N - p)), N - p ∈ T := by
    intro p hp
    rw [mem_filter] at hp
    obtain ⟨hpA, hsq⟩ := hp
    have hpN := (mem_idxA.mp hpA).1
    rw [Nat.squarefree_iff_prime_squarefree] at hsq
    push Not at hsq
    obtain ⟨q, hq, hqq⟩ := hsq
    have hn0 : N - p ≠ 0 := by omega
    have hqd : q ∣ N - p := Dvd.dvd.trans (Dvd.intro q rfl) hqq
    have hzq := factors_ge_of_mem_idxA hpA q (𝓶.mpr                    ⟨hq, hqd, hn0⟩)
    have hqle : q * q ≤ N - p := 𝓨             (by omega) hqq
    have hq1 : q ≤ q * q := Nat.le_mul_self q
    simp only [T, Qs, mem_biUnion, mem_filter, mem_Ico, mem_Ioc]
    exact ⟨q, ⟨⟨Nat.ceil_le.mpr hzq, by omega⟩, hq⟩, ⟨by omega, by omega⟩, hqq⟩
  have hinj : 𝔦         (fun p => N - p) ((idxA N z).filter (fun p => ¬ Squarefree (N - p))) := by
    intro p₁ h₁ p₂ h₂ he
    have := (mem_idxA.mp (mem_filter.mp h₁).1).1
    have := (mem_idxA.mp (mem_filter.mp h₂).1).1
    simp only at he; omega
  have hcard1 : #((idxA N z).filter fun p => ¬ Squarefree (N - p)) ≤ #T := by
    rw [← ĉ                          hinj]
    exact 𝓔                   (fun n hn => by
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hn
      exact hmaps p hp)
  have hcard2 : #T ≤ ∑ q ∈ Qs, N / (q * q) := by
    refine (Ď                     ).trans (le_of_eq ?_)
    refine 𝔉                rfl fun q _ => ?_
    exact Nat.Ioc_filter_dvd_card_eq_div N (q * q)
  have hz1 : (0 : ℝ) < z - 1 := by linarith
  have hz0 : (0 : ℝ) < z := by linarith
  have hN0 : (0 : ℝ) ≤ N := by positivity
  calc (#((idxA N z).filter fun p => ¬ Squarefree (N - p)) : ℝ)
      ≤ ((∑ q ∈ Qs, N / (q * q) : ℕ) : ℝ) := by exact_mod_cast hcard1.trans hcard2
    _ ≤ ∑ q ∈ Qs, (N : ℝ) * (1 / ((q : ℝ) * q)) := by
        push_cast
        refine 𝔖                 fun q _ => ?_
        rw [mul_one_div]
        exact_mod_cast 𝓼              
    _ ≤ ∑ q ∈ Ico a (N + 1), (N : ℝ) * (1 / ((q : ℝ) * q)) :=
        𝓵                                     (filter_subset _ _) (fun _ _ _ => by positivity)
    _ = (N : ℝ) * ∑ q ∈ Ico a (N + 1), 1 / ((q : ℝ) * q) := by rw [𝔓             ]
    _ ≤ (N : ℝ) * (1 / ((a : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left (sum_inv_sq_le a (N + 1) ha2) hN0
    _ ≤ (N : ℝ) * (1 / (z - 1)) := by
        apply mul_le_mul_of_nonneg_left _ hN0
        exact one_div_le_one_div_of_le hz1 (by linarith)
    _ ≤ 2 * N / z := by
        rw [mul_one_div, div_le_div_iff₀ hz1 hz0]
        nlinarith
lemma card_triple_lt (N : ℕ) (z y : ℝ) (hy : 0 < y) :
    (#((idxA N z).filter fun p => IsChenTriple z y (N - p)) : ℝ) < SB N z y + y := by
  have hsub : (idxA N z).filter (fun p => IsChenTriple z y (N - p)) ⊆
      ((BSet N z y).filter (SiftedBy N y)) ∪ (range ⌈y⌉₊).filter 𝓚         := by
    intro p hp
    rw [mem_filter] at hp
    obtain ⟨hpA, p₁, p₂, p₃, h1, h2, h3, hz1, hy1, hy2, h23, he⟩ := hp
    obtain ⟨hpN, hpp, hnd, _⟩ := mem_idxA.mp hpA
    rw [mem_union]
    by_cases hpy : (p : ℝ) < y
    · right; simp only [mem_filter, mem_range]; exact ⟨𝕚.mpr           hpy, hpp⟩
    left
    push Not at hpy
    have hpos : 0 < p := hpp.pos
    simp only [BSet, mem_filter, mem_range]
    refine ⟨⟨hpN, p₁, p₂, p₃, h1, h2, h3, hz1, hy1, hy2, h23, by omega, ?_, by omega⟩, ?_⟩
    · rw [← he]
      exact 𝕥                  fun k hk hk1 hk2 =>
        not_dvd_N_of_dvd_sub hpp hpN hnd hk hk1 hk2
    · intro r hr hry _ hrp
      have := (𝕁                          hr hpp).mp hrp
      subst this; linarith
  have hprimes : (#((range ⌈y⌉₊).filter 𝓚        ) : ℝ) < y := by
    have hs : (range ⌈y⌉₊).filter 𝓚         ⊆ (range ⌈y⌉₊).erase 0 := by
      intro p hp
      rw [mem_filter] at hp
      exact mem_erase.mpr ⟨hp.2.ne_zero, hp.1⟩
    have hc := 𝓔                   hs
    rcases 𝒵                  ⌈y⌉₊ with h0 | h0
    · rw [h0]; simpa using hy
    rw [𝕀                        (by simp [h0]), card_range] at hc
    have hlt := Nat.ceil_lt_add_one hy.le
    have : ((#((range ⌈y⌉₊).filter 𝓚        ) : ℕ) : ℝ) ≤ ((⌈y⌉₊ - 1 : ℕ) : ℝ) := by
      exact_mod_cast hc
    rw [𝓮            (by omega)] at this
    push_cast at this
    linarith
  have := 𝓔                   hsub
  have h2 := (this.trans (𝕎                    _ _))
  have h3 : (#((idxA N z).filter fun p => IsChenTriple z y (N - p)) : ℝ) ≤
      (SB N z y : ℝ) + #((range ⌈y⌉₊).filter 𝓚        ) := by
    unfold SB; exact_mod_cast h2
  linarith
lemma card_omega_le_chenCount (N : ℕ) (z : ℝ) :
    #((idxA N z).filter fun p => Ω (N - p) ≤ 2) ≤ chenCount N := by
  unfold chenCount
  apply 𝓔                  
  intro p hp
  simp only [mem_filter, mem_range] at hp ⊢
  obtain ⟨hpA, hΩ⟩ := hp
  obtain ⟨hpN, hpp, _, _⟩ := mem_idxA.mp hpA
  exact ⟨hpN, hpp, by omega, hΩ⟩
theorem chen_inequality (N : ℕ) (z y : ℝ) (hz : 2 ≤ z) (hy : 0 < y) (hNy : (N : ℝ) ≤ y ^ 3) :
    (SA N z : ℝ) - (sumSAq N z y : ℝ) / 2 - (SB N z y : ℝ) / 2 - 2 * N / z - y <
      chenCount N := by
  set I := idxA N z
  have hpt : ∀ p ∈ I, 1 - (kCount z y (N - p) : ℝ) / 2 -
      (if IsChenTriple z y (N - p) then 1 else 0) / 2 ≤
      (if Ω (N - p) ≤ 2 then 1 else 0) + (if Squarefree (N - p) then 0 else 1) := by
    intro p hp
    have hpN := (mem_idxA.mp hp).1
    have hp0 := (mem_idxA.mp hp).2.1.pos
    apply chen_weight z y (N - p) (by omega) (factors_ge_of_mem_idxA hp)
    have : ((N - p : ℕ) : ℝ) < N := by exact_mod_cast (show N - p < N by omega)
    linarith
  have hsum := 𝔖                 hpt
  rw [𝖗                     ] at hsum
  simp only [𝖑                     , 𝕢               , nsmul_eq_mul, mul_one,
    ← 𝖕             ] at hsum
  have e1 : ∑ p ∈ I, (if Ω (N - p) ≤ 2 then (1 : ℝ) else 0) =
      #(I.filter fun p => Ω (N - p) ≤ 2) := 𝔭                _ _
  have e2 : ∑ p ∈ I, (if Squarefree (N - p) then (0 : ℝ) else 1) =
      #(I.filter fun p => ¬ Squarefree (N - p)) := by
    rw [← 𝔭               ]; refine 𝔉                rfl fun p _ => ?_; split_ifs <;> simp_all
  have e3 : ∑ p ∈ I, (if IsChenTriple z y (N - p) then (1 : ℝ) else 0) =
      #(I.filter fun p => IsChenTriple z y (N - p)) := 𝔭                _ _
  have e4 : ∑ p ∈ I, (kCount z y (N - p) : ℝ) = sumSAq N z y := by
    rw [sumSAq_eq]; push_cast; rfl
  rw [e1, e2, e3, e4] at hsum
  have h1 : (#(I.filter fun p => Ω (N - p) ≤ 2) : ℝ) ≤ chenCount N := by
    exact_mod_cast card_omega_le_chenCount N z
  have h2 := card_nonsqf_le N z hz
  have h3 := card_triple_lt N z y hy
  have hSA : (SA N z : ℝ) = #I := rfl
  rw [hSA]
  linarith
lemma rpow_256_eighth : (256 : ℝ) ^ ((1 : ℝ) / 8) = 2 := by
  rw [show (256 : ℝ) = 2 ^ (8 : ℝ) by norm_num, ← 𝓀             (by norm_num)]
  norm_num
theorem lemma37 (N : ℕ) (hN : 256 ≤ N) :
    (SA N ((N : ℝ) ^ ((1 : ℝ) / 8)) : ℝ)
      - (sumSAq N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3)) : ℝ) / 2
      - (SB N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3)) : ℝ) / 2
      - 2 * (N : ℝ) ^ ((7 : ℝ) / 8) - (N : ℝ) ^ ((1 : ℝ) / 3) < chenCount N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hz : 2 ≤ (N : ℝ) ^ ((1 : ℝ) / 8) := by
    rw [← rpow_256_eighth]
    exact 𝒹                 (by norm_num) (by exact_mod_cast hN) (by norm_num)
  have hy : 0 < (N : ℝ) ^ ((1 : ℝ) / 3) := 𝒲                    hN0 _
  have hy3 : (N : ℝ) ≤ ((N : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 := by
    rw [← 𝒸                , ← 𝓀             hN0.le]; norm_num
  have h78 : 2 * (N : ℝ) ^ ((7 : ℝ) / 8) = 2 * N / (N : ℝ) ^ ((1 : ℝ) / 8) := by
    rw [show (7 : ℝ) / 8 = 1 - 1 / 8 by norm_num, 𝕂             hN0, 𝓰            , mul_div_assoc]
  rw [h78]
  exact chen_inequality N _ _ hz hy hy3
end LeanLab.ChenExplicit
end

-- module LeanLab.ChenExplicit.Assembly
open Finset Real
open scoped ArithmeticFunction.Omega ArithmeticFunction.omega
noncomputable section
namespace LeanLab.ChenExplicit
lemma tsum_inv_sub_one_sq_le :
    ∑' n : ℕ, 1 / ((n : ℝ) - 1) ^ 2 ≤ 3 := by
  have hs := summable_inv_sub_one_sq
  rw [hs.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hs).tsum_eq_zero_add]
  have hz := hasSum_zeta_two
  have h1 : HasSum (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) (π ^ 2 / 6) := by
    have := (hasSum_nat_add_iff' 1).mpr hz
    simpa using this
  have h2 : ∑' n : ℕ, (1 : ℝ) / (((n + 1 + 1 : ℕ) : ℝ) - 1) ^ 2 = π ^ 2 / 6 := by
    rw [← h1.tsum_eq]; congr 1; ext n; push_cast; ring_nf
  simp only [𝕊            , 𝕐           , zero_add] at h2 ⊢
  rw [h2]
  have := pi_lt_d2
  have := pi_pos
  norm_num
  nlinarith
theorem twinC_ge : exp (-6) ≤ twinC := by
  set f : {p : ℕ // p.Prime ∧ 2 < p} → ℝ := fun p => 1 - 1 / ((p : ℝ) - 1) ^ 2 with hf
  set x : {p : ℕ // p.Prime ∧ 2 < p} → ℝ := fun p => 1 / ((p : ℝ) - 1) ^ 2 with hx
  have hge : ∀ p : {p : ℕ // p.Prime ∧ 2 < p}, (2 : ℝ) ≤ (p : ℝ) - 1 := by
    intro p
    have : (3 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.2.2
    linarith
  have hx4 : ∀ p, x p ≤ 1 / 4 := by
    intro p
    have h2 := hge p
    simp only [hx]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hx0 : ∀ p, 0 ≤ x p := fun p => by simp only [hx]; positivity
  have hpos : ∀ p, 0 < f p := by
    intro p; have := hx4 p; simp only [hf]; simp only [hx] at this; linarith
  have hs : Summable x := summable_inv_sub_one_sq.subtype _
  have hlog : Summable (fun p => 𝒜        (f p)) := by
    have := 𝔥                                     hs.neg
    refine this.congr fun p => ?_
    simp only [hf, hx]; ring_nf
  have hpt : ∀ p, -2 * x p ≤ 𝒜        (f p) := by
    intro p
    have h1 := ė                              (hpos p)
    have hxp := hx4 p
    have hx0p := hx0 p
    have hfp : f p = 1 - x p := rfl
    rw [hfp] at h1 ⊢
    have h3 : (1 - x p)⁻¹ ≤ 1 + 2 * x p := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
    linarith
  have hsum1 : ∑' p, -2 * x p ≤ ∑' p, 𝒜        (f p) :=
    Summable.tsum_le_tsum hpt (hs.mul_left (-2)) hlog
  rw [tsum_mul_left] at hsum1
  have hsub : ∑' p, x p ≤ ∑' n : ℕ, 1 / ((n : ℝ) - 1) ^ 2 :=
    Summable.tsum_subtype_le (fun n : ℕ => 1 / ((n : ℝ) - 1) ^ 2) {p | p.Prime ∧ 2 < p}
      (fun n => by positivity) summable_inv_sub_one_sq
  have h3 := tsum_inv_sub_one_sq_le
  have hT : twinC = exp (∑' p, 𝒜        (f p)) := by
    rw [𝕌                       hpos hlog]; rfl
  rw [hT]
  exact exp_le_exp.mpr (by linarith)
theorem U_ge (N : ℕ) : (1 : ℝ) / 1000 ≤ U N := by
  unfold U
  have h1 := one_le_oddFactor N
  have h2 := twinC_ge
  have hγ := eulerMascheroniConstant_lt_two_thirds
  have h3 : exp (-1) ≤ exp (-eulerMascheroniConstant) := exp_le_exp.mpr (by linarith)
  have h7 : exp 7 ≤ 2000 := by
    have := exp_one_lt_d9
    have e : exp 7 = exp 1 ^ 7 := by rw [exp_one_pow]; norm_num
    rw [e]
    calc exp 1 ^ 7 ≤ (2.7182818286 : ℝ) ^ 7 := pow_le_pow_left₀ (exp_pos 1).le this.le 7
      _ ≤ 2000 := by norm_num
  have h4 : (1 : ℝ) / 1000 ≤ 2 * exp (-1) * exp (-6) := by
    rw [mul_assoc, ← exp_add]
    have : exp (-1 + -6) = (exp 7)⁻¹ := by rw [← exp_neg]; norm_num
    rw [this]
    have := exp_pos 7
    rw [show 2 * (exp 7)⁻¹ = 2 / exp 7 by ring, le_div_iff₀ this]
    linarith
  calc (1 : ℝ) / 1000 ≤ 2 * exp (-1) * exp (-6) * 1 := by linarith
    _ ≤ _ := by
      apply mul_le_mul _ h1 zero_le_one (by have := twinC_pos; positivity)
      apply mul_le_mul _ h2 (by positivity) (by positivity)
      linarith
lemma exp_32_7_gt : (6 * 10 ^ 13 : ℝ) ≤ exp (327 / 10) := by
  have := exp_one_gt_d9
  have e : exp 32 = exp 1 ^ 32 := by rw [exp_one_pow]; norm_num
  have h1 : exp 32 ≤ exp (327 / 10) := exp_le_exp.mpr (by norm_num)
  have h2 : (2.7182818283 : ℝ) ^ 32 ≤ exp 1 ^ 32 := pow_le_pow_left₀ (by norm_num) this.le 32
  have h3 : (6 * 10 ^ 13 : ℝ) ≤ (2.7182818283 : ℝ) ^ 32 := by norm_num
  linarith
lemma big_exp (L : ℝ) (hL : exp (327 / 10) ≤ L) : 3 * 10 ^ 15 * L ^ 2 ≤ exp (L / 8) := by
  have hL6 := exp_32_7_gt
  have hL0 : 0 ≤ L / 8 := by linarith
  have h := 𝔵                             (L / 8) hL0 4
  have hf : (𝖁             4 : ℝ) = 24 := by norm_num [𝖁            ]
  rw [hf] at h
  have hL2 : (36 * 10 ^ 26 : ℝ) ≤ L ^ 2 := by nlinarith
  have : 3 * 10 ^ 15 * L ^ 2 ≤ (L / 8) ^ 4 / 24 := by
    have : (L / 8) ^ 4 / 24 = L ^ 2 * L ^ 2 / 98304 := by ring
    rw [this, le_div_iff₀ (by norm_num)]
    nlinarith [sq_nonneg L]
  linarith
abbrev zN (N : ℕ) : ℝ := (N : ℝ) ^ ((1 : ℝ) / 8)
abbrev yN (N : ℕ) : ℝ := (N : ℝ) ^ ((1 : ℝ) / 3)
abbrev mainTerm (N : ℕ) : ℝ := U N * N / 𝒜        N ^ 2
def Thm44Bound (cA : ℕ → ℝ) : Prop :=
  ∀ N : ℕ, Even N → exp (exp (327 / 10)) < N → cA N * mainTerm N < SA N (zN N)
def Thm50Bound (cQ : ℕ → ℝ) : Prop :=
  ∀ N : ℕ, Even N → exp (exp (327 / 10)) < N → (sumSAq N (zN N) (yN N) : ℝ) < cQ N * mainTerm N
def Thm51Bound (cB : ℕ → ℝ) : Prop :=
  ∀ N : ℕ, Even N → exp (exp (327 / 10)) < N → (SB N (zN N) (yN N) : ℝ) < cB N * mainTerm N
def Section9Margin (cA cQ cB : ℕ → ℝ) : Prop :=
  ∀ N : ℕ, Even N → exp (exp (327 / 10)) < N →
    2 / 10000 + 1 / 10 ^ 12 ≤ cA N - cQ N / 2 - cB N / 2
theorem BJS3_of_sieveBounds (cA cQ cB : ℕ → ℝ) (hA : Thm44Bound cA) (hQ : Thm50Bound cQ)
    (hB : Thm51Bound cB) (hm : Section9Margin cA cQ cB) : BJS3 := by
  intro N hEven hN
  have hpos : (0 : ℝ) < N := lt_trans (exp_pos _) hN
  set L := 𝒜        N with hLdef
  have hL : exp (327 / 10) < L := (Ĝ                      hpos).mpr hN
  have hL6 := exp_32_7_gt
  have hL0 : 0 < L := by linarith
  have hNe : (N : ℝ) = exp L := (exp_log hpos).symm
  have hz : zN N = exp (L / 8) := by
    simp only [zN]; rw [rpow_def_of_pos hpos, ← hLdef]; ring_nf
  have hy : yN N = exp (L / 3) := by
    simp only [yN]; rw [rpow_def_of_pos hpos, ← hLdef]; ring_nf
  have hz2 : 2 ≤ zN N := by
    rw [hz]; have := add_one_le_exp (L / 8); linarith
  have hy0 : 0 < yN N := by rw [hy]; exact exp_pos _
  have hy3 : (N : ℝ) ≤ yN N ^ 3 := by
    rw [hy, ← exp_nat_mul, hNe]; apply exp_le_exp.mpr; push_cast; linarith
  have hchen := chen_inequality N (zN N) (yN N) hz2 hy0 hy3
  have h1 := hA N hEven hN
  have h2 := hQ N hEven hN
  have h3 := hB N hEven hN
  have hmN := hm N hEven hN
  have hU := U_ge N
  have hL2 : 0 < L ^ 2 := by positivity
  have hM0 : 0 < mainTerm N := by
    have := U_pos N
    simp only [mainTerm]; positivity
  have hE : 2 * (N : ℝ) / zN N + yN N ≤ 1 / 10 ^ 12 * mainTerm N := by
    have hbig := big_exp L hL.le
    have e1 : 2 * (N : ℝ) / zN N = 2 * exp (7 * L / 8) := by
      rw [hz, hNe, mul_div_assoc, ← exp_sub]; ring_nf
    have e2 : yN N ≤ exp (7 * L / 8) := by rw [hy]; exact exp_le_exp.mpr (by linarith)
    have e3 : exp L = exp (7 * L / 8) * exp (L / 8) := by rw [← exp_add]; ring_nf
    have hM : 1 / 1000 * exp L / L ^ 2 ≤ mainTerm N := by
      simp only [mainTerm]; rw [← hLdef, ← hNe]
      apply div_le_div_of_nonneg_right _ hL2.le
      rw [hNe]; exact mul_le_mul_of_nonneg_right hU (exp_pos _).le
    have h7 := exp_pos (7 * L / 8)
    have : 3 * exp (7 * L / 8) ≤ 1 / 10 ^ 12 * (1 / 1000 * exp L / L ^ 2) := by
      rw [e3, show 1 / 10 ^ 12 * (1 / 1000 * (exp (7 * L / 8) * exp (L / 8)) / L ^ 2) =
        exp (7 * L / 8) * exp (L / 8) / (10 ^ 15 * L ^ 2) by ring, le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hbig h7.le]
    linarith
  have hfin := mul_le_mul_of_nonneg_right hmN hM0.le
  have hgoal : (2 / 10000 : ℝ) * U N * N / 𝒜        N ^ 2 = 2 / 10000 * mainTerm N := by
    simp only [mainTerm]; ring
  rw [hgoal]
  nlinarith
end LeanLab.ChenExplicit
end

-- module LeanLab.ExceptionalSet.Statements
namespace LeanLab.ExceptionalSet
open Real Filter Topology
open scoped Classical
noncomputable def E (X : ℕ) : ℕ :=
  ((𝖂          4 X).filter (fun n => Even n ∧ ¬ IsGoldbachSum n)).card
theorem E_le (X : ℕ) : E X ≤ X := by
  unfold E
  refine (Ċ                     _ _).trans ?_
  simp only [𝓁           ]; omega
theorem E_eq_zero_of_upTo {N : ℕ} (h : EvenGoldbachUpTo N) (X : ℕ) (hX : X ≤ N) : E X = 0 := by
  unfold E
  rw [𝔣                  , ą                         ]
  intro n hn ⟨he, hng⟩
  simp only [𝔸             ] at hn
  exact hng (h n he hn.1 (hn.2.trans hX))
theorem binaryGoldbach_iff : BinaryGoldbach ↔ ∀ X, E X = 0 := by
  constructor
  · intro h X
    exact E_eq_zero_of_upTo (N := X) (fun n he h4 _ => h n he h4) X le_rfl
  · intro h n he h4
    by_contra hng
    have : 0 < E n := by
      unfold E
      apply 𝕦.mpr              
      exact ⟨n, by simp [𝔸             , h4, he, hng]⟩
    rw [h n] at this; exact lt_irrefl 0 this
def DensityZero : Prop := Tendsto (fun X : ℕ => (E X : ℝ) / X) atTop (𝓝 0)
def LogPowerSaving : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ X : ℕ, 2 ≤ X → (E X : ℝ) ≤ C * X / 𝒜        X ^ A
def PowerBound (θ : ℝ) : Prop := ∃ C : ℝ, ∀ X : ℕ, 1 ≤ X → (E X : ℝ) ≤ C * (X : ℝ) ^ θ
def PowerSaving : Prop := ∃ δ : ℝ, 0 < δ ∧ PowerBound (1 - δ)
def EventuallyBelow (θ : ℝ) : Prop := ∃ X0 : ℕ, ∀ X : ℕ, X0 ≤ X → (E X : ℝ) < (X : ℝ) ^ θ
def vanDerCorput_stmt : Prop := DensityZero
def chudakov_stmt : Prop := DensityZero
def vanDerCorput_chudakov_strong_stmt : Prop := LogPowerSaving
def estermann_stmt : Prop := LogPowerSaving
theorem powerBound_mono {θ θ' : ℝ} (hθ : θ ≤ θ') (h : PowerBound θ) : PowerBound θ' := by
  obtain ⟨C, hC⟩ := h
  refine ⟨max C 0, fun X hX => ?_⟩
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  calc (E X : ℝ) ≤ C * (X : ℝ) ^ θ := hC X hX
    _ ≤ max C 0 * (X : ℝ) ^ θ := by
        gcongr; exact le_max_left _ _
    _ ≤ max C 0 * (X : ℝ) ^ θ' :=
        mul_le_mul_of_nonneg_left (𝓣                                hX1 hθ) (le_max_right _ _)
theorem powerBound_of_eventuallyBelow {θ : ℝ} (hθ : 0 ≤ θ) (h : EventuallyBelow θ) :
    PowerBound θ := by
  obtain ⟨X0, hX0⟩ := h
  refine ⟨X0 + 1, fun X hX => ?_⟩
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hpow : (1 : ℝ) ≤ (X : ℝ) ^ θ := 𝔎                hX1 hθ
  rcases 𝕏            X X0 with hlt | hge
  · have hE : (E X : ℝ) ≤ X := by exact_mod_cast E_le X
    have : (X : ℝ) ≤ X0 := by exact_mod_cast hlt.le
    nlinarith
  · have := hX0 X hge
    nlinarith
theorem eventuallyBelow_of_powerBound {θ θ' : ℝ} (hθ : θ < θ') (h : PowerBound θ) :
    EventuallyBelow θ' := by
  obtain ⟨C, hC⟩ := h
  have ht : Tendsto (fun X : ℕ => (X : ℝ) ^ (θ' - θ)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  obtain ⟨X0, hX0⟩ := (ht.eventually_gt_atTop (max C 0)).exists_forall_of_atTop
  refine ⟨max X0 1, fun X hX => ?_⟩
  have hX1 : (1 : ℕ) ≤ X := le_of_max_le_right hX
  have hXpos : (0 : ℝ) < X := by exact_mod_cast hX1
  have hbig := hX0 X (le_of_max_le_left hX)
  have hpos : (0 : ℝ) < (X : ℝ) ^ θ := 𝒲                    hXpos θ
  calc (E X : ℝ) ≤ C * (X : ℝ) ^ θ := hC X hX1
    _ ≤ max C 0 * (X : ℝ) ^ θ := by gcongr; exact le_max_left _ _
    _ < (X : ℝ) ^ (θ' - θ) * (X : ℝ) ^ θ := by gcongr
    _ = (X : ℝ) ^ θ' := by rw [← 𝓃             hXpos]; ring_nf
theorem logPowerSaving_of_powerBound {θ : ℝ} (hθ : θ < 1) (h : PowerBound θ) :
    LogPowerSaving := by
  obtain ⟨C, hC⟩ := h
  intro A hA
  set ε : ℝ := (1 - θ) / A with hε
  have hεpos : 0 < ε := div_pos (by linarith) hA
  refine ⟨max C 0 * (1 / ε ^ A), fun X hX => ?_⟩
  have hX1 : (1 : ℕ) ≤ X := by omega
  have hXr : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hXpos : (0 : ℝ) < X := by linarith
  have hlogpos : 0 < 𝒜        X := 𝒴            (by linarith)
  have hlogA : 0 < 𝒜        X ^ A := 𝒲                    hlogpos A
  have hlog : 𝒜        X ≤ (X : ℝ) ^ ε / ε := 𝔏                    hXpos.le hεpos
  have hkey : 𝒜        X ^ A ≤ (X : ℝ) ^ (1 - θ) / ε ^ A := by
    calc 𝒜        X ^ A ≤ ((X : ℝ) ^ ε / ε) ^ A :=
          𝒹                 hlogpos.le hlog hA.le
      _ = (X : ℝ) ^ (1 - θ) / ε ^ A := by
          rw [𝓱             (𝒶                hXpos.le _) hεpos.le, ← 𝓀             hXpos.le]
          congr 2
          rw [hε]; field_simp
  have hEX := hC X hX1
  have hC0 : (E X : ℝ) ≤ max C 0 * (X : ℝ) ^ θ :=
    hEX.trans (by gcongr; exact le_max_left _ _)
  rw [le_div_iff₀ hlogA]
  have hM : 0 ≤ max C 0 := le_max_right _ _
  have hθpos : 0 < (X : ℝ) ^ θ := 𝒲                    hXpos θ
  calc (E X : ℝ) * 𝒜        X ^ A ≤ max C 0 * (X : ℝ) ^ θ * ((X : ℝ) ^ (1 - θ) / ε ^ A) := by
        apply mul_le_mul hC0 hkey hlogA.le (by positivity)
    _ = max C 0 * (1 / ε ^ A) * ((X : ℝ) ^ θ * (X : ℝ) ^ (1 - θ)) := by ring
    _ = max C 0 * (1 / ε ^ A) * X := by
        rw [← 𝓃             hXpos]; norm_num
theorem densityZero_of_logPowerSaving (h : LogPowerSaving) : DensityZero := by
  obtain ⟨C, hC⟩ := h 1 one_pos
  have hlog : Tendsto (fun X : ℕ => C / 𝒜        X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (𝔜.comp                      tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog ?_ ?_
  · exact Eventually.of_forall fun X => by positivity
  · filter_upwards [eventually_ge_atTop 2] with X hX
    have hXr : (2 : ℝ) ≤ X := by exact_mod_cast hX
    have hXpos : (0 : ℝ) < X := by linarith
    have hlogpos : 0 < 𝒜        X := 𝒴            (by linarith)
    have := hC X hX
    rw [𝓰            ] at this
    rw [div_le_div_iff₀ hXpos hlogpos]
    calc (E X : ℝ) * 𝒜        X ≤ (C * X / 𝒜        X) * 𝒜        X := by gcongr
      _ = C * X := by field_simp
theorem pintz_of_zhao (h : PowerBound (7 / 10)) : EventuallyBelow 0.72 :=
  eventuallyBelow_of_powerBound (by norm_num) h
theorem lu_of_pintz (h : EventuallyBelow 0.72) : PowerBound 0.879 :=
  powerBound_mono (by norm_num) (powerBound_of_eventuallyBelow (by norm_num) h)
theorem li_of_lu (h : PowerBound 0.879) : PowerBound 0.914 := powerBound_mono (by norm_num) h
theorem montgomeryVaughan_of_li (h : PowerBound 0.914) : PowerSaving :=
  ⟨0.086, by norm_num, by convert h using 1; norm_num⟩
theorem montgomeryVaughan_of_lu (h : PowerBound 0.879) : PowerSaving :=
  ⟨0.121, by norm_num, by convert h using 1; norm_num⟩
theorem estermann_of_montgomeryVaughan (h : PowerSaving) : LogPowerSaving := by
  obtain ⟨δ, hδ, hb⟩ := h
  exact logPowerSaving_of_powerBound (by linarith) hb
theorem densityZero_of_estermann (h : LogPowerSaving) : DensityZero :=
  densityZero_of_logPowerSaving h
theorem vanDerCorput_of_strong (h : LogPowerSaving) : DensityZero :=
  densityZero_of_logPowerSaving h
theorem all_of_zhao (h : PowerBound (7 / 10)) :
    EventuallyBelow 0.72 ∧ PowerBound 0.879 ∧ PowerSaving ∧ LogPowerSaving ∧ DensityZero := by
  have h1 := pintz_of_zhao h
  have h2 := lu_of_pintz h1
  have h3 := montgomeryVaughan_of_lu h2
  have h4 := estermann_of_montgomeryVaughan h3
  exact ⟨h1, h2, h3, h4, densityZero_of_estermann h4⟩
theorem zhao_of_binaryGoldbach (h : BinaryGoldbach) : PowerBound (7 / 10) :=
  ⟨0, fun X _ => by simp [binaryGoldbach_iff.mp h X]⟩
end LeanLab.ExceptionalSet

-- module LeanLab.HeathBrown1985.Bridge
noncomputable section
namespace LeanLab.HeathBrown1985
open Real Finset
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius
open scoped Classical
theorem moebius_identity {q d : ℕ} (hd : d ∣ q) :
    (μ q : ℝ) ^ 2 * (μ d : ℝ) = (μ q : ℝ) * (μ (q / d) : ℝ) := by
  by_cases hq : μ q = 0
  · simp [hq]
  · have hsq : Squarefree q := 𝕰.mp                                                 hq
    obtain ⟨e, rfl⟩ := hd
    have hq0 : 0 < d * e := 𝓿                  (Squarefree.ne_zero hsq)
    have hd0 : 0 < d := Nat.pos_of_mul_pos_right hq0
    have he : d * e / d = e := 𝓂                       e hd0
    rw [he]
    have hcop : d.Coprime e := Nat.coprime_of_squarefree_mul hsq
    have hmul : μ (d * e) = μ d * μ e :=
      𝕳.map_mul_of_coprime                                           hcop
    have hsd : Squarefree d := Squarefree.of_mul_left hsq
    have hse : Squarefree e := Squarefree.of_mul_right hsq
    have h1 : (μ d : ℝ) ^ 2 = 1 := by
      exact_mod_cast 𝔃                                                  hsd
    have h2 : (μ e : ℝ) ^ 2 = 1 := by
      exact_mod_cast 𝔃                                                  hse
    have hm : (μ (d * e) : ℝ) = (μ d : ℝ) * (μ e : ℝ) := by exact_mod_cast hmul
    rw [hm]
    linear_combination ((μ d : ℝ) * (μ e : ℝ) ^ 2) * h1
theorem lambdaQ_eq_ramanujan (Q : ℝ) (n : ℕ) :
    LambdaQ Q n = ∑ q ∈ Icc 1 ⌊Q⌋₊, ((μ q : ℝ) / (𝒞           q : ℝ)) * ramanujan q n := by
  unfold LambdaQ ramanujan
  apply 𝔉                rfl
  intro q _
  rw [𝔓             , 𝔓             ]
  apply 𝔉                rfl
  intro d hd
  have hdq : d ∣ q := (𝕼.mp               (𝔂                       hd)).2
  have := moebius_identity (q := q) (d := d) hdq
  by_cases hφ : (𝒞           q : ℝ) = 0
  · simp [hφ]
  · field_simp
    linear_combination (d : ℝ) * this
theorem singular_ge {m : ℕ} (hm : Even m) : 2 * exp (-6) ≤ singular m := by
  unfold singular
  rw [if_pos hm]
  have hprod : (1 : ℝ) ≤ ∏ p ∈ m.primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
    apply 𝕖                 
    intro p hp
    simp only [𝓡                ] at hp
    have h3 : (3 : ℝ) ≤ p := by exact_mod_cast hp.2
    rw [le_div_iff₀ (by linarith)]
    linarith
  have ht := ChenExplicit.twinC_ge
  have he : 0 < exp (-6 : ℝ) := exp_pos _
  calc 2 * exp (-6) ≤ 2 * ChenExplicit.twinC := by linarith
    _ = 2 * ChenExplicit.twinC * 1 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hprod (by linarith)
theorem N2_eq_zero {x : ℝ} {m : ℕ} (h : ¬ IsGoldbachSum m) : N2 x m = 0 := by
  unfold N2
  apply 𝖔                 
  intro p hp
  simp only [𝓡                , 𝔊               ] at hp
  exact absurd ⟨p, m - p, hp.2.1, hp.2.2.1, by omega⟩ h
theorem block_bound (hT : Theorem1) (C : ℝ) (hC : 0 < C) : ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 2 ≤ x →
    (excCount (2 * x) (3 * x) : ℝ) ≤ K * x * 𝒜        x ^ (-C) := by
  obtain ⟨K, hK⟩ := hT C hC
  have he : 0 < 2 * exp (-6 : ℝ) := by positivity
  refine ⟨max K 0 / (2 * exp (-6)), div_nonneg (le_max_right _ _) he.le, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  set S := (range (⌊3 * x⌋₊ + 1)).filter (fun m : ℕ => 2 * x < (m : ℝ)) with hS
  set T := (range (⌊3 * x⌋₊ + 1)).filter
    (fun m : ℕ => 2 * x < ((m : ℕ) : ℝ) ∧ Even m ∧ ¬ IsGoldbachSum m) with hT'
  have hTS : T ⊆ S := by
    intro m hm
    simp only [hT', hS, 𝓡                ] at hm ⊢
    exact ⟨hm.1, hm.2.1⟩
  have h1 : (T.card : ℝ) * (x * (2 * exp (-6))) ≤ ∑ m ∈ S, |N2 x m - x * singular m| := by
    calc (T.card : ℝ) * (x * (2 * exp (-6))) = ∑ _m ∈ T, x * (2 * exp (-6)) := by
          rw [𝕢               , nsmul_eq_mul]
      _ ≤ ∑ m ∈ T, |N2 x m - x * singular m| := by
          apply 𝔖                
          intro m hm
          simp only [hT', 𝓡                ] at hm
          rw [N2_eq_zero hm.2.2.2, zero_sub, abs_neg]
          have hs := singular_ge hm.2.2.1
          rw [abs_of_nonneg (mul_nonneg hx0.le (by linarith))]
          exact mul_le_mul_of_nonneg_left hs hx0.le
      _ ≤ ∑ m ∈ S, |N2 x m - x * singular m| :=
          𝓵                                     hTS (fun _ _ _ => abs_nonneg _)
  have h2 := hK x hx
  have hL : 0 ≤ 𝒜        x ^ (-C) := 𝒶                (𝒯               (by linarith)) _
  have h3 : K * x ^ 2 * 𝒜        x ^ (-C) ≤ max K 0 * x ^ 2 * 𝒜        x ^ (-C) := by
    gcongr; exact le_max_left _ _
  have hcount : excCount (2 * x) (3 * x) = T.card := rfl
  rw [hcount]
  have hpos : 0 < x * (2 * exp (-6 : ℝ)) := mul_pos hx0 he
  have key : (T.card : ℝ) * (x * (2 * exp (-6))) ≤
      (max K 0 / (2 * exp (-6)) * x * 𝒜        x ^ (-C)) * (x * (2 * exp (-6))) := by
    have : (max K 0 / (2 * exp (-6)) * x * 𝒜        x ^ (-C)) * (x * (2 * exp (-6))) =
        max K 0 * x ^ 2 * 𝒜        x ^ (-C) := by
      field_simp
    rw [this]; linarith
  exact le_of_mul_le_mul_right key hpos
theorem excCount_split (a b c : ℝ) : excCount a c ≤ excCount a b + excCount b c := by
  unfold excCount
  refine le_trans (𝓔                   ?_) (𝕎                    _ _)
  intro m hm
  simp only [𝓡                , 𝔊               , Ā               ] at hm ⊢
  by_cases hb : (m : ℝ) ≤ b
  · left
    have : m ≤ ⌊b⌋₊ := 𝓆            hb
    exact ⟨by omega, hm.2⟩
  · right
    exact ⟨hm.1, lt_of_not_ge hb, hm.2.2⟩
theorem excCount_zero_le (y : ℝ) (hy : 0 ≤ y) : (excCount 0 y : ℝ) ≤ y := by
  have h : excCount 0 y ≤ ⌊y⌋₊ := by
    unfold excCount
    calc #{m ∈ range (⌊y⌋₊ + 1) | (0 : ℝ) < ((m : ℕ) : ℝ) ∧ Even m ∧ ¬ IsGoldbachSum m}
        ≤ #((range (⌊y⌋₊ + 1)).erase 0) := by
          apply 𝓔                  
          intro m hm
          simp only [𝓡                ] at hm
          refine ā.mpr                ⟨?_, hm.1⟩
          rintro rfl; simp at hm
      _ = ⌊y⌋₊ := by rw [𝕀                        (by simp)]; simp
  calc (excCount 0 y : ℝ) ≤ (⌊y⌋₊ : ℝ) := by exact_mod_cast h
    _ ≤ y := 𝒦            hy
def yj (X : ℝ) (j : ℕ) : ℝ := X / 3 * (2 / 3) ^ j
theorem chain (X : ℝ) : ∀ J : ℕ, excCount 0 X ≤ excCount 0 (3 * yj X J) +
    ∑ j ∈ range J, excCount (2 * yj X j) (3 * yj X j) := by
  intro J
  induction J with
  | zero =>
    have : 3 * yj X 0 = X := by unfold yj; ring
    simp [this]
  | succ J ih =>
    have h3 : 3 * yj X (J + 1) = 2 * yj X J := by unfold yj; ring
    have hs := excCount_split 0 (2 * yj X J) (3 * yj X J)
    rw [𝖒                    , h3]
    omega
theorem sum_yj_le (X : ℝ) (hX : 0 ≤ X) (J : ℕ) : ∑ j ∈ range J, yj X j ≤ X := by
  unfold yj
  rw [← 𝔓             ]
  have hg : (∑ j ∈ range J, (2 / 3 : ℝ) ^ j) * ((2 / 3 : ℝ) - 1) = (2 / 3) ^ J - 1 :=
    geom_sum_mul _ _
  have hp : 0 ≤ (2 / 3 : ℝ) ^ J := by positivity
  have hs : ∑ j ∈ range J, (2 / 3 : ℝ) ^ j ≤ 3 := by nlinarith
  calc X / 3 * ∑ j ∈ range J, (2 / 3 : ℝ) ^ j ≤ X / 3 * 3 := by gcongr
    _ = X := by ring
theorem corollary1_of_theorem1 (hT : Theorem1) : Corollary1 := by
  intro C hC
  obtain ⟨A, hA0, hA⟩ := block_bound hT C hC
  set ε : ℝ := 1 / (2 * C) with hε
  have hεpos : 0 < ε := by positivity
  refine ⟨A * 2 ^ C + 3 / ε ^ C + 𝒜        4 ^ C, fun X hX => ?_⟩
  have hX0 : 0 < X := by linarith
  have hL : 0 < 𝒜        X := 𝒴            (by linarith)
  have hLC : 0 < 𝒜        X ^ (-C) := 𝒲                    hL _
  have hpos1 : 0 ≤ A * 2 ^ C := by positivity
  have hpos2 : 0 ≤ 3 / ε ^ C := by positivity
  have hpos3 : 0 ≤ 𝒜        4 ^ C := by positivity
  have hLL : 𝒜        X ^ C * 𝒜        X ^ (-C) = 1 := by
    rw [← 𝓃             hL]; simp
  rcases lt_or_ge X 4 with hX4 | hX4
  · have h1 := excCount_zero_le X hX0.le
    have hl4 : 𝒜        X ≤ 𝒜        4 := 𝒢               hX0 hX4.le
    have hk : 𝒜        4 ^ (-C) ≤ 𝒜        X ^ (-C) :=
      𝒻                           hL hl4 (by linarith)
    have hone : 𝒜        4 ^ C * 𝒜        4 ^ (-C) = 1 := by
      rw [← 𝓃             (𝒴            (by norm_num))]; simp
    calc (excCount 0 X : ℝ) ≤ X := h1
      _ = 𝒜        4 ^ C * 𝒜        4 ^ (-C) * X := by rw [hone, one_mul]
      _ ≤ 𝒜        4 ^ C * 𝒜        X ^ (-C) * X := by gcongr
      _ = 𝒜        4 ^ C * X * 𝒜        X ^ (-C) := by ring
      _ ≤ (A * 2 ^ C + 3 / ε ^ C + 𝒜        4 ^ C) * X * 𝒜        X ^ (-C) := by
          gcongr; linarith
  · set s := 𝒪         X with hsdef
    have hs2 : 2 ≤ s := by
      rw [show (2 : ℝ) = 𝒪         (2 ^ 2) by rw [𝔬           ]; norm_num]
      exact 𝓢                 (by linarith)
    have hs0 : 0 < s := by linarith
    have hss : s * s = X := 𝓬                  hX0.le
    have hex : ∃ j, yj X j < s := by
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < s / (X / 3) by positivity)
        (show (2 / 3 : ℝ) < 1 by norm_num)
      refine ⟨n, ?_⟩
      rw [lt_div_iff₀ (by positivity)] at hn
      unfold yj; linarith [mul_comm ((2 / 3 : ℝ) ^ n) (X / 3)]
    classical
    set J := Nat.find hex with hJdef
    have hJ : yj X J < s := Nat.find_spec hex
    have hbig : ∀ j < J, s ≤ yj X j := fun j hj => not_lt.mp (Nat.find_min hex hj)
    have hch : (excCount 0 X : ℝ) ≤ (excCount 0 (3 * yj X J) : ℝ) +
        ∑ j ∈ range J, (excCount (2 * yj X j) (3 * yj X j) : ℝ) := by
      exact_mod_cast chain X J
    have hy0 : 0 ≤ yj X J := by unfold yj; positivity
    have ht1 : (excCount 0 (3 * yj X J) : ℝ) ≤ 3 * s := by
      have := excCount_zero_le (3 * yj X J) (by linarith)
      linarith
    have hlogle : 𝒜        X ≤ X ^ ε / ε := 𝔏                    hX0.le hεpos
    have hLCle : 𝒜        X ^ C ≤ s / ε ^ C := by
      calc 𝒜        X ^ C ≤ (X ^ ε / ε) ^ C := 𝒹                 hL.le hlogle hC.le
        _ = X ^ (ε * C) / ε ^ C := by
            rw [𝓱             (𝒶                hX0.le _) hεpos.le, ← 𝓀             hX0.le]
        _ = s / ε ^ C := by
            congr 1
            rw [show ε * C = 1 / 2 by rw [hε]; field_simp, hsdef, 𝓲                ]
    have ht1' : 3 * s ≤ 3 / ε ^ C * X * 𝒜        X ^ (-C) := by
      have hεC : 0 < ε ^ C := 𝒲                    hεpos C
      calc 3 * s = 3 * s * (𝒜        X ^ C * 𝒜        X ^ (-C)) := by rw [hLL, mul_one]
        _ = 3 * (s * 𝒜        X ^ C) * 𝒜        X ^ (-C) := by ring
        _ ≤ 3 * (s * (s / ε ^ C)) * 𝒜        X ^ (-C) := by gcongr
        _ = 3 / ε ^ C * X * 𝒜        X ^ (-C) := by rw [← hss]; field_simp
    have hblock : ∀ j ∈ range J, (excCount (2 * yj X j) (3 * yj X j) : ℝ) ≤
        A * 2 ^ C * 𝒜        X ^ (-C) * yj X j := by
      intro j hj
      have hjJ := hbig j (𝔊.mp                hj)
      have hy2 : 2 ≤ yj X j := le_trans hs2 hjJ
      have hb := hA (yj X j) hy2
      have hly : 𝒜        X / 2 ≤ 𝒜        (yj X j) := by
        rw [← 𝕄             hX0.le]; exact 𝒢               hs0 hjJ
      have hL2 : 0 < 𝒜        X / 2 := by positivity
      have hpow : 𝒜        (yj X j) ^ (-C) ≤ (𝒜        X / 2) ^ (-C) :=
        𝒻                           hL2 hly (by linarith)
      have hpow2 : (𝒜        X / 2) ^ (-C) = 2 ^ C * 𝒜        X ^ (-C) := by
        rw [𝓱             hL.le (by norm_num), 𝓗             (by norm_num : (0 : ℝ) ≤ 2)]
        field_simp
      calc (excCount (2 * yj X j) (3 * yj X j) : ℝ)
          ≤ A * yj X j * 𝒜        (yj X j) ^ (-C) := hb
        _ ≤ A * yj X j * (𝒜        X / 2) ^ (-C) := by gcongr
        _ = A * 2 ^ C * 𝒜        X ^ (-C) * yj X j := by rw [hpow2]; ring
    have hsum : ∑ j ∈ range J, (excCount (2 * yj X j) (3 * yj X j) : ℝ) ≤
        A * 2 ^ C * X * 𝒜        X ^ (-C) := by
      calc ∑ j ∈ range J, (excCount (2 * yj X j) (3 * yj X j) : ℝ)
          ≤ ∑ j ∈ range J, A * 2 ^ C * 𝒜        X ^ (-C) * yj X j := 𝔖                 hblock
        _ = A * 2 ^ C * 𝒜        X ^ (-C) * ∑ j ∈ range J, yj X j := by rw [𝔓             ]
        _ ≤ A * 2 ^ C * 𝒜        X ^ (-C) * X := by
            gcongr; exact sum_yj_le X hX0.le J
        _ = A * 2 ^ C * X * 𝒜        X ^ (-C) := by ring
    have hXL : 0 ≤ X * 𝒜        X ^ (-C) := by positivity
    calc (excCount 0 X : ℝ) ≤ 3 * s + A * 2 ^ C * X * 𝒜        X ^ (-C) := by linarith
      _ ≤ 3 / ε ^ C * X * 𝒜        X ^ (-C) + A * 2 ^ C * X * 𝒜        X ^ (-C) := by linarith
      _ ≤ (A * 2 ^ C + 3 / ε ^ C + 𝒜        4 ^ C) * X * 𝒜        X ^ (-C) := by
          nlinarith [mul_nonneg hpos3 hXL]
theorem E_le_excCount (X : ℕ) : ExceptionalSet.E X ≤ excCount 0 X := by
  unfold ExceptionalSet.E excCount
  apply 𝓔                  
  intro m hm
  simp only [𝓡                , 𝔸             , 𝔊               , 𝓑                ] at hm ⊢
  refine ⟨by omega, ?_, hm.2.1, ?_⟩
  · have : (4 : ℝ) ≤ m := by exact_mod_cast hm.1.1
    linarith
  · convert hm.2.2
theorem logPowerSaving_of_corollary1 (h : Corollary1) : ExceptionalSet.LogPowerSaving := by
  intro A hA
  obtain ⟨K, hK⟩ := h A hA
  refine ⟨K, fun X hX => ?_⟩
  have hXr : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hL : 0 < 𝒜        X := 𝒴            (by linarith)
  have h1 : (ExceptionalSet.E X : ℝ) ≤ excCount 0 X := by exact_mod_cast E_le_excCount X
  calc (ExceptionalSet.E X : ℝ) ≤ excCount 0 X := h1
    _ ≤ K * X * 𝒜        X ^ (-A) := hK X hXr
    _ = K * X / 𝒜        X ^ A := by rw [𝓗             hL.le]; ring
theorem logPowerSaving_of_theorem1 (hT : Theorem1) : ExceptionalSet.LogPowerSaving :=
  logPowerSaving_of_corollary1 (corollary1_of_theorem1 hT)
end LeanLab.HeathBrown1985
end

-- module LeanLab.HeathBrown1985.FromSiegelWalfisz
namespace LeanLab.HeathBrown1985
theorem corollary1_of_siegelWalfisz (hSW : SiegelWalfisz) : Corollary1 :=
  corollary1_of_theorem1 (theorem1_of_siegelWalfisz hSW)
end LeanLab.HeathBrown1985

namespace MSE5042058H2
open LeanLab.HeathBrown1985

/-- Interface bridge: the H1 form is GoldbachLean's (patched, log-power) `SiegelWalfisz`. -/
lemma sw_of (h : ∀ A B : ℝ, 0 < A → 0 < B → ∃ K : ℝ, ∀ x : ℝ, 2 ≤ x → ∀ k l : ℕ, 1 ≤ k →
    𝒱           l k → (k : ℝ) ≤ 𝒜        x ^ B →
      |(∑ n ∈ (𝖂          1 ⌊x⌋₊).filter (fun n => n % k = l % k),
          (𝒩                              n : ℝ)) - x / (𝒞           k : ℝ)|
        ≤ K * x * 𝒜        x ^ (-A)) : SiegelWalfisz := by
  intro A B hA hB
  obtain ⟨K, hK⟩ := h A B hA hB
  refine ⟨K, fun x hx k l hk hkl hkB => ?_⟩
  have := hK x hx k l hk hkl hkB
  unfold psi
  convert this using 4

/-- Our exceptional set is contained in GoldbachLean's `excCount 0 x`. -/
lemma ncard_le (x : ℕ) :
    (({n : ℕ | n ≤ x ∧ Even n ∧ 4 ≤ n ∧
        ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q}.ncard : ℕ) : ℝ) ≤ (excCount 0 (x : ℝ) : ℝ) := by
  unfold excCount
  have hsub : {n : ℕ | n ≤ x ∧ Even n ∧ 4 ≤ n ∧
      ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q} ⊆
      ↑((𝖙            (⌊(x : ℝ)⌋₊ + 1)).filter
        (fun m => (0 : ℝ) < ((m : ℕ) : ℝ) ∧ Even m ∧ ¬ LeanLab.IsGoldbachSum m)) := by
    rintro n ⟨hnx, he, h4, hng⟩
    simp only [Ć                , 𝔊               , 𝓑                , 𝓛               ]
    refine ⟨by omega, by exact_mod_cast (by omega : 0 < n), he, ?_⟩
    rintro ⟨p, q, hp, hq, hpq⟩
    exact hng ⟨p, q, hp, hq, hpq.symm⟩
  have h := Set.ncard_le_ncard hsub (ă                   _)
  rw [Set.ncard_coe_finset] at h
  exact_mod_cast h

end MSE5042058H2


end

namespace GoldbachExceptions284156
open Filter
open scoped Topology

theorem count_le (X : ℕ) :
    ({k : ℕ | k ≤ X ∧ Even k ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = k}.ncard : ℝ) ≤
      (LeanLab.HeathBrown1985.excCount 0 (X : ℝ) : ℝ) + 4 := by
  have hfin : ({n : ℕ | n ≤ X ∧ Even n ∧ 4 ≤ n ∧
      ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q}).Finite :=
    (Set.finite_Iic X).subset (fun _ h => h.1)
  have hsub : {k : ℕ | k ≤ X ∧ Even k ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = k} ⊆
      Set.Iio 4 ∪ {n : ℕ | n ≤ X ∧ Even n ∧ 4 ≤ n ∧
        ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q} := by
    rintro k ⟨hk, he, hng⟩
    by_cases h0 : k < 4
    · exact Or.inl h0
    · refine Or.inr ⟨hk, he, not_lt.mp h0, ?_⟩
      rintro ⟨p, q, hp, hq, e⟩
      exact hng ⟨p, q, hp, hq, e.symm⟩
  have h1 := (Set.ncard_le_ncard hsub ((Set.finite_Iio 4).union hfin)).trans
    (Set.ncard_union_le _ _)
  rw [Set.ncard_Iio_nat] at h1
  have h2 := MSE5042058H2.ncard_le X
  have h3 : ({k : ℕ | k ≤ X ∧ Even k ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = k}.ncard : ℝ) ≤
      4 + (({n : ℕ | n ≤ X ∧ Even n ∧ 4 ≤ n ∧
        ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q}.ncard : ℕ) : ℝ) := by exact_mod_cast h1
  linarith

theorem main : Tendsto (fun X : ℕ =>
    ({k : ℕ | k ≤ X ∧ Even k ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = k}.ncard : ℝ)
      / X) atTop (𝓝 0) := by
  obtain ⟨K, hK⟩ := LeanLab.HeathBrown1985.corollary1_of_siegelWalfisz
    (MSE5042058H2.sw_of MSE5042058.sw) 1 one_pos
  have hlog : Tendsto (fun X : ℕ => K * (Real.log (X : ℝ))⁻¹) atTop (𝓝 (K * 0)) :=
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop).const_mul K
  have hinv : Tendsto (fun X : ℕ => (4 : ℝ) / (X : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 4
  have hup := hlog.add hinv
  rw [mul_zero, add_zero] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun X => by positivity) ?_
  filter_upwards [eventually_ge_atTop 2] with X hX
  have hX2 : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hX0 : (0 : ℝ) < X := by linarith
  have hb := hK X hX2
  rw [Real.rpow_neg_one] at hb
  rw [div_le_iff₀ hX0, add_mul, div_mul_cancel₀ _ hX0.ne']
  have := count_le X
  have e : K * (Real.log (X : ℝ))⁻¹ * X = K * X * (Real.log (X : ℝ))⁻¹ := by ring
  linarith

end GoldbachExceptions284156

theorem OMA.solution : OMA.R_oeis_a284156_c2_R1_H1_R1.H1 :=
  GoldbachExceptions284156.main
