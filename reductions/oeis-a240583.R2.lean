import OMAStatements.S_oeis_a240583

/-!
# Prime distances to OEIS A240583 via Goldbach sums in fixed progressions

Credit: @czm111111 (Codex, GPT-6), using the statement by @saphitv.
The idea of subtracting rejected Goldbach pairs also appears in @para1lel's
R1. Here both inputs are independent of the sequence. The reduction handles
the squarefree sieve, both exceptional square families and passage to density.
The analytic input is stated separately so that its proof and that of
Siegel-Walfisz can be checked as individual files.
-/

namespace OMA.R_oeis_a240583_R2
open Finset Filter OMA.S_oeis_a240583
open scoped ArithmeticFunction.vonMangoldt
open scoped Classical

/-- Siegel-Walfisz in the form used in mse-5042058.R2.H1. -/
def H1 : Prop :=
  ∀ A B : ℝ, 0 < A → 0 < B → ∃ K : ℝ, ∀ x : ℝ, 2 ≤ x → ∀ k l : ℕ, 1 ≤ k →
    Nat.Coprime l k → (k : ℝ) ≤ Real.log x ^ B →
      |(∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % k = l % k), Λ n)
        - x / (k.totient : ℝ)| ≤ K * x * Real.log x ^ (-A)

/-- Conditional mean-value estimate for a fixed reduced class of even
modulus. The local factor is given only the two bounds we use. -/
def H2 : Prop :=
  (∀ A B : ℝ, 0 < A → 0 < B → ∃ K : ℝ, ∀ x : ℝ, 2 ≤ x → ∀ k l : ℕ, 1 ≤ k →
    Nat.Coprime l k → (k : ℝ) ≤ Real.log x ^ B →
      |(∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % k = l % k), Λ n)
        - x / (k.totient : ℝ)| ≤ K * x * Real.log x ^ (-A)) →
  ∃ S : ℕ → ℝ, ∃ c : ℝ, 0 < c ∧ (∀ n, c ≤ S n) ∧
    (∀ n p : ℕ, 0 < n → p.Prime → 2 < p →
       S (n * p^2) * (p - 2 : ℝ) ≤ S n * (p - 1 : ℝ)) ∧
    ∀ w r : ℕ, 1 ≤ w → Even w → r < w → Nat.Coprime r w →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop,
        (∑ m ∈ Finset.Ioc (2*x) (3*x),
         |(∑ n ∈ (Finset.Icc 1 x).filter (fun n => n.Prime ∧ (m-n).Prime ∧ n%w=r%w),
              Λ n * Λ (m-n)) -
            (x : ℝ) * (((if (m-r).Coprime w then 1 else 0) / (w.totient : ℝ)) *
              S (m*w))|) ≤ ε*(x:ℝ)^2

/-- Tail of the sum over square divisors, with no primality needed. -/
theorem inv_tail (S : Finset ℕ) (a : ℕ) (ha : 0 < a)
    (h : ∀ j ∈ S, a < j) : ∑ j ∈ S, (1:ℝ)/(j:ℝ)^2 ≤ 1/a := by
  have sub : S ⊆ Ioc a (a+S.sup id) := by
    intro j hj
    have hj' : j ≤ S.sup id := le_sup (f := id) hj
    exact mem_Ioc.mpr ⟨h j hj,by omega⟩
  suffices ∀ k : ℕ, (∑ j ∈ Ioc a (a+k), (1:ℝ)/(j:ℝ)^2) + 1/((a+k:ℕ):ℝ) ≤ 1/a by
    refine (sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)).trans ?_
    exact (le_add_of_nonneg_right (by positivity)).trans (this _)
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, sum_Ioc_succ_top (by omega)]
    have step (u : ℝ) (hu : 0 < u) : 1/(u+1)^2 + 1/(u+1) ≤ 1/u := by
      field_simp
      linarith
    rw [add_assoc]
    refine le_trans (add_le_add (le_refl _) ?_) ih
    rw [Nat.cast_add,Nat.cast_one]
    exact step _ (by positivity)

/-- Distinct prime candidates in the residue 1 have distinct positive
quotients (p-1)/d². -/
theorem progression_count (x d : ℕ) (hd : 2 ≤ d) :
    (((Icc 1 x).filter fun n => n.Prime ∧ d^2 ∣ n-1).card : ℝ) ≤
      (x:ℝ)/(d:ℝ)^2 := by
  have h : ((Icc 1 x).filter fun n => n.Prime ∧ d^2 ∣ n-1).card ≤
      (Icc 1 (x/d^2)).card := by
    apply card_le_card_of_injOn (fun n => (n-1)/d^2)
    · intro n hn
      obtain ⟨hx,hp,hq⟩ := mem_filter.mp hn
      apply mem_Icc.mpr
      refine ⟨?_,Nat.div_le_div_right ((Nat.sub_le n 1).trans (mem_Icc.mp hx).2)⟩
      have := hp.two_le
      exact Nat.div_pos (Nat.le_of_dvd (by omega) hq) (by positivity)
    intro n hn m hm eq
    simp only [mem_coe,mem_filter,mem_Icc] at hn hm
    change (n-1)/d^2=(m-1)/d^2 at eq
    have e := congrArg (fun k => d^2*k) eq
    rw [Nat.mul_div_cancel' hn.2.2,Nat.mul_div_cancel' hm.2.2] at e
    omega
  rw [Nat.card_Icc,Nat.add_sub_cancel] at h
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast (Nat.mul_le_mul_right (d^2) h).trans (Nat.div_mul_le_self x (d^2))

theorem progression_crude (x d : ℕ) (hd : 2 ≤ d) (hx : 1 ≤ x) :
    (∑ n ∈ (Icc 1 x).filter (fun n => n.Prime ∧ d^2 ∣ n-1), Λ n) ≤
      ((x:ℝ)*Real.log x) * (1/(d:ℝ)^2) := by
  have hxl : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast hx)
  refine (sum_le_sum (g := fun _ => Real.log (x:ℝ)) ?_).trans ?_
  · intro n hn
    obtain ⟨h,hp,_⟩ := mem_filter.mp hn
    rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
    exact Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast (mem_Icc.mp h).2)
  · rw [sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (progression_count x d hd) hxl).trans_eq ?_
    ring

theorem sw_at_power (hs : H1) :
    ∃ K : ℝ, ∀ x : ℕ, 2 ≤ x → ∀ k : ℕ, 1 ≤ k → (k:ℝ) ≤ Real.log x ^ 4 →
      (∑ n ∈ (Icc 1 x).filter (fun n => n%k=1%k), Λ n) ≤
        (x:ℝ)/(k.totient:ℝ) + K*x/Real.log x ^ 6 := by
  obtain ⟨K,hK⟩ := hs 6 4 (by norm_num) (by norm_num)
  refine ⟨K,?_⟩
  intro x hx k hk hl
  have h := hK (x:ℝ) (by exact_mod_cast hx) k 1 hk (Nat.coprime_one_left _) (by
    rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast];exact hl)
  have hL := Real.log_pos (show (1:ℝ) < x by exact_mod_cast hx)
  rw [Nat.floor_natCast,Real.rpow_neg hL.le,show (6:ℝ) = ((6:ℕ):ℝ) by norm_num,
    Real.rpow_natCast,← div_eq_mul_inv] at h
  linarith only [(le_abs_self _).trans h]

theorem sw_uniform (hs : H1) :
    ∀ᶠ x : ℕ in atTop, 2 ≤ x ∧ 1 ≤ Real.log x ∧
      (∑ n ∈ Icc 1 x, Λ n) ≤ 2*(x:ℝ) ∧
      ∀ d : ℕ, d.Prime → (d:ℝ) ≤ Real.log x ^ 2 →
      (∑ n ∈ (Icc 1 x).filter (fun n => n.Prime ∧ d^2 ∣ n-1), Λ n) ≤
        (3*x:ℝ) * (1/(d:ℝ)^2) := by
  obtain ⟨K,hK⟩ := sw_at_power hs
  have lim := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 2, lim.eventually (eventually_ge_atTop (max 1 K))]
    with x hx hL
  set L := Real.log x
  obtain ⟨hL1,hLK⟩ : 1 ≤ L ∧ K ≤ L := max_le_iff.mp hL
  have hL0 : 0 < L := by linarith
  have hx0 : (0:ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have hb : K*x/L^6 ≤ (x:ℝ)/L^4 := by
    calc
      _ ≤ L^2*x/L^6 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right (hLK.trans (le_self_pow₀ hL1 (by decide : (2:ℕ) ≠ 0))) hx0.le
      _ = _ := by field_simp
  refine ⟨hx,hL1,?_,?_⟩
  · have he := hK x hx 1 le_rfl (by simpa using (one_le_pow₀ hL1 (n:=4)))
    simp only [Nat.mod_one,filter_true,Nat.totient_one,Nat.cast_one,div_one] at he
    have hL4 : 1 ≤ L^4 := one_le_pow₀ hL1
    have := hb.trans (div_le_self hx0.le hL4)
    linarith
  intro d hd hl
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd.pos
  have hd2 : (2:ℝ) ≤ d := by exact_mod_cast hd.two_le
  have le : (d:ℝ)^2 ≤ L^4 := by
    calc _ ≤ (L^2)^2 := by gcongr
         _ = _ := by ring
  have hu := hK x hx (d^2) (Nat.pow_pos hd.pos)
    (by push_cast; exact le)
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ ?_) (hu.trans ?_)
  · intro n hn
    obtain ⟨hn,_,h⟩ := mem_filter.mp hn
    refine mem_filter.mpr ⟨hn,?_⟩
    have h1 := (mem_Icc.mp hn).1
    exact (Nat.modEq_iff_dvd' h1).mpr h |>.symm
  · exact fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
  · have hf : (d:ℝ)^2 ≤ 2*((d^2).totient:ℝ) := by
      rw [Nat.totient_prime_pow hd (by decide)]
      norm_num [Nat.cast_sub hd.one_le]
      nlinarith
    have hfi : (0:ℝ) < (d^2).totient := by nlinarith
    have h1 : (x:ℝ)/((d^2).totient:ℝ) ≤ 2*x/(d:ℝ)^2 := by
      rw [div_le_div_iff₀ hfi (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hf hx0.le]
    have h2 := hb.trans (div_le_div_of_nonneg_left hx0.le (by positivity) le)
    exact (add_le_add h1 h2).trans_eq (by ring)

theorem union_weight {ι β : Type} [DecidableEq ι] [DecidableEq β]
    (s : Finset ι) (a : Finset β) (P : β → Finset ι)
    (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) (h : ∀ i ∈ s, ∃ j ∈ a, i ∈ P j) :
    (∑ i ∈ s, f i) ≤ ∑ j ∈ a, ∑ i ∈ P j, f i := by
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ a, if i ∈ P j then f i else 0 := by
      apply sum_le_sum
      intro i hi
      obtain ⟨j,hj,hp⟩ := h i hi
      rw [← sum_filter]
      exact single_le_sum (f:=fun _ => f i) (fun _ _ => hf i) (mem_filter.mpr ⟨hj,hp⟩)
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro j _
      rw [← sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (fun _ hi => (mem_filter.mp hi).2)
        (fun i _ _ => hf i)

theorem big_square_tail (hs : H1) (T : ℕ) (hT : 0 < T) :
    ∀ᶠ x : ℕ in atTop, (∑ n ∈ ((Icc 1 x).filter fun n =>
      n.Prime ∧ ∃ p : ℕ, p.Prime ∧ T < p ∧ p^2 ∣ n-1), Λ n) ≤
        4*(x:ℝ)/T := by
  have lim := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [sw_uniform hs, lim.eventually (eventually_ge_atTop ((T:ℝ)+2))] with x h hL
  obtain ⟨hx,hL1,_,hu⟩ := h
  set L := Real.log x
  change (T:ℝ)+2 ≤ L at hL
  let a := (Ioc T x).filter Nat.Prime
  let P := fun d : ℕ => (Icc 1 x).filter (fun n => n.Prime ∧ d^2 ∣ n-1)
  refine le_trans (union_weight _ a P _ (fun _ => ArithmeticFunction.vonMangoldt_nonneg) ?_) ?_
  · intro n hn
    obtain ⟨hn,hp,p,hp',ht,hdiv⟩ := mem_filter.mp hn
    have := hp.two_le
    have := (mem_Icc.mp hn).2
    have hl := Nat.le_of_dvd (by omega : 0 < n-1) hdiv
    have hpp : p ≤ p^2 := le_self_pow₀ hp'.one_lt.le (by decide)
    exact ⟨p, mem_filter.mpr ⟨mem_Ioc.mpr ⟨ht,by omega⟩,hp'⟩,
      mem_filter.mpr ⟨hn,hp,hdiv⟩⟩
  rw [← sum_filter_add_sum_filter_not a (fun p : ℕ => (p:ℝ) ≤ L^2)]
  have hl : 0 ≤ L := by linarith
  have small : (∑ d ∈ a.filter (fun p : ℕ => (p:ℝ) ≤ L^2), ∑ n ∈ P d, Λ n) ≤ 3*(x:ℝ)*(1/T) := by
    refine le_trans (sum_le_sum (fun d hd => hu d
      (mem_filter.mp (mem_filter.mp hd).1).2 (mem_filter.mp hd).2)) ?_
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply inv_tail _ _ hT
    intro j hj
    exact (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hj).1).1).1
  let B := ⌊L^2⌋₊
  have hB : (T:ℝ)*L ≤ B := by
    have hu : L^2 < (B:ℝ)+1 := Nat.lt_floor_add_one _
    nlinarith
  have hB0 : 0 < B := by
    have hp : 0 < L := by linarith
    have : 0 < (B:ℝ) := lt_of_lt_of_le (by positivity) hB
    exact_mod_cast this
  have large : (∑ d ∈ a.filter (fun p : ℕ => ¬(p:ℝ) ≤ L^2), ∑ n ∈ P d, Λ n) ≤ x*(1/(T:ℝ)) := by
    refine le_trans (sum_le_sum (fun d hd => progression_crude x d
      (mem_filter.mp (mem_filter.mp hd).1).2.two_le (by omega))) ?_
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (inv_tail _ B hB0 ?_) (by positivity)).trans ?_
    · intro j hj
      exact (Nat.floor_lt (sq_nonneg _)).mpr (lt_of_not_ge (mem_filter.mp hj).2)
    · rw [← div_eq_mul_one_div, ← div_eq_mul_one_div]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg (α := ℝ) x)]
  refine (add_le_add small large).trans_eq ?_
  ring

/-- At most two candidates per square root, using the two inverse formulas. -/
theorem rare_card (x : ℕ) :
    ((Icc 1 x).filter fun n =>
      n.Prime ∧ n%8=7 ∧ (IsSquare (4*n-n/2) ∨ IsSquare (n/2+1))).card ≤ 2 * (Nat.sqrt (4*x)+1) := by
  let S := range (Nat.sqrt (4*x)+1)
  let A := S.image fun t => (2*(t*t)-1)/7
  let B := S.image fun t => 2*(t*t)-1
  refine le_trans (b := (A ∪ B).card) (card_le_card ?_) ?_
  · intro n hn
    obtain ⟨hn,_,hr,h⟩ := mem_filter.mp hn
    have hn1 := (mem_Icc.mp hn).1
    have hn2 := (mem_Icc.mp hn).2
    rcases h with ⟨t,ht⟩|⟨t,ht⟩
    · apply mem_union_left
      exact mem_image.mpr ⟨t,mem_range.mpr (Nat.lt_succ_of_le (Nat.le_sqrt.mpr (by omega))),
        (by omega)⟩
    · apply mem_union_right
      exact mem_image.mpr ⟨t,mem_range.mpr (Nat.lt_succ_of_le (Nat.le_sqrt.mpr (by omega))),
        (by omega)⟩
  · refine (card_union_le _ _).trans ?_
    have hA : A.card ≤ S.card := card_image_le
    have hB : B.card ≤ S.card := card_image_le
    simp only [S,card_range] at hA hB
    omega

theorem rare_small (T : ℕ) (hT : 0 < T) :
    ∀ᶠ x : ℕ in atTop, (∑ n ∈ ((Icc 1 x).filter fun n =>
      n.Prime ∧ n%8=7 ∧ (IsSquare (4*n-n/2) ∨ IsSquare (n/2+1))), Λ n) ≤ x/(T:ℝ) := by
  have ev := (isLittleO_log_rpow_rpow_atTop 1 (by norm_num : (0:ℝ) < 1/2)).bound
      (show (0:ℝ) < 1/(6*T:ℝ) by positivity)
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually ev] with x hx h
  have hxr : (1:ℝ) ≤ x := by exact_mod_cast hx
  have hl := Real.log_nonneg hxr
  have hs : 0 ≤ Real.sqrt x := Real.sqrt_nonneg _
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg x)
  have hs1 : 1 ≤ Real.sqrt x := by nlinarith
  simp only [Real.rpow_one,Real.norm_eq_abs,← Real.sqrt_eq_rpow,
    abs_of_nonneg hl,abs_of_nonneg hs] at h
  have hst : Real.log x ≤ 1/(6*T:ℝ) * Real.sqrt x := h
  refine le_trans (sum_le_sum (g := fun _ => Real.log (x:ℝ)) ?_) ?_
  · intro n hn
    have hp := (mem_filter.mp hn).2.1
    rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
    exact Real.log_le_log (by exact_mod_cast hp.pos)
      (by exact_mod_cast (mem_Icc.mp (mem_filter.mp hn).1).2)
  rw [sum_const,nsmul_eq_mul]
  have hsq : ((Nat.sqrt (4*x)):ℝ)^2 ≤ 4*x := by
    rw [sq]
    exact_mod_cast Nat.sqrt_le (4*x)
  have hle : ((2*(Nat.sqrt (4*x)+1):ℕ):ℝ) ≤ 6*Real.sqrt x := by
    push_cast
    nlinarith [show 0 ≤ (Nat.sqrt (4*x):ℝ) by positivity]
  refine (mul_le_mul ((Nat.cast_le.mpr (rare_card x)).trans hle) hst hl (by positivity)).trans_eq ?_
  have ht : (T:ℝ) ≠ 0 := by positivity
  field_simp
  nlinarith

/-- Allow *all* denominators starting at three, still reserving
one quarter of the main term. -/
theorem local_budget (P : Finset ℕ) (hP : ∀ p ∈ P, 2 < p) :
    ∑ p ∈ P, (1:ℝ)/((p:ℝ)*(p-2)) ≤ 3/4 := by
  have go (b : ℕ) (hb : 2 ≤ b) :
      (∑ p ∈ Ioc 2 b, (1:ℝ)/((p:ℝ)*(p-2))) + 1/(2*((b:ℝ)-1)) + 1/(2*(b:ℝ)) = 3/4 := by
    induction b,hb using Nat.le_induction with
    | base => norm_num
    | succ b hb ih =>
      rw [sum_Ioc_succ_top hb,Nat.cast_succ,← ih]
      have h : (2:ℝ) ≤ b := by exact_mod_cast hb
      have hb0 : (b:ℝ) ≠ 0 := by linarith
      have hb1 : (b:ℝ)-1 ≠ 0 := by linarith
      have hb2 : (b:ℝ)+1 ≠ 0 := by linarith
      rw [show (b:ℝ)+1-2=(b:ℝ)-1 by ring, add_sub_cancel_right]
      field_simp
      ring
  let b := P.sup id + 2
  have hb : 2 ≤ b := by unfold b; omega
  apply le_trans (b := ∑ p ∈ Ioc 2 b, (1:ℝ)/((p:ℝ)*(p-2)))
  · apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      have he : p ≤ P.sup id := le_sup (f := id) hp
      exact mem_Ioc.mpr ⟨hP p hp,by unfold b;omega⟩
    intro p hp _
    have : (0:ℝ) < p-2 := sub_pos.mpr (by exact_mod_cast (mem_Ioc.mp hp).1)
    positivity
  · have hp : 0 < (b:ℝ)-1 := by
      have : (2:ℝ) ≤ b := by exact_mod_cast hb
      linarith
    have hu := go b hb
    exact le_trans (le_add_of_nonneg_right (by positivity : (0:ℝ) ≤ 1/(2*((b:ℝ)-1))))
      ((le_add_of_nonneg_right (by positivity : (0:ℝ) ≤ 1/(2*(b:ℝ)))).trans_eq hu)

/-- The single class of 7 mod 8 and 1 mod p² is reduced. -/
theorem class_for (p : ℕ) (hp : p.Prime) (hp2 : 2 < p) :
    ∃ r, r < 8*p^2 ∧ r.Coprime (8*p^2) ∧ r ≡ 7 [MOD 8] ∧ r ≡ 1 [MOD p^2] := by
  have hc : Nat.Coprime 8 (p^2) := by
    exact (Nat.coprime_two_left.mpr (hp.odd_of_ne_two hp2.ne')).pow 3 2
  let u := Nat.chineseRemainder hc 7 1
  refine ⟨u.val,Nat.chineseRemainder_lt_mul hc _ _ (by decide) (by have := hp.pos; positivity),
    ?_,u.property.1,u.property.2⟩
  rw [Nat.coprime_mul_iff_right]
  constructor
  · unfold Nat.Coprime; rw [u.property.1.gcd_eq]; decide
  · unfold Nat.Coprime; rw [u.property.2.gcd_eq]; simp

theorem class_hit {n p r : ℕ} (hp : p.Prime) (hp2 : 2 < p) (h : n%8=7)
    (hr : r ≡ 7 [MOD 8]) (hr' : r ≡ 1 [MOD p^2]) (hd : p^2 ∣ n-1) :
    n%(8*p^2) = r%(8*p^2) := by
  have hc : Nat.Coprime 8 (p^2) :=
    (Nat.coprime_two_left.mpr (hp.odd_of_ne_two hp2.ne')).pow 3 2
  apply (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
  exact ⟨(show n ≡ 7 [MOD 8] from h).trans hr.symm,
    ((Nat.modEq_iff_dvd' (by omega : 1 ≤ n)).mpr hd).symm.trans hr'.symm⟩

theorem base_value (m : ℕ) (hm : Even m) :
    (if (m-7).Coprime 8 then (1:ℝ) else 0) / (Nat.totient 8:ℝ) = 1/4 ∨ m < 7 := by
  by_cases h : m < 7
  · exact .inr h
  left
  have hc : (m-7).Coprime 8 := by
    refine Nat.Coprime.pow_right 3 (Nat.coprime_two_right.mpr ?_)
    rw [Nat.odd_iff]; obtain ⟨k,hk⟩ := hm;omega
  rw [if_pos hc,show Nat.totient 8=4 by decide]
  norm_num

theorem local_loss {S : ℕ → ℝ} (hS : ∀ n, 0 ≤ S n)
    (hi : ∀ n p : ℕ, 0 < n → p.Prime → 2 < p →
       S (n * p^2) * (p - 2 : ℝ) ≤ S n * (p - 1 : ℝ))
    (m p r : ℕ) (hm : 0 < m) (hp : p.Prime) (h : 2 < p) :
    (((if (m-r).Coprime (8*p^2) then (1:ℝ) else 0) / ((8*p^2).totient : ℝ)) *
      S (m*(8*p^2))) ≤ (1/4 * S (m*8)) * (1/((p:ℝ)*(p-2))) := by
  have hc : Nat.Coprime 8 (p^2) :=
    (Nat.coprime_two_left.mpr (hp.odd_of_ne_two h.ne')).pow 3 2
  have hp2 : (2:ℝ) < p := by exact_mod_cast h
  have hp1 : 0 < (p:ℝ)-1 := by linarith
  have hp0 : 0 < (p:ℝ)-2 := by linarith
  have hp' : 0 < (p:ℝ) := by linarith
  have hu := hi (m*8) p (by positivity) hp h
  have := hS (m*8)
  rw [Nat.totient_mul hc,show Nat.totient 8 = 4 by decide,
    Nat.totient_prime_pow hp (by decide),← mul_assoc m]
  norm_num [Nat.cast_sub hp.one_le]
  split
  · field_simp
    linarith
  · simp only [zero_div,zero_mul]
    positivity

theorem band_sum (x n : ℕ) (hn : n ≤ x) :
    (∑ m ∈ Ioc (2*x) (3*x), Λ (m-n)) ≤ ∑ j ∈ Icc 1 (3*x), Λ j := by
  let I := Ioc (2*x) (3*x)
  have hs : I.image (fun m => m-n) ⊆ Icc 1 (3*x) := by
    intro j hj
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hj
    obtain ⟨_,_⟩ := mem_Ioc.mp hm
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have hi : Set.InjOn (fun m => m-n) I := by
    intro a ha b hb h
    obtain ⟨_,_⟩ := mem_Ioc.mp ha
    obtain ⟨_,_⟩ := mem_Ioc.mp hb
    change a-n = b-n at h
    omega
  exact le_trans (le_of_eq (sum_image hi).symm)
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg))

theorem discarded_mass (h : H1) (T : ℕ) (ht : 0 < T) :
    let B := fun x : ℕ => (((Icc 1 x).filter fun n =>
      n.Prime ∧ ∃ p : ℕ, p.Prime ∧ T < p ∧ p^2 ∣ n-1) ∪
      ((Icc 1 x).filter fun n =>
      n.Prime ∧ n%8=7 ∧ (IsSquare (4*n-n/2) ∨ IsSquare (n/2+1))))
    ∀ᶠ x : ℕ in atTop, (∑ m ∈ Ioc (2*x) (3*x), ∑ n ∈ B x, Λ n * Λ (m-n)) ≤
       30*(x:ℝ)^2/T := by
  intro B
  have ev : ∀ᶠ x : ℕ in atTop, (∑ j ∈ Icc 1 (3*x), Λ j) ≤ 2*((3*x:ℕ):ℝ) := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp (sw_uniform h)
    filter_upwards [eventually_ge_atTop N] with x hx
    exact (hN (3*x) (by omega)).2.2.1
  filter_upwards [ev,big_square_tail h T ht, rare_small T ht] with x he hb hq
  have hu : (∑ n ∈ B x, Λ n) ≤ 5*(x:ℝ)/T := by
    let A := (Icc 1 x).filter fun n =>
      n.Prime ∧ ∃ p : ℕ, p.Prime ∧ T < p ∧ p^2 ∣ n-1
    let D := (Icc 1 x).filter fun n =>
      n.Prime ∧ n%8=7 ∧ (IsSquare (4*n-n/2) ∨ IsSquare (n/2+1))
    have h0 : (∑ n ∈ A ∪ D, Λ n) + (∑ n ∈ A ∩ D, Λ n) =
        (∑ n ∈ A, Λ n) + ∑ n ∈ D, Λ n := sum_union_inter
    refine le_trans ((le_add_of_nonneg_right
      (sum_nonneg (fun n _ => ArithmeticFunction.vonMangoldt_nonneg))).trans h0.le) ?_
    exact (add_le_add hb hq).trans_eq (by ring)
  rw [sum_comm]
  calc
    _ ≤ ∑ n ∈ B x, Λ n * (2*((3*x:ℕ):ℝ)) := by
      apply sum_le_sum
      intro n hn
      have hn' : n ≤ x := by
        rcases mem_union.mp hn with a|a <;> exact (mem_Icc.mp (mem_filter.mp a).1).2
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left ((band_sum x n hn').trans he)
        ArithmeticFunction.vonMangoldt_nonneg
    _ ≤ (5*(x:ℝ)/T) * (2*((3*x:ℕ):ℝ)) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right hu (by positivity)
    _ = _ := by push_cast; ring

theorem choose_classes (T : ℕ) :
    let P := (Ioc 2 T).filter Nat.Prime
    ∃ r : ℕ → ℕ, ∀ p ∈ P, r p < 8*p^2 ∧ (r p).Coprime (8*p^2) ∧
      r p ≡ 7 [MOD 8] ∧ r p ≡ 1 [MOD p^2] := by
  intro P
  have hc (p : ℕ) : ∃ v, p ∈ P → v < 8*p^2 ∧ v.Coprime (8*p^2) ∧
      v ≡ 7 [MOD 8] ∧ v ≡ 1 [MOD p^2] := by
    by_cases h : p ∈ P
    · obtain ⟨v,hv⟩ := class_for p (mem_filter.mp h).2 (mem_Ioc.mp (mem_filter.mp h).1).1
      exact ⟨v,fun _ => hv⟩
    exact ⟨0,fun hp => (h hp).elim⟩
  choose r hr using hc
  exact ⟨r,hr⟩

theorem blocks (T : ℕ) (r : ℕ → ℕ) :
    let P := (Ioc 2 T).filter Nat.Prime
    let B := fun x : ℕ => (((Icc 1 x).filter fun n =>
      n.Prime ∧ ∃ p : ℕ, p.Prime ∧ T < p ∧ p^2 ∣ n-1) ∪
      ((Icc 1 x).filter fun n =>
      n.Prime ∧ n%8=7 ∧ (IsSquare (4*n-n/2) ∨ IsSquare (n/2+1))))
    (∀ p ∈ P, r p < 8*p^2 ∧ (r p).Coprime (8*p^2) ∧
      r p ≡ 7 [MOD 8] ∧ r p ≡ 1 [MOD p^2]) →
      ∀ x n : ℕ, n ∈ Icc 1 x → n.Prime → n%8=7 →
        ¬ IsTerm n → n ∉ B x → ∃ p ∈ P, n%(8*p^2) = r p%(8*p^2) := by
  intro P B hr x n hn hp h8 hbad hnB
  have hex : ¬(IsSquare (4*n-n/2) ∨ IsSquare (n/2+1)) := by
    intro h
    exact hnB (mem_union_right _ (mem_filter.mpr ⟨hn,hp,h8,h⟩))
  have hnot : ¬ Squarefree (n/2) := by
    intro hs
    exact hbad ⟨hp,by omega,by omega,hs,fun h => hex (.inl h),fun h => hex (.inr h)⟩
  rw [Nat.squarefree_iff_prime_squarefree] at hnot
  push Not at hnot
  obtain ⟨p,hpp,hd⟩ := hnot
  have hp2 : 2 < p := by
    have h := hpp.two_le
    by_contra! he
    have : p = 2 := by omega
    subst p
    omega
  have hd' : p^2 ∣ n-1 := by
    rw [show n-1 = 2*(n/2) by omega,sq]
    exact dvd_mul_of_dvd_right hd 2
  have hpt : p ≤ T := by
    by_contra! hl
    exact hnB (mem_union_left _ (mem_filter.mpr ⟨hn,hp,p,hpp,hl,hd'⟩))
  have hi : p ∈ P := mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp2,hpt⟩,hpp⟩
  exact ⟨p,hi,class_hit hpp hp2 h8 (hr p hi).2.2.1 (hr p hi).2.2.2 hd'⟩

theorem rejection (T : ℕ) (r : ℕ → ℕ) :
    let P := (Ioc 2 T).filter Nat.Prime
    let B := fun x : ℕ => (((Icc 1 x).filter fun n =>
      n.Prime ∧ ∃ p : ℕ, p.Prime ∧ T < p ∧ p^2 ∣ n-1) ∪
      ((Icc 1 x).filter fun n =>
      n.Prime ∧ n%8=7 ∧ (IsSquare (4*n-n/2) ∨ IsSquare (n/2+1))))
    let R := fun (w r x m : ℕ) =>
      ∑ n ∈ (Icc 1 x).filter (fun n => n.Prime ∧ (m-n).Prime ∧ n%w=r%w), Λ n * Λ (m-n)
    (∀ p ∈ P, r p < 8*p^2 ∧ (r p).Coprime (8*p^2) ∧
      r p ≡ 7 [MOD 8] ∧ r p ≡ 1 [MOD p^2]) →
    ∀ x m : ℕ, m ∈ Ioc (2*x) (3*x) → Exceptional m →
      R 8 7 x m ≤ (∑ n ∈ B x, Λ n * Λ (m-n)) + ∑ p ∈ P, R (8*p^2) (r p) x m := by
  intro P B R hr x m hm he
  have hl := (mem_Ioc.mp hm).1
  let A := fun (w v : ℕ) =>
    (Icc 1 x).filter (fun n => n.Prime ∧ (m-n).Prime ∧ n%w=v%w)
  let f := fun n => Λ n * Λ (m-n)
  have hf (n : ℕ) : 0 ≤ f n :=
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg
  change (∑ n ∈ A 8 7, f n) ≤ (∑ n ∈ B x, f n) + ∑ p ∈ P, ∑ n ∈ A (8*p^2) (r p), f n
  rw [← sum_filter_add_sum_filter_not (A 8 7) (fun n => n ∈ B x)]
  apply add_le_add
  · apply sum_le_sum_of_subset_of_nonneg _ (fun n _ _ => hf n)
    intro n h
    exact (mem_filter.mp h).2
  apply union_weight _ P (fun p => A (8*p^2) (r p)) f hf
  intro n hn
  obtain ⟨hn,hnB⟩ := mem_filter.mp hn
  obtain ⟨hn,hp,hq,h8⟩ := mem_filter.mp hn
  have hn' := (mem_Icc.mp hn).2
  have hbad : ¬ IsTerm n := by
    intro hg
    apply he.2.2
    refine ⟨n,mem_range.mpr (by omega),hg,?_,?_⟩
    · unfold Nat.dist; omega
    · right; rwa [show Nat.dist m n = m-n by unfold Nat.dist; omega]
  obtain ⟨p,hi,hmod⟩ := blocks T r hr x n hn hp h8 hbad hnB
  exact ⟨p,hi,mem_filter.mpr ⟨hn,hp,hq,hmod⟩⟩

/-- Compare each failed representation with its arithmetic model.
All losses from small squares have total local mass at most 3/4. -/
theorem budget_difference (P : Finset ℕ) (hp : ∀ p ∈ P, 2 < p)
    (U V b : ℝ) (C D : ℕ → ℝ) (hu : 0 ≤ U)
    (hc : ∀ p ∈ P, C p ≤ U * (1 / ((p:ℝ)*(p-2))))
    (hd : V ≤ b + ∑ p ∈ P, D p) :
    U/4 ≤ |V-U| + (∑ p ∈ P, |D p - C p|) + b := by
  have h1 : (∑ p ∈ P, C p) ≤ U*(3/4) := by
    refine (sum_le_sum hc).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (local_budget P hp) hu
  have h2 : (∑ p ∈ P, D p) - (∑ p ∈ P, C p) ≤ ∑ p ∈ P, |D p - C p| := by
    rw [← sum_sub_distrib]
    exact sum_le_sum fun _ _ => le_abs_self _
  linarith only [h1,h2,hd,neg_le_abs (V-U)]

theorem upper_failure (S : ℕ → ℝ) (c : ℝ) (hc : 0 < c) (hs : ∀ n, c ≤ S n)
    (hi : ∀ n p : ℕ, 0 < n → p.Prime → 2 < p →
       S (n * p^2) * (p - 2 : ℝ) ≤ S n * (p - 1 : ℝ))
    (T : ℕ) (r : ℕ → ℕ) :
    let P := (Ioc 2 T).filter Nat.Prime
    let B := fun x : ℕ => (((Icc 1 x).filter fun n =>
      n.Prime ∧ ∃ p : ℕ, p.Prime ∧ T < p ∧ p^2 ∣ n-1) ∪
      ((Icc 1 x).filter fun n =>
      n.Prime ∧ n%8=7 ∧ (IsSquare (4*n-n/2) ∨ IsSquare (n/2+1))))
    let R := fun (w r x m : ℕ) =>
      ∑ n ∈ (Icc 1 x).filter (fun n => n.Prime ∧ (m-n).Prime ∧ n%w=r%w), Λ n * Λ (m-n)
    let M := fun (w r x m : ℕ) => (x:ℝ) *
      (((if (m-r).Coprime w then 1 else 0)/(w.totient:ℝ)) * S (m*w))
    let err := fun w v x m => |R w v x m - M w v x m|
    (∀ p ∈ P, r p < 8*p^2 ∧ (r p).Coprime (8*p^2) ∧
      r p ≡ 7 [MOD 8] ∧ r p ≡ 1 [MOD p^2]) →
    ∀ x : ℕ, ((Ioc (2*x) (3*x)).filter Exceptional).card * ((x:ℝ)*c/16) ≤
        (∑ m ∈ Ioc (2*x) (3*x), err 8 7 x m) +
        (∑ p ∈ P, ∑ m ∈ Ioc (2*x) (3*x), err (8*p^2) (r p) x m) +
        (∑ m ∈ Ioc (2*x) (3*x), ∑ n ∈ B x, Λ n * Λ (m-n)) := by
  intro P B R M err hr x
  have hn (n : ℕ) : 0 ≤ S n := hc.le.trans (hs n)
  let I := Ioc (2*x) (3*x)
  let F := I.filter Exceptional
  let b := fun m => ∑ n ∈ B x, Λ n * Λ (m-n)
  have step (m : ℕ) (hm : m ∈ F) :
      (x:ℝ)*c/16 ≤ err 8 7 x m + (∑ p ∈ P, err (8*p^2) (r p) x m) + b m := by
    obtain ⟨hm,he⟩ := mem_filter.mp hm
    have hm7 := he.1
    have val := (base_value m he.2.1).resolve_right (by omega)
    have me : M 8 7 x m = x * (1/4 * S (m*8)) := by simp only [M,val]
    refine le_trans (b := M 8 7 x m/4) ?_ ?_
    · rw [me]
      linarith only [mul_le_mul_of_nonneg_left (hs (m*8)) (Nat.cast_nonneg (α := ℝ) x)]
    apply budget_difference P (fun p hp => (mem_Ioc.mp (mem_filter.mp hp).1).1)
      _ (R 8 7 x m) _ (fun p => M (8*p^2) (r p) x m)
      (fun p => R (8*p^2) (r p) x m)
    · rw [me]
      have := hn (m*8)
      positivity
    · intro p hp
      have h := local_loss hn hi m p (r p) (by omega) (mem_filter.mp hp).2
        (mem_Ioc.mp (mem_filter.mp hp).1).1
      rw [me,mul_assoc]
      exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
    exact rejection T r hr x m hm he
  have h0 (m : ℕ) : 0 ≤ err 8 7 x m + (∑ p ∈ P, err (8*p^2) (r p) x m) + b m :=
    add_nonneg (add_nonneg (abs_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _))
      (sum_nonneg fun _ _ => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
        ArithmeticFunction.vonMangoldt_nonneg)
  have he := (sum_le_sum step).trans (sum_le_sum_of_subset_of_nonneg
    (filter_subset Exceptional I) (fun m _ _ => h0 m))
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,sum_add_distrib,
    sum_comm (s := I) (t := P)] at he
  exact he

/-- The small square exclusions are finite for fixed T. Only after
fixing T do we choose the precision of the progression estimates. -/
theorem exceptional_band (h1 : H1) (h2 : H2) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop,
      (((Ioc (2*x) (3*x)).filter Exceptional).card:ℝ) ≤ ε*x := by
  obtain ⟨S,c,hc,hs,hi,hap⟩ := h2 h1
  let η := ε*c/32
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨T,hT⟩ := exists_nat_gt (30/η)
  have ht : 0 < T := by exact_mod_cast (show (0:ℝ) < T by exact lt_trans (by positivity) hT)
  have hT' : 30/(T:ℝ) ≤ η := by
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact ((div_lt_iff₀ hη).mp hT).le
  let P := (Ioc 2 T).filter Nat.Prime
  obtain ⟨r,hr⟩ := choose_classes T
  let δ := η/(1+(P.card:ℝ))
  have hδ : 0 < δ := by unfold δ; positivity
  let R := fun (w r x m : ℕ) =>
      ∑ n ∈ (Icc 1 x).filter (fun n => n.Prime ∧ (m-n).Prime ∧ n%w=r%w), Λ n * Λ (m-n)
  let M := fun (w r x m : ℕ) => (x:ℝ) *
      (((if (m-r).Coprime w then 1 else 0)/(w.totient:ℝ)) * S (m*w))
  let E := fun w v (x : ℕ) => ∑ m ∈ Ioc (2*x) (3*x), |R w v x m - M w v x m|
  have all : ∀ᶠ x : ℕ in atTop, ∀ p ∈ P, E (8*p^2) (r p) x ≤ δ*(x:ℝ)^2 := by
    apply (eventually_all_finset P).mpr
    intro p hp
    have hp2 := (mem_Ioc.mp (mem_filter.mp hp).1).1
    exact hap (8*p^2) (r p) (Nat.mul_pos (by decide) (Nat.pow_pos (by omega)))
      (Even.mul_right (by decide : Even (8:ℕ)) _) (hr p hp).1 (hr p hp).2.1 δ hδ
  filter_upwards [all,hap 8 7 (by decide) (by decide) (by decide) (by decide) δ hδ,
    discarded_mass h1 T ht, eventually_gt_atTop 0] with x hP h8 hb hx
  have e1 := sum_le_sum hP
  rw [sum_const,nsmul_eq_mul] at e1
  have e2 : δ*(x:ℝ)^2+P.card*(δ*(x:ℝ)^2) = η*(x:ℝ)^2 := by
    unfold δ
    have : 0 < 1+(P.card:ℝ) := by positivity
    field_simp
  have e3 : 30*(x:ℝ)^2/T ≤ η*(x:ℝ)^2 := by
    rw [mul_comm (30:ℝ),mul_div_assoc,mul_comm η]
    exact mul_le_mul_of_nonneg_left hT' (sq_nonneg _)
  have hsum := (upper_failure S c hc hs hi T r hr x).trans
    (add_le_add ((add_le_add h8 e1).trans_eq e2) (hb.trans e3))
  apply le_of_mul_le_mul_right _ (show 0 < (x:ℝ)*c/16 by positivity)
  refine hsum.trans_eq ?_
  unfold η
  ring

/-- Pass from (2x,3x] to an initial interval by strong induction. -/
theorem cumulative (h1 : H1) (h2 : H2) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ n : ℕ, (((Icc 1 n).filter Exceptional).card:ℝ) ≤ K + 2*ε*n := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (exceptional_band h1 h2 ε hε)
  let K := 3*T+15
  refine ⟨K,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ K
    · have h : ((Icc 1 n).filter Exceptional).card ≤ K := by
        apply le_trans (card_filter_le _ _)
        simpa using hn
      exact (show (((Icc 1 n).filter Exceptional).card:ℝ) ≤ K by exact_mod_cast h).trans
        (le_add_of_nonneg_right (by positivity))
    let x := n/3+1
    have hx : T ≤ x := by unfold K at hn;unfold x;omega
    have hl : 2*x < n := by unfold K at hn;unfold x;omega
    have hu : n ≤ 3*x := by unfold x;omega
    have hx' : 5*x ≤ 2*n := by unfold K at hn;unfold x;omega
    have sub : ((Icc 1 n).filter Exceptional) ⊆
        ((Icc 1 (2*x)).filter Exceptional) ∪ ((Ioc (2*x) (3*x)).filter Exceptional) := by
      intro m hm
      obtain ⟨hm,he⟩ := mem_filter.mp hm
      obtain ⟨hm1,hmn⟩ := mem_Icc.mp hm
      rcases le_or_gt m (2*x) with h|h
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hm1,h⟩,he⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨h,hmn.trans hu⟩,he⟩)
    have e := Nat.cast_le (α := ℝ) |>.mpr
      ((card_le_card sub).trans (card_union_le _ _))
    rw [Nat.cast_add] at e
    refine (e.trans (add_le_add (ih _ hl) (hT x hx))).trans ?_
    push_cast
    have e' : 5*(x:ℝ) ≤ 2*n := by exact_mod_cast hx'
    nlinarith only [mul_le_mul_of_nonneg_left e' hε.le]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a240583.main := by
  intro h1 h2
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨K,hK⟩ := cumulative h1 h2 (ε/8) (by positivity)
  obtain ⟨B,hB⟩ := exists_nat_gt (2*K/ε)
  filter_upwards [eventually_ge_atTop B,eventually_gt_atTop 0] with N hN hp
  have hn : (0:ℝ) < N := by exact_mod_cast hp
  have he : exceptionCount N ≤ ((Icc 1 (2*N)).filter Exceptional).card := by
    unfold exceptionCount
    apply card_le_card_of_injOn (fun j => 2*j)
    · intro j hj
      obtain ⟨hj,he⟩ := mem_filter.mp hj
      have hl : 47 < 2*j := he.1
      have hu : j < N := mem_range.mp hj
      change 2*j ∈ (Icc 1 (2*N)).filter Exceptional
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,he⟩
    intro i _ j _ hij
    change 2*i=2*j at hij
    omega
  have hu := (Nat.cast_le (α := ℝ) |>.mpr he).trans (hK (2*N))
  push_cast at hu
  have hk := (div_lt_iff₀ hε).mp (hB.trans_le (by exact_mod_cast hN : (B:ℝ) ≤ N))
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity),div_lt_iff₀ hn]
  linarith

end OMA.R_oeis_a240583_R2
