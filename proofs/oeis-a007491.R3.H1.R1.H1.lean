import OMAReductions.R_oeis_a007491_R3_H1_R1

-- Step oeis-a007491.R3.H1.R1.H1
-- Credit: @Cube-Oakley
-- Method: Chebyshev's 1852 factorial combination (Memoire sur les nombres premiers);
-- see M. Eberl, Concrete bounds for Chebyshev's prime counting functions,
-- https://isa-afp.org/browser_info/current/AFP/Chebyshev_Prime_Bounds/outline.pdf

/-! Counting multiples of each d ≤ n in (n^2, n^2+2n] bounds the sum by
log((2n)!) + 2 psi(n) - psi(2n). For n ≤ 32 this is an exact integer comparison,
for n ≤ 32768 kernel-checked bounds on lcm(1..n) suffice, and beyond that
Chebyshev's 2,3,5,30 combination gives the needed psi bounds. -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b6328de3dc3320166ddd1ec894d7a2937304fdb6/proofs/oeis-a062730.R2.H1.R2.H1.lean#L24-L192 (via LTS Wiki)
-- Credit: @PythonProgrammer77
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/392423
namespace A7491Grid.Grid

noncomputable section

/-- M is the positive least common multiple of the integers in (a,b]. -/
structure Segment (a b M : Nat) : Prop where
  pos : 0 < M
  multiple : ∀ z : Nat, a < z → z ≤ b → z ∣ M
  least : ∀ v : Nat, (∀ z : Nat, a < z → z ≤ b → z ∣ v) → M ∣ v

private theorem empty : Segment 0 0 1 :=
  ⟨Nat.zero_lt_one, fun z hl hu => by omega, fun v _ => Nat.one_dvd v⟩

private theorem single (a : Nat) : Segment a (a+1) (a+1) := by
  refine ⟨Nat.succ_pos _, ?_, fun v h => h (a+1) (Nat.lt_succ_self _) (Nat.le_refl _)⟩
  intro z hl hu
  exact (show z = a+1 by omega) ▸ Nat.dvd_refl _

private theorem Segment.join {a b c M N : Nat}
    (s : Segment a b M) (t : Segment b c N) (hab : a ≤ b) (hbc : b ≤ c) :
    Segment a c (Nat.lcm M N) := by
  refine ⟨Nat.lcm_pos s.pos t.pos, ?_, ?_⟩
  · intro z hl hu
    by_cases h : z ≤ b
    · exact Nat.dvd_trans (s.multiple z hl h) (Nat.dvd_lcm_left _ _)
    · exact Nat.dvd_trans (t.multiple z (by omega) hu) (Nat.dvd_lcm_right _ _)
  · intro v hv
    exact Nat.lcm_dvd (s.least v fun z hl hu => hv z hl (Nat.le_trans hu hbc))
      (t.least v fun z hl hu => hv z (Nat.lt_of_le_of_lt hab hl) hu)

private theorem Segment.le {a b c M N : Nat}
    (s : Segment a b M) (t : Segment a c N) (h : b ≤ c) : M ≤ N :=
  Nat.le_of_dvd t.pos (s.least N fun z hl hu => t.multiple z hl (Nat.le_trans hu h))

/-- Start with consecutive pairs, whose lcm is just their product.
The balanced tree keeps the intermediate operands of most gcds small. -/
private def paired (h a : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun t => Nat.mul (t+1) (t+2))
    (fun j sub t => Nat.lcm (sub t) (sub (t+2^(j+1)))) h a

private theorem paired_ok (h a : Nat) : Segment a (a+2^(h+1)) (paired h a) := by
  induction h generalizing a with
  | zero =>
    have s := (single a).join (single (a+1)) (Nat.le_succ a) (Nat.le_succ (a+1))
    rw [Nat.lcm_eq_mul_div, Nat.gcd_self_add_right, Nat.gcd_one_right, Nat.div_one] at s
    exact s
  | succ h ih =>
    rw [Nat.pow_succ _ (h+1), show a+2^(h+1)*2 = a+2^(h+1)+2^(h+1) by omega]
    exact (ih a).join (ih (a+2^(h+1))) (Nat.le_add_right _ _) (Nat.le_add_right _ _)

private def tree (h a : Nat) := Nat.casesOn (motive := fun _ => Nat) h (a+1) (fun j => paired j a)

private theorem tree_ok (h a : Nat) : Segment a (a+2^h) (tree h a) := by
  cases h with
  | zero => exact single a
  | succ h => exact paired_ok h a

def upper (n : Nat) := 3006*n/1000

def lower (n : Nat) := (1380*n+999)/1000-5

private def depth (a : Nat) := if a < 256 then 0 else a.log2 - 5

private def good (a b M N : Nat) : Bool :=
  Nat.ble (N^2) (1 <<< upper (a+1)) &&
  Nat.ble (1 <<< lower b) (Nat.lcm M (a+1))

/-- Check a single pair of inequalities for the whole interval (a,b]. -/
private theorem window {a b n M N L : Nat}
    (s : Segment 0 a M) (t : Segment 0 b N) (r : Segment 0 n L)
    (g : good a b M N = true) (hl : a < n) (hu : n ≤ b) :
    L^2 ≤ 2^upper n ∧ 2^lower n ≤ L := by
  obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp g
  have h₁ := Nat.le_of_ble_eq_true x
  have h₂ := Nat.le_of_ble_eq_true y
  rw [Nat.shiftLeft_eq, Nat.one_mul] at h₁ h₂
  have q := s.join (single a) (Nat.zero_le _) (Nat.le_succ _)
  constructor
  · exact Nat.le_trans (Nat.pow_le_pow_left (r.le t hu) _) (Nat.le_trans h₁
      (Nat.pow_le_pow_right (by decide) (by unfold upper; omega)))
  · exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by unfold lower; omega))
      (Nat.le_trans h₂ (q.le r hl))

/-- Take singletons through 256, then 32 blocks per doubling of the argument. -/
def runGrid (target fuel a M : Nat) : Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun t _ => Nat.ble target t)
    (fun _ next t m =>
      let h := depth t
      let u := t+2^h
      let w := Nat.lcm m (tree h t)
      good t u m w && next u w) fuel a M

private theorem grid_ok {target fuel a M n L : Nat}
    (ok : runGrid target fuel a M = true) (s : Segment 0 a M)
    (hl : a < n) (hu : n ≤ target) (r : Segment 0 n L) :
    L^2 ≤ 2^upper n ∧ 2^lower n ≤ L := by
  induction fuel generalizing a M with
  | zero =>
    change Nat.ble target a = true at ok
    have := Nat.le_of_ble_eq_true ok
    omega
  | succ fuel ih =>
    let h := depth a
    let b := a+2^h
    let N := Nat.lcm M (tree h a)
    change (good a b M N && runGrid target fuel b N) = true at ok
    obtain ⟨hg,hr⟩ := Bool.and_eq_true_iff.mp ok
    have t : Segment 0 b N := s.join (tree_ok h a) (Nat.zero_le _) (Nat.le_add_right _ _)
    by_cases hnb : n ≤ b
    · exact window s t r hg hl hnb
    · exact ih hr t (by omega)

private theorem checked : runGrid 65536 512 0 1 = true := by decide +kernel

theorem bounds {n L : Nat} (hn : n ≤ 65536) (r : Segment 0 n L) :
    L^2 ≤ 2^upper n ∧ 2^lower n ≤ L := by
  by_cases h : n = 0
  · subst n
    rw [Nat.le_antisymm (r.le empty (Nat.le_refl _)) (empty.le r (Nat.le_refl _))]
    decide
  exact grid_ok checked empty (by omega) hn r

end
end A7491Grid.Grid

namespace A7491Grid

open Real

theorem logarithmic_bounds {n M : ℕ}
    (hp : 0 < M) (h₁ : M^2 ≤ 2^Grid.upper n) (h₂ : 2^Grid.lower n ≤ M) :
    log (M:ℝ) ≤ 1042/1000 * n ∧ 956/1000 * n - 4 ≤ log (M:ℝ) := by
  have hm : (0:ℝ) < M := by exact_mod_cast hp
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have hu : (M:ℝ)^2 ≤ 2^Grid.upper n := by exact_mod_cast h₁
  have hl : (2:ℝ)^Grid.lower n ≤ (M:ℝ) := by exact_mod_cast h₂
  have hu' := Real.log_le_log (by positivity) hu
  have hl' := Real.log_le_log (by positivity) hl
  rw [Real.log_pow, Real.log_pow] at hu'
  rw [Real.log_pow] at hl'
  norm_num only [Nat.cast_ofNat] at hu'
  constructor
  · have h : (1000:ℝ)*Grid.upper n ≤ 3006*(n:ℝ) := by
      exact_mod_cast (show 1000*Grid.upper n ≤ 3006*n by unfold Grid.upper; omega)
    have g := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
      (Nat.cast_nonneg (α:=ℝ) (Grid.upper n))
    linarith only [hn, h, g, hu']
  · have h : (1380:ℝ)*n ≤ 1000*Grid.lower n+5000 := by
      exact_mod_cast (show 1380*n ≤ 1000*Grid.lower n+5000 by unfold Grid.lower; omega)
    have g := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
      (Nat.cast_nonneg (α:=ℝ) (Grid.lower n))
    linarith only [hn, h, g, hl']

/-- The expression in this statement is definitionally Nat.lcmUpto n. -/
theorem base {n : ℕ} (hn : n ≤ 65536) :
    log (((Finset.Icc 1 n).lcm id : ℕ):ℝ) ≤ 1042/1000 * n ∧
    956/1000 * n - 4 ≤ log (((Finset.Icc 1 n).lcm id : ℕ):ℝ) := by
  have hs : Grid.Segment 0 n ((Finset.Icc 1 n).lcm id) := by
    refine ⟨Nat.pos_of_ne_zero (by simp), ?_, ?_⟩
    · intro z hl hu
      exact Finset.dvd_lcm (f:=id) (Finset.mem_Icc.mpr ⟨hl,hu⟩)
    · intro v hv
      apply Finset.lcm_dvd
      intro z hz
      exact hv z (Finset.mem_Icc.mp hz).1 (Finset.mem_Icc.mp hz).2
  obtain ⟨hu,hl⟩ := Grid.bounds hn hs
  exact logarithmic_bounds hs.pos hu hl

end A7491Grid

namespace A7491Small

open Finset ArithmeticFunction
open scoped ArithmeticFunction

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b6328de3dc3320166ddd1ec894d7a2937304fdb6/reductions/oeis-a159803.R1.H2.R1.lean#L97-L344 (via LTS Wiki)
-- Credit: @MonMothma1ABY
/-- Count factor pairs of integers in the open-closed interval. -/
lemma factor_pairs (x y : ℕ) :
    ∑ n ∈ Ioc x y, Real.log (n : ℝ) =
      ∑ a ∈ (Ioc x y).biUnion Nat.divisorsAntidiagonal, Λ a.1 := by
  have hd : (↑(Ioc x y) : Set ℕ).PairwiseDisjoint Nat.divisorsAntidiagonal := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro a ha hb
    exact hij ((Nat.mem_divisorsAntidiagonal.mp ha).1.symm.trans
      (Nat.mem_divisorsAntidiagonal.mp hb).1)
  rw [Finset.sum_biUnion hd]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  exact (Nat.sum_divisorsAntidiagonal (fun a _ => Λ a)).trans vonMangoldt_sum |>.symm

lemma mem_pairs (x y : ℕ) (a : ℕ × ℕ) :
    a ∈ (Ioc x y).biUnion Nat.divisorsAntidiagonal ↔ x < a.1*a.2 ∧ a.1*a.2 ≤ y := by
  simp only [mem_biUnion,mem_Ioc,Nat.mem_divisorsAntidiagonal]
  constructor
  · rintro ⟨n,hn,he,_⟩
    rwa [he]
  · rintro ⟨lo,hi⟩
    exact ⟨_,⟨lo,hi⟩,rfl,by omega⟩

/-- The contribution indexed by a divisor at most the cutoff. -/
lemma small_pairs (x y s : ℕ) :
    (∑ a ∈ (Ioc x y).biUnion Nat.divisorsAntidiagonal with a.1 ≤ s, Λ a.1) =
      ∑ d ∈ Icc 1 s, ((y/d-x/d : ℕ) : ℝ) * Λ d := by
  symm
  calc
    _ = ∑ d ∈ Icc 1 s, ∑ _e ∈ Ioc (x/d) (y/d), Λ d := by
      simp only [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
    _ = _ := by
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun a _ => (a.1,a.2)) ?_ ?_ ?_ (by intros; rfl)
      · rintro ⟨d,e⟩ ha
        obtain ⟨hd,he⟩ := mem_sigma.mp ha
        obtain ⟨hd1,hd2⟩ := mem_Icc.mp hd
        obtain ⟨lo,hi⟩ := mem_Ioc.mp he
        simp only [mem_filter,mem_pairs]
        exact ⟨⟨by simpa [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul hd1).mp lo,
          by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hd1).mp hi⟩,hd2⟩
      · rintro ⟨a,b⟩ _ ⟨c,d⟩ _ e
        simp only [Prod.mk.injEq] at e
        rcases e with ⟨rfl,rfl⟩
        rfl
      · rintro ⟨d,e⟩ ha
        simp only [mem_filter,mem_pairs] at ha
        have hd : 0 < d := by by_contra! h; have z : d = 0 := (by omega); simp [z] at ha
        refine ⟨⟨d,e⟩, mem_sigma.mpr ⟨mem_Icc.mpr ⟨hd,ha.2⟩, mem_Ioc.mpr ⟨?_,?_⟩⟩, rfl⟩
        · rw [Nat.div_lt_iff_lt_mul hd,mul_comm e d]
          exact ha.1.1
        · rw [Nat.le_div_iff_mul_le hd,mul_comm e d]
          exact ha.1.2

/-- Logarithm of a factorial as a sum over an enlarged divisor range. -/
lemma factorial_sum (n b : ℕ) (hn : n ≤ b) :
    (∑ a ∈ Ioc 0 n, Real.log (a:ℝ)) =
     ∑ d ∈ Icc 1 b, ((n/d:ℕ):ℝ) * Λ d := by
  rw [factor_pairs]
  have hh : ((Ioc 0 n).biUnion Nat.divisorsAntidiagonal).filter
      (fun a => a.1 ≤ b) = (Ioc 0 n).biUnion Nat.divisorsAntidiagonal := by
    apply Finset.filter_true_of_mem
    intro a ha
    obtain ⟨hl,hu⟩ := (mem_pairs _ _ _).mp ha
    have e : 1 ≤ a.2 := by by_contra! he; have z : a.2 = 0 := (by omega); simp [z] at hl
    exact (Nat.le_mul_of_pos_right _ e).trans (hu.trans hn)
  have z := small_pairs 0 n b
  rw [hh] at z
  simpa only [Nat.zero_div,Nat.sub_zero] using z

lemma factorial_fraction (n k : ℕ) :
    (∑ a ∈ Ioc 0 (n/k), Real.log (a:ℝ)) =
     ∑ d ∈ Icc 1 n, ((n/d/k:ℕ):ℝ) * Λ d := by
  rw [factorial_sum (n/k) n (Nat.div_le_self _ _)]
  apply sum_congr rfl
  intro d _
  rw [Nat.div_div_eq_div_mul, mul_comm k d, ← Nat.div_div_eq_div_mul]

lemma weight_30 (v : ℕ) (h : 0 < v) :
    v/2+v/3+v/5+(if v < 6 then 1 else 0) ≤ v+v/30 := by
  by_cases h6 : v < 6
  · rw [if_pos h6]
    interval_cases v <;> decide
  rw [if_neg h6]
  omega

/-- Chebyshev's 2,3,5,30 factorial combination counts every prime power
above n/6 with positive weight and gives no negative weights. -/
lemma cheb_floor (n : ℕ) :
    let L := fun v : ℕ => ∑ i ∈ Ioc 0 v, Real.log (i:ℝ)
    (∑ d ∈ Icc 1 n, Λ d) - (∑ d ∈ Icc 1 (n/6), Λ d) ≤
      L n - L (n/2) - L (n/3) - L (n/5) + L (n/30) := by
  intro L
  have down : (∑ d ∈ Icc 1 (n/6), Λ d) =
      ∑ d ∈ Icc 1 n, (if d ≤ n/6 then Λ d else 0) := by
    rw [← sum_filter]
    have ef : (Icc 1 n).filter (fun d => d ≤ n/6) = Icc 1 (n/6) := by
      ext d
      simp only [mem_filter,mem_Icc]
      omega
    rw [ef]
  unfold L
  rw [down, factorial_sum n n le_rfl, factorial_fraction, factorial_fraction,
    factorial_fraction, factorial_fraction, ← sum_sub_distrib, ← sum_sub_distrib,
    ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  apply Finset.sum_le_sum
  intro d hd
  obtain ⟨hd1,hd2⟩ := mem_Icc.mp hd
  have eq : d ≤ n/6 ↔ 6 ≤ n/d := by
    rw [Nat.le_div_iff_mul_le hd1, Nat.le_div_iff_mul_le (by decide : 0 < 6), mul_comm]
  have hv : 0 < n/d := by
    apply (Nat.le_div_iff_mul_le hd1).mpr
    simpa using hd2
  have w := weight_30 _ hv
  have nonneg : 0 ≤ Λ d := vonMangoldt_nonneg
  by_cases h6 : 6 ≤ n/d
  · rw [if_neg (not_lt.mpr h6),add_zero] at w
    rw [if_pos (eq.mpr h6)]
    have w' : ((n/d/2:ℕ):ℝ)+((n/d/3:ℕ):ℝ)+((n/d/5:ℕ):ℝ) ≤
        ((n/d:ℕ):ℝ)+((n/d/30:ℕ):ℝ) := by exact_mod_cast w
    linarith [mul_le_mul_of_nonneg_right w' nonneg]
  · rw [if_pos (not_le.mp h6)] at w
    rw [if_neg (mt eq.mp h6)]
    have w' : ((n/d/2:ℕ):ℝ)+((n/d/3:ℕ):ℝ)+((n/d/5:ℕ):ℝ)+1 ≤
        ((n/d:ℕ):ℝ)+((n/d/30:ℕ):ℝ) := by exact_mod_cast w
    linarith [mul_le_mul_of_nonneg_right w' nonneg]

lemma log_support {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    y * (Real.log x - Real.log y) ≤ x - y := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at h
  have h' := mul_le_mul_of_nonneg_left h hy.le
  rwa [mul_sub y (x/y), mul_div_cancel₀ _ hy.ne', mul_one] at h'

lemma logfac_bounds (n : ℕ) (hn : 1 ≤ n) :
    let L := ∑ i ∈ Ioc 0 n, Real.log (i:ℝ)
    (n:ℝ) * Real.log n - n + 1 ≤ L ∧
      L ≤ (n:ℝ) * Real.log n - n + 1 + Real.log n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    dsimp only at *
    rw [sum_Ioc_succ_top (Nat.zero_le n)]
    push_cast
    have p : (0:ℝ) < n := by positivity
    have q : (0:ℝ) < n + 1 := by positivity
    constructor
    · linarith [ih.1,log_support q p]
    · linarith [ih.2,log_support p q]

lemma mainterm_mono {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    x * Real.log x - x ≤ y * Real.log y - y := by
  have p : 0 < x := by linarith
  have q : 0 < y := by linarith
  linarith [log_support p q, mul_le_mul_of_nonneg_right hxy (Real.log_nonneg hx)]

lemma logfac_scaled (n k : ℕ) (hk : 2 ≤ k) (hn : k ≤ n) :
    let T := (n:ℝ) / k * (Real.log n - Real.log k) - (n:ℝ) / k + 1
    let L := ∑ i ∈ Ioc 0 (n/k), Real.log (i:ℝ)
    T - Real.log n ≤ L ∧ L ≤ T + Real.log n := by
  intro T L
  have hk0 : 0 < k := by omega
  have hq : 1 ≤ n/k := (Nat.le_div_iff_mul_le hk0).mpr (by simpa using hn)
  have hp : 0 < n := by omega
  have hq' : (1:ℝ) ≤ ↑(n/k:ℕ) := by exact_mod_cast hq
  have lo : ((n/k:ℕ):ℝ) ≤ (n:ℝ)/k := Nat.cast_div_le
  have hi : (n:ℝ)/k ≤ ((n/k:ℕ)+1:ℕ) := by
    apply (div_le_iff₀ (by positivity : (0:ℝ) < k)).mpr
    have hv : n < (n/k+1)*k := (Nat.div_lt_iff_lt_mul hk0).mp (Nat.lt_succ_self _)
    exact_mod_cast hv.le
  have hx : n/k + 1 ≤ n := Nat.div_lt_self hp hk
  have hx' : ((n/k+1:ℕ):ℝ) ≤ n := by exact_mod_cast hx
  have l1 := Real.log_le_log (by positivity) hx'
  have l0 := Real.log_le_log (by linarith : (0:ℝ) < ↑(n/k:ℕ))
    (show ((n/k:ℕ):ℝ) ≤ n by exact_mod_cast Nat.div_le_self n k)
  have p1 := (logfac_bounds (n/k+1) (by omega)).1
  rw [sum_Ioc_succ_top (Nat.zero_le _)] at p1
  have p0 := (logfac_bounds (n/k) hq).2
  unfold T L
  rw [← Real.log_div (by positivity) (by positivity)]
  constructor
  · linarith [mainterm_mono (hq'.trans lo) hi]
  · linarith [mainterm_mono hq' lo]

lemma cheb_step (n : ℕ) (hn : 30 ≤ n) :
    (∑ d ∈ Icc 1 n, Λ d) ≤ (∑ d ∈ Icc 1 (n/6), Λ d) +
      (37:ℝ)/40 * n + 5 * Real.log n := by
  have a := cheb_floor n
  have b := (logfac_bounds n (by omega)).2
  have c := (logfac_scaled n 2 (by decide) (by omega)).1
  have d := (logfac_scaled n 3 (by decide) (by omega)).1
  have e := (logfac_scaled n 5 (by decide) (by omega)).1
  have f := (logfac_scaled n 30 (by decide) hn).2
  norm_num only [Nat.cast_ofNat] at c d e f
  have eq : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (30:ℝ) = 2*3*5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
  rw [eq] at f
  have g : Real.log 2/2 + Real.log 3/3 + Real.log 5/5 -
      (Real.log 2 + Real.log 3 + Real.log 5)/30 ≤ 37/40 := by
    linarith [Real.log_two_lt_d9,Real.log_three_lt_d9,Real.log_five_lt_d9]
  linarith only [a,b,c,d,e,f,mul_le_mul_of_nonneg_right g (Nat.cast_nonneg n)]

lemma coarse (n : ℕ) : (∑ d ∈ Icc 1 n, Λ d) ≤ (27:ℝ)/5*n := by
  have a := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg n)
  rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast] at a
  have b : Real.log 4 + 4 ≤ 27/5 := by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  apply le_trans _ (a.trans (mul_le_mul_of_nonneg_right b (Nat.cast_nonneg n)))
  apply sum_le_sum_of_subset_of_nonneg
  · intro d hd
    exact mem_Icc.mpr ⟨Nat.zero_le _,(mem_Icc.mp hd).2⟩
  · intros
    exact vonMangoldt_nonneg

lemma log_tail (n : ℕ) (hn : 32768 ≤ n) :
    16 * Real.log n + 1 ≤ (n:ℝ)/160 := by
  have hp : (32768:ℝ) ≤ n := by exact_mod_cast hn
  have z := log_support (show (0:ℝ) < n by linarith) (show (0:ℝ) < 32768 by norm_num)
  have a : Real.log 32768 ≤ 105/10 := by
    rw [show (32768:ℝ) = 2^15 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  linarith

/-- Three rounds leave at most n/216 for the coarse estimate. -/
lemma psi_budget (n : ℕ) (hn : 32768 ≤ n) :
    (∑ d ∈ Icc 1 n, Λ d) + Real.log n + 1 ≤ (57:ℝ)/50*n := by
  have a := cheb_step n (by omega)
  have b := cheb_step (n/6) (by omega)
  have c := cheb_step (n/6/6) (by omega)
  have d := coarse (n/6/6/6)
  have e := log_tail n hn
  have a6 : ((n/6:ℕ):ℝ) ≤ (n:ℝ)/6 := by
    simpa using (Nat.cast_div_le (α := ℝ) (m := n) (n := 6))
  have a36 : ((n/6/6:ℕ):ℝ) ≤ ((n/6:ℕ):ℝ)/6 := by
    simpa using (Nat.cast_div_le (α := ℝ) (m := n/6) (n := 6))
  have a216 : ((n/6/6/6:ℕ):ℝ) ≤ ((n/6/6:ℕ):ℝ)/6 := by
    simpa using (Nat.cast_div_le (α := ℝ) (m := n/6/6) (n := 6))
  have l6 : Real.log (↑(n/6:ℕ)) ≤ Real.log n :=
    Real.log_le_log (by exact_mod_cast (show 0 < n/6 by omega))
      (by exact_mod_cast (show n/6 ≤ n by omega))
  have l36 : Real.log (↑(n/6/6:ℕ)) ≤ Real.log n :=
    Real.log_le_log (by exact_mod_cast (show 0 < n/6/6 by omega))
      (by exact_mod_cast (show n/6/6 ≤ n by omega))
  linarith [Nat.cast_nonneg (α := ℝ) n]
-- End of reused code.

noncomputable def P (n : ℕ) : ℝ := ∑ d ∈ Icc 1 n, Λ d

noncomputable def F (n : ℕ) : ℝ := ∑ i ∈ Ioc 0 n, Real.log (i:ℝ)

lemma P_eq (n : ℕ) : P n = Real.log (n.lcmUpto : ℝ) := by
  rw [← Chebyshev.psi_eq_log_lcmUpto, Chebyshev.psi, Nat.floor_natCast, P]
  congr 1

lemma F_eq (n : ℕ) : F n = Real.log (n.factorial : ℝ) := by
  unfold F
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le n), ih, Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity), add_comm]

/-- Reindex the window sum by the small divisor. -/
lemma expand (n : ℕ) (hn : 1 ≤ n) :
    (∑ m ∈ Ioc (n^2) ((n+1)^2-1),
      ∑ d ∈ (m.divisors.erase m).filter (fun d => d ≤ n), Λ d) =
      ∑ d ∈ Icc 1 n, (((n^2+2*n)/d-n^2/d : ℕ) : ℝ) * Λ d := by
  have eb : (n+1)^2-1 = n^2+2*n := by rw [show (n+1)^2=n^2+2*n+1 by ring]; omega
  have hnn : n ≤ n^2 := by nlinarith
  rw [eb, ← small_pairs (n^2) (n^2+2*n) n]
  have hd : (↑(Ioc (n^2) (n^2+2*n)) : Set ℕ).PairwiseDisjoint Nat.divisorsAntidiagonal := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro a ha hb
    exact hij ((Nat.mem_divisorsAntidiagonal.mp ha).1.symm.trans
      (Nat.mem_divisorsAntidiagonal.mp hb).1)
  rw [sum_filter, sum_biUnion hd]
  refine sum_congr rfl (fun m hm => ?_)
  have hm' := (mem_Ioc.mp hm).1
  rw [Nat.sum_divisorsAntidiagonal (fun a _ => if a ≤ n then Λ a else 0), ← sum_filter]
  have hne : ∀ d, d ≤ n → d ≠ m := by
    intro d hd e; omega
  congr 1
  ext d
  simp only [mem_filter, mem_erase, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨_, h⟩, hle⟩; exact ⟨h, hle⟩
  · rintro ⟨h, hle⟩; exact ⟨⟨hne d hle, h⟩, hle⟩

lemma count_le (x L d : ℕ) (hd : 0 < d) : (x+L)/d - x/d ≤ L/d + 1 := by
  rw [Nat.add_div hd]
  generalize x/d = q
  generalize L/d = r
  split_ifs <;> omega

lemma majorant (n : ℕ) :
    (∑ d ∈ Icc 1 n, (((n^2+2*n)/d-n^2/d : ℕ) : ℝ) * Λ d) ≤ F (2*n) + 2 * P n - P (2*n) := by
  have split : ∀ f : ℕ → ℝ, ∑ d ∈ Icc 1 (2*n), f d =
      ∑ d ∈ Icc 1 n, f d + ∑ d ∈ Ioc n (2*n), f d := by
    intro f
    rw [← sum_union]
    · congr 1
      ext d; simp only [mem_union, mem_Icc, mem_Ioc]; omega
    · rw [Finset.disjoint_left]; intro d h1 h2
      simp only [mem_Icc, mem_Ioc] at h1 h2; omega
  have hF : F (2*n) = ∑ d ∈ Icc 1 n, (((2*n)/d:ℕ):ℝ) * Λ d + ∑ d ∈ Ioc n (2*n), Λ d := by
    unfold F
    rw [factorial_sum (2*n) (2*n) le_rfl, split]
    congr 1
    refine sum_congr rfl (fun d hd => ?_)
    obtain ⟨h1, h2⟩ := mem_Ioc.mp hd
    have : (2*n)/d = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [this]; simp
  have hP : P (2*n) = P n + ∑ d ∈ Ioc n (2*n), Λ d := split _
  have hle : (∑ d ∈ Icc 1 n, (((n^2+2*n)/d-n^2/d : ℕ) : ℝ) * Λ d) ≤
      ∑ d ∈ Icc 1 n, (((2*n)/d:ℕ):ℝ) * Λ d + ∑ d ∈ Icc 1 n, Λ d := by
    rw [← sum_add_distrib]
    refine sum_le_sum (fun d hd => ?_)
    have u : ((((n^2+2*n)/d-n^2/d : ℕ)):ℝ) ≤ (((2*n)/d:ℕ):ℝ)+1 := by
      exact_mod_cast count_le (n^2) (2*n) d (mem_Icc.mp hd).1
    simpa only [add_mul,one_mul] using
      (mul_le_mul_of_nonneg_right u (vonMangoldt_nonneg (n := d)))
  have hPn : (∑ d ∈ Icc 1 n, Λ d) = P n := rfl
  linarith

/-! ### Tiny range: exact integer comparison -/

def lc : ℕ → ℕ
  | 0 => 1
  | k+1 => Nat.lcm (lc k) (k+1)

lemma lc_eq (n : ℕ) : lc n = n.lcmUpto := by
  induction n with
  | zero => simp [lc, Nat.lcmUpto]
  | succ k ih =>
    rw [lc, ih, Nat.lcmUpto, Nat.lcmUpto, ← insert_Icc_right_eq_Icc_add_one (by omega),
      lcm_insert, Nat.lcm_comm]
    rfl

lemma tiny_check : ∀ n < 33, 1 ≤ n → (2*n).factorial * lc n ^ 2 ≤ lc (2*n) * n^(2*n) := by
  decide +kernel

lemma tiny (n : ℕ) (h1 : 1 ≤ n) (h2 : n < 33) : F (2*n) + 2 * P n - P (2*n) ≤ (2 * n : ℝ) * Real.log n := by
  have h := tiny_check n h2 h1
  rw [lc_eq, lc_eq] at h
  have a : (0:ℝ) < (2*n).factorial := by exact_mod_cast Nat.factorial_pos _
  have b : (0:ℝ) < n.lcmUpto := by exact_mod_cast Nat.lcmUpto_pos _
  have c : (0:ℝ) < (2*n).lcmUpto := by exact_mod_cast Nat.lcmUpto_pos _
  have e : (0:ℝ) < n := by exact_mod_cast h1
  have h' : ((2*n).factorial : ℝ) * (n.lcmUpto : ℝ)^2 ≤ ((2*n).lcmUpto : ℝ) * (n:ℝ)^(2*n) := by
    exact_mod_cast h
  have l := Real.log_le_log (by positivity) h'
  rw [Real.log_mul a.ne' (by positivity), Real.log_mul c.ne' (by positivity),
    Real.log_pow, Real.log_pow] at l
  push_cast at l
  rw [F_eq, P_eq, P_eq]
  linarith

/-! ### Medium range: kernel-checked lcm bounds -/

lemma F_excess (n : ℕ) (hn : 1 ≤ n) :
    F (2*n) ≤ (2 * n : ℝ) * Real.log n - 0.6137 * n + 1 + Real.log (2*n) := by
  have b := (logfac_bounds (2*n) (by omega)).2
  push_cast at b
  rw [Real.log_mul (by norm_num) (by positivity)] at b
  unfold F
  have := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) n)
  rw [Real.log_mul (by norm_num) (by positivity)]
  linarith

lemma medium (n : ℕ) (h1 : 33 ≤ n) (h2 : n ≤ 32768) :
    F (2*n) + 2 * P n - P (2*n) ≤ (2 * n : ℝ) * Real.log n := by
  have u := (A7491Grid.base (n := n) (by omega)).1
  have l := (A7491Grid.base (n := 2*n) (by omega)).2
  have f := F_excess n (by omega)
  have hn : (33:ℝ) ≤ n := by exact_mod_cast h1
  have t := log_support (show (0:ℝ) < 2*n by positivity) (show (0:ℝ) < 64 by norm_num)
  have a : Real.log 64 ≤ 4.2 := by
    rw [show (64:ℝ) = 2^6 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  have u' : P n ≤ 1042/1000 * n := by rw [P_eq]; exact u
  have l' : 956/1000 * ((2*n:ℕ):ℝ) - 4 ≤ P (2*n) := by rw [P_eq]; exact l
  push_cast at l'
  linarith

/-! ### Large range: Chebyshev's combination -/

lemma cheb_floor_le (n : ℕ) :
    let L := fun v : ℕ => ∑ i ∈ Ioc 0 v, Real.log (i:ℝ)
    L n - L (n/2) - L (n/3) - L (n/5) + L (n/30) ≤ ∑ d ∈ Icc 1 n, Λ d := by
  intro L
  unfold L
  rw [factorial_sum n n le_rfl, factorial_fraction, factorial_fraction,
    factorial_fraction, factorial_fraction, ← sum_sub_distrib, ← sum_sub_distrib,
    ← sum_sub_distrib, ← sum_add_distrib]
  apply Finset.sum_le_sum
  intro d _
  have w : n/d + n/d/30 ≤ n/d/2 + n/d/3 + n/d/5 + 1 := by omega
  have w' : ((n/d:ℕ):ℝ)+((n/d/30:ℕ):ℝ) ≤
      ((n/d/2:ℕ):ℝ)+((n/d/3:ℕ):ℝ)+((n/d/5:ℕ):ℝ)+1 := by exact_mod_cast w
  linarith [mul_le_mul_of_nonneg_right w' (vonMangoldt_nonneg (n := d))]

lemma cheb_lower (n : ℕ) (hn : 30 ≤ n) :
    (9:ℝ)/10 * n - 5 * Real.log n - 1 ≤ ∑ d ∈ Icc 1 n, Λ d := by
  have a := cheb_floor_le n
  dsimp only at a
  have b := (logfac_bounds n (by omega)).1
  have c := (logfac_scaled n 2 (by decide) (by omega)).2
  have d := (logfac_scaled n 3 (by decide) (by omega)).2
  have e := (logfac_scaled n 5 (by decide) (by omega)).2
  have f := (logfac_scaled n 30 (by decide) hn).1
  norm_num only [Nat.cast_ofNat] at c d e f
  have eq : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (30:ℝ) = 2*3*5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
  rw [eq] at f
  have g : 9/10 ≤ Real.log 2/2 + Real.log 3/3 + Real.log 5/5 -
      (Real.log 2 + Real.log 3 + Real.log 5)/30 := by
    linarith [Real.log_two_gt_d9,Real.log_three_gt_d9,Real.log_five_gt_d9,
      Real.log_two_lt_d9,Real.log_three_lt_d9,Real.log_five_lt_d9]
  have g2 := mul_le_mul_of_nonneg_right g (Nat.cast_nonneg (α := ℝ) n)
  have key : (Real.log 2/2 + Real.log 3/3 + Real.log 5/5 -
      (Real.log 2 + Real.log 3 + Real.log 5)/30) * n - 4 * Real.log n - 1 =
      ((n:ℝ) * Real.log n - n + 1) - ((n:ℝ) / 2 * (Real.log n - Real.log 2) - (n:ℝ) / 2 + 1 + Real.log n)
      - ((n:ℝ) / 3 * (Real.log n - Real.log 3) - (n:ℝ) / 3 + 1 + Real.log n)
      - ((n:ℝ) / 5 * (Real.log n - Real.log 5) - (n:ℝ) / 5 + 1 + Real.log n)
      + ((n:ℝ) / 30 * (Real.log n - (Real.log 2 + Real.log 3 + Real.log 5)) - (n:ℝ) / 30 + 1 - Real.log n) := by ring
  have h0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  linarith only [a,b,c,d,e,f,g2,key,h0]

lemma large (n : ℕ) (hn : 32768 ≤ n) :
    F (2*n) + 2 * P n - P (2*n) ≤ (2 * n : ℝ) * Real.log n := by
  have u : P n + Real.log n + 1 ≤ (57:ℝ)/50*n := psi_budget n hn
  have l : (9:ℝ)/10 * ((2*n:ℕ):ℝ) - 5 * Real.log ((2*n:ℕ):ℝ) - 1 ≤ P (2*n) := cheb_lower _ (by omega)
  have t := log_tail n hn
  have f := F_excess n (by omega)
  push_cast at l
  rw [Real.log_mul (by norm_num) (by positivity)] at l f
  have h0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  linarith [Real.log_two_lt_d9]

lemma main_bound (n : ℕ) (hn : 1 ≤ n) :
    (∑ m ∈ Ioc (n^2) ((n+1)^2-1),
      ∑ d ∈ (m.divisors.erase m).filter (fun d => d ≤ n), Λ d)
      ≤ (2 * n : ℝ) * Real.log n := by
  rw [expand n hn]
  refine (majorant n).trans ?_
  by_cases h1 : n < 33
  · exact tiny n hn h1
  by_cases h2 : n ≤ 32768
  · exact medium n (by omega) h2
  · exact large n (by omega)

end A7491Small

theorem OMA.solution : OMA.R_oeis_a007491_R3_H1_R1.H1 := by
  intro n hn
  exact A7491Small.main_bound n hn
