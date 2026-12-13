import OMAStatements.S_oeis_a232398

/-!
# An exact finite-sieve criterion for the shifted powers problem

Write f(k) = 2^k − k, L = lcm(1,…,B). Once 2^K ≥ B, every block of L
successive exponents starting at or after K gives a permutation mod L
under f. See also Z.-W. Sun, arXiv:1312.1166, Theorem 1.1, for residue
coverage by exponential-linear sequences. Here the special choice of
modulus gives an exact multiplicity, by descent to smaller moduli.

For each input n we allow r rows beginning at 1 and t complete column
blocks beginning at K. The values n−f(i)−f(j) which survive division by
all primes at most B are distinct and number exactly r t φ(L). The
boundary row r=K+1 is possible only in the odd case. A pair in reverse
order there would give an even remainder, which is already excluded.

The two hypotheses ask whether the remaining primes, up to the individual
square roots, miss at least one of these values for some permissible
rectangle. The prime 2 is treated separately. Both implications of the
pointwise criterion are proved. The final auxiliary theorem gives an
explicit quadratic supply of distinct rough numbers for every fixed
sieve, uniformly in n. It does not decide primality of a survivor.
-/

-- Credit: @AlbertYe2
namespace OMA.R_oeis_a232398_R2

open Finset

/-- The even inputs. -/
def H1 : Prop := ∀ n : ℕ, 3 < n → n%2 = 0 →
  let f := fun k : ℕ => 2^k-k
  (∀ i j : ℕ, 0 < i → i ≤ j → n ≠ 2 + f i + f j) →
  ∃ B K t r : ℕ, 2 ≤ B ∧ 0 < K ∧ B ≤ 2^K ∧ 0 < t ∧ 0 < r ∧ r ≤ K ∧
    f r + f (K+t*Nat.lcmUpto B-1) + 2 ≤ n ∧
    (let L := Nat.lcmUpto B
     let cols := Ico K (K + t * L)
     let vals := fun i => (cols.filter fun j => L.Coprime (n - f i - f j)).image
        (fun j => n - f i - f j)
     let S := (Icc 1 r).biUnion vals
     Finset.card (S.filter (fun v => ∃ p ∈ v.sqrt.primesLE, B < p ∧ p ∣ v)) <
        r * (t * L.totient))

/-- The odd inputs, allowing the extra boundary row. -/
def H2 : Prop := ∀ n : ℕ, 3 < n → n%2 = 1 →
  let f := fun k : ℕ => 2^k-k
  (∀ i j : ℕ, 0 < i → i ≤ j → n ≠ 2 + f i + f j) →
  ∃ B K t r : ℕ, 2 ≤ B ∧ 0 < K ∧ B ≤ 2^K ∧ 0 < t ∧ 0 < r ∧ r ≤ K+1 ∧
    f r + f (K+t*Nat.lcmUpto B-1) + 2 ≤ n ∧
    (let L := Nat.lcmUpto B
     let cols := Ico K (K + t * L)
     let vals := fun i => (cols.filter fun j => L.Coprime (n - f i - f j)).image
        (fun j => n - f i - f j)
     let S := (Icc 1 r).biUnion vals
     Finset.card (S.filter (fun v => ∃ p ∈ v.sqrt.primesLE, B < p ∧ p ∣ v)) <
        r * (t * L.totient))

theorem offset_pos (k : ℕ) : 0 < (2^k - k) :=
  Nat.sub_pos_of_lt Nat.lt_two_pow_self

theorem offset_add (k : ℕ) : (2^k - k) + k = 2^k :=
  Nat.sub_add_cancel Nat.lt_two_pow_self.le

theorem small_dvd {b d : ℕ} (hd : 0 < d) (h : d ≤ b) : d ∣ Nat.lcmUpto b :=
  dvd_lcm (f := id) (mem_Icc.mpr ⟨hd,h⟩)

/-- The residue of a large enough power of 2 modulo d is determined by
the residues of the exponent modulo strictly smaller integers. -/
theorem pow_descent (d x y : ℕ) (hd : 0 < d) (hx : d ≤ 2^x) (hy : d ≤ 2^y)
    (he : ∀ e : ℕ, 0 < e → e < d → x ≡ y [MOD e]) : 2^x ≡ 2^y [MOD d] := by
  induction d using Nat.strong_induction_on generalizing x y with
  | h d ih =>
    by_cases hone : d = 1
    · simp only [hone,Nat.ModEq,Nat.mod_one]
    have hd1 : 1 < d := by omega
    rcases Nat.even_or_odd d with h | h
    · obtain ⟨a,ha⟩ := h
      have ha' : d = 2*a := by omega
      have hx' : 1 ≤ x := by
        by_contra! h
        rw [show x = 0 by omega,pow_zero] at hx
        omega
      have hy' : 1 ≤ y := by
        by_contra! h
        rw [show y = 0 by omega,pow_zero] at hy
        omega
      have hxp : 2^x = 2*2^(x-1) := by
        rw [← pow_succ',Nat.sub_add_cancel hx']
      have hyp : 2^y = 2*2^(y-1) := by
        rw [← pow_succ',Nat.sub_add_cancel hy']
      rw [hxp] at hx ⊢
      rw [hyp] at hy ⊢
      rw [ha']
      apply Nat.ModEq.mul_left'
      refine ih a (by omega) _ _ (by omega) (by omega) (by omega) ?_
      intro e he0 he1
      exact Nat.ModEq.sub hx' hy' (he e he0 (by omega)) (Nat.ModEq.refl _)
    · have hc := Nat.coprime_two_left.mpr h
      have hh := he d.totient (Nat.totient_pos.mpr hd) (Nat.totient_lt d hd1)
      unfold Nat.ModEq at hh ⊢
      rw [Nat.pow_totient_mod (k := x) hd1 hc,Nat.pow_totient_mod (k := y) hd1 hc,hh]

/-- The converse congruence works one modulus at a time in increasing order. -/
theorem recover_exponent {B x y : ℕ} (hx : B ≤ 2^x) (hy : B ≤ 2^y)
    (hxy : (2^x - x) ≡ (2^y - y) [MOD Nat.lcmUpto B]) :
    ∀ d : ℕ, 0 < d → d ≤ B → x ≡ y [MOD d] := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd hdB
    have hpow := pow_descent d x y hd (hdB.trans hx) (hdB.trans hy)
      (fun e he hed => ih e hed he (hed.le.trans hdB))
    have hoff := hxy.of_dvd (small_dvd hd hdB)
    rw [← offset_add x,← offset_add y] at hpow
    exact hoff.add_left_cancel hpow

/-- With L=lcm(1,…,B), congruence of the shifts mod L is equivalent
to congruence of the exponents mod L as soon as their powers reach B. -/
theorem offset_mod_iff {B x y : ℕ} (hx : B ≤ 2^x) (hy : B ≤ 2^y) :
    (2^x - x) ≡ (2^y - y) [MOD Nat.lcmUpto B] ↔ x ≡ y [MOD Nat.lcmUpto B] := by
  constructor
  · intro hxy
    have h : ∀ d ∈ Icc 1 B, x ≡ y [MOD d] := fun d hd =>
      recover_exponent hx hy hxy d (mem_Icc.mp hd).1 (mem_Icc.mp hd).2
    rcases le_total x y with hl | hl
    · exact (Nat.modEq_iff_dvd' hl).mpr (lcm_dvd fun d hd =>
        (Nat.modEq_iff_dvd' hl).mp (h d hd))
    · exact ((Nat.modEq_iff_dvd' hl).mpr (lcm_dvd fun d hd =>
        (Nat.modEq_iff_dvd' hl).mp (h d hd).symm)).symm
  · intro he
    have hpow : 2^x ≡ 2^y [MOD Nat.lcmUpto B] := by
      have hl : ∀ d ∈ Icc 1 B, 2^x ≡ 2^y [MOD d] := by
        intro d hd
        obtain ⟨hd0,hdb⟩ := mem_Icc.mp hd
        exact pow_descent d x y hd0 (hdb.trans hx) (hdb.trans hy)
          (fun e he0 hed => he.of_dvd (small_dvd he0 (hed.le.trans hdb)))
      rcases le_total (2^x) (2^y) with h | h
      · exact (Nat.modEq_iff_dvd' h).mpr (lcm_dvd fun d hd =>
          (Nat.modEq_iff_dvd' h).mp (hl d hd))
      · exact ((Nat.modEq_iff_dvd' h).mpr (lcm_dvd fun d hd =>
          (Nat.modEq_iff_dvd' h).mp (hl d hd).symm)).symm
    rw [← offset_add x,← offset_add y] at hpow
    exact he.add_right_cancel hpow

/-- For a complete interval of exponents we get each residue once, even
after reflecting the shifts about an arbitrary upper bound. -/
theorem block_totient {B K N : ℕ} (hK : B ≤ 2^K)
    (hN : ∀ i ∈ Ico K (K + Nat.lcmUpto B), (2^i - i) ≤ N) :
    #((Ico K (K + Nat.lcmUpto B)).filter
      (fun i => (Nat.lcmUpto B).Coprime (N-(2^i - i)))) =
      (Nat.lcmUpto B).totient := by
  let L := Nat.lcmUpto B
  let S := Ico K (K+L)
  let f := fun i => (N-(2^i - i)) % L
  have iF : Set.InjOn f ↑S := by
    intro i hi j hj hij
    have h₁ := hN i hi
    have h₂ := hN j hj
    obtain ⟨hiK,hiL⟩ := mem_Ico.mp hi
    obtain ⟨hjK,hjL⟩ := mem_Ico.mp hj
    have hmod : N-(2^i - i) ≡ N-(2^j - j) [MOD Nat.lcmUpto B] := hij
    have hEq : (2^i - i) ≡ (2^j - j) [MOD Nat.lcmUpto B] := by
      have hh := hmod.sub_left (Nat.sub_le _ _) (Nat.sub_le _ _)
      rwa [Nat.sub_sub_self h₁,Nat.sub_sub_self h₂] at hh
    have h := (offset_mod_iff (hK.trans (Nat.pow_le_pow_right (by decide) hiK))
      (hK.trans (Nat.pow_le_pow_right (by decide) hjK))).mp hEq
    change i ≡ j [MOD L] at h
    exact h.eq_of_abs_lt (by rw [abs_lt]; constructor <;> omega)
  have whole : S.image f = range L := by
    apply eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      have hL : 0 < L := by have := mem_Ico.mp hi; omega
      exact mem_range.mpr (Nat.mod_lt _ hL)
    · rw [card_range,card_image_of_injOn iF]
      simp [S]
  have hcop (i : ℕ) : L.Coprime (f i) ↔ L.Coprime (N-(2^i - i)) := by
    unfold f
    rw [Nat.coprime_comm (m := (N-(2^i - i))%L),
      Nat.coprime_iff_gcd_eq_one,Nat.coprime_iff_gcd_eq_one,← Nat.gcd_rec]
  change #(S.filter (fun i => L.Coprime (N-(2^i - i)))) = L.totient
  rw [Nat.totient_eq_card_coprime, ← whole,filter_image,
    card_image_of_injOn (iF.mono (filter_subset _ _))]
  congr 1
  exact filter_congr (fun i _ => (hcop i).symm)

/-- The small-prime sieve keeps precisely the residues counted above. -/
theorem coprime_iff_no_small (B n : ℕ) :
    (Nat.lcmUpto B).Coprime n ↔ ∀ p : ℕ, p.Prime → p ≤ B → ¬ p ∣ n := by
  constructor
  · intro hc p hp hB hpn
    have h := Nat.dvd_gcd (small_dvd hp.pos hB) hpn
    rw [hc.gcd_eq_one] at h
    exact hp.not_dvd_one h
  · intro h
    apply Nat.coprime_of_dvd
    intro p hp hL
    have hmem : p ∈ (Nat.lcmUpto B).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp,hL,Nat.lcmUpto_ne_zero B⟩
    rw [Nat.primeFactors_lcmUpto] at hmem
    exact h p hp (Nat.mem_primesLE.mp hmem).1

theorem offset_doubling {k : ℕ} (h : 0 < k) :
    2 * (2^k - k) ≤ (2^(k+1) - (k+1)) := by
  have h₁ := offset_add k
  have h₂ := offset_add (k+1)
  rw [pow_succ] at h₂
  omega

theorem offset_sep {k m : ℕ} (hk : 0 < k) (h : k < m) :
    2 * (2^k - k) ≤ (2^m - m) := by
  induction m, h using Nat.le_induction with
  | base => exact offset_doubling hk
  | succ m h ih => have := offset_doubling (k := m) (by omega); omega

theorem offset_strict {k m : ℕ} (hk : 0 < k) (h : k < m) :
    (2^k - k) < (2^m - m) := by
  have := offset_sep hk h
  have := offset_pos k
  omega

theorem offset_mono {k m : ℕ} (hk : 0 < k) (h : k ≤ m) :
    (2^k - k) ≤ (2^m - m) := by
  rcases h.eq_or_lt with he|hl
  · rw [he]
  exact (offset_strict hk hl).le

/-- The shifts have unique unordered pair sums, including the diagonal. -/
theorem pair_unique {i j k m : ℕ} (hi : 0 < i) (hij : i ≤ j) (hk : 0 < k) (hkm : k ≤ m)
    (hs : (2^i - i) + (2^j - j) = (2^k - k) + (2^m - m)) : i = k ∧ j = m := by
  have hjm : j = m := by
    rcases lt_trichotomy j m with h|h|h
    · have := offset_sep (by omega) h
      have := offset_mono hi hij
      have := offset_pos k
      omega
    · exact h
    · have := offset_sep (by omega) h
      have := offset_mono hk hkm
      have := offset_pos i
      omega
  subst m
  refine ⟨?_,rfl⟩
  rcases lt_trichotomy i k with h|h|h
  · have := offset_strict hi h
    omega
  · exact h
  · have := offset_strict hk h
    omega

/-- Within the square of shifts the subtractions do not truncate. -/
theorem offset_inside {i j N n : ℕ} (hi : 0 < i) (hj : 0 < j)
    (hiN : i < N) (hjN : j < N) (hn : 2^N ≤ n) :
    (2^i - i) + (2^j - j) + 2 ≤ n := by
  have hi' := Nat.pow_le_pow_right (n := 2) (by decide) hiN
  have hj' := Nat.pow_le_pow_right (n := 2) (by decide) hjN
  change 2^(i+1) ≤ 2^N at hi'
  change 2^(j+1) ≤ 2^N at hj'
  rw [pow_succ] at hi' hj'
  have := offset_add i
  have := offset_add j
  omega

/-- All genuine representations are within the following finite range. -/
theorem offset_window {k n : ℕ} (hk : (2^k - k) ≤ n) : k ≤ Nat.log 2 n + 1 := by
  have hp := offset_pos k
  have h₂ : 2^k ≤ n*2 := by
    have he := offset_add k
    have hall (j : ℕ) : 2*j ≤ 2^j := by
      induction j with
      | zero => decide
      | succ j ih =>
        rw [pow_succ]
        by_cases hz : j = 0
        · subst j; decide
        omega
    have := hall k
    omega
  have hlog := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  by_contra! h
  have hh := Nat.pow_le_pow_right (n := 2) (by decide)
    (show Nat.log 2 n + 1 + 1 ≤ k by omega)
  rw [pow_succ] at hh
  omega

/-- A multiple of a full block, with no error term. -/
theorem multi_totient {B K N : ℕ} (t : ℕ) (hK : B ≤ 2^K)
    (hN : ∀ i ∈ Ico K (K + t * Nat.lcmUpto B), (2^i - i) ≤ N) :
    #((Ico K (K + t * Nat.lcmUpto B)).filter
      (fun i => (Nat.lcmUpto B).Coprime (N-(2^i - i)))) =
      t * (Nat.lcmUpto B).totient := by
  induction t with
  | zero => simp
  | succ t ih =>
    let L := Nat.lcmUpto B
    let J := K + t * L
    rw [Nat.succ_mul, ← add_assoc] at hN ⊢
    have hk : K ≤ J := Nat.le_add_right _ _
    have h1 : ∀ i ∈ Ico K J, (2^i - i) ≤ N := by
      intro i hi
      obtain ⟨hi₁,hi₂⟩ := mem_Ico.mp hi
      exact hN i (mem_Ico.mpr ⟨hi₁,hi₂.trans_le (Nat.le_add_right _ _)⟩)
    have h2 : ∀ i ∈ Ico J (J+L), (2^i - i) ≤ N := by
      intro i hi
      obtain ⟨hi₁,hi₂⟩ := mem_Ico.mp hi
      exact hN i (mem_Ico.mpr ⟨hk.trans hi₁,hi₂⟩)
    have hu : Ico K (J+L) = Ico K J ∪ Ico J (J+L) := by
      ext i
      simp only [mem_Ico,mem_union]
      omega
    have hd : Disjoint (Ico K J) (Ico J (J+L)) := by
      rw [disjoint_left]
      intro i hi hi'
      exact (mem_Ico.mp hi).2.not_ge (mem_Ico.mp hi').1
    have hb := block_totient (hK.trans (Nat.pow_le_pow_right (by decide) hk)) h2
    change #((Ico K (J+L)).filter (fun i => L.Coprime (N-(2^i - i)))) = (t+1) * L.totient
    rw [hu,filter_union,card_union_of_disjoint (hd.mono (filter_subset _ _) (filter_subset _ _))]
    exact (congrArg₂ (· + ·) (ih h1) hb).trans (Nat.succ_mul t L.totient).symm

theorem offset_parity {i : ℕ} (hi : 0 < i) : (2^i - i) % 2 = i % 2 := by
  have hd : 2 ∣ 2^i := dvd_pow_self _ (by omega)
  have := offset_add i
  omega

/-- In the last row of the odd case, the single potential reversed
pair gives an even residual. This is why we may allow r = K+1 there. -/
theorem rect_order {n B K r i j : ℕ} (hB : 2 ≤ B) (hK : 0 < K)
    (hr : r ≤ K+n%2) (hi : i ∈ Icc 1 r) (hj : K ≤ j)
    (hn : (2^i - i) + (2^j - j) + 2 ≤ n)
    (hv : (Nat.lcmUpto B).Coprime (n - (2^i - i) - (2^j - j))) : i ≤ j := by
  obtain ⟨hi₁,hi₂⟩ := mem_Icc.mp hi
  have hp := offset_parity hi₁
  have hq := offset_parity (hK.trans_le hj)
  have hh := (coprime_iff_no_small _ _).mp hv 2 Nat.prime_two hB
  omega

theorem rect_inside {n B K t r i j : ℕ} (hK : 0 < K)
    (hn : (2^r - r) + (2^(K + t * Nat.lcmUpto B - 1) - (K + t * Nat.lcmUpto B - 1)) + 2 ≤ n)
    (hi : i ∈ Icc 1 r) (hj : j ∈ Ico K (K+t*Nat.lcmUpto B)) :
    (2^i - i) + (2^j - j) + 2 ≤ n := by
  obtain ⟨hi₁,hi₂⟩ := mem_Icc.mp hi
  obtain ⟨hj₁,hj₂⟩ := mem_Ico.mp hj
  have := offset_mono hi₁ hi₂
  have := offset_mono (hK.trans_le hj₁) (show j ≤ K+t*Nat.lcmUpto B-1 by omega)
  omega

/-- Count distinct residuals in the two-parameter sieve, without any
loss from possible coincidences of two exponent pairs. -/
theorem rough_values {n B K t r : ℕ} (hB : 2 ≤ B) (hK : 0 < K)
    (hBK : B ≤ 2^K) (hr : r ≤ K+n%2)
    (hn : (2^r - r) + (2^(K + t * Nat.lcmUpto B - 1) - (K + t * Nat.lcmUpto B - 1)) + 2 ≤ n) :
    let L := Nat.lcmUpto B
    let cols := Ico K (K + t * L)
    let vals := fun i => (cols.filter fun j => L.Coprime (n - (2^i - i) - (2^j - j))).image
        (fun j => n - (2^i - i) - (2^j - j))
    Finset.card ((Icc 1 r).biUnion vals) = r * (t * L.totient) := by
  intro L cols vals
  have hpair {i j : ℕ} (hi : i ∈ Icc 1 r)
      (hj : j ∈ cols.filter fun j => L.Coprime (n - (2^i - i) - (2^j - j))) :
      0 < i ∧ i ≤ j ∧ (2^i - i) + (2^j - j) + 2 ≤ n := by
    obtain ⟨hj₀,hc⟩ := mem_filter.mp hj
    have h := rect_inside hK hn hi hj₀
    exact ⟨(mem_Icc.mp hi).1,rect_order hB hK hr hi (mem_Ico.mp hj₀).1 h hc,h⟩
  have hd : (↑(Icc 1 r) : Set ℕ).PairwiseDisjoint vals := by
    intro i hi i' hi' hne
    rw [Function.onFun,disjoint_left]
    intro q hq hq'
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hq
    obtain ⟨j',hj',hh⟩ := mem_image.mp hq'
    obtain ⟨hi1,hij,h₁⟩ := hpair hi hj
    obtain ⟨hi2,hij',h₂⟩ := hpair hi' hj'
    exact hne (pair_unique hi1 hij hi2 hij' (by omega)).1
  rw [card_biUnion hd]
  calc
    _ = ∑ _i ∈ Icc 1 r, t * L.totient := by
      apply sum_congr rfl
      intro i hi
      have hm := multi_totient (N := n-(2^i - i)) t hBK
        (fun j hj => by have := rect_inside hK hn hi hj; omega)
      dsimp only [vals]
      rw [card_image_of_injOn]
      · exact hm
      intro j hj j' hj' he
      change n-(2^i - i)-(2^j - j) = n-(2^i - i)-(2^j' - j') at he
      obtain ⟨h1,h2,h3⟩ := hpair hi hj
      obtain ⟨_,h4,h5⟩ := hpair hi hj'
      exact (pair_unique h1 h2 h1 h4 (by omega)).2
    _ = _ := by rw [sum_const,Nat.card_Icc,smul_eq_mul]; simp

/-- Price of an entire rectangle of ordered pairs: only divisors above B
and at most the square root of their residual need to be charged. -/
theorem rectangle_iff {n B K t r : ℕ} (hB : 2 ≤ B) (hK : 0 < K)
    (hBK : B ≤ 2^K) (hr : r ≤ K+n%2)
    (hn : (2^r - r) + (2^(K + t * Nat.lcmUpto B - 1) - (K + t * Nat.lcmUpto B - 1)) + 2 ≤ n) :
    (let L := Nat.lcmUpto B
     let cols := Ico K (K + t * L)
     let vals := fun i => (cols.filter fun j => L.Coprime (n - (2^i - i) - (2^j - j))).image
        (fun j => n - (2^i - i) - (2^j - j))
     let S := (Icc 1 r).biUnion vals
     Finset.card (S.filter (fun v => ∃ p ∈ v.sqrt.primesLE, B < p ∧ p ∣ v)) <
        r * (t * L.totient)) ↔
      ∃ p i j : ℕ, p.Prime ∧ B < p ∧ i ∈ Icc 1 r ∧
        j ∈ Ico K (K + t * Nat.lcmUpto B) ∧ i ≤ j ∧ n = p + (2^i - i) + (2^j - j) := by
  let L := Nat.lcmUpto B
  let cols := Ico K (K+t*L)
  let vals := fun i => (cols.filter fun j => L.Coprime (n - (2^i - i) - (2^j - j))).image
        (fun j => n - (2^i - i) - (2^j - j))
  let S := (Icc 1 r).biUnion vals
  let covered := fun v : ℕ => ∃ p ∈ v.sqrt.primesLE, B < p ∧ p ∣ v
  have hc : #S = r * (t * L.totient) := rough_values hB hK hBK hr hn
  change #(S.filter covered) < r * (t * L.totient) ↔ _
  rw [← hc]
  constructor
  · intro hlt
    have hss := ssubset_iff_of_subset (filter_subset covered S)
    have hss' : S.filter covered ⊂ S := by
      exact ⟨filter_subset _ _,fun h => hlt.not_ge (card_le_card h)⟩
    obtain ⟨v,hv,hmiss⟩ := hss.mp hss'
    have hnc : ¬ covered v := fun h => hmiss (mem_filter.mpr ⟨hv,h⟩)
    obtain ⟨i,hi,hvi⟩ := mem_biUnion.mp hv
    obtain ⟨j,hj,hvj⟩ := mem_image.mp hvi
    obtain ⟨hj₀,hco⟩ := mem_filter.mp hj
    have hin := rect_inside hK hn hi hj₀
    have ho := rect_order hB hK hr hi (mem_Ico.mp hj₀).1 hin hco
    have hc' : L.Coprime v := by rw [← hvj]; exact hco
    have hv2 : 2 ≤ v := by omega
    have hmin : v.minFac.Prime := Nat.minFac_prime (by omega)
    have hbig : B < v.minFac := by
      by_contra! hb
      exact (coprime_iff_no_small B v).mp hc' _ hmin hb (Nat.minFac_dvd v)
    have hprime : v.Prime := by
      by_contra h
      have hsq := Nat.minFac_sq_le_self (by omega : 0 < v) h
      rw [pow_two] at hsq
      exact hnc ⟨v.minFac,Nat.mem_primesLE.mpr ⟨Nat.le_sqrt.mpr hsq,hmin⟩,
        hbig,Nat.minFac_dvd v⟩
    exact ⟨v,i,j,hprime,hbig.trans_le (Nat.minFac_le (by omega)),hi,hj₀,ho,by omega⟩
  · rintro ⟨p,i,j,hp,hpb,hi,hj,_,he⟩
    have hcp : L.Coprime p := by
      apply (coprime_iff_no_small B p).mpr
      intro q hq hqb hd
      have hh := (Nat.dvd_prime hp).mp hd
      rcases hh with hh|hh
      · exact hq.ne_one hh
      · omega
    have hpS : p ∈ S := by
      refine mem_biUnion.mpr ⟨i,hi,mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,?_⟩,by omega⟩⟩
      rwa [show n - (2^i - i) - (2^j - j) = p by omega]
    refine card_lt_card ((ssubset_iff_of_subset (filter_subset covered S)).mpr ⟨p,hpS,?_⟩)
    intro hh
    obtain ⟨q,hq,_,hd⟩ := (mem_filter.mp hh).2
    exact (Nat.prime_def_le_sqrt.mp hp).2 q (Nat.prime_of_mem_primesLE hq).two_le
      (Nat.mem_primesLE.mp hq).1 hd

/-- The sieve criterion is also necessary. A two-column block can
contain any given representation with odd prime. In an even input
the exponents are different; in an odd one the extra row is allowed. -/
theorem window_iff (n : ℕ)
    (htwo : ∀ i j : ℕ, 0 < i → i ≤ j → n ≠ 2 + (2^i - i) + (2^j - j)) :
    (∃ B K t r : ℕ, 2 ≤ B ∧ 0 < K ∧ B ≤ 2^K ∧ 0 < t ∧ 0 < r ∧ r ≤ K+n%2 ∧
      (2^r - r) + (2^(K+t*Nat.lcmUpto B-1) - (K+t*Nat.lcmUpto B-1)) + 2 ≤ n ∧
      (let L := Nat.lcmUpto B
       let cols := Ico K (K + t * L)
       let vals := fun i => (cols.filter fun j => L.Coprime (n - (2^i - i) - (2^j - j))).image
          (fun j => n - (2^i - i) - (2^j - j))
       let S := (Icc 1 r).biUnion vals
       Finset.card (S.filter (fun v => ∃ p ∈ v.sqrt.primesLE, B < p ∧ p ∣ v)) <
          r * (t * L.totient))) ↔
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ k ≤ m ∧ n = p + (2^k - k) + (2^m - m) := by
  constructor
  · rintro ⟨B,K,t,r,hB,hK,hBK,_,_,hr,hn,hit⟩
    obtain ⟨p,i,j,hp,_,hi,_,ho,he⟩ := (rectangle_iff hB hK hBK hr hn).mp hit
    exact ⟨p,i,j,hp,(mem_Icc.mp hi).1,ho,he⟩
  · rintro ⟨p,i,j,hp,hi,hij,he⟩
    have hp2 : p ≠ 2 := fun h => htwo i j hi hij (by omega)
    have hpbig : 2 < p := by have := hp.two_le; omega
    have ho : p % 2 = 1 := (Nat.odd_iff.mp (hp.odd_of_ne_two hp2))
    let K := max 1 (j-1)
    have hK : 0 < K := by unfold K; omega
    have hBK : 2 ≤ 2^K := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hK
    have hr : i ≤ K + n%2 := by
      by_cases hij' : i = j
      · subst j; unfold K; omega
      unfold K; omega
    have hL : Nat.lcmUpto 2 = 2 := by decide
    have hin : (2^i - i) + (2^(K + 1*Nat.lcmUpto 2 - 1) - (K + 1*Nat.lcmUpto 2 - 1)) + 2 ≤ n := by
      rw [hL,one_mul]
      by_cases hj : j = 1
      · have hc : K = 1 := by unfold K; omega
        rw [hc]
        rw [hj] at he
        norm_num at he ⊢
        omega
      · rw [show K+2-1 = j by unfold K; omega]
        omega
    refine ⟨2,K,1,i,le_rfl,hK,hBK,by decide,hi,hr,hin,?_⟩
    apply (rectangle_iff le_rfl hK hBK hr hin).mpr
    refine ⟨p,i,j,hp,hpbig,mem_Icc.mpr ⟨hi,le_rfl⟩,?_,hij,he⟩
    rw [hL,one_mul,mem_Ico]
    unfold K
    omega

/-- No fixed collection of prime divisibility tests can cover all the
candidates, even for a single sufficiently large input. In fact there is
a quadratic lower bound in the number of complete exponent blocks. -/
theorem many_rough {B t n : ℕ} (hB : 2 ≤ B) (ht : 0 < t)
    (hn : 2^(2 * (t * Nat.lcmUpto B)) ≤ n) :
    ∃ S : Finset ℕ, #S = (t * Nat.lcmUpto B) * (t * (Nat.lcmUpto B).totient) ∧
      ∀ v ∈ S, 2 ≤ v ∧ (∀ p : ℕ, p.Prime → p ≤ B → ¬ p ∣ v) ∧
        ∃ i j : ℕ, 0 < i ∧ i ≤ j ∧ n = v + (2^i - i) + (2^j - j) := by
  let L := Nat.lcmUpto B
  let K := t * L
  let cols := Ico K (K + t * L)
  let vals := fun i => (cols.filter fun j => L.Coprime (n - (2^i - i) - (2^j - j))).image
      (fun j => n - (2^i - i) - (2^j - j))
  have hl : B ≤ L := Nat.le_of_dvd (Nat.lcmUpto_pos B) (small_dvd (by omega) le_rfl)
  have h₁ : B ≤ K := hl.trans (Nat.le_mul_of_pos_left L ht)
  have hK : 0 < K := by omega
  have hBK : B ≤ 2^K := h₁.trans Nat.lt_two_pow_self.le
  have hr : K ≤ K+n%2 := by omega
  have hN : 2^(2*K) ≤ n := hn
  have he : K+t*L = 2*K := by unfold K; omega
  have hin : (2^K - K) + (2^(K+t*Nat.lcmUpto B-1) - (K+t*Nat.lcmUpto B-1)) + 2 ≤ n :=
    offset_inside hK (by change 0 < K + t*L-1; omega)
      (by omega) (by change K+t*L-1 < 2*K; omega) hN
  refine ⟨(Icc 1 K).biUnion vals,rough_values hB hK hBK hr hin,?_⟩
  intro v hv
  obtain ⟨i,hi,hvi⟩ := mem_biUnion.mp hv
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hvi
  obtain ⟨hj₀,hco⟩ := mem_filter.mp hj
  have h₀ := rect_inside hK hin hi hj₀
  exact ⟨by omega, (coprime_iff_no_small B _).mp hco, i,j,(mem_Icc.mp hi).1,
    (mem_Icc.mp hi).2.trans (mem_Ico.mp hj₀).1, by omega⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a232398.main := by
  intro h₁ h₂ n hn
  by_cases h : ∀ i j : ℕ, 0 < i → i ≤ j → n ≠ 2 + (2^i-i) + (2^j-j)
  · apply (window_iff n h).mp
    rcases Nat.mod_two_eq_zero_or_one n with he|ho
    · rw [he]
      exact h₁ n hn he h
    · rw [ho]
      exact h₂ n hn ho h
  · push Not at h
    obtain ⟨i,j,hi,hij,he⟩ := h
    exact ⟨2,i,j,Nat.prime_two,hi,hij,he⟩

end OMA.R_oeis_a232398_R2
