import OMAStatements.S_mo_265687_c3

/-!
Proof of `OMA.S_mo_265687_c3.main` for https://mathoverflow.net/questions/265687.

Part 1 proves the explicit tilt of `L = K(ζ_p)` over `K = completion of ℚ_p(p^{1/p^∞})`
(the case formulated in `mo-265687-c2`), constructing `π^(p-1) = -p` via Hensel's lemma and
an exact compatible `p`-power root tower `b ∈ PreTilt B p` with `b^(p-1) = -t`.

Part 2 proves the explicit tilt of `L = K(p^{1/p})` over `K = completion of ℚ_p(ζ_{p^∞})`:
- For `p = 2`, `ζ_8 - ζ_8^3` is a square root of `2` in `K`, so `L = K` and `[L♭ : K♭] = 1`.
- For odd primes `p`, using the second ghost identity `x₀(T)^(p^2) + p x₁(T)^p + p^2 x₂(T) = w₂(T)`
  evaluated at `π₃ = ζ_{p^3} - 1`, we construct an explicit sequence `zₙ ∈ L`, clear denominators
  by `π_{n+3}^{p^2}`, and lift modulo `π₃` to modulo `p` by `p^3`-th powers to build
  `b ∈ PreTilt B p` giving the Artin-Schreier generator `α = b / u^(p^2)`.
  A finite telescoping-sum argument in `(ZMod p)[U] / (U^{d_N})` proves that the Artin-Schreier
  polynomial has no root in `K♭`, simultaneously proving `p^{1/p} ∉ K`, `[L : K] = [L♭ : K♭] = p`,
  irreducibility over `K♭`, and `K♭(α) = L♭`.
-/

namespace OMA.P_mo_265687_c3

open Polynomial OMA.S_mo_265687_c3

section Basics

private lemma norm_algebraMap_eq {K L : Type} [NormedField K] [NormedField L] [NormedAlgebra K L]
    (x : K) : ‖algebraMap K L x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  · have h1 : ∀ y : K, ‖algebraMap K L y‖ ≤ ‖y‖ := fun y => by
      simpa [Algebra.smul_def] using norm_smul_le y (1 : L)
    have hle := h1 x
    have hinv := h1 x⁻¹
    rw [map_inv₀, norm_inv, norm_inv] at hinv
    have hpos : 0 < ‖algebraMap K L x‖ := norm_pos_iff.mpr ((_root_.map_ne_zero _).mpr hx)
    have hge : ‖x‖ ≤ ‖algebraMap K L x‖ := by
      rw [← inv_le_inv₀ hpos (norm_pos_iff.mpr hx)]
      exact hinv
    exact le_antisymm hle hge

private lemma norm_natCast_p {p : ℕ} [Fact p.Prime]
    {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] :
    ‖(p : K)‖ = (p : ℝ)⁻¹ := by
  have h : (p : K) = algebraMap ℚ_[p] K (p : ℚ_[p]) := by simp
  rw [h, norm_algebraMap_eq, Padic.norm_p]

private lemma norm_add_le_max_of_integers {L B : Type} [NormedField L] [CommRing B] [Algebra B L]
    (hInt : ∀ x : L, x ∈ Set.range (algebraMap B L) ↔ ‖x‖ ≤ 1) (x y : L) :
    ‖x + y‖ ≤ max ‖x‖ ‖y‖ := by
  by_cases hle : ‖x‖ ≤ ‖y‖
  · rw [max_eq_right hle]
    by_cases hy : y = 0
    · simp [hy] at hle ⊢; exact hle
    · have hdiv : ‖x / y‖ ≤ 1 := by
        rw [norm_div]
        exact (div_le_one (norm_pos_iff.mpr hy)).mpr hle
      obtain ⟨a, ha⟩ := (hInt (x / y)).mpr hdiv
      have h1 : x / y + 1 ∈ Set.range (algebraMap B L) := ⟨a + 1, by simp [ha]⟩
      have h1le : ‖x / y + 1‖ ≤ 1 := (hInt _).mp h1
      have hxy : x + y = (x / y + 1) * y := by field_simp [hy]
      rw [hxy, norm_mul]
      calc ‖x / y + 1‖ * ‖y‖ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right h1le (norm_nonneg _)
        _ = ‖y‖ := one_mul _
  · push Not at hle
    rw [max_eq_left hle.le, add_comm]
    have hx : x ≠ 0 := by intro hx0; rw [hx0, norm_zero] at hle; linarith [norm_nonneg y]
    have hdiv : ‖y / x‖ ≤ 1 := by
      rw [norm_div]
      exact (div_le_one (norm_pos_iff.mpr hx)).mpr hle.le
    obtain ⟨a, ha⟩ := (hInt (y / x)).mpr hdiv
    have h1 : y / x + 1 ∈ Set.range (algebraMap B L) := ⟨a + 1, by simp [ha]⟩
    have h1le : ‖y / x + 1‖ ≤ 1 := (hInt _).mp h1
    have hxy : y + x = (y / x + 1) * x := by field_simp [hx]
    rw [hxy, norm_mul]
    calc ‖y / x + 1‖ * ‖x‖ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right h1le (norm_nonneg _)
      _ = ‖x‖ := one_mul _

private lemma norm_sub_le_max_of_integers {L B : Type} [NormedField L] [CommRing B] [Algebra B L]
    (hInt : ∀ x : L, x ∈ Set.range (algebraMap B L) ↔ ‖x‖ ≤ 1) (x y : L) :
    ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg]
  simpa [norm_neg] using norm_add_le_max_of_integers hInt x (-y)

private lemma norm_sum_le_of_integers {L B : Type} [NormedField L] [CommRing B] [Algebra B L]
    (hInt : ∀ x : L, x ∈ Set.range (algebraMap B L) ↔ ‖x‖ ≤ 1)
    {ι : Type*} (s : Finset ι) (f : ι → L) {C : ℝ} (hC : 0 ≤ C)
    (hle : ∀ i ∈ s, ‖f i‖ ≤ C) : ‖∑ i ∈ s, f i‖ ≤ C := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hC
  | insert a t hat ih =>
    rw [Finset.sum_insert hat]
    refine le_trans (norm_add_le_max_of_integers hInt _ _) (max_le ?_ ?_)
    · exact hle a (Finset.mem_insert_self a t)
    · exact ih (fun i hi => hle i (Finset.mem_insert_of_mem hi))

private lemma norm_add_eq_max_of_ne {L B : Type} [NormedField L] [CommRing B] [Algebra B L]
    (hInt : ∀ x : L, x ∈ Set.range (algebraMap B L) ↔ ‖x‖ ≤ 1)
    {x y : L} (hne : ‖x‖ ≠ ‖y‖) : ‖x + y‖ = max ‖x‖ ‖y‖ := by
  have htri := norm_add_le_max_of_integers hInt
  rcases lt_or_gt_of_ne hne with h | h
  · rw [max_eq_right h.le]
    apply le_antisymm (by simpa [max_eq_right h.le] using htri x y)
    have h1 := htri (x + y) (-x)
    simp only [add_neg_cancel_comm, norm_neg] at h1
    rcases le_max_iff.mp h1 with h2 | h2
    · exact h2
    · linarith
  · rw [max_eq_left h.le]
    apply le_antisymm (by simpa [max_eq_left h.le] using htri x y)
    have h1 := htri (x + y) (-y)
    simp only [add_neg_cancel_right, norm_neg] at h1
    rcases le_max_iff.mp h1 with h2 | h2
    · exact h2
    · linarith

private lemma norm_sum_eq_max_of_pairwise_ne {L B : Type} [NormedField L] [CommRing B] [Algebra B L]
    (hInt : ∀ x : L, x ∈ Set.range (algebraMap B L) ↔ ‖x‖ ≤ 1)
    {ι : Type*} (s : Finset ι) (f : ι → L)
    (hpair : ∀ i ∈ s, ∀ j ∈ s, f i ≠ 0 → f j ≠ 0 → ‖f i‖ = ‖f j‖ → i = j)
    (hne : ∃ i ∈ s, f i ≠ 0) :
    ∃ i ∈ s, f i ≠ 0 ∧ ‖∑ j ∈ s, f j‖ = ‖f i‖ ∧ ∀ j ∈ s, ‖f j‖ ≤ ‖f i‖ := by
  classical
  have hfin : (s.filter (fun i => f i ≠ 0)).Nonempty := by
    obtain ⟨i, hi, hfi⟩ := hne
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, hfi⟩⟩
  obtain ⟨i₀, hi₀f, hi₀max⟩ := Finset.exists_max_image _ (fun i => ‖f i‖) hfin
  have hi₀ : i₀ ∈ s := (Finset.mem_filter.mp hi₀f).1
  have hfi₀ : f i₀ ≠ 0 := (Finset.mem_filter.mp hi₀f).2
  have hle_all : ∀ j ∈ s, ‖f j‖ ≤ ‖f i₀‖ := by
    intro j hj
    by_cases hfj : f j = 0
    · rw [hfj, norm_zero]; exact norm_nonneg _
    · exact hi₀max j (Finset.mem_filter.mpr ⟨hj, hfj⟩)
  have hlt_other : ∀ j ∈ s.erase i₀, ‖f j‖ < ‖f i₀‖ := by
    intro j hj
    have hjs : j ∈ s := Finset.mem_of_mem_erase hj
    have hne_i : j ≠ i₀ := Finset.ne_of_mem_erase hj
    by_cases hfj : f j = 0
    · rw [hfj, norm_zero]; exact norm_pos_iff.mpr hfi₀
    · apply lt_of_le_of_ne (hle_all j hjs)
      intro heq
      exact hne_i (hpair j hjs i₀ hi₀ hfj hfi₀ heq)
  have hsum_erase : ‖∑ j ∈ s.erase i₀, f j‖ < ‖f i₀‖ := by
    have hgen : ∀ t : Finset ι, (∀ j ∈ t, ‖f j‖ < ‖f i₀‖) → ‖∑ j ∈ t, f j‖ < ‖f i₀‖ := by
      intro t ht
      induction t using Finset.induction with
      | empty => simp [norm_pos_iff.mpr hfi₀]
      | insert a u hau ih =>
        rw [Finset.sum_insert hau]
        have ha : ‖f a‖ < ‖f i₀‖ := ht a (Finset.mem_insert_self a u)
        have hu : ‖∑ j ∈ u, f j‖ < ‖f i₀‖ := ih (fun j hj => ht j (Finset.mem_insert_of_mem hj))
        exact lt_of_le_of_lt (norm_add_le_max_of_integers hInt _ _) (max_lt ha hu)
    exact hgen (s.erase i₀) hlt_other
  refine ⟨i₀, hi₀, hfi₀, ?_, hle_all⟩
  rw [← Finset.add_sum_erase s f hi₀]
  rw [norm_add_eq_max_of_ne hInt (ne_of_gt hsum_erase), max_eq_left hsum_erase.le]

private lemma dvd_iff_norm_le {K A : Type} [NormedField K] [CommRing A] [IsDomain A]
    [Algebra A K] [IsFractionRing A K]
    (hInt : ∀ x : K, x ∈ Set.range (algebraMap A K) ↔ ‖x‖ ≤ 1)
    (x y : A) : x ∣ y ↔ ‖algebraMap A K y‖ ≤ ‖algebraMap A K x‖ := by
  have hinj := IsFractionRing.injective A K
  constructor
  · rintro ⟨c, rfl⟩
    rw [map_mul, norm_mul]
    have hc : ‖algebraMap A K c‖ ≤ 1 := (hInt _).mp ⟨c, rfl⟩
    calc ‖algebraMap A K x‖ * ‖algebraMap A K c‖
        ≤ ‖algebraMap A K x‖ * 1 := mul_le_mul_of_nonneg_left hc (norm_nonneg _)
      _ = ‖algebraMap A K x‖ := mul_one _
  · intro hle
    by_cases hx : x = 0
    · rw [hx, map_zero, norm_zero] at hle
      have hy : y = 0 := hinj (by rw [map_zero, ← norm_eq_zero]; exact le_antisymm hle (norm_nonneg _))
      rw [hx, hy]
    · have hxK : algebraMap A K x ≠ 0 := fun h => hx (hinj (by rw [h, map_zero]))
      have hdiv : ‖algebraMap A K y / algebraMap A K x‖ ≤ 1 := by
        rw [norm_div]
        exact (div_le_one (norm_pos_iff.mpr hxK)).mpr hle
      obtain ⟨c, hc⟩ := (hInt _).mpr hdiv
      refine ⟨c, hinj ?_⟩
      rw [map_mul, hc]
      field_simp [hxK]

private lemma isAdicComplete_of_complete {p : ℕ} [Fact p.Prime]
    {K A : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    [CommRing A] [IsDomain A] [Algebra A K] [IsFractionRing A K]
    (hInt : ∀ x : K, x ∈ Set.range (algebraMap A K) ↔ ‖x‖ ≤ 1) :
    IsAdicComplete (Ideal.span {(p : A)}) A := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have ha : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have hlim : Filter.Tendsto (fun n : ℕ => ((p : ℝ)⁻¹) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ha
  have hmem : ∀ (n : ℕ) (x : A), x ∈ (Ideal.span {(p : A)}) ^ n ↔ ‖algebraMap A K x‖ ≤ ((p : ℝ)⁻¹) ^ n := by
    intro n x
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, dvd_iff_norm_le hInt, map_pow,
      map_natCast, norm_pow, norm_natCast_p]
  have hinj := IsFractionRing.injective A K
  refine { haus' := fun x hx => ?_, prec' := fun f hf => ?_ }
  · apply hinj
    rw [map_zero, ← norm_eq_zero]
    apply le_antisymm ?_ (norm_nonneg _)
    apply le_of_tendsto_of_tendsto' tendsto_const_nhds hlim
    intro n
    have h := hx n
    rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top, hmem] at h
    exact h
  · let g (n : ℕ) : K := algebraMap A K (f n)
    have hg (m n : ℕ) (hmn : m ≤ n) : dist (g m) (g n) ≤ ((p : ℝ)⁻¹) ^ m := by
      have h := hf hmn
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, hmem] at h
      simpa [g, dist_eq_norm, map_sub] using h
    have hc : CauchySeq g := by
      rw [Metric.cauchySeq_iff]
      intro δ hδ
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds hδ))
      refine ⟨N, fun m hm n hn => ?_⟩
      rcases le_total m n with h | h
      · exact (hg m n h).trans_lt (hN m hm)
      · rw [dist_comm]; exact (hg n m h).trans_lt (hN n hn)
    obtain ⟨L₀, hL₀⟩ := cauchySeq_tendsto_of_complete hc
    have hLnorm : ‖L₀‖ ≤ 1 := by
      apply le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hL₀)
      filter_upwards with n
      exact (hInt _).mp ⟨f n, rfl⟩
    obtain ⟨b, hb⟩ := (hInt L₀).mpr hLnorm
    refine ⟨b, fun n => ?_⟩
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, hmem]
    rw [map_sub, hb]
    have he : dist (g n) L₀ ≤ ((p : ℝ)⁻¹) ^ n := by
      apply le_of_tendsto ((continuous_const.dist continuous_id).continuousAt.tendsto.comp hL₀)
      exact Filter.eventually_atTop.mpr ⟨n, fun m hm => hg n m hm⟩
    rw [dist_eq_norm] at he
    exact he

private lemma preTilt_untilt_zero {p : ℕ} [Fact p.Prime]
    {A : Type} [CommRing A] [Fact (¬ IsUnit (p : A))]
    [IsAdicComplete (Ideal.span {(p : A)}) A] :
    PreTilt.untilt (0 : PreTilt A p) = 0 := by
  let Q := Perfection.quotientMulEquiv p (Ideal.span {(p : A)})
  let z : Perfection A p := ⟨fun _ => 0, fun _ => zero_pow (Fact.out : p.Prime).ne_zero⟩
  have hQz : Q z = (0 : Perfection (ModP A p) p) := by
    apply Perfection.ext
    intro n
    change Ideal.Quotient.mk (Ideal.span {(p : A)}) 0 = 0
    exact map_zero _
  have hsymm : Q.symm (0 : Perfection (ModP A p) p) = z := by
    rw [← hQz, MulEquiv.symm_apply_apply]
  have h0 := Perfection.coeff_zero_symm_quotientMulEquiv (I := Ideal.span {(p : A)})
    (0 : Perfection (ModP A p) p)
  rw [hsymm] at h0
  exact h0.symm

private lemma preTilt_untilt_eq_zero_iff {p : ℕ} [Fact p.Prime]
    {A : Type} [CommRing A] [IsDomain A] [Fact (¬ IsUnit (p : A))]
    [IsAdicComplete (Ideal.span {(p : A)}) A] (x : PreTilt A p) :
    PreTilt.untilt x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    let Q := Perfection.quotientMulEquiv p (Ideal.span {(p : A)})
    let x' : Perfection (ModP A p) p := x
    let z : Perfection A p := ⟨fun _ => 0, fun _ => zero_pow (Fact.out : p.Prime).ne_zero⟩
    have hQz : Q z = (0 : Perfection (ModP A p) p) := by
      apply Perfection.ext; intro n
      change Ideal.Quotient.mk (Ideal.span {(p : A)}) 0 = 0; exact map_zero _
    change x' = (0 : Perfection (ModP A p) p)
    apply Q.symm.injective
    rw [← hQz, MulEquiv.symm_apply_apply]
    apply Perfection.extMonoid
    intro n
    have hpow : ∀ k : ℕ, (Q.symm x').1 k ^ p ^ k = (Q.symm x').1 0 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', pow_mul, (Q.symm x').2 k, ih]
    have h0 : (Q.symm x').1 0 = 0 := by
      change Perfection.coeffMonoidHom A p 0 (Q.symm x') = 0
      rw [Perfection.coeff_zero_symm_quotientMulEquiv]
      exact hx
    have hpn : (Q.symm x').1 n ^ p ^ n = 0 := by rw [hpow n, h0]
    exact eq_zero_of_pow_eq_zero hpn
  · rintro rfl; exact preTilt_untilt_zero

private lemma preTilt_isDomain {p : ℕ} [Fact p.Prime]
    {A : Type} [CommRing A] [IsDomain A] [Fact (¬ IsUnit (p : A))]
    [IsAdicComplete (Ideal.span {(p : A)}) A] :
    IsDomain (PreTilt A p) := by
  haveI : Nontrivial (PreTilt A p) :=
    CharP.nontrivial_of_char_ne_one (Fact.out : p.Prime).ne_one
  have hnz : NoZeroDivisors (PreTilt A p) :=
    ⟨fun {a b} hab => by
      have h0 : PreTilt.untilt (a * b) = 0 := by rw [hab, preTilt_untilt_zero]
      rw [map_mul] at h0
      rcases mul_eq_zero.mp h0 with ha | hb
      · exact Or.inl ((preTilt_untilt_eq_zero_iff a).mp ha)
      · exact Or.inr ((preTilt_untilt_eq_zero_iff b).mp hb)⟩
  exact NoZeroDivisors.to_isDomain _

private lemma preTilt_dvd_of_norm_le {p : ℕ} [Fact p.Prime]
    {K A : Type} [NormedField K] [CommRing A] [IsDomain A]
    [Algebra A K] [IsFractionRing A K]
    [Fact (¬ IsUnit (p : A))] [IsAdicComplete (Ideal.span {(p : A)}) A]
    (hInt : ∀ x : K, x ∈ Set.range (algebraMap A K) ↔ ‖x‖ ≤ 1)
    {x y : PreTilt A p} (hxy : ‖algebraMap A K y.untilt‖ ≤ ‖algebraMap A K x.untilt‖)
    (hx : x ≠ 0) : x ∣ y := by
  let Q := Perfection.quotientMulEquiv p (Ideal.span {(p : A)})
  let x' : Perfection (ModP A p) p := x
  let y' : Perfection (ModP A p) p := y
  let a := Q.symm x'
  let b := Q.symm y'
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hpow (z : Perfection A p) (n : ℕ) : z.1 n ^ p ^ n = z.1 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', pow_mul, z.2 n, ih]
  have ha0 : a.1 0 ≠ 0 := by
    change Perfection.coeffMonoidHom A p 0 (Q.symm x') ≠ 0
    rw [Perfection.coeff_zero_symm_quotientMulEquiv]
    exact mt (preTilt_untilt_eq_zero_iff x).mp hx
  have han (n : ℕ) : a.1 n ≠ 0 := by
    intro h
    apply ha0
    rw [← hpow a n, h, zero_pow (pow_ne_zero _ hp)]
  have hle (n : ℕ) : ‖algebraMap A K (b.1 n)‖ ≤ ‖algebraMap A K (a.1 n)‖ := by
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (pow_ne_zero n hp)).mp
    rw [← norm_pow, ← norm_pow, ← map_pow, ← map_pow, hpow, hpow]
    have hbx : b.1 0 = y.untilt :=
      Perfection.coeff_zero_symm_quotientMulEquiv (I := Ideal.span {(p : A)}) y'
    have hax : a.1 0 = x.untilt :=
      Perfection.coeff_zero_symm_quotientMulEquiv (I := Ideal.span {(p : A)}) x'
    rw [hbx, hax]
    exact hxy
  have hdiv (n : ℕ) : ∃ c : A, b.1 n = a.1 n * c := (dvd_iff_norm_le hInt _ _).mpr (hle n)
  choose c hc using hdiv
  let d : Perfection A p := ⟨c, fun n => by
    apply mul_left_cancel₀ (han n)
    have e := b.2 n
    rw [hc (n + 1), mul_pow, a.2 n, hc n] at e
    exact e⟩
  refine ⟨Q d, ?_⟩
  apply Q.symm.injective
  change Q.symm y' = Q.symm (x' * Q d)
  rw [map_mul, MulEquiv.symm_apply_apply]
  apply Perfection.extMonoid
  intro n
  exact hc n

private lemma reduceTower_untilt {p : ℕ} [Fact p.Prime]
    {A : Type} [CommRing A] [Fact (¬ IsUnit (p : A))]
    [IsAdicComplete (Ideal.span {(p : A)}) A]
    (r : ℕ → A) (hr : ∀ n, r (n + 1) ^ p = r n) :
    (reduceTower p r hr).untilt = r 0 := by
  let Q := Perfection.quotientMulEquiv p (Ideal.span {(p : A)})
  let t : Perfection A p := ⟨r, hr⟩
  have hQt : Q t = reduceTower p r hr := by
    apply Perfection.ext; intro n; rfl
  have h0 := Perfection.coeff_zero_symm_quotientMulEquiv (I := Ideal.span {(p : A)}) (Q t)
  rw [MulEquiv.symm_apply_apply] at h0
  rw [← hQt]
  exact h0.symm

end Basics

section WittAndPolys

private noncomputable def wittXi (p : ℕ) [Fact p.Prime] : WittVector p (Polynomial ℤ) :=
  ∑ k ∈ Finset.range p, WittVector.teichmuller p ((1 + X : Polynomial ℤ) ^ k)

private noncomputable def wittX0 (p : ℕ) [Fact p.Prime] : Polynomial ℤ := (wittXi p).coeff 0
private noncomputable def wittX1 (p : ℕ) [Fact p.Prime] : Polynomial ℤ := (wittXi p).coeff 1

private lemma wittX2_def_eq (p : ℕ) [Fact p.Prime] : wittX2 p = (wittXi p).coeff 2 := rfl

private lemma ghostComponent_wittXi (p : ℕ) [Fact p.Prime] (m : ℕ) :
    WittVector.ghostComponent m (wittXi p) =
      ∑ k ∈ Finset.range p, (1 + X : Polynomial ℤ) ^ (k * p ^ m) := by
  simp only [wittXi, map_sum, WittVector.ghostComponent_teichmuller]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← pow_mul]

private lemma wittX0_eq (p : ℕ) [Fact p.Prime] :
    wittX0 p = ∑ k ∈ Finset.range p, (1 + X : Polynomial ℤ) ^ k := by
  have h := ghostComponent_wittXi p 0
  rw [WittVector.ghostComponent_apply, wittPolynomial_zero, MvPolynomial.aeval_X] at h
  simpa [wittX0] using h

private lemma wittX1_eq (p : ℕ) [Fact p.Prime] :
    wittX0 p ^ p + (p : Polynomial ℤ) * wittX1 p =
      ∑ k ∈ Finset.range p, (1 + X : Polynomial ℤ) ^ (k * p) := by
  have h := ghostComponent_wittXi p 1
  rw [WittVector.ghostComponent_apply, wittPolynomial_one] at h
  simp only [map_add, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    eq_intCast, Int.cast_natCast] at h
  rw [add_comm] at h
  simpa [wittX0, wittX1] using h

private lemma wittX2_eq (p : ℕ) [Fact p.Prime] :
    wittX0 p ^ (p ^ 2) + (p : Polynomial ℤ) * wittX1 p ^ p +
      (p : Polynomial ℤ) ^ 2 * wittX2 p =
      ∑ k ∈ Finset.range p, (1 + X : Polynomial ℤ) ^ (k * p ^ 2) := by
  have h := ghostComponent_wittXi p 2
  rw [WittVector.ghostComponent_apply, wittPolynomial] at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    map_add, MvPolynomial.aeval_monomial, Finsupp.prod_single_index, pow_zero, pow_one,
    Nat.sub_zero, Nat.sub_self, show 2 - 1 = 1 from rfl, map_one, one_mul,
    eq_intCast, Int.cast_natCast, Int.cast_pow] at h
  simpa [wittX0, wittX1, wittX2_def_eq] using h

private lemma wittX0_eval_zero (p : ℕ) [Fact p.Prime] : (wittX0 p).eval 0 = p := by
  rw [wittX0_eq]; simp [eval_finsetSum]

private lemma wittX1_eval_zero (p : ℕ) [Fact p.Prime] :
    (wittX1 p).eval 0 = 1 - (p : ℤ) ^ (p - 1) := by
  have h := congr_arg (eval 0) (wittX1_eq p)
  simp only [eval_add, eval_mul, eval_pow, eval_natCast, eval_finsetSum, eval_one, eval_X,
    add_zero, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    wittX0_eval_zero] at h
  have hp : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  have hpow : (p : ℤ) ^ p = (p : ℤ) * (p : ℤ) ^ (p - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hp1, pow_succ']
    rw [Nat.sub_add_cancel hp1]
  apply mul_left_cancel₀ hp
  linarith

private lemma wittX2_eval_zero_dvd (p : ℕ) [Fact p.Prime] :
    (p : ℤ) ∣ (wittX2 p).eval 0 := by
  have h := congr_arg (eval 0) (wittX2_eq p)
  simp only [eval_add, eval_mul, eval_pow, eval_natCast, eval_finsetSum, eval_one, eval_X,
    add_zero, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    wittX0_eval_zero, wittX1_eval_zero] at h
  have hp_prime : p.Prime := Fact.out
  have hp : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
  have hp2 : 2 ≤ p := hp_prime.two_le
  have h1 : (p : ℤ) ^ 3 ∣ (p : ℤ) ^ (p ^ 2) := pow_dvd_pow _ (by nlinarith)
  have h2 : (p : ℤ) ^ 2 ∣ (1 - (p : ℤ) ^ (p - 1)) ^ p - 1 := by
    have hbin : (1 - (p : ℤ) ^ (p - 1)) ^ p =
        ∑ k ∈ Finset.range (p + 1), (-(p : ℤ) ^ (p - 1)) ^ k * 1 ^ (p - k) * (p.choose k : ℤ) := by
      rw [sub_eq_add_neg, add_comm, add_pow]
    rw [hbin, Finset.sum_range_succ']
    simp only [pow_zero, one_pow, Nat.choose_zero_right, Nat.cast_one, mul_one, add_sub_cancel_right]
    apply Finset.dvd_sum
    intro k _
    by_cases hk : k = 0
    · subst hk
      simp only [zero_add, pow_one, Nat.choose_one_right]
      have hpeq : (p : ℤ) ^ 2 ∣ (p : ℤ) ^ (p - 1) * (p : ℤ) := by
        rw [← pow_succ, Nat.sub_add_cancel hp_prime.one_le]
        exact pow_dvd_pow _ hp2
      rw [neg_mul]
      exact dvd_neg.mpr hpeq
    · have hdiv : (p : ℤ) ^ 2 ∣ (-(p : ℤ) ^ (p - 1)) ^ (k + 1) := by
        rw [neg_pow, ← pow_mul]
        apply dvd_mul_of_dvd_right
        apply pow_dvd_pow
        have hpm1 : 1 ≤ p - 1 := by omega
        have hk2 : 2 ≤ k + 1 := by omega
        exact le_trans hk2 (Nat.le_mul_of_pos_left (k + 1) hpm1)
      exact dvd_mul_of_dvd_left hdiv _
  have h3 : (p : ℤ) ^ 3 ∣ (p : ℤ) ^ 2 * (wittX2 p).eval 0 := by
    have heq : (p : ℤ) ^ 2 * (wittX2 p).eval 0 =
        -((p : ℤ) ^ (p ^ 2)) - (p : ℤ) * ((1 - (p : ℤ) ^ (p - 1)) ^ p - 1) := by linarith
    rw [heq]
    apply dvd_sub (dvd_neg.mpr h1)
    obtain ⟨c, hc⟩ := h2
    refine ⟨c, ?_⟩
    rw [hc]; ring
  obtain ⟨c, hc⟩ := h3
  refine ⟨c, ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 hp)
  linarith [hc]

private lemma wittX0_mod_p (p : ℕ) [Fact p.Prime] :
    ∃ S : Polynomial ℤ, wittX0 p = X ^ (p - 1) + (p : Polynomial ℤ) * S := by
  have hp_prime : p.Prime := Fact.out
  have hX : X * wittX0 p = (1 + X : Polynomial ℤ) ^ p - 1 := by
    rw [wittX0_eq]
    have hgeom := geom_sum_mul (1 + X : Polynomial ℤ) p
    have h1 : (1 + X : Polynomial ℤ) - 1 = X := by ring
    rw [h1, mul_comm] at hgeom
    exact hgeom
  have hbin : (1 + X : Polynomial ℤ) ^ p - 1 =
      ∑ k ∈ Finset.Ico 1 (p + 1), (p.choose k : Polynomial ℤ) * X ^ k := by
    rw [add_comm (1 : Polynomial ℤ) X, add_pow, ← Nat.Ico_zero_eq_range,
      Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos p)]
    simp only [pow_zero, one_pow, Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul,
      add_sub_cancel_left]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hIco : ∑ k ∈ Finset.Ico 1 (p + 1), (p.choose k : Polynomial ℤ) * X ^ k =
      X * (X ^ (p - 1) + ∑ k ∈ Finset.Ico 1 p, (p.choose k : Polynomial ℤ) * X ^ (k - 1)) := by
    rw [Finset.sum_Ico_succ_top hp_prime.one_le, Nat.choose_self, Nat.cast_one, one_mul,
      mul_add, ← pow_succ', Nat.sub_add_cancel hp_prime.one_le, add_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel hk1]
  have hw0 : wittX0 p = X ^ (p - 1) + ∑ k ∈ Finset.Ico 1 p, (p.choose k : Polynomial ℤ) * X ^ (k - 1) := by
    apply mul_left_cancel₀ (X_ne_zero (R := ℤ))
    rw [hX, hbin, hIco]
  refine ⟨∑ k ∈ Finset.Ico 1 p, ((p.choose k / p : ℕ) : Polynomial ℤ) * X ^ (k - 1), ?_⟩
  rw [hw0, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkdvd : p ∣ p.choose k := hp_prime.dvd_choose_self (by have := (Finset.mem_Ico.mp hk).1; omega)
    (Finset.mem_Ico.mp hk).2
  rw [← mul_assoc, ← Nat.cast_mul, Nat.mul_div_cancel' hkdvd]

private lemma wittX0_pow_p_coeff_dvd (p : ℕ) [Fact p.Prime] {j : ℕ} (hj : j < p * (p - 1)) :
    (p : ℤ) ^ 2 ∣ (wittX0 p ^ p).coeff j := by
  obtain ⟨S, hS⟩ := wittX0_mod_p p
  rw [hS, add_pow, finsetSum_coeff]
  apply Finset.dvd_sum
  intro r hr
  rw [Finset.mem_range] at hr
  by_cases hr0 : r = p
  · subst hr0
    simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one, ← pow_mul]
    rw [coeff_X_pow, if_neg (by rw [mul_comm]; exact ne_of_lt hj)]
    exact dvd_zero _
  · by_cases hr1 : r = p - 1
    · subst hr1
      have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
      have hsub : p - (p - 1) = 1 := by omega
      have hch : p.choose (p - 1) = p := by
        rw [Nat.choose_symm hp1, Nat.choose_one_right]
      rw [hch, hsub, pow_one]
      have hre : (X ^ (p - 1)) ^ (p - 1) * ((p : Polynomial ℤ) * S) * (p : Polynomial ℤ) =
          C ((p : ℤ) ^ 2) * ((X ^ (p - 1)) ^ (p - 1) * S) := by
        simp only [map_pow, map_natCast]; ring
      rw [hre, coeff_C_mul]
      exact dvd_mul_right _ _
    · have h2 : 2 ≤ p - r := by omega
      have hdvd : (p : Polynomial ℤ) ^ 2 ∣ ((p : Polynomial ℤ) * S) ^ (p - r) := by
        rw [mul_pow]
        exact dvd_mul_of_dvd_left (pow_dvd_pow _ h2) _
      obtain ⟨Q, hQ⟩ := hdvd
      rw [hQ]
      have hre : (X ^ (p - 1)) ^ r * ((p : Polynomial ℤ) ^ 2 * Q) * (p.choose r : Polynomial ℤ) =
          C ((p : ℤ) ^ 2) * ((X ^ (p - 1)) ^ r * Q * (p.choose r : Polynomial ℤ)) := by
        simp only [map_pow, map_natCast]; ring
      rw [hre, coeff_C_mul]
      exact dvd_mul_right _ _

private lemma wittX0_pow_p2_coeff_dvd (p : ℕ) [Fact p.Prime] (hpodd : p ≠ 2)
    {j : ℕ} (hj : j < p ^ 2 * (p - 1)) :
    (p : ℤ) ^ 3 ∣ (wittX0 p ^ (p ^ 2)).coeff j := by
  have hp_prime : p.Prime := Fact.out
  obtain ⟨S, hS⟩ := wittX0_mod_p p
  rw [hS, add_pow, finsetSum_coeff]
  apply Finset.dvd_sum
  intro r hr
  rw [Finset.mem_range] at hr
  by_cases hr0 : r = p ^ 2
  · subst hr0
    simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one, ← pow_mul]
    rw [coeff_X_pow, if_neg (by rw [mul_comm]; exact ne_of_lt hj)]
    exact dvd_zero _
  · by_cases hr1 : r = p ^ 2 - 1
    · subst hr1
      have hp1 : 1 ≤ p ^ 2 := by nlinarith [hp_prime.two_le]
      have hsub : p ^ 2 - (p ^ 2 - 1) = 1 := by omega
      have hch : (p ^ 2).choose (p ^ 2 - 1) = p ^ 2 := by
        rw [Nat.choose_symm hp1, Nat.choose_one_right]
      rw [hch, hsub, pow_one]
      have hre : (X ^ (p - 1)) ^ (p ^ 2 - 1) * ((p : Polynomial ℤ) * S) * ((p ^ 2 : ℕ) : Polynomial ℤ) =
          C ((p : ℤ) ^ 3) * ((X ^ (p - 1)) ^ (p ^ 2 - 1) * S) := by
        simp only [map_pow, map_natCast, Nat.cast_pow]; ring
      rw [hre, coeff_C_mul]
      exact dvd_mul_right _ _
    · by_cases hr2 : r = p ^ 2 - 2
      · subst hr2
        have hp2 : 2 ≤ p ^ 2 := by nlinarith [hp_prime.two_le]
        have hsub : p ^ 2 - (p ^ 2 - 2) = 2 := by omega
        have hch_eq : (p ^ 2).choose (p ^ 2 - 2) = (p ^ 2).choose 2 :=
          Nat.choose_symm hp2
        rw [hch_eq, hsub]
        have hch : p ∣ (p ^ 2).choose 2 := by
          rw [Nat.choose_two_right]
          have heven : 2 ∣ p ^ 2 - 1 := by
            have hodd : p % 2 = 1 := by have := hp_prime.eq_two_or_odd; omega
            have hmod : p ^ 2 % 2 = 1 := by rw [sq, Nat.mul_mod, hodd]
            omega
          obtain ⟨t, ht⟩ := heven
          rw [ht, mul_comm 2 t, ← mul_assoc, Nat.mul_div_cancel _ (by norm_num)]
          exact dvd_mul_of_dvd_left (dvd_pow_self p (by norm_num)) t
        obtain ⟨c, hc⟩ := hch
        have hre : (X ^ (p - 1)) ^ (p ^ 2 - 2) * ((p : Polynomial ℤ) * S) ^ 2 *
            ((p ^ 2).choose 2 : Polynomial ℤ) =
            C ((p : ℤ) ^ 3) * ((X ^ (p - 1)) ^ (p ^ 2 - 2) * S ^ 2 * (c : Polynomial ℤ)) := by
          rw [hc, Nat.cast_mul]
          simp only [map_pow, map_natCast]; ring
        rw [hre, coeff_C_mul]
        exact dvd_mul_right _ _
      · have h3 : 3 ≤ p ^ 2 - r := by omega
        have hdvd : (p : Polynomial ℤ) ^ 3 ∣ ((p : Polynomial ℤ) * S) ^ (p ^ 2 - r) := by
          rw [mul_pow]
          exact dvd_mul_of_dvd_left (pow_dvd_pow _ h3) _
        obtain ⟨Q, hQ⟩ := hdvd
        rw [hQ]
        have hre : (X ^ (p - 1)) ^ r * ((p : Polynomial ℤ) ^ 3 * Q) * ((p ^ 2).choose r : Polynomial ℤ) =
            C ((p : ℤ) ^ 3) * ((X ^ (p - 1)) ^ r * Q * ((p ^ 2).choose r : Polynomial ℤ)) := by
          simp only [map_pow, map_natCast]; ring
        rw [hre, coeff_C_mul]
        exact dvd_mul_right _ _

private lemma coeff_one_add_X_pow {R : Type*} [CommRing R] (n m : ℕ) :
    ((1 + X : Polynomial R) ^ n).coeff m = (n.choose m : R) := by
  rw [add_comm, add_pow, finsetSum_coeff]
  have hterm : ∀ b : ℕ, (X ^ b * (1 : Polynomial R) ^ (n - b) * (n.choose b : Polynomial R)).coeff m =
      if b = m then (n.choose b : R) else 0 := fun b => by
    rw [one_pow, mul_one, mul_comm, show (n.choose b : Polynomial R) = C (n.choose b : R) by simp,
      coeff_C_mul, coeff_X_pow]
    by_cases h : b = m
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [Finset.sum_congr rfl (fun b _ => hterm b)]
  by_cases hm : m ≤ n
  · rw [Finset.sum_eq_single m]
    · simp
    · intro b _ hb; simp [hb]
    · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
  · push Not at hm
    rw [Nat.choose_eq_zero_of_lt hm, Nat.cast_zero]
    apply Finset.sum_eq_zero
    intro b hb; rw [Finset.mem_range] at hb; simp [show b ≠ m by omega]

private lemma choose_mul_p_sub_one_mod (p : ℕ) [Fact p.Prime] {k q r : ℕ} (hk : 1 ≤ k) (hr : r < p) :
    (((k * p - 1).choose (q * p + r) : ℕ) : ZMod p) =
      (((k - 1).choose q : ℕ) : ZMod p) * (((p - 1).choose r : ℕ) : ZMod p) := by
  have hp_prime : p.Prime := Fact.out
  have h1 : (1 + X : Polynomial (ZMod p)) ^ (k * p - 1) =
      (1 + X ^ p) ^ (k - 1) * (1 + X) ^ (p - 1) := by
    have hexp : k * p - 1 = (k - 1) * p + (p - 1) := by
      have hp1 : 1 ≤ p := hp_prime.one_le
      zify [hk, hp1, Nat.mul_pos hk hp_prime.pos]
      ring
    rw [hexp, pow_add, mul_comm (k - 1) p, pow_mul, add_pow_char (p := p) (1 : Polynomial (ZMod p)) X, one_pow]
  rw [← coeff_one_add_X_pow, h1, coeff_mul]
  have hcoeff_left : ∀ a : ℕ, ((1 + X ^ p : Polynomial (ZMod p)) ^ (k - 1)).coeff a =
      if p ∣ a then (((k - 1).choose (a / p) : ℕ) : ZMod p) else 0 := by
    intro a
    rw [add_comm, add_pow, finsetSum_coeff]
    have hterm : ∀ b : ℕ, ((X ^ p : Polynomial (ZMod p)) ^ b * 1 ^ (k - 1 - b) *
        ((k - 1).choose b : Polynomial (ZMod p))).coeff a =
        if b * p = a then (((k - 1).choose b : ℕ) : ZMod p) else 0 := fun b => by
      rw [one_pow, mul_one, ← pow_mul, mul_comm p b, mul_comm,
        show ((k - 1).choose b : Polynomial (ZMod p)) = C (((k - 1).choose b : ℕ) : ZMod p) by simp,
        coeff_C_mul, coeff_X_pow]
      by_cases h : b * p = a
      · rw [if_pos h, if_pos h.symm, mul_one]
      · rw [if_neg h, if_neg (Ne.symm h), mul_zero]
    rw [Finset.sum_congr rfl (fun b _ => hterm b)]
    by_cases hdvd : p ∣ a
    · rw [if_pos hdvd]
      obtain ⟨m, rfl⟩ := hdvd
      rw [Nat.mul_div_cancel_left m hp_prime.pos]
      by_cases hm : m ≤ k - 1
      · rw [Finset.sum_eq_single m]
        · rw [if_pos (mul_comm m p)]
        · intro b _ hb
          rw [if_neg]
          intro heq
          exact hb (Nat.eq_of_mul_eq_mul_left hp_prime.pos (by linarith))
        · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
      · push Not at hm
        rw [Nat.choose_eq_zero_of_lt hm, Nat.cast_zero]
        apply Finset.sum_eq_zero
        intro b hb; rw [Finset.mem_range] at hb
        rw [if_neg]; intro heq
        have : b = m := Nat.eq_of_mul_eq_mul_left hp_prime.pos (by linarith)
        omega
    · rw [if_neg hdvd]
      apply Finset.sum_eq_zero
      intro b _
      rw [if_neg]; intro heq; exact hdvd ⟨b, by linarith⟩
  rw [Finset.sum_eq_single (q * p, r)]
  · rw [hcoeff_left, if_pos (dvd_mul_left p q), Nat.mul_div_cancel q hp_prime.pos,
      coeff_one_add_X_pow]
  · rintro ⟨a, b⟩ hab hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    rw [hcoeff_left, coeff_one_add_X_pow]
    by_cases hdvd : p ∣ a
    · by_cases hbp : b < p
      · exfalso
        obtain ⟨m, rfl⟩ := hdvd
        have h1 : m * p + b = q * p + r := by linarith
        have hmq : m = q := by nlinarith
        have hbr : b = r := by nlinarith
        exact hne (by simp [hmq, hbr, mul_comm])
      · have hgt : p - 1 < b := by omega
        rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, mul_zero]
    · rw [if_neg hdvd, zero_mul]
  · intro hnot; exfalso; exact hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)

private lemma choose_mul_p2_sub_one_mod (p : ℕ) [Fact p.Prime] {k j : ℕ} (hk : 1 ≤ k) (hj : j < p ^ 2) :
    (((k * p ^ 2 - 1).choose j : ℕ) : ZMod p) = (((p ^ 2 - 1).choose j : ℕ) : ZMod p) := by
  have hp_prime : p.Prime := Fact.out
  have h1 : (1 + X : Polynomial (ZMod p)) ^ (k * p ^ 2 - 1) =
      (1 + X ^ (p ^ 2)) ^ (k - 1) * (1 + X) ^ (p ^ 2 - 1) := by
    have hexp : k * p ^ 2 - 1 = (k - 1) * p ^ 2 + (p ^ 2 - 1) := by
      have hp2 : 1 ≤ p ^ 2 := by nlinarith [hp_prime.two_le]
      zify [hk, hp2, Nat.mul_pos hk (pow_pos hp_prime.pos 2)]
      ring
    rw [hexp, pow_add, mul_comm (k - 1) (p ^ 2), pow_mul, pow_two, pow_mul,
      add_pow_char (p := p) (1 : Polynomial (ZMod p)) X,
      add_pow_char (p := p) (1 ^ p : Polynomial (ZMod p)) (X ^ p),
      one_pow, one_pow, ← pow_mul, ← pow_two]
  rw [← coeff_one_add_X_pow, ← coeff_one_add_X_pow, h1, coeff_mul]
  rw [Finset.sum_eq_single (0, j)]
  · simp [coeff_zero_eq_eval_zero]
  · rintro ⟨a, b⟩ hab hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    have ha0 : a ≠ 0 := by intro ha; apply hne; ext <;> omega
    have hcoeff0 : ((1 + X ^ (p ^ 2) : Polynomial (ZMod p)) ^ (k - 1)).coeff a = 0 := by
      rw [add_comm, add_pow, finsetSum_coeff]
      apply Finset.sum_eq_zero
      intro c _
      rw [one_pow, mul_one, ← pow_mul, mul_comm,
        show ((k - 1).choose c : Polynomial (ZMod p)) = C (((k - 1).choose c : ℕ) : ZMod p) by simp,
        coeff_C_mul, coeff_X_pow, if_neg, mul_zero]
      intro heq
      have hc0 : c ≠ 0 := by intro hc; subst hc; simp at heq; exact ha0 heq
      have : p ^ 2 ≤ p ^ 2 * c := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hc0)
      omega
    rw [hcoeff0, zero_mul]
  · intro hnot; exfalso; exact hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add j))

private lemma sum_range_choose_hockey (p q : ℕ) :
    ∑ k ∈ Finset.range p, k.choose (q + 1) = p.choose (q + 2) := by
  induction p with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, add_comm]

private lemma sum_mul_choose_eq (p q : ℕ) :
    ∑ k ∈ Finset.Ico 1 p, k * (k - 1).choose q = (q + 1) * p.choose (q + 2) := by
  have h1 : ∀ k ∈ Finset.Ico 1 p, k * (k - 1).choose q = (q + 1) * k.choose (q + 1) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have := Nat.add_one_mul_choose_eq (k - 1) q
    rw [Nat.sub_add_cancel hk1] at this
    linarith
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
  congr 1
  have h2 : ∑ k ∈ Finset.Ico 1 p, k.choose (q + 1) = ∑ k ∈ Finset.range p, k.choose (q + 1) := by
    cases p with
    | zero => simp
    | succ n =>
      rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n)]
      simp
  rw [h2, sum_range_choose_hockey]

private lemma wittX1_coeff_mod (p : ℕ) [Fact p.Prime] {j : ℕ} (hj1 : 1 ≤ j)
    (hjle : j ≤ (p - 1) ^ 2) (hndvd : ¬ p ∣ j) :
    (((wittX1 p).coeff j : ℤ) : ZMod p) = if j = (p - 1) ^ 2 then -1 else 0 := by
  have hp_prime : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp_prime.two_le
  have hjlt : j < p * (p - 1) := by
    have : (p - 1) ^ 2 < p * (p - 1) := by zify [hp_prime.one_le]; nlinarith
    omega
  have hrel := congr_arg (fun f => f.coeff j) (wittX1_eq p)
  rw [coeff_add, finsetSum_coeff] at hrel
  have hx0 := wittX0_pow_p_coeff_dvd p hjlt
  have hcoeff_p : ((p : Polynomial ℤ) * wittX1 p).coeff j = (p : ℤ) * (wittX1 p).coeff j := by
    rw [show (p : Polynomial ℤ) = C (p : ℤ) by simp, coeff_C_mul]
  rw [hcoeff_p] at hrel
  have hw1 : (∑ k ∈ Finset.range p, ((1 + X : Polynomial ℤ) ^ (k * p)).coeff j) =
      ∑ k ∈ Finset.Ico 1 p, ((k * p).choose j : ℤ) := by
    rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hp_prime.pos]
    simp only [zero_mul, pow_zero, coeff_one, if_neg (by omega : j ≠ 0), zero_add]
    refine Finset.sum_congr rfl fun k _ => coeff_one_add_X_pow (k * p) j
  rw [hw1] at hrel
  have hj_mul : (j : ℤ) * (p : ℤ) * (wittX1 p).coeff j =
      (p : ℤ) * ∑ k ∈ Finset.Ico 1 p, ((k : ℤ) * ((k * p - 1).choose (j - 1) : ℤ)) -
      (j : ℤ) * (wittX0 p ^ p).coeff j := by
    have hsum : (j : ℤ) * ∑ k ∈ Finset.Ico 1 p, ((k * p).choose j : ℤ) =
        (p : ℤ) * ∑ k ∈ Finset.Ico 1 p, ((k : ℤ) * ((k * p - 1).choose (j - 1) : ℤ)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have hkp : 1 ≤ k * p := Nat.mul_pos hk1 hp_prime.pos
      have hch := Nat.add_one_mul_choose_eq (k * p - 1) (j - 1)
      rw [Nat.sub_add_cancel hkp, Nat.sub_add_cancel hj1] at hch
      have hchZ : (k * p : ℤ) * ((k * p - 1).choose (j - 1) : ℤ) =
          ((k * p).choose j : ℤ) * (j : ℤ) := by exact_mod_cast hch
      linarith
    have hmul_rel := congr_arg ((j : ℤ) * ·) hrel
    linarith
  obtain ⟨c0, hc0⟩ := hx0
  have hdivp : (j : ℤ) * (wittX1 p).coeff j =
      ∑ k ∈ Finset.Ico 1 p, ((k : ℤ) * ((k * p - 1).choose (j - 1) : ℤ)) - (j : ℤ) * (p : ℤ) * c0 := by
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp_prime.ne_zero : (p : ℤ) ≠ 0)
    rw [hc0] at hj_mul
    linarith
  have hmod := congr_arg (Int.cast : ℤ → ZMod p) hdivp
  simp only [Int.cast_mul, Int.cast_sub, Int.cast_sum, Int.cast_natCast, CharP.cast_eq_zero,
    mul_zero, zero_mul, sub_zero] at hmod
  let q := (j - 1) / p
  let r := (j - 1) % p
  have hr : r < p := Nat.mod_lt _ hp_prime.pos
  have hj1_eq : j - 1 = q * p + r := by
    have := Nat.div_add_mod (j - 1) p
    rw [mul_comm] at this
    exact this.symm
  have hsum_mod : (∑ k ∈ Finset.Ico 1 p, (k : ZMod p) * (((k * p - 1).choose (j - 1) : ℕ) : ZMod p)) =
      (((q + 1) * p.choose (q + 2) : ℕ) : ZMod p) * (((p - 1).choose r : ℕ) : ZMod p) := by
    have hcongr : ∀ k ∈ Finset.Ico 1 p,
        (k : ZMod p) * (((k * p - 1).choose (j - 1) : ℕ) : ZMod p) =
          ((k * (k - 1).choose q : ℕ) : ZMod p) * (((p - 1).choose r : ℕ) : ZMod p) := by
      intro k hk
      rw [hj1_eq, choose_mul_p_sub_one_mod p (Finset.mem_Ico.mp hk).1 hr, Nat.cast_mul, mul_assoc]
    rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul, ← Nat.cast_sum, sum_mul_choose_eq]
  rw [hsum_mod] at hmod
  have hj_ne : (j : ZMod p) ≠ 0 := by
    intro h0
    exact hndvd ((ZMod.natCast_eq_zero_iff j p).mp h0)
  have hsq_sub1 : (p - 1) ^ 2 - 1 = (p - 2) * p := by
    have hge1 : 1 ≤ (p - 1) ^ 2 := by
      have hp1 : 1 ≤ p - 1 := by omega
      nlinarith
    zify [hp2, hp_prime.one_le, hge1]; ring
  by_cases hjeq : j = (p - 1) ^ 2
  · rw [if_pos hjeq]
    have hq : q = p - 2 := by
      change (j - 1) / p = p - 2
      rw [hjeq, hsq_sub1, Nat.mul_div_cancel _ hp_prime.pos]
    have hr0 : r = 0 := by
      change (j - 1) % p = 0
      rw [hjeq, hsq_sub1, Nat.mul_mod_left]
    rw [hq, hr0, Nat.choose_zero_right, Nat.cast_one, mul_one] at hmod
    have hq2 : p - 2 + 2 = p := by omega
    have hq1 : p - 2 + 1 = p - 1 := by omega
    rw [hq2, hq1, Nat.choose_self, mul_one] at hmod
    have hj_one : (j : ZMod p) = 1 := by
      rw [hjeq]
      have : (((p - 1 : ℕ) : ZMod p)) = -1 := by
        rw [Nat.cast_sub hp_prime.one_le, CharP.cast_eq_zero, Nat.cast_one, zero_sub]
      rw [Nat.cast_pow, this]; ring
    have hpm1 : ((p - 1 : ℕ) : ZMod p) = -1 := by
      rw [Nat.cast_sub hp_prime.one_le, CharP.cast_eq_zero, Nat.cast_one, zero_sub]
    rw [hj_one, one_mul, hpm1] at hmod
    exact hmod
  · rw [if_neg hjeq]
    have hq_le : q + 2 < p := by
      have h1 : q * p + r = j - 1 := hj1_eq.symm
      have h2 : j - 1 < (p - 2) * p := by
        rw [← hsq_sub1]
        exact Nat.sub_lt_sub_right hj1 (lt_of_le_of_ne hjle hjeq)
      have : q < p - 2 := by nlinarith
      omega
    have hdvd_ch : p ∣ p.choose (q + 2) := hp_prime.dvd_choose_self (Nat.succ_ne_zero _) hq_le
    have hch0 : ((p.choose (q + 2) : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd_ch
    rw [Nat.cast_mul, hch0, mul_zero, zero_mul] at hmod
    exact (mul_eq_zero.mp hmod).resolve_left hj_ne

private lemma wittX2_coeff_lead (p : ℕ) [Fact p.Prime] (hpodd : p ≠ 2) :
    (((wittX2 p).coeff ((p - 1) ^ 2) : ℤ) : ZMod p) = 1 := by
  have hp_prime : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by have := hp_prime.two_le; omega
  let m := (p - 1) ^ 2
  have hm_pos : 1 ≤ m := by dsimp [m]; zify [hp_prime.one_le]; nlinarith
  have hm_lt_p2 : m < p ^ 2 := by dsimp [m]; zify [hp_prime.one_le]; nlinarith
  have hm_lt : m < p ^ 2 * (p - 1) := by dsimp [m]; zify [hp_prime.one_le]; nlinarith
  have hm_mod : (m : ZMod p) = 1 := by
    dsimp [m]
    have hpm1 : ((p - 1 : ℕ) : ZMod p) = -1 := by
      rw [Nat.cast_sub hp_prime.one_le, CharP.cast_eq_zero, Nat.cast_one, zero_sub]
    rw [Nat.cast_pow, hpm1]; ring
  have hm_ndvd : ¬ p ∣ m := by
    intro h
    have h0 : (m : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff m p).mpr h
    rw [hm_mod] at h0
    exact one_ne_zero h0
  have hw2_dvd : (p : ℤ) ^ 3 ∣ (∑ k ∈ Finset.range p, (1 + X : Polynomial ℤ) ^ (k * p ^ 2)).coeff m := by
    rw [finsetSum_coeff, ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hp_prime.pos]
    simp only [zero_mul, pow_zero, coeff_one, if_neg (by omega : m ≠ 0), zero_add]
    have hterm : ∀ k ∈ Finset.Ico 1 p, ((1 + X : Polynomial ℤ) ^ (k * p ^ 2)).coeff m =
        ((k * p ^ 2).choose m : ℤ) := fun k _ => coeff_one_add_X_pow (k * p ^ 2) m
    rw [Finset.sum_congr rfl hterm]
    have hmul : (m : ℤ) * ∑ k ∈ Finset.Ico 1 p, ((k * p ^ 2).choose m : ℤ) =
        (p : ℤ) ^ 2 * ∑ k ∈ Finset.Ico 1 p, (k : ℤ) * ((k * p ^ 2 - 1).choose (m - 1) : ℤ) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have hkp2 : 1 ≤ k * p ^ 2 := by nlinarith
      have hch := Nat.add_one_mul_choose_eq (k * p ^ 2 - 1) (m - 1)
      rw [Nat.sub_add_cancel hkp2, Nat.sub_add_cancel hm_pos] at hch
      have hchZ : (k * p ^ 2 : ℤ) * ((k * p ^ 2 - 1).choose (m - 1) : ℤ) =
          ((k * p ^ 2).choose m : ℤ) * (m : ℤ) := by exact_mod_cast hch
      linarith
    have hsum_dvd : (p : ℤ) ∣ ∑ k ∈ Finset.Ico 1 p, (k : ℤ) * ((k * p ^ 2 - 1).choose (m - 1) : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast]
      have hcongr : ∀ k ∈ Finset.Ico 1 p,
          (k : ZMod p) * (((k * p ^ 2 - 1).choose (m - 1) : ℕ) : ZMod p) =
            (k : ZMod p) * (((p ^ 2 - 1).choose (m - 1) : ℕ) : ZMod p) := by
        intro k hk
        rw [choose_mul_p2_sub_one_mod p (Finset.mem_Ico.mp hk).1 (by omega)]
      rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul]
      have hsumk : (∑ k ∈ Finset.Ico 1 p, (k : ZMod p)) = 0 := by
        have hnat : ∑ k ∈ Finset.Ico 1 p, k = ∑ k ∈ Finset.range p, k := by
          rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hp_prime.pos]; simp
        rw [← Nat.cast_sum, hnat, Finset.sum_range_id]
        have heven : 2 ∣ p - 1 := by have := hp_prime.eq_two_or_odd; omega
        obtain ⟨t, ht⟩ := heven
        rw [ht, mul_comm 2 t, ← mul_assoc, Nat.mul_div_cancel _ (by norm_num),
          Nat.cast_mul, CharP.cast_eq_zero, zero_mul]
      rw [hsumk, zero_mul]
    obtain ⟨c, hc⟩ := hsum_dvd
    have hmul3 : (p : ℤ) ^ 3 ∣ (m : ℤ) * ∑ k ∈ Finset.Ico 1 p, ((k * p ^ 2).choose m : ℤ) := by
      rw [hmul, hc]; refine ⟨c, by ring⟩
    have hcop : IsCoprime ((p : ℤ) ^ 3) (m : ℤ) :=
      IsCoprime.pow_left (hp_prime.coprime_iff_not_dvd.mpr hm_ndvd).isCoprime
    exact hcop.dvd_of_dvd_mul_left hmul3
  let f := wittX1 p
  let A0 : Polynomial ℤ :=
    ∑ s ∈ Finset.range (m / p + 1),
      if s = 0 then 1 else C (f.coeff (s * p)) * X ^ s
  let Q : Polynomial ℤ :=
    C (-1) + ∑ j ∈ Finset.Ioo m (f.natDegree + 1), C (f.coeff j) * X ^ (j - m)
  have hf_decomp : ∃ R : Polynomial ℤ, f = A0.comp (X ^ p) + X ^ m * Q + (p : Polynomial ℤ) * R := by
    have hcoeff_dvd : ∀ j : ℕ, (p : ℤ) ∣ (f - (A0.comp (X ^ p) + X ^ m * Q)).coeff j := by
      intro j
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, coeff_sub, coeff_add, Int.cast_sub, Int.cast_add]
      have hA0_coeff : (A0.comp (X ^ p)).coeff j =
          if p ∣ j ∧ j < m then (if j = 0 then 1 else f.coeff j) else 0 := by
        dsimp [A0]
        rw [sum_comp, finset_sum_coeff]
        by_cases hcond : p ∣ j ∧ j < m
        · rw [if_pos hcond]
          obtain ⟨⟨s, rfl⟩, hlt⟩ := hcond
          have hs_mem : s ∈ Finset.range (m / p + 1) := by
            rw [Finset.mem_range]
            have : s ≤ m / p := (Nat.le_div_iff_mul_le hp_prime.pos).mpr (by linarith)
            omega
          rw [Finset.sum_eq_single s]
          · by_cases hs0 : s = 0
            · subst hs0; simp
            · simp only [if_neg hs0, mul_comp, C_comp, X_pow_comp, ← pow_mul, coeff_C_mul,
                coeff_X_pow, mul_comm s p, if_true, mul_one, mul_eq_zero,
                hp_prime.ne_zero, false_or]
          · intro t _ ht
            by_cases ht0 : t = 0
            · subst ht0
              have hsne : p * s ≠ 0 := mul_ne_zero hp_prime.ne_zero (fun h => ht (by omega))
              simp [one_comp, coeff_one, hsne]
            · simp only [if_neg ht0, mul_comp, C_comp, X_pow_comp, ← pow_mul, coeff_C_mul,
                coeff_X_pow]
              rw [if_neg, mul_zero]
              intro heq
              exact ht (Nat.eq_of_mul_eq_mul_left hp_prime.pos (by linarith))
          · intro hnot; exfalso; exact hnot hs_mem
        · rw [if_neg hcond]
          apply Finset.sum_eq_zero
          intro t ht
          rw [Finset.mem_range] at ht
          by_cases ht0 : t = 0
          · subst ht0
            rw [if_pos rfl, one_comp, coeff_one, if_neg]
            intro hj0
            exact hcond ⟨by rw [hj0]; exact dvd_zero p, by omega⟩
          · simp only [if_neg ht0, mul_comp, C_comp, X_pow_comp, ← pow_mul, coeff_C_mul,
              coeff_X_pow]
            rw [if_neg, mul_zero]
            intro heq
            have hdvd : p ∣ j := ⟨t, by linarith⟩
            have hlt : j < m := by
              have htp : t ≤ m / p := by omega
              have hmul_le : j ≤ m := by
                rw [heq, mul_comm]; exact (Nat.le_div_iff_mul_le hp_prime.pos).mp htp
              have hne_m : j ≠ m := fun heq_m => hm_ndvd (by rwa [← heq_m])
              omega
            exact hcond ⟨hdvd, hlt⟩
      have hQ_coeff : (X ^ m * Q).coeff j =
          if j < m then 0 else if j = m then -1 else f.coeff j := by
        by_cases hjlt : j < m
        · rw [if_pos hjlt, coeff_X_pow_mul']
          exact if_neg (not_le.mpr hjlt)
        · rw [if_neg hjlt, coeff_X_pow_mul', if_pos (not_lt.mp hjlt)]
          dsimp [Q]
          rw [coeff_add, coeff_C, finset_sum_coeff]
          by_cases hjm : j = m
          · subst hjm
            rw [if_pos rfl, Nat.sub_self, if_pos rfl]
            have h0 : ∑ i ∈ Finset.Ioo m (f.natDegree + 1),
                (C (f.coeff i) * X ^ (i - m)).coeff 0 = 0 := by
              apply Finset.sum_eq_zero
              intro i hi
              rw [Finset.mem_Ioo] at hi
              rw [coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero]
            rw [h0, add_zero]
          · rw [if_neg hjm, if_neg (by omega), zero_add]
            by_cases hdeg : j ≤ f.natDegree
            · rw [Finset.sum_eq_single j]
              · rw [coeff_C_mul, coeff_X_pow, if_pos rfl, mul_one]
              · intro i hi hne
                rw [Finset.mem_Ioo] at hi
                rw [coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero]
              · intro hnot; exfalso; exact hnot (Finset.mem_Ioo.mpr ⟨by omega, by omega⟩)
            · push Not at hdeg
              rw [coeff_eq_zero_of_natDegree_lt hdeg]
              apply Finset.sum_eq_zero
              intro i hi
              rw [Finset.mem_Ioo] at hi
              rw [coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero]
      rw [hA0_coeff, hQ_coeff]
      by_cases hj0 : j = 0
      · subst hj0
        rw [if_pos ⟨dvd_zero p, by omega⟩, if_pos rfl, if_pos (by omega : 0 < m)]
        have hf0 : f.coeff 0 = 1 - (p : ℤ) ^ (p - 1) := by
          rw [coeff_zero_eq_eval_zero]; exact wittX1_eval_zero p
        rw [hf0, Int.cast_sub, Int.cast_one, Int.cast_pow, Int.cast_natCast,
          CharP.cast_eq_zero, zero_pow (by omega), sub_zero, Int.cast_zero,
          add_zero, sub_self]
      · by_cases hjlt : j < m
        · by_cases hpdvd : p ∣ j
          · simp [hpdvd, hjlt, hj0]
          · rw [if_neg (by tauto), if_pos hjlt, Int.cast_zero, add_zero, sub_zero]
            have hw := wittX1_coeff_mod p (by omega) (by omega) hpdvd
            rw [if_neg (by omega)] at hw
            exact hw
        · by_cases hjm : j = m
          · subst hjm
            rw [if_neg (by simp), if_neg (lt_irrefl m), if_pos rfl, Int.cast_zero, zero_add,
              Int.cast_neg, Int.cast_one]
            have hw := wittX1_coeff_mod p hm_pos le_rfl hm_ndvd
            rw [if_pos rfl] at hw
            change (((wittX1 p).coeff m : ℤ) : ZMod p) - (-1) = 0
            rw [hw]; ring
          · simp [hjlt, hjm]
    let D := f - (A0.comp (X ^ p) + X ^ m * Q)
    refine ⟨∑ j ∈ Finset.range (D.natDegree + 1), C (D.coeff j / (p : ℤ)) * X ^ j, ?_⟩
    have hD : D = (p : Polynomial ℤ) * ∑ j ∈ Finset.range (D.natDegree + 1),
        C (D.coeff j / (p : ℤ)) * X ^ j := by
      ext j
      rw [show (p : Polynomial ℤ) = C (p : ℤ) by simp, coeff_C_mul, finsetSum_coeff]
      by_cases hj : j ≤ D.natDegree
      · rw [Finset.sum_eq_single j]
        · rw [coeff_C_mul, coeff_X_pow, if_pos rfl, mul_one, Int.mul_ediv_cancel' (hcoeff_dvd j)]
        · intro b _ hb; rw [coeff_C_mul, coeff_X_pow, if_neg hb.symm, mul_zero]
        · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
      · push Not at hj
        rw [coeff_eq_zero_of_natDegree_lt hj]
        have h0 : ∑ b ∈ Finset.range (D.natDegree + 1),
            (C (D.coeff b / (p : ℤ)) * X ^ b).coeff j = 0 := by
          apply Finset.sum_eq_zero
          intro b hb; rw [Finset.mem_range] at hb
          rw [coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero]
        rw [h0, mul_zero]
    dsimp [D] at hD
    linear_combination hD
  obtain ⟨R, hR⟩ := hf_decomp
  have hf_pow : ∃ c : ℤ, (f ^ p).coeff m = -(p : ℤ) + (p : ℤ) ^ 2 * c := by
    let Y := A0.comp (X ^ p) + X ^ m * Q
    have h1 : (p : ℤ) ^ 2 ∣ ((Y + (p : Polynomial ℤ) * R) ^ p - Y ^ p).coeff m := by
      rw [add_pow, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Nat.choose_self,
        Nat.cast_one, mul_one, add_sub_cancel_right, finset_sum_coeff]
      apply Finset.dvd_sum
      intro r hr
      rw [Finset.mem_range] at hr
      by_cases hr1 : r = p - 1
      · subst hr1
        have hsub : p - (p - 1) = 1 := by omega
        have hch : p.choose (p - 1) = p := by
          rw [Nat.choose_symm hp_prime.one_le, Nat.choose_one_right]
        rw [hsub, pow_one, hch]
        have hre : Y ^ (p - 1) * ((p : Polynomial ℤ) * R) * (p : Polynomial ℤ) =
            C ((p : ℤ) ^ 2) * (Y ^ (p - 1) * R) := by simp only [map_pow, map_natCast]; ring
        rw [hre, coeff_C_mul]
        exact dvd_mul_right _ _
      · have h2 : 2 ≤ p - r := by omega
        obtain ⟨T, hT⟩ : (p : Polynomial ℤ) ^ 2 ∣ ((p : Polynomial ℤ) * R) ^ (p - r) := by
          rw [mul_pow]; exact dvd_mul_of_dvd_left (pow_dvd_pow _ h2) _
        rw [hT]
        have hre : Y ^ r * ((p : Polynomial ℤ) ^ 2 * T) * (p.choose r : Polynomial ℤ) =
            C ((p : ℤ) ^ 2) * (Y ^ r * T * (p.choose r : Polynomial ℤ)) := by
          simp only [map_pow, map_natCast]; ring
        rw [hre, coeff_C_mul]
        exact dvd_mul_right _ _
    have hY_coeff : (Y ^ p).coeff m = -(p : ℤ) := by
      dsimp [Y]
      rw [add_pow, finset_sum_coeff]
      rw [Finset.sum_eq_single (p - 1)]
      · have hsub : p - (p - 1) = 1 := by omega
        have hch : p.choose (p - 1) = p := by
          rw [Nat.choose_symm hp_prime.one_le, Nat.choose_one_right]
        rw [hsub, pow_one, hch]
        have hre : (A0.comp (X ^ p)) ^ (p - 1) * (X ^ m * Q) * (p : Polynomial ℤ) =
            X ^ m * (C (p : ℤ) * (A0.comp (X ^ p)) ^ (p - 1) * Q) := by
          simp only [map_natCast]; ring
        rw [hre, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_eq_eval_zero]
        simp only [eval_mul, eval_C, eval_pow, eval_comp, eval_X, zero_pow hp_prime.ne_zero]
        have hA0_0 : A0.eval 0 = 1 := by
          dsimp [A0]
          rw [eval_finset_sum, Finset.sum_eq_single 0]
          · simp
          · intro s _ hs; simp [hs, zero_pow hs]
          · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (Nat.succ_pos _))
        have hQ_0 : Q.eval 0 = -1 := by
          dsimp [Q]
          rw [eval_add, eval_C, eval_finset_sum]
          have h0 : ∑ j ∈ Finset.Ioo m (f.natDegree + 1),
              (C (f.coeff j) * X ^ (j - m)).eval 0 = 0 := by
            apply Finset.sum_eq_zero
            intro j hj; rw [Finset.mem_Ioo] at hj
            simp [zero_pow (by omega : j - m ≠ 0)]
          rw [h0, add_zero]
        rw [hA0_0, one_pow, mul_one, hQ_0]; ring
      · intro r hr hne
        rw [Finset.mem_range] at hr
        by_cases hrp : r = p
        · rw [hrp]
          simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one]
          rw [← pow_comp]
          have hcomp : ∀ (G : Polynomial ℤ), (G.comp (X ^ p)).coeff m = 0 := by
            intro G
            rw [G.as_sum_range_C_mul_X_pow, sum_comp, finsetSum_coeff]
            apply Finset.sum_eq_zero
            intro s _
            simp only [mul_comp, C_comp, X_pow_comp, ← pow_mul, coeff_C_mul, coeff_X_pow]
            rw [if_neg, mul_zero]
            intro heq
            exact hm_ndvd ⟨s, by linarith⟩
          exact hcomp (A0 ^ p)
        · have h2 : 2 ≤ p - r := by omega
          have hre : (A0.comp (X ^ p)) ^ r * (X ^ m * Q) ^ (p - r) * (p.choose r : Polynomial ℤ) =
              X ^ (m * (p - r)) * ((A0.comp (X ^ p)) ^ r * Q ^ (p - r) * (p.choose r : Polynomial ℤ)) := by
            rw [mul_pow, ← pow_mul]; ring
          rw [hre, coeff_X_pow_mul', if_neg]
          have : m < m * (p - r) := by nlinarith
          omega
      · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))
    obtain ⟨c, hc⟩ := h1
    refine ⟨c, ?_⟩
    rw [hR]
    have : ((Y + (p : Polynomial ℤ) * R) ^ p).coeff m - (Y ^ p).coeff m = (p : ℤ) ^ 2 * c := by
      rw [← coeff_sub]; exact hc
    linarith
  have hrel := congr_arg (fun g => g.coeff m) (wittX2_eq p)
  rw [coeff_add, coeff_add] at hrel
  have hx0_dvd := wittX0_pow_p2_coeff_dvd p hpodd hm_lt
  obtain ⟨c0, hc0⟩ := hx0_dvd
  obtain ⟨cw, hcw⟩ := hw2_dvd
  obtain ⟨cf, hcf⟩ := hf_pow
  have hc1 : ((p : Polynomial ℤ) * wittX1 p ^ p).coeff m = (p : ℤ) * (f ^ p).coeff m := by
    rw [show (p : Polynomial ℤ) = C (p : ℤ) by simp, coeff_C_mul]
  have hc2 : ((p : Polynomial ℤ) ^ 2 * wittX2 p).coeff m = (p : ℤ) ^ 2 * (wittX2 p).coeff m := by
    rw [show (p : Polynomial ℤ) ^ 2 = C ((p : ℤ) ^ 2) by simp, coeff_C_mul]
  rw [hc1, hc2, hc0, hcw, hcf] at hrel
  have hdiv : (wittX2 p).coeff m = 1 + (p : ℤ) * (cw - c0 - cf) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hp_prime.ne_zero) : (p : ℤ) ^ 2 ≠ 0)
    linarith
  rw [hdiv, Int.cast_add, Int.cast_one, Int.cast_mul, Int.cast_natCast, CharP.cast_eq_zero,
    zero_mul, add_zero]

private lemma telescoping_AS_impossible (p : ℕ) [Fact p.Prime] (hpodd : p ≠ 2)
    (N : ℕ) (hN : 4 ≤ N) (C_poly : Polynomial (ZMod p)) :
    let q := p ^ (N - 4)
    ¬ (X ^ (p ^ 3 * (p - 1) * q) ∣
      C_poly ^ p - X ^ (p ^ 2 * (p - 1) * q) * C_poly +
        X ^ (p ^ 2 * (p - 1) * q) * ((wittX2 p).map (Int.castRingHom (ZMod p))).comp (X ^ q)) := by
  intro q hdvd
  have hp_prime : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by have := hp_prime.two_le; omega
  have hq_pos : 0 < q := pow_pos hp_prime.pos _
  let e : ℕ → ℕ := fun k => p ^ 3 * q - (2 * p - 1) * p ^ k
  have he_lt : ∀ k ∈ Finset.range (N - 2), e k < p ^ 3 * (p - 1) * q := by
    intro k _
    have h1 : e k ≤ p ^ 3 * q := Nat.sub_le _ _
    have h2 : p ^ 3 * q < p ^ 3 * (p - 1) * q := by
      have : 1 < p - 1 := by omega
      nlinarith [pow_pos hp_prime.pos 3]
    omega
  have hcoeff_zero : ∀ k ∈ Finset.range (N - 2),
      (C_poly ^ p - X ^ (p ^ 2 * (p - 1) * q) * C_poly +
        X ^ (p ^ 2 * (p - 1) * q) *
          ((wittX2 p).map (Int.castRingHom (ZMod p))).comp (X ^ q)).coeff (e k) = 0 := by
    intro k hk
    obtain ⟨Q, hQ⟩ := hdvd
    rw [hQ, coeff_X_pow_mul', if_neg (not_le.mpr (he_lt k hk))]
  have hsum0 : ∑ k ∈ Finset.range (N - 2),
      (C_poly ^ p - X ^ (p ^ 2 * (p - 1) * q) * C_poly +
        X ^ (p ^ 2 * (p - 1) * q) *
          ((wittX2 p).map (Int.castRingHom (ZMod p))).comp (X ^ q)).coeff (e k) = 0 :=
    Finset.sum_eq_zero hcoeff_zero
  have hLHS : ∑ k ∈ Finset.range (N - 2),
      (C_poly ^ p - X ^ (p ^ 2 * (p - 1) * q) * C_poly).coeff (e k) = 0 := by
    let d : ℕ → ZMod p := fun k =>
      if k = 0 ∨ k = N - 2 then 0 else C_poly.coeff (p ^ 2 * q - (2 * p - 1) * p ^ (k - 1))
    have hstep : ∀ k ∈ Finset.range (N - 2),
        (C_poly ^ p - X ^ (p ^ 2 * (p - 1) * q) * C_poly).coeff (e k) = d k - d (k + 1) := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [coeff_sub]
      have hterm1 : (C_poly ^ p).coeff (e k) = d k := by
        have hCp : C_poly ^ p = C_poly.comp (X ^ p) := by
          rw [C_poly.as_sum_range_C_mul_X_pow, sum_pow_char (R := Polynomial (ZMod p)), sum_comp]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_pow, ← C_pow, ZMod.pow_card, mul_comp, C_comp, X_pow_comp, ← pow_mul, ← pow_mul,
            mul_comm i p]
        rw [hCp]
        have hcomp_coeff : ∀ (n : ℕ), (C_poly.comp (X ^ p)).coeff n =
            if p ∣ n then C_poly.coeff (n / p) else 0 := by
          intro n
          conv_lhs => rw [C_poly.as_sum_range_C_mul_X_pow]
          rw [sum_comp, finsetSum_coeff]
          by_cases hpd : p ∣ n
          · rw [if_pos hpd]
            obtain ⟨s, rfl⟩ := hpd
            rw [Nat.mul_div_cancel_left s hp_prime.pos]
            by_cases hs : s < C_poly.natDegree + 1
            · rw [Finset.sum_eq_single s]
              · simp only [mul_comp, C_comp, X_pow_comp, ← pow_mul, coeff_C_mul, coeff_X_pow,
                  mul_comm s p, if_true, mul_one]
              · intro b _ hb
                simp only [mul_comp, C_comp, X_pow_comp, ← pow_mul, coeff_C_mul, coeff_X_pow]
                rw [if_neg, mul_zero]
                intro heq
                exact hb (Nat.eq_of_mul_eq_mul_left hp_prime.pos (by linarith))
              · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr hs)
            · push Not at hs
              rw [coeff_eq_zero_of_natDegree_lt (by omega)]
              apply Finset.sum_eq_zero
              intro b hb; rw [Finset.mem_range] at hb
              simp only [mul_comp, C_comp, X_pow_comp, ← pow_mul, coeff_C_mul, coeff_X_pow]
              rw [if_neg, mul_zero]
              intro heq
              have : b = s := Nat.eq_of_mul_eq_mul_left hp_prime.pos (by linarith)
              omega
          · rw [if_neg hpd]
            apply Finset.sum_eq_zero
            intro b _
            simp only [mul_comp, C_comp, X_pow_comp, ← pow_mul, coeff_C_mul, coeff_X_pow]
            rw [if_neg, mul_zero]
            intro heq
            exact hpd ⟨b, by linarith⟩
        rw [hcomp_coeff]
        by_cases hk0 : k = 0
        · subst hk0
          have hndvd_e : ¬ p ∣ e 0 := by
            intro hdvd_e
            dsimp [e] at hdvd_e
            rw [mul_one] at hdvd_e
            have h2p1 : 1 ≤ 2 * p := by omega
            have hp3Z : (3 : ℤ) ≤ p := by exact_mod_cast hp3
            have hqZ : (1 : ℤ) ≤ q := by exact_mod_cast hq_pos
            have hle : 2 * p - 1 ≤ p ^ 3 * q := by
              zify [h2p1]
              have hp2Z : (9 : ℤ) ≤ (p : ℤ) ^ 2 := by nlinarith
              have hp3Z' : (27 : ℤ) ≤ (p : ℤ) ^ 3 := by
                rw [show (p : ℤ) ^ 3 = (p : ℤ) ^ 2 * p by ring]; nlinarith
              have hp3q : (p : ℤ) ^ 3 ≤ (p : ℤ) ^ 3 * q := by nlinarith
              have hp2p : 2 * (p : ℤ) - 1 ≤ (p : ℤ) ^ 3 := by
                rw [show (p : ℤ) ^ 3 = (p : ℤ) ^ 2 * p by ring]; nlinarith
              linarith
            have hd1 : p ∣ p ^ 3 * q := dvd_mul_of_dvd_left (dvd_pow_self p (by norm_num)) q
            have hd2 : p ∣ 2 * p - 1 := (Nat.dvd_sub_iff_right hle hd1).mp hdvd_e
            have h1 : p ∣ 1 := (Nat.dvd_sub_iff_right (by omega) (dvd_mul_left p 2)).mp hd2
            exact hp_prime.not_dvd_one h1
          rw [if_neg hndvd_e]
          simp [d]
        · have hk_ne_end : ¬ (k = 0 ∨ k = N - 2) := by omega
          have hk1 : 1 ≤ k := by omega
          have he_eq : e k = p * (p ^ 2 * q - (2 * p - 1) * p ^ (k - 1)) := by
            dsimp [e]
            rw [Nat.mul_sub_left_distrib]
            have h1 : p * (p ^ 2 * q) = p ^ 3 * q := by ring
            have h2 : p * ((2 * p - 1) * p ^ (k - 1)) = (2 * p - 1) * p ^ k := by
              rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel hk1]
            rw [h1, h2]
          rw [he_eq, if_pos (dvd_mul_right p _), Nat.mul_div_cancel_left _ hp_prime.pos]
          dsimp [d]; rw [if_neg hk_ne_end]
      have hterm2 : (X ^ (p ^ 2 * (p - 1) * q) * C_poly).coeff (e k) = d (k + 1) := by
        rw [coeff_X_pow_mul']
        by_cases hklast : k + 1 = N - 2
        · dsimp [d]
          rw [if_pos (Or.inr hklast), if_neg]
          dsimp [e]
          have hpk : p ^ k = p * q := by
            dsimp [q]; rw [← pow_succ']; congr 1; omega
          rw [hpk]
          have h2p1 : 1 ≤ 2 * p := by omega
          have hp3Z : (3 : ℤ) ≤ p := by exact_mod_cast hp3
          have hqZ : (1 : ℤ) ≤ q := by exact_mod_cast hq_pos
          have h1 : (2 * p - 1) * (p * q) ≤ p ^ 3 * q := by
            have : (2 * p - 1) * p ≤ p ^ 3 := by
              zify [hp_prime.one_le, h2p1]
              rw [show (p : ℤ) ^ 3 = (p : ℤ) ^ 2 * p by ring]
              have : 2 * (p : ℤ) - 1 ≤ (p : ℤ) ^ 2 := by nlinarith
              nlinarith
            nlinarith
          have : p ^ 3 * q - (2 * p - 1) * (p * q) < p ^ 2 * (p - 1) * q := by
            zify [h1, hp_prime.one_le, h2p1]
            have hlt : (p : ℤ) ^ 2 < (2 * (p : ℤ) - 1) * p := by nlinarith
            have hmul : (p : ℤ) ^ 2 * q < (2 * (p : ℤ) - 1) * p * q := by nlinarith
            linarith [show (p : ℤ) ^ 2 * ((p : ℤ) - 1) * q = (p : ℤ) ^ 3 * q - (p : ℤ) ^ 2 * q by ring,
              show (2 * (p : ℤ) - 1) * ((p : ℤ) * q) = (2 * (p : ℤ) - 1) * p * q by ring]
          omega
        · have hne2 : ¬ (k + 1 = 0 ∨ k + 1 = N - 2) := by omega
          have hpk_le : p ^ k ≤ q := by
            dsimp [q]; apply Nat.pow_le_pow_right hp_prime.pos; omega
          have h2p_le : 2 * p - 1 ≤ p ^ 2 := by
            have h2p1 : 1 ≤ 2 * p := by omega
            have hp3Z : (3 : ℤ) ≤ p := by exact_mod_cast hp3
            zify [hp_prime.one_le, h2p1]; nlinarith
          have h1 : (2 * p - 1) * p ^ k ≤ p ^ 2 * q := Nat.mul_le_mul h2p_le hpk_le
          have h2 : p ^ 2 * (p - 1) * q + p ^ 2 * q = p ^ 3 * q := by zify [hp_prime.one_le]; ring
          have hle_shift : p ^ 2 * (p - 1) * q ≤ e k := by dsimp [e]; omega
          rw [if_pos hle_shift]
          dsimp [d]; rw [if_neg hne2]
          congr 1; dsimp [e]; omega
      rw [hterm1, hterm2]
    rw [Finset.sum_congr rfl hstep, Finset.sum_range_sub' d (N - 2)]
    simp [d]
  have hRHS : ∑ k ∈ Finset.range (N - 2),
      (X ^ (p ^ 2 * (p - 1) * q) *
        ((wittX2 p).map (Int.castRingHom (ZMod p))).comp (X ^ q)).coeff (e k) = 1 := by
    rw [Finset.sum_eq_single (N - 4)]
    · rw [coeff_X_pow_mul']
      have h2p1 : 1 ≤ 2 * p := by omega
      have hle : p ^ 2 * (p - 1) * q ≤ e (N - 4) := by
        dsimp [e, q]
        have h2p : 2 * p - 1 ≤ p ^ 2 := by
          have hp3Z : (3 : ℤ) ≤ p := by exact_mod_cast hp3
          zify [hp_prime.one_le, h2p1]; nlinarith
        have h1 : (2 * p - 1) * p ^ (N - 4) ≤ p ^ 2 * p ^ (N - 4) := Nat.mul_le_mul_right _ h2p
        have h2 : p ^ 2 * (p - 1) * p ^ (N - 4) + p ^ 2 * p ^ (N - 4) = p ^ 3 * p ^ (N - 4) := by
          zify [hp_prime.one_le]; ring
        omega
      rw [if_pos hle]
      have hdiff : e (N - 4) - p ^ 2 * (p - 1) * q = (p - 1) ^ 2 * q := by
        have hle' : p ^ 2 * (p - 1) * p ^ (N - 4) ≤ p ^ 3 * p ^ (N - 4) - (2 * p - 1) * p ^ (N - 4) := hle
        dsimp [e, q]
        have h2p : 2 * p - 1 ≤ p ^ 3 := by
          have hp3Z : (3 : ℤ) ≤ p := by exact_mod_cast hp3
          zify [hp_prime.one_le, h2p1]; nlinarith
        have h1 : (2 * p - 1) * p ^ (N - 4) ≤ p ^ 3 * p ^ (N - 4) := Nat.mul_le_mul_right _ h2p
        zify [h1, hle', hp_prime.one_le, h2p1]
        ring
      rw [hdiff]
      let g := (wittX2 p).map (Int.castRingHom (ZMod p))
      have hcomp : (g.comp (X ^ q)).coeff ((p - 1) ^ 2 * q) = g.coeff ((p - 1) ^ 2) := by
        conv_lhs => rw [g.as_sum_range_C_mul_X_pow]
        rw [sum_comp, finsetSum_coeff]
        by_cases hdeg : (p - 1) ^ 2 < g.natDegree + 1
        · rw [Finset.sum_eq_single ((p - 1) ^ 2)]
          · simp only [mul_comp, C_comp, X_pow_comp, ← pow_mul, coeff_C_mul, coeff_X_pow,
              mul_comm ((p - 1) ^ 2) q, if_true, mul_one]
          · intro b _ hb
            simp only [mul_comp, C_comp, X_pow_comp, ← pow_mul, coeff_C_mul, coeff_X_pow]
            rw [if_neg, mul_zero]
            intro heq
            exact hb (Nat.eq_of_mul_eq_mul_right hq_pos (by linarith))
          · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr hdeg)
        · push Not at hdeg
          rw [coeff_eq_zero_of_natDegree_lt (by omega)]
          apply Finset.sum_eq_zero
          intro b hb; rw [Finset.mem_range] at hb
          simp only [mul_comp, C_comp, X_pow_comp, ← pow_mul, coeff_C_mul, coeff_X_pow]
          rw [if_neg, mul_zero]
          intro heq
          have : b = (p - 1) ^ 2 := Nat.eq_of_mul_eq_mul_right hq_pos (by linarith)
          omega
      rw [hcomp]
      dsimp [g]
      rw [coeff_map]
      exact wittX2_coeff_lead p hpodd
    · intro k hk hne
      rw [Finset.mem_range] at hk
      rw [coeff_X_pow_mul']
      by_cases hle : p ^ 2 * (p - 1) * q ≤ e k
      · rw [if_pos hle]
        by_cases hklast : k = N - 3
        · exfalso
          subst hklast
          dsimp [e] at hle
          have hpk : p ^ (N - 3) = p * q := by dsimp [q]; rw [← pow_succ']; congr 1; omega
          rw [hpk] at hle
          have h2p1 : 1 ≤ 2 * p := by omega
          have h2p : (2 * p - 1) * p ≤ p ^ 3 := by
            have hp3Z : (3 : ℤ) ≤ p := by exact_mod_cast hp3
            zify [hp_prime.one_le, h2p1]
            rw [show (p : ℤ) ^ 3 = (p : ℤ) ^ 2 * p by ring]
            have : 2 * (p : ℤ) - 1 ≤ (p : ℤ) ^ 2 := by nlinarith
            nlinarith
          have h1 : (2 * p - 1) * (p * q) ≤ p ^ 3 * q := by rw [← mul_assoc]; exact Nat.mul_le_mul_right q h2p
          have : p ^ 3 * q - (2 * p - 1) * (p * q) < p ^ 2 * (p - 1) * q := by
            have hp3Z : (3 : ℤ) ≤ p := by exact_mod_cast hp3
            have hqZ : (1 : ℤ) ≤ q := by exact_mod_cast hq_pos
            zify [h1, hp_prime.one_le, h2p1]
            have hlt : (p : ℤ) ^ 2 < (2 * (p : ℤ) - 1) * p := by nlinarith
            have hmul : (p : ℤ) ^ 2 * q < (2 * (p : ℤ) - 1) * p * q := by nlinarith
            linarith [show (p : ℤ) ^ 2 * ((p : ℤ) - 1) * q = (p : ℤ) ^ 3 * q - (p : ℤ) ^ 2 * q by ring,
              show (2 * (p : ℤ) - 1) * ((p : ℤ) * q) = (2 * (p : ℤ) - 1) * p * q by ring]
          omega
        · have hklt : k < N - 4 := by omega
          have hndvd_q : ¬ q ∣ (e k - p ^ 2 * (p - 1) * q) := by
            intro hdvd_q
            have hpk_le : p ^ k ≤ q := by dsimp [q]; apply Nat.pow_le_pow_right hp_prime.pos; omega
            have h2p : 2 * p - 1 ≤ p ^ 2 := by
              have h2p1 : 1 ≤ 2 * p := by omega
              have hp3Z : (3 : ℤ) ≤ p := by exact_mod_cast hp3
              zify [hp_prime.one_le, h2p1]; nlinarith
            have h1 : (2 * p - 1) * p ^ k ≤ p ^ 2 * q := Nat.mul_le_mul h2p hpk_le
            have hdiff : e k - p ^ 2 * (p - 1) * q = p ^ 2 * q - (2 * p - 1) * p ^ k := by
              dsimp [e]
              have h2 : p ^ 2 * (p - 1) * q + p ^ 2 * q = p ^ 3 * q := by zify [hp_prime.one_le]; ring
              omega
            rw [hdiff] at hdvd_q
            have hq_dvd_2p : q ∣ (2 * p - 1) * p ^ k :=
              (Nat.dvd_sub_iff_right h1 (dvd_mul_left q _)).mp hdvd_q
            have hp_pow : p ^ (k + 1) ∣ q := by dsimp [q]; exact Nat.pow_dvd_pow p (by omega)
            have hp_k1 : p ^ (k + 1) ∣ (2 * p - 1) * p ^ k := dvd_trans hp_pow hq_dvd_2p
            rw [pow_succ] at hp_k1
            have hp_dvd : p ∣ 2 * p - 1 := by
              exact (mul_dvd_mul_iff_right (pow_ne_zero k hp_prime.ne_zero)).mp
                (by rwa [mul_comm (p ^ k) p] at hp_k1)
            have h1dvd : p ∣ 1 := (Nat.dvd_sub_iff_right (by omega) (dvd_mul_left p 2)).mp hp_dvd
            exact hp_prime.not_dvd_one h1dvd
          let g := (wittX2 p).map (Int.castRingHom (ZMod p))
          change (g.comp (X ^ q)).coeff (e k - p ^ 2 * (p - 1) * q) = 0
          rw [g.as_sum_range_C_mul_X_pow, sum_comp, finsetSum_coeff]
          apply Finset.sum_eq_zero
          intro b _
          simp only [mul_comp, C_comp, X_pow_comp, ← pow_mul, coeff_C_mul, coeff_X_pow]
          rw [if_neg, mul_zero]
          intro heq
          exact hndvd_q ⟨b, by linarith⟩
      · rw [if_neg hle]
    · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))
  have hsplit : ∑ k ∈ Finset.range (N - 2),
      (C_poly ^ p - X ^ (p ^ 2 * (p - 1) * q) * C_poly +
        X ^ (p ^ 2 * (p - 1) * q) *
          ((wittX2 p).map (Int.castRingHom (ZMod p))).comp (X ^ q)).coeff (e k) =
      (∑ k ∈ Finset.range (N - 2),
        (C_poly ^ p - X ^ (p ^ 2 * (p - 1) * q) * C_poly).coeff (e k)) +
      (∑ k ∈ Finset.range (N - 2),
        (X ^ (p ^ 2 * (p - 1) * q) *
          ((wittX2 p).map (Int.castRingHom (ZMod p))).comp (X ^ q)).coeff (e k)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => coeff_add _ _ _
  rw [hsplit, hLHS, hRHS, zero_add] at hsum0
  exact one_ne_zero hsum0

private lemma artin_schreier_factor {p : ℕ} [Fact p.Prime] {F S : Type*} [Field F] [Field S]
    [CharP F p] [Algebra F S] [CharP S p] {c : F} {α : S}
    (hα_eq : α ^ p - α + algebraMap F S c = 0) :
    (X ^ p - X + C c : Polynomial F).map (algebraMap F S) =
      ∏ k : ZMod p, (X - C (α + ZMod.castHom (dvd_refl p) S k)) := by
  have hp_prime : p.Prime := Fact.out
  let f : Polynomial F := X ^ p - X + C c
  have hdeg : f.natDegree = p := by
    dsimp [f]
    have h1 : (X ^ p - X : Polynomial F).natDegree = p := by
      rw [natDegree_sub_eq_left_of_natDegree_lt]
      · exact natDegree_X_pow p
      · rw [natDegree_X, natDegree_X_pow]; exact hp_prime.one_lt
    rw [natDegree_add_eq_left_of_natDegree_lt]
    · exact h1
    · rw [natDegree_C, h1]; exact hp_prime.pos
  have hmonic : f.Monic := by
    dsimp [f]
    have h1 : (X ^ p - X : Polynomial F).Monic := by
      apply Monic.sub_of_left (monic_X_pow p)
      rw [degree_X, degree_X_pow]
      exact_mod_cast hp_prime.one_lt
    apply Monic.add_of_left h1
    have hdeg1 : (X ^ p - X : Polynomial F).degree = p := by
      rw [degree_eq_natDegree h1.ne_zero]
      have : (X ^ p - X : Polynomial F).natDegree = p := by
        rw [natDegree_sub_eq_left_of_natDegree_lt]
        · exact natDegree_X_pow p
        · rw [natDegree_X, natDegree_X_pow]; exact hp_prime.one_lt
      rw [this]
    rw [hdeg1]
    exact lt_of_le_of_lt degree_C_le (by exact_mod_cast hp_prime.pos)
  let zS : ZMod p →+* S := ZMod.castHom (dvd_refl p) S
  have hmem : ∀ k : ZMod p, IsRoot (f.map (algebraMap F S)) (α + zS k) := by
    intro k
    simp only [IsRoot.def, f, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C, eval_add, eval_sub, eval_pow, eval_X, eval_C]
    rw [add_pow_char α (zS k)]
    have hk : (zS k) ^ p = zS k := by rw [← map_pow, ZMod.pow_card]
    rw [hk]
    linear_combination hα_eq
  have hinj : Function.Injective (fun k : ZMod p => α + zS k) := fun k₁ k₂ heq =>
    zS.injective (add_left_cancel heq)
  have hdvd_prod : (∏ k : ZMod p, (X - C (α + zS k))) ∣ f.map (algebraMap F S) := by
    apply Finset.prod_dvd_of_coprime
    · intro k₁ _ k₂ _ hne; exact pairwise_coprime_X_sub_C hinj hne
    · intro k _; exact dvd_iff_isRoot.mpr (hmem k)
  have hmonic_prod : (∏ k : ZMod p, (X - C (α + zS k))).Monic :=
    monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
  have hdeg_prod : (∏ k : ZMod p, (X - C (α + zS k))).natDegree = p := by
    rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
      ZMod.card]
  obtain ⟨q, hq⟩ := hdvd_prod
  have hq_ne : q ≠ 0 := fun h0 => by rw [h0, mul_zero] at hq; exact (hmonic.map _).ne_zero hq
  have hq_deg : q.natDegree = 0 := by
    have := congr_arg natDegree hq
    rw [natDegree_map, hdeg, natDegree_mul hmonic_prod.ne_zero hq_ne, hdeg_prod] at this
    omega
  have hq_lead : q.leadingCoeff = 1 := by
    have := congr_arg leadingCoeff hq
    rw [(hmonic.map _).leadingCoeff, leadingCoeff_mul, hmonic_prod.leadingCoeff, one_mul] at this
    exact this.symm
  have hq1 : q = 1 := by
    rw [leadingCoeff, hq_deg] at hq_lead
    rw [eq_C_of_natDegree_eq_zero hq_deg, hq_lead, map_one]
  rw [hq, hq1, mul_one]

private lemma artin_schreier_irreducible_of_splits {p : ℕ} [Fact p.Prime] {F S : Type*}
    [Field F] [CharP F p] [Field S] [Algebra F S]
    {c : F} (hsplits : ((X ^ p - X + C c : Polynomial F).map (algebraMap F S)).Splits)
    (hno : ∀ y : F, y ^ p - y + c ≠ 0) :
    Irreducible (X ^ p - X + C c : Polynomial F) := by
  have hp_prime : p.Prime := Fact.out
  let f : Polynomial F := X ^ p - X + C c
  have hdeg : f.natDegree = p := by
    dsimp [f]
    have h1 : (X ^ p - X : Polynomial F).natDegree = p := by
      rw [natDegree_sub_eq_left_of_natDegree_lt]
      · exact natDegree_X_pow p
      · rw [natDegree_X, natDegree_X_pow]; exact hp_prime.one_lt
    rw [natDegree_add_eq_left_of_natDegree_lt]
    · exact h1
    · rw [natDegree_C, h1]; exact hp_prime.pos
  have hmonic : f.Monic := by
    dsimp [f]
    have h1 : (X ^ p - X : Polynomial F).Monic := by
      apply Monic.sub_of_left (monic_X_pow p)
      rw [degree_X, degree_X_pow]
      exact_mod_cast hp_prime.one_lt
    apply Monic.add_of_left h1
    have hdeg1 : (X ^ p - X : Polynomial F).degree = p := by
      rw [degree_eq_natDegree h1.ne_zero]
      have : (X ^ p - X : Polynomial F).natDegree = p := by
        rw [natDegree_sub_eq_left_of_natDegree_lt]
        · exact natDegree_X_pow p
        · rw [natDegree_X, natDegree_X_pow]; exact hp_prime.one_lt
      rw [this]
    rw [hdeg1]
    exact lt_of_le_of_lt degree_C_le (by exact_mod_cast hp_prime.pos)
  by_contra hnot
  have hnd : ¬ IsUnit f := by
    intro hu; have := natDegree_eq_zero_of_isUnit hu; rw [hdeg] at this; exact hp_prime.ne_zero this
  rw [irreducible_iff] at hnot
  push Not at hnot
  obtain ⟨g, h, hgh, hgu, hhu⟩ := hnot hnd
  have hg0 : g ≠ 0 := fun hg => by rw [hg, zero_mul] at hgh; exact hmonic.ne_zero hgh
  have hh0 : h ≠ 0 := fun hh => by rw [hh, mul_zero] at hgh; exact hmonic.ne_zero hgh
  have hdeg_add : g.natDegree + h.natDegree = p := by
    rw [← natDegree_mul hg0 hh0, ← hgh, hdeg]
  have hg_pos : 1 ≤ g.natDegree := by
    by_contra h0; push Not at h0
    have hdeg0 : g.natDegree = 0 := by omega
    rw [eq_C_of_natDegree_eq_zero hdeg0] at hgu hg0
    exact hgu (isUnit_C.mpr (IsUnit.mk0 _ (fun hc => hg0 (by rw [hc, map_zero]))))
  have hh_pos : 1 ≤ h.natDegree := by
    by_contra h0; push Not at h0
    have hdeg0 : h.natDegree = 0 := by omega
    rw [eq_C_of_natDegree_eq_zero hdeg0] at hhu hh0
    exact hhu (isUnit_C.mpr (IsUnit.mk0 _ (fun hc => hh0 (by rw [hc, map_zero]))))
  have hg_lt : g.natDegree < p := by omega
  have : CharP S p := charP_of_injective_ringHom (algebraMap F S).injective p
  obtain ⟨α, hα⟩ : ∃ α : S, aeval α f = 0 := by
    have hne : (f.map (algebraMap F S)).roots ≠ 0 := by
      rw [← Multiset.card_pos, ← hsplits.natDegree_eq_card_roots, natDegree_map, hdeg]
      exact hp_prime.pos
    obtain ⟨α, hα⟩ := Multiset.exists_mem_of_ne_zero hne
    rw [mem_roots (Polynomial.map_ne_zero hmonic.ne_zero)] at hα
    exact ⟨α, by rw [aeval_def, eval₂_eq_eval_map]; exact hα⟩
  have hα_eq : α ^ p - α + algebraMap F S c = 0 := by
    simp only [f, map_add, map_sub, map_pow, aeval_X, aeval_C] at hα
    exact hα
  let zS : ZMod p →+* S := ZMod.castHom (dvd_refl p) S
  have hprod : f.map (algebraMap F S) = ∏ k : ZMod p, (X - C (α + zS k)) :=
    artin_schreier_factor hα_eq
  let g1 : Polynomial F := g * C g.leadingCoeff⁻¹
  have hg1_monic : g1.Monic := monic_mul_leadingCoeff_inv hg0
  have hg1_deg : g1.natDegree = g.natDegree := by
    dsimp [g1]; rw [mul_comm, natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr hg0))]
  have hg1_dvd : g1.map (algebraMap F S) ∣ ∏ k : ZMod p, (X - C (α + zS k)) := by
    rw [← hprod]
    have hg1_dvdF : g1 ∣ f := by
      have hmul : g1 * (C g.leadingCoeff * h) = f := by
        calc g1 * (C g.leadingCoeff * h) = (C g.leadingCoeff⁻¹ * C g.leadingCoeff) * (g * h) := by
              dsimp [g1]; ring
          _ = C (g.leadingCoeff⁻¹ * g.leadingCoeff) * f := by rw [← C_mul, ← hgh]
          _ = f := by rw [inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hg0), map_one, one_mul]
      exact ⟨C g.leadingCoeff * h, hmul.symm⟩
    exact (Polynomial.mapRingHom (algebraMap F S)).map_dvd hg1_dvdF
  have hsplits_g1 : (g1.map (algebraMap F S)).Splits :=
    hsplits.of_dvd (Polynomial.map_ne_zero hmonic.ne_zero) (by rwa [hprod])
  have hroots_sub : (g1.map (algebraMap F S)).roots ≤ (∏ k : ZMod p, (X - C (α + zS k))).roots :=
    Polynomial.roots.le_of_dvd (by rw [← hprod]; exact Polynomial.map_ne_zero hmonic.ne_zero) hg1_dvd
  have hsum_roots : (g1.map (algebraMap F S)).roots.sum =
      -(algebraMap F S (g1.coeff (g1.natDegree - 1))) := by
    have h1 := hsplits_g1.nextCoeff_eq_neg_sum_roots_of_monic (hg1_monic.map (algebraMap F S))
    rw [nextCoeff_map (algebraMap F S).injective,
      nextCoeff_of_natDegree_pos (by omega : 0 < g1.natDegree)] at h1
    linear_combination h1
  have hall : ∀ r ∈ (g1.map (algebraMap F S)).roots, ∃ k : ZMod p, r = α + zS k := by
    intro r hr
    have hr' := Multiset.mem_of_le hroots_sub hr
    rw [mem_roots (by rw [← hprod]; exact Polynomial.map_ne_zero hmonic.ne_zero), IsRoot.def,
      eval_prod, Finset.prod_eq_zero_iff] at hr'
    obtain ⟨k, _, hk⟩ := hr'
    simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hk
    exact ⟨k, hk⟩
  have hsum_form : ∃ s : F, (g1.map (algebraMap F S)).roots.sum =
      (g1.natDegree : S) * α + algebraMap F S s := by
    have hcard : (g1.map (algebraMap F S)).roots.card = g1.natDegree := by
      rw [← hsplits_g1.natDegree_eq_card_roots, natDegree_map]
    suffices ∀ m : Multiset S, (∀ r ∈ m, ∃ k : ZMod p, r = α + zS k) →
        ∃ s : F, m.sum = (m.card : S) * α + algebraMap F S s by
      obtain ⟨s, hs⟩ := this _ hall
      rw [hcard] at hs
      exact ⟨s, hs⟩
    intro m hm
    induction m using Multiset.induction with
    | empty => exact ⟨0, by simp⟩
    | cons a t ih =>
      obtain ⟨k, rfl⟩ := hm a (Multiset.mem_cons_self _ _)
      obtain ⟨s, hs⟩ := ih (fun r hr => hm r (Multiset.mem_cons_of_mem hr))
      refine ⟨(k.val : F) + s, ?_⟩
      simp only [Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one,
        map_add, map_natCast, hs]
      have hkcast : zS k = ((k.val : ℕ) : S) := by
        dsimp [zS]
        conv_lhs => rw [← ZMod.natCast_zmod_val k]
        simp
      rw [hkcast]; ring
  obtain ⟨s, hs⟩ := hsum_form
  have hd_ne : (g1.natDegree : F) ≠ 0 := by
    rw [ne_eq, CharP.cast_eq_zero_iff F p, hg1_deg]
    exact Nat.not_dvd_of_pos_of_lt (by omega) hg_lt
  let y : F := (-(g1.coeff (g1.natDegree - 1)) - s) / (g1.natDegree : F)
  have hy_eq : algebraMap F S y = α := by
    have hmul : (g1.natDegree : S) * α = algebraMap F S (-(g1.coeff (g1.natDegree - 1)) - s) := by
      rw [map_sub, map_neg]
      linear_combination -(hsum_roots.symm.trans hs)
    have hd_neS : (g1.natDegree : S) ≠ 0 := by
      have : (g1.natDegree : S) = algebraMap F S (g1.natDegree : F) := by simp
      rw [this]; exact (_root_.map_ne_zero _).mpr hd_ne
    apply mul_left_cancel₀ hd_neS
    dsimp [y]
    rw [map_div₀, show (g1.natDegree : S) = algebraMap F S (g1.natDegree : F) by simp,
      mul_div_cancel₀ _ (by simpa using hd_neS),
      ← show (g1.natDegree : S) = algebraMap F S (g1.natDegree : F) by simp, hmul]
  apply hno y
  apply (algebraMap F S).injective
  simp only [map_add, map_sub, map_pow, map_zero, hy_eq]
  exact hα_eq

private lemma artin_schreier_irreducible {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [CharP F p]
    {c : F} (hno : ∀ y : F, y ^ p - y + c ≠ 0) :
    Irreducible (X ^ p - X + C c : Polynomial F) :=
  artin_schreier_irreducible_of_splits (SplittingField.splits (X ^ p - X + C c : Polynomial F)) hno

private lemma kummer_factor {p : ℕ} [Fact p.Prime] {K S : Type*} [Field K] [Field S] [Algebra K S]
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) {c : K} (hc : c ≠ 0) {α : S}
    (hα_pow : α ^ p = algebraMap K S c) :
    (X ^ p - C c : Polynomial K).map (algebraMap K S) =
      ∏ k ∈ Finset.range p, (X - C ((algebraMap K S ζ) ^ k * α)) := by
  have hp_prime : p.Prime := Fact.out
  let f : Polynomial K := X ^ p - C c
  have hdeg : f.natDegree = p := natDegree_X_pow_sub_C
  have hmonic : f.Monic := monic_X_pow_sub_C c hp_prime.ne_zero
  have hα_ne : α ≠ 0 := by
    intro h0; rw [h0, zero_pow hp_prime.ne_zero] at hα_pow
    exact (_root_.map_ne_zero _).mpr hc hα_pow.symm
  have hζS : IsPrimitiveRoot (algebraMap K S ζ) p := hζ.map_of_injective (algebraMap K S).injective
  have hmem : ∀ k ∈ Finset.range p, IsRoot (f.map (algebraMap K S)) ((algebraMap K S ζ) ^ k * α) := by
    intro k _
    simp only [IsRoot.def, f, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C, eval_sub, eval_pow, eval_X, eval_C, mul_pow, hα_pow]
    rw [← pow_mul, mul_comm k p, pow_mul, hζS.pow_eq_one, one_pow, one_mul, sub_self]
  have hinj : Set.InjOn (fun k : ℕ => (algebraMap K S ζ) ^ k * α) (Finset.range p : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ heq
    exact hζS.pow_inj (Finset.mem_range.mp (Finset.mem_coe.mp hk₁))
      (Finset.mem_range.mp (Finset.mem_coe.mp hk₂)) (mul_right_cancel₀ hα_ne heq)
  have hdvd_p : (∏ k ∈ Finset.range p, (X - C ((algebraMap K S ζ) ^ k * α))) ∣ f.map (algebraMap K S) := by
    apply Finset.prod_dvd_of_coprime
    · intro k₁ hk₁ k₂ hk₂ hne
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (IsUnit.mk0 _ (sub_ne_zero.mpr (fun h => hne (hinj (Finset.mem_coe.mpr hk₁) (Finset.mem_coe.mpr hk₂) h))))
    · intro k hk; exact dvd_iff_isRoot.mpr (hmem k hk)
  have hmonic_p : (∏ k ∈ Finset.range p, (X - C ((algebraMap K S ζ) ^ k * α))).Monic :=
    monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
  have hdeg_p : (∏ k ∈ Finset.range p, (X - C ((algebraMap K S ζ) ^ k * α))).natDegree = p := by
    rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  obtain ⟨q, hq⟩ := hdvd_p
  have hq_ne : q ≠ 0 := fun h0 => by rw [h0, mul_zero] at hq; exact (hmonic.map _).ne_zero hq
  have hq_deg : q.natDegree = 0 := by
    have := congr_arg natDegree hq
    rw [natDegree_map, hdeg, natDegree_mul hmonic_p.ne_zero hq_ne, hdeg_p] at this
    omega
  have hq_lead : q.leadingCoeff = 1 := by
    have := congr_arg leadingCoeff hq
    rw [(hmonic.map _).leadingCoeff, leadingCoeff_mul, hmonic_p.leadingCoeff, one_mul] at this
    exact this.symm
  have hq1 : q = 1 := by
    rw [leadingCoeff, hq_deg] at hq_lead
    rw [eq_C_of_natDegree_eq_zero hq_deg, hq_lead, map_one]
  rw [hq, hq1, mul_one]

private lemma kummer_extract_power {p : ℕ} [Fact p.Prime] {K S : Type*} [Field K] [Field S]
    [Algebra K S] {ζ : K} (hζ : IsPrimitiveRoot ζ p) {c : K} (hc : c ≠ 0) {α : S}
    (hα_pow : α ^ p = algebraMap K S c) {g1 : Polynomial K} (hg1_monic : g1.Monic)
    (hg1_dvd : g1.map (algebraMap K S) ∣ (X ^ p - C c : Polynomial K).map (algebraMap K S))
    (hsplits : ((X ^ p - C c : Polynomial K).map (algebraMap K S)).Splits) :
    ∃ w : K, w ^ p = c ^ g1.natDegree := by
  have hp_prime : p.Prime := Fact.out
  let f : Polynomial K := X ^ p - C c
  have hmonic : f.Monic := monic_X_pow_sub_C c hp_prime.ne_zero
  have hprod : f.map (algebraMap K S) = ∏ k ∈ Finset.range p, (X - C ((algebraMap K S ζ) ^ k * α)) :=
    kummer_factor hζ hc hα_pow
  have hsplits_g1 : (g1.map (algebraMap K S)).Splits :=
    hsplits.of_dvd (Polynomial.map_ne_zero hmonic.ne_zero) hg1_dvd
  have hroots_sub : (g1.map (algebraMap K S)).roots ≤
      (∏ k ∈ Finset.range p, (X - C ((algebraMap K S ζ) ^ k * α))).roots :=
    Polynomial.roots.le_of_dvd (by rw [← hprod]; exact (hmonic.map _).ne_zero)
      (by rw [← hprod]; exact hg1_dvd)
  have hall : ∀ r ∈ (g1.map (algebraMap K S)).roots, ∃ k : ℕ, r = (algebraMap K S ζ) ^ k * α := by
    intro r hr
    have hr' := Multiset.mem_of_le hroots_sub hr
    rw [mem_roots (by rw [← hprod]; exact (hmonic.map _).ne_zero), IsRoot.def,
      eval_prod, Finset.prod_eq_zero_iff] at hr'
    obtain ⟨k, _, hk⟩ := hr'
    simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hk
    exact ⟨k, hk⟩
  have hprod_roots : ∃ e : ℕ, (g1.map (algebraMap K S)).roots.prod =
      (algebraMap K S ζ) ^ e * α ^ g1.natDegree := by
    have hcard : (g1.map (algebraMap K S)).roots.card = g1.natDegree := by
      rw [← hsplits_g1.natDegree_eq_card_roots, natDegree_map]
    suffices ∀ m : Multiset S, (∀ r ∈ m, ∃ k : ℕ, r = (algebraMap K S ζ) ^ k * α) →
        ∃ e : ℕ, m.prod = (algebraMap K S ζ) ^ e * α ^ m.card by
      obtain ⟨e, he⟩ := this _ hall
      rw [hcard] at he
      exact ⟨e, he⟩
    intro m hm
    induction m using Multiset.induction with
    | empty => exact ⟨0, by simp⟩
    | cons x s ih =>
      obtain ⟨k, rfl⟩ := hm x (Multiset.mem_cons_self _ _)
      obtain ⟨e, he⟩ := ih (fun r hr => hm r (Multiset.mem_cons_of_mem hr))
      refine ⟨k + e, ?_⟩
      simp only [Multiset.prod_cons, Multiset.card_cons, he, pow_add, pow_succ]
      ring
  obtain ⟨e, he⟩ := hprod_roots
  have hconst : algebraMap K S (g1.coeff 0) =
      (-1 : S) ^ g1.natDegree * ((algebraMap K S ζ) ^ e * α ^ g1.natDegree) := by
    have h1 := hsplits_g1.coeff_zero_eq_prod_roots_of_monic (hg1_monic.map (algebraMap K S))
    rw [coeff_map, natDegree_map, he] at h1
    exact h1
  let d := g1.natDegree
  let w : K := (-1) ^ d * g1.coeff 0 / ζ ^ e
  have hζ_ne : ζ ≠ 0 := hζ.ne_zero hp_prime.ne_zero
  have hw_eq : algebraMap K S w = α ^ d := by
    dsimp [w]
    rw [map_div₀, map_mul, map_pow, map_neg, map_one, map_pow,
      div_eq_iff (pow_ne_zero e ((_root_.map_ne_zero _).mpr hζ_ne)), hconst]
    have hneg : ((-1 : S) ^ d) * ((-1 : S) ^ d) = 1 := by rw [← mul_pow]; simp
    change ((-1 : S) ^ d) * ((-1 : S) ^ d * ((algebraMap K S ζ) ^ e * α ^ d)) = α ^ d * (algebraMap K S ζ) ^ e
    linear_combination ((algebraMap K S ζ) ^ e * α ^ d) * hneg
  refine ⟨w, ?_⟩
  apply (algebraMap K S).injective
  rw [map_pow, hw_eq, ← pow_mul, mul_comm d p, pow_mul, hα_pow, map_pow]

private lemma kummer_irreducible_of_splits {p : ℕ} [Fact p.Prime] {K S : Type*}
    [Field K] [Field S] [Algebra K S]
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) {c : K} (hc : c ≠ 0)
    (hsplits : ((X ^ p - C c : Polynomial K).map (algebraMap K S)).Splits)
    (hno : ∀ y : K, y ^ p ≠ c) :
    Irreducible (X ^ p - C c : Polynomial K) := by
  have hp_prime : p.Prime := Fact.out
  let f : Polynomial K := X ^ p - C c
  have hdeg : f.natDegree = p := natDegree_X_pow_sub_C
  have hmonic : f.Monic := monic_X_pow_sub_C c hp_prime.ne_zero
  by_contra hnot
  have hnd : ¬ IsUnit f := by
    intro hu; have := natDegree_eq_zero_of_isUnit hu; rw [hdeg] at this; exact hp_prime.ne_zero this
  rw [irreducible_iff] at hnot
  push Not at hnot
  obtain ⟨g, h, hgh, hgu, hhu⟩ := hnot hnd
  have hg0 : g ≠ 0 := fun hg => by rw [hg, zero_mul] at hgh; exact hmonic.ne_zero hgh
  have hh0 : h ≠ 0 := fun hh => by rw [hh, mul_zero] at hgh; exact hmonic.ne_zero hgh
  have hdeg_add : g.natDegree + h.natDegree = p := by
    rw [← natDegree_mul hg0 hh0, ← hgh, hdeg]
  have hg_pos : 1 ≤ g.natDegree := by
    by_contra h0; push Not at h0
    have hdeg0 : g.natDegree = 0 := by omega
    rw [eq_C_of_natDegree_eq_zero hdeg0] at hgu hg0
    exact hgu (isUnit_C.mpr (IsUnit.mk0 _ (fun h0' => hg0 (by rw [h0', map_zero]))))
  have hh_pos : 1 ≤ h.natDegree := by
    by_contra h0; push Not at h0
    have hdeg0 : h.natDegree = 0 := by omega
    rw [eq_C_of_natDegree_eq_zero hdeg0] at hhu hh0
    exact hhu (isUnit_C.mpr (IsUnit.mk0 _ (fun h0' => hh0 (by rw [h0', map_zero]))))
  have hg_lt : g.natDegree < p := by omega
  obtain ⟨α, hα⟩ : ∃ α : S, aeval α f = 0 := by
    have hne : (f.map (algebraMap K S)).roots ≠ 0 := by
      rw [← Multiset.card_pos, ← hsplits.natDegree_eq_card_roots, natDegree_map, hdeg]
      exact hp_prime.pos
    obtain ⟨α, hα⟩ := Multiset.exists_mem_of_ne_zero hne
    rw [mem_roots (Polynomial.map_ne_zero hmonic.ne_zero)] at hα
    exact ⟨α, by rw [aeval_def, eval₂_eq_eval_map]; exact hα⟩
  have hα_pow : α ^ p = algebraMap K S c := by
    simp only [f, map_sub, map_pow, aeval_X, aeval_C] at hα
    exact sub_eq_zero.mp hα
  let g1 : Polynomial K := g * C g.leadingCoeff⁻¹
  have hg1_monic : g1.Monic := monic_mul_leadingCoeff_inv hg0
  have hg1_deg : g1.natDegree = g.natDegree := by
    dsimp [g1]; rw [mul_comm, natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr hg0))]
  have hg1_dvd : g1.map (algebraMap K S) ∣ f.map (algebraMap K S) := by
    have hg1_dvdK : g1 ∣ f := by
      have hmul : g1 * (C g.leadingCoeff * h) = f := by
        calc g1 * (C g.leadingCoeff * h) = (C g.leadingCoeff⁻¹ * C g.leadingCoeff) * (g * h) := by
              dsimp [g1]; ring
          _ = C (g.leadingCoeff⁻¹ * g.leadingCoeff) * f := by rw [← C_mul, ← hgh]
          _ = f := by rw [inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hg0), map_one, one_mul]
      exact ⟨C g.leadingCoeff * h, hmul.symm⟩
    exact (Polynomial.mapRingHom (algebraMap K S)).map_dvd hg1_dvdK
  obtain ⟨w, hw_pow⟩ := kummer_extract_power hζ hc hα_pow hg1_monic hg1_dvd hsplits
  let d := g1.natDegree
  have hd_pos : 0 < d := by dsimp [d]; omega
  have hd_lt : d < p := by dsimp [d]; omega
  have hcop : Nat.gcd p d = 1 :=
    hp_prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd_pos hd_lt)
  have hbez : (1 : ℤ) = (p : ℤ) * Nat.gcdA p d + (d : ℤ) * Nat.gcdB p d := by
    have h1 := Nat.gcd_eq_gcd_ab p d
    rw [hcop, Nat.cast_one] at h1
    exact h1
  let a : ℤ := Nat.gcdB p d
  let b : ℤ := Nat.gcdA p d
  have hw_ne : w ≠ 0 := by
    intro h0; rw [h0, zero_pow hp_prime.ne_zero] at hw_pow
    exact pow_ne_zero d hc hw_pow.symm
  let wu : Kˣ := Units.mk0 w hw_ne
  let cu : Kˣ := Units.mk0 c hc
  have hwu_pow : wu ^ p = cu ^ d := Units.ext (by
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
    exact hw_pow)
  let yu : Kˣ := wu ^ a * cu ^ b
  have hyu_pow : yu ^ p = cu := by
    dsimp [yu]
    rw [mul_pow, ← zpow_natCast (wu ^ a), ← zpow_mul, mul_comm a (p : ℤ), zpow_mul,
        zpow_natCast, hwu_pow, ← zpow_natCast (cu ^ b), ← zpow_mul,
        ← zpow_natCast cu d, ← zpow_mul, ← zpow_add]
    have hexp : (d : ℤ) * a + b * (p : ℤ) = 1 := by dsimp [a, b]; linarith
    rw [hexp, zpow_one]
  exact hno (yu : K) (by rw [← Units.val_pow_eq_pow_val, hyu_pow]; rfl)

private lemma kummer_irreducible {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) {c : K} (hc : c ≠ 0)
    (hno : ∀ y : K, y ^ p ≠ c) :
    Irreducible (X ^ p - C c : Polynomial K) :=
  kummer_irreducible_of_splits hζ hc (SplittingField.splits (X ^ p - C c : Polynomial K)) hno

end WittAndPolys

section Part1

private lemma part1_main :
    ∀ (p : ℕ) [Fact p.Prime]
      (K : Type) [NormedField K] [CharZero K] [NormedAlgebra ℚ_[p] K]
      [IsUltrametricDist K] [CompleteSpace K]
      (L : Type) [NormedField L] [NormedAlgebra K L] [CompleteSpace L]
      (A B : Type) [CommRing A] [IsDomain A] [ValuationRing A] [CharZero A]
      [CommRing B] [IsDomain B] [ValuationRing B] [CharZero B]
      (_hensel : HenselianLocalRing B) [CharP (IsLocalRing.ResidueField B) p]
      [Algebra A K] [IsFractionRing A K] [Algebra B L] [IsFractionRing B L]
      (_integersK : ∀ x : K, x ∈ Set.range (algebraMap A K) ↔ ‖x‖ ≤ 1)
      (_integersL : ∀ x : L, x ∈ Set.range (algebraMap B L) ↔ ‖x‖ ≤ 1)
      [Fact (¬ IsUnit (p : A))] [Fact (¬ IsUnit (p : B))]
      [IsAdicComplete (Ideal.span {(p : A)}) A]
      (i : A →+* B) (_incl : ∀ x, algebraMap B L (i x) = algebraMap K L (algebraMap A K x))
      (ζ : B) (_primitive : IsPrimitiveRoot ζ p)
      (_cyclotomic : IntermediateField.adjoin K ({algebraMap B L ζ} : Set L) = ⊤)
      (r : ℕ → A) (_start : r 0 = p) (hr : ∀ n, r (n + 1) ^ p = r n)
      (_dense : ∀ (x : K) (ε : ℝ), 0 < ε → ∃ (n : ℕ) (c : ℕ → ℚ_[p]),
        ‖x - ∑ j ∈ Finset.range (p ^ n),
          algebraMap ℚ_[p] K (c j) * algebraMap A K (r n) ^ j‖ < ε)
      (F E : Type) [Field F] [Field E] [Algebra F E]
      [Algebra (PreTilt A p) F] [IsFractionRing (PreTilt A p) F]
      [Algebra (PreTilt B p) E] [IsFractionRing (PreTilt B p) E]
      (_tiltIncl : ∀ x, algebraMap F E (algebraMap (PreTilt A p) F x) =
        algebraMap (PreTilt B p) E (tiltMap p i x))
      (_tiltDegree : Module.finrank F E = Module.finrank K L),
      let t := algebraMap (PreTilt A p) F (reduceTower p r hr)
      ∃ b : PreTilt B p, b ^ (p - 1) = -tiltMap p i (reduceTower p r hr) ∧
        let a := algebraMap (PreTilt B p) E b
        Module.finrank F E = p - 1 ∧
          IntermediateField.adjoin F ({a} : Set E) = ⊤ ∧
          minpoly F a = X ^ (p - 1) + C t := by
  intro p hp K _ _ _ _ _ L _ _ _ A B _ _ _ _ _ _ _ _ _hensel _ _ _ _ _
    _integersK _integersL _ _ _ i _incl ζ _primitive _cyclotomic r _start hr _dense
    F E _ _ _ _ _ _ _ _tiltIncl _tiltDegree
  have hp_prime : p.Prime := Fact.out
  haveI : IsDomain (PreTilt A p) := preTilt_isDomain
  haveI : CharP F p := charP_of_injective_ringHom (IsFractionRing.injective (PreTilt A p) F) p
  haveI : CharP E p := charP_of_injective_ringHom (algebraMap F E).injective p
  by_cases hp2 : p = 2
  · subst hp2
    have hζ_neg : ζ = -1 := by
      have hsq : (ζ - 1) * (ζ + 1) = 0 := by
        have h1 : ζ ^ 2 = 1 := _primitive.pow_eq_one
        linear_combination h1
      rcases mul_eq_zero.mp hsq with h | h
      · exfalso; exact _primitive.ne_one (by norm_num) (sub_eq_zero.mp h)
      · exact eq_neg_of_add_eq_zero_left h
    have hKL_one : Module.finrank K L = 1 := by
      have hbot : IntermediateField.adjoin K ({algebraMap B L ζ} : Set L) = ⊥ := by
        rw [hζ_neg, map_neg, map_one, IntermediateField.adjoin_eq_bot_iff]
        intro x hx; rw [Set.mem_singleton_iff] at hx; rw [hx]; exact neg_mem (one_mem _)
      rw [_cyclotomic] at hbot
      exact IntermediateField.bot_eq_top_iff_finrank_eq_one.mp hbot.symm
    have hFE_one : Module.finrank F E = 1 := by rw [_tiltDegree, hKL_one]
    refine ⟨-tiltMap 2 i (reduceTower 2 r hr), by simp, hFE_one, ?_, ?_⟩
    · have hbot_top : (⊥ : IntermediateField F E) = ⊤ :=
        IntermediateField.bot_eq_top_iff_finrank_eq_one.mpr hFE_one
      exact eq_top_iff.mpr (hbot_top ▸ bot_le)
    · have ha_eq : algebraMap (PreTilt B 2) E (-tiltMap 2 i (reduceTower 2 r hr)) =
          algebraMap F E (-algebraMap (PreTilt A 2) F (reduceTower 2 r hr)) := by
        rw [map_neg, map_neg, _tiltIncl]
      rw [ha_eq, minpoly.eq_X_sub_C_of_algebraMap_inj _ (algebraMap F E).injective]
      simp [sub_neg_eq_add]
  · have hp3 : 3 ≤ p := by have := hp_prime.two_le; omega
    have hodd : Odd p := hp_prime.odd_of_ne_two hp2
    have hp_pos_R : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
    have hp_gt1_R : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.one_lt
    have hr_norm : ∀ n : ℕ, ‖algebraMap A K (r n)‖ ^ (p ^ n) = (p : ℝ)⁻¹ := by
      intro n
      induction n with
      | zero => simp [_start, norm_natCast_p]
      | succ n ih => rw [pow_succ', pow_mul, ← norm_pow, ← map_pow, hr n, ih]
    have hvalK : ∀ x : K, x ≠ 0 → ∃ (n : ℕ) (k : ℤ), ‖x‖ ^ (p ^ n) = (p : ℝ) ^ k := by
      intro x hx
      obtain ⟨n, c, hc⟩ := _dense x ‖x‖ (norm_pos_iff.mpr hx)
      let s : K := ∑ j ∈ Finset.range (p ^ n),
        algebraMap ℚ_[p] K (c j) * algebraMap A K (r n) ^ j
      have hs_norm : ‖s‖ = ‖x‖ := by
        have hsub : ‖x - s‖ < ‖x‖ := hc
        have hx_eq : x = (x - s) + s := by ring
        have hne : ‖x - s‖ ≠ ‖s‖ := by
          intro heq
          have hle : ‖x‖ ≤ max ‖x - s‖ ‖s‖ := by
            conv_lhs => rw [hx_eq]
            exact norm_add_le_max_of_integers _integersK _ _
          rw [heq, max_self] at hle; linarith
        have hmax := norm_add_eq_max_of_ne _integersK hne
        rw [← hx_eq] at hmax
        rcases lt_or_gt_of_ne hne with h | h
        · rw [max_eq_right h.le] at hmax; exact hmax.symm
        · rw [max_eq_left h.le] at hmax; linarith
      have hs_ne : s ≠ 0 := by
        intro hs0; rw [hs0, norm_zero] at hs_norm; exact hx (norm_eq_zero.mp hs_norm.symm)
      have hterm_ne : ∃ j ∈ Finset.range (p ^ n),
          algebraMap ℚ_[p] K (c j) * algebraMap A K (r n) ^ j ≠ 0 := by
        by_contra hall; push Not at hall; exact hs_ne (Finset.sum_eq_zero hall)
      have hpair : ∀ j₁ ∈ Finset.range (p ^ n), ∀ j₂ ∈ Finset.range (p ^ n),
          algebraMap ℚ_[p] K (c j₁) * algebraMap A K (r n) ^ j₁ ≠ 0 →
          algebraMap ℚ_[p] K (c j₂) * algebraMap A K (r n) ^ j₂ ≠ 0 →
          ‖algebraMap ℚ_[p] K (c j₁) * algebraMap A K (r n) ^ j₁‖ =
          ‖algebraMap ℚ_[p] K (c j₂) * algebraMap A K (r n) ^ j₂‖ → j₁ = j₂ := by
        intro j₁ hj₁ j₂ hj₂ hne₁ hne₂ heq
        rw [Finset.mem_range] at hj₁ hj₂
        have hc₁ : c j₁ ≠ 0 := fun h => hne₁ (by simp [h])
        have hc₂ : c j₂ ≠ 0 := fun h => hne₂ (by simp [h])
        have hpow_eq := congr_arg (fun y : ℝ => y ^ (p ^ n)) heq
        simp only [norm_mul, norm_pow, mul_pow, norm_algebraMap_eq,
          Padic.norm_eq_zpow_neg_valuation hc₁, Padic.norm_eq_zpow_neg_valuation hc₂] at hpow_eq
        rw [← pow_mul, mul_comm j₁, pow_mul, hr_norm n,
            ← pow_mul, mul_comm j₂, pow_mul, hr_norm n] at hpow_eq
        rw [← zpow_natCast ((p : ℝ) ^ _), ← zpow_mul,
            ← zpow_natCast ((p : ℝ) ^ _), ← zpow_mul,
            ← zpow_neg_one (p : ℝ), ← zpow_natCast ((p : ℝ) ^ (-1 : ℤ)), ← zpow_mul,
            ← zpow_natCast ((p : ℝ) ^ (-1 : ℤ)), ← zpow_mul,
            ← zpow_add₀ hp_pos_R.ne', ← zpow_add₀ hp_pos_R.ne'] at hpow_eq
        have hexp := StrictMono.injective (zpow_right_strictMono₀ hp_gt1_R) hpow_eq
        have hdiv : ((p ^ n : ℕ) : ℤ) ∣ (j₁ : ℤ) - (j₂ : ℤ) :=
          ⟨-(c j₁).valuation - -(c j₂).valuation, by linarith⟩
        have hlt1 : ((j₁ : ℤ) - (j₂ : ℤ)).natAbs < p ^ n := by omega
        have h0 : ((j₁ : ℤ) - (j₂ : ℤ)).natAbs = 0 :=
          Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd.mp hdiv) hlt1
        omega
      obtain ⟨j₀, hj₀, hne₀, hs_eq, _⟩ := norm_sum_eq_max_of_pairwise_ne _integersK
        (Finset.range (p ^ n)) (fun j => algebraMap ℚ_[p] K (c j) * algebraMap A K (r n) ^ j)
        hpair hterm_ne
      have hc₀ : c j₀ ≠ 0 := fun h => hne₀ (by simp [h])
      refine ⟨n, -(c j₀).valuation * (p ^ n : ℕ) + (-1 : ℤ) * (j₀ : ℕ), ?_⟩
      rw [← hs_norm, hs_eq, norm_mul, norm_pow, mul_pow, norm_algebraMap_eq,
        Padic.norm_eq_zpow_neg_valuation hc₀, ← pow_mul, mul_comm j₀, pow_mul, hr_norm n,
        ← zpow_natCast ((p : ℝ) ^ _), ← zpow_mul,
        ← zpow_neg_one (p : ℝ), ← zpow_natCast ((p : ℝ) ^ (-1 : ℤ)), ← zpow_mul,
        ← zpow_add₀ hp_pos_R.ne']
    have hpi_exists : ∃ π : B, π ^ (p - 1) = -(p : B) := by
      let u₀ : B := ζ - 1
      have hu_poly : u₀ ^ (p - 1) + (p : B) * (1 + u₀ *
          ∑ k ∈ Finset.Ico 2 p, ((p.choose k / p : ℕ) : B) * u₀ ^ (k - 2)) = 0 := by
        have hbin : (1 + u₀) ^ p - 1 = ∑ k ∈ Finset.Ico 1 (p + 1), (p.choose k : B) * u₀ ^ k := by
          rw [add_comm (1 : B) u₀, add_pow, ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos p)]
          simp only [pow_zero, one_pow, Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul,
            add_sub_cancel_left]
          refine Finset.sum_congr rfl fun k _ => by ring
        have h1u : 1 + u₀ = ζ := by dsimp [u₀]; ring
        have hu_ne : u₀ ≠ 0 := sub_ne_zero.mpr (_primitive.ne_one hp_prime.one_lt)
        have hmul0 : u₀ * (u₀ ^ (p - 1) + (p : B) * (1 + u₀ *
            ∑ k ∈ Finset.Ico 2 p, ((p.choose k / p : ℕ) : B) * u₀ ^ (k - 2))) = 0 := by
          have hstep : u₀ * (u₀ ^ (p - 1) + (p : B) * (1 + u₀ *
              ∑ k ∈ Finset.Ico 2 p, ((p.choose k / p : ℕ) : B) * u₀ ^ (k - 2))) =
              ∑ k ∈ Finset.Ico 1 (p + 1), (p.choose k : B) * u₀ ^ k := by
            rw [Finset.sum_Ico_succ_top hp_prime.one_le, Nat.choose_self, Nat.cast_one, one_mul,
              Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < p), Nat.choose_one_right, pow_one]
            rw [mul_add, ← pow_succ', Nat.sub_add_cancel hp_prime.one_le, mul_add, mul_one, mul_add,
              Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            have hcongr : ∀ k ∈ Finset.Ico 2 p,
                u₀ * ((p : B) * (u₀ * (((p.choose k / p : ℕ) : B) * u₀ ^ (k - 2)))) =
                (p.choose k : B) * u₀ ^ k := by
              intro k hk
              have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
              have hkp : k < p := (Finset.mem_Ico.mp hk).2
              have hdvd : p ∣ p.choose k := hp_prime.dvd_choose_self (by omega) hkp
              have hmul_p : (p : B) * ((p.choose k / p : ℕ) : B) = (p.choose k : B) := by
                rw [← Nat.cast_mul, Nat.mul_div_cancel' hdvd]
              have hpow : u₀ * (u₀ * u₀ ^ (k - 2)) = u₀ ^ k := by
                rw [← pow_succ', ← pow_succ', show k - 2 + 1 + 1 = k by omega]
              calc u₀ * ((p : B) * (u₀ * (((p.choose k / p : ℕ) : B) * u₀ ^ (k - 2))))
                  = ((p : B) * ((p.choose k / p : ℕ) : B)) * (u₀ * (u₀ * u₀ ^ (k - 2))) := by ring
                _ = (p.choose k : B) * u₀ ^ k := by rw [hmul_p, hpow]
            rw [Finset.sum_congr rfl hcongr]; ring
          rw [hstep, ← hbin, h1u, _primitive.pow_eq_one, sub_self]
        exact (mul_eq_zero.mp hmul0).resolve_left hu_ne
      let q : B := ∑ k ∈ Finset.Ico 2 p, ((p.choose k / p : ℕ) : B) * u₀ ^ (k - 2)
      let unit_el : B := 1 + u₀ * q
      have hu_mem : u₀ ∈ IsLocalRing.maximalIdeal B := by
        have hp_mem : (p : B) ∈ IsLocalRing.maximalIdeal B :=
          (IsLocalRing.mem_maximalIdeal (p : B)).mpr (Fact.out : ¬ IsUnit (p : B))
        have hupow : u₀ ^ (p - 1) ∈ IsLocalRing.maximalIdeal B := by
          have : u₀ ^ (p - 1) = -(p : B) * unit_el := by dsimp [unit_el, q]; linear_combination hu_poly
          rw [this]; exact Ideal.mul_mem_right _ _ ((IsLocalRing.maximalIdeal B).neg_mem hp_mem)
        exact (IsLocalRing.maximalIdeal.isMaximal B).isPrime.mem_of_pow_mem (p - 1) hupow
      have hunit : IsUnit unit_el := by
        rw [← IsLocalRing.notMem_maximalIdeal]
        intro hmem
        have h1 : (1 : B) ∈ IsLocalRing.maximalIdeal B := by
          have : (1 : B) = unit_el - u₀ * q := by dsimp [unit_el]; ring
          rw [this]; exact Ideal.sub_mem _ hmem (Ideal.mul_mem_right _ _ hu_mem)
        exact (IsLocalRing.maximalIdeal.isMaximal B).ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
      obtain ⟨w_unit, hw_eq⟩ := hunit
      let w : B := ↑(w_unit⁻¹)
      have hw_mul : unit_el * w = 1 := by dsimp [w]; rw [← hw_eq]; exact Units.mul_inv w_unit
      have hw_sub : 1 - w ∈ IsLocalRing.maximalIdeal B := by
        have : 1 - w = u₀ * (q * w) := by
          have h1 : (1 + u₀ * q) * w = 1 := hw_mul
          linear_combination -h1
        rw [this]; exact Ideal.mul_mem_right _ _ hu_mem
      have hpm1_unit : IsUnit (((p - 1 : ℕ) : B)) := by
        rw [← IsLocalRing.residue_ne_zero_iff_isUnit, map_natCast, ne_eq,
          CharP.cast_eq_zero_iff (IsLocalRing.ResidueField B) p]
        exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
      have hmonic : (X ^ (p - 1) - C w : Polynomial B).Monic := monic_X_pow_sub_C w (by omega)
      have heval : (X ^ (p - 1) - C w : Polynomial B).eval 1 ∈ IsLocalRing.maximalIdeal B := by
        simpa [eval_sub, eval_pow, eval_X, eval_C] using hw_sub
      have hderiv : IsUnit ((X ^ (p - 1) - C w : Polynomial B).derivative.eval 1) := by
        simp only [derivative_sub, derivative_X_pow, derivative_C, sub_zero, eval_mul, eval_C,
          eval_pow, eval_X, one_pow, mul_one]
        exact hpm1_unit
      obtain ⟨v, hv_root, _⟩ := _hensel.is_henselian (X ^ (p - 1) - C w) hmonic 1 heval hderiv
      have hv_pow : v ^ (p - 1) = w := by
        rw [IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hv_root; exact hv_root
      refine ⟨u₀ * v, ?_⟩
      rw [mul_pow, hv_pow]
      have h1 : u₀ ^ (p - 1) = -(p : B) * unit_el := by dsimp [unit_el, q]; linear_combination hu_poly
      rw [h1, mul_assoc, hw_mul, mul_one]
    obtain ⟨π, hπ⟩ := hpi_exists
    have hr_ne : ∀ n : ℕ, algebraMap B L (i (r n)) ≠ 0 := by
      intro n h0
      rw [_incl] at h0
      have h1 : algebraMap A K (r n) = 0 := (algebraMap K L).injective (by rwa [map_zero])
      have h2 := hr_norm n
      rw [h1, norm_zero, zero_pow (pow_ne_zero n hp_prime.ne_zero)] at h2
      exact (inv_ne_zero hp_pos_R.ne') h2.symm
    let s : ℕ → L := Nat.rec (algebraMap B L π) (fun n sn => sn / (-algebraMap B L (i (r (n + 1)))))
    have hs_pow_pm1 : ∀ n : ℕ, s n ^ (p - 1) = -algebraMap B L (i (r n)) := by
      intro n
      induction n with
      | zero =>
        change (algebraMap B L π) ^ (p - 1) = -algebraMap B L (i (r 0))
        rw [← map_pow, hπ, _start, map_neg, map_natCast, map_natCast, map_natCast]
      | succ n ih =>
        change (s n / (-algebraMap B L (i (r (n + 1))))) ^ (p - 1) = -algebraMap B L (i (r (n + 1)))
        have hne : -algebraMap B L (i (r (n + 1))) ≠ 0 := neg_ne_zero.mpr (hr_ne (n + 1))
        rw [div_pow, ih]
        have hpow_r : (-algebraMap B L (i (r (n + 1)))) ^ p = -algebraMap B L (i (r n)) := by
          rw [hodd.neg_pow, ← map_pow, ← map_pow, hr n]
        have hp1 : (-algebraMap B L (i (r (n + 1)))) ^ p =
            (-algebraMap B L (i (r (n + 1)))) ^ (p - 1) * (-algebraMap B L (i (r (n + 1)))) := by
          rw [← pow_succ, Nat.sub_add_cancel hp_prime.one_le]
        rw [← hpow_r, hp1, mul_div_cancel_left₀ _ (pow_ne_zero (p - 1) hne)]
    have hs_step : ∀ n : ℕ, s (n + 1) ^ p = s n := by
      intro n
      change (s n / (-algebraMap B L (i (r (n + 1))))) ^ p = s n
      have hpow_r : (-algebraMap B L (i (r (n + 1)))) ^ p = -algebraMap B L (i (r n)) := by
        rw [hodd.neg_pow, ← map_pow, ← map_pow, hr n]
      have hp1 : s n ^ p = s n ^ (p - 1) * s n := by
        rw [← pow_succ, Nat.sub_add_cancel hp_prime.one_le]
      rw [div_pow, hpow_r, hp1, hs_pow_pm1 n, mul_div_cancel_left₀ _ (neg_ne_zero.mpr (hr_ne n))]
    have hs_int : ∀ n : ℕ, s n ∈ Set.range (algebraMap B L) := by
      intro n
      rw [_integersL]
      have h1 : ‖s n‖ ^ (p - 1) ≤ 1 := by
        rw [← norm_pow, hs_pow_pm1 n, norm_neg, _incl, norm_algebraMap_eq]
        exact (_integersK _).mp ⟨r n, rfl⟩
      by_contra hgt; push Not at hgt
      have : (1 : ℝ) < ‖s n‖ ^ (p - 1) := one_lt_pow₀ hgt (by omega)
      linarith
    choose bLift hbLift using hs_int
    have hbLift_step : ∀ n : ℕ, bLift (n + 1) ^ p = bLift n := fun n =>
      IsFractionRing.injective B L (by rw [map_pow, hbLift, hbLift, hs_step])
    have hbLift_pm1 : ∀ n : ℕ, bLift n ^ (p - 1) = -i (r n) := fun n =>
      IsFractionRing.injective B L (by rw [map_pow, hbLift, map_neg, hs_pow_pm1])
    let b : PreTilt B p := reduceTower p bLift hbLift_step
    have hb_eq : b ^ (p - 1) = -tiltMap p i (reduceTower p r hr) := by
      apply Perfection.ext; intro n
      change (Ideal.Quotient.mk (Ideal.span {(p : B)}) (bLift n)) ^ (p - 1) =
        -(Ideal.Quotient.mk (Ideal.span {(p : B)}) (i (r n)))
      rw [← map_pow, ← map_neg, hbLift_pm1 n]
    have hζ_int : IsIntegral K (algebraMap B L ζ) := by
      refine ⟨∑ k ∈ Finset.range p, X ^ k, ?_, ?_⟩
      · have hdeg : (∑ k ∈ Finset.range p, (X : Polynomial K) ^ k).natDegree = p - 1 := by
          have hp_eq : p = (p - 1) + 1 := by omega
          rw [hp_eq, Finset.sum_range_succ, natDegree_add_eq_right_of_natDegree_lt]
          · exact natDegree_X_pow (p - 1)
          · rw [natDegree_X_pow]
            have hle : (∑ k ∈ Finset.range (p - 1), (X : Polynomial K) ^ k).natDegree ≤ p - 2 := by
              refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
              rw [Finset.mem_range] at hk; rw [natDegree_X_pow]; omega
            omega
        rw [Monic, leadingCoeff, hdeg, finsetSum_coeff, Finset.sum_eq_single (p - 1)]
        · simp
        · intro k _ hne; rw [coeff_X_pow, if_neg hne.symm]
        · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))
      · rw [eval₂_finset_sum]
        trans (algebraMap B L (∑ k ∈ Finset.range p, ζ ^ k))
        · rw [map_sum]; refine Finset.sum_congr rfl fun k _ => by rw [eval₂_X_pow, map_pow]
        · rw [_primitive.geom_sum_eq_zero hp_prime.one_lt, map_zero]
    haveI : Module.Finite K L := by
      haveI hfin : FiniteDimensional K (IntermediateField.adjoin K ({algebraMap B L ζ} : Set L)) :=
        IntermediateField.adjoin.finiteDimensional hζ_int
      rw [_cyclotomic] at hfin
      exact Module.Finite.equiv (IntermediateField.topEquiv (F := K) (E := L)).toLinearEquiv
    have hKL_le : Module.finrank K L ≤ p - 1 := by
      have hdeg_le : (minpoly K (algebraMap B L ζ)).natDegree ≤ p - 1 := by
        have hdvd := minpoly.dvd K (algebraMap B L ζ) (p := ∑ k ∈ Finset.range p, X ^ k) (by
          trans (algebraMap B L (∑ k ∈ Finset.range p, ζ ^ k))
          · simp only [map_sum, map_pow, aeval_X]
          · rw [_primitive.geom_sum_eq_zero hp_prime.one_lt, map_zero])
        have hne : (∑ k ∈ Finset.range p, (X : Polynomial K) ^ k) ≠ 0 := by
          intro h0; have := congr_arg (eval 0) h0; simp [eval_finsetSum] at this
          exact hp_prime.ne_zero this
        calc (minpoly K (algebraMap B L ζ)).natDegree
            ≤ (∑ k ∈ Finset.range p, (X : Polynomial K) ^ k).natDegree := natDegree_le_of_dvd hdvd hne
          _ ≤ p - 1 := by
              refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
              rw [Finset.mem_range] at hk; rw [natDegree_X_pow]; omega
      have hfin := IntermediateField.adjoin.finrank hζ_int
      rw [_cyclotomic, IntermediateField.finrank_top'] at hfin
      omega
    have hKL_ge : p - 1 ≤ Module.finrank K L := by
      have hπ_norm : ‖algebraMap B L π‖ ^ (p - 1) = (p : ℝ)⁻¹ := by
        rw [← norm_pow, ← map_pow, hπ, map_neg, norm_neg, map_natCast]
        have : (p : L) = algebraMap K L (p : K) := by simp
        rw [this, norm_algebraMap_eq, norm_natCast_p]
      have hπ_ne : algebraMap B L π ≠ 0 := by
        intro h0; rw [h0, norm_zero, zero_pow (by omega)] at hπ_norm
        exact (inv_ne_zero hp_pos_R.ne') hπ_norm.symm
      have hli : LinearIndependent K (fun j : Fin (p - 1) => algebraMap B L π ^ (j : ℕ)) := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        by_contra hnot; push Not at hnot
        obtain ⟨j₀, hj₀⟩ := hnot
        have hpair : ∀ j₁ ∈ (Finset.univ : Finset (Fin (p - 1))),
            ∀ j₂ ∈ (Finset.univ : Finset (Fin (p - 1))),
            g j₁ • algebraMap B L π ^ (j₁ : ℕ) ≠ 0 →
            g j₂ • algebraMap B L π ^ (j₂ : ℕ) ≠ 0 →
            ‖g j₁ • algebraMap B L π ^ (j₁ : ℕ)‖ =
            ‖g j₂ • algebraMap B L π ^ (j₂ : ℕ)‖ → j₁ = j₂ := by
          intro j₁ _ j₂ _ hne₁ hne₂ heq
          have hg₁ : g j₁ ≠ 0 := fun h => hne₁ (by simp [h])
          have hg₂ : g j₂ ≠ 0 := fun h => hne₂ (by simp [h])
          obtain ⟨n₁, k₁, hk₁⟩ := hvalK (g j₁) hg₁
          obtain ⟨n₂, k₂, hk₂⟩ := hvalK (g j₂) hg₂
          let n := max n₁ n₂
          have hpowK : ∀ (x : K) (m : ℕ) (k : ℤ), m ≤ n → ‖x‖ ^ (p ^ m) = (p : ℝ) ^ k →
              ‖x‖ ^ (p ^ n) = (p : ℝ) ^ (k * (p ^ (n - m) : ℕ)) := by
            intro x m k hmn hxm
            have : p ^ n = p ^ m * p ^ (n - m) := by rw [← pow_add, Nat.add_sub_of_le hmn]
            rw [this, pow_mul, hxm, ← zpow_natCast ((p : ℝ) ^ k), ← zpow_mul]
          have h1 := hpowK (g j₁) n₁ k₁ (le_max_left _ _) hk₁
          have h2 := hpowK (g j₂) n₂ k₂ (le_max_right _ _) hk₂
          have heq' := congr_arg (fun y : ℝ => y ^ (p ^ n * (p - 1))) heq
          simp only [Algebra.smul_def, norm_mul, norm_algebraMap_eq, norm_pow, mul_pow] at heq'
          rw [pow_mul, h1, pow_mul (‖g j₂‖), h2] at heq'
          have hπ1 : (‖algebraMap B L π‖ ^ (j₁ : ℕ)) ^ (p ^ n * (p - 1)) =
              (p : ℝ) ^ ((-1 : ℤ) * ((j₁ : ℕ) * p ^ n : ℕ)) := by
            rw [← pow_mul, show (j₁ : ℕ) * (p ^ n * (p - 1)) = (p - 1) * ((j₁ : ℕ) * p ^ n) by ring,
              pow_mul, hπ_norm, ← zpow_neg_one, ← zpow_natCast ((p : ℝ) ^ (-1 : ℤ)), ← zpow_mul]
          have hπ2 : (‖algebraMap B L π‖ ^ (j₂ : ℕ)) ^ (p ^ n * (p - 1)) =
              (p : ℝ) ^ ((-1 : ℤ) * ((j₂ : ℕ) * p ^ n : ℕ)) := by
            rw [← pow_mul, show (j₂ : ℕ) * (p ^ n * (p - 1)) = (p - 1) * ((j₂ : ℕ) * p ^ n) by ring,
              pow_mul, hπ_norm, ← zpow_neg_one, ← zpow_natCast ((p : ℝ) ^ (-1 : ℤ)), ← zpow_mul]
          rw [hπ1, hπ2, ← zpow_natCast ((p : ℝ) ^ _), ← zpow_mul,
              ← zpow_natCast ((p : ℝ) ^ _), ← zpow_mul,
              ← zpow_add₀ hp_pos_R.ne', ← zpow_add₀ hp_pos_R.ne'] at heq'
          have hexp := StrictMono.injective (zpow_right_strictMono₀ hp_gt1_R) heq'
          have hdvd : ((p - 1 : ℕ) : ℤ) ∣ (((j₁ : ℕ) : ℤ) - ((j₂ : ℕ) : ℤ)) * (p ^ n : ℕ) := by
            refine ⟨k₁ * (p ^ (n - n₁) : ℕ) - k₂ * (p ^ (n - n₂) : ℕ), ?_⟩
            push_cast at hexp ⊢; linarith
          have hdvdN : (p - 1) ∣ (((j₁ : ℕ) : ℤ) - ((j₂ : ℕ) : ℤ)).natAbs * p ^ n := by
            simpa [Int.natAbs_mul] using Int.natCast_dvd.mp hdvd
          have hcop : Nat.Coprime (p - 1) (p ^ n) :=
            Nat.Coprime.pow_right n (by rw [Nat.coprime_comm, hp_prime.coprime_iff_not_dvd]; exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
          have h0 : (((j₁ : ℕ) : ℤ) - ((j₂ : ℕ) : ℤ)).natAbs = 0 :=
            Nat.eq_zero_of_dvd_of_lt (hcop.dvd_of_dvd_mul_right hdvdN) (by omega)
          exact Fin.ext (by omega)
        have hne_ex : ∃ j ∈ (Finset.univ : Finset (Fin (p - 1))),
            g j • algebraMap B L π ^ (j : ℕ) ≠ 0 :=
          ⟨j₀, Finset.mem_univ _, by
            rw [Algebra.smul_def]
            exact mul_ne_zero ((_root_.map_ne_zero _).mpr hj₀) (pow_ne_zero _ hπ_ne)⟩
        obtain ⟨j₁, _, hne₁, hsum_eq, _⟩ := norm_sum_eq_max_of_pairwise_ne _integersL
          Finset.univ (fun j : Fin (p - 1) => g j • algebraMap B L π ^ (j : ℕ)) hpair hne_ex
        rw [hg, norm_zero] at hsum_eq
        exact hne₁ (norm_eq_zero.mp hsum_eq.symm)
      simpa using LinearIndependent.fintype_card_le_finrank hli
    have hKL_eq : Module.finrank K L = p - 1 := le_antisymm hKL_le hKL_ge
    have hFE_eq : Module.finrank F E = p - 1 := by rw [_tiltDegree, hKL_eq]
    let t0 : PreTilt A p := reduceTower p r hr
    let t : F := algebraMap (PreTilt A p) F t0
    let a : E := algebraMap (PreTilt B p) E b
    have ha_pow : a ^ (p - 1) = -algebraMap F E t := by
      dsimp [a, t, t0]; rw [← map_pow, hb_eq, map_neg, _tiltIncl]
    have ha_root : aeval a (X ^ (p - 1) + C t : Polynomial F) = 0 := by simp [ha_pow]
    have hmonic : (X ^ (p - 1) + C t : Polynomial F).Monic := by
      apply Monic.add_of_left (monic_X_pow (p - 1))
      rw [degree_X_pow]; exact lt_of_le_of_lt degree_C_le (by exact_mod_cast (by omega : 0 < p - 1))
    have hdeg_poly : (X ^ (p - 1) + C t : Polynomial F).natDegree = p - 1 := by
      rw [natDegree_add_eq_left_of_natDegree_lt]
      · exact natDegree_X_pow (p - 1)
      · rw [natDegree_C, natDegree_X_pow]; omega
    have ha_int : IsIntegral F a := ⟨_, hmonic, ha_root⟩
    have hmin_dvd : minpoly F a ∣ X ^ (p - 1) + C t := minpoly.dvd F a ha_root
    have hmin_deg_ge : p - 1 ≤ (minpoly F a).natDegree := by
      let g := minpoly F a
      have hg_monic : g.Monic := minpoly.monic ha_int
      have hg_pos : 0 < g.natDegree := minpoly.natDegree_pos ha_int
      have ha_ne : a ≠ 0 := by
        intro ha0
        rw [ha0, zero_pow (by omega)] at ha_pow
        have ht0 : t = 0 := (algebraMap F E).injective (by rw [map_zero]; exact neg_eq_zero.mp ha_pow.symm)
        have ht0' : t0 = 0 := IsFractionRing.injective (PreTilt A p) F (by rw [map_zero]; exact ht0)
        have hunt : t0.untilt = 0 := (preTilt_untilt_eq_zero_iff t0).mpr ht0'
        rw [reduceTower_untilt, _start] at hunt
        exact (Nat.cast_ne_zero.mpr hp_prime.ne_zero : (p : A) ≠ 0) hunt
      have hprod : (X ^ (p - 1) + C t : Polynomial F).map (algebraMap F E) =
          ∏ c : (ZMod p)ˣ, (X - C ((((c : ZMod p).val : ℕ) : E) * a)) := by
        have hmem : ∀ c : (ZMod p)ˣ,
            IsRoot ((X ^ (p - 1) + C t : Polynomial F).map (algebraMap F E))
              ((((c : ZMod p).val : ℕ) : E) * a) := by
          intro c
          simp only [IsRoot.def, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
            Polynomial.map_C, eval_add, eval_pow, eval_X, eval_C, mul_pow, ha_pow]
          have hc_pow : ((((c : ZMod p).val : ℕ) : E)) ^ (p - 1) = 1 := by
            have hfermat : ((c : ZMod p) ^ (p - 1)) = 1 := ZMod.pow_card_sub_one_eq_one c.ne_zero
            have hmap := congr_arg (ZMod.castHom (dvd_refl p) E) hfermat
            simp only [map_pow, map_one] at hmap
            have hcast : ZMod.castHom (dvd_refl p) E (c : ZMod p) = (((c : ZMod p).val : ℕ) : E) := by
              conv_lhs => rw [← ZMod.natCast_zmod_val (c : ZMod p)]
              simp
            rwa [hcast] at hmap
          rw [hc_pow, one_mul, neg_add_cancel]
        have hinj : Function.Injective (fun c : (ZMod p)ˣ => (((c : ZMod p).val : ℕ) : E) * a) := by
          intro c₁ c₂ heq
          have h1 : (((c₁ : ZMod p).val : ℕ) : E) = (((c₂ : ZMod p).val : ℕ) : E) :=
            mul_right_cancel₀ ha_ne heq
          have h2 : ZMod.castHom (dvd_refl p) E (c₁ : ZMod p) = ZMod.castHom (dvd_refl p) E (c₂ : ZMod p) := by
            simpa [ZMod.natCast_zmod_val] using h1
          exact Units.ext ((ZMod.castHom (dvd_refl p) E).injective h2)
        have hdvd_p : (∏ c : (ZMod p)ˣ, (X - C ((((c : ZMod p).val : ℕ) : E) * a))) ∣
            (X ^ (p - 1) + C t : Polynomial F).map (algebraMap F E) := by
          apply Finset.prod_dvd_of_coprime
          · intro c₁ _ c₂ _ hne; exact pairwise_coprime_X_sub_C hinj hne
          · intro c _; exact dvd_iff_isRoot.mpr (hmem c)
        have hmonic_p : (∏ c : (ZMod p)ˣ, (X - C ((((c : ZMod p).val : ℕ) : E) * a))).Monic :=
          monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
        have hdeg_p : (∏ c : (ZMod p)ˣ, (X - C ((((c : ZMod p).val : ℕ) : E) * a))).natDegree = p - 1 := by
          rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
          simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
            ZMod.card_units]
        obtain ⟨q, hq⟩ := hdvd_p
        have hq_ne : q ≠ 0 := fun h0 => by
          rw [h0, mul_zero] at hq; exact (hmonic.map (algebraMap F E)).ne_zero hq
        have hq_deg : q.natDegree = 0 := by
          have := congr_arg natDegree hq
          rw [natDegree_map, hdeg_poly, natDegree_mul hmonic_p.ne_zero hq_ne, hdeg_p] at this
          omega
        have hq_lead : q.leadingCoeff = 1 := by
          have := congr_arg leadingCoeff hq
          rw [(hmonic.map _).leadingCoeff, leadingCoeff_mul, hmonic_p.leadingCoeff, one_mul] at this
          exact this.symm
        have hq1 : q = 1 := by
          rw [leadingCoeff, hq_deg] at hq_lead
          rw [eq_C_of_natDegree_eq_zero hq_deg, hq_lead, map_one]
        rw [hq, hq1, mul_one]
      have hsplits : ((X ^ (p - 1) + C t : Polynomial F).map (algebraMap F E)).Splits := by
        rw [hprod]; exact Splits.prod (fun _ _ => Splits.X_sub_C _)
      have hsplits_g : (g.map (algebraMap F E)).Splits :=
        hsplits.of_dvd (hmonic.map _).ne_zero (Polynomial.map_dvd (algebraMap F E) hmin_dvd)
      have hroots_sub : (g.map (algebraMap F E)).roots ≤
          (∏ c : (ZMod p)ˣ, (X - C ((((c : ZMod p).val : ℕ) : E) * a))).roots :=
        Polynomial.roots.le_of_dvd (by rw [← hprod]; exact (hmonic.map _).ne_zero)
          (by rw [← hprod]; exact Polynomial.map_dvd (algebraMap F E) hmin_dvd)
      have hall : ∀ r ∈ (g.map (algebraMap F E)).roots,
          ∃ c : (ZMod p)ˣ, r = (((c : ZMod p).val : ℕ) : E) * a := by
        intro r hr
        have hr' := Multiset.mem_of_le hroots_sub hr
        rw [mem_roots (by rw [← hprod]; exact (hmonic.map _).ne_zero), IsRoot.def,
          eval_prod, Finset.prod_eq_zero_iff] at hr'
        obtain ⟨c, _, hc⟩ := hr'
        simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hc
        exact ⟨c, hc⟩
      have hprod_roots : ∃ u : F, u ≠ 0 ∧ (g.map (algebraMap F E)).roots.prod =
          algebraMap F E u * a ^ g.natDegree := by
        have hcard : (g.map (algebraMap F E)).roots.card = g.natDegree := by
          rw [← hsplits_g.natDegree_eq_card_roots, natDegree_map]
        suffices ∀ m : Multiset E,
            (∀ r ∈ m, ∃ c : (ZMod p)ˣ, r = (((c : ZMod p).val : ℕ) : E) * a) →
            ∃ u : F, u ≠ 0 ∧ m.prod = algebraMap F E u * a ^ m.card by
          obtain ⟨u, hu, hmu⟩ := this _ hall
          rw [hcard] at hmu
          exact ⟨u, hu, hmu⟩
        intro m hm
        induction m using Multiset.induction with
        | empty => exact ⟨1, one_ne_zero, by simp⟩
        | cons x s ih =>
          obtain ⟨c, rfl⟩ := hm x (Multiset.mem_cons_self _ _)
          obtain ⟨u, hu, hsu⟩ := ih (fun r hr => hm r (Multiset.mem_cons_of_mem hr))
          have hc_neF : (((c : ZMod p).val : ℕ) : F) ≠ 0 := by
            intro h0
            have h1 : ZMod.castHom (dvd_refl p) F (c : ZMod p) = 0 := by
              simpa [ZMod.natCast_zmod_val] using h0
            exact c.ne_zero ((ZMod.castHom (dvd_refl p) F).injective (by rw [h1, map_zero]))
          refine ⟨(((c : ZMod p).val : ℕ) : F) * u, mul_ne_zero hc_neF hu, ?_⟩
          simp only [Multiset.prod_cons, Multiset.card_cons, hsu, map_mul, map_natCast, pow_succ]
          ring
      obtain ⟨u, hu_ne, hu_prod⟩ := hprod_roots
      have hconst : algebraMap F E (g.coeff 0) =
          (-1) ^ g.natDegree * (algebraMap F E u * a ^ g.natDegree) := by
        have h1 := hsplits_g.eval_eq_prod_roots_of_monic (hg_monic.map (algebraMap F E)) 0
        rw [← coeff_zero_eq_eval_zero, coeff_map] at h1
        have h2 : ((g.map (algebraMap F E)).roots.map (0 - ·)).prod =
            (-1 : E) ^ (g.map (algebraMap F E)).roots.card * (g.map (algebraMap F E)).roots.prod := by
          have : ∀ m : Multiset E, (m.map (0 - ·)).prod = (-1 : E) ^ m.card * m.prod := by
            intro m; induction m using Multiset.induction with
            | empty => simp
            | cons x s ih => simp [ih, pow_succ]; ring
          exact this _
        have hcard : (g.map (algebraMap F E)).roots.card = g.natDegree := by
          rw [← hsplits_g.natDegree_eq_card_roots, natDegree_map]
        rw [h2, hcard, hu_prod] at h1
        exact h1
      let y : F := (-1) ^ g.natDegree * g.coeff 0 / u
      have hy_eq : algebraMap F E y = a ^ g.natDegree := by
        have hu_neE : algebraMap F E u ≠ 0 := (_root_.map_ne_zero _).mpr hu_ne
        dsimp [y]
        rw [map_div₀, map_mul, map_pow, map_neg, map_one, div_eq_iff hu_neE]
        rw [mul_comm, hconst]
        have hneg : ((-1 : E) ^ g.natDegree) * ((-1 : E) ^ g.natDegree) = 1 := by
          rw [← mul_pow]; simp
        linear_combination (algebraMap F E u * a ^ g.natDegree) * hneg
      have hy_pow : y ^ (p - 1) = (-t) ^ g.natDegree := by
        apply (algebraMap F E).injective
        rw [map_pow, hy_eq, ← pow_mul, mul_comm g.natDegree, pow_mul, ha_pow, map_pow, map_neg]
      obtain ⟨⟨x₁, ⟨x₂, hx₂_mem⟩⟩, hy_frac⟩ := IsLocalization.surj (nonZeroDivisors (PreTilt A p)) y
      have hx₂_ne : x₂ ≠ 0 := nonZeroDivisors.ne_zero hx₂_mem
      have hmul_eq : x₁ ^ (p - 1) = (-t0) ^ g.natDegree * x₂ ^ (p - 1) := by
        apply IsFractionRing.injective (PreTilt A p) F
        have h1 : (y * algebraMap (PreTilt A p) F x₂) ^ (p - 1) =
            (algebraMap (PreTilt A p) F x₁) ^ (p - 1) := congr_arg (· ^ (p - 1)) hy_frac
        rw [mul_pow, hy_pow] at h1
        simp only [map_mul, map_pow, map_neg]
        exact h1.symm
      have hunt_eq := congr_arg (fun z : PreTilt A p => ‖algebraMap A K z.untilt‖) hmul_eq
      simp only [map_mul, map_pow, norm_mul, norm_pow] at hunt_eq
      have hneg_t0_norm : ‖algebraMap A K (-t0).untilt‖ = (p : ℝ)⁻¹ := by
        have hneg_unt : (-t0).untilt = -r 0 := by
          have hr_neg : ∀ n, (-r (n + 1)) ^ p = -r n := fun n => by rw [hodd.neg_pow, hr n]
          have hneg_eq : -t0 = reduceTower p (fun n => -r n) hr_neg := by
            apply Perfection.ext; intro n
            change -(Ideal.Quotient.mk (Ideal.span {(p : A)}) (r n)) =
              Ideal.Quotient.mk (Ideal.span {(p : A)}) (-r n)
            rw [map_neg]
          rw [hneg_eq, reduceTower_untilt]
        rw [hneg_unt, _start, map_neg, norm_neg, map_natCast, norm_natCast_p]
      rw [hneg_t0_norm] at hunt_eq
      have hx₂_K : algebraMap A K x₂.untilt ≠ 0 := by
        intro h0
        exact hx₂_ne ((preTilt_untilt_eq_zero_iff x₂).mp (IsFractionRing.injective A K (by rwa [map_zero])))
      have hx₁_K : algebraMap A K x₁.untilt ≠ 0 := by
        intro h0
        rw [h0, norm_zero, zero_pow (by omega)] at hunt_eq
        have hrhs_pos : 0 < ((p : ℝ)⁻¹) ^ g.natDegree * ‖algebraMap A K x₂.untilt‖ ^ (p - 1) :=
          mul_pos (pow_pos (inv_pos.mpr hp_pos_R) _) (pow_pos (norm_pos_iff.mpr hx₂_K) _)
        linarith
      let zK : K := algebraMap A K x₁.untilt / algebraMap A K x₂.untilt
      have hzK_pow : ‖zK‖ ^ (p - 1) = ((p : ℝ)⁻¹) ^ g.natDegree := by
        dsimp [zK]
        rw [norm_div, div_pow, hunt_eq,
          mul_div_cancel_right₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hx₂_K))]
      obtain ⟨n, k, hk⟩ := hvalK zK (div_ne_zero hx₁_K hx₂_K)
      have hpow_both : ((p : ℝ) ^ k) ^ (p - 1) = (((p : ℝ)⁻¹) ^ g.natDegree) ^ (p ^ n) := by
        rw [← hk, ← pow_mul, mul_comm (p ^ n), pow_mul, hzK_pow]
      rw [← zpow_natCast ((p : ℝ) ^ k), ← zpow_mul,
          ← zpow_neg_one, ← zpow_natCast ((p : ℝ) ^ (-1 : ℤ)), ← zpow_mul,
          ← zpow_natCast ((p : ℝ) ^ _), ← zpow_mul] at hpow_both
      have hexp := StrictMono.injective (zpow_right_strictMono₀ hp_gt1_R) hpow_both
      have hdvd : ((p - 1 : ℕ) : ℤ) ∣ (g.natDegree : ℤ) * (p ^ n : ℕ) := ⟨-k, by linarith⟩
      have hdvdN : (p - 1) ∣ g.natDegree * p ^ n := by simpa [Int.natAbs_mul] using Int.natCast_dvd.mp hdvd
      have hcop : Nat.Coprime (p - 1) (p ^ n) :=
        Nat.Coprime.pow_right n (by rw [Nat.coprime_comm, hp_prime.coprime_iff_not_dvd]; exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
      exact Nat.le_of_dvd hg_pos (hcop.dvd_of_dvd_mul_right hdvdN)
    have hmin_eq : minpoly F a = X ^ (p - 1) + C t := by
      have ⟨q, hq⟩ := hmin_dvd
      have hq_ne : q ≠ 0 := fun h0 => by rw [h0, mul_zero] at hq; exact hmonic.ne_zero hq
      have hmin_ne : minpoly F a ≠ 0 := minpoly.ne_zero ha_int
      have hdeg_le : (minpoly F a).natDegree ≤ p - 1 := by
        have := natDegree_le_of_dvd hmin_dvd hmonic.ne_zero
        rwa [hdeg_poly] at this
      have hq_deg : q.natDegree = 0 := by
        have := congr_arg natDegree hq
        rw [hdeg_poly, natDegree_mul hmin_ne hq_ne] at this; omega
      have hq_lead : q.leadingCoeff = 1 := by
        have := congr_arg leadingCoeff hq
        rw [hmonic.leadingCoeff, leadingCoeff_mul, (minpoly.monic ha_int).leadingCoeff, one_mul] at this
        exact this.symm
      have hq1 : q = 1 := by
        rw [leadingCoeff, hq_deg] at hq_lead
        rw [eq_C_of_natDegree_eq_zero hq_deg, hq_lead, map_one]
      rw [hq, hq1, mul_one]
    have hadjoin_top : IntermediateField.adjoin F ({a} : Set E) = ⊤ := by
      have hfin_adj : Module.finrank F (IntermediateField.adjoin F ({a} : Set E)) = p - 1 := by
        rw [IntermediateField.adjoin.finrank ha_int, hmin_eq, hdeg_poly]
      have hmul := Module.finrank_mul_finrank F (IntermediateField.adjoin F ({a} : Set E)) E
      rw [hfin_adj, hFE_eq] at hmul
      have h1 : Module.finrank (IntermediateField.adjoin F ({a} : Set E)) E = 1 :=
        Nat.eq_of_mul_eq_mul_left (by omega : 0 < p - 1) (by linarith)
      exact IntermediateField.finrank_eq_one_iff_eq_top.mp h1
    exact ⟨b, hb_eq, hFE_eq, hadjoin_top, hmin_eq⟩

end Part1

section Part2

private lemma pow_sub_pow_of_sub_dvd_p {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime]
    {a b : R} (h : (p : R) ∣ a - b) : (p : R) ^ 2 ∣ a ^ p - b ^ p := by
  obtain ⟨c, hc⟩ := h
  have ha : a = b + (p : R) * c := eq_add_of_sub_eq' hc
  rw [ha, add_pow, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Nat.choose_self,
    Nat.cast_one, mul_one, add_sub_cancel_right]
  apply Finset.dvd_sum
  intro r hr
  rw [Finset.mem_range] at hr
  have hp_prime : p.Prime := Fact.out
  by_cases hr1 : r = p - 1
  · subst hr1
    have hsub : p - (p - 1) = 1 := by omega
    have hch : p.choose (p - 1) = p := by
      rw [Nat.choose_symm hp_prime.one_le, Nat.choose_one_right]
    rw [hsub, pow_one, hch]
    exact ⟨b ^ (p - 1) * c, by ring⟩
  · have h2 : 2 ≤ p - r := by omega
    have hdvd : (p : R) ^ 2 ∣ ((p : R) * c) ^ (p - r) := by
      rw [mul_pow]; exact dvd_mul_of_dvd_left (pow_dvd_pow _ h2) _
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdvd _) _

private lemma pow_p_sub_pow_p_of_dvd {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime]
    {π a b : R} (h : π ∣ a - b) :
    ∃ (c d : R), a ^ p - b ^ p = (p : R) * c + π ^ p * d := by
  obtain ⟨t, ht⟩ := h
  have ha : a = b + π * t := eq_add_of_sub_eq' ht
  rw [ha, add_pow, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Nat.choose_self,
    Nat.cast_one, mul_one, add_sub_cancel_right]
  have hp_prime : p.Prime := Fact.out
  rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hp_prime.pos]
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
  refine ⟨∑ r ∈ Finset.Ico 1 p, b ^ r * (π * t) ^ (p - r) * ((p.choose r / p : ℕ) : R), t ^ p, ?_⟩
  rw [mul_pow, add_comm]; congr 1; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr).1
  have hrp : r < p := (Finset.mem_Ico.mp hr).2
  have hdvd : p ∣ p.choose r := hp_prime.dvd_choose_self (by omega) hrp
  have hmul : (p : R) * ((p.choose r / p : ℕ) : R) = (p.choose r : R) := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hdvd]
  calc b ^ r * (π * t) ^ (p - r) * (p.choose r : R)
      = b ^ r * (π * t) ^ (p - r) * ((p : R) * ((p.choose r / p : ℕ) : R)) := by rw [hmul]
    _ = (p : R) * (b ^ r * (π * t) ^ (p - r) * ((p.choose r / p : ℕ) : R)) := by ring

private lemma lift_mod_pi_to_mod_p {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime]
    {π a b : R} (hπp : (p : R) ∣ π ^ (p ^ 3)) (hab : π ∣ a - b) :
    (p : R) ∣ a ^ (p ^ 3) - b ^ (p ^ 3) := by
  have step : ∀ {m : ℕ} {x y : R},
      (∃ c d : R, x - y = (p : R) * c + π ^ m * d) →
      ∃ c' d' : R, x ^ p - y ^ p = (p : R) * c' + π ^ (m * p) * d' := by
    intro m x y ⟨c, d, hxy⟩
    have hx : x = (y + π ^ m * d) + (p : R) * c := by linear_combination hxy
    have h1 : (p : R) ∣ x ^ p - (y + π ^ m * d) ^ p :=
      dvd_trans (dvd_pow_self (p : R) (by norm_num))
        (pow_sub_pow_of_sub_dvd_p (p := p) (a := x) (b := y + π ^ m * d) ⟨c, by linear_combination hx⟩)
    obtain ⟨c1, hc1⟩ := h1
    obtain ⟨c2, d2, hc2⟩ := pow_p_sub_pow_p_of_dvd (p := p) (π := π ^ m) (a := y + π ^ m * d) (b := y)
      ⟨d, by ring⟩
    refine ⟨c1 + c2, d2, ?_⟩
    rw [← pow_mul] at hc2
    linear_combination hc1 + hc2
  have h0 : ∃ c d : R, a - b = (p : R) * c + π ^ 1 * d := by
    obtain ⟨d, hd⟩ := hab; exact ⟨0, d, by simp [hd]⟩
  obtain ⟨c1, d1, h1⟩ := step h0
  obtain ⟨c2, d2, h2⟩ := step ⟨c1, d1, h1⟩
  obtain ⟨c3, d3, h3⟩ := step ⟨c2, d2, h2⟩
  have hpow3 : p ^ 3 = 1 * p * p * p := by ring
  rw [show a ^ (p ^ 3) = ((a ^ p) ^ p) ^ p by rw [← pow_mul, ← pow_mul, show p * (p * p) = p ^ 3 by ring],
      show b ^ (p ^ 3) = ((b ^ p) ^ p) ^ p by rw [← pow_mul, ← pow_mul, show p * (p * p) = p ^ 3 by ring],
      h3, ← hpow3]
  exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left hπp _)

private lemma poly_pow_sub_comp_dvd_p {p : ℕ} [Fact p.Prime] (g : Polynomial ℤ) :
    ∃ H : Polynomial ℤ, g ^ p - g.comp (X ^ p) = (p : Polynomial ℤ) * H := by
  let D : Polynomial ℤ := g ^ p - g.comp (X ^ p)
  have hcoeff_dvd : ∀ j : ℕ, (p : ℤ) ∣ D.coeff j := by
    intro j
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hmap : D.map (Int.castRingHom (ZMod p)) = 0 := by
      dsimp [D]
      rw [Polynomial.map_sub, Polynomial.map_pow, map_comp, Polynomial.map_pow, Polynomial.map_X]
      let g' := g.map (Int.castRingHom (ZMod p))
      change g' ^ p - g'.comp (X ^ p) = 0
      rw [sub_eq_zero, g'.as_sum_range_C_mul_X_pow, sum_pow_char (R := Polynomial (ZMod p)), sum_comp]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_pow, ← C_pow, ZMod.pow_card, mul_comp, C_comp, X_pow_comp, ← pow_mul, mul_comm i p, pow_mul]
    simpa [coeff_map] using congr_arg (fun f => f.coeff j) hmap
  refine ⟨∑ j ∈ Finset.range (D.natDegree + 1), C (D.coeff j / (p : ℤ)) * X ^ j, ?_⟩
  ext j
  rw [show (p : Polynomial ℤ) = C (p : ℤ) by simp, coeff_C_mul, finset_sum_coeff]
  by_cases hj : j ≤ D.natDegree
  · rw [Finset.sum_eq_single j]
    · rw [coeff_C_mul, coeff_X_pow, if_pos rfl, mul_one, Int.mul_ediv_cancel' (hcoeff_dvd j)]
    · intro b _ hb; rw [coeff_C_mul, coeff_X_pow, if_neg hb.symm, mul_zero]
    · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  · push Not at hj
    rw [coeff_eq_zero_of_natDegree_lt hj]
    have h0 : ∑ b ∈ Finset.range (D.natDegree + 1),
        (C (D.coeff b / (p : ℤ)) * X ^ b).coeff j = 0 := by
      apply Finset.sum_eq_zero
      intro b hb; rw [Finset.mem_range] at hb
      rw [coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero]
    rw [h0, mul_zero]

private lemma map_aeval_int {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : R)
    (g : Polynomial ℤ) : f (aeval x g) = aeval (f x) g := by
  rw [g.as_sum_range_C_mul_X_pow]
  simp only [map_sum, map_mul, map_pow, aeval_C, aeval_X, eq_intCast, map_intCast]

private lemma poly_eval_pow_sub_eval_pow_dvd {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime]
    (g : Polynomial ℤ) (x : R) :
    (p : R) ∣ (aeval x g) ^ p - aeval (x ^ p) g := by
  obtain ⟨H, hH⟩ := poly_pow_sub_comp_dvd_p (p := p) g
  refine ⟨aeval x H, ?_⟩
  have h := congr_arg (aeval x) hH
  simp only [map_sub, map_pow, map_mul, map_natCast, aeval_comp, aeval_X] at h
  exact h

private lemma poly_sub_dvd_eval_sub_eval {R : Type*} [CommRing R] (g : Polynomial ℤ) (a b : R) :
    a - b ∣ aeval a g - aeval b g := by
  rw [g.as_sum_range_C_mul_X_pow]
  simp only [map_sum, map_mul, map_pow, aeval_C, aeval_X, ← Finset.sum_sub_distrib, ← mul_sub]
  apply Finset.dvd_sum
  intro i _
  exact dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow a b i) _

private lemma isPrimitiveRoot_tower {p : ℕ} [Fact p.Prime]
    {A : Type*} [CommRing A] [IsDomain A]
    (ζ : ℕ → A) (hζ0 : ζ 0 = 1) (hζ1 : IsPrimitiveRoot (ζ 1) p)
    (hζ : ∀ n, ζ (n + 1) ^ p = ζ n) :
    ∀ n : ℕ, IsPrimitiveRoot (ζ n) (p ^ n) := by
  have hp_prime : p.Prime := Fact.out
  intro n
  induction n with
  | zero => simp [hζ0]
  | succ n ih =>
    have hpow : ζ (n + 1) ^ p ^ (n + 1) = 1 := by
      rw [pow_succ', pow_mul, hζ n, ih.pow_eq_one]
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨hpow, fun l hl => ?_⟩
    have hord_dvd : orderOf (ζ (n + 1)) ∣ p ^ (n + 1) := orderOf_dvd_of_pow_eq_one hpow
    obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow hp_prime).mp hord_dvd
    have hk_eq_n1 : k = n + 1 := by
      by_contra hne
      have hk_le_n : k ≤ n := by omega
      have hpow_n : ζ (n + 1) ^ p ^ n = 1 := by
        have hdvd : orderOf (ζ (n + 1)) ∣ p ^ n := by
          rw [hk_eq]; exact Nat.pow_dvd_pow p hk_le_n
        exact orderOf_dvd_iff_pow_eq_one.mp hdvd
      have hstep : ∀ m : ℕ, ζ (m + 1) ^ p ^ m = ζ 1 := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm => rw [pow_succ', pow_mul, hζ (m + 1), ihm]
      rw [hstep n] at hpow_n
      exact hζ1.ne_one hp_prime.one_lt hpow_n
    rw [hk_eq_n1] at hk_eq
    rw [← hk_eq]
    exact orderOf_dvd_of_pow_eq_one hl

private lemma zeta_pow_step {p : ℕ} {A : Type*} [CommRing A]
    (ζ : ℕ → A) (hζ : ∀ n, ζ (n + 1) ^ p = ζ n) (m k : ℕ) :
    ζ (m + k) ^ (p ^ k) = ζ m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, pow_succ', pow_mul, hζ (m + k), ih]

private lemma cyclotomic_poly_eisenstein {p : ℕ} [Fact p.Prime] (n : ℕ) (hn : 1 ≤ n) :
    let d := p ^ (n - 1) * (p - 1)
    let Φ : Polynomial ℤ := ∑ k ∈ Finset.range p, (1 + X : Polynomial ℤ) ^ (k * p ^ (n - 1))
    Φ.Monic ∧ Φ.natDegree = d ∧ Φ.coeff 0 = p ∧ ∀ j < d, (p : ℤ) ∣ Φ.coeff j := by
  intro d Φ
  have hp_prime : p.Prime := Fact.out
  have hmap : Φ.map (Int.castRingHom (ZMod p)) = X ^ d := by
    dsimp [Φ, d]
    rw [Polynomial.map_sum]
    have hterm : ∀ k ∈ Finset.range p,
        ((1 + X : Polynomial ℤ) ^ (k * p ^ (n - 1))).map (Int.castRingHom (ZMod p)) =
        ((1 + X : Polynomial (ZMod p)) ^ k) ^ (p ^ (n - 1)) := by
      intro k _
      rw [Polynomial.map_pow, Polynomial.map_add, Polynomial.map_one, Polynomial.map_X, pow_mul]
    rw [Finset.sum_congr rfl hterm, ← sum_pow_char_pow (R := Polynomial (ZMod p))]
    have hsum : ∑ k ∈ Finset.range p, (1 + X : Polynomial (ZMod p)) ^ k = X ^ (p - 1) := by
      apply mul_left_cancel₀ (X_ne_zero (R := ZMod p))
      have hgeom := geom_sum_mul (1 + X : Polynomial (ZMod p)) p
      have h1 : (1 + X : Polynomial (ZMod p)) - 1 = X := by ring
      rw [h1, mul_comm] at hgeom
      rw [hgeom, add_pow_char (1 : Polynomial (ZMod p)) X, one_pow, add_sub_cancel_left,
        ← pow_succ', Nat.sub_add_cancel hp_prime.one_le]
    rw [hsum, ← pow_mul, mul_comm]
  have hdeg_le : Φ.natDegree ≤ d := by
    dsimp [Φ, d]
    refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
    rw [Finset.mem_range] at hk
    have h1 : ((1 + X : Polynomial ℤ) ^ (k * p ^ (n - 1))).natDegree = k * p ^ (n - 1) := by
      rw [natDegree_pow, show (1 + X : Polynomial ℤ) = X + C 1 by rw [add_comm, map_one],
        natDegree_X_add_C, mul_one]
    rw [h1]
    have : k ≤ p - 1 := by omega
    rw [mul_comm]; exact Nat.mul_le_mul_left _ this
  have hcoeff_d : Φ.coeff d = 1 := by
    have hp2 : 2 ≤ p := hp_prime.two_le
    dsimp [Φ, d]
    rw [finsetSum_coeff, Finset.sum_eq_single (p - 1)]
    · rw [mul_comm (p - 1)]
      have hmon : ((1 + X : Polynomial ℤ) ^ (p ^ (n - 1) * (p - 1))).Monic := by
        apply Monic.pow
        rw [add_comm, ← map_one C]
        exact monic_X_add_C 1
      have hdeg1 : ((1 + X : Polynomial ℤ) ^ (p ^ (n - 1) * (p - 1))).natDegree =
          p ^ (n - 1) * (p - 1) := by
        rw [natDegree_pow, show (1 + X : Polynomial ℤ) = X + C 1 by rw [add_comm, map_one],
          natDegree_X_add_C, mul_one]
      simpa [Monic, leadingCoeff, hdeg1] using hmon
    · intro k hk hne
      rw [Finset.mem_range] at hk
      apply coeff_eq_zero_of_natDegree_lt
      have h1 : ((1 + X : Polynomial ℤ) ^ (k * p ^ (n - 1))).natDegree = k * p ^ (n - 1) := by
        rw [natDegree_pow, show (1 + X : Polynomial ℤ) = X + C 1 by rw [add_comm, map_one],
          natDegree_X_add_C, mul_one]
      rw [h1]
      have hklt : k < p - 1 := by omega
      have hpos : 0 < p ^ (n - 1) := pow_pos hp_prime.pos _
      rw [mul_comm]; exact Nat.mul_lt_mul_of_pos_left hklt hpos
    · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))
  have hdeg_eq : Φ.natDegree = d := by
    apply le_antisymm hdeg_le
    exact le_natDegree_of_ne_zero (by rw [hcoeff_d]; exact one_ne_zero)
  refine ⟨?_, hdeg_eq, ?_, ?_⟩
  · rw [Monic, leadingCoeff, hdeg_eq]; exact hcoeff_d
  · dsimp [Φ]; rw [coeff_zero_eq_eval_zero, eval_finset_sum]
    simp [eval_pow, eval_add, eval_one, eval_X]
  · intro j hj
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hj_map := congr_arg (fun f => f.coeff j) hmap
    rw [coeff_map, coeff_X_pow, if_neg (ne_of_lt hj)] at hj_map
    exact hj_map

private lemma norm_pi_pow {p : ℕ} [Fact p.Prime]
    {K A : Type} [NormedField K] [CharZero K] [NormedAlgebra ℚ_[p] K]
    [CommRing A] [IsDomain A] [Algebra A K] [IsFractionRing A K]
    (hInt : ∀ x : K, x ∈ Set.range (algebraMap A K) ↔ ‖x‖ ≤ 1)
    (ζ : ℕ → A) (hζ0 : ζ 0 = 1) (hζ1 : IsPrimitiveRoot (ζ 1) p)
    (hζ : ∀ n, ζ (n + 1) ^ p = ζ n)
    (n : ℕ) (hn : 1 ≤ n) :
    ‖algebraMap A K (ζ n - 1)‖ ^ (p ^ (n - 1) * (p - 1)) = (p : ℝ)⁻¹ := by
  have hp_prime : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp_prime.two_le
  let d := p ^ (n - 1) * (p - 1)
  have hd_pos : 0 < d := mul_pos (pow_pos hp_prime.pos _) (by omega)
  let Φ : Polynomial ℤ := ∑ k ∈ Finset.range p, (1 + X : Polynomial ℤ) ^ (k * p ^ (n - 1))
  obtain ⟨hΦ_monic, hΦ_deg, hΦ_0, hΦ_dvd⟩ := cyclotomic_poly_eisenstein (p := p) n hn
  let π : A := ζ n - 1
  have hΦ_eval : aeval (algebraMap A K π) Φ = 0 := by
    dsimp [Φ, π]
    simp only [map_sum, map_pow, map_add, map_one, aeval_X, map_sub]
    have h1 : ∀ k ∈ Finset.range p, (1 + (algebraMap A K (ζ n) - 1)) ^ (k * p ^ (n - 1)) =
        algebraMap A K (ζ 1) ^ k := by
      intro k _
      have hadd : 1 + (algebraMap A K (ζ n) - 1) = algebraMap A K (ζ n) := by ring
      rw [hadd, mul_comm, pow_mul, ← map_pow]
      have hstep : ζ n ^ p ^ (n - 1) = ζ 1 := by
        have := zeta_pow_step ζ hζ 1 (n - 1)
        rwa [Nat.add_sub_cancel' hn] at this
      rw [hstep]
    rw [Finset.sum_congr rfl h1]
    have hgeom : ∑ k ∈ Finset.range p, (ζ 1) ^ k = 0 := hζ1.geom_sum_eq_zero hp_prime.one_lt
    simp only [← map_pow, ← map_sum, hgeom, map_zero]
  have hsplit : algebraMap A K π ^ d + (p : K) +
      ∑ j ∈ Finset.Ico 1 d, (Φ.coeff j : K) * algebraMap A K π ^ j = 0 := by
    have has := Φ.as_sum_range_C_mul_X_pow
    rw [hΦ_deg] at has
    have h0 := congr_arg (aeval (algebraMap A K π)) has
    rw [hΦ_eval] at h0
    simp only [map_sum, map_mul, map_pow, aeval_C, aeval_X] at h0
    simp only [eq_intCast] at h0
    rw [Finset.sum_range_succ, ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hd_pos] at h0
    have hcd : Φ.coeff d = 1 := by
      have hm := hΦ_monic.coeff_natDegree
      rwa [hΦ_deg] at hm
    rw [hcd, hΦ_0, Int.cast_one, one_mul, pow_zero, mul_one, Int.cast_natCast] at h0
    linear_combination -h0
  have hπ_le1 : ‖algebraMap A K π‖ ≤ 1 := (hInt _).mp ⟨π, rfl⟩
  have hcoeff_le : ∀ j ∈ Finset.Ico 1 d, ‖(Φ.coeff j : K)‖ ≤ (p : ℝ)⁻¹ := by
    intro j hj
    obtain ⟨c, hc⟩ := hΦ_dvd j (Finset.mem_Ico.mp hj).2
    rw [hc, Int.cast_mul, Int.cast_natCast, norm_mul, norm_natCast_p]
    have hc_le : ‖(c : K)‖ ≤ 1 := (hInt _).mp ⟨(c : A), by simp⟩
    calc (p : ℝ)⁻¹ * ‖(c : K)‖ ≤ (p : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left hc_le (by positivity)
      _ = (p : ℝ)⁻¹ := mul_one _
  have hπ_lt1 : ‖algebraMap A K π‖ < 1 := by
    have hpow_le : ‖algebraMap A K π ^ d‖ ≤ (p : ℝ)⁻¹ := by
      have heq : algebraMap A K π ^ d =
          -((p : K) + ∑ j ∈ Finset.Ico 1 d, (Φ.coeff j : K) * algebraMap A K π ^ j) := by
        linear_combination hsplit
      rw [heq, norm_neg]
      refine le_trans (norm_add_le_max_of_integers hInt _ _) (max_le ?_ ?_)
      · rw [norm_natCast_p]
      · refine norm_sum_le_of_integers hInt _ _ (by positivity) fun j hj => ?_
        rw [norm_mul, norm_pow]
        calc ‖(Φ.coeff j : K)‖ * ‖algebraMap A K π‖ ^ j
            ≤ (p : ℝ)⁻¹ * 1 := mul_le_mul (hcoeff_le j hj) (pow_le_one₀ (norm_nonneg _) hπ_le1) (by positivity) (by positivity)
          _ = (p : ℝ)⁻¹ := mul_one _
    rw [norm_pow] at hpow_le
    by_contra hge; push Not at hge
    have h1 : (1 : ℝ) ≤ ‖algebraMap A K π‖ ^ d := one_le_pow₀ hge
    have hinv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp_prime.one_lt)
    linarith
  have hmid_lt : ‖∑ j ∈ Finset.Ico 1 d, (Φ.coeff j : K) * algebraMap A K π ^ j‖ < (p : ℝ)⁻¹ := by
    have hbound : ‖∑ j ∈ Finset.Ico 1 d, (Φ.coeff j : K) * algebraMap A K π ^ j‖ ≤
        (p : ℝ)⁻¹ * ‖algebraMap A K π‖ := by
      refine norm_sum_le_of_integers hInt _ _ (by positivity) fun j hj => ?_
      have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
      rw [norm_mul, norm_pow]
      have hpow_le : ‖algebraMap A K π‖ ^ j ≤ ‖algebraMap A K π‖ := by
        calc ‖algebraMap A K π‖ ^ j ≤ ‖algebraMap A K π‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg _) hπ_le1 hj1
          _ = ‖algebraMap A K π‖ := pow_one _
      exact mul_le_mul (hcoeff_le j hj) hpow_le (by positivity) (by positivity)
    have hpos : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hp_prime.pos)
    calc ‖∑ j ∈ Finset.Ico 1 d, (Φ.coeff j : K) * algebraMap A K π ^ j‖
        ≤ (p : ℝ)⁻¹ * ‖algebraMap A K π‖ := hbound
      _ < (p : ℝ)⁻¹ * 1 := mul_lt_mul_of_pos_left hπ_lt1 hpos
      _ = (p : ℝ)⁻¹ := mul_one _
  have hpow_eq : algebraMap A K π ^ d =
      -(p : K) + -(∑ j ∈ Finset.Ico 1 d, (Φ.coeff j : K) * algebraMap A K π ^ j) := by
    linear_combination hsplit
  rw [← norm_pow, hpow_eq]
  have hne : ‖-(p : K)‖ ≠ ‖-(∑ j ∈ Finset.Ico 1 d, (Φ.coeff j : K) * algebraMap A K π ^ j)‖ := by
    rw [norm_neg, norm_neg, norm_natCast_p]
    exact ne_of_gt hmid_lt
  rw [norm_add_eq_max_of_ne hInt hne, norm_neg, norm_neg, norm_natCast_p, max_eq_left hmid_lt.le]

private lemma norm_pi_rpow {p : ℕ} [Fact p.Prime]
    {K A : Type} [NormedField K] [CharZero K] [NormedAlgebra ℚ_[p] K]
    [CommRing A] [IsDomain A] [Algebra A K] [IsFractionRing A K]
    (hInt : ∀ x : K, x ∈ Set.range (algebraMap A K) ↔ ‖x‖ ≤ 1)
    (ζ : ℕ → A) (hζ0 : ζ 0 = 1) (hζ1 : IsPrimitiveRoot (ζ 1) p)
    (hζ : ∀ n, ζ (n + 1) ^ p = ζ n)
    (n : ℕ) (hn : 1 ≤ n) :
    ‖algebraMap A K (ζ n - 1)‖ = (p : ℝ) ^ (-(1 : ℝ) / ((p : ℝ) ^ (n - 1) * ((p : ℝ) - 1))) := by
  have hp_prime : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp_prime.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
  let d : ℕ := p ^ (n - 1) * (p - 1)
  have hd_pos : 0 < d := mul_pos (pow_pos hp_prime.pos _) (by omega)
  have hd_R : (d : ℝ) = (p : ℝ) ^ (n - 1) * ((p : ℝ) - 1) := by
    dsimp [d]; rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp_prime.one_le, Nat.cast_one]
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have h1 := norm_pi_pow hInt ζ hζ0 hζ1 hζ n hn
  have h2 : ((p : ℝ) ^ (-(1 : ℝ) / ((p : ℝ) ^ (n - 1) * ((p : ℝ) - 1)))) ^ d = (p : ℝ)⁻¹ := by
    rw [← hd_R, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le, div_mul_cancel₀ _ hd_ne,
      Real.rpow_neg_one]
  have hpow : ‖algebraMap A K (ζ n - 1)‖ ^ d =
      ((p : ℝ) ^ (-(1 : ℝ) / ((p : ℝ) ^ (n - 1) * ((p : ℝ) - 1)))) ^ d := h1.trans h2.symm
  exact (pow_left_inj₀ (norm_nonneg _) (Real.rpow_nonneg hp_pos.le _) hd_pos.ne').mp hpow

private lemma part2_construct_bounds1 {p : ℕ} [Fact p.Prime] (hpodd : p ≠ 2)
    {K L A B : Type} [NormedField K] [CharZero K] [NormedAlgebra ℚ_[p] K]
    [NormedField L] [NormedAlgebra K L]
    [CommRing A] [IsDomain A] [CharZero A]
    [CommRing B] [IsDomain B] [CharZero B]
    [Algebra A K] [IsFractionRing A K] [Algebra B L] [IsFractionRing B L]
    (hIntK : ∀ x : K, x ∈ Set.range (algebraMap A K) ↔ ‖x‖ ≤ 1)
    (hIntL : ∀ x : L, x ∈ Set.range (algebraMap B L) ↔ ‖x‖ ≤ 1)
    (i : A →+* B) (hincl : ∀ x, algebraMap B L (i x) = algebraMap K L (algebraMap A K x))
    (ζ : ℕ → A) (hζ0 : ζ 0 = 1) (hζ1 : IsPrimitiveRoot (ζ 1) p)
    (hζ : ∀ n, ζ (n + 1) ^ p = ζ n) :
    let π : ℕ → A := fun n => ζ n - 1
    let πL : ℕ → L := fun n => algebraMap B L (i (π n))
    let ν : ℝ → ℝ := fun q => (p : ℝ) ^ (-q)
    let f : ℕ → L := fun n => -aeval (πL (n + 3)) (wittX2 p) / πL (n + 3) ^ (p ^ 2)
    (∀ n : ℕ, (p : A) ∣ π (n + 1) ^ p - π n) ∧
    ‖(p : L) / πL 1 ^ (p - 1) + 1‖ ≤ ν (1 / ((p : ℝ) - 1)) ∧
    ‖πL 3 ^ (p ^ 2) / πL 1 - 1‖ ≤ ν (1 / ((p : ℝ) - 1)) ∧
    ‖aeval (πL 3) (wittX1 p) ^ p - 1‖ ≤ ν (1 / ((p : ℝ) - 1)) ∧
    ‖aeval (πL 3) (wittX1 p) ^ p‖ = 1 ∧
    aeval (πL 3) (wittX1 p) ≠ 0 ∧
    (∀ n : ℕ, ‖aeval (πL (n + 3)) (wittX2 p)‖ ≤ ‖πL (n + 3)‖) ∧
    (∀ n : ℕ, ‖f n‖ ≤ ν (-((p : ℝ) + 1) / (p : ℝ) ^ (n + 2))) ∧
    (∀ n : ℕ, ‖f n‖ ≤ ν (-((p : ℝ) + 1) / (p : ℝ) ^ 2)) ∧
    (∀ n : ℕ, ‖f (n + 1)‖ ≤ ν (-((p : ℝ) + 1) / (p : ℝ) ^ 3)) := by
  intro π πL ν f
  have hp_prime : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by have := hp_prime.two_le; omega
  have hodd : Odd p := hp_prime.odd_of_ne_two hpodd
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
  have hp_ge3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.one_lt
  have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hν_nonneg : ∀ q : ℝ, 0 ≤ ν q := fun q => Real.rpow_nonneg hp_pos.le _
  have hν_pos : ∀ q : ℝ, 0 < ν q := fun q => Real.rpow_pos_of_pos hp_pos _
  have hν_anti : ∀ {q₁ q₂ : ℝ}, q₁ ≤ q₂ → ν q₂ ≤ ν q₁ := fun h =>
    Real.rpow_le_rpow_of_exponent_le hp_gt1.le (neg_le_neg h)
  have hν_mul : ∀ q₁ q₂ : ℝ, ν q₁ * ν q₂ = ν (q₁ + q₂) := fun q₁ q₂ => by
    dsimp [ν]; rw [← Real.rpow_add hp_pos, neg_add]
  have hν_div : ∀ q₁ q₂ : ℝ, ν q₁ / ν q₂ = ν (q₁ - q₂) := fun q₁ q₂ => by
    dsimp [ν]; rw [← Real.rpow_sub hp_pos]; ring_nf
  have hν_pow : ∀ (q : ℝ) (k : ℕ), (ν q) ^ k = ν ((k : ℝ) * q) := fun q k => by
    dsimp [ν]; rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]; ring_nf
  have hν_zero : ν 0 = 1 := by simp [ν]
  have hν_one : ν 1 = (p : ℝ)⁻¹ := by simp [ν, Real.rpow_neg_one]
  have hπL_eq : ∀ n, πL n = algebraMap K L (algebraMap A K (π n)) := fun n => hincl (π n)
  have hπL_norm : ∀ n, 1 ≤ n → ‖πL n‖ = ν (1 / ((p : ℝ) ^ (n - 1) * ((p : ℝ) - 1))) := by
    intro n hn
    rw [hπL_eq n, norm_algebraMap_eq]
    have h := norm_pi_rpow hIntK ζ hζ0 hζ1 hζ n hn
    simpa [ν, π, neg_div] using h
  have hπL_ne : ∀ n, 1 ≤ n → πL n ≠ 0 := fun n hn h0 => by
    have := hπL_norm n hn
    rw [h0, norm_zero] at this
    exact (hν_pos _).ne this
  have hπL_le1 : ∀ n, ‖πL n‖ ≤ 1 := fun n => (hIntL _).mp ⟨i (π n), rfl⟩
  have hnorm_pL : ‖(p : L)‖ = ν 1 := by
    have : (p : L) = algebraMap K L (p : K) := by simp
    rw [this, norm_algebraMap_eq, norm_natCast_p, hν_one]
  have hπ1_norm : ‖πL 1‖ = ν (1 / ((p : ℝ) - 1)) := by simpa using hπL_norm 1 le_rfl
  have hπ3_norm : ‖πL 3‖ = ν (1 / ((p : ℝ) ^ 2 * ((p : ℝ) - 1))) := by
    simpa using hπL_norm 3 (by norm_num)
  have hπ_step_dvd : ∀ n : ℕ, (p : A) ∣ π (n + 1) ^ p - π n := by
    intro n
    have h1 : (1 + π (n + 1)) ^ p = 1 + π n := by
      dsimp [π]; simp only [add_sub_cancel]; exact hζ n
    have h2 : π (n + 1) ^ p - π n = -∑ k ∈ Finset.Ico 1 p, (p.choose k : A) * π (n + 1) ^ k := by
      have hbin : (1 + π (n + 1)) ^ p =
          1 + π (n + 1) ^ p + ∑ k ∈ Finset.Ico 1 p, (p.choose k : A) * π (n + 1) ^ k := by
        rw [add_comm (1 : A), add_pow, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one,
          Nat.choose_self, Nat.cast_one, mul_one, ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hp_prime.pos]
        simp only [pow_zero, one_pow, Nat.choose_zero_right, Nat.cast_one, mul_one, zero_add]
        have hcongr : ∀ k ∈ Finset.Ico 1 p, π (n + 1) ^ k * (p.choose k : A) =
            (p.choose k : A) * π (n + 1) ^ k := fun k _ => mul_comm _ _
        rw [Finset.sum_congr rfl hcongr]; ring
      linear_combination h1 - hbin
    rw [h2]; apply dvd_neg.mpr; apply Finset.dvd_sum
    intro k hk
    have hdvd : p ∣ p.choose k := hp_prime.dvd_choose_self (by have := (Finset.mem_Ico.mp hk).1; omega)
      (Finset.mem_Ico.mp hk).2
    obtain ⟨m, hm⟩ := hdvd
    exact dvd_mul_of_dvd_left ⟨(m : A), by rw [hm, Nat.cast_mul]⟩ _
  have hπ1_pm1 : ‖(p : L) / πL 1 ^ (p - 1) + 1‖ ≤ ν (1 / ((p : ℝ) - 1)) := by
    have hrel : πL 1 ^ (p - 1) + (p : L) =
        -(p : L) * ∑ k ∈ Finset.Ico 2 p, ((p.choose k / p : ℕ) : L) * πL 1 ^ (k - 1) := by
      have hgeom : ∑ k ∈ Finset.range p, (ζ 1) ^ k = 0 := hζ1.geom_sum_eq_zero hp_prime.one_lt
      have hbin : (1 + π 1) ^ p - 1 = ∑ k ∈ Finset.Ico 1 (p + 1), (p.choose k : A) * π 1 ^ k := by
        rw [add_comm (1 : A), add_pow, ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos p)]
        simp only [pow_zero, one_pow, Nat.choose_zero_right, Nat.cast_one, mul_one,
          add_sub_cancel_left]
        refine Finset.sum_congr rfl fun k _ => by ring
      have hmul : π 1 * (π 1 ^ (p - 1) + (p : A) +
          (p : A) * ∑ k ∈ Finset.Ico 2 p, ((p.choose k / p : ℕ) : A) * π 1 ^ (k - 1)) = 0 := by
        have hstep : π 1 * (π 1 ^ (p - 1) + (p : A) +
            (p : A) * ∑ k ∈ Finset.Ico 2 p, ((p.choose k / p : ℕ) : A) * π 1 ^ (k - 1)) =
            ∑ k ∈ Finset.Ico 1 (p + 1), (p.choose k : A) * π 1 ^ k := by
          rw [Finset.sum_Ico_succ_top hp_prime.one_le, Nat.choose_self, Nat.cast_one, one_mul,
            Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < p), Nat.choose_one_right, pow_one]
          rw [mul_add, mul_add, ← pow_succ', Nat.sub_add_cancel hp_prime.one_le,
            Finset.mul_sum, Finset.mul_sum]
          have hcongr : ∀ k ∈ Finset.Ico 2 p,
              π 1 * ((p : A) * (((p.choose k / p : ℕ) : A) * π 1 ^ (k - 1))) =
              (p.choose k : A) * π 1 ^ k := by
            intro k hk
            have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
            have hdvd : p ∣ p.choose k := hp_prime.dvd_choose_self (by omega) (Finset.mem_Ico.mp hk).2
            have hmp : (p : A) * ((p.choose k / p : ℕ) : A) = (p.choose k : A) := by
              rw [← Nat.cast_mul, Nat.mul_div_cancel' hdvd]
            have hpow : π 1 * π 1 ^ (k - 1) = π 1 ^ k := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
            calc π 1 * ((p : A) * (((p.choose k / p : ℕ) : A) * π 1 ^ (k - 1)))
                = ((p : A) * ((p.choose k / p : ℕ) : A)) * (π 1 * π 1 ^ (k - 1)) := by ring
              _ = (p.choose k : A) * π 1 ^ k := by rw [hmp, hpow]
          rw [Finset.sum_congr rfl hcongr]; ring
        rw [hstep, ← hbin]
        have h1π : 1 + π 1 = ζ 1 := by dsimp [π]; ring
        rw [h1π, hζ1.pow_eq_one, sub_self]
      have hπ1_neA : π 1 ≠ 0 := sub_ne_zero.mpr (hζ1.ne_one hp_prime.one_lt)
      have hA : π 1 ^ (p - 1) + (p : A) +
          (p : A) * ∑ k ∈ Finset.Ico 2 p, ((p.choose k / p : ℕ) : A) * π 1 ^ (k - 1) = 0 :=
        (mul_eq_zero.mp hmul).resolve_left hπ1_neA
      have hL := congr_arg (fun x => algebraMap B L (i x)) hA
      simp only [map_add, map_mul, map_pow, map_natCast, map_sum, map_zero] at hL
      linear_combination hL
    have hdiv : (p : L) / πL 1 ^ (p - 1) + 1 = (πL 1 ^ (p - 1) + (p : L)) / πL 1 ^ (p - 1) := by
      field_simp [pow_ne_zero (p - 1) (hπL_ne 1 le_rfl)]; ring
    rw [hdiv, hrel, norm_div, norm_mul, norm_neg, hnorm_pL, norm_pow, hπ1_norm, hν_pow]
    have hexp1 : ((p - 1 : ℕ) : ℝ) * (1 / ((p : ℝ) - 1)) = 1 := by
      rw [Nat.cast_sub hp_prime.one_le, Nat.cast_one]; field_simp [show (p : ℝ) - 1 ≠ 0 by linarith]
    rw [hexp1, mul_div_cancel_left₀ _ (hν_pos 1).ne']
    refine norm_sum_le_of_integers hIntL _ _ (hν_nonneg _) fun k hk => ?_
    rw [norm_mul, norm_pow, hπ1_norm, hν_pow]
    have hc_le : ‖((p.choose k / p : ℕ) : L)‖ ≤ 1 := (hIntL _).mp ⟨((p.choose k / p : ℕ) : B), by simp⟩
    have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
    have hle_exp : 1 / ((p : ℝ) - 1) ≤ ((k - 1 : ℕ) : ℝ) * (1 / ((p : ℝ) - 1)) := by
      have hk1 : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k - 1)
      nlinarith [show (0 : ℝ) < 1 / ((p : ℝ) - 1) by positivity]
    calc ‖((p.choose k / p : ℕ) : L)‖ * ν (((k - 1 : ℕ) : ℝ) * (1 / ((p : ℝ) - 1)))
        ≤ 1 * ν (1 / ((p : ℝ) - 1)) := mul_le_mul hc_le (hν_anti hle_exp) (hν_nonneg _) zero_le_one
      _ = ν (1 / ((p : ℝ) - 1)) := one_mul _
  have hπ3_p2_div_π1 : ‖πL 3 ^ (p ^ 2) / πL 1 - 1‖ ≤ ν (1 / ((p : ℝ) - 1)) := by
    have hdiff : πL 3 ^ (p ^ 2) - πL 1 =
        -∑ k ∈ Finset.Ico 1 (p ^ 2), ((p ^ 2).choose k : L) * πL 3 ^ k := by
      have h1 : (1 + π 3) ^ (p ^ 2) = 1 + π 1 := by
        dsimp [π]; simp only [add_sub_cancel]
        have := zeta_pow_step ζ hζ 1 2
        simpa using this
      have hbin : (1 + π 3) ^ (p ^ 2) =
          1 + π 3 ^ (p ^ 2) + ∑ k ∈ Finset.Ico 1 (p ^ 2), ((p ^ 2).choose k : A) * π 3 ^ k := by
        rw [add_comm (1 : A), add_pow, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one,
          Nat.choose_self, Nat.cast_one, mul_one, ← Nat.Ico_zero_eq_range,
          Finset.sum_eq_sum_Ico_succ_bot (pow_pos hp_prime.pos 2)]
        simp only [pow_zero, one_pow, Nat.choose_zero_right, Nat.cast_one, mul_one, zero_add]
        have hcongr : ∀ k ∈ Finset.Ico 1 (p ^ 2), π 3 ^ k * ((p ^ 2).choose k : A) =
            ((p ^ 2).choose k : A) * π 3 ^ k := fun k _ => mul_comm _ _
        rw [Finset.sum_congr rfl hcongr]; ring
      have hA : π 3 ^ (p ^ 2) - π 1 =
          -∑ k ∈ Finset.Ico 1 (p ^ 2), ((p ^ 2).choose k : A) * π 3 ^ k := by linear_combination h1 - hbin
      have hL := congr_arg (fun x => algebraMap B L (i x)) hA
      simpa only [map_sub, map_pow, map_neg, map_sum, map_mul, map_natCast] using hL
    have hch_dvd : ∀ k ∈ Finset.Ico 1 (p ^ 2), p ∣ (p ^ 2).choose k := by
      intro k hk
      rw [← ZMod.natCast_eq_zero_iff]
      have hpoly : (1 + X : Polynomial (ZMod p)) ^ (p ^ 2) = 1 + X ^ (p ^ 2) := by
        rw [pow_two, pow_mul, add_pow_char (1 : Polynomial (ZMod p)) X,
          add_pow_char (1 ^ p : Polynomial (ZMod p)) (X ^ p),
          one_pow, one_pow, ← pow_mul, ← pow_two]
      have hcoeff := congr_arg (fun f => f.coeff k) hpoly
      rw [coeff_one_add_X_pow, coeff_add, coeff_one, coeff_X_pow,
        if_neg (by have := (Finset.mem_Ico.mp hk).1; omega),
        if_neg (ne_of_lt (Finset.mem_Ico.mp hk).2), add_zero] at hcoeff
      exact hcoeff
    have hnum_le : ‖πL 3 ^ (p ^ 2) - πL 1‖ ≤ ν 1 := by
      rw [hdiff, norm_neg]
      refine norm_sum_le_of_integers hIntL _ _ (hν_nonneg 1) fun k hk => ?_
      obtain ⟨m, hm⟩ := hch_dvd k hk
      rw [hm, Nat.cast_mul, norm_mul, norm_mul, hnorm_pL]
      have hm_le : ‖(m : L)‖ ≤ 1 := (hIntL _).mp ⟨(m : B), by simp⟩
      have hpow_le : ‖πL 3 ^ k‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hπL_le1 3)
      calc ν 1 * ‖(m : L)‖ * ‖πL 3 ^ k‖ ≤ ν 1 * 1 * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hm_le (hν_nonneg 1)) hpow_le (norm_nonneg _) (by positivity)
        _ = ν 1 := by ring
    have hdiv : πL 3 ^ (p ^ 2) / πL 1 - 1 = (πL 3 ^ (p ^ 2) - πL 1) / πL 1 := by
      field_simp [hπL_ne 1 le_rfl]
    rw [hdiv, norm_div, hπ1_norm]
    calc ‖πL 3 ^ (p ^ 2) - πL 1‖ / ν (1 / ((p : ℝ) - 1))
        ≤ ν 1 / ν (1 / ((p : ℝ) - 1)) := div_le_div_of_nonneg_right hnum_le (hν_nonneg _)
      _ = ν (1 - 1 / ((p : ℝ) - 1)) := hν_div _ _
      _ ≤ ν (1 / ((p : ℝ) - 1)) := hν_anti (by
          have hpm1 : (2 : ℝ) ≤ (p : ℝ) - 1 := by linarith
          have hpos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
          rw [le_sub_iff_add_le, ← two_mul, mul_one_div, div_le_one hpos]
          exact hpm1)
  have hx1_pow_p : ‖aeval (πL 3) (wittX1 p) ^ p - 1‖ ≤ ν (1 / ((p : ℝ) - 1)) := by
    have hx1_sub : ‖aeval (πL 3) (wittX1 p) - 1‖ ≤ ν (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
      let g := wittX1 p
      have has : aeval (πL 3) g - 1 =
          ((g.coeff 0 - 1 : ℤ) : L) + ∑ j ∈ Finset.Ico 1 (g.natDegree + 1), (g.coeff j : L) * πL 3 ^ j := by
        have h := congr_arg (aeval (πL 3)) g.as_sum_range_C_mul_X_pow
        simp only [map_sum, map_mul, map_pow, aeval_C, aeval_X] at h
        simp only [eq_intCast] at h
        rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos g.natDegree), pow_zero, mul_one] at h
        rw [Int.cast_sub, Int.cast_one]
        linear_combination h
      rw [has]
      refine le_trans (norm_add_le_max_of_integers hIntL _ _) (max_le ?_ ?_)
      · have h0 : g.coeff 0 - 1 = -(p : ℤ) ^ (p - 1) := by
          dsimp [g]; rw [coeff_zero_eq_eval_zero, wittX1_eval_zero p]; ring
        rw [h0, Int.cast_neg, Int.cast_pow, Int.cast_natCast, norm_neg, norm_pow, hnorm_pL, hν_pow]
        apply hν_anti
        have h1 : (1 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) * 1 := by
          rw [mul_one, Nat.cast_sub hp_prime.one_le, Nat.cast_one]; linarith
        have h2 : 1 / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 := by
          rw [div_le_one (by nlinarith)]; nlinarith
        linarith
      · refine norm_sum_le_of_integers hIntL _ _ (hν_nonneg _) fun j hj => ?_
        have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
        rw [norm_mul, norm_pow, hπ3_norm, hν_pow]
        by_cases hjp : j < p
        · have hp_sq : p ≤ (p - 1) ^ 2 := by
            have hp3Z : (3 : ℤ) ≤ p := by exact_mod_cast hp3
            zify [hp_prime.one_le]; nlinarith
          have hj_le_sq : j ≤ (p - 1) ^ 2 := by omega
          have hndvd : ¬ p ∣ j := Nat.not_dvd_of_pos_of_lt (by omega) hjp
          have hmod := wittX1_coeff_mod p hj1 hj_le_sq hndvd
          have hne_sq : j ≠ (p - 1) ^ 2 := by omega
          rw [if_neg hne_sq] at hmod
          have hdvd : (p : ℤ) ∣ g.coeff j := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hmod
          obtain ⟨c, hc⟩ := hdvd
          rw [hc, Int.cast_mul, Int.cast_natCast, norm_mul, hnorm_pL]
          have hc_le : ‖(c : L)‖ ≤ 1 := (hIntL _).mp ⟨(c : B), by simp⟩
          have hpow_le : ν ((j : ℝ) * (1 / ((p : ℝ) ^ 2 * ((p : ℝ) - 1)))) ≤ 1 := by
            calc ν ((j : ℝ) * (1 / ((p : ℝ) ^ 2 * ((p : ℝ) - 1))))
                ≤ ν 0 := hν_anti (mul_nonneg (Nat.cast_nonneg j)
                  (div_nonneg zero_le_one (mul_nonneg (sq_nonneg _) hpm1_pos.le)))
              _ = 1 := hν_zero
          calc ν 1 * ‖(c : L)‖ * ν ((j : ℝ) * (1 / ((p : ℝ) ^ 2 * ((p : ℝ) - 1))))
              ≤ ν 1 * 1 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left hc_le (hν_nonneg 1)) hpow_le (hν_nonneg _) (by positivity)
            _ = ν 1 := by ring
            _ ≤ ν (1 / ((p : ℝ) * ((p : ℝ) - 1))) := hν_anti (by rw [div_le_one (by nlinarith)]; nlinarith)
        · push Not at hjp
          have hc_le : ‖(g.coeff j : L)‖ ≤ 1 := (hIntL _).mp ⟨(g.coeff j : B), by simp⟩
          have hle_exp : 1 / ((p : ℝ) * ((p : ℝ) - 1)) ≤
              (j : ℝ) * (1 / ((p : ℝ) ^ 2 * ((p : ℝ) - 1))) := by
            have hjR : (p : ℝ) ≤ (j : ℝ) := by exact_mod_cast hjp
            have hpos : (0 : ℝ) < (p : ℝ) ^ 2 * ((p : ℝ) - 1) := by nlinarith
            have heq : (p : ℝ) * (1 / ((p : ℝ) ^ 2 * ((p : ℝ) - 1))) = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
              field_simp [hp_pos.ne', show (p : ℝ) - 1 ≠ 0 by linarith]
            rw [← heq]
            exact mul_le_mul_of_nonneg_right hjR (by positivity)
          calc ‖(g.coeff j : L)‖ * ν ((j : ℝ) * (1 / ((p : ℝ) ^ 2 * ((p : ℝ) - 1))))
              ≤ 1 * ν (1 / ((p : ℝ) * ((p : ℝ) - 1))) := mul_le_mul hc_le (hν_anti hle_exp) (hν_nonneg _) zero_le_one
            _ = ν (1 / ((p : ℝ) * ((p : ℝ) - 1))) := one_mul _
    let δ : L := aeval (πL 3) (wittX1 p) - 1
    have h1δ : aeval (πL 3) (wittX1 p) = 1 + δ := by dsimp [δ]; ring
    rw [h1δ, add_comm (1 : L) δ, add_pow, ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos p)]
    simp only [pow_zero, one_pow, Nat.choose_zero_right, Nat.cast_one, mul_one,
      add_sub_cancel_left]
    refine norm_sum_le_of_integers hIntL _ _ (hν_nonneg _) fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hkle : k ≤ p := by have := (Finset.mem_Ico.mp hk).2; omega
    by_cases hkp : k = p
    · rw [hkp]
      simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, norm_pow]
      calc ‖δ‖ ^ p ≤ (ν (1 / ((p : ℝ) * ((p : ℝ) - 1)))) ^ p := pow_le_pow_left₀ (norm_nonneg _) hx1_sub p
        _ = ν ((p : ℝ) * (1 / ((p : ℝ) * ((p : ℝ) - 1)))) := hν_pow _ _
        _ = ν (1 / ((p : ℝ) - 1)) := by congr 1; field_simp [hp_pos.ne', show (p : ℝ) - 1 ≠ 0 by linarith]
    · have hklt : k < p := by omega
      obtain ⟨m, hm⟩ := hp_prime.dvd_choose_self (by omega) hklt
      rw [hm, Nat.cast_mul, norm_mul, norm_mul, norm_pow, hnorm_pL]
      have hm_le : ‖(m : L)‖ ≤ 1 := (hIntL _).mp ⟨(m : B), by simp⟩
      have hδ_le1 : ‖δ‖ ≤ 1 := le_trans hx1_sub (by
        calc ν (1 / ((p : ℝ) * ((p : ℝ) - 1)))
            ≤ ν 0 := hν_anti (div_nonneg zero_le_one (mul_nonneg hp_pos.le hpm1_pos.le))
          _ = 1 := hν_zero)
      have hpow_le : ‖δ‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg _) hδ_le1
      calc ‖δ‖ ^ k * (ν 1 * ‖(m : L)‖) ≤ 1 * (ν 1 * 1) :=
            mul_le_mul hpow_le (mul_le_mul_of_nonneg_left hm_le (hν_nonneg 1)) (by positivity) zero_le_one
        _ = ν 1 := by ring
        _ ≤ ν (1 / ((p : ℝ) - 1)) := hν_anti (by rw [div_le_one (by linarith)]; linarith)
  have hx1_norm : ‖aeval (πL 3) (wittX1 p) ^ p‖ = 1 := by
    have hlt : ‖aeval (πL 3) (wittX1 p) ^ p - 1‖ < 1 := by
      calc ‖aeval (πL 3) (wittX1 p) ^ p - 1‖
          ≤ ν (1 / ((p : ℝ) - 1)) := hx1_pow_p
        _ < ν 0 := Real.rpow_lt_rpow_of_exponent_lt hp_gt1 (by
            rw [neg_zero, neg_lt_zero]; exact div_pos zero_lt_one hpm1_pos)
        _ = 1 := hν_zero
    have hne : ‖aeval (πL 3) (wittX1 p) ^ p - 1‖ ≠ ‖(1 : L)‖ := by rw [norm_one]; exact hlt.ne
    have hmax := norm_add_eq_max_of_ne hIntL hne
    rw [sub_add_cancel, norm_one, max_eq_right hlt.le] at hmax
    exact hmax
  have hx1_ne : aeval (πL 3) (wittX1 p) ≠ 0 := by
    intro h0; rw [h0, zero_pow hp_prime.ne_zero, norm_zero] at hx1_norm; exact zero_ne_one hx1_norm
  have hx2_norm : ∀ n : ℕ, ‖aeval (πL (n + 3)) (wittX2 p)‖ ≤ ‖πL (n + 3)‖ := by
    intro n
    let g := wittX2 p
    have has : aeval (πL (n + 3)) g =
        (g.coeff 0 : L) + ∑ j ∈ Finset.Ico 1 (g.natDegree + 1), (g.coeff j : L) * πL (n + 3) ^ j := by
      have h := congr_arg (aeval (πL (n + 3))) g.as_sum_range_C_mul_X_pow
      simp only [map_sum, map_mul, map_pow, aeval_C, aeval_X] at h
      simp only [eq_intCast] at h
      rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos g.natDegree), pow_zero, mul_one] at h
      exact h
    rw [has]
    refine le_trans (norm_add_le_max_of_integers hIntL _ _) (max_le ?_ ?_)
    · obtain ⟨c, hc⟩ := wittX2_eval_zero_dvd p
      have hc0 : g.coeff 0 = (p : ℤ) * c := by dsimp [g]; rw [coeff_zero_eq_eval_zero]; exact hc
      rw [hc0, Int.cast_mul, Int.cast_natCast, norm_mul, hnorm_pL, hπL_norm (n + 3) (by omega)]
      have hc_le : ‖(c : L)‖ ≤ 1 := (hIntL _).mp ⟨(c : B), by simp⟩
      calc ν 1 * ‖(c : L)‖ ≤ ν 1 * 1 := mul_le_mul_of_nonneg_left hc_le (hν_nonneg 1)
        _ = ν 1 := mul_one _
        _ ≤ ν (1 / ((p : ℝ) ^ (n + 3 - 1) * ((p : ℝ) - 1))) := hν_anti (by
            rw [div_le_one (by positivity)]
            have h1 : (1 : ℝ) ≤ (p : ℝ) ^ (n + 3 - 1) := one_le_pow₀ hp_gt1.le
            nlinarith)
    · refine norm_sum_le_of_integers hIntL _ _ (norm_nonneg _) fun j hj => ?_
      have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
      rw [norm_mul, norm_pow]
      have hc_le : ‖(g.coeff j : L)‖ ≤ 1 := (hIntL _).mp ⟨(g.coeff j : B), by simp⟩
      have hpow_le : ‖πL (n + 3)‖ ^ j ≤ ‖πL (n + 3)‖ := by
        calc ‖πL (n + 3)‖ ^ j ≤ ‖πL (n + 3)‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg _) (hπL_le1 _) hj1
          _ = ‖πL (n + 3)‖ := pow_one _
      calc ‖(g.coeff j : L)‖ * ‖πL (n + 3)‖ ^ j ≤ 1 * ‖πL (n + 3)‖ :=
            mul_le_mul hc_le hpow_le (by positivity) zero_le_one
        _ = ‖πL (n + 3)‖ := one_mul _
  have hf_norm : ∀ n : ℕ, ‖f n‖ ≤ ν (-((p : ℝ) + 1) / (p : ℝ) ^ (n + 2)) := by
    intro n
    dsimp [f]
    rw [norm_div, norm_neg, norm_pow]
    calc ‖aeval (πL (n + 3)) (wittX2 p)‖ / ‖πL (n + 3)‖ ^ (p ^ 2)
        ≤ ‖πL (n + 3)‖ / ‖πL (n + 3)‖ ^ (p ^ 2) :=
          div_le_div_of_nonneg_right (hx2_norm n) (pow_nonneg (norm_nonneg _) _)
      _ = ν (1 / ((p : ℝ) ^ (n + 2) * ((p : ℝ) - 1))) /
            ν (((p ^ 2 : ℕ) : ℝ) * (1 / ((p : ℝ) ^ (n + 2) * ((p : ℝ) - 1)))) := by
          rw [hπL_norm (n + 3) (by omega), show n + 3 - 1 = n + 2 by omega, hν_pow]
      _ = ν (1 / ((p : ℝ) ^ (n + 2) * ((p : ℝ) - 1)) -
            ((p ^ 2 : ℕ) : ℝ) * (1 / ((p : ℝ) ^ (n + 2) * ((p : ℝ) - 1)))) := hν_div _ _
      _ = ν (-((p : ℝ) + 1) / (p : ℝ) ^ (n + 2)) := by
          congr 1
          rw [Nat.cast_pow]
          have hne1 : (p : ℝ) - 1 ≠ 0 := by linarith
          have hne2 : (p : ℝ) ^ (n + 2) ≠ 0 := pow_ne_zero _ hp_pos.ne'
          field_simp [hne1, hne2]
          ring
  have hf_norm0 : ∀ n : ℕ, ‖f n‖ ≤ ν (-((p : ℝ) + 1) / (p : ℝ) ^ 2) := fun n =>
    le_trans (hf_norm n) (hν_anti (by
      have h1 : (p : ℝ) ^ 2 ≤ (p : ℝ) ^ (n + 2) := pow_le_pow_right₀ hp_gt1.le (by omega)
      have hpos : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
      have hpos2 : (0 : ℝ) < (p : ℝ) ^ (n + 2) := by positivity
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (by positivity) hpos h1))
  have hf_norm_succ : ∀ n : ℕ, ‖f (n + 1)‖ ≤ ν (-((p : ℝ) + 1) / (p : ℝ) ^ 3) := fun n =>
    le_trans (hf_norm (n + 1)) (hν_anti (by
      have h1 : (p : ℝ) ^ 3 ≤ (p : ℝ) ^ (n + 1 + 2) := pow_le_pow_right₀ hp_gt1.le (by omega)
      have hpos : (0 : ℝ) < (p : ℝ) ^ 3 := by positivity
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (by positivity) hpos h1))
  exact ⟨hπ_step_dvd, hπ1_pm1, hπ3_p2_div_π1, hx1_pow_p, hx1_norm, hx1_ne,
    hx2_norm, hf_norm, hf_norm0, hf_norm_succ⟩

private lemma part2_construct_bounds {p : ℕ} [Fact p.Prime] (hpodd : p ≠ 2)
    {K L A B : Type} [NormedField K] [CharZero K] [NormedAlgebra ℚ_[p] K]
    [NormedField L] [NormedAlgebra K L]
    [CommRing A] [IsDomain A] [CharZero A]
    [CommRing B] [IsDomain B] [CharZero B]
    [Algebra A K] [IsFractionRing A K] [Algebra B L] [IsFractionRing B L]
    (hIntK : ∀ x : K, x ∈ Set.range (algebraMap A K) ↔ ‖x‖ ≤ 1)
    (hIntL : ∀ x : L, x ∈ Set.range (algebraMap B L) ↔ ‖x‖ ≤ 1)
    (i : A →+* B) (hincl : ∀ x, algebraMap B L (i x) = algebraMap K L (algebraMap A K x))
    (ζ : ℕ → A) (hζ0 : ζ 0 = 1) (hζ1 : IsPrimitiveRoot (ζ 1) p)
    (hζ : ∀ n, ζ (n + 1) ^ p = ζ n) :
    let π : ℕ → A := fun n => ζ n - 1
    let πL : ℕ → L := fun n => algebraMap B L (i (π n))
    let ν : ℝ → ℝ := fun q => (p : ℝ) ^ (-q)
    let c₀ : ℝ := 1 / ((p : ℝ) ^ 2 * ((p : ℝ) - 1))
    let f : ℕ → L := fun n => -aeval (πL (n + 3)) (wittX2 p) / πL (n + 3) ^ (p ^ 2)
    (∀ n : ℕ, (p : A) ∣ π (n + 1) ^ p - π n) ∧
    ‖(p : L) / πL 1 ^ (p - 1) + 1‖ ≤ ν (1 / ((p : ℝ) - 1)) ∧
    ‖πL 3 ^ (p ^ 2) / πL 1 - 1‖ ≤ ν (1 / ((p : ℝ) - 1)) ∧
    ‖aeval (πL 3) (wittX1 p) ^ p - 1‖ ≤ ν (1 / ((p : ℝ) - 1)) ∧
    ‖aeval (πL 3) (wittX1 p) ^ p‖ = 1 ∧
    aeval (πL 3) (wittX1 p) ≠ 0 ∧
    (∀ n : ℕ, ‖aeval (πL (n + 3)) (wittX2 p)‖ ≤ ‖πL (n + 3)‖) ∧
    (∀ n : ℕ, ‖f n‖ ≤ ν (-((p : ℝ) + 1) / (p : ℝ) ^ (n + 2))) ∧
    (∀ n : ℕ, ‖f n‖ ≤ ν (-((p : ℝ) + 1) / (p : ℝ) ^ 2)) ∧
    (∀ n : ℕ, ‖f (n + 1)‖ ≤ ν (-((p : ℝ) + 1) / (p : ℝ) ^ 3)) ∧
    (∀ n : ℕ, ‖f (n + 1) ^ p - f n‖ ≤ ν c₀) := by
  intro π πL ν c₀ f
  have hp_prime : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by have := hp_prime.two_le; omega
  have hodd : Odd p := hp_prime.odd_of_ne_two hpodd
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
  have hp_ge3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.one_lt
  have hν_nonneg : ∀ q : ℝ, 0 ≤ ν q := fun q => Real.rpow_nonneg hp_pos.le _
  have hν_pos : ∀ q : ℝ, 0 < ν q := fun q => Real.rpow_pos_of_pos hp_pos _
  have hν_anti : ∀ {q₁ q₂ : ℝ}, q₁ ≤ q₂ → ν q₂ ≤ ν q₁ := fun h =>
    Real.rpow_le_rpow_of_exponent_le hp_gt1.le (neg_le_neg h)
  have hν_mul : ∀ q₁ q₂ : ℝ, ν q₁ * ν q₂ = ν (q₁ + q₂) := fun q₁ q₂ => by
    dsimp [ν]; rw [← Real.rpow_add hp_pos, neg_add]
  have hν_div : ∀ q₁ q₂ : ℝ, ν q₁ / ν q₂ = ν (q₁ - q₂) := fun q₁ q₂ => by
    dsimp [ν]; rw [← Real.rpow_sub hp_pos]; ring_nf
  have hν_pow : ∀ (q : ℝ) (k : ℕ), (ν q) ^ k = ν ((k : ℝ) * q) := fun q k => by
    dsimp [ν]; rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]; ring_nf
  have hν_one : ν 1 = (p : ℝ)⁻¹ := by simp [ν, Real.rpow_neg_one]
  have hπL_eq : ∀ n, πL n = algebraMap K L (algebraMap A K (π n)) := fun n => hincl (π n)
  have hπL_norm : ∀ n, 1 ≤ n → ‖πL n‖ = ν (1 / ((p : ℝ) ^ (n - 1) * ((p : ℝ) - 1))) := by
    intro n hn
    rw [hπL_eq n, norm_algebraMap_eq]
    have h := norm_pi_rpow hIntK ζ hζ0 hζ1 hζ n hn
    simpa [ν, π, neg_div] using h
  have hπL_ne : ∀ n, 1 ≤ n → πL n ≠ 0 := fun n hn h0 => by
    have := hπL_norm n hn
    rw [h0, norm_zero] at this
    exact (hν_pos _).ne this
  have hπL_le1 : ∀ n, ‖πL n‖ ≤ 1 := fun n => (hIntL _).mp ⟨i (π n), rfl⟩
  have hnorm_pL : ‖(p : L)‖ = ν 1 := by
    have : (p : L) = algebraMap K L (p : K) := by simp
    rw [this, norm_algebraMap_eq, norm_natCast_p, hν_one]
  obtain ⟨hπ_step_dvd, hπ1_pm1, hπ3_p2_div_π1, hx1_pow_p, hx1_norm, hx1_ne,
    hx2_norm, hf_norm, hf_norm0, hf_norm_succ⟩ :=
    part2_construct_bounds1 hpodd hIntK hIntL i hincl ζ hζ0 hζ1 hζ
  dsimp only at hπ_step_dvd hπ1_pm1 hπ3_p2_div_π1 hx1_pow_p hx1_norm hx1_ne hx2_norm hf_norm hf_norm0 hf_norm_succ
  have hf_step : ∀ n : ℕ, ‖f (n + 1) ^ p - f n‖ ≤ ν c₀ := by
    intro n
    dsimp [f]
    rw [div_pow, hodd.neg_pow, ← pow_mul, show p ^ 2 * p = p ^ 3 by ring]
    have hnum_split :
        -aeval (πL (n + 4)) (wittX2 p) ^ p / πL (n + 4) ^ (p ^ 3) -
          -aeval (πL (n + 3)) (wittX2 p) / πL (n + 3) ^ (p ^ 2) =
        -((aeval (πL (n + 4)) (wittX2 p) ^ p - aeval (πL (n + 4) ^ p) (wittX2 p)) / πL (n + 4) ^ (p ^ 3)) -
        ((aeval (πL (n + 4) ^ p) (wittX2 p) - aeval (πL (n + 3)) (wittX2 p)) / πL (n + 4) ^ (p ^ 3)) +
        aeval (πL (n + 3)) (wittX2 p) * (πL (n + 4) ^ (p ^ 3) - πL (n + 3) ^ (p ^ 2)) /
          (πL (n + 4) ^ (p ^ 3) * πL (n + 3) ^ (p ^ 2)) := by
      have h1 := pow_ne_zero (p ^ 3) (hπL_ne (n + 4) (by omega))
      have h2 := pow_ne_zero (p ^ 2) (hπL_ne (n + 3) (by omega))
      field_simp [h1, h2]
      ring
    rw [hnum_split]
    have hden3 : ‖πL (n + 3) ^ (p ^ 2)‖ = ν (1 / ((p : ℝ) ^ n * ((p : ℝ) - 1))) := by
      rw [norm_pow, hπL_norm (n + 3) (by omega), show n + 3 - 1 = n + 2 by omega, hν_pow, Nat.cast_pow]
      congr 1; field_simp [hp_pos.ne', show (p : ℝ) - 1 ≠ 0 by linarith]
      rw [pow_add]; ring
    have hden4 : ‖πL (n + 4) ^ (p ^ 3)‖ = ν (1 / ((p : ℝ) ^ n * ((p : ℝ) - 1))) := by
      rw [norm_pow, hπL_norm (n + 4) (by omega), show n + 4 - 1 = n + 3 by omega, hν_pow, Nat.cast_pow]
      congr 1; field_simp [hp_pos.ne', show (p : ℝ) - 1 ≠ 0 by linarith]
      rw [pow_add]; ring
    have hbound1 : c₀ ≤ 1 - 1 / ((p : ℝ) ^ n * ((p : ℝ) - 1)) := by
      dsimp [c₀]
      have h1 : 1 / ((p : ℝ) ^ n * ((p : ℝ) - 1)) ≤ 1 / ((p : ℝ) - 1) :=
        div_le_div_of_nonneg_left zero_le_one (by linarith)
          (le_mul_of_one_le_left (by linarith) (one_le_pow₀ hp_gt1.le))
      have h2 : 1 / ((p : ℝ) ^ 2 * ((p : ℝ) - 1)) ≤ 1 / ((p : ℝ) - 1) :=
        div_le_div_of_nonneg_left zero_le_one (by linarith)
          (le_mul_of_one_le_left (by linarith) (by nlinarith))
      have h3 : 1 / ((p : ℝ) - 1) + 1 / ((p : ℝ) - 1) ≤ 1 := by
        rw [← add_div, show (1 : ℝ) + 1 = 2 by norm_num, div_le_one (by linarith)]; linarith
      linarith
    have hterm1 : ‖(aeval (πL (n + 4)) (wittX2 p) ^ p - aeval (πL (n + 4) ^ p) (wittX2 p)) /
        πL (n + 4) ^ (p ^ 3)‖ ≤ ν c₀ := by
      rw [norm_div, hden4]
      obtain ⟨c, hc⟩ := poly_eval_pow_sub_eval_pow_dvd (p := p) (wittX2 p) (i (π (n + 4)))
      have hL : aeval (πL (n + 4)) (wittX2 p) ^ p - aeval (πL (n + 4) ^ p) (wittX2 p) =
          (p : L) * algebraMap B L c := by
        have := congr_arg (algebraMap B L) hc
        simp only [map_sub, map_pow, map_mul, map_natCast, map_aeval_int] at this
        exact this
      rw [hL, norm_mul, hnorm_pL]
      have hc_le : ‖algebraMap B L c‖ ≤ 1 := (hIntL _).mp ⟨c, rfl⟩
      calc ν 1 * ‖algebraMap B L c‖ / ν (1 / ((p : ℝ) ^ n * ((p : ℝ) - 1)))
          ≤ ν 1 * 1 / ν (1 / ((p : ℝ) ^ n * ((p : ℝ) - 1))) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc_le (hν_nonneg 1)) (hν_nonneg _)
        _ = ν (1 - 1 / ((p : ℝ) ^ n * ((p : ℝ) - 1))) := by rw [mul_one, hν_div]
        _ ≤ ν c₀ := hν_anti hbound1
    have hterm2 : ‖(aeval (πL (n + 4) ^ p) (wittX2 p) - aeval (πL (n + 3)) (wittX2 p)) /
        πL (n + 4) ^ (p ^ 3)‖ ≤ ν c₀ := by
      rw [norm_div, hden4]
      have hdvd1 : (p : A) ∣ π (n + 4) ^ p - π (n + 3) := hπ_step_dvd (n + 3)
      have hdvd2 : (p : A) ∣ aeval (π (n + 4) ^ p) (wittX2 p) - aeval (π (n + 3)) (wittX2 p) :=
        dvd_trans hdvd1 (poly_sub_dvd_eval_sub_eval (wittX2 p) _ _)
      obtain ⟨c, hc⟩ := hdvd2
      have hL : aeval (πL (n + 4) ^ p) (wittX2 p) - aeval (πL (n + 3)) (wittX2 p) =
          (p : L) * algebraMap B L (i c) := by
        have := congr_arg (fun x => algebraMap B L (i x)) hc
        simp only [map_sub, map_pow, map_mul, map_natCast, map_aeval_int] at this
        exact this
      rw [hL, norm_mul, hnorm_pL]
      have hc_le : ‖algebraMap B L (i c)‖ ≤ 1 := (hIntL _).mp ⟨i c, rfl⟩
      calc ν 1 * ‖algebraMap B L (i c)‖ / ν (1 / ((p : ℝ) ^ n * ((p : ℝ) - 1)))
          ≤ ν 1 * 1 / ν (1 / ((p : ℝ) ^ n * ((p : ℝ) - 1))) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc_le (hν_nonneg 1)) (hν_nonneg _)
        _ = ν (1 - 1 / ((p : ℝ) ^ n * ((p : ℝ) - 1))) := by rw [mul_one, hν_div]
        _ ≤ ν c₀ := hν_anti hbound1
    have hterm3 : ‖aeval (πL (n + 3)) (wittX2 p) * (πL (n + 4) ^ (p ^ 3) - πL (n + 3) ^ (p ^ 2)) /
        (πL (n + 4) ^ (p ^ 3) * πL (n + 3) ^ (p ^ 2))‖ ≤ ν c₀ := by
      rw [norm_div, norm_mul, norm_mul, hden4, hden3, hν_mul]
      have hdvd_p2 : (p : A) ^ 2 ∣ (π (n + 4) ^ p) ^ (p ^ 2) - π (n + 3) ^ (p ^ 2) := by
        have h1 : (p : A) ^ 2 ∣ (π (n + 4) ^ p) ^ p - π (n + 3) ^ p :=
          pow_sub_pow_of_sub_dvd_p (hπ_step_dvd (n + 3))
        have h2 : (p : A) ^ 2 ∣ ((π (n + 4) ^ p) ^ p) ^ p - (π (n + 3) ^ p) ^ p :=
          dvd_trans h1 (sub_dvd_pow_sub_pow _ _ p)
        simpa only [← pow_mul, ← pow_two, mul_comm p] using h2
      obtain ⟨c, hc⟩ := hdvd_p2
      have hL : πL (n + 4) ^ (p ^ 3) - πL (n + 3) ^ (p ^ 2) = (p : L) ^ 2 * algebraMap B L (i c) := by
        have := congr_arg (fun x => algebraMap B L (i x)) hc
        simp only [map_sub, map_pow, map_mul, map_natCast, ← pow_mul, show p * p ^ 2 = p ^ 3 by ring] at this
        exact this
      rw [hL, norm_mul, norm_pow, hnorm_pL, hν_pow]
      have hc_le : ‖algebraMap B L (i c)‖ ≤ 1 := (hIntL _).mp ⟨i c, rfl⟩
      have hx2_le : ‖aeval (πL (n + 3)) (wittX2 p)‖ ≤ 1 := le_trans (hx2_norm n) (hπL_le1 _)
      calc ‖aeval (πL (n + 3)) (wittX2 p)‖ * (ν ((2 : ℕ) * 1) * ‖algebraMap B L (i c)‖) /
            ν (1 / ((p : ℝ) ^ n * ((p : ℝ) - 1)) + 1 / ((p : ℝ) ^ n * ((p : ℝ) - 1)))
          ≤ 1 * (ν 2 * 1) /
            ν (1 / ((p : ℝ) ^ n * ((p : ℝ) - 1)) + 1 / ((p : ℝ) ^ n * ((p : ℝ) - 1))) := by
            apply div_le_div_of_nonneg_right _ (hν_nonneg _)
            exact mul_le_mul hx2_le (by simpa using mul_le_mul_of_nonneg_left hc_le (hν_nonneg 2))
              (by positivity) zero_le_one
        _ = ν (2 - (1 / ((p : ℝ) ^ n * ((p : ℝ) - 1)) + 1 / ((p : ℝ) ^ n * ((p : ℝ) - 1)))) := by
            rw [one_mul, mul_one, hν_div]
        _ ≤ ν c₀ := hν_anti (by have hc₀_pos : 0 < c₀ := (by dsimp [c₀]; positivity); linarith)
    refine le_trans (norm_add_le_max_of_integers hIntL _ _) (max_le ?_ hterm3)
    refine le_trans (norm_sub_le_max_of_integers hIntL _ _) (max_le ?_ hterm2)
    rw [norm_neg]; exact hterm1
  exact ⟨hπ_step_dvd, hπ1_pm1, hπ3_p2_div_π1, hx1_pow_p, hx1_norm, hx1_ne,
    hx2_norm, hf_norm, hf_norm0, hf_norm_succ, hf_step⟩

private lemma part2_construct_z1_expand {p : ℕ} [Fact p.Prime] (hpodd : p ≠ 2)
    {K L A B : Type} [NormedField K] [CharZero K] [NormedAlgebra ℚ_[p] K]
    [NormedField L] [NormedAlgebra K L]
    [CommRing A] [IsDomain A] [CharZero A]
    [CommRing B] [IsDomain B] [CharZero B]
    [Algebra A K] [IsFractionRing A K] [Algebra B L] [IsFractionRing B L]
    (hIntK : ∀ x : K, x ∈ Set.range (algebraMap A K) ↔ ‖x‖ ≤ 1)
    (hIntL : ∀ x : L, x ∈ Set.range (algebraMap B L) ↔ ‖x‖ ≤ 1)
    (i : A →+* B) (hincl : ∀ x, algebraMap B L (i x) = algebraMap K L (algebraMap A K x))
    (ζ : ℕ → A) (hζ0 : ζ 0 = 1) (hζ1 : IsPrimitiveRoot (ζ 1) p)
    (hζ : ∀ n, ζ (n + 1) ^ p = ζ n) :
    let π : ℕ → A := fun n => ζ n - 1
    let πL : ℕ → L := fun n => algebraMap B L (i (π n))
    let ν : ℝ → ℝ := fun q => (p : ℝ) ^ (-q)
    let c₀ : ℝ := 1 / ((p : ℝ) ^ 2 * ((p : ℝ) - 1))
    ∀ x : L, ‖x‖ ≤ ν (-((p : ℝ) + 1) / (p : ℝ) ^ 3) →
      ‖((1 + πL 1 * x) ^ p - 1) / πL 1 ^ p - (x ^ p - x)‖ ≤ ν c₀ := by
  intro π πL ν c₀ x hx
  have hp_prime : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by have := hp_prime.two_le; omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
  have hp_ge3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.one_lt
  have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hν_nonneg : ∀ q : ℝ, 0 ≤ ν q := fun q => Real.rpow_nonneg hp_pos.le _
  have hν_pos : ∀ q : ℝ, 0 < ν q := fun q => Real.rpow_pos_of_pos hp_pos _
  have hν_anti : ∀ {q₁ q₂ : ℝ}, q₁ ≤ q₂ → ν q₂ ≤ ν q₁ := fun h =>
    Real.rpow_le_rpow_of_exponent_le hp_gt1.le (neg_le_neg h)
  have hν_mul : ∀ q₁ q₂ : ℝ, ν q₁ * ν q₂ = ν (q₁ + q₂) := fun q₁ q₂ => by
    dsimp [ν]; rw [← Real.rpow_add hp_pos, neg_add]
  have hν_div : ∀ q₁ q₂ : ℝ, ν q₁ / ν q₂ = ν (q₁ - q₂) := fun q₁ q₂ => by
    dsimp [ν]; rw [← Real.rpow_sub hp_pos]; ring_nf
  have hν_pow : ∀ (q : ℝ) (k : ℕ), (ν q) ^ k = ν ((k : ℝ) * q) := fun q k => by
    dsimp [ν]; rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]; ring_nf
  have hν_one : ν 1 = (p : ℝ)⁻¹ := by simp [ν, Real.rpow_neg_one]
  have hπL_eq : ∀ n, πL n = algebraMap K L (algebraMap A K (π n)) := fun n => hincl (π n)
  have hπL_norm : ∀ n, 1 ≤ n → ‖πL n‖ = ν (1 / ((p : ℝ) ^ (n - 1) * ((p : ℝ) - 1))) := by
    intro n hn
    rw [hπL_eq n, norm_algebraMap_eq]
    have h := norm_pi_rpow hIntK ζ hζ0 hζ1 hζ n hn
    simpa [ν, π, neg_div] using h
  have hπL_ne : ∀ n, 1 ≤ n → πL n ≠ 0 := fun n hn h0 => by
    have := hπL_norm n hn
    rw [h0, norm_zero] at this
    exact (hν_pos _).ne this
  have hnorm_pL : ‖(p : L)‖ = ν 1 := by
    have : (p : L) = algebraMap K L (p : K) := by simp
    rw [this, norm_algebraMap_eq, norm_natCast_p, hν_one]
  have hπ1_norm : ‖πL 1‖ = ν (1 / ((p : ℝ) - 1)) := by simpa using hπL_norm 1 le_rfl
  obtain ⟨_, hπ1_pm1, _, _, _, _, _, _, _, _, _⟩ :=
    part2_construct_bounds hpodd hIntK hIntL i hincl ζ hζ0 hζ1 hζ
  dsimp only at hπ1_pm1
  have hbin : (1 + πL 1 * x) ^ p - 1 =
      πL 1 ^ p * x ^ p + (p : L) * πL 1 * x +
      ∑ k ∈ Finset.Ico 2 p, (p.choose k : L) * (πL 1 * x) ^ k := by
    rw [add_comm (1 : L), add_pow, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one,
      Nat.choose_self, Nat.cast_one, mul_one, ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hp_prime.pos,
      pow_zero, one_pow, Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul,
      Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < p), pow_one, one_pow, Nat.choose_one_right,
      mul_one]
    have hcongr : ∀ k ∈ Finset.Ico 2 p, (πL 1 * x) ^ k * 1 ^ (p - k) * (p.choose k : L) =
        (p.choose k : L) * (πL 1 * x) ^ k := fun k _ => by ring
    rw [Finset.sum_congr rfl hcongr, mul_pow]; ring
  have hsplit : ((1 + πL 1 * x) ^ p - 1) / πL 1 ^ p - (x ^ p - x) =
      ((p : L) / πL 1 ^ (p - 1) + 1) * x +
      ∑ k ∈ Finset.Ico 2 p, (p.choose k : L) * (πL 1 * x) ^ k / πL 1 ^ p := by
    rw [hbin, add_div, add_div, Finset.sum_div]
    have h1 := hπL_ne 1 le_rfl
    have hpow : πL 1 ^ p = πL 1 ^ (p - 1) * πL 1 := by rw [← pow_succ, Nat.sub_add_cancel hp_prime.one_le]
    rw [hpow]; field_simp [h1, pow_ne_zero (p - 1) h1]; ring
  rw [hsplit]
  have hlin : ‖((p : L) / πL 1 ^ (p - 1) + 1) * x‖ ≤ ν c₀ := by
    rw [norm_mul]
    calc ‖(p : L) / πL 1 ^ (p - 1) + 1‖ * ‖x‖
        ≤ ν (1 / ((p : ℝ) - 1)) * ν (-((p : ℝ) + 1) / (p : ℝ) ^ 3) :=
          mul_le_mul hπ1_pm1 hx (norm_nonneg _) (hν_nonneg _)
      _ = ν (1 / ((p : ℝ) - 1) + -((p : ℝ) + 1) / (p : ℝ) ^ 3) := hν_mul _ _
      _ ≤ ν c₀ := hν_anti (by
          dsimp [c₀]
          have h1 : ((p : ℝ) + 1) / (p : ℝ) ^ 3 ≤ ((p : ℝ) + 1) / (p : ℝ) ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
          have heq : 1 / ((p : ℝ) - 1) - ((p : ℝ) + 1) / (p : ℝ) ^ 2 =
              1 / ((p : ℝ) ^ 2 * ((p : ℝ) - 1)) := by
            field_simp [hp_pos.ne', show (p : ℝ) - 1 ≠ 0 by linarith]; ring
          rw [neg_div]; linarith)
  have hcross : ‖∑ k ∈ Finset.Ico 2 p, (p.choose k : L) * (πL 1 * x) ^ k / πL 1 ^ p‖ ≤ ν c₀ := by
    refine norm_sum_le_of_integers hIntL _ _ (hν_nonneg c₀) fun k hk => ?_
    have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
    have hkp : k < p := (Finset.mem_Ico.mp hk).2
    obtain ⟨m, hm⟩ := hp_prime.dvd_choose_self (by omega) hkp
    rw [hm, Nat.cast_mul, norm_div, norm_mul, norm_mul, norm_pow, norm_mul, hnorm_pL, norm_pow,
      hπ1_norm, hν_pow]
    have hm_le : ‖(m : L)‖ ≤ 1 := (hIntL _).mp ⟨(m : B), by simp⟩
    have hπ1x : ‖πL 1‖ * ‖x‖ ≤ ν (1 / ((p : ℝ) - 1) + -((p : ℝ) + 1) / (p : ℝ) ^ 3) := by
      rw [hπ1_norm, ← hν_mul]; exact mul_le_mul_of_nonneg_left hx (hν_nonneg _)
    have hexp_pos : 0 ≤ 1 / ((p : ℝ) - 1) + -((p : ℝ) + 1) / (p : ℝ) ^ 3 := by
      have hpos : (0 : ℝ) < (p : ℝ) ^ 3 * ((p : ℝ) - 1) := by positivity
      rw [neg_div, ← sub_eq_add_neg, sub_nonneg, div_le_div_iff₀ (by positivity) hpm1_pos]
      nlinarith
    have hpow_le : (‖πL 1‖ * ‖x‖) ^ k ≤ ν (2 * (1 / ((p : ℝ) - 1) + -((p : ℝ) + 1) / (p : ℝ) ^ 3)) := by
      calc (‖πL 1‖ * ‖x‖) ^ k
          ≤ (ν (1 / ((p : ℝ) - 1) + -((p : ℝ) + 1) / (p : ℝ) ^ 3)) ^ k :=
            pow_le_pow_left₀ (by positivity) hπ1x k
        _ = ν ((k : ℝ) * (1 / ((p : ℝ) - 1) + -((p : ℝ) + 1) / (p : ℝ) ^ 3)) := hν_pow _ _
        _ ≤ ν (2 * (1 / ((p : ℝ) - 1) + -((p : ℝ) + 1) / (p : ℝ) ^ 3)) :=
            hν_anti (mul_le_mul_of_nonneg_right (by exact_mod_cast hk2) hexp_pos)
    calc ν 1 * ‖(m : L)‖ * (ν (1 / ((p : ℝ) - 1)) * ‖x‖) ^ k / ν ((p : ℝ) * (1 / ((p : ℝ) - 1)))
        ≤ ν 1 * 1 * ν (2 * (1 / ((p : ℝ) - 1) + -((p : ℝ) + 1) / (p : ℝ) ^ 3)) /
            ν ((p : ℝ) * (1 / ((p : ℝ) - 1))) := by
          apply div_le_div_of_nonneg_right _ (hν_nonneg _)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hm_le (hν_nonneg 1))
            (by simpa [hπ1_norm] using hpow_le) (by positivity) (by positivity)
      _ = ν (1 + 2 * (1 / ((p : ℝ) - 1) + -((p : ℝ) + 1) / (p : ℝ) ^ 3) -
            (p : ℝ) * (1 / ((p : ℝ) - 1))) := by
          rw [mul_one, hν_mul, hν_div]
      _ ≤ ν c₀ := hν_anti (by
          dsimp [c₀]
          have hne1 : (p : ℝ) - 1 ≠ 0 := by linarith
          have hpos : (0 : ℝ) < (p : ℝ) ^ 3 * ((p : ℝ) - 1) := by positivity
          rw [← sub_nonneg]
          have hident : 1 + 2 * (1 / ((p : ℝ) - 1) + -((p : ℝ) + 1) / (p : ℝ) ^ 3) -
              (p : ℝ) * (1 / ((p : ℝ) - 1)) - 1 / ((p : ℝ) ^ 2 * ((p : ℝ) - 1)) =
              ((p : ℝ) ^ 3 - 2 * (p : ℝ) ^ 2 - (p : ℝ) + 2) / ((p : ℝ) ^ 3 * ((p : ℝ) - 1)) := by
            field_simp [hp_pos.ne', hne1]; ring
          rw [hident]
          apply div_nonneg _ hpos.le
          nlinarith [sq_nonneg ((p : ℝ) - 3)])
  exact le_trans (norm_add_le_max_of_integers hIntL _ _) (max_le hlin hcross)

private lemma part2_construct_z1_ind {p : ℕ} [Fact p.Prime] (hpodd : p ≠ 2)
    {K L A B : Type} [NormedField K] [CharZero K] [NormedAlgebra ℚ_[p] K]
    [NormedField L] [NormedAlgebra K L]
    [CommRing A] [IsDomain A] [CharZero A]
    [CommRing B] [IsDomain B] [CharZero B]
    [Algebra A K] [IsFractionRing A K] [Algebra B L] [IsFractionRing B L]
    (hIntK : ∀ x : K, x ∈ Set.range (algebraMap A K) ↔ ‖x‖ ≤ 1)
    (hIntL : ∀ x : L, x ∈ Set.range (algebraMap B L) ↔ ‖x‖ ≤ 1)
    (i : A →+* B) (hincl : ∀ x, algebraMap B L (i x) = algebraMap K L (algebraMap A K x))
    (ζ : ℕ → A) (hζ0 : ζ 0 = 1) (hζ1 : IsPrimitiveRoot (ζ 1) p)
    (hζ : ∀ n, ζ (n + 1) ^ p = ζ n)
    (ϖ : B) (hrootP : ϖ ^ p = p) :
    let π : ℕ → A := fun n => ζ n - 1
    let πL : ℕ → L := fun n => algebraMap B L (i (π n))
    let ν : ℝ → ℝ := fun q => (p : ℝ) ^ (-q)
    let c₀ : ℝ := 1 / ((p : ℝ) ^ 2 * ((p : ℝ) - 1))
    let f : ℕ → L := fun n => -aeval (πL (n + 3)) (wittX2 p) / πL (n + 3) ^ (p ^ 2)
    ∃ z : ℕ → L,
      (∀ n : ℕ, z (n + 1) = z n - f (n + 1) - πL 1 * z n * f (n + 1)) ∧
      (∀ n : ℕ, ‖((1 + πL 1 * z n) ^ p - 1) / πL 1 ^ p - f n‖ ≤ ν c₀) := by
  intro π πL ν c₀ f
  have hp_prime : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by have := hp_prime.two_le; omega
  have hodd : Odd p := hp_prime.odd_of_ne_two hpodd
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
  have hp_ge3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.one_lt
  have hν_nonneg : ∀ q : ℝ, 0 ≤ ν q := fun q => Real.rpow_nonneg hp_pos.le _
  have hν_pos : ∀ q : ℝ, 0 < ν q := fun q => Real.rpow_pos_of_pos hp_pos _
  have hν_anti : ∀ {q₁ q₂ : ℝ}, q₁ ≤ q₂ → ν q₂ ≤ ν q₁ := fun h =>
    Real.rpow_le_rpow_of_exponent_le hp_gt1.le (neg_le_neg h)
  have hν_mul : ∀ q₁ q₂ : ℝ, ν q₁ * ν q₂ = ν (q₁ + q₂) := fun q₁ q₂ => by
    dsimp [ν]; rw [← Real.rpow_add hp_pos, neg_add]
  have hν_div : ∀ q₁ q₂ : ℝ, ν q₁ / ν q₂ = ν (q₁ - q₂) := fun q₁ q₂ => by
    dsimp [ν]; rw [← Real.rpow_sub hp_pos]; ring_nf
  have hν_pow : ∀ (q : ℝ) (k : ℕ), (ν q) ^ k = ν ((k : ℝ) * q) := fun q k => by
    dsimp [ν]; rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]; ring_nf
  have hν_zero : ν 0 = 1 := by simp [ν]
  have hν_one : ν 1 = (p : ℝ)⁻¹ := by simp [ν, Real.rpow_neg_one]
  have hπL_eq : ∀ n, πL n = algebraMap K L (algebraMap A K (π n)) := fun n => hincl (π n)
  have hπL_norm : ∀ n, 1 ≤ n → ‖πL n‖ = ν (1 / ((p : ℝ) ^ (n - 1) * ((p : ℝ) - 1))) := by
    intro n hn
    rw [hπL_eq n, norm_algebraMap_eq]
    have h := norm_pi_rpow hIntK ζ hζ0 hζ1 hζ n hn
    simpa [ν, π, neg_div] using h
  have hπL_ne : ∀ n, 1 ≤ n → πL n ≠ 0 := fun n hn h0 => by
    have := hπL_norm n hn
    rw [h0, norm_zero] at this
    exact (hν_pos _).ne this
  have hnorm_pL : ‖(p : L)‖ = ν 1 := by
    have : (p : L) = algebraMap K L (p : K) := by simp
    rw [this, norm_algebraMap_eq, norm_natCast_p, hν_one]
  have hπ1_norm : ‖πL 1‖ = ν (1 / ((p : ℝ) - 1)) := by simpa using hπL_norm 1 le_rfl
  have hπ3_norm : ‖πL 3‖ = ν (1 / ((p : ℝ) ^ 2 * ((p : ℝ) - 1))) := by
    simpa using hπL_norm 3 (by norm_num)
  obtain ⟨_, hπ1_pm1, hπ3_p2_div_π1, hx1_pow_p, hx1_norm, hx1_ne,
    _, _, hf_norm0, hf_norm_succ, hf_step⟩ :=
    part2_construct_bounds hpodd hIntK hIntL i hincl ζ hζ0 hζ1 hζ
  dsimp only at hπ1_pm1 hπ3_p2_div_π1 hx1_pow_p hx1_norm hx1_ne hf_norm0 hf_norm_succ hf_step
  have hAS_expand := part2_construct_z1_expand hpodd hIntK hIntL i hincl ζ hζ0 hζ1 hζ
  dsimp only at hAS_expand
  have hw2_pi3 : aeval (πL 3) (wittX0 p) ^ (p ^ 2) + (p : L) * aeval (πL 3) (wittX1 p) ^ p +
      (p : L) ^ 2 * aeval (πL 3) (wittX2 p) = 0 := by
    have h := congr_arg (aeval (πL 3)) (wittX2_eq p)
    simp only [map_add, map_mul, map_pow, map_natCast, map_sum, map_one, aeval_X] at h
    have hsum : ∑ k ∈ Finset.range p, (1 + πL 3) ^ (k * p ^ 2) = 0 := by
      have h1 : ∀ k ∈ Finset.range p, (1 + πL 3) ^ (k * p ^ 2) = algebraMap B L (i (ζ 1)) ^ k := by
        intro k _
        have hadd : 1 + πL 3 = algebraMap B L (i (ζ 3)) := by
          dsimp [πL, π]; rw [map_sub, map_one, map_sub, map_one]; ring
        have hstep : ζ 3 ^ p ^ 2 = ζ 1 := by simpa using zeta_pow_step ζ hζ 1 2
        rw [hadd, mul_comm, pow_mul, ← map_pow (algebraMap B L), ← map_pow i, hstep]
      rw [Finset.sum_congr rfl h1]
      have hgeom : ∑ k ∈ Finset.range p, (ζ 1) ^ k = 0 := hζ1.geom_sum_eq_zero hp_prime.one_lt
      simp only [← map_pow, ← map_sum, hgeom, map_zero]
    rw [hsum] at h
    exact h
  let r3 : L := (aeval (πL 3) (wittX0 p) ^ p / aeval (πL 3) (wittX1 p)) / (-algebraMap B L ϖ)
  have hr3_pow : r3 ^ p = 1 + (p : L) * (aeval (πL 3) (wittX2 p) / aeval (πL 3) (wittX1 p) ^ p) := by
    dsimp [r3]
    rw [div_pow, div_pow, ← pow_mul, ← pow_two, hodd.neg_pow, ← map_pow (algebraMap B L), hrootP, map_natCast]
    have hp_neL : (p : L) ≠ 0 := by intro h0; rw [h0, norm_zero] at hnorm_pL; exact (hν_pos 1).ne hnorm_pL
    have hx1p_ne : aeval (πL 3) (wittX1 p) ^ p ≠ 0 := pow_ne_zero p hx1_ne
    have hneg : -(p : L) ≠ 0 := neg_ne_zero.mpr hp_neL
    rw [div_eq_iff hneg, div_eq_iff hx1p_ne]
    have h1 : (1 + (p : L) * (aeval (πL 3) (wittX2 p) / aeval (πL 3) (wittX1 p) ^ p)) * -(p : L) *
        aeval (πL 3) (wittX1 p) ^ p =
        -((p : L) * aeval (πL 3) (wittX1 p) ^ p + (p : L) ^ 2 * aeval (πL 3) (wittX2 p)) := by
      field_simp [hx1p_ne]
    rw [h1]; linear_combination hw2_pi3
  let z : ℕ → L := Nat.rec ((r3 - 1) / πL 1) (fun n zn => zn - f (n + 1) - πL 1 * zn * f (n + 1))
  have h1z_step : ∀ n : ℕ, 1 + πL 1 * z (n + 1) = (1 + πL 1 * z n) * (1 - πL 1 * f (n + 1)) := by
    intro n; change 1 + πL 1 * (z n - f (n + 1) - πL 1 * z n * f (n + 1)) = _; ring
  have hz0_eq : (1 + πL 1 * z 0) ^ p = 1 + πL 1 ^ p * (f 0 +
      ((p : L) * πL 3 ^ (p ^ 2) / (πL 1 ^ p * aeval (πL 3) (wittX1 p) ^ p) + 1) * (-f 0)) := by
    change (1 + πL 1 * ((r3 - 1) / πL 1)) ^ p = _
    rw [mul_div_cancel₀ _ (hπL_ne 1 le_rfl), add_sub_cancel, hr3_pow]
    dsimp [f]
    have h1 := pow_ne_zero p (hπL_ne 1 le_rfl)
    have h2 := pow_ne_zero (p ^ 2) (hπL_ne 3 (by norm_num))
    have h3 := pow_ne_zero p hx1_ne
    field_simp [h1, h2, h3]
    ring
  have he0_norm : ‖((p : L) * πL 3 ^ (p ^ 2) / (πL 1 ^ p * aeval (πL 3) (wittX1 p) ^ p) + 1) * (-f 0)‖ ≤ ν c₀ := by
    have hfac : (p : L) * πL 3 ^ (p ^ 2) / (πL 1 ^ p * aeval (πL 3) (wittX1 p) ^ p) + 1 =
        ((p : L) / πL 1 ^ (p - 1) + 1) * (πL 3 ^ (p ^ 2) / πL 1) / aeval (πL 3) (wittX1 p) ^ p -
        (πL 3 ^ (p ^ 2) / πL 1 - 1) / aeval (πL 3) (wittX1 p) ^ p +
        (aeval (πL 3) (wittX1 p) ^ p - 1) / aeval (πL 3) (wittX1 p) ^ p := by
      have h1 := hπL_ne 1 le_rfl
      have h2 : aeval (πL 3) (wittX1 p) ^ p ≠ 0 := pow_ne_zero p hx1_ne
      have hpow : πL 1 ^ p = πL 1 ^ (p - 1) * πL 1 := by rw [← pow_succ, Nat.sub_add_cancel hp_prime.one_le]
      rw [hpow]
      field_simp [h1, pow_ne_zero (p - 1) h1, h2]
      ring
    have hπ3_div_norm : ‖πL 3 ^ (p ^ 2) / πL 1‖ = 1 := by
      rw [norm_div, norm_pow, hπ3_norm, hπ1_norm, hν_pow, hν_div, Nat.cast_pow]
      have : ((p : ℝ) ^ 2) * (1 / ((p : ℝ) ^ 2 * ((p : ℝ) - 1))) - 1 / ((p : ℝ) - 1) = 0 := by
        field_simp [hp_pos.ne', show (p : ℝ) - 1 ≠ 0 by linarith]; ring
      rw [this, hν_zero]
    have hfac_norm : ‖(p : L) * πL 3 ^ (p ^ 2) / (πL 1 ^ p * aeval (πL 3) (wittX1 p) ^ p) + 1‖ ≤
        ν (1 / ((p : ℝ) - 1)) := by
      rw [hfac]
      refine le_trans (norm_add_le_max_of_integers hIntL _ _) (max_le ?_ ?_)
      · refine le_trans (norm_sub_le_max_of_integers hIntL _ _) (max_le ?_ ?_)
        · rw [norm_div, norm_mul, hx1_norm, div_one, hπ3_div_norm, mul_one]; exact hπ1_pm1
        · rw [norm_div, hx1_norm, div_one]; exact hπ3_p2_div_π1
      · rw [norm_div, hx1_norm, div_one]; exact hx1_pow_p
    rw [norm_mul, norm_neg]
    calc ‖(p : L) * πL 3 ^ (p ^ 2) / (πL 1 ^ p * aeval (πL 3) (wittX1 p) ^ p) + 1‖ * ‖f 0‖
        ≤ ν (1 / ((p : ℝ) - 1)) * ν (-((p : ℝ) + 1) / (p : ℝ) ^ 2) :=
          mul_le_mul hfac_norm (hf_norm0 0) (norm_nonneg _) (hν_nonneg _)
      _ = ν (1 / ((p : ℝ) - 1) + -((p : ℝ) + 1) / (p : ℝ) ^ 2) := hν_mul _ _
      _ = ν c₀ := by
          dsimp [c₀]; congr 1
          field_simp [hp_pos.ne', show (p : ℝ) - 1 ≠ 0 by linarith]
          ring
  have hmain_ind : ∀ n : ℕ, ‖((1 + πL 1 * z n) ^ p - 1) / πL 1 ^ p - f n‖ ≤ ν c₀ := by
    intro n
    induction n with
    | zero =>
      rw [hz0_eq, add_sub_cancel_left, mul_div_cancel_left₀ _ (pow_ne_zero p (hπL_ne 1 le_rfl)),
        add_sub_cancel_left]
      exact he0_norm
    | succ n ih =>
      let en : L := ((1 + πL 1 * z n) ^ p - 1) / πL 1 ^ p - f n
      let δn1 : L := ((1 + πL 1 * (-f (n + 1))) ^ p - 1) / πL 1 ^ p - ((-f (n + 1)) ^ p - (-f (n + 1)))
      have hδn1 : ‖δn1‖ ≤ ν c₀ := hAS_expand (-f (n + 1)) (by rw [norm_neg]; exact hf_norm_succ n)
      have h1_zn : (1 + πL 1 * z n) ^ p = 1 + πL 1 ^ p * (f n + en) := by
        dsimp [en]; field_simp [pow_ne_zero p (hπL_ne 1 le_rfl)]; ring
      have h1_fn1 : (1 - πL 1 * f (n + 1)) ^ p =
          1 + πL 1 ^ p * (-f (n + 1) ^ p + f (n + 1) + δn1) := by
        have hneg : 1 - πL 1 * f (n + 1) = 1 + πL 1 * (-f (n + 1)) := by ring
        rw [hneg]
        dsimp [δn1]
        rw [hodd.neg_pow]
        field_simp [pow_ne_zero p (hπL_ne 1 le_rfl)]
        ring
      have hexp_eq : ((1 + πL 1 * z (n + 1)) ^ p - 1) / πL 1 ^ p - f (n + 1) =
          en + (f n - f (n + 1) ^ p) + δn1 +
          πL 1 ^ p * (f n + en) * (-f (n + 1) ^ p + f (n + 1) + δn1) := by
        rw [h1z_step n, mul_pow, h1_zn, h1_fn1]
        field_simp [pow_ne_zero p (hπL_ne 1 le_rfl)]
        ring
      rw [hexp_eq]
      have hprod_term : ‖πL 1 ^ p * (f n + en) * (-f (n + 1) ^ p + f (n + 1) + δn1)‖ ≤ ν c₀ := by
        have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
        have hfn_en : ‖f n + en‖ ≤ ν (-((p : ℝ) + 1) / (p : ℝ) ^ 2) := by
          refine le_trans (norm_add_le_max_of_integers hIntL _ _) (max_le (hf_norm0 n) ?_)
          exact le_trans ih (hν_anti (by
            have h1 : -((p : ℝ) + 1) / (p : ℝ) ^ 2 ≤ 0 := by
              rw [neg_div, neg_nonpos]; positivity
            linarith))
        have hfn1_p : ‖f (n + 1) ^ p‖ ≤ ν (-((p : ℝ) + 1) / (p : ℝ) ^ 2) := by
          rw [norm_pow]
          calc ‖f (n + 1)‖ ^ p ≤ (ν (-((p : ℝ) + 1) / (p : ℝ) ^ 3)) ^ p :=
                pow_le_pow_left₀ (norm_nonneg _) (hf_norm_succ n) p
            _ = ν ((p : ℝ) * (-((p : ℝ) + 1) / (p : ℝ) ^ 3)) := hν_pow _ _
            _ = ν (-((p : ℝ) + 1) / (p : ℝ) ^ 2) := by congr 1; field_simp [hp_pos.ne']
        have hfn1_part : ‖-f (n + 1) ^ p + f (n + 1) + δn1‖ ≤ ν (-((p : ℝ) + 1) / (p : ℝ) ^ 2) := by
          refine le_trans (norm_add_le_max_of_integers hIntL _ _) (max_le ?_ ?_)
          · refine le_trans (norm_add_le_max_of_integers hIntL _ _) (max_le ?_ (hf_norm0 (n + 1)))
            simpa [norm_neg] using hfn1_p
          · exact le_trans hδn1 (hν_anti (by
              have h1 : -((p : ℝ) + 1) / (p : ℝ) ^ 2 ≤ 0 := by rw [neg_div, neg_nonpos]; positivity
              linarith))
        rw [norm_mul, norm_mul, norm_pow, hπ1_norm, hν_pow]
        calc ν ((p : ℝ) * (1 / ((p : ℝ) - 1))) * ‖f n + en‖ * ‖-f (n + 1) ^ p + f (n + 1) + δn1‖
            ≤ ν ((p : ℝ) * (1 / ((p : ℝ) - 1))) * ν (-((p : ℝ) + 1) / (p : ℝ) ^ 2) *
                ν (-((p : ℝ) + 1) / (p : ℝ) ^ 2) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hfn_en (hν_nonneg _)) hfn1_part (norm_nonneg _) (by positivity)
          _ = ν ((p : ℝ) * (1 / ((p : ℝ) - 1)) + -((p : ℝ) + 1) / (p : ℝ) ^ 2 +
                -((p : ℝ) + 1) / (p : ℝ) ^ 2) := by rw [hν_mul, hν_mul]
          _ ≤ ν c₀ := hν_anti (by
              dsimp [c₀]
              have hne1 : (p : ℝ) - 1 ≠ 0 := by linarith
              have hpos : (0 : ℝ) < (p : ℝ) ^ 2 * ((p : ℝ) - 1) := by positivity
              rw [← sub_nonneg]
              have hident : (p : ℝ) * (1 / ((p : ℝ) - 1)) + -((p : ℝ) + 1) / (p : ℝ) ^ 2 +
                  -((p : ℝ) + 1) / (p : ℝ) ^ 2 - 1 / ((p : ℝ) ^ 2 * ((p : ℝ) - 1)) =
                  ((p : ℝ) ^ 3 - 2 * (p : ℝ) ^ 2 + 1) / ((p : ℝ) ^ 2 * ((p : ℝ) - 1)) := by
                field_simp [hp_pos.ne', hne1]; ring
              rw [hident]
              exact div_nonneg (by nlinarith) hpos.le)
      refine le_trans (norm_add_le_max_of_integers hIntL _ _) (max_le ?_ hprod_term)
      refine le_trans (norm_add_le_max_of_integers hIntL _ _) (max_le ?_ hδn1)
      refine le_trans (norm_add_le_max_of_integers hIntL _ _) (max_le ih ?_)
      rw [norm_sub_rev]
      exact hf_step n
  exact ⟨z, fun _ => rfl, hmain_ind⟩

private lemma part2_construct_z1 {p : ℕ} [Fact p.Prime] (hpodd : p ≠ 2)
    {K L A B : Type} [NormedField K] [CharZero K] [NormedAlgebra ℚ_[p] K]
    [NormedField L] [NormedAlgebra K L]
    [CommRing A] [IsDomain A] [CharZero A]
    [CommRing B] [IsDomain B] [CharZero B]
    [Algebra A K] [IsFractionRing A K] [Algebra B L] [IsFractionRing B L]
    (hIntK : ∀ x : K, x ∈ Set.range (algebraMap A K) ↔ ‖x‖ ≤ 1)
    (hIntL : ∀ x : L, x ∈ Set.range (algebraMap B L) ↔ ‖x‖ ≤ 1)
    (i : A →+* B) (hincl : ∀ x, algebraMap B L (i x) = algebraMap K L (algebraMap A K x))
    (ζ : ℕ → A) (hζ0 : ζ 0 = 1) (hζ1 : IsPrimitiveRoot (ζ 1) p)
    (hζ : ∀ n, ζ (n + 1) ^ p = ζ n)
    (ϖ : B) (hrootP : ϖ ^ p = p) :
    let π : ℕ → A := fun n => ζ n - 1
    let πL : ℕ → L := fun n => algebraMap B L (i (π n))
    let ν : ℝ → ℝ := fun q => (p : ℝ) ^ (-q)
    let c₀ : ℝ := 1 / ((p : ℝ) ^ 2 * ((p : ℝ) - 1))
    let f : ℕ → L := fun n => -aeval (πL (n + 3)) (wittX2 p) / πL (n + 3) ^ (p ^ 2)
    ∃ z : ℕ → L,
      (∀ n : ℕ, z (n + 1) = z n - f (n + 1) - πL 1 * z n * f (n + 1)) ∧
      (∀ x : L, ‖x‖ ≤ ν (-((p : ℝ) + 1) / (p : ℝ) ^ 3) →
        ‖((1 + πL 1 * x) ^ p - 1) / πL 1 ^ p - (x ^ p - x)‖ ≤ ν c₀) ∧
      (∀ n : ℕ, ‖((1 + πL 1 * z n) ^ p - 1) / πL 1 ^ p - f n‖ ≤ ν c₀) ∧
      (∀ n : ℕ, ‖z n‖ ≤ ν (-((p : ℝ) + 1) / (p : ℝ) ^ 3)) := by
  intro π πL ν c₀ f
  have hp_prime : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by have := hp_prime.two_le; omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
  have hp_ge3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.one_lt
  have hν_nonneg : ∀ q : ℝ, 0 ≤ ν q := fun q => Real.rpow_nonneg hp_pos.le _
  have hν_pos : ∀ q : ℝ, 0 < ν q := fun q => Real.rpow_pos_of_pos hp_pos _
  have hν_anti : ∀ {q₁ q₂ : ℝ}, q₁ ≤ q₂ → ν q₂ ≤ ν q₁ := fun h =>
    Real.rpow_le_rpow_of_exponent_le hp_gt1.le (neg_le_neg h)
  have hν_mul : ∀ q₁ q₂ : ℝ, ν q₁ * ν q₂ = ν (q₁ + q₂) := fun q₁ q₂ => by
    dsimp [ν]; rw [← Real.rpow_add hp_pos, neg_add]
  have hν_div : ∀ q₁ q₂ : ℝ, ν q₁ / ν q₂ = ν (q₁ - q₂) := fun q₁ q₂ => by
    dsimp [ν]; rw [← Real.rpow_sub hp_pos]; ring_nf
  have hν_pow : ∀ (q : ℝ) (k : ℕ), (ν q) ^ k = ν ((k : ℝ) * q) := fun q k => by
    dsimp [ν]; rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]; ring_nf
  have hν_one : ν 1 = (p : ℝ)⁻¹ := by simp [ν, Real.rpow_neg_one]
  have hπL_eq : ∀ n, πL n = algebraMap K L (algebraMap A K (π n)) := fun n => hincl (π n)
  have hπL_norm : ∀ n, 1 ≤ n → ‖πL n‖ = ν (1 / ((p : ℝ) ^ (n - 1) * ((p : ℝ) - 1))) := by
    intro n hn
    rw [hπL_eq n, norm_algebraMap_eq]
    have h := norm_pi_rpow hIntK ζ hζ0 hζ1 hζ n hn
    simpa [ν, π, neg_div] using h
  have hπL_ne : ∀ n, 1 ≤ n → πL n ≠ 0 := fun n hn h0 => by
    have := hπL_norm n hn
    rw [h0, norm_zero] at this
    exact (hν_pos _).ne this
  have hnorm_pL : ‖(p : L)‖ = ν 1 := by
    have : (p : L) = algebraMap K L (p : K) := by simp
    rw [this, norm_algebraMap_eq, norm_natCast_p, hν_one]
  have hπ1_norm : ‖πL 1‖ = ν (1 / ((p : ℝ) - 1)) := by simpa using hπL_norm 1 le_rfl
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  obtain ⟨_, _, _, _, _, _, _, _, hf_norm0, _, _⟩ :=
    part2_construct_bounds hpodd hIntK hIntL i hincl ζ hζ0 hζ1 hζ
  dsimp only at hf_norm0
  have hAS_expand := part2_construct_z1_expand hpodd hIntK hIntL i hincl ζ hζ0 hζ1 hζ
  obtain ⟨z, hz_rec, hmain_ind⟩ :=
    part2_construct_z1_ind hpodd hIntK hIntL i hincl ζ hζ0 hζ1 hζ ϖ hrootP
  dsimp only at hAS_expand hz_rec hmain_ind
  -- Bound on ‖z n‖ from hmain_ind
  have hz_norm : ∀ n : ℕ, ‖z n‖ ≤ ν (-((p : ℝ) + 1) / (p : ℝ) ^ 3) := by
    intro n
    have h1 : ‖(1 + πL 1 * z n) ^ p - 1‖ ≤ ν ((p : ℝ) / ((p : ℝ) - 1) - ((p : ℝ) + 1) / (p : ℝ) ^ 2) := by
      have hfn_en : ‖((1 + πL 1 * z n) ^ p - 1) / πL 1 ^ p‖ ≤ ν (-((p : ℝ) + 1) / (p : ℝ) ^ 2) := by
        have heq : ((1 + πL 1 * z n) ^ p - 1) / πL 1 ^ p =
            (((1 + πL 1 * z n) ^ p - 1) / πL 1 ^ p - f n) + f n := by ring
        rw [heq]
        refine le_trans (norm_add_le_max_of_integers hIntL _ _) (max_le ?_ (hf_norm0 n))
        exact le_trans (hmain_ind n) (hν_anti (by
          have : -((p : ℝ) + 1) / (p : ℝ) ^ 2 ≤ 0 := by rw [neg_div, neg_nonpos]; positivity
          linarith))
      have heq : (1 + πL 1 * z n) ^ p - 1 = πL 1 ^ p * (((1 + πL 1 * z n) ^ p - 1) / πL 1 ^ p) := by
        field_simp [pow_ne_zero p (hπL_ne 1 le_rfl)]
      rw [heq, norm_mul, norm_pow, hπ1_norm, hν_pow]
      calc ν ((p : ℝ) * (1 / ((p : ℝ) - 1))) * ‖((1 + πL 1 * z n) ^ p - 1) / πL 1 ^ p‖
          ≤ ν ((p : ℝ) * (1 / ((p : ℝ) - 1))) * ν (-((p : ℝ) + 1) / (p : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hfn_en (hν_nonneg _)
        _ = ν ((p : ℝ) / ((p : ℝ) - 1) - ((p : ℝ) + 1) / (p : ℝ) ^ 2) := by
            rw [hν_mul]; congr 1; ring
    have hπ1z_norm : ‖πL 1 * z n‖ ≤ ν (1 / ((p : ℝ) - 1) - ((p : ℝ) + 1) / (p : ℝ) ^ 3) := by
      by_contra hgt; push Not at hgt
      let w := πL 1 * z n
      have hw_gt : ν (1 / ((p : ℝ) - 1) - ((p : ℝ) + 1) / (p : ℝ) ^ 3) < ‖w‖ := hgt
      have hw_p_gt : ν ((p : ℝ) / ((p : ℝ) - 1) - ((p : ℝ) + 1) / (p : ℝ) ^ 2) < ‖w‖ ^ p := by
        calc ν ((p : ℝ) / ((p : ℝ) - 1) - ((p : ℝ) + 1) / (p : ℝ) ^ 2)
            = (ν (1 / ((p : ℝ) - 1) - ((p : ℝ) + 1) / (p : ℝ) ^ 3)) ^ p := by
              rw [hν_pow]; congr 1; field_simp [hp_pos.ne', show (p : ℝ) - 1 ≠ 0 by linarith]
          _ < ‖w‖ ^ p := pow_lt_pow_left₀ hw_gt (hν_nonneg _) hp_prime.ne_zero
      have hmid_lt : ‖∑ k ∈ Finset.Ico 1 p, (p.choose k : L) * w ^ k‖ < ‖w‖ ^ p := by
        have hpos_wp : 0 < ‖w‖ ^ p := lt_of_le_of_lt (hν_nonneg _) hw_p_gt
        have hbound : ‖∑ k ∈ Finset.Ico 1 p, (p.choose k : L) * w ^ k‖ ≤
            ν 1 * max ‖w‖ (‖w‖ ^ (p - 1)) := by
          refine norm_sum_le_of_integers hIntL _ _ (by positivity) fun k hk => ?_
          have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
          have hkp : k < p := (Finset.mem_Ico.mp hk).2
          obtain ⟨m, hm⟩ := hp_prime.dvd_choose_self (by omega) hkp
          rw [hm, Nat.cast_mul, norm_mul, norm_mul, norm_pow, hnorm_pL]
          have hm_le : ‖(m : L)‖ ≤ 1 := (hIntL _).mp ⟨(m : B), by simp⟩
          have hwk_le : ‖w‖ ^ k ≤ max ‖w‖ (‖w‖ ^ (p - 1)) := by
            rcases le_or_gt ‖w‖ 1 with hle1 | hgt1
            · exact le_trans (by calc ‖w‖ ^ k ≤ ‖w‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg _) hle1 hk1
                _ = ‖w‖ := pow_one _) (le_max_left _ _)
            · exact le_trans (pow_le_pow_right₀ hgt1.le (by omega)) (le_max_right _ _)
          calc ν 1 * ‖(m : L)‖ * ‖w‖ ^ k ≤ ν 1 * 1 * max ‖w‖ (‖w‖ ^ (p - 1)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hm_le (hν_nonneg 1)) hwk_le (by positivity) (by positivity)
            _ = ν 1 * max ‖w‖ (‖w‖ ^ (p - 1)) := by ring
        refine lt_of_le_of_lt hbound ?_
        rw [mul_max_of_nonneg _ _ (hν_nonneg 1)]
        refine max_lt ?_ ?_
        · have hw_gt_pm1 : ν (1 / ((p : ℝ) - 1)) < ‖w‖ :=
            lt_of_le_of_lt (hν_anti (by linarith [show (0 : ℝ) < ((p : ℝ) + 1) / (p : ℝ) ^ 3 by positivity])) hw_gt
          have hpm1 : ν 1 < ‖w‖ ^ (p - 1) := by
            calc ν 1 = (ν (1 / ((p : ℝ) - 1))) ^ (p - 1) := by
                  rw [hν_pow, Nat.cast_sub hp_prime.one_le, Nat.cast_one]
                  congr 1; field_simp [show (p : ℝ) - 1 ≠ 0 by linarith]
              _ < ‖w‖ ^ (p - 1) := pow_lt_pow_left₀ hw_gt_pm1 (hν_nonneg _) (by omega)
          have hw_pos : 0 < ‖w‖ := lt_of_le_of_lt (hν_nonneg _) hw_gt
          calc ν 1 * ‖w‖ < ‖w‖ ^ (p - 1) * ‖w‖ := mul_lt_mul_of_pos_right hpm1 hw_pos
            _ = ‖w‖ ^ p := by rw [← pow_succ, Nat.sub_add_cancel hp_prime.one_le]
        · have hw_gt1 : ν 1 < ‖w‖ := lt_of_le_of_lt (hν_anti (by
            have : 1 / ((p : ℝ) - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
            linarith [show (0 : ℝ) < ((p : ℝ) + 1) / (p : ℝ) ^ 3 by positivity])) hw_gt
          have hw_pos : 0 < ‖w‖ ^ (p - 1) := pow_pos (lt_of_le_of_lt (hν_nonneg _) hw_gt) _
          calc ν 1 * ‖w‖ ^ (p - 1) < ‖w‖ * ‖w‖ ^ (p - 1) := mul_lt_mul_of_pos_right hw_gt1 hw_pos
            _ = ‖w‖ ^ p := by rw [← pow_succ', Nat.sub_add_cancel hp_prime.one_le]
      have hbin : (1 + w) ^ p - 1 = w ^ p + ∑ k ∈ Finset.Ico 1 p, (p.choose k : L) * w ^ k := by
        rw [add_comm (1 : L), add_pow, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one,
          Nat.choose_self, Nat.cast_one, mul_one, ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hp_prime.pos,
          pow_zero, one_pow, Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul]
        have hcongr : ∀ k ∈ Finset.Ico 1 p, w ^ k * 1 ^ (p - k) * (p.choose k : L) =
            (p.choose k : L) * w ^ k := fun k _ => by ring
        rw [Finset.sum_congr rfl hcongr]; ring
      have hnorm_eq : ‖(1 + πL 1 * z n) ^ p - 1‖ = ‖w‖ ^ p := by
        change ‖(1 + w) ^ p - 1‖ = ‖w‖ ^ p
        rw [hbin, norm_add_eq_max_of_ne hIntL (by rw [norm_pow]; exact ne_of_gt hmid_lt),
          norm_pow, max_eq_left hmid_lt.le]
      linarith
    rw [norm_mul, hπ1_norm] at hπ1z_norm
    have hdiv := div_le_div_of_nonneg_right hπ1z_norm (hν_nonneg (1 / ((p : ℝ) - 1)))
    rw [mul_div_cancel_left₀ _ (hν_pos _).ne', hν_div] at hdiv
    exact le_trans hdiv (le_of_eq (by congr 1; ring))
  exact ⟨z, hz_rec, hAS_expand, hmain_ind, hz_norm⟩

private lemma part2_construct_z {p : ℕ} [Fact p.Prime] (hpodd : p ≠ 2)
    {K L A B : Type} [NormedField K] [CharZero K] [NormedAlgebra ℚ_[p] K]
    [NormedField L] [NormedAlgebra K L]
    [CommRing A] [IsDomain A] [CharZero A]
    [CommRing B] [IsDomain B] [CharZero B]
    [Algebra A K] [IsFractionRing A K] [Algebra B L] [IsFractionRing B L]
    (hIntK : ∀ x : K, x ∈ Set.range (algebraMap A K) ↔ ‖x‖ ≤ 1)
    (hIntL : ∀ x : L, x ∈ Set.range (algebraMap B L) ↔ ‖x‖ ≤ 1)
    (i : A →+* B) (hincl : ∀ x, algebraMap B L (i x) = algebraMap K L (algebraMap A K x))
    (ζ : ℕ → A) (hζ0 : ζ 0 = 1) (hζ1 : IsPrimitiveRoot (ζ 1) p)
    (hζ : ∀ n, ζ (n + 1) ^ p = ζ n)
    (ϖ : B) (hrootP : ϖ ^ p = p) :
    let π : ℕ → A := fun n => ζ n - 1
    let πL : ℕ → L := fun n => algebraMap B L (i (π n))
    let ν : ℝ → ℝ := fun q => (p : ℝ) ^ (-q)
    let c₀ : ℝ := 1 / ((p : ℝ) ^ 2 * ((p : ℝ) - 1))
    let f : ℕ → L := fun n => -aeval (πL (n + 3)) (wittX2 p) / πL (n + 3) ^ (p ^ 2)
    ∃ z : ℕ → L,
      (∀ n : ℕ, ‖z n‖ ≤ ν (-((p : ℝ) + 1) / (p : ℝ) ^ 3)) ∧
      (∀ n : ℕ, ‖z n‖ ≤ ν (-((p : ℝ) + 1) / (p : ℝ) ^ (n + 3))) ∧
      (∀ n : ℕ, ‖z n ^ p - z n - f n‖ ≤ ν c₀) ∧
      (∀ n : ℕ, ‖z (n + 1) ^ p - z n‖ ≤ ν c₀) := by
  intro π πL ν c₀ f
  have hp_prime : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by have := hp_prime.two_le; omega
  have hodd : Odd p := hp_prime.odd_of_ne_two hpodd
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
  have hp_ge3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.one_lt
  have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hν_nonneg : ∀ q : ℝ, 0 ≤ ν q := fun q => Real.rpow_nonneg hp_pos.le _
  have hν_anti : ∀ {q₁ q₂ : ℝ}, q₁ ≤ q₂ → ν q₂ ≤ ν q₁ := fun h =>
    Real.rpow_le_rpow_of_exponent_le hp_gt1.le (neg_le_neg h)
  have hν_mul : ∀ q₁ q₂ : ℝ, ν q₁ * ν q₂ = ν (q₁ + q₂) := fun q₁ q₂ => by
    dsimp [ν]; rw [← Real.rpow_add hp_pos, neg_add]
  have hν_pow : ∀ (q : ℝ) (k : ℕ), (ν q) ^ k = ν ((k : ℝ) * q) := fun q k => by
    dsimp [ν]; rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]; ring_nf
  have hν_zero : ν 0 = 1 := by simp [ν]
  have hν_one : ν 1 = (p : ℝ)⁻¹ := by simp [ν, Real.rpow_neg_one]
  have hπL_eq : ∀ n, πL n = algebraMap K L (algebraMap A K (π n)) := fun n => hincl (π n)
  have hπL_norm : ∀ n, 1 ≤ n → ‖πL n‖ = ν (1 / ((p : ℝ) ^ (n - 1) * ((p : ℝ) - 1))) := by
    intro n hn
    rw [hπL_eq n, norm_algebraMap_eq]
    have h := norm_pi_rpow hIntK ζ hζ0 hζ1 hζ n hn
    simpa [ν, π, neg_div] using h
  have hnorm_pL : ‖(p : L)‖ = ν 1 := by
    have : (p : L) = algebraMap K L (p : K) := by simp
    rw [this, norm_algebraMap_eq, norm_natCast_p, hν_one]
  have hπ1_norm : ‖πL 1‖ = ν (1 / ((p : ℝ) - 1)) := by simpa using hπL_norm 1 le_rfl
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  obtain ⟨_, _, _, _, _, _, _, hf_norm, _, hf_norm_succ, hf_step⟩ :=
    part2_construct_bounds hpodd hIntK hIntL i hincl ζ hζ0 hζ1 hζ
  obtain ⟨z, hz_rec, hAS_expand, hmain_ind, hz_norm⟩ :=
    part2_construct_z1 hpodd hIntK hIntL i hincl ζ hζ0 hζ1 hζ ϖ hrootP
  dsimp only at hf_norm hf_norm_succ hf_step hz_rec hAS_expand hmain_ind hz_norm
  -- Now deduce z n ^ p - z n - f n and z (n + 1) ^ p - z n both have norm ≤ ν c₀!
  have hz_AS : ∀ n : ℕ, ‖z n ^ p - z n - f n‖ ≤ ν c₀ := by
    intro n
    have hsplit : z n ^ p - z n - f n =
        (((1 + πL 1 * z n) ^ p - 1) / πL 1 ^ p - f n) -
        (((1 + πL 1 * z n) ^ p - 1) / πL 1 ^ p - (z n ^ p - z n)) := by ring
    rw [hsplit]
    exact le_trans (norm_sub_le_max_of_integers hIntL _ _) (max_le (hmain_ind n) (hAS_expand (z n) (hz_norm n)))
  have hz_step : ∀ n : ℕ, ‖z (n + 1) ^ p - z n‖ ≤ ν c₀ := by
    intro n
    have hz1 : z (n + 1) = (z n - f (n + 1)) + (-πL 1 * z n * f (n + 1)) := by
      rw [hz_rec n]; ring
    have hbin1 : (z n - f (n + 1)) ^ p =
        z n ^ p - f (n + 1) ^ p + ∑ k ∈ Finset.Ico 1 p, (p.choose k : L) * z n ^ (p - k) * (-f (n + 1)) ^ k := by
      rw [sub_eq_add_neg, add_comm (z n) (-f (n + 1)), add_pow, Finset.sum_range_succ, Nat.sub_self, pow_zero,
        mul_one, Nat.choose_self, Nat.cast_one, mul_one, ← Nat.Ico_zero_eq_range,
        Finset.sum_eq_sum_Ico_succ_bot hp_prime.pos,
        pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, hodd.neg_pow]
      have hcongr2 : ∀ k ∈ Finset.Ico 1 p, (-f (n + 1)) ^ k * z n ^ (p - k) * (p.choose k : L) =
          (p.choose k : L) * z n ^ (p - k) * (-f (n + 1)) ^ k := fun k _ => by ring
      rw [Finset.sum_congr rfl hcongr2]; ring
    have hbin2 : z (n + 1) ^ p =
        (z n - f (n + 1)) ^ p + (-πL 1 * z n * f (n + 1)) ^ p +
        ∑ k ∈ Finset.Ico 1 p, (p.choose k : L) * (z n - f (n + 1)) ^ (p - k) * (-πL 1 * z n * f (n + 1)) ^ k := by
      rw [hz1, add_comm (z n - f (n + 1)), add_pow, Finset.sum_range_succ, Nat.sub_self, pow_zero,
        mul_one, Nat.choose_self, Nat.cast_one, mul_one, ← Nat.Ico_zero_eq_range,
        Finset.sum_eq_sum_Ico_succ_bot hp_prime.pos,
        pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
      have hcongr : ∀ k ∈ Finset.Ico 1 p,
          (-πL 1 * z n * f (n + 1)) ^ k * (z n - f (n + 1)) ^ (p - k) * (p.choose k : L) =
          (p.choose k : L) * (z n - f (n + 1)) ^ (p - k) * (-πL 1 * z n * f (n + 1)) ^ k := fun k _ => by ring
      rw [Finset.sum_congr rfl hcongr]; ring
    have hsplit : z (n + 1) ^ p - z n =
        (z n ^ p - z n - f n) - (f (n + 1) ^ p - f n) +
        (∑ k ∈ Finset.Ico 1 p, (p.choose k : L) * z n ^ (p - k) * (-f (n + 1)) ^ k) +
        (-πL 1 * z n * f (n + 1)) ^ p +
        (∑ k ∈ Finset.Ico 1 p, (p.choose k : L) * (z n - f (n + 1)) ^ (p - k) * (-πL 1 * z n * f (n + 1)) ^ k) := by
      rw [hbin2, hbin1]; ring
    rw [hsplit]
    have hb_small : ‖-πL 1 * z n * f (n + 1)‖ ≤ ν c₀ := by
      rw [norm_mul, norm_mul, norm_neg, hπ1_norm]
      calc ν (1 / ((p : ℝ) - 1)) * ‖z n‖ * ‖f (n + 1)‖
          ≤ ν (1 / ((p : ℝ) - 1)) * ν (-((p : ℝ) + 1) / (p : ℝ) ^ 3) * ν (-((p : ℝ) + 1) / (p : ℝ) ^ 3) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hz_norm n) (hν_nonneg _)) (hf_norm_succ n)
              (norm_nonneg _) (by positivity)
        _ = ν (1 / ((p : ℝ) - 1) + -((p : ℝ) + 1) / (p : ℝ) ^ 3 + -((p : ℝ) + 1) / (p : ℝ) ^ 3) := by
            rw [hν_mul, hν_mul]
        _ ≤ ν c₀ := hν_anti (by
            dsimp [c₀]
            have hne1 : (p : ℝ) - 1 ≠ 0 := by linarith
            have hpos : (0 : ℝ) < (p : ℝ) ^ 3 * ((p : ℝ) - 1) := by positivity
            rw [← sub_nonneg]
            have hident : 1 / ((p : ℝ) - 1) + -((p : ℝ) + 1) / (p : ℝ) ^ 3 +
                -((p : ℝ) + 1) / (p : ℝ) ^ 3 - 1 / ((p : ℝ) ^ 2 * ((p : ℝ) - 1)) =
                ((p : ℝ) ^ 3 - 2 * (p : ℝ) ^ 2 - (p : ℝ) + 2) / ((p : ℝ) ^ 3 * ((p : ℝ) - 1)) := by
              field_simp [hp_pos.ne', hne1]; ring
            rw [hident]
            exact div_nonneg (by nlinarith [sq_nonneg ((p : ℝ) - 3)]) hpos.le)
    have hb_small_le1 : ‖-πL 1 * z n * f (n + 1)‖ ≤ 1 :=
      le_trans hb_small (by rw [← hν_zero]; exact hν_anti hc₀_pos.le)
    have hz_sub_f : ‖z n - f (n + 1)‖ ≤ ν (-((p : ℝ) + 1) / (p : ℝ) ^ 3) :=
      le_trans (norm_sub_le_max_of_integers hIntL _ _) (max_le (hz_norm n) (hf_norm_succ n))
    have hsum1 : ‖∑ k ∈ Finset.Ico 1 p, (p.choose k : L) * z n ^ (p - k) * (-f (n + 1)) ^ k‖ ≤ ν c₀ := by
      refine norm_sum_le_of_integers hIntL _ _ (hν_nonneg c₀) fun k hk => ?_
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have hkp : k < p := (Finset.mem_Ico.mp hk).2
      obtain ⟨m, hm⟩ := hp_prime.dvd_choose_self (by omega) hkp
      rw [hm, Nat.cast_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_neg, hnorm_pL]
      have hm_le : ‖(m : L)‖ ≤ 1 := (hIntL _).mp ⟨(m : B), by simp⟩
      calc ν 1 * ‖(m : L)‖ * ‖z n‖ ^ (p - k) * ‖f (n + 1)‖ ^ k
          ≤ ν 1 * 1 * (ν (-((p : ℝ) + 1) / (p : ℝ) ^ 3)) ^ (p - k) *
              (ν (-((p : ℝ) + 1) / (p : ℝ) ^ 3)) ^ k := by
            refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hm_le (hν_nonneg 1))
              (pow_le_pow_left₀ (norm_nonneg _) (hz_norm n) _) (by positivity) (by positivity))
              (pow_le_pow_left₀ (norm_nonneg _) (hf_norm_succ n) _) (by positivity) (by positivity)
        _ = ν (1 + ((p - k : ℕ) : ℝ) * (-((p : ℝ) + 1) / (p : ℝ) ^ 3) +
              (k : ℝ) * (-((p : ℝ) + 1) / (p : ℝ) ^ 3)) := by
            rw [mul_one, hν_pow, hν_pow, hν_mul, hν_mul]
        _ = ν (1 - ((p : ℝ) + 1) / (p : ℝ) ^ 2) := by
            congr 1; rw [Nat.cast_sub (by omega)]; field_simp [hp_pos.ne']; ring
        _ ≤ ν c₀ := hν_anti (by
            dsimp [c₀]
            have hne1 : (p : ℝ) - 1 ≠ 0 := by linarith
            have hpos : (0 : ℝ) < (p : ℝ) ^ 2 * ((p : ℝ) - 1) := by positivity
            rw [← sub_nonneg]
            have hident : 1 - ((p : ℝ) + 1) / (p : ℝ) ^ 2 - 1 / ((p : ℝ) ^ 2 * ((p : ℝ) - 1)) =
                ((p : ℝ) ^ 3 - 2 * (p : ℝ) ^ 2) / ((p : ℝ) ^ 2 * ((p : ℝ) - 1)) := by
              field_simp [hp_pos.ne', hne1]; ring
            rw [hident]
            exact div_nonneg (by nlinarith) hpos.le)
    have hsum2 : ‖∑ k ∈ Finset.Ico 1 p, (p.choose k : L) * (z n - f (n + 1)) ^ (p - k) *
        (-πL 1 * z n * f (n + 1)) ^ k‖ ≤ ν c₀ := by
      refine norm_sum_le_of_integers hIntL _ _ (hν_nonneg c₀) fun k hk => ?_
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have hkp : k < p := (Finset.mem_Ico.mp hk).2
      obtain ⟨m, hm⟩ := hp_prime.dvd_choose_self (by omega) hkp
      rw [hm, Nat.cast_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, hnorm_pL]
      have hm_le : ‖(m : L)‖ ≤ 1 := (hIntL _).mp ⟨(m : B), by simp⟩
      have hsmall_k : ‖-πL 1 * z n * f (n + 1)‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg _) hb_small_le1
      have hzsf_pow : ‖z n - f (n + 1)‖ ^ (p - k) ≤ ν (-((p : ℝ) + 1) / (p : ℝ) ^ 2) := by
        calc ‖z n - f (n + 1)‖ ^ (p - k)
            ≤ (ν (-((p : ℝ) + 1) / (p : ℝ) ^ 3)) ^ (p - k) :=
              pow_le_pow_left₀ (norm_nonneg _) hz_sub_f _
          _ = ν (((p - k : ℕ) : ℝ) * (-((p : ℝ) + 1) / (p : ℝ) ^ 3)) := hν_pow _ _
          _ ≤ ν ((p : ℝ) * (-((p : ℝ) + 1) / (p : ℝ) ^ 3)) := hν_anti (by
              have hle : ((p - k : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.sub_le p k
              have hneg : -((p : ℝ) + 1) / (p : ℝ) ^ 3 ≤ 0 := by rw [neg_div, neg_nonpos]; positivity
              nlinarith)
          _ = ν (-((p : ℝ) + 1) / (p : ℝ) ^ 2) := by congr 1; field_simp [hp_pos.ne']
      calc ν 1 * ‖(m : L)‖ * ‖z n - f (n + 1)‖ ^ (p - k) * ‖-πL 1 * z n * f (n + 1)‖ ^ k
          ≤ ν 1 * 1 * ν (-((p : ℝ) + 1) / (p : ℝ) ^ 2) * 1 := by
            refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hm_le (hν_nonneg 1))
              hzsf_pow (by positivity) (by positivity)) hsmall_k (by positivity) (by positivity)
        _ = ν (1 - ((p : ℝ) + 1) / (p : ℝ) ^ 2) := by rw [mul_one, mul_one, hν_mul]; congr 1; ring
        _ ≤ ν c₀ := hν_anti (by
            dsimp [c₀]
            have hne1 : (p : ℝ) - 1 ≠ 0 := by linarith
            have hpos : (0 : ℝ) < (p : ℝ) ^ 2 * ((p : ℝ) - 1) := by positivity
            rw [← sub_nonneg]
            have hident : 1 - ((p : ℝ) + 1) / (p : ℝ) ^ 2 - 1 / ((p : ℝ) ^ 2 * ((p : ℝ) - 1)) =
                ((p : ℝ) ^ 3 - 2 * (p : ℝ) ^ 2) / ((p : ℝ) ^ 2 * ((p : ℝ) - 1)) := by
              field_simp [hp_pos.ne', hne1]; ring
            rw [hident]
            exact div_nonneg (by nlinarith) hpos.le)
    have hpow_small : ‖(-πL 1 * z n * f (n + 1)) ^ p‖ ≤ ν c₀ := by
      rw [norm_pow]
      calc ‖-πL 1 * z n * f (n + 1)‖ ^ p ≤ (ν c₀) ^ p := pow_le_pow_left₀ (norm_nonneg _) hb_small p
        _ = ν ((p : ℝ) * c₀) := hν_pow _ _
        _ ≤ ν c₀ := hν_anti (by nlinarith)
    refine le_trans (norm_add_le_max_of_integers hIntL _ _) (max_le ?_ hsum2)
    refine le_trans (norm_add_le_max_of_integers hIntL _ _) (max_le ?_ hpow_small)
    refine le_trans (norm_add_le_max_of_integers hIntL _ _) (max_le ?_ hsum1)
    exact le_trans (norm_sub_le_max_of_integers hIntL _ _) (max_le (hz_AS n) (hf_step n))
  -- Clear denominators: aL n = πL (n + 3) ^ (p ^ 2) * z n ∈ B!
  -- Wait: check ‖aL n‖ ≤ 1! Note for large n, ‖πL (n + 3)^(p^2)‖ = ν(1 / (p^n*(p-1))) -> 1,
  -- while hz_norm only proved ‖z n‖ ≤ ν(-(p+1)/p^3)!
  -- We need the sharper bound ‖z n‖ ≤ ν(-(p+1)/p^(n+3)) so ‖aL n‖ ≤ 1 for ALL n!
  have hz_norm_sharp : ∀ n : ℕ, ‖z n‖ ≤ ν (-((p : ℝ) + 1) / (p : ℝ) ^ (n + 3)) := by
    intro n
    have h1 := hz_AS n
    have hfn := hf_norm n
    have hzp_sub : ‖z n ^ p - z n‖ ≤ ν (-((p : ℝ) + 1) / (p : ℝ) ^ (n + 2)) := by
      have heq : z n ^ p - z n = (z n ^ p - z n - f n) + f n := by ring
      rw [heq]
      refine le_trans (norm_add_le_max_of_integers hIntL _ _) (max_le ?_ hfn)
      exact le_trans h1 (hν_anti (by
        have : -((p : ℝ) + 1) / (p : ℝ) ^ (n + 2) ≤ 0 := by rw [neg_div, neg_nonpos]; positivity
        linarith))
    by_contra hgt; push Not at hgt
    have hz_gt1 : (1 : ℝ) < ‖z n‖ := by
      refine lt_of_le_of_lt ?_ hgt
      rw [← hν_zero]
      exact hν_anti (by rw [neg_div, neg_nonpos]; positivity)
    have hzp_gt : ‖z n‖ < ‖z n ^ p‖ := by
      rw [norm_pow]; exact lt_self_pow₀ hz_gt1 hp_prime.one_lt
    have hmax := norm_add_eq_max_of_ne hIntL (show ‖z n ^ p‖ ≠ ‖-z n‖ by rw [norm_neg]; exact hzp_gt.ne')
    rw [← sub_eq_add_neg, norm_neg, max_eq_left hzp_gt.le, norm_pow] at hmax
    have hpow_gt : ν (-((p : ℝ) + 1) / (p : ℝ) ^ (n + 2)) < ‖z n‖ ^ p := by
      calc ν (-((p : ℝ) + 1) / (p : ℝ) ^ (n + 2))
          = (ν (-((p : ℝ) + 1) / (p : ℝ) ^ (n + 3))) ^ p := by
            rw [hν_pow]; congr 1; rw [pow_succ (p : ℝ) (n + 2)]; field_simp [hp_pos.ne']
        _ < ‖z n‖ ^ p := pow_lt_pow_left₀ hgt (hν_nonneg _) hp_prime.ne_zero
    linarith
  exact ⟨z, hz_norm, hz_norm_sharp, hz_AS, hz_step⟩

private lemma part2_construct {p : ℕ} [Fact p.Prime] (hpodd : p ≠ 2)
    {K L A B : Type} [NormedField K] [CharZero K] [NormedAlgebra ℚ_[p] K]
    [NormedField L] [NormedAlgebra K L]
    [CommRing A] [IsDomain A] [CharZero A]
    [CommRing B] [IsDomain B] [CharZero B]
    [Algebra A K] [IsFractionRing A K] [Algebra B L] [IsFractionRing B L]
    (hIntK : ∀ x : K, x ∈ Set.range (algebraMap A K) ↔ ‖x‖ ≤ 1)
    (hIntL : ∀ x : L, x ∈ Set.range (algebraMap B L) ↔ ‖x‖ ≤ 1)
    [Fact (¬ IsUnit (p : A))] [Fact (¬ IsUnit (p : B))]
    (i : A →+* B) (hincl : ∀ x, algebraMap B L (i x) = algebraMap K L (algebraMap A K x))
    (ζ : ℕ → A) (hζ0 : ζ 0 = 1) (hζ1 : IsPrimitiveRoot (ζ 1) p)
    (hζ : ∀ n, ζ (n + 1) ^ p = ζ n)
    (ϖ : B) (hrootP : ϖ ^ p = p) :
    let u0 : PreTilt A p := reduceTower p ζ hζ - 1
    ∃ b : PreTilt B p,
      b ^ p - tiltMap p i u0 ^ (p ^ 2 * (p - 1)) * b =
        -(tiltMap p i u0 ^ (p ^ 2 * (p - 1)) *
          Polynomial.aeval (tiltMap p i u0) (wittX2 p)) := by
  intro u0
  have hp_prime : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by have := hp_prime.two_le; omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
  have hp_ge3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.one_lt
  have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  let ν : ℝ → ℝ := fun q => (p : ℝ) ^ (-q)
  have hν_nonneg : ∀ q : ℝ, 0 ≤ ν q := fun q => Real.rpow_nonneg hp_pos.le _
  have hν_anti : ∀ {q₁ q₂ : ℝ}, q₁ ≤ q₂ → ν q₂ ≤ ν q₁ := fun h =>
    Real.rpow_le_rpow_of_exponent_le hp_gt1.le (neg_le_neg h)
  have hν_mul : ∀ q₁ q₂ : ℝ, ν q₁ * ν q₂ = ν (q₁ + q₂) := fun q₁ q₂ => by
    dsimp [ν]; rw [← Real.rpow_add hp_pos, neg_add]
  have hν_pow : ∀ (q : ℝ) (k : ℕ), (ν q) ^ k = ν ((k : ℝ) * q) := fun q k => by
    dsimp [ν]; rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]; ring_nf
  have hν_zero : ν 0 = 1 := by simp [ν]
  have hν_one : ν 1 = (p : ℝ)⁻¹ := by simp [ν, Real.rpow_neg_one]
  let π : ℕ → A := fun n => ζ n - 1
  let πL : ℕ → L := fun n => algebraMap B L (i (π n))
  have hπL_eq : ∀ n, πL n = algebraMap K L (algebraMap A K (π n)) := fun n => hincl (π n)
  have hπL_norm : ∀ n, 1 ≤ n → ‖πL n‖ = ν (1 / ((p : ℝ) ^ (n - 1) * ((p : ℝ) - 1))) := by
    intro n hn
    rw [hπL_eq n, norm_algebraMap_eq]
    have h := norm_pi_rpow hIntK ζ hζ0 hζ1 hζ n hn
    simpa [ν, π, neg_div] using h
  have hπL_ne : ∀ n, 1 ≤ n → πL n ≠ 0 := fun n hn h0 => by
    have := hπL_norm n hn
    rw [h0, norm_zero] at this
    exact (Real.rpow_pos_of_pos hp_pos _).ne this
  have hπL_le1 : ∀ n, ‖πL n‖ ≤ 1 := fun n => (hIntL _).mp ⟨i (π n), rfl⟩
  have hnorm_pL : ‖(p : L)‖ = ν 1 := by
    have : (p : L) = algebraMap K L (p : K) := by simp
    rw [this, norm_algebraMap_eq, norm_natCast_p, hν_one]
  have hπ3_norm : ‖πL 3‖ = ν (1 / ((p : ℝ) ^ 2 * ((p : ℝ) - 1))) := by
    simpa using hπL_norm 3 (by norm_num)
  let c₀ : ℝ := 1 / ((p : ℝ) ^ 2 * ((p : ℝ) - 1))
  let f : ℕ → L := fun n => -aeval (πL (n + 3)) (wittX2 p) / πL (n + 3) ^ (p ^ 2)
  obtain ⟨hπ_step_dvd, _, _, _, _, _, _, _, _, _, _⟩ :=
    part2_construct_bounds hpodd hIntK hIntL i hincl ζ hζ0 hζ1 hζ
  obtain ⟨z, hz_norm, hz_norm_sharp, hz_AS, hz_step⟩ :=
    part2_construct_z hpodd hIntK hIntL i hincl ζ hζ0 hζ1 hζ ϖ hrootP
  let aL : ℕ → L := fun n => πL (n + 3) ^ (p ^ 2) * z n
  have haL_int : ∀ n : ℕ, aL n ∈ Set.range (algebraMap B L) := by
    intro n
    rw [hIntL]
    dsimp [aL]
    rw [norm_mul, norm_pow, hπL_norm (n + 3) (by omega), show n + 3 - 1 = n + 2 by omega, hν_pow]
    calc ν (((p ^ 2 : ℕ) : ℝ) * (1 / ((p : ℝ) ^ (n + 2) * ((p : ℝ) - 1)))) * ‖z n‖
        ≤ ν (((p ^ 2 : ℕ) : ℝ) * (1 / ((p : ℝ) ^ (n + 2) * ((p : ℝ) - 1)))) *
            ν (-((p : ℝ) + 1) / (p : ℝ) ^ (n + 3)) :=
          mul_le_mul_of_nonneg_left (hz_norm_sharp n) (hν_nonneg _)
      _ = ν (((p ^ 2 : ℕ) : ℝ) * (1 / ((p : ℝ) ^ (n + 2) * ((p : ℝ) - 1))) +
            -((p : ℝ) + 1) / (p : ℝ) ^ (n + 3)) := hν_mul _ _
      _ ≤ ν 0 := hν_anti (by
          rw [Nat.cast_pow]
          have hne1 : (p : ℝ) - 1 ≠ 0 := by linarith
          have hne2 : (p : ℝ) ^ (n + 3) ≠ 0 := pow_ne_zero _ hp_pos.ne'
          have hpos : (0 : ℝ) < (p : ℝ) ^ (n + 3) * ((p : ℝ) - 1) := by positivity
          have hident : (p : ℝ) ^ 2 * (1 / ((p : ℝ) ^ (n + 2) * ((p : ℝ) - 1))) +
              -((p : ℝ) + 1) / (p : ℝ) ^ (n + 3) =
              ((p : ℝ) ^ 3 - (p : ℝ) ^ 2 + 1) / ((p : ℝ) ^ (n + 3) * ((p : ℝ) - 1)) := by
            rw [show (p : ℝ) ^ (n + 3) = (p : ℝ) ^ (n + 2) * (p : ℝ) by rw [pow_succ]]
            field_simp [hp_pos.ne', hne1, pow_ne_zero (n + 2) hp_pos.ne']
            ring
          rw [hident]
          exact div_nonneg (by nlinarith) hpos.le)
      _ = 1 := hν_zero
  choose aB haB using haL_int
  -- Show i (π 3) ∣ aB (n + 1) ^ p - aB n and i (π 3) ∣ aB n ^ p - ... in B!
  have haB_step : ∀ n : ℕ, i (π 3) ∣ aB (n + 1) ^ p - aB n := by
    intro n
    rw [dvd_iff_norm_le hIntL, map_sub, map_pow, haB, haB, hπ3_norm]
    change ‖aL (n + 1) ^ p - aL n‖ ≤ ν c₀
    dsimp [aL]
    rw [mul_pow, ← pow_mul, show p ^ 2 * p = p ^ 3 by ring]
    have hsplit : πL (n + 4) ^ (p ^ 3) * z (n + 1) ^ p - πL (n + 3) ^ (p ^ 2) * z n =
        πL (n + 4) ^ (p ^ 3) * (z (n + 1) ^ p - z n) +
        (πL (n + 4) ^ (p ^ 3) - πL (n + 3) ^ (p ^ 2)) * z n := by ring
    rw [hsplit]
    refine le_trans (norm_add_le_max_of_integers hIntL _ _) (max_le ?_ ?_)
    · rw [norm_mul, norm_pow]
      calc ‖πL (n + 4)‖ ^ (p ^ 3) * ‖z (n + 1) ^ p - z n‖
          ≤ 1 * ν c₀ := mul_le_mul (pow_le_one₀ (norm_nonneg _) (hπL_le1 _)) (hz_step n) (norm_nonneg _) zero_le_one
        _ = ν c₀ := one_mul _
    · have hdvd_p2 : (p : A) ^ 2 ∣ (π (n + 4) ^ p) ^ (p ^ 2) - π (n + 3) ^ (p ^ 2) := by
        have h1 : (p : A) ^ 2 ∣ (π (n + 4) ^ p) ^ p - π (n + 3) ^ p :=
          pow_sub_pow_of_sub_dvd_p (hπ_step_dvd (n + 3))
        have h2 : (p : A) ^ 2 ∣ ((π (n + 4) ^ p) ^ p) ^ p - (π (n + 3) ^ p) ^ p :=
          dvd_trans h1 (sub_dvd_pow_sub_pow _ _ p)
        simpa only [← pow_mul, ← pow_two, mul_comm p] using h2
      obtain ⟨c, hc⟩ := hdvd_p2
      have hL : πL (n + 4) ^ (p ^ 3) - πL (n + 3) ^ (p ^ 2) = (p : L) ^ 2 * algebraMap B L (i c) := by
        have := congr_arg (fun x => algebraMap B L (i x)) hc
        simp only [map_sub, map_pow, map_mul, map_natCast, ← pow_mul, show p * p ^ 2 = p ^ 3 by ring] at this
        exact this
      rw [hL, norm_mul, norm_mul, norm_pow, hnorm_pL, hν_pow]
      have hc_le : ‖algebraMap B L (i c)‖ ≤ 1 := (hIntL _).mp ⟨i c, rfl⟩
      calc ν ((2 : ℕ) * 1) * ‖algebraMap B L (i c)‖ * ‖z n‖
          ≤ ν 2 * 1 * ν (-((p : ℝ) + 1) / (p : ℝ) ^ 3) :=
            mul_le_mul (by simpa using mul_le_mul_of_nonneg_left hc_le (hν_nonneg 2)) (hz_norm n)
              (norm_nonneg _) (by positivity)
        _ = ν (2 + -((p : ℝ) + 1) / (p : ℝ) ^ 3) := by rw [mul_one, hν_mul]
        _ ≤ ν c₀ := hν_anti (by
            dsimp [c₀]
            have h1 : ((p : ℝ) + 1) / (p : ℝ) ^ 3 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
            have h2 : 1 / ((p : ℝ) ^ 2 * ((p : ℝ) - 1)) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
            rw [neg_div]; linarith)
  have haB_AS : ∀ n : ℕ, i (π 3) ∣
      aB n ^ p - i (π (n + 3)) ^ (p ^ 2 * (p - 1)) * aB n +
        i (π (n + 3)) ^ (p ^ 2 * (p - 1)) * aeval (i (π (n + 3))) (wittX2 p) := by
    intro n
    rw [dvd_iff_norm_le hIntL, map_add, map_sub, map_pow, map_mul, map_mul, map_pow,
      haB, map_aeval_int, hπ3_norm]
    change ‖aL n ^ p - πL (n + 3) ^ (p ^ 2 * (p - 1)) * aL n +
        πL (n + 3) ^ (p ^ 2 * (p - 1)) * aeval (πL (n + 3)) (wittX2 p)‖ ≤ ν c₀
    have heq : aL n ^ p - πL (n + 3) ^ (p ^ 2 * (p - 1)) * aL n +
        πL (n + 3) ^ (p ^ 2 * (p - 1)) * aeval (πL (n + 3)) (wittX2 p) =
        πL (n + 3) ^ (p ^ 3) * (z n ^ p - z n - f n) := by
      dsimp [aL, f]
      have hpow1 : p ^ 2 * p = p ^ 3 := by ring
      have hpow2 : p ^ 2 * (p - 1) + p ^ 2 = p ^ 3 := by
        zify [hp_prime.one_le]; ring
      rw [mul_pow, ← pow_mul, hpow1]
      have hne := pow_ne_zero (p ^ 2) (hπL_ne (n + 3) (by omega))
      have hmul : πL (n + 3) ^ (p ^ 3) = πL (n + 3) ^ (p ^ 2 * (p - 1)) * πL (n + 3) ^ (p ^ 2) := by
        rw [← pow_add, hpow2]
      rw [hmul]
      field_simp [hne]
      ring
    rw [heq, norm_mul, norm_pow]
    calc ‖πL (n + 3)‖ ^ (p ^ 3) * ‖z n ^ p - z n - f n‖
        ≤ 1 * ν c₀ := mul_le_mul (pow_le_one₀ (norm_nonneg _) (hπL_le1 _)) (hz_AS n) (norm_nonneg _) zero_le_one
      _ = ν c₀ := one_mul _
  -- Lift mod i (π 3) to mod p using p^3-th powers!
  have hπ3_p3_dvd : (p : B) ∣ i (π 3) ^ (p ^ 3) := by
    rw [dvd_iff_norm_le hIntL, map_pow, map_natCast, hnorm_pL, norm_pow, hπ3_norm, hν_pow]
    apply hν_anti
    rw [Nat.cast_pow]
    have hpos : (0 : ℝ) < (p : ℝ) ^ 2 * ((p : ℝ) - 1) := by positivity
    rw [mul_one_div, one_le_div hpos]
    nlinarith
  let mkB : B →+* B ⧸ Ideal.span {(p : B)} := Ideal.Quotient.mk (Ideal.span {(p : B)})
  let b₀ : PreTilt B p :=
    ⟨fun n => mkB (aB (n + 3) ^ (p ^ 3)), fun n => by
      rw [← map_pow, ← pow_mul, mul_comm (p ^ 3) p, pow_mul, Ideal.Quotient.eq,
        Ideal.mem_span_singleton]
      exact lift_mod_pi_to_mod_p hπ3_p3_dvd (haB_step (n + 3))⟩
  -- Define τ : PreTilt B p as the shifted tower π (n + 3) mod p
  let τ : PreTilt B p :=
    ⟨fun n => mkB (i (π (n + 3))), fun n => by
      rw [← map_pow, Ideal.Quotient.eq, Ideal.mem_span_singleton]
      have hdvd : (p : A) ∣ π (n + 1 + 3) ^ p - π (n + 3) := by
        rw [show n + 1 + 3 = n + 3 + 1 by omega]; exact hπ_step_dvd (n + 3)
      obtain ⟨c, hc⟩ := hdvd
      exact ⟨i c, by rw [← map_pow, ← map_sub, hc, map_mul, map_natCast]⟩⟩
  have : CharP (B ⧸ Ideal.span {(p : B)}) p :=
    CharP.quotient B p (Fact.out : ¬ IsUnit (p : B))
  have hτ_pow : τ ^ (p ^ 3) = tiltMap p i u0 := by
    apply Perfection.ext
    intro n
    change PreTilt.coeff n (τ ^ (p ^ 3)) = PreTilt.coeff n (tiltMap p i u0)
    rw [map_pow]
    have hlt : PreTilt.coeff n (tiltMap p i u0) = mkB (i (ζ n)) - 1 := by
      dsimp [u0]; rw [map_sub, map_one, map_sub, map_one]; rfl
    rw [hlt]
    change (mkB (i (π (n + 3)))) ^ (p ^ 3) = mkB (i (ζ n)) - 1
    have hstep_mk : ∀ m : ℕ, (mkB (i (π (m + 1)))) ^ p = mkB (i (π m)) := fun m => by
      rw [← map_pow, Ideal.Quotient.eq, Ideal.mem_span_singleton]
      obtain ⟨c, hc⟩ := hπ_step_dvd m
      exact ⟨i c, by rw [← map_pow, ← map_sub, hc, map_mul, map_natCast]⟩
    have h3 : (mkB (i (π (n + 3)))) ^ (p ^ 3) = mkB (i (π n)) := by
      rw [show p ^ 3 = p * p * p by ring, pow_mul, pow_mul, hstep_mk (n + 2), hstep_mk (n + 1),
        hstep_mk n]
    rw [h3]; dsimp [π]; simp only [map_sub, map_one]
  -- Verify b₀ satisfies the equation with τ!
  have hb₀_eq : b₀ ^ p - τ ^ (p ^ 2 * (p - 1)) * b₀ =
      -(τ ^ (p ^ 2 * (p - 1)) * aeval τ (wittX2 p)) := by
    apply Perfection.ext
    intro n
    change PreTilt.coeff n (b₀ ^ p - τ ^ (p ^ 2 * (p - 1)) * b₀) =
      PreTilt.coeff n (-(τ ^ (p ^ 2 * (p - 1)) * aeval τ (wittX2 p)))
    rw [map_sub, map_pow, map_mul, map_pow, map_neg, map_mul, map_pow, map_aeval_int]
    change mkB (aB (n + 3) ^ (p ^ 3)) ^ p -
        mkB (i (π (n + 3))) ^ (p ^ 2 * (p - 1)) * mkB (aB (n + 3) ^ (p ^ 3)) =
      -(mkB (i (π (n + 3))) ^ (p ^ 2 * (p - 1)) * aeval (mkB (i (π (n + 3)))) (wittX2 p))
    have hstep_mk : ∀ m : ℕ, (mkB (i (π (m + 1)))) ^ p = mkB (i (π m)) := fun m => by
      rw [← map_pow, Ideal.Quotient.eq, Ideal.mem_span_singleton]
      obtain ⟨c, hc⟩ := hπ_step_dvd m
      exact ⟨i c, by rw [← map_pow, ← map_sub, hc, map_mul, map_natCast]⟩
    have hπ_shift : mkB (i (π (n + 3))) = mkB (i (π (n + 6))) ^ (p ^ 3) := by
      rw [show p ^ 3 = p * p * p by ring, pow_mul, pow_mul, hstep_mk (n + 5), hstep_mk (n + 4),
        hstep_mk (n + 3)]
    -- Actually even simpler: apply lift_mod_pi_to_mod_p directly to haB_AS (n + 3)!
    have hdvd_p : (p : B) ∣ (aB (n + 3) ^ p - i (π (n + 6)) ^ (p ^ 2 * (p - 1)) * aB (n + 3) +
        i (π (n + 6)) ^ (p ^ 2 * (p - 1)) * aeval (i (π (n + 6))) (wittX2 p)) ^ (p ^ 3) := by
      have h0 : i (π 3) ∣ (aB (n + 3) ^ p - i (π (n + 6)) ^ (p ^ 2 * (p - 1)) * aB (n + 3) +
          i (π (n + 6)) ^ (p ^ 2 * (p - 1)) * aeval (i (π (n + 6))) (wittX2 p)) - 0 := by
        rw [sub_zero]; simpa [show n + 3 + 3 = n + 6 by omega] using haB_AS (n + 3)
      have hlift := lift_mod_pi_to_mod_p hπ3_p3_dvd h0
      simpa [zero_pow (pow_ne_zero 3 hp_prime.ne_zero), sub_zero] using hlift
    have hmk0 : mkB ((aB (n + 3) ^ p - i (π (n + 6)) ^ (p ^ 2 * (p - 1)) * aB (n + 3) +
        i (π (n + 6)) ^ (p ^ 2 * (p - 1)) * aeval (i (π (n + 6))) (wittX2 p)) ^ (p ^ 3)) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact hdvd_p
    -- Expand (x - y + z) ^ (p ^ 3) in char p!
    have hpow_add : ∀ x y : B ⧸ Ideal.span {(p : B)}, (x + y) ^ (p ^ 3) = x ^ (p ^ 3) + y ^ (p ^ 3) := by
      intro x y
      rw [show p ^ 3 = p * p * p by ring, pow_mul, pow_mul, add_pow_char, add_pow_char, add_pow_char]
      simp only [← pow_mul, mul_assoc]
    have hpow_sub : ∀ x y : B ⧸ Ideal.span {(p : B)}, (x - y) ^ (p ^ 3) = x ^ (p ^ 3) - y ^ (p ^ 3) := by
      intro x y
      rw [show p ^ 3 = p * p * p by ring, pow_mul, pow_mul, sub_pow_char, sub_pow_char, sub_pow_char]
      simp only [← pow_mul, mul_assoc]
    have haeval_pow : ∀ (x : B ⧸ Ideal.span {(p : B)}) (g : Polynomial ℤ),
        (aeval x g) ^ (p ^ 3) = aeval (x ^ (p ^ 3)) g := by
      intro x g
      have h1 : ∀ y : B ⧸ Ideal.span {(p : B)}, (aeval y g) ^ p = aeval (y ^ p) g := fun y => by
        have hfr : (aeval y g) ^ p = frobenius (B ⧸ Ideal.span {(p : B)}) p (aeval y g) := rfl
        rw [hfr, g.as_sum_range_C_mul_X_pow]
        simp only [map_sum, map_mul, map_pow, aeval_X, eq_intCast, map_intCast, frobenius_def]
      rw [show p ^ 3 = p * p * p by ring, pow_mul, pow_mul, h1, h1, h1, ← pow_mul, ← pow_mul, mul_assoc]
    have hmap_witt : mkB (aeval (i (π (n + 6))) (wittX2 p)) = aeval (mkB (i (π (n + 6)))) (wittX2 p) := by
      rw [(wittX2 p).as_sum_range_C_mul_X_pow]
      simp only [map_sum, map_mul, map_pow, aeval_X, eq_intCast, map_intCast]
    rw [map_pow, map_add, map_sub, map_pow, map_mul, map_mul, map_pow, hmap_witt,
      hpow_add, hpow_sub, mul_pow, mul_pow, ← pow_mul, mul_comm p (p ^ 3), pow_mul,
      ← pow_mul (mkB (i (π (n + 6)))), mul_comm (p ^ 2 * (p - 1)) (p ^ 3), pow_mul,
      haeval_pow, ← hπ_shift, ← map_pow mkB (aB (n + 3)) (p ^ 3)] at hmk0
    linear_combination hmk0
  -- Finally raise hb₀_eq to p^3-th power to get b = b₀ ^ (p ^ 3)!
  refine ⟨b₀ ^ (p ^ 3), ?_⟩
  have hfr3 : ∀ x : PreTilt B p, x ^ (p ^ 3) = ((frobenius (PreTilt B p) p).comp
      ((frobenius (PreTilt B p) p).comp (frobenius (PreTilt B p) p))) x := fun x => by
    simp only [RingHom.comp_apply, frobenius_def, ← pow_mul, show p * p * p = p ^ 3 by ring]
  let Φ := (frobenius (PreTilt B p) p).comp ((frobenius (PreTilt B p) p).comp (frobenius (PreTilt B p) p))
  have hΦ_eq : ∀ x : PreTilt B p, Φ x = x ^ (p ^ 3) := fun x => (hfr3 x).symm
  have hmap := congr_arg Φ hb₀_eq
  rw [map_sub, map_pow, map_mul, map_pow, map_neg, map_mul, map_pow] at hmap
  have haeval_Φ : Φ (aeval τ (wittX2 p)) = aeval (Φ τ) (wittX2 p) := by
    have : ∀ g : Polynomial ℤ, Φ (aeval τ g) = aeval (Φ τ) g := fun g => by
      rw [g.as_sum_range_C_mul_X_pow]
      simp only [map_sum, map_mul, map_pow, aeval_X, eq_intCast, map_intCast]
    exact this (wittX2 p)
  rw [haeval_Φ, hΦ_eq, hΦ_eq, hτ_pow] at hmap
  exact hmap

private lemma part2_no_root_mod_p {p : ℕ} [Fact p.Prime] (hpodd : p ≠ 2)
    {K A F : Type} [NormedField K] [CharZero K] [NormedAlgebra ℚ_[p] K]
    [IsUltrametricDist K] [CompleteSpace K]
    [CommRing A] [IsDomain A] [ValuationRing A] [CharZero A]
    [Algebra A K] [IsFractionRing A K]
    (hIntK : ∀ x : K, x ∈ Set.range (algebraMap A K) ↔ ‖x‖ ≤ 1)
    [Fact (¬ IsUnit (p : A))]
    (ζ : ℕ → A) (hζ0 : ζ 0 = 1) (hζ1 : IsPrimitiveRoot (ζ 1) p)
    (hζ : ∀ n, ζ (n + 1) ^ p = ζ n)
    [Field F] [Algebra (PreTilt A p) F] [IsFractionRing (PreTilt A p) F] :
    let u0 : PreTilt A p := reduceTower p ζ hζ - 1
    let u : F := algebraMap (PreTilt A p) F u0
    u ≠ 0 ∧ ∀ α : F, α ^ p - α + aeval u (wittX2 p) / u ^ (p ^ 2) = 0 →
      ∃ cLift : A,
        let mkA : A →+* A ⧸ Ideal.span {(p : A)} := Ideal.Quotient.mk (Ideal.span {(p : A)})
        (mkA cLift) ^ p - mkA (ζ 4 - 1) ^ (p ^ 2 * (p - 1)) * mkA cLift +
          mkA (ζ 4 - 1) ^ (p ^ 2 * (p - 1)) * aeval (mkA (ζ 4 - 1)) (wittX2 p) = 0 := by
  intro u0 u
  have hp_prime : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by have := hp_prime.two_le; omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
  have hp_ge3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.one_lt
  have : IsAdicComplete (Ideal.span {(p : A)}) A := isAdicComplete_of_complete hIntK
  have : IsDomain (PreTilt A p) := preTilt_isDomain
  have : CharP F p := charP_of_injective_ringHom (IsFractionRing.injective (PreTilt A p) F) p
  let π : ℕ → A := fun n => ζ n - 1
  have hπ_step_dvd : ∀ n : ℕ, (p : A) ∣ π (n + 1) ^ p - π n := by
    intro n
    have h1 : (1 + π (n + 1)) ^ p = 1 + π n := by dsimp [π]; simp only [add_sub_cancel]; exact hζ n
    have hbin : (1 + π (n + 1)) ^ p =
        1 + π (n + 1) ^ p + ∑ k ∈ Finset.Ico 1 p, (p.choose k : A) * π (n + 1) ^ k := by
      rw [add_comm (1 : A), add_pow, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one,
        Nat.choose_self, Nat.cast_one, mul_one, ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hp_prime.pos]
      simp only [pow_zero, one_pow, Nat.choose_zero_right, Nat.cast_one, mul_one, zero_add]
      have hcongr : ∀ k ∈ Finset.Ico 1 p, π (n + 1) ^ k * (p.choose k : A) =
          (p.choose k : A) * π (n + 1) ^ k := fun k _ => mul_comm _ _
      rw [Finset.sum_congr rfl hcongr]; ring
    have h2 : π (n + 1) ^ p - π n = -∑ k ∈ Finset.Ico 1 p, (p.choose k : A) * π (n + 1) ^ k := by
      linear_combination h1 - hbin
    rw [h2]; apply dvd_neg.mpr; apply Finset.dvd_sum
    intro k hk
    obtain ⟨m, hm⟩ := hp_prime.dvd_choose_self (by have := (Finset.mem_Ico.mp hk).1; omega)
      (Finset.mem_Ico.mp hk).2
    exact dvd_mul_of_dvd_left ⟨(m : A), by rw [hm, Nat.cast_mul]⟩ _
  -- Show u0 ≠ 0 (hence u ≠ 0)
  have hu0_ne : u0 ≠ 0 := by
    intro h0
    have hc1 := congr_arg (fun x : PreTilt A p => PreTilt.coeff 1 x) h0
    change Ideal.Quotient.mk (Ideal.span {(p : A)}) (ζ 1) - 1 = 0 at hc1
    rw [← map_one (Ideal.Quotient.mk (Ideal.span {(p : A)})), ← map_sub,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, dvd_iff_norm_le hIntK,
      map_natCast, norm_natCast_p] at hc1
    have hnorm := norm_pi_rpow hIntK ζ hζ0 hζ1 hζ 1 le_rfl
    rw [hnorm, show (1 : ℕ) - 1 = 0 by rfl, pow_zero, one_mul] at hc1
    have hlt : (p : ℝ)⁻¹ < (p : ℝ) ^ (-(1 : ℝ) / ((p : ℝ) - 1)) := by
      rw [← Real.rpow_neg_one]
      apply Real.rpow_lt_rpow_of_exponent_lt hp_gt1
      rw [neg_div, neg_lt_neg_iff]
      exact (div_lt_one (by linarith)).mpr (by linarith)
    linarith
  have hu_ne : u ≠ 0 := fun h => hu0_ne (IsFractionRing.injective (PreTilt A p) F (by rwa [map_zero]))
  refine ⟨hu_ne, fun α hα => ?_⟩
  -- Define τA : PreTilt A p with τA ^ (p^3) = u0
  let mkA : A →+* A ⧸ Ideal.span {(p : A)} := Ideal.Quotient.mk (Ideal.span {(p : A)})
  let τA : PreTilt A p :=
    ⟨fun n => mkA (π (n + 3)), fun n => by
      rw [← map_pow, Ideal.Quotient.eq, Ideal.mem_span_singleton]
      exact hπ_step_dvd (n + 3)⟩
  have hτA_pow : τA ^ (p ^ 3) = u0 := by
    apply Perfection.ext; intro n
    change mkA (π (n + 3)) ^ (p ^ 3) = mkA (ζ n) - 1
    have hstep : ∀ m, mkA (π (m + 1)) ^ p = mkA (π m) := fun m => by
      rw [← map_pow, Ideal.Quotient.eq, Ideal.mem_span_singleton]; exact hπ_step_dvd m
    rw [show p ^ 3 = p * p * p by ring, pow_mul, pow_mul, hstep (n + 2), hstep (n + 1), hstep n]
    dsimp [π]; simp only [map_sub, map_one]
  -- F is perfect: find α₀ : F with α₀ ^ (p ^ 3) = α
  have hF_perf : ∀ x : F, ∃ y : F, y ^ p = x := by
    intro x
    obtain ⟨⟨a, ⟨b, hb_mem⟩⟩, hfrac⟩ := IsLocalization.surj (nonZeroDivisors (PreTilt A p)) x
    let a' : PreTilt A p := (frobeniusEquiv (PreTilt A p) p).symm a
    let b' : PreTilt A p := (frobeniusEquiv (PreTilt A p) p).symm b
    have ha' : a' ^ p = a := frobenius_apply_frobeniusEquiv_symm (R := PreTilt A p) (p := p) a
    have hb' : b' ^ p = b := frobenius_apply_frobeniusEquiv_symm (R := PreTilt A p) (p := p) b
    have hb_neF : algebraMap (PreTilt A p) F b ≠ 0 := fun h0 =>
      nonZeroDivisors.ne_zero hb_mem (IsFractionRing.injective (PreTilt A p) F (by rwa [map_zero]))
    refine ⟨algebraMap (PreTilt A p) F a' / algebraMap (PreTilt A p) F b', ?_⟩
    rw [div_pow, ← map_pow (algebraMap (PreTilt A p) F), ← map_pow (algebraMap (PreTilt A p) F), ha', hb']
    exact (div_eq_iff hb_neF).mpr hfrac.symm
  obtain ⟨α₁, hα₁⟩ := hF_perf α
  obtain ⟨α₂, hα₂⟩ := hF_perf α₁
  obtain ⟨α₀, hα₀⟩ := hF_perf α₂
  have hα₀_p3 : α₀ ^ (p ^ 3) = α := by
    rw [show p ^ 3 = p * p * p by ring, pow_mul, pow_mul, hα₀, hα₂, hα₁]
  let τF : F := algebraMap (PreTilt A p) F τA
  have hτF_p3 : τF ^ (p ^ 3) = u := by dsimp [τF, u]; rw [← map_pow, hτA_pow]
  have hτF_ne : τF ≠ 0 := fun h0 => hu_ne (by rw [← hτF_p3, h0, zero_pow (pow_ne_zero 3 hp_prime.ne_zero)])
  have hα₀_eq : α₀ ^ p - α₀ + aeval τF (wittX2 p) / τF ^ (p ^ 2) = 0 := by
    apply eq_zero_of_pow_eq_zero (n := p ^ 3)
    let Φ := (frobenius F p).comp ((frobenius F p).comp (frobenius F p))
    have hΦ : ∀ x : F, Φ x = x ^ (p ^ 3) := fun x => by
      simp only [Φ, RingHom.comp_apply, frobenius_def, ← pow_mul, show p * p * p = p ^ 3 by ring]
    rw [← hΦ, map_add, map_sub, map_pow, map_div₀, map_pow]
    have haeval_Φ : Φ (aeval τF (wittX2 p)) = aeval (Φ τF) (wittX2 p) := by
      rw [(wittX2 p).as_sum_range_C_mul_X_pow]
      simp only [map_sum, map_mul, map_pow, aeval_X, eq_intCast, map_intCast]
    rw [haeval_Φ, hΦ, hΦ, hα₀_p3, hτF_p3]
    exact hα
  -- Clear denominator: cF = τF ^ (p^2) * α₀ is integral over PreTilt A p, hence lies in PreTilt A p!
  let cF : F := τF ^ (p ^ 2) * α₀
  have hcF_eq : cF ^ p - τF ^ (p ^ 2 * (p - 1)) * cF +
      τF ^ (p ^ 2 * (p - 1)) * aeval τF (wittX2 p) = 0 := by
    dsimp [cF]
    have hpow1 : p ^ 2 * p = p ^ 3 := by ring
    have hpow2 : p ^ 2 * (p - 1) + p ^ 2 = p ^ 3 := by zify [hp_prime.one_le]; ring
    rw [mul_pow, ← pow_mul, hpow1]
    have hmul : τF ^ (p ^ 3) = τF ^ (p ^ 2 * (p - 1)) * τF ^ (p ^ 2) := by rw [← pow_add, hpow2]
    have h0 := congr_arg (fun x => τF ^ (p ^ 3) * x) hα₀_eq
    simp only [mul_zero] at h0
    rw [hmul] at h0 ⊢
    field_simp [pow_ne_zero (p ^ 2) hτF_ne] at h0 ⊢
    linear_combination h0
  obtain ⟨c, hc⟩ : ∃ c : PreTilt A p, algebraMap (PreTilt A p) F c = cF := by
    obtain ⟨⟨x₁, ⟨x₂, hx₂_mem⟩⟩, hfrac⟩ := IsLocalization.surj (nonZeroDivisors (PreTilt A p)) cF
    have hx₂_ne : x₂ ≠ 0 := nonZeroDivisors.ne_zero hx₂_mem
    have hmul_eq : x₁ ^ p - τA ^ (p ^ 2 * (p - 1)) * x₁ * x₂ ^ (p - 1) +
        τA ^ (p ^ 2 * (p - 1)) * aeval τA (wittX2 p) * x₂ ^ p = 0 := by
      apply IsFractionRing.injective (PreTilt A p) F
      simp only [map_add, map_sub, map_mul, map_pow, map_aeval_int, map_zero]
      have h1 : algebraMap (PreTilt A p) F x₁ = cF * algebraMap (PreTilt A p) F x₂ := hfrac.symm
      rw [h1, mul_pow]
      have hpow_x2 : algebraMap (PreTilt A p) F x₂ ^ p =
          algebraMap (PreTilt A p) F x₂ * algebraMap (PreTilt A p) F x₂ ^ (p - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hp_prime.one_le]
      have heq : (cF ^ p - τF ^ (p ^ 2 * (p - 1)) * cF +
          τF ^ (p ^ 2 * (p - 1)) * aeval τF (wittX2 p)) * algebraMap (PreTilt A p) F x₂ ^ p = 0 := by
        rw [hcF_eq, zero_mul]
      dsimp [τF] at heq
      linear_combination heq + (τF ^ (p ^ 2 * (p - 1)) * cF) * hpow_x2
    have hnorm_le : ‖algebraMap A K x₁.untilt‖ ≤ ‖algebraMap A K x₂.untilt‖ := by
      by_contra hlt; push Not at hlt
      have hx₁_ne : x₁ ≠ 0 := by
        intro h0; rw [h0, preTilt_untilt_zero, map_zero, norm_zero] at hlt
        linarith [norm_nonneg (algebraMap A K x₂.untilt)]
      obtain ⟨y, hy⟩ := preTilt_dvd_of_norm_le hIntK hlt.le hx₁_ne
      have hy_lt : ‖algebraMap A K y.untilt‖ < 1 := by
        have hmul := congr_arg (fun z : PreTilt A p => ‖algebraMap A K z.untilt‖) hy
        rw [map_mul, map_mul, norm_mul] at hmul
        have hx1_pos : 0 < ‖algebraMap A K x₁.untilt‖ := lt_of_le_of_lt (norm_nonneg _) hlt
        nlinarith
      have hx1p_ne : x₁ ^ p ≠ 0 := pow_ne_zero p hx₁_ne
      have hy_eq : 1 = y * (τA ^ (p ^ 2 * (p - 1)) * y ^ (p - 2) -
          τA ^ (p ^ 2 * (p - 1)) * aeval τA (wittX2 p) * y ^ (p - 1)) := by
        apply mul_left_cancel₀ hx1p_ne
        rw [mul_one]
        rw [hy, mul_pow, mul_pow] at hmul_eq
        have hpow1 : p = (p - 1) + 1 := by omega
        have hpow2 : p - 1 = (p - 2) + 1 := by omega
        have heq1 : x₁ * (x₁ ^ (p - 1) * y ^ (p - 1)) = x₁ ^ p * y ^ (p - 1) := by
          rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hp_prime.one_le]
        have heq2 : y * y ^ (p - 2) = y ^ (p - 1) := by rw [← pow_succ', show p - 2 + 1 = p - 1 by omega]
        have heq3 : y * y ^ (p - 1) = y ^ p := by rw [← pow_succ', Nat.sub_add_cancel hp_prime.one_le]
        linear_combination hmul_eq + τA ^ (p ^ 2 * (p - 1)) * heq1 -
          x₁ ^ p * τA ^ (p ^ 2 * (p - 1)) * heq2 +
          x₁ ^ p * τA ^ (p ^ 2 * (p - 1)) * aeval τA (wittX2 p) * heq3
      have h1 := congr_arg (fun z : PreTilt A p => ‖algebraMap A K z.untilt‖) hy_eq
      simp only [map_one, norm_one, map_mul, norm_mul] at h1
      have hle1 : ‖algebraMap A K (τA ^ (p ^ 2 * (p - 1)) * y ^ (p - 2) -
          τA ^ (p ^ 2 * (p - 1)) * aeval τA (wittX2 p) * y ^ (p - 1)).untilt‖ ≤ 1 :=
        (hIntK _).mp ⟨_, rfl⟩
      nlinarith [norm_nonneg (algebraMap A K y.untilt)]
    obtain ⟨c, hc_mul⟩ := preTilt_dvd_of_norm_le hIntK hnorm_le hx₂_ne
    refine ⟨c, ?_⟩
    have hx2_F : algebraMap (PreTilt A p) F x₂ ≠ 0 := fun h0 =>
      hx₂_ne (IsFractionRing.injective (PreTilt A p) F (by rwa [map_zero]))
    apply mul_right_cancel₀ hx2_F
    rw [← map_mul, mul_comm c x₂, ← hc_mul, hfrac]
  have hc_eq : c ^ p - τA ^ (p ^ 2 * (p - 1)) * c +
      τA ^ (p ^ 2 * (p - 1)) * aeval τA (wittX2 p) = 0 := by
    apply IsFractionRing.injective (PreTilt A p) F
    simp only [map_add, map_sub, map_mul, map_pow, map_aeval_int, map_zero, hc]
    exact hcF_eq
  -- Take coordinate 1 in A / p:
  have hc1_eq := congr_arg (fun x : PreTilt A p => PreTilt.coeff 1 x) hc_eq
  simp only [map_add, map_sub, map_mul, map_pow, map_aeval_int, map_zero] at hc1_eq
  change (PreTilt.coeff 1 c) ^ p - mkA (π 4) ^ (p ^ 2 * (p - 1)) * (PreTilt.coeff 1 c) +
      mkA (π 4) ^ (p ^ 2 * (p - 1)) * aeval (mkA (π 4)) (wittX2 p) = 0 at hc1_eq
  -- Lift PreTilt.coeff 1 c to cLift : A
  obtain ⟨cLift, hcLift⟩ := Ideal.Quotient.mk_surjective (PreTilt.coeff 1 c)
  refine ⟨cLift, ?_⟩
  simpa only [hcLift] using hc1_eq

private lemma part2_no_root {p : ℕ} [Fact p.Prime] (hpodd : p ≠ 2)
    {K A F : Type} [NormedField K] [CharZero K] [NormedAlgebra ℚ_[p] K]
    [IsUltrametricDist K] [CompleteSpace K]
    [CommRing A] [IsDomain A] [ValuationRing A] [CharZero A]
    [Algebra A K] [IsFractionRing A K]
    (hIntK : ∀ x : K, x ∈ Set.range (algebraMap A K) ↔ ‖x‖ ≤ 1)
    [Fact (¬ IsUnit (p : A))]
    (ζ : ℕ → A) (hζ0 : ζ 0 = 1) (hζ1 : IsPrimitiveRoot (ζ 1) p)
    (hζ : ∀ n, ζ (n + 1) ^ p = ζ n)
    (hdense : ∀ (x : K) (ε : ℝ), 0 < ε → ∃ (n : ℕ) (c : ℕ → ℚ_[p]),
      ‖x - ∑ j ∈ Finset.range (p ^ n),
        algebraMap ℚ_[p] K (c j) * algebraMap A K (ζ n) ^ j‖ < ε)
    [Field F] [Algebra (PreTilt A p) F] [IsFractionRing (PreTilt A p) F] :
    let u0 : PreTilt A p := reduceTower p ζ hζ - 1
    let u : F := algebraMap (PreTilt A p) F u0
    u ≠ 0 ∧ ∀ α : F, α ^ p - α + aeval u (wittX2 p) / u ^ (p ^ 2) ≠ 0 := by
  intro u0 u
  have hp_prime : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by have := hp_prime.two_le; omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.one_lt
  obtain ⟨hu_ne, hmod_p⟩ := part2_no_root_mod_p (F := F) hpodd hIntK ζ hζ0 hζ1 hζ
  refine ⟨hu_ne, fun α hα => ?_⟩
  obtain ⟨cLift, hc1_eq⟩ := hmod_p α hα
  let π : ℕ → A := fun n => ζ n - 1
  let mkA : A →+* A ⧸ Ideal.span {(p : A)} := Ideal.Quotient.mk (Ideal.span {(p : A)})
  have hπ_step_dvd : ∀ n : ℕ, (p : A) ∣ π (n + 1) ^ p - π n := by
    intro n
    have h1 : (1 + π (n + 1)) ^ p = 1 + π n := by dsimp [π]; simp only [add_sub_cancel]; exact hζ n
    have hbin : (1 + π (n + 1)) ^ p =
        1 + π (n + 1) ^ p + ∑ k ∈ Finset.Ico 1 p, (p.choose k : A) * π (n + 1) ^ k := by
      rw [add_comm (1 : A), add_pow, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one,
        Nat.choose_self, Nat.cast_one, mul_one, ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hp_prime.pos]
      simp only [pow_zero, one_pow, Nat.choose_zero_right, Nat.cast_one, mul_one, zero_add]
      have hcongr : ∀ k ∈ Finset.Ico 1 p, π (n + 1) ^ k * (p.choose k : A) =
          (p.choose k : A) * π (n + 1) ^ k := fun k _ => mul_comm _ _
      rw [Finset.sum_congr rfl hcongr]; ring
    have h2 : π (n + 1) ^ p - π n = -∑ k ∈ Finset.Ico 1 p, (p.choose k : A) * π (n + 1) ^ k := by
      linear_combination h1 - hbin
    rw [h2]; apply dvd_neg.mpr; apply Finset.dvd_sum
    intro k hk
    obtain ⟨m, hm⟩ := hp_prime.dvd_choose_self (by have := (Finset.mem_Ico.mp hk).1; omega)
      (Finset.mem_Ico.mp hk).2
    exact dvd_mul_of_dvd_left ⟨(m : A), by rw [hm, Nat.cast_mul]⟩ _
  obtain ⟨n₀, coeff₀, happrox⟩ := hdense (algebraMap A K cLift) (p : ℝ)⁻¹ (inv_pos.mpr hp_pos)
  let N : ℕ := max n₀ 4
  have hN4 : 4 ≤ N := le_max_right _ _
  have hNn₀ : n₀ ≤ N := le_max_left _ _
  let dN : ℕ := p ^ (N - 1) * (p - 1)
  have hdN_pos : 0 < dN := mul_pos (pow_pos hp_prime.pos _) (by omega)
  -- Express ∑_{j < p^n₀} coeff₀ j * (ζ n₀)^j as P_raw(π N) with P_raw : Polynomial ℚ_[p]
  let P_raw : Polynomial ℚ_[p] :=
    ∑ j ∈ Finset.range (p ^ n₀), C (coeff₀ j) * (1 + X : Polynomial ℚ_[p]) ^ (j * p ^ (N - n₀))
  have hP_raw_eval : aeval (algebraMap A K (π N)) P_raw =
      ∑ j ∈ Finset.range (p ^ n₀), algebraMap ℚ_[p] K (coeff₀ j) * algebraMap A K (ζ n₀) ^ j := by
    dsimp [P_raw]
    simp only [map_sum, map_mul, map_pow, map_add, map_one, aeval_C, aeval_X]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    have hadd : 1 + algebraMap A K (π N) = algebraMap A K (ζ N) := by
      dsimp [π]; rw [map_sub, map_one]; ring
    rw [hadd, mul_comm, pow_mul, ← map_pow]
    have hstep : ζ N ^ p ^ (N - n₀) = ζ n₀ := by
      have := zeta_pow_step ζ hζ n₀ (N - n₀)
      rwa [Nat.add_sub_cancel' hNn₀] at this
    rw [hstep]
  -- Reduce P_raw modulo the monic Eisenstein polynomial Φ_N(1 + X) over ℚ_[p]
  obtain ⟨hΦ_monic, hΦ_deg, _, _⟩ := cyclotomic_poly_eisenstein (p := p) N (by omega)
  let Φ_Z : Polynomial ℤ := ∑ k ∈ Finset.range p, (1 + X : Polynomial ℤ) ^ (k * p ^ (N - 1))
  let Φ_Qp : Polynomial ℚ_[p] := Φ_Z.map (Int.castRingHom ℚ_[p])
  have hΦ_Qp_monic : Φ_Qp.Monic := hΦ_monic.map _
  have hΦ_Qp_deg : Φ_Qp.natDegree = dN := by
    rw [natDegree_map_eq_of_injective (Int.cast_injective (α := ℚ_[p]))]; exact hΦ_deg
  have hΦ_Qp_eval : aeval (algebraMap A K (π N)) Φ_Qp = 0 := by
    dsimp [Φ_Qp, Φ_Z]
    rw [Polynomial.map_sum]
    simp only [Polynomial.map_pow, Polynomial.map_add, Polynomial.map_one, Polynomial.map_X,
      map_sum, map_pow, map_add, map_one, aeval_X]
    have h1 : ∀ k ∈ Finset.range p, (1 + algebraMap A K (π N)) ^ (k * p ^ (N - 1)) =
        algebraMap A K (ζ 1) ^ k := by
      intro k _
      have hadd : 1 + algebraMap A K (π N) = algebraMap A K (ζ N) := by
        dsimp [π]; rw [map_sub, map_one]; ring
      rw [hadd, mul_comm, pow_mul, ← map_pow]
      have hstep : ζ N ^ p ^ (N - 1) = ζ 1 := by
        have := zeta_pow_step ζ hζ 1 (N - 1)
        rwa [Nat.add_sub_cancel' (by omega)] at this
      rw [hstep]
    rw [Finset.sum_congr rfl h1]
    have hgeom : ∑ k ∈ Finset.range p, (ζ 1) ^ k = 0 := hζ1.geom_sum_eq_zero hp_prime.one_lt
    simp only [← map_pow, ← map_sum, hgeom, map_zero]
  let P : Polynomial ℚ_[p] := P_raw %ₘ Φ_Qp
  have hP_eval : aeval (algebraMap A K (π N)) P =
      ∑ j ∈ Finset.range (p ^ n₀), algebraMap ℚ_[p] K (coeff₀ j) * algebraMap A K (ζ n₀) ^ j := by
    have hmod := Polynomial.modByMonic_add_div P_raw Φ_Qp
    have hev := congr_arg (aeval (algebraMap A K (π N))) hmod
    rw [map_add, map_mul, hΦ_Qp_eval, zero_mul, add_zero, hP_raw_eval] at hev
    exact hev
  have hP_deg : ∀ j, dN ≤ j → P.coeff j = 0 := by
    intro j hj
    by_cases hP0 : P = 0
    · simp [hP0]
    · apply coeff_eq_zero_of_natDegree_lt
      have hlt := Polynomial.natDegree_modByMonic_lt P_raw hΦ_Qp_monic (by
        intro h1; have := congr_arg natDegree h1; rw [hΦ_Qp_deg, natDegree_one] at this
        have : 1 < dN := by dsimp [dN]; nlinarith [pow_pos hp_prime.pos (N - 1)]
        omega)
      rw [hΦ_Qp_deg] at hlt
      exact lt_of_lt_of_le hlt hj
  -- Show ‖P.eval (π N)‖ ≤ 1, hence ‖P.coeff j‖ ≤ 1 for all j < dN!
  have hP_norm_le1 : ‖aeval (algebraMap A K (π N)) P‖ ≤ 1 := by
    rw [hP_eval]
    have hcLift_le : ‖algebraMap A K cLift‖ ≤ 1 := (hIntK _).mp ⟨cLift, rfl⟩
    have hdiff_le : ‖algebraMap A K cLift -
        ∑ j ∈ Finset.range (p ^ n₀), algebraMap ℚ_[p] K (coeff₀ j) * algebraMap A K (ζ n₀) ^ j‖ ≤ 1 :=
      le_trans happrox.le (inv_le_one_of_one_le₀ hp_gt1.le)
    have heq : ∑ j ∈ Finset.range (p ^ n₀), algebraMap ℚ_[p] K (coeff₀ j) * algebraMap A K (ζ n₀) ^ j =
        algebraMap A K cLift - (algebraMap A K cLift -
          ∑ j ∈ Finset.range (p ^ n₀), algebraMap ℚ_[p] K (coeff₀ j) * algebraMap A K (ζ n₀) ^ j) := by ring
    rw [heq]
    exact le_trans (norm_sub_le_max_of_integers hIntK _ _) (max_le hcLift_le hdiff_le)
  have hP_as_sum : aeval (algebraMap A K (π N)) P =
      ∑ j ∈ Finset.range dN, algebraMap ℚ_[p] K (P.coeff j) * algebraMap A K (π N) ^ j := by
    conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
    simp only [map_sum, map_mul, map_pow, aeval_C, aeval_X]
    refine Finset.sum_subset_zero_on_sdiff ?_ ?_ (fun _ _ => rfl)
    · intro j hj; rw [Finset.mem_range] at hj ⊢
      by_cases hP0 : P = 0
      · rw [hP0, natDegree_zero] at hj; omega
      · have hlt := Polynomial.natDegree_modByMonic_lt P_raw hΦ_Qp_monic (by
          intro h1; have := congr_arg natDegree h1; rw [hΦ_Qp_deg, natDegree_one] at this
          have : 1 < dN := by dsimp [dN]; nlinarith [pow_pos hp_prime.pos (N - 1)]
          omega)
        rw [hΦ_Qp_deg] at hlt
        change j < dN
        have : P.natDegree < dN := hlt
        omega
    · intro j hj
      rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range, not_lt] at hj
      rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero, zero_mul]
  have hπN_pow : ‖algebraMap A K (π N)‖ ^ dN = (p : ℝ)⁻¹ := norm_pi_pow hIntK ζ hζ0 hζ1 hζ N (by omega)
  have hP_pair : ∀ j₁ ∈ Finset.range dN, ∀ j₂ ∈ Finset.range dN,
      algebraMap ℚ_[p] K (P.coeff j₁) * algebraMap A K (π N) ^ j₁ ≠ 0 →
      algebraMap ℚ_[p] K (P.coeff j₂) * algebraMap A K (π N) ^ j₂ ≠ 0 →
      ‖algebraMap ℚ_[p] K (P.coeff j₁) * algebraMap A K (π N) ^ j₁‖ =
      ‖algebraMap ℚ_[p] K (P.coeff j₂) * algebraMap A K (π N) ^ j₂‖ → j₁ = j₂ := by
    intro j₁ hj₁ j₂ hj₂ hne₁ hne₂ heq
    rw [Finset.mem_range] at hj₁ hj₂
    have hc₁ : P.coeff j₁ ≠ 0 := fun h => hne₁ (by simp [h])
    have hc₂ : P.coeff j₂ ≠ 0 := fun h => hne₂ (by simp [h])
    have hpow_eq := congr_arg (fun y : ℝ => y ^ dN) heq
    simp only [norm_mul, norm_pow, mul_pow, norm_algebraMap_eq,
      Padic.norm_eq_zpow_neg_valuation hc₁, Padic.norm_eq_zpow_neg_valuation hc₂] at hpow_eq
    have hπj : ∀ j : ℕ, (‖algebraMap A K (π N)‖ ^ j) ^ dN = ((p : ℝ)⁻¹) ^ j := fun j => by
      rw [← pow_mul, mul_comm j dN, pow_mul, hπN_pow]
    rw [hπj j₁, hπj j₂,
        ← zpow_natCast ((p : ℝ) ^ _), ← zpow_mul,
        ← zpow_natCast ((p : ℝ) ^ _), ← zpow_mul,
        ← zpow_neg_one (p : ℝ), ← zpow_natCast ((p : ℝ) ^ (-1 : ℤ)), ← zpow_mul,
        ← zpow_natCast ((p : ℝ) ^ (-1 : ℤ)), ← zpow_mul,
        ← zpow_add₀ hp_pos.ne', ← zpow_add₀ hp_pos.ne'] at hpow_eq
    have hexp := StrictMono.injective (zpow_right_strictMono₀ hp_gt1) hpow_eq
    have hdiv : (dN : ℤ) ∣ (j₁ : ℤ) - (j₂ : ℤ) :=
      ⟨-(P.coeff j₁).valuation - -(P.coeff j₂).valuation, by linarith⟩
    have h0 : ((j₁ : ℤ) - (j₂ : ℤ)).natAbs = 0 :=
      Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd.mp hdiv) (by omega)
    omega
  have hP_coeff_le1 : ∀ j ∈ Finset.range dN, ‖P.coeff j‖ ≤ 1 := by
    intro j hj
    by_cases hcj : P.coeff j = 0
    · rw [hcj, norm_zero]; exact zero_le_one
    · have hπN_ne : algebraMap A K (π N) ≠ 0 := by
        intro h0; rw [h0, norm_zero, zero_pow hdN_pos.ne'] at hπN_pow
        exact (inv_ne_zero hp_pos.ne') hπN_pow.symm
      have hterm_ne : ∃ i ∈ Finset.range dN,
          algebraMap ℚ_[p] K (P.coeff i) * algebraMap A K (π N) ^ i ≠ 0 :=
        ⟨j, hj, mul_ne_zero ((_root_.map_ne_zero _).mpr hcj) (pow_ne_zero j hπN_ne)⟩
      obtain ⟨i₀, _, _, hsum_eq, hmax⟩ := norm_sum_eq_max_of_pairwise_ne hIntK
        (Finset.range dN) (fun i => algebraMap ℚ_[p] K (P.coeff i) * algebraMap A K (π N) ^ i)
        hP_pair hterm_ne
      rw [← hP_as_sum] at hsum_eq
      have hterm_le1 : ‖algebraMap ℚ_[p] K (P.coeff j) * algebraMap A K (π N) ^ j‖ ≤ 1 :=
        le_trans (hmax j hj) (hsum_eq ▸ hP_norm_le1)
      have hpow_le : (‖P.coeff j‖ * ‖algebraMap A K (π N)‖ ^ j) ^ dN ≤ 1 := by
        rw [norm_mul, norm_pow, norm_algebraMap_eq] at hterm_le1
        exact pow_le_one₀ (by positivity) hterm_le1
      have hπj : (‖algebraMap A K (π N)‖ ^ j) ^ dN = ((p : ℝ)⁻¹) ^ j := by
        rw [← pow_mul, mul_comm j dN, pow_mul, hπN_pow]
      rw [mul_pow, hπj,
        Padic.norm_eq_zpow_neg_valuation hcj, ← zpow_natCast ((p : ℝ) ^ _), ← zpow_mul,
        ← zpow_neg_one, ← zpow_natCast ((p : ℝ) ^ (-1 : ℤ)), ← zpow_mul,
        ← zpow_add₀ hp_pos.ne'] at hpow_le
      have hexp_le : -(P.coeff j).valuation * (dN : ℤ) + (-1 : ℤ) * (j : ℕ) ≤ 0 := by
        by_contra hgt; push Not at hgt
        have : (1 : ℝ) < (p : ℝ) ^ (-(P.coeff j).valuation * (dN : ℤ) + (-1 : ℤ) * (j : ℕ)) := by
          rw [← zpow_zero (p : ℝ)]; exact zpow_right_strictMono₀ hp_gt1 hgt
        linarith
      have hval_nonneg : 0 ≤ (P.coeff j).valuation := by
        rw [Finset.mem_range] at hj
        by_contra hneg; push Not at hneg
        have h1 : 1 ≤ -(P.coeff j).valuation := by omega
        have : (dN : ℤ) ≤ -(P.coeff j).valuation * (dN : ℤ) := by nlinarith
        omega
      rw [Padic.norm_eq_zpow_neg_valuation hcj, ← zpow_zero (p : ℝ)]
      exact (zpow_right_strictMono₀ hp_gt1).monotone (by omega)
  -- Approximate each P.coeff j (j < dN) by zmodRepr : ℕ modulo p!
  let m : ℕ → ℕ := fun j =>
    if hj : j < dN then
      PadicInt.zmodRepr (⟨P.coeff j, hP_coeff_le1 j (Finset.mem_range.mpr hj)⟩ : ℤ_[p])
    else 0
  have hm_sub : ∀ j ∈ Finset.range dN, ‖P.coeff j - (m j : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ := by
    intro j hj
    have hjlt : j < dN := Finset.mem_range.mp hj
    have hlt1 : ‖P.coeff j - (m j : ℚ_[p])‖ < 1 := by
      let x : ℤ_[p] := ⟨P.coeff j, hP_coeff_le1 j (Finset.mem_range.mpr hjlt)⟩
      have hmj : m j = PadicInt.zmodRepr x := by dsimp [m]; rw [dif_pos hjlt]
      rw [hmj]
      have h : ‖x - (PadicInt.zmodRepr x : ℤ_[p])‖ < 1 := PadicInt.norm_sub_zmodRepr_lt_one x
      rw [PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_natCast] at h
      have hx : (x : ℚ_[p]) = P.coeff j := rfl
      rwa [hx] at h
    by_cases h0 : P.coeff j - (m j : ℚ_[p]) = 0
    · rw [h0, norm_zero]; positivity
    · rw [Padic.norm_eq_zpow_neg_valuation h0] at hlt1 ⊢
      have hv_pos : 1 ≤ (P.coeff j - (m j : ℚ_[p])).valuation := by
        by_contra hle; push Not at hle
        have : (1 : ℝ) ≤ (p : ℝ) ^ (-(P.coeff j - (m j : ℚ_[p])).valuation) := by
          rw [← zpow_zero (p : ℝ)]; exact (zpow_right_strictMono₀ hp_gt1).monotone (by omega)
        linarith
      rw [← zpow_neg_one]
      exact (zpow_right_strictMono₀ hp_gt1).monotone (by omega)
  -- Show cLift ≡ ∑ j < dN, (m j : A) * (π N)^j (mod p)!
  have hcLift_cong : (p : A) ∣ cLift - ∑ j ∈ Finset.range dN, (m j : A) * π N ^ j := by
    rw [dvd_iff_norm_le hIntK, map_sub, map_sum, map_natCast, norm_natCast_p]
    have hsplit : algebraMap A K cLift - ∑ j ∈ Finset.range dN, algebraMap A K ((m j : A) * π N ^ j) =
        (algebraMap A K cLift - aeval (algebraMap A K (π N)) P) +
        ∑ j ∈ Finset.range dN, algebraMap ℚ_[p] K (P.coeff j - (m j : ℚ_[p])) * algebraMap A K (π N) ^ j := by
      rw [hP_as_sum]
      simp only [map_mul, map_pow, map_natCast, map_sub, sub_mul, Finset.sum_sub_distrib]
      ring
    rw [hsplit]
    refine le_trans (norm_add_le_max_of_integers hIntK _ _) (max_le ?_ ?_)
    · rw [hP_eval]; exact happrox.le
    · refine norm_sum_le_of_integers hIntK _ _ (by positivity) fun j hj => ?_
      rw [norm_mul, norm_algebraMap_eq, norm_pow]
      have hπ_le1 : ‖algebraMap A K (π N)‖ ≤ 1 := (hIntK _).mp ⟨π N, rfl⟩
      calc ‖P.coeff j - (m j : ℚ_[p])‖ * ‖algebraMap A K (π N)‖ ^ j
          ≤ (p : ℝ)⁻¹ * 1 := mul_le_mul (hm_sub j hj) (pow_le_one₀ (norm_nonneg _) hπ_le1)
            (by positivity) (by positivity)
        _ = (p : ℝ)⁻¹ := mul_one _
  let C_poly : Polynomial (ZMod p) := ∑ j ∈ Finset.range dN, C (m j : ZMod p) * X ^ j
  let q : ℕ := p ^ (N - 4)
  -- Map (ZMod p) →+* A / p
  have : CharP (A ⧸ Ideal.span {(p : A)}) p := CharP.quotient A p (Fact.out : ¬ IsUnit (p : A))
  let φZ : ZMod p →+* A ⧸ Ideal.span {(p : A)} := ZMod.castHom (dvd_refl p) (A ⧸ Ideal.span {(p : A)})
  let G : Polynomial (ZMod p) :=
    C_poly ^ p - X ^ (p ^ 2 * (p - 1) * q) * C_poly +
      X ^ (p ^ 2 * (p - 1) * q) * ((wittX2 p).map (Int.castRingHom (ZMod p))).comp (X ^ q)
  have hG_eval : eval₂ φZ (mkA (π N)) G = 0 := by
    have hc1_eq_C : mkA cLift = eval₂ φZ (mkA (π N)) C_poly := by
      have hmk_eq : mkA cLift = mkA (∑ j ∈ Finset.range dN, (m j : A) * π N ^ j) := by
        rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]; exact hcLift_cong
      rw [hmk_eq, map_sum]
      dsimp [C_poly]
      rw [eval₂_finsetSum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_natCast, map_pow, eval₂_mul, eval₂_C, eval₂_X_pow]
      simp [φZ]
    have hπ4_eq : mkA (π 4) = mkA (π N) ^ q := by
      have hstep : ∀ k : ℕ, mkA (π (4 + k)) ^ (p ^ k) = mkA (π 4) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [← Nat.add_assoc, pow_succ', pow_mul, ← map_pow]
          have h1 : mkA (π (4 + k + 1) ^ p) = mkA (π (4 + k)) := by
            rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]; exact hπ_step_dvd (4 + k)
          rw [h1, ih]
      have hNstep := hstep (N - 4)
      rw [Nat.add_sub_cancel' hN4] at hNstep
      exact hNstep.symm
    dsimp [G]
    rw [eval₂_add, eval₂_sub, eval₂_pow, eval₂_mul, eval₂_mul, eval₂_X_pow, ← hc1_eq_C,
      mul_comm (p ^ 2 * (p - 1)) q, pow_mul, ← hπ4_eq]
    have hcomp_eval : eval₂ φZ (mkA (π N)) (((wittX2 p).map (Int.castRingHom (ZMod p))).comp (X ^ q)) =
        aeval (mkA (π 4)) (wittX2 p) := by
      rw [eval₂_comp, eval₂_X_pow, ← hπ4_eq, eval₂_map]
      rw [aeval_def]
      congr 1
      ext n
      simp [φZ]
    rw [hcomp_eval]
    exact hc1_eq
  -- Show X ^ dN ∣ G in (ZMod p)[X]!
  have hdvd_G : X ^ dN ∣ G := by
    have hmon : (X ^ dN : Polynomial (ZMod p)).Monic := monic_X_pow dN
    let R : Polynomial (ZMod p) := G %ₘ X ^ dN
    have hR_eq : R + X ^ dN * (G /ₘ X ^ dN) = G := Polynomial.modByMonic_add_div G (X ^ dN)
    have hπN_dN : mkA (π N) ^ dN = 0 := by
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
        dvd_iff_norm_le hIntK, map_pow, map_natCast, norm_pow, norm_natCast_p, hπN_pow]
    have hR_eval : eval₂ φZ (mkA (π N)) R = 0 := by
      have h := congr_arg (eval₂ φZ (mkA (π N))) hR_eq
      rw [eval₂_add, eval₂_mul, eval₂_X_pow, hπN_dN, zero_mul, add_zero, hG_eval] at h
      exact h
    have hR_zero : R = 0 := by
      by_contra hR_ne
      have hR_deg : R.natDegree < dN := by
        have hlt := Polynomial.natDegree_modByMonic_lt G hmon (by
          intro h1; have := congr_arg natDegree h1; rw [natDegree_X_pow, natDegree_one] at this
          have : 1 < dN := by dsimp [dN]; nlinarith [pow_pos hp_prime.pos (N - 1)]
          omega)
        rwa [natDegree_X_pow] at hlt
      let R_A : A := ∑ j ∈ Finset.range dN, ((R.coeff j).val : A) * π N ^ j
      have hRA_dvd : (p : A) ∣ R_A := by
        rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
        have hmk : mkA R_A = eval₂ φZ (mkA (π N)) R := by
          dsimp [R_A]
          rw [map_sum]
          conv_rhs => rw [R.as_sum_range_C_mul_X_pow]
          rw [eval₂_finsetSum]
          symm
          refine Finset.sum_subset_zero_on_sdiff (by
            intro j hj; rw [Finset.mem_range] at hj ⊢; omega) (by
            intro j hj; rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range, not_lt] at hj
            rw [coeff_eq_zero_of_natDegree_lt (by omega), ZMod.val_zero, Nat.cast_zero, zero_mul, map_zero])
            (fun j _ => by
              rw [map_mul, map_natCast, map_pow, eval₂_mul, eval₂_C, eval₂_X_pow]
              congr 1
              have : φZ (R.coeff j) = ((R.coeff j).val : A ⧸ Ideal.span {(p : A)}) := by
                conv_lhs => rw [← ZMod.natCast_zmod_val (R.coeff j)]
                simp [φZ]
              exact this)
        rw [hmk, hR_eval]
      have hRA_le : ‖algebraMap A K R_A‖ ≤ (p : ℝ)⁻¹ := by
        rw [dvd_iff_norm_le hIntK, map_natCast, norm_natCast_p] at hRA_dvd; exact hRA_dvd
      -- On the other hand, terms of R_A have pairwise distinct norms > p⁻¹!
      have hcoeff_norm : ∀ j ∈ Finset.range dN, R.coeff j ≠ 0 →
          ‖(((R.coeff j).val : ℕ) : K)‖ = 1 := by
        intro j _ hne
        have hval_pos : 0 < (R.coeff j).val := Nat.pos_of_ne_zero (fun h => hne ((ZMod.val_eq_zero _).mp h))
        have hval_lt : (R.coeff j).val < p := ZMod.val_lt _
        have hndvd : ¬ p ∣ (R.coeff j).val := Nat.not_dvd_of_pos_of_lt hval_pos hval_lt
        have hpadic : ‖(((R.coeff j).val : ℕ) : ℚ_[p])‖ = 1 := by
          rw [Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr hval_pos.ne')]
          have hv : ((((R.coeff j).val : ℕ) : ℚ_[p])).valuation = 0 := by
            rw [Padic.valuation_natCast]
            exact_mod_cast padicValNat.eq_zero_of_not_dvd hndvd
          rw [hv, neg_zero, zpow_zero]
        have hcastK : ((((R.coeff j).val : ℕ) : K)) = algebraMap ℚ_[p] K (((R.coeff j).val : ℕ) : ℚ_[p]) :=
          (map_natCast (algebraMap ℚ_[p] K) (R.coeff j).val).symm
        rw [hcastK, norm_algebraMap_eq, hpadic]
      have hπN_lt1 : ‖algebraMap A K (π N)‖ < 1 := by
        by_contra hge; push Not at hge
        have h1 : (1 : ℝ) ≤ ‖algebraMap A K (π N)‖ ^ dN := one_le_pow₀ hge
        rw [hπN_pow] at h1
        have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp_gt1
        linarith
      have hπN_pos : 0 < ‖algebraMap A K (π N)‖ := by
        rw [norm_pos_iff]
        intro h0; rw [h0, norm_zero, zero_pow hdN_pos.ne'] at hπN_pow
        exact (inv_ne_zero hp_pos.ne') hπN_pow.symm
      have hR_pair : ∀ j₁ ∈ Finset.range dN, ∀ j₂ ∈ Finset.range dN,
          algebraMap A K (((R.coeff j₁).val : A) * π N ^ j₁) ≠ 0 →
          algebraMap A K (((R.coeff j₂).val : A) * π N ^ j₂) ≠ 0 →
          ‖algebraMap A K (((R.coeff j₁).val : A) * π N ^ j₁)‖ =
          ‖algebraMap A K (((R.coeff j₂).val : A) * π N ^ j₂)‖ → j₁ = j₂ := by
        intro j₁ hj₁ j₂ hj₂ hne₁ hne₂ heq
        have hc₁ : R.coeff j₁ ≠ 0 := fun h => hne₁ (by simp [h])
        have hc₂ : R.coeff j₂ ≠ 0 := fun h => hne₂ (by simp [h])
        simp only [map_mul, map_natCast, map_pow, norm_mul, norm_pow,
          hcoeff_norm j₁ hj₁ hc₁, hcoeff_norm j₂ hj₂ hc₂, one_mul] at heq
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : ‖algebraMap A K (π N)‖ ^ j₂ < ‖algebraMap A K (π N)‖ ^ j₁ :=
            pow_lt_pow_right_of_lt_one₀ hπN_pos hπN_lt1 hlt
          linarith
        · have : ‖algebraMap A K (π N)‖ ^ j₁ < ‖algebraMap A K (π N)‖ ^ j₂ :=
            pow_lt_pow_right_of_lt_one₀ hπN_pos hπN_lt1 hgt
          linarith
      have hR_ex : ∃ j ∈ Finset.range dN, algebraMap A K (((R.coeff j).val : A) * π N ^ j) ≠ 0 := by
        refine ⟨R.natDegree, Finset.mem_range.mpr hR_deg, ?_⟩
        rw [map_mul, map_natCast, map_pow]
        have hlc : R.coeff R.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hR_ne
        have h1 : (((R.coeff R.natDegree).val : ℕ) : K) ≠ 0 := by
          intro h0
          have := hcoeff_norm _ (Finset.mem_range.mpr hR_deg) hlc
          rw [h0, norm_zero] at this
          exact zero_ne_one this
        exact mul_ne_zero h1 (pow_ne_zero _ (norm_pos_iff.mp hπN_pos))
      obtain ⟨j₀, hj₀, hne₀, hsum_eq, _⟩ := norm_sum_eq_max_of_pairwise_ne hIntK
        (Finset.range dN) (fun j => algebraMap A K (((R.coeff j).val : A) * π N ^ j))
        hR_pair hR_ex
      have hRA_eq : algebraMap A K R_A =
          ∑ j ∈ Finset.range dN, algebraMap A K (((R.coeff j).val : A) * π N ^ j) := by
        dsimp [R_A]; rw [map_sum]
      rw [hRA_eq, hsum_eq] at hRA_le
      have hc₀ : R.coeff j₀ ≠ 0 := fun h => hne₀ (by simp [h])
      rw [map_mul, map_natCast, map_pow, norm_mul, norm_pow, hcoeff_norm j₀ hj₀ hc₀, one_mul] at hRA_le
      have hgt_p : (p : ℝ)⁻¹ < ‖algebraMap A K (π N)‖ ^ j₀ := by
        rw [← hπN_pow]
        exact pow_lt_pow_right_of_lt_one₀ hπN_pos hπN_lt1 (Finset.mem_range.mp hj₀)
      linarith
    rw [hR_zero, zero_add] at hR_eq
    exact ⟨G /ₘ X ^ dN, hR_eq.symm⟩
  have hdN_eq : dN = p ^ 3 * (p - 1) * q := by
    dsimp [dN, q]
    rw [mul_right_comm, ← pow_add]
    congr 2; omega
  rw [hdN_eq] at hdvd_G
  exact telescoping_AS_impossible p hpodd N hN4 C_poly hdvd_G

private lemma part2_main :
    ∀ (p : ℕ) [Fact p.Prime]
      (K : Type) [NormedField K] [CharZero K] [NormedAlgebra ℚ_[p] K]
      [IsUltrametricDist K] [CompleteSpace K]
      (L : Type) [NormedField L] [NormedAlgebra K L] [CompleteSpace L]
      (A B : Type) [CommRing A] [IsDomain A] [ValuationRing A] [CharZero A]
      [CommRing B] [IsDomain B] [ValuationRing B] [CharZero B]
      [Algebra A K] [IsFractionRing A K] [Algebra B L] [IsFractionRing B L]
      (_integersK : ∀ x : K, x ∈ Set.range (algebraMap A K) ↔ ‖x‖ ≤ 1)
      (_integersL : ∀ x : L, x ∈ Set.range (algebraMap B L) ↔ ‖x‖ ≤ 1)
      [Fact (¬ IsUnit (p : A))] [Fact (¬ IsUnit (p : B))]
      (i : A →+* B) (_incl : ∀ x, algebraMap B L (i x) = algebraMap K L (algebraMap A K x))
      (ζ : ℕ → A) (_zeta0 : ζ 0 = 1) (_zeta1 : IsPrimitiveRoot (ζ 1) p)
      (hζ : ∀ n, ζ (n + 1) ^ p = ζ n)
      (_dense : ∀ (x : K) (ε : ℝ), 0 < ε → ∃ (n : ℕ) (c : ℕ → ℚ_[p]),
        ‖x - ∑ j ∈ Finset.range (p ^ n),
          algebraMap ℚ_[p] K (c j) * algebraMap A K (ζ n) ^ j‖ < ε)
      (ϖ : B) (_rootP : ϖ ^ p = p)
      (_kummer : IntermediateField.adjoin K ({algebraMap B L ϖ} : Set L) = ⊤)
      (F E : Type) [Field F] [Field E] [Algebra F E]
      [Algebra (PreTilt A p) F] [IsFractionRing (PreTilt A p) F]
      [Algebra (PreTilt B p) E] [IsFractionRing (PreTilt B p) E]
      (_tiltIncl : ∀ x, algebraMap F E (algebraMap (PreTilt A p) F x) =
        algebraMap (PreTilt B p) E (tiltMap p i x))
      (_tiltDegree : Module.finrank F E = Module.finrank K L),
      let u0 : PreTilt A p := reduceTower p ζ hζ - 1
      let u : F := algebraMap (PreTilt A p) F u0
      (p = 2 → Module.finrank F E = 1 ∧ IntermediateField.adjoin F ({(0 : E)} : Set E) = ⊤) ∧
      (p ≠ 2 →
        ∃ b : PreTilt B p,
          b ^ p - tiltMap p i u0 ^ (p ^ 2 * (p - 1)) * b =
            -(tiltMap p i u0 ^ (p ^ 2 * (p - 1)) *
              Polynomial.aeval (tiltMap p i u0) (wittX2 p)) ∧
          let α : E := algebraMap (PreTilt B p) E b / algebraMap F E u ^ (p ^ 2)
          Module.finrank F E = p ∧
            IntermediateField.adjoin F ({α} : Set E) = ⊤ ∧
            minpoly F α = X ^ p - X + C (Polynomial.aeval u (wittX2 p) / u ^ (p ^ 2))) := by
  intro p hp K _ _ _ _ _ L _ _ _ A B _ _ _ _ _ _ _ _ _ _ _ _
    _integersK _integersL _ _ i _incl ζ _zeta0 _zeta1 hζ _dense ϖ _rootP _kummer
    F E _ _ _ _ _ _ _ _tiltIncl _tiltDegree
  have hp_prime : p.Prime := Fact.out
  have : IsAdicComplete (Ideal.span {(p : A)}) A := isAdicComplete_of_complete _integersK
  have : IsDomain (PreTilt A p) := preTilt_isDomain
  have : CharP F p := charP_of_injective_ringHom (IsFractionRing.injective (PreTilt A p) F) p
  have : CharP E p := charP_of_injective_ringHom (algebraMap F E).injective p
  constructor
  · intro hp2
    subst hp2
    have hζ1_neg : ζ 1 = -1 := by
      have hsq : (ζ 1 - 1) * (ζ 1 + 1) = 0 := by
        have h1 : (ζ 1) ^ 2 = 1 := _zeta1.pow_eq_one
        linear_combination h1
      rcases mul_eq_zero.mp hsq with h | h
      · exfalso; exact _zeta1.ne_one (by norm_num) (sub_eq_zero.mp h)
      · exact eq_neg_of_add_eq_zero_left h
    have hζ3_pow4 : (ζ 3) ^ 4 = -1 := by
      have h1 : (ζ 3) ^ 4 = ((ζ 3) ^ 2) ^ 2 := by ring
      rw [h1, hζ 2, hζ 1, hζ1_neg]
    have hsqrt2 : (ζ 3 - (ζ 3) ^ 3) ^ 2 = (2 : A) := by
      have h6 : (ζ 3) ^ 6 = (ζ 3) ^ 4 * (ζ 3) ^ 2 := by ring
      calc (ζ 3 - (ζ 3) ^ 3) ^ 2 = (ζ 3) ^ 2 - 2 * (ζ 3) ^ 4 + (ζ 3) ^ 6 := by ring
        _ = (ζ 3) ^ 2 - 2 * (-1) + (-1) * (ζ 3) ^ 2 := by rw [h6, hζ3_pow4]
        _ = 2 := by ring
    let s2 : K := algebraMap A K (ζ 3 - (ζ 3) ^ 3)
    have hϖ_mem : algebraMap B L ϖ ∈ (⊥ : IntermediateField K L) := by
      have hdiff : (algebraMap B L ϖ - algebraMap K L s2) * (algebraMap B L ϖ + algebraMap K L s2) = 0 := by
        have h1 : algebraMap B L ϖ ^ 2 = (2 : L) := by rw [← map_pow, _rootP, map_natCast]; norm_num
        have h2 : algebraMap K L s2 ^ 2 = (2 : L) := by
          dsimp [s2]; rw [← map_pow, ← map_pow, hsqrt2, map_ofNat, map_ofNat]
        linear_combination h1 - h2
      rcases mul_eq_zero.mp hdiff with h | h
      · have heq : algebraMap B L ϖ = algebraMap K L s2 := sub_eq_zero.mp h
        rw [heq]; exact IntermediateField.algebraMap_mem ⊥ s2
      · have heq : algebraMap B L ϖ = algebraMap K L (-s2) := by
          rw [map_neg]; exact eq_neg_of_add_eq_zero_left h
        rw [heq]; exact IntermediateField.algebraMap_mem ⊥ (-s2)
    have hKL_one : Module.finrank K L = 1 := by
      have hbot : IntermediateField.adjoin K ({algebraMap B L ϖ} : Set L) = ⊥ := by
        rw [IntermediateField.adjoin_eq_bot_iff]
        intro x hx; rw [Set.mem_singleton_iff] at hx; rw [hx]; exact hϖ_mem
      rw [_kummer] at hbot
      exact IntermediateField.bot_eq_top_iff_finrank_eq_one.mp hbot.symm
    have hFE_one : Module.finrank F E = 1 := by rw [_tiltDegree, hKL_one]
    refine ⟨hFE_one, ?_⟩
    have hbot_top : (⊥ : IntermediateField F E) = ⊤ :=
      IntermediateField.bot_eq_top_iff_finrank_eq_one.mpr hFE_one
    exact eq_top_iff.mpr (hbot_top ▸ bot_le)
  · intro hpodd
    obtain ⟨hu_ne, hno_root⟩ := part2_no_root (F := F) hpodd _integersK ζ _zeta0 _zeta1 hζ _dense
    obtain ⟨b, hb_eq⟩ := part2_construct hpodd _integersK _integersL i _incl ζ _zeta0 _zeta1 hζ ϖ _rootP
    -- Prove p has no p-th root in K (using part2_construct on K itself + hno_root!)
    have hno_pth_root : ∀ y : K, y ^ p ≠ (p : K) := by
      intro y hy
      have hy_norm : ‖y‖ ≤ 1 := by
        have h1 : ‖y‖ ^ p = (p : ℝ)⁻¹ := by rw [← norm_pow, hy, norm_natCast_p]
        by_contra hgt; push Not at hgt
        have h2 : (1 : ℝ) < ‖y‖ ^ p := one_lt_pow₀ hgt hp_prime.ne_zero
        have h3 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp_prime.one_lt)
        linarith
      obtain ⟨yA, hyA⟩ := (_integersK y).mpr hy_norm
      have hyA_pow : yA ^ p = (p : A) := IsFractionRing.injective A K (by
        rw [map_pow, hyA, hy, map_natCast])
      obtain ⟨bA, hbA⟩ := part2_construct (K := K) (L := K) (A := A) (B := A) hpodd
        _integersK _integersK (RingHom.id A) (fun _ => rfl) ζ _zeta0 _zeta1 hζ yA hyA_pow
      have htilt_id : tiltMap p (RingHom.id A) = RingHom.id (PreTilt A p) := by
        ext x
        apply Perfection.ext; intro n
        change Ideal.quotientMap (Ideal.span {(p : A)}) (RingHom.id A) (le_refl _) (PreTilt.coeff n x) = PreTilt.coeff n x
        obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (PreTilt.coeff n x)
        rw [← ha]
        rfl
      rw [htilt_id, RingHom.id_apply] at hbA
      let u0 : PreTilt A p := reduceTower p ζ hζ - 1
      let u : F := algebraMap (PreTilt A p) F u0
      have hu_ne' : u ≠ 0 := hu_ne
      let αF : F := algebraMap (PreTilt A p) F bA / u ^ (p ^ 2)
      apply hno_root αF
      change αF ^ p - αF + aeval u (wittX2 p) / u ^ (p ^ 2) = 0
      have hbA_F : algebraMap (PreTilt A p) F bA ^ p - u ^ (p ^ 2 * (p - 1)) * algebraMap (PreTilt A p) F bA =
          -(u ^ (p ^ 2 * (p - 1)) * aeval u (wittX2 p)) := by
        have h := congr_arg (algebraMap (PreTilt A p) F) hbA
        rw [map_sub, map_pow, map_mul, map_pow, map_neg, map_mul, map_pow, map_aeval_int] at h
        exact h
      dsimp [αF]
      have hpow1 : p ^ 2 * p = p ^ 3 := by ring
      have hpow2 : p ^ 2 * (p - 1) + p ^ 2 = p ^ 3 := by zify [hp_prime.one_le]; ring
      rw [div_pow, ← pow_mul, hpow1]
      have hmul : u ^ (p ^ 3) = u ^ (p ^ 2 * (p - 1)) * u ^ (p ^ 2) := by rw [← pow_add, hpow2]
      rw [hmul]
      field_simp [pow_ne_zero (p ^ 2) hu_ne', pow_ne_zero (p ^ 2 * (p - 1)) hu_ne']
      linear_combination hbA_F
    -- Hence X ^ p - C (p : K) is irreducible over K, so [L : K] = p and [E : F] = p!
    have hζ1K : IsPrimitiveRoot (algebraMap A K (ζ 1)) p :=
      _zeta1.map_of_injective (IsFractionRing.injective A K)
    have hpK_ne : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
    have hirr_K : Irreducible (X ^ p - C (p : K) : Polynomial K) :=
      kummer_irreducible hζ1K hpK_ne hno_pth_root
    have hϖ_root : aeval (algebraMap B L ϖ) (X ^ p - C (p : K) : Polynomial K) = 0 := by
      rw [map_sub, map_pow, aeval_X, aeval_C, ← map_pow, _rootP, map_natCast, map_natCast, sub_self]
    have hϖ_min : minpoly K (algebraMap B L ϖ) = X ^ p - C (p : K) :=
      (minpoly.eq_of_irreducible_of_monic hirr_K hϖ_root (monic_X_pow_sub_C _ hp_prime.ne_zero)).symm
    have hϖ_int : IsIntegral K (algebraMap B L ϖ) :=
      ⟨X ^ p - C (p : K), monic_X_pow_sub_C _ hp_prime.ne_zero, hϖ_root⟩
    have hKL_eq : Module.finrank K L = p := by
      have hfin := IntermediateField.adjoin.finrank hϖ_int
      rw [_kummer, IntermediateField.finrank_top', hϖ_min, natDegree_X_pow_sub_C] at hfin
      exact hfin
    have hFE_eq : Module.finrank F E = p := by rw [_tiltDegree, hKL_eq]
    -- Verify α satisfies X^p - X + C (aeval u (wittX2 p) / u ^ (p^2)) = 0 and conclude!
    let u0 : PreTilt A p := reduceTower p ζ hζ - 1
    let u : F := algebraMap (PreTilt A p) F u0
    let α : E := algebraMap (PreTilt B p) E b / algebraMap F E u ^ (p ^ 2)
    have huE_ne : algebraMap F E u ≠ 0 := (_root_.map_ne_zero _).mpr hu_ne
    have hα_root : aeval α (X ^ p - X + C (aeval u (wittX2 p) / u ^ (p ^ 2)) : Polynomial F) = 0 := by
      simp only [map_add, map_sub, map_pow, aeval_X, aeval_C, map_div₀, map_pow]
      have hb_E : algebraMap (PreTilt B p) E b ^ p -
          algebraMap F E u ^ (p ^ 2 * (p - 1)) * algebraMap (PreTilt B p) E b =
          -(algebraMap F E u ^ (p ^ 2 * (p - 1)) * aeval (algebraMap F E u) (wittX2 p)) := by
        have h := congr_arg (algebraMap (PreTilt B p) E) hb_eq
        rw [map_sub, map_pow, map_mul, map_pow, map_neg, map_mul, map_pow, map_aeval_int, ← _tiltIncl] at h
        exact h
      have haeval_FE : algebraMap F E (aeval u (wittX2 p)) = aeval (algebraMap F E u) (wittX2 p) := by
        rw [(wittX2 p).as_sum_range_C_mul_X_pow]
        simp only [map_sum, map_mul, map_pow, aeval_X, eq_intCast, map_intCast]
      rw [haeval_FE]
      dsimp [α]
      have hpow1 : p ^ 2 * p = p ^ 3 := by ring
      have hpow2 : p ^ 2 * (p - 1) + p ^ 2 = p ^ 3 := by zify [hp_prime.one_le]; ring
      rw [div_pow, ← pow_mul, hpow1]
      have hmul : algebraMap F E u ^ (p ^ 3) =
          algebraMap F E u ^ (p ^ 2 * (p - 1)) * algebraMap F E u ^ (p ^ 2) := by rw [← pow_add, hpow2]
      rw [hmul]
      field_simp [pow_ne_zero (p ^ 2) huE_ne, pow_ne_zero (p ^ 2 * (p - 1)) huE_ne]
      linear_combination hb_E
    let fAS : Polynomial F := X ^ p - X + C (aeval u (wittX2 p) / u ^ (p ^ 2))
    have hfAS_irr : Irreducible fAS := artin_schreier_irreducible hno_root
    have hfAS_monic : fAS.Monic := by
      dsimp [fAS]
      have h1 : (X ^ p - X : Polynomial F).Monic := by
        apply Monic.sub_of_left (monic_X_pow p)
        rw [degree_X, degree_X_pow]; exact_mod_cast hp_prime.one_lt
      apply Monic.add_of_left h1
      have hdeg1 : (X ^ p - X : Polynomial F).degree = p := by
        rw [degree_eq_natDegree h1.ne_zero]
        have : (X ^ p - X : Polynomial F).natDegree = p := by
          rw [natDegree_sub_eq_left_of_natDegree_lt]
          · exact natDegree_X_pow p
          · rw [natDegree_X, natDegree_X_pow]; exact hp_prime.one_lt
        rw [this]
      rw [hdeg1]; exact lt_of_le_of_lt degree_C_le (by exact_mod_cast hp_prime.pos)
    have hfAS_deg : fAS.natDegree = p := by
      dsimp [fAS]
      have h1 : (X ^ p - X : Polynomial F).natDegree = p := by
        rw [natDegree_sub_eq_left_of_natDegree_lt]
        · exact natDegree_X_pow p
        · rw [natDegree_X, natDegree_X_pow]; exact hp_prime.one_lt
      rw [natDegree_add_eq_left_of_natDegree_lt]
      · exact h1
      · rw [natDegree_C, h1]; exact hp_prime.pos
    have hα_min : minpoly F α = fAS :=
      (minpoly.eq_of_irreducible_of_monic hfAS_irr hα_root hfAS_monic).symm
    have hα_int : IsIntegral F α := ⟨fAS, hfAS_monic, hα_root⟩
    have hadjoin_top : IntermediateField.adjoin F ({α} : Set E) = ⊤ := by
      have hfin_adj : Module.finrank F (IntermediateField.adjoin F ({α} : Set E)) = p := by
        rw [IntermediateField.adjoin.finrank hα_int, hα_min, hfAS_deg]
      have hmul := Module.finrank_mul_finrank F (IntermediateField.adjoin F ({α} : Set E)) E
      rw [hfin_adj, hFE_eq] at hmul
      have h1 : Module.finrank (IntermediateField.adjoin F ({α} : Set E)) E = 1 :=
        Nat.eq_of_mul_eq_mul_left hp_prime.pos (by linarith)
      exact IntermediateField.finrank_eq_one_iff_eq_top.mp h1
    exact ⟨b, hb_eq, hFE_eq, hadjoin_top, hα_min⟩

end Part2

end OMA.P_mo_265687_c3

theorem OMA.solution : type_of% @OMA.S_mo_265687_c3.main :=
  ⟨OMA.P_mo_265687_c3.part1_main, OMA.P_mo_265687_c3.part2_main⟩
