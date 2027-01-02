import OMAStatements.S_mo_83863_c2
import Mathlib

namespace P83863
open OMA.S_mo_83863_c2 PowerSeries Quaternion

variable {k : Type} [Field k]

/-- The line `v = z u`. -/
noncomputable def P (z : k) : R k := X - C (C z * X)

lemma red (z : k) (f : R k) : ∃ (q : R k) (s : PowerSeries k), f = P z * q + C s := by
  let q : R k := PowerSeries.mk fun n => PowerSeries.mk fun m =>
    ∑ i ∈ Finset.range (m + 1), z ^ i * coeff (m - i) (coeff (n + 1 + i) f)
  refine ⟨q, coeff 0 f + C z * X * coeff 0 q, ?_⟩
  ext n m
  rcases n with _ | n
  · simp [P, sub_mul, coeff_zero_X_mul]
  · have h1 : coeff (n + 1) (P z * q + C (coeff 0 f + C z * X * coeff 0 q)) =
        coeff n q - C z * X * coeff (n + 1) q := by
      rw [map_add, P, sub_mul, map_sub, coeff_succ_X_mul, coeff_C_mul, coeff_C]; simp
    rw [h1, map_sub, mul_assoc, coeff_C_mul]
    rcases m with _ | m
    · simp [q]
    · rw [coeff_succ_X_mul]
      simp only [q, coeff_mk]
      rw [Finset.sum_range_succ', Finset.mul_sum]
      have : ∀ i ∈ Finset.range (m + 1), z ^ (i + 1) * coeff (m + 1 - (i + 1)) (coeff (n + 1 + (i + 1)) f) =
          z * (z ^ i * coeff (m - i) (coeff (n + 1 + 1 + i) f)) := by
        intro i _
        rw [Nat.add_sub_add_right, show n + 1 + (i + 1) = n + 1 + 1 + i by ring]; ring
      rw [Finset.sum_congr rfl this]; simp

lemma uniq (z : k) (s : PowerSeries k) (h : P z ∣ C s) : s = 0 := by
  obtain ⟨q, hq⟩ := h
  have h0 : s = -(C z * X * coeff 0 q) := by
    have := congrArg (coeff 0) hq
    simpa [P, sub_mul, coeff_zero_X_mul] using this
  have hn : ∀ n, coeff n q = C z * X * coeff (n + 1) q := by
    intro n
    have := congrArg (coeff (n + 1)) hq
    rw [P, sub_mul, map_sub, coeff_succ_X_mul, coeff_C_mul, coeff_C] at this
    simpa [sub_eq_zero] using this.symm
  have hp : ∀ n, coeff 0 q = X ^ n * (C z ^ n * coeff n q) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [ih, hn n]; ring
  have : coeff 0 q = 0 := by
    ext n
    exact X_pow_dvd_iff.1 ⟨_, hp (n + 1)⟩ n (by omega)
  rw [h0, this]; simp

lemma dvd_iff_of {z : k} {f q : R k} {s : PowerSeries k} (h : f = P z * q + C s) :
    P z ∣ f ↔ s = 0 := by
  rw [h]
  constructor
  · intro h1; exact uniq z s ((dvd_add_right (dvd_mul_right _ _)).1 h1)
  · rintro rfl; simp

lemma P_prime (z : k) : Prime (P z) := by
  refine ⟨fun h => ?_, fun h => ?_, fun f g h => ?_⟩
  · have := congrArg (coeff 1) h
    simp [P, coeff_C, coeff_one_X] at this
  · exact one_ne_zero (uniq z 1 (h.dvd))
  · obtain ⟨q, s, hf⟩ := red z f
    obtain ⟨q', s', hg⟩ := red z g
    have h1 : f * g = P z * (q * g + C s * q') + C (s * s') := by
      rw [hf, hg, map_mul]; ring
    rw [dvd_iff_of h1, mul_eq_zero] at h
    rwa [dvd_iff_of hf, dvd_iff_of hg]

lemma P_ne {z w : k} (h : z ≠ w) : ¬ P z ∣ P w := by
  intro h1
  have h2 : P w = P z * 1 + C (C (z - w) * X) := by simp only [P, map_sub, map_mul]; ring
  rw [dvd_iff_of h2] at h1
  have := congrArg (coeff 1) h1
  simp [sub_eq_zero, h] at this

lemma parity {c : k} (hc : c ≠ 0) (e : ℕ) {y z : PowerSeries k}
    (h : C c * X ^ (2 * e + 1) * y ^ 2 = z ^ 2) : y = 0 := by
  by_contra hy
  have hz : z ≠ 0 := by
    rintro rfl
    have hc' : (C c : PowerSeries k) ≠ 0 := by simpa using hc
    simp [hc', hy, X_ne_zero] at h
  have h1 := congrArg order h
  rw [order_mul, order_mul, sq, sq, order_mul, order_mul, order_X_pow,
    order_zero_of_unit ((isUnit_iff_ne_zero.2 hc).map C),
    ← ENat.coe_toNat (order_eq_top.not.2 hy), ← ENat.coe_toNat (order_eq_top.not.2 hz)] at h1
  norm_cast at h1
  omega

/-- If `g ≡ c u^(odd)` modulo the line, then `g` is not a square there. -/
lemma nonres {z c : k} (hc : c ≠ 0) (e : ℕ) {g y w : R k}
    (hg : P z ∣ g - C (C c * X ^ (2 * e + 1))) (h : P z ∣ g * y ^ 2 - w ^ 2) : P z ∣ y ∧ P z ∣ w := by
  obtain ⟨r, hr⟩ := hg
  obtain ⟨q, s, hy⟩ := red z y
  obtain ⟨q', s', hw⟩ := red z w
  have h1 : g * y ^ 2 - w ^ 2 = P z * (r * y ^ 2 + C (C c * X ^ (2 * e + 1)) * (P z * q ^ 2 + 2 * q * C s)
      - (P z * q' ^ 2 + 2 * q' * C s')) + C (C c * X ^ (2 * e + 1) * s ^ 2 - s' ^ 2) := by
    rw [sub_eq_iff_eq_add.1 hr, map_sub, map_mul (C : PowerSeries k →+* R k) _ (s ^ 2), map_pow, map_pow]
    rw [hw]
    have : y ^ 2 = (P z * q + C s) ^ 2 := by rw [← hy]
    linear_combination (C (C c * X ^ (2 * e + 1)) : R k) * this
  rw [dvd_iff_of h1, sub_eq_zero] at h
  have hs : s = 0 := parity hc e h
  have hs' : s' = 0 := by rw [hs] at h; simpa using h.symm
  exact ⟨(dvd_iff_of hy).2 hs, (dvd_iff_of hw).2 hs'⟩

variable {z : k}

lemma a_eq : a k = P 1 := by simp [a, P, u, v]
lemma b_eq (hz : z ^ 2 = -1) : b k = P (-1) * P z * P (-z) := by
  have : (C (C z) : R k) ^ 2 = -1 := by rw [← map_pow, ← map_pow, hz]; simp
  simp only [b, P, u, v, map_mul, map_neg, map_one]
  linear_combination ((X + C X) * C X ^ 2 : R k) * this

lemma res_b (h2 : (2 : k) ≠ 0) {y w : R k} (h : a k ∣ b k * y ^ 2 - w ^ 2) : a k ∣ y ∧ a k ∣ w := by
  rw [a_eq] at *
  have h4 : (4 : k) ≠ 0 := by
    have : (4 : k) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  refine nonres h4 1 ⟨X ^ 2 + 2 * C X * X + 3 * C X ^ 2, ?_⟩ h
  simp only [b, P, u, v, map_mul, map_one, map_pow, map_ofNat]; ring

lemma res_a (hz1 : z ≠ 1) {y w : R k} (h : P z ∣ a k * y ^ 2 - w ^ 2) : P z ∣ y ∧ P z ∣ w := by
  refine nonres (sub_ne_zero.2 hz1) 0 ⟨1, ?_⟩ h
  simp only [a, P, u, v, map_mul, map_sub, map_one]; ring

lemma comb {D f : R k} {z : k} (hD : D ∣ f) (hP : P z ∣ f) (h : ¬ P z ∣ D) : D * P z ∣ f := by
  obtain ⟨g, rfl⟩ := hD
  exact mul_dvd_mul_left _ (((P_prime z).dvd_or_dvd hP).resolve_left h)

lemma ne_facts (h2 : (2 : k) ≠ 0) (hz : z ^ 2 = -1) :
    z ≠ 1 ∧ z ≠ -1 ∧ z ≠ -z := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl; apply h2; linear_combination hz
  · rintro rfl; apply h2; linear_combination hz
  · intro h
    have : 2 * z = 0 := by linear_combination h
    have h0 := (mul_eq_zero.1 this).resolve_left h2
    rw [h0] at hz; norm_num at hz

/-- The arithmetic core of maximality. -/
lemma core (h2 : (2 : k) ≠ 0) (hz : z ^ 2 = -1) {x1 x2 x3 : R k}
    (h : a k * b k ∣ b k * x1 ^ 2 + a k * x2 ^ 2 - x3 ^ 2) :
    a k ∣ x1 ∧ b k ∣ x2 ∧ a k * b k ∣ x3 := by
  obtain ⟨n1, n2, n3⟩ := ne_facts h2 hz
  have n4 : (1 : k) ≠ -1 := by intro h; apply h2; linear_combination h
  have n5 : -z ≠ 1 := by intro h; apply n2; linear_combination -h
  have n6 : -z ≠ -1 := by intro h; apply n1; linear_combination -h
  have ha : a k ∣ b k * x1 ^ 2 - x3 ^ 2 := by
    have := (dvd_mul_right _ _).trans h
    have h' := dvd_sub this (dvd_mul_right (a k) (x2 ^ 2))
    convert h' using 1; ring
  obtain ⟨h1, h3⟩ := res_b h2 ha
  have hP : ∀ w, w ≠ 1 → P w ∣ b k → P w ∣ x2 ∧ P w ∣ x3 := by
    intro w hw hb
    apply res_a hw
    have := (hb.trans (dvd_mul_left _ _)).trans h
    have h' := dvd_sub this (hb.trans (dvd_mul_right (b k) (x1 ^ 2)))
    convert h' using 1; ring
  have hb := b_eq hz
  obtain ⟨p1, q1⟩ := hP (-1) (Ne.symm n4) ⟨P z * P (-z), by rw [hb]; ring⟩
  obtain ⟨p2, q2⟩ := hP z n1 ⟨P (-1) * P (-z), by rw [hb]; ring⟩
  obtain ⟨p3, q3⟩ := hP (-z) n5 ⟨P (-1) * P z, by rw [hb]; ring⟩
  have nd : ∀ {w : k} {f g : R k}, ¬ P w ∣ f → ¬ P w ∣ g → ¬ P w ∣ f * g := fun h h' h'' =>
    ((P_prime _).dvd_or_dvd h'').elim h h'
  refine ⟨h1, ?_, ?_⟩
  · rw [hb]
    exact comb (comb p1 p2 (P_ne n2)) p3 (nd (P_ne n6) (P_ne n3.symm))
  · rw [hb, a_eq, ← mul_assoc, ← mul_assoc]
    rw [a_eq] at h3
    exact comb (comb (comb h3 q1 (P_ne n4.symm)) q2 (nd (P_ne n1) (P_ne n2))) q3
      (nd (nd (P_ne n5) (P_ne n6)) (P_ne n3.symm))

lemma descent (h2 : (2 : k) ≠ 0) (n : ℕ) : ∀ x0 x1 x2 x3 : R k,
    x0 ^ 2 - a k * x1 ^ 2 - b k * x2 ^ 2 + a k * b k * x3 ^ 2 = 0 →
    a k ^ n ∣ x0 ∧ a k ^ n ∣ x1 ∧ a k ^ n ∣ x2 ∧ a k ^ n ∣ x3 := by
  have a0 : a k ≠ 0 := by rw [a_eq]; exact (P_prime 1).ne_zero
  induction n with
  | zero => simp
  | succ n ih =>
    intro x0 x1 x2 x3 h
    obtain ⟨⟨y2, rfl⟩, ⟨y0, rfl⟩⟩ := res_b (y := x2) (w := x0) h2
      ⟨-x1 ^ 2 + b k * x3 ^ 2, by linear_combination -h⟩
    have h' : a k * y0 ^ 2 - x1 ^ 2 - a k * b k * y2 ^ 2 + b k * x3 ^ 2 = 0 := by
      apply mul_left_cancel₀ a0; linear_combination h
    obtain ⟨⟨y3, rfl⟩, ⟨y1, rfl⟩⟩ := res_b (y := x3) (w := x1) h2
      ⟨-y0 ^ 2 + b k * y2 ^ 2, by linear_combination h'⟩
    have h'' : y0 ^ 2 - a k * y1 ^ 2 - b k * y2 ^ 2 + a k * b k * y3 ^ 2 = 0 := by
      apply mul_left_cancel₀ a0; linear_combination h'
    obtain ⟨r0, r1, r2, r3⟩ := ih _ _ _ _ h''
    rw [pow_succ']
    exact ⟨mul_dvd_mul_left _ r0, mul_dvd_mul_left _ r1, mul_dvd_mul_left _ r2, mul_dvd_mul_left _ r3⟩

lemma aniso (h2 : (2 : k) ≠ 0) {x0 x1 x2 x3 : R k}
    (h : x0 ^ 2 - a k * x1 ^ 2 - b k * x2 ^ 2 + a k * b k * x3 ^ 2 = 0) :
    x0 = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 := by
  have au : ¬ IsUnit (a k) := by rw [a_eq]; exact (P_prime 1).not_isUnit
  have fin : ∀ x : R k, (∀ n, a k ^ n ∣ x) → x = 0 := by
    intro x hx
    by_contra h0
    obtain ⟨n, hn⟩ := FiniteMultiplicity.of_not_isUnit au h0
    exact hn (hx _)
  exact ⟨fin _ fun n => (descent h2 n _ _ _ _ h).1, fin _ fun n => (descent h2 n _ _ _ _ h).2.1,
    fin _ fun n => (descent h2 n _ _ _ _ h).2.2.1, fin _ fun n => (descent h2 n _ _ _ _ h).2.2.2⟩

noncomputable abbrev φ : R k →+* FractionRing (R k) := algebraMap (R k) (FractionRing (R k))

lemma φ2 : φ (2 : R k) = 2 := map_ofNat _ 2
lemma φ16 : φ (16 : R k) = 16 := map_ofNat _ 16

lemma φ_inj : Function.Injective (φ (k := k)) := IsFractionRing.injective _ _

noncomputable def nrd (x : Q k) : FractionRing (R k) :=
  x.re ^ 2 - φ (a k) * x.imI ^ 2 - φ (b k) * x.imJ ^ 2 + φ (a k) * φ (b k) * x.imK ^ 2

lemma quad (x : Q k) : x * x - (2 * x.re) • x + algebraMap (FractionRing (R k)) (Q k) (nrd x) = 0 := by
  ext <;> simp [nrd, QuaternionAlgebra.algebraMap_eq] <;> ring

lemma algMap_mk (r : R k) : algebraMap (R k) (Q k) r = ⟨φ r, 0, 0, 0⟩ := rfl

/-- Trace and norm of an integral element lie in `R`. -/
lemma integral_tn (x : Q k) (hx : IsIntegral (R k) x) :
    (∃ t, φ t = 2 * x.re) ∧ ∃ n, φ n = nrd x := by
  by_cases hs : x.imI = 0 ∧ x.imJ = 0 ∧ x.imK = 0
  · obtain ⟨h1, h2, h3⟩ := hs
    have hxe : x = algebraMap (FractionRing (R k)) (Q k) x.re := by
      ext <;> simp [QuaternionAlgebra.algebraMap_eq, h1, h2, h3]
    have hre : IsIntegral (R k) x.re := by
      rw [hxe] at hx
      exact (isIntegral_algebraMap_iff (algebraMap (FractionRing (R k)) (Q k)).injective).1 hx
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hre
    refine ⟨⟨2 * y, by rw [map_mul, hy]; exact congrArg (· * x.re) φ2⟩, y ^ 2, by rw [map_pow, hy]; simp [nrd, h1, h2, h3]⟩
  · obtain ⟨p, hp, hp0⟩ := hx
    let q : Polynomial (FractionRing (R k)) :=
      Polynomial.X ^ 2 + (Polynomial.C (-(2 * x.re)) * Polynomial.X + Polynomial.C (nrd x))
    have hdeg : (Polynomial.C (-(2 * x.re)) * Polynomial.X + Polynomial.C (nrd x)).degree < 2 :=
      lt_of_le_of_lt Polynomial.degree_linear_le (by norm_num)
    have hq : q.Monic := Polynomial.monic_X_pow_add hdeg
    have hqd : q.degree = 2 := by
      rw [show q = _ from rfl, Polynomial.degree_add_eq_left_of_degree_lt]
      · simp
      · simpa using hdeg
    have hq0 : Polynomial.aeval x q = 0 := by
      have := quad x
      simp only [q, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, map_pow]
      rw [← this, sq, ← Algebra.smul_def, neg_smul]; abel
    have hp1 : Polynomial.aeval x (p.map φ) = 0 := by
      rw [Polynomial.aeval_map_algebraMap]; exact hp0
    have hdvd : q ∣ p.map φ := by
      rw [← Polynomial.modByMonic_eq_zero_iff_dvd hq]
      set r := p.map φ %ₘ q with hr
      have hr0 : Polynomial.aeval x r = 0 := by
        have := congrArg (Polynomial.aeval x) (Polynomial.modByMonic_add_div (p.map φ) q)
        rw [map_add, map_mul, hq0, zero_mul, add_zero, hp1] at this
        exact this
      have hrd : r.degree < 2 := hqd ▸ Polynomial.degree_modByMonic_lt _ hq
      have hrl : r = Polynomial.C (r.coeff 1) * Polynomial.X + Polynomial.C (r.coeff 0) :=
        Polynomial.eq_X_add_C_of_degree_le_one (Order.le_of_lt_succ hrd)
      rw [hrl, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, Polynomial.aeval_C,
        ← Algebra.smul_def] at hr0
      have e1 := congrArg QuaternionAlgebra.imI hr0
      have e2 := congrArg QuaternionAlgebra.imJ hr0
      have e3 := congrArg QuaternionAlgebra.imK hr0
      have e0 := congrArg QuaternionAlgebra.re hr0
      simp [QuaternionAlgebra.algebraMap_eq] at e0 e1 e2 e3
      have c1 : r.coeff 1 = 0 := by by_contra h; exact hs ⟨by tauto, by tauto, by tauto⟩
      have c0 : r.coeff 0 = 0 := by simpa [c1] using e0
      rw [hrl, c1, c0]; simp
    obtain ⟨q', hq'⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd (FractionRing (R k)) hp hdvd
    rw [hq.leadingCoeff, map_one, mul_one] at hq'
    constructor
    · refine ⟨-q'.coeff 1, ?_⟩
      have := congrArg (fun p => Polynomial.coeff p 1) hq'
      simp [q, Polynomial.coeff_X_pow, Polynomial.coeff_C] at this
      rw [map_neg, this]; ring
    · refine ⟨q'.coeff 0, ?_⟩
      have := congrArg (fun p => Polynomial.coeff p 0) hq'
      simpa [q, Polynomial.coeff_X_pow] using this

lemma comb_eq (r0 r1 r2 r3 : R k) :
    r0 • (1 : Q k) + r1 • i k + r2 • j k + r3 • (i k * j k) = ⟨φ r0, φ r1, φ r2, φ r3⟩ := by
  ext <;> simp [i, j, Algebra.smul_def, algMap_mk]

lemma mem_Λ (x : Q k) : x ∈ Λ k ↔ ∃ r0 r1 r2 r3 : R k, x = ⟨φ r0, φ r1, φ r2, φ r3⟩ := by
  constructor
  · intro hx
    refine Algebra.adjoin_induction (p := fun x _ => ∃ r0 r1 r2 r3 : R k, x = ⟨φ r0, φ r1, φ r2, φ r3⟩)
      ?_ ?_ ?_ ?_ hx
    · rintro _ (rfl | rfl)
      · exact ⟨0, 1, 0, 0, by simp [i]⟩
      · exact ⟨0, 0, 1, 0, by simp [j]⟩
    · intro r; exact ⟨r, 0, 0, 0, by rw [algMap_mk]; simp⟩
    · rintro _ _ _ _ ⟨r0, r1, r2, r3, rfl⟩ ⟨s0, s1, s2, s3, rfl⟩
      exact ⟨r0 + s0, r1 + s1, r2 + s2, r3 + s3, by ext <;> simp⟩
    · rintro _ _ _ _ ⟨r0, r1, r2, r3, rfl⟩ ⟨s0, s1, s2, s3, rfl⟩
      refine ⟨r0 * s0 + a k * r1 * s1 + b k * r2 * s2 - a k * b k * r3 * s3,
        r0 * s1 + r1 * s0 - b k * r2 * s3 + b k * r3 * s2,
        r0 * s2 + a k * r1 * s3 + r2 * s0 - a k * r3 * s1,
        r0 * s3 + r1 * s2 - r2 * s1 + r3 * s0, ?_⟩
      ext <;> simp
  · rintro ⟨r0, r1, r2, r3, rfl⟩
    rw [← comb_eq]
    have hi : i k ∈ Λ k := Algebra.subset_adjoin (by simp)
    have hj : j k ∈ Λ k := Algebra.subset_adjoin (by simp)
    exact add_mem (add_mem (add_mem (Subalgebra.smul_mem _ (one_mem _) _) (Subalgebra.smul_mem _ hi _))
      (Subalgebra.smul_mem _ hj _)) (Subalgebra.smul_mem _ (mul_mem hi hj) _)

lemma maximal (h2 : (2 : k) ≠ 0) (hz : z ^ 2 = -1) (Γ : Subalgebra (R k) (Q k)) (hΓ : Λ k ≤ Γ)
    (hint : ∀ x ∈ Γ, IsIntegral (R k) x) : Γ = Λ k := by
  refine le_antisymm (fun x hx => ?_) hΓ
  have hi : i k ∈ Γ := hΓ (Algebra.subset_adjoin (by simp))
  have hj : j k ∈ Γ := hΓ (Algebra.subset_adjoin (by simp))
  have a0 : a k ≠ 0 := by rw [a_eq]; exact (P_prime 1).ne_zero
  have b0 : b k ≠ 0 := by
    rw [b_eq hz]
    exact mul_ne_zero (mul_ne_zero (P_prime _).ne_zero (P_prime _).ne_zero) (P_prime _).ne_zero
  have a0' : φ (a k) ≠ 0 := (map_ne_zero_iff φ φ_inj).2 a0
  have b0' : φ (b k) ≠ 0 := (map_ne_zero_iff φ φ_inj).2 b0
  have half : ∃ h : R k, 2 * h = 1 := by
    refine ⟨C (C (2⁻¹)), ?_⟩
    have : (2 : R k) = C (C 2) := by rw [map_ofNat, map_ofNat]
    rw [this, ← map_mul, ← map_mul, mul_inv_cancel₀ h2]; simp
  obtain ⟨hh, hhe⟩ := half
  have halve : ∀ (y : FractionRing (R k)) (t : R k), φ t = 2 * y → φ (hh * t) = y := by
    intro y t ht
    have := congrArg φ hhe
    rw [map_mul, map_one] at this
    rw [map_mul, ht]
    rw [φ2] at this
    linear_combination y * this
  obtain ⟨⟨t0, h0⟩, n, hn⟩ := integral_tn x (hint x hx)
  obtain ⟨⟨t1, h1⟩, -⟩ := integral_tn _ (hint _ (mul_mem hx hi))
  obtain ⟨⟨t2, h2'⟩, -⟩ := integral_tn _ (hint _ (mul_mem hx hj))
  obtain ⟨⟨t3, h3⟩, -⟩ := integral_tn _ (hint _ (mul_mem hx (mul_mem hi hj)))
  have k0 := halve _ _ h0
  have k1 := halve _ _ h1
  have k2 := halve _ _ h2'
  have k3 := halve _ _ h3
  simp [i, j] at k1 k2 k3
  generalize hh * t0 = s0 at *
  rw [← map_mul] at k1 k2 k3
  generalize hh * t1 = s1 at *
  generalize hh * t2 = s2 at *
  generalize hh * t3 = s3 at *
  have hd : a k * b k ∣ b k * s1 ^ 2 + a k * s2 ^ 2 - s3 ^ 2 := by
    refine ⟨s0 ^ 2 - n, φ_inj ?_⟩
    simp only [map_sub, map_add, map_mul, map_pow, k0, k1, k2, k3, hn, nrd]
    ring
  obtain ⟨⟨y1, rfl⟩, ⟨y2, rfl⟩, ⟨y3, rfl⟩⟩ := core h2 hz hd
  rw [mem_Λ]
  refine ⟨s0, y1, y2, -y3, ?_⟩
  ext
  · exact k0.symm
  · apply mul_left_cancel₀ a0'
    rw [map_mul] at k1; change _ = φ (a k) * φ y1; rw [k1]
  · apply mul_left_cancel₀ b0'
    rw [map_mul] at k2; change _ = φ (b k) * φ y2; rw [k2]
  · apply mul_left_cancel₀ (mul_ne_zero a0' b0')
    rw [map_mul, map_mul] at k3
    change _ = φ (a k) * φ (b k) * φ (-y3)
    rw [map_neg]; linear_combination k3

lemma nrd_ne (h2 : (2 : k) ≠ 0) {x : Q k} (hx : x ≠ 0) : nrd x ≠ 0 := by
  classical
  intro h
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors (R k))
    ({x.re, x.imI, x.imJ, x.imK} : Finset (FractionRing (R k)))
  have d0 : φ (d : R k) ≠ 0 :=
    (map_ne_zero_iff φ φ_inj).2 (nonZeroDivisors.coe_ne_zero d)
  obtain ⟨y0, h0⟩ := hd x.re (by simp)
  obtain ⟨y1, h1⟩ := hd x.imI (by simp)
  obtain ⟨y2, h2'⟩ := hd x.imJ (by simp)
  obtain ⟨y3, h3⟩ := hd x.imK (by simp)
  rw [Algebra.smul_def] at h0 h1 h2' h3
  have := aniso h2 (x0 := y0) (x1 := y1) (x2 := y2) (x3 := y3) (φ_inj (by
    simp only [map_sub, map_add, map_mul, map_pow, map_zero]
    rw [h0, h1, h2', h3]
    unfold nrd at h
    linear_combination (φ (d : R k)) ^ 2 * h))
  obtain ⟨rfl, rfl, rfl, rfl⟩ := this
  rw [map_zero, eq_comm, mul_eq_zero] at h0 h1 h2' h3
  exact hx (QuaternionAlgebra.ext (h0.resolve_left d0) (h1.resolve_left d0) (h2'.resolve_left d0)
    (h3.resolve_left d0))

lemma unit_of (h2 : (2 : k) ≠ 0) {x : Q k} (hx : x ≠ 0) : IsUnit x := by
  have hn := nrd_ne h2 hx
  have e1 : x * star x = algebraMap (FractionRing (R k)) (Q k) (nrd x) := by
    ext <;> simp [nrd, QuaternionAlgebra.algebraMap_eq] <;> ring
  have e2 : star x * x = algebraMap (FractionRing (R k)) (Q k) (nrd x) := by
    ext <;> simp [nrd, QuaternionAlgebra.algebraMap_eq] <;> ring
  refine ⟨⟨x, (nrd x)⁻¹ • star x, ?_, ?_⟩, rfl⟩
  · rw [mul_smul_comm, e1, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hn, map_one]
  · rw [smul_mul_assoc, e2, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hn, map_one]

lemma int_Λ (x : Q k) (hx : x ∈ Λ k) : IsIntegral (R k) x := by
  obtain ⟨r0, r1, r2, r3, rfl⟩ := (mem_Λ x).1 hx
  set n := r0 ^ 2 - a k * r1 ^ 2 - b k * r2 ^ 2 + a k * b k * r3 ^ 2
  refine ⟨Polynomial.X ^ 2 + (Polynomial.C (-(2 * r0)) * Polynomial.X + Polynomial.C n),
    Polynomial.monic_X_pow_add (lt_of_le_of_lt Polynomial.degree_linear_le (by norm_num)), ?_⟩
  rw [← Polynomial.aeval_def]
  have := quad (⟨φ r0, φ r1, φ r2, φ r3⟩ : Q k)
  simp only [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, map_pow]
  rw [← this, sq, ← Algebra.smul_def, sub_eq_add_neg, add_assoc]
  congr 2
  · have e : φ (-(2 * r0)) = -(2 * φ r0) := by rw [map_neg, map_mul, φ2]
    rw [← algebraMap_smul (FractionRing (R k)) (-(2 * r0)), e, neg_smul]
  · rw [algMap_mk]; simp [n, nrd, QuaternionAlgebra.algebraMap_eq]

end P83863

open P83863 OMA.S_mo_83863_c2 PowerSeries Quaternion in
theorem OMA.solution : type_of% @OMA.S_mo_83863_c2.main := by
  intro k _ _ _
  have h2 : (2 : k) ≠ 0 := two_ne_zero
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : k) two_pos
  have hab : a k * b k = v k ^ 4 - u k ^ 4 := by simp only [a, b]; ring
  refine ⟨⟨?_, ?_, ?_, hab⟩, ⟨?_, ?_⟩, fun x hx => unit_of h2 hx, int_Λ, maximal h2 hz⟩
  · rw [algMap_mk]; ext <;> simp [i]
  · rw [algMap_mk]; ext <;> simp [j]
  · ext <;> simp [i, j]
  · intro x
    rw [mem_Λ]
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    constructor
    · rintro ⟨r0, r1, r2, r3, rfl⟩
      refine ⟨![r0, r1, r2, r3], by simpa using (comb_eq r0 r1 r2 r3).symm, ?_⟩
      intro r hr
      replace hr := hr.trans (comb_eq _ _ _ _)
      have e0 := φ_inj (congrArg QuaternionAlgebra.re hr)
      have e1 := φ_inj (congrArg QuaternionAlgebra.imI hr)
      have e2 := φ_inj (congrArg QuaternionAlgebra.imJ hr)
      have e3 := φ_inj (congrArg QuaternionAlgebra.imK hr)
      funext m
      fin_cases m
      · exact e0.symm
      · exact e1.symm
      · exact e2.symm
      · exact e3.symm
    · rintro ⟨r, hr, -⟩
      exact ⟨_, _, _, _, hr.trans (comb_eq _ _ _ _)⟩
  · have hd : (Matrix.of fun m n => trace k ((![1, i k, j k, i k * j k] : Fin 4 → Q k) m *
        (![1, i k, j k, i k * j k] : Fin 4 → Q k) n)) =
        Matrix.diagonal ![2, 2 * φ (a k), 2 * φ (b k), -(2 * (φ (a k) * φ (b k)))] := by
      ext m n
      fin_cases m <;> fin_cases n <;> simp [trace, i, j]
    change Matrix.det (Matrix.of fun m n => trace k ((![1, i k, j k, i k * j k] : Fin 4 → Q k) m *
        (![1, i k, j k, i k * j k] : Fin 4 → Q k) n)) = _
    rw [hd, Matrix.det_diagonal, ← hab]
    simp only [Fin.prod_univ_four, map_mul, map_neg, map_pow, φ16]; simp; ring
