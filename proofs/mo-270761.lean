import OMAStatements.S_mo_270761

/-!
  mo-270761 (47 root pts) — root assembly of the closed reduction tree on main,
  pin 619b6cb3236f62671831c7ca32d450ad45b1f04c.
  Pieces concatenated top-down at top level, in dependency order, each in its own
  section so that no `open` leaks into the next piece:
    mo-270761.R2.lean, mo-270761.R2.H1.R1.lean, mo-270761.R2.H2.R1.lean, mo-270761.R2.H1.R1.H1.lean, mo-270761.R2.H1.R1.H2.lean.renamed, mo-270761.R2.H2.R1.H1.lean, mo-270761.R2.H2.R1.H2.lean.renamed,
  then the root theorem. Edits only: import lines dropped, leaf footers renamed
  to <root_step> names, and 490 later copies of byte-identical declarations dropped
  as whole units (docstring, `... in` prefixes and body together), only where the
  declaration path and the active open/variable scope agree. No proof, statement or
  heartbeat value changed.
-/

-- ===== mo-270761.R2.lean =====
section
-- Reduction mo-270761.R2 of Torus Graph Dynamics
-- Credit: @bug2k4, OpenAI Codex with GPT-6.3 Astra
-- Source: https://mathoverflow.net/questions/270761/torus-graph-dynamics
-- Associated mathematical argument and attribution:
-- https://github.com/bug2k4/lefttosolve-research/tree/a91de469cc95c0725482b2e1d9ef6533c5188444/mo270761

namespace OMA.R_mo_270761_R2

open MeasureTheory ProbabilityTheory Filter Set Topology
open OMA.S_mo_270761

/-- Four-block comparison. For each of the two standardized observables,
subdivision should asymptotically give four independent smaller copies
with coefficient 1/2. This only relates laws of the dynamics to one another. -/
def H1 : Prop :=
  ∀ law : ℕ → Measure ℝ, law = countLaw ∨ law = ratioLaw →
    let ν := fun n =>
      let μ := law n
      let m := ∫ y : ℝ, y ∂μ
      let σ := Real.sqrt (∫ y : ℝ, (y - m)^2 ∂μ)
      μ.map (fun y : ℝ => (y - m) / σ)
    ∀ t : ℝ, Tendsto (fun n => charFun (ν n) t - (charFun (ν (n / 2)) (t / 2))^4)
      atTop (𝓝 0)

/-- Nondegeneracy and moment control. A uniform absolute third moment
on the standardized scale rules out loss of variance in the tails. -/
def H2 : Prop :=
  ∀ law : ℕ → Measure ℝ, law = countLaw ∨ law = ratioLaw →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      let μ := law n
      let m := ∫ y : ℝ, y ∂μ
      let σ := Real.sqrt (∫ y : ℝ, (y - m)^2 ∂μ)
      let ν := μ.map (fun y : ℝ => (y - m) / σ)
      0 < σ ∧ MemLp id 3 ν ∧ (∫ y : ℝ, y ∂ν) = 0 ∧
        (∫ y : ℝ, y^2 ∂ν) = 1 ∧ (∫ y : ℝ, |y|^3 ∂ν) ≤ C

lemma cubic {ν : Measure ℝ} [IsProbabilityMeasure ν] {C : ℝ} (hC : 0 < C)
    (h3 : MemLp id 3 ν) (h0 : (∫ y : ℝ, y ∂ν) = 0)
    (h1 : (∫ y : ℝ, y^2 ∂ν) = 1) (hB : (∫ y : ℝ, |y|^3 ∂ν) ≤ C)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖charFun ν t - (1 - (t : ℂ)^2/2)‖ ≤ C * t^3 := by
  have h3' : MemLp id (↑(3 : ℕ)) ν := by simpa using h3
  have smooth := contDiff_charFun (n := 3) h3'
  have step : ∀ y ∈ Icc (0 : ℝ) 1,
      ‖iteratedDerivWithin 3 (charFun ν) (Icc 0 1) y‖ ≤ C := by
    intro y hy
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      smooth.contDiffAt hy, iteratedDeriv_charFun h3', norm_mul, norm_pow,
      Complex.norm_I, one_pow, one_mul]
    refine (norm_integral_le_integral_norm _).trans ?_
    simpa only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I, mul_one] using hB
  have tp : taylorWithinEval (charFun ν) 2 (Icc 0 1) 0 t = 1 - (t : ℂ)^2/2 := by
    have hu := taylorWithinEval_charFun_two_zero' (P := ν) (X := id)
      aemeasurable_id h0 (by simpa using h1) t
    rw [Measure.map_id] at hu
    rw [← hu, taylor_within_apply, taylor_within_apply]
    apply Finset.sum_congr rfl
    intro k hk
    have hk3 : k ≤ 3 := (Finset.mem_range.mp hk).le
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (smooth.of_le (by exact_mod_cast hk3)).contDiffAt (left_mem_Icc.mpr zero_le_one),
      iteratedDerivWithin_univ]
  rw [← tp]
  refine (taylor_mean_remainder_bound (n := 2) zero_le_one smooth.contDiffOn
    (show t ∈ Icc (0 : ℝ) 1 from ⟨ht, ht1⟩) step).trans ?_
  norm_num [Nat.factorial]
  linarith [show 0 ≤ C * t^3 by positivity]

lemma standard_cubic {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖charFun (gaussianReal 0 1) t - (1 - (t : ℂ)^2/2)‖ ≤ t^3 := by
  let z : ℂ := -((t : ℂ)^2/2)
  have hz : ‖z‖ = t^2/2 := by
    simp [z, norm_pow, abs_of_nonneg ht]
  have h2 : t^2 ≤ 1 := by nlinarith
  have h := Complex.norm_exp_sub_one_sub_id_le (x := z) (by rw [hz]; linarith)
  rw [hz] at h
  have hg : charFun (gaussianReal 0 1) t = Complex.exp z := by
    simp [charFun_gaussianReal, z]
  rw [hg, show Complex.exp z - (1 - (t : ℂ)^2/2) = Complex.exp z - 1 - z by
    unfold z; ring]
  have ht3 : 0 ≤ t^3 := by positivity
  exact h.trans (by nlinarith [mul_nonneg ht3 (sub_nonneg.mpr ht1)])

lemma fourth_lipschitz (a b : ℂ) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖a^4 - b^4‖ ≤ 4 * ‖a - b‖ := by
  have hab : ‖a + b‖ ≤ 2 := (norm_add_le a b).trans (by linarith)
  have hsq : ‖a^2 + b^2‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_pow, norm_pow]
    nlinarith [norm_nonneg a, norm_nonneg b]
  rw [show a^4 - b^4 = (a^2 + b^2) * (a + b) * (a - b) by ring, norm_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul hsq hab (norm_nonneg _) (by norm_num)).trans (by norm_num)) (norm_nonneg _)

lemma standard_four (t : ℝ) :
    charFun (gaussianReal 0 1) t = charFun (gaussianReal 0 1) (t/2)^4 := by
  rw [charFun_gaussianReal, charFun_gaussianReal, ← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

/-- Every halving gains a factor of two on the cubic error. The number
of halvings is fixed before the large-system limit. -/
lemma dyadic (ν : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (ν n)] {K : ℝ}
    (small : ∀ᶠ n in atTop, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ‖charFun (ν n) t - charFun (gaussianReal 0 1) t‖ ≤ K * t^3)
    (split4 : ∀ t : ℝ, Tendsto (fun n => charFun (ν n) t -
      (charFun (ν (n / 2)) (t / 2))^4) atTop (𝓝 0)) (k : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (hk : t ≤ 2^k) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ‖charFun (ν n) t - charFun (gaussianReal 0 1) t‖ ≤
      K * (1/2 : ℝ)^k * t^3 + ε := by
  induction k generalizing t ε with
  | zero =>
    filter_upwards [small] with n hn
    simp only [pow_zero, mul_one]
    exact (hn t ht (by simpa using hk)).trans (le_add_of_nonneg_right hε.le)
  | succ k ih =>
    have half : Tendsto (fun n : ℕ => n / 2) atTop atTop := by
      refine tendsto_atTop.2 fun b => ?_
      filter_upwards [eventually_ge_atTop (2*b)] with n hn
      omega
    rw [pow_succ] at hk
    have ind := ih (t/2) (by linarith) (by linarith) (ε/8) (by positivity)
    have cmp := Metric.tendsto_nhds.mp (split4 t) (ε/2) (by positivity)
    filter_upwards [half.eventually ind, cmp] with n hn hc
    rw [dist_zero_right] at hc
    have lips := fourth_lipschitz _ _ (norm_charFun_le_one (μ := ν (n/2)) (t/2))
      (norm_charFun_le_one (μ := gaussianReal 0 1) (t/2))
    refine (norm_sub_le_norm_sub_add_norm_sub _ ((charFun (ν (n/2)) (t/2))^4) _).trans ?_
    rw [standard_four t, pow_succ (1/2 : ℝ) k]
    linarith

lemma char_limit (ν : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (ν n)] {K : ℝ}
    (small : ∀ᶠ n in atTop, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ‖charFun (ν n) t - charFun (gaussianReal 0 1) t‖ ≤ K * t^3)
    (split4 : ∀ t : ℝ, Tendsto (fun n => charFun (ν n) t -
      (charFun (ν (n / 2)) (t / 2))^4) atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun n => charFun (ν n) t) atTop (𝓝 (charFun (gaussianReal 0 1) t)) := by
  have poslim (u : ℝ) (hu : 0 ≤ u) :
      Tendsto (fun n => charFun (ν n) u) atTop (𝓝 (charFun (gaussianReal 0 1) u)) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have ht : Tendsto (fun k : ℕ => K * (1/2 : ℝ)^k * u^3) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one
        (show (0 : ℝ) ≤ 1/2 by norm_num) (by norm_num)).const_mul K).mul_const (u^3)
    have hh := ht.eventually (gt_mem_nhds (show (0 : ℝ) < ε/2 by positivity))
    have hg := (tendsto_pow_atTop_atTop_of_one_lt
      (show (1 : ℝ) < 2 by norm_num)).eventually (eventually_ge_atTop u)
    obtain ⟨k, hk, hku⟩ := (hh.and hg).exists
    filter_upwards [dyadic ν small split4 k u hu hku (ε/2) (by positivity)] with n hn
    rw [dist_eq_norm]
    change K * (1/2 : ℝ)^k * u^3 < ε/2 at hk
    linarith
  rcases le_total 0 t with ht | ht
  · exact poslim t ht
  · have h := (poslim (-t) (neg_nonneg.mpr ht)).star
    simpa [charFun_neg, Complex.star_def] using h

lemma cdf_limit (ν : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (ν n)]
    (h : ∀ t : ℝ, Tendsto (fun n => charFun (ν n) t)
      atTop (𝓝 (charFun (gaussianReal 0 1) t))) (x : ℝ) :
    Tendsto (fun n => (ν n).real (Iic x)) atTop (𝓝 ((gaussianReal 0 1).real (Iic x))) := by
  let P : ℕ → ProbabilityMeasure ℝ := fun n => ⟨ν n, inferInstance⟩
  let G : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1, inferInstance⟩
  have hw : Tendsto P atTop (𝓝 G) := ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 h
  have hz : (G : Measure ℝ) (frontier (Iic x)) = 0 := by
    rw [frontier_Iic]
    exact gaussianReal_absolutelyContinuous 0 (v := 1) one_ne_zero (measure_singleton x)
  exact (ENNReal.tendsto_toReal (measure_ne_top (G : Measure ℝ) (Iic x))).comp
    (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hw hz)

lemma one_law (h₁ : H1) (h₂ : H2) (law : ℕ → Measure ℝ)
    (hl : law = countLaw ∨ law = ratioLaw) : normalLimit law := by
  have hp (n : ℕ) : IsProbabilityMeasure (law n) := by
    rcases hl with rfl | rfl
    · unfold countLaw
      infer_instance
    · unfold ratioLaw
      infer_instance
  let m := fun n => ∫ y : ℝ, y ∂law n
  let σ := fun n => Real.sqrt (∫ y : ℝ, (y - m n)^2 ∂law n)
  let ν := fun n => (law n).map (fun y : ℝ => (y - m n) / σ n)
  have hν (n : ℕ) : IsProbabilityMeasure (ν n) :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  obtain ⟨C, hC, hm⟩ := h₂ law hl
  change ∀ᶠ n in atTop, 0 < σ n ∧ MemLp id 3 (ν n) ∧ (∫ y : ℝ, y ∂ν n) = 0 ∧
    (∫ y : ℝ, y^2 ∂ν n) = 1 ∧ (∫ y : ℝ, |y|^3 ∂ν n) ≤ C at hm
  have small : ∀ᶠ n in atTop, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ‖charFun (ν n) t - charFun (gaussianReal 0 1) t‖ ≤ (C+1) * t^3 := by
    filter_upwards [hm] with n hn
    obtain ⟨_, h3, h0, h1, hb⟩ := hn
    intro t ht ht1
    refine (norm_sub_le_norm_sub_add_norm_sub _ (1 - (t : ℂ)^2/2) _).trans ?_
    rw [norm_sub_rev (1 - (t : ℂ)^2/2)]
    linarith [cubic hC h3 h0 h1 hb ht ht1, standard_cubic ht ht1]
  intro x
  refine (cdf_limit ν (char_limit ν small (h₁ law hl)) x).congr' ?_
  filter_upwards [hm] with n hn
  change (ν n).real (Iic x) = (law n).real (Iic (m n + σ n * x))
  unfold ν Measure.real
  rw [Measure.map_apply (by fun_prop) measurableSet_Iic]
  have pre : (fun y : ℝ => (y - m n) / σ n) ⁻¹' Iic x = Iic (m n + σ n * x) := by
    ext y
    simp only [mem_preimage, mem_Iic, div_le_iff₀ hn.1]
    constructor <;> intro hy <;> linarith
  rw [pre]

theorem main : H1 → H2 → type_of% @OMA.S_mo_270761.main := by
  intro h₁ h₂
  exact ⟨one_law h₁ h₂ countLaw (Or.inl rfl), one_law h₁ h₂ ratioLaw (Or.inr rfl)⟩

end OMA.R_mo_270761_R2
end

-- ===== mo-270761.R2.H1.R1.lean =====
section
-- Reduction mo-270761.R2.H1.R1 of step mo-270761.R2.H1
-- Credit: @Qwert-ly, @bug2k4
-- Source: https://mathoverflow.net/questions/270761/torus-graph-dynamics

/-!
# Engineering Split of `mo-270761.R2.H1`: Exponential Locality vs Four-Block Coupling

Splits the complete proof of `OMA.R_mo_270761_R2.H1` cleanly across the 512 KiB file cap:
- `H1`: Exponential finite-box locality of the discrete Bernoulli-clock majority dynamics on the
  `(n + 3) x (n + 3)` torus (comparing the full torus run to a `(2L + 1) x (2L + 1)` box with
  fixed `false` exterior).
- `H2`: Assuming exponential finite-box locality, both `countLaw` and `ratioLaw` satisfy the
  four-block characteristic-function comparison.
-/

namespace OMA.R_mo_270761_R2_H1_R1

open MeasureTheory ProbabilityTheory Filter Topology BigOperators
open OMA.S_mo_270761

def H1 : Prop :=
  ∃ C c p₀ T₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < p₀ ∧ p₀ ≤ 1 ∧ 0 < T₀ ∧
    ∀ (n L : ℕ), 4 * L + 4 ≤ n + 3 → ∀ (v : Site n) {p : ℝ}, 0 < p → p ≤ p₀ →
      ∀ (K : ℕ), T₀ ≤ (K : ℝ) * p →
        let m := n + 3
        let emb (u : Fin (2 * L + 1) × Fin (2 * L + 1)) : Site n :=
          (⟨(v.1.1 + u.1.1 + m - L % m) % m, Nat.mod_lt _ (by omega)⟩,
           ⟨(v.2.1 + u.2.1 + m - L % m) % m, Nat.mod_lt _ (by omega)⟩)
        let bv (st : Fin (2 * L + 1) × Fin (2 * L + 1) → Bool)
            (u : Fin (2 * L + 1) × Fin (2 * L + 1)) : Bool :=
          decide (3 ≤ (st u).toNat +
            (if h : u.1.1 + 1 < 2 * L + 1 then st (⟨u.1.1 + 1, h⟩, u.2) else false).toNat +
            (if h : 0 < u.1.1 then st (⟨u.1.1 - 1, by omega⟩, u.2) else false).toNat +
            (if h : u.2.1 + 1 < 2 * L + 1 then st (u.1, ⟨u.2.1 + 1, h⟩) else false).toNat +
            (if h : 0 < u.2.1 then st (u.1, ⟨u.2.1 - 1, by omega⟩) else false).toNat)
        ∑ s : State n, ∑ ω : Fin K → Site n → Bool,
          (Fintype.card (State n) : ℝ)⁻¹ * (∏ t : Fin K, ∏ w : Site n, if ω t w then p else 1 - p) *
            (if (List.ofFn ω).foldl (fun st r w => if r w then vote st w else st w) s v ≠
                (List.ofFn (fun t u => ω t (emb u))).foldl
                  (fun st r u => if r u then bv st u else st u)
                  (fun u => s (emb u)) (⟨L, by omega⟩, ⟨L, by omega⟩)
             then 1 else 0) ≤ C * Real.exp (-c * (L : ℝ))

def H2 : Prop :=
  (∃ C c p₀ T₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < p₀ ∧ p₀ ≤ 1 ∧ 0 < T₀ ∧
    ∀ (n L : ℕ), 4 * L + 4 ≤ n + 3 → ∀ (v : Site n) {p : ℝ}, 0 < p → p ≤ p₀ →
      ∀ (K : ℕ), T₀ ≤ (K : ℝ) * p →
        let m := n + 3
        let emb (u : Fin (2 * L + 1) × Fin (2 * L + 1)) : Site n :=
          (⟨(v.1.1 + u.1.1 + m - L % m) % m, Nat.mod_lt _ (by omega)⟩,
           ⟨(v.2.1 + u.2.1 + m - L % m) % m, Nat.mod_lt _ (by omega)⟩)
        let bv (st : Fin (2 * L + 1) × Fin (2 * L + 1) → Bool)
            (u : Fin (2 * L + 1) × Fin (2 * L + 1)) : Bool :=
          decide (3 ≤ (st u).toNat +
            (if h : u.1.1 + 1 < 2 * L + 1 then st (⟨u.1.1 + 1, h⟩, u.2) else false).toNat +
            (if h : 0 < u.1.1 then st (⟨u.1.1 - 1, by omega⟩, u.2) else false).toNat +
            (if h : u.2.1 + 1 < 2 * L + 1 then st (u.1, ⟨u.2.1 + 1, h⟩) else false).toNat +
            (if h : 0 < u.2.1 then st (u.1, ⟨u.2.1 - 1, by omega⟩) else false).toNat)
        ∑ s : State n, ∑ ω : Fin K → Site n → Bool,
          (Fintype.card (State n) : ℝ)⁻¹ * (∏ t : Fin K, ∏ w : Site n, if ω t w then p else 1 - p) *
            (if (List.ofFn ω).foldl (fun st r w => if r w then vote st w else st w) s v ≠
                (List.ofFn (fun t u => ω t (emb u))).foldl
                  (fun st r u => if r u then bv st u else st u)
                  (fun u => s (emb u)) (⟨L, by omega⟩, ⟨L, by omega⟩)
             then 1 else 0) ≤ C * Real.exp (-c * (L : ℝ))) →
  ∀ law : ℕ → Measure ℝ, law = countLaw ∨ law = ratioLaw →
    let ν := fun n =>
      let μ := law n
      let m := ∫ y : ℝ, y ∂μ
      let σ := Real.sqrt (∫ y : ℝ, (y - m)^2 ∂μ)
      μ.map (fun y : ℝ => (y - m) / σ)
    ∀ t : ℝ, Tendsto (fun n => charFun (ν n) t - (charFun (ν (n / 2)) (t / 2))^4)
      atTop (𝓝 0)

theorem main : H1 → H2 → OMA.R_mo_270761_R2.H1 :=
  fun h1 h2 => h2 h1

end OMA.R_mo_270761_R2_H1_R1
end

-- ===== mo-270761.R2.H2.R1.lean =====
section
-- Reduction mo-270761.R2.H2.R1 of step mo-270761.R2.H2
-- Credit: @Qwert-ly, @bug2k4
-- Source: https://mathoverflow.net/questions/270761/torus-graph-dynamics

/-!
# Engineering Split of `mo-270761.R2.H2`: Exponential Locality vs Moment Control & Nondegeneracy

Splits the complete proof of `OMA.R_mo_270761_R2.H2` cleanly across the 512 KiB file cap:
- `H1`: Exponential finite-box locality of the discrete Bernoulli-clock majority dynamics on the
  `(n + 3) x (n + 3)` torus (comparing the full torus run to a `(2L + 1) x (2L + 1)` box with
  fixed `false` exterior).
- `H2`: Assuming exponential finite-box locality, both `countLaw` and `ratioLaw` have positive
  standard deviation and uniformly bounded standardized third absolute moments.
-/

namespace OMA.R_mo_270761_R2_H2_R1

open MeasureTheory ProbabilityTheory Filter Topology BigOperators
open OMA.S_mo_270761

def H1 : Prop :=
  ∃ C c p₀ T₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < p₀ ∧ p₀ ≤ 1 ∧ 0 < T₀ ∧
    ∀ (n L : ℕ), 4 * L + 4 ≤ n + 3 → ∀ (v : Site n) {p : ℝ}, 0 < p → p ≤ p₀ →
      ∀ (K : ℕ), T₀ ≤ (K : ℝ) * p →
        let m := n + 3
        let emb (u : Fin (2 * L + 1) × Fin (2 * L + 1)) : Site n :=
          (⟨(v.1.1 + u.1.1 + m - L % m) % m, Nat.mod_lt _ (by omega)⟩,
           ⟨(v.2.1 + u.2.1 + m - L % m) % m, Nat.mod_lt _ (by omega)⟩)
        let bv (st : Fin (2 * L + 1) × Fin (2 * L + 1) → Bool)
            (u : Fin (2 * L + 1) × Fin (2 * L + 1)) : Bool :=
          decide (3 ≤ (st u).toNat +
            (if h : u.1.1 + 1 < 2 * L + 1 then st (⟨u.1.1 + 1, h⟩, u.2) else false).toNat +
            (if h : 0 < u.1.1 then st (⟨u.1.1 - 1, by omega⟩, u.2) else false).toNat +
            (if h : u.2.1 + 1 < 2 * L + 1 then st (u.1, ⟨u.2.1 + 1, h⟩) else false).toNat +
            (if h : 0 < u.2.1 then st (u.1, ⟨u.2.1 - 1, by omega⟩) else false).toNat)
        ∑ s : State n, ∑ ω : Fin K → Site n → Bool,
          (Fintype.card (State n) : ℝ)⁻¹ * (∏ t : Fin K, ∏ w : Site n, if ω t w then p else 1 - p) *
            (if (List.ofFn ω).foldl (fun st r w => if r w then vote st w else st w) s v ≠
                (List.ofFn (fun t u => ω t (emb u))).foldl
                  (fun st r u => if r u then bv st u else st u)
                  (fun u => s (emb u)) (⟨L, by omega⟩, ⟨L, by omega⟩)
             then 1 else 0) ≤ C * Real.exp (-c * (L : ℝ))

def H2 : Prop :=
  (∃ C c p₀ T₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < p₀ ∧ p₀ ≤ 1 ∧ 0 < T₀ ∧
    ∀ (n L : ℕ), 4 * L + 4 ≤ n + 3 → ∀ (v : Site n) {p : ℝ}, 0 < p → p ≤ p₀ →
      ∀ (K : ℕ), T₀ ≤ (K : ℝ) * p →
        let m := n + 3
        let emb (u : Fin (2 * L + 1) × Fin (2 * L + 1)) : Site n :=
          (⟨(v.1.1 + u.1.1 + m - L % m) % m, Nat.mod_lt _ (by omega)⟩,
           ⟨(v.2.1 + u.2.1 + m - L % m) % m, Nat.mod_lt _ (by omega)⟩)
        let bv (st : Fin (2 * L + 1) × Fin (2 * L + 1) → Bool)
            (u : Fin (2 * L + 1) × Fin (2 * L + 1)) : Bool :=
          decide (3 ≤ (st u).toNat +
            (if h : u.1.1 + 1 < 2 * L + 1 then st (⟨u.1.1 + 1, h⟩, u.2) else false).toNat +
            (if h : 0 < u.1.1 then st (⟨u.1.1 - 1, by omega⟩, u.2) else false).toNat +
            (if h : u.2.1 + 1 < 2 * L + 1 then st (u.1, ⟨u.2.1 + 1, h⟩) else false).toNat +
            (if h : 0 < u.2.1 then st (u.1, ⟨u.2.1 - 1, by omega⟩) else false).toNat)
        ∑ s : State n, ∑ ω : Fin K → Site n → Bool,
          (Fintype.card (State n) : ℝ)⁻¹ * (∏ t : Fin K, ∏ w : Site n, if ω t w then p else 1 - p) *
            (if (List.ofFn ω).foldl (fun st r w => if r w then vote st w else st w) s v ≠
                (List.ofFn (fun t u => ω t (emb u))).foldl
                  (fun st r u => if r u then bv st u else st u)
                  (fun u => s (emb u)) (⟨L, by omega⟩, ⟨L, by omega⟩)
             then 1 else 0) ≤ C * Real.exp (-c * (L : ℝ))) →
  ∀ law : ℕ → Measure ℝ, law = countLaw ∨ law = ratioLaw →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      let μ := law n
      let m := ∫ y : ℝ, y ∂μ
      let σ := Real.sqrt (∫ y : ℝ, (y - m)^2 ∂μ)
      let ν := μ.map (fun y : ℝ => (y - m) / σ)
      0 < σ ∧ MemLp id 3 ν ∧ (∫ y : ℝ, y ∂ν) = 0 ∧
        (∫ y : ℝ, y^2 ∂ν) = 1 ∧ (∫ y : ℝ, |y|^3 ∂ν) ≤ C

theorem main : H1 → H2 → OMA.R_mo_270761_R2.H2 :=
  fun h1 h2 => h2 h1

end OMA.R_mo_270761_R2_H2_R1
end

-- ===== mo-270761.R2.H1.R1.H1.lean =====
section
-- Credit: @Qwert-ly

-- Proof of mo-270761.R2.H1.R1.H1 (Exponential Finite-Box Locality)
-- Credit: @Qwert-ly, @bug2k4
-- Source: https://mathoverflow.net/questions/270761/torus-graph-dynamics

/-!
# Module 1: Unified 4-neighbor majority dynamics, monotonicity, and energy termination

Part of the Lean formalization of `mo-270761` (Torus Graph Dynamics), following the
unconditional proof architecture by @bug2k4 (`github.com/bug2k4/lefttosolve-research/mo270761`).
-/

namespace MO270761

open OMA.S_mo_270761

/-- Majority of 5 booleans (equivalent to `SquareLock.vote` and `OMA.S_mo_270761.vote`). -/
def maj5 (old a b c d : Bool) : Bool :=
  decide (3 ≤ old.toNat + a.toNat + b.toNat + c.toNat + d.toNat)

lemma maj5_eq_ite (old a b c d : Bool) :
    maj5 old a b c d =
      let k := [a, b, c, d].count true
      if k = 2 then old else decide (2 < k) := by
  cases old <;> cases a <;> cases b <;> cases c <;> cases d <;> rfl

lemma maj5_mono {o₁ o₂ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : Bool}
    (ho : o₁ ≤ o₂) (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hc : c₁ ≤ c₂) (hd : d₁ ≤ d₂) :
    maj5 o₁ a₁ b₁ c₁ d₁ ≤ maj5 o₂ a₂ b₂ c₂ d₂ := by
  revert ho ha hb hc hd
  cases o₁ <;> cases o₂ <;> cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;>
    cases c₁ <;> cases c₂ <;> cases d₁ <;> cases d₂ <;> decide

lemma maj5_not (old a b c d : Bool) :
    maj5 (!old) (!a) (!b) (!c) (!d) = !maj5 old a b c d := by
  cases old <;> cases a <;> cases b <;> cases c <;> cases d <;> rfl

lemma maj5_permanent (u a b : Bool) : maj5 u u u a b = u := by
  cases u <;> cases a <;> cases b <;> rfl

lemma maj5_perm12 (u a b c d : Bool) : maj5 u a b c d = maj5 u b a c d := by
  cases u <;> cases a <;> cases b <;> cases c <;> cases d <;> rfl

lemma maj5_perm23 (u a b c d : Bool) : maj5 u a b c d = maj5 u a c b d := by
  cases u <;> cases a <;> cases b <;> cases c <;> cases d <;> rfl

lemma maj5_perm34 (u a b c d : Bool) : maj5 u a b c d = maj5 u a b d c := by
  cases u <;> cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- Abstract 4-regular graph with optional exterior boundary slots (`none` reads exterior color).
Each internal edge is symmetric via `symm`. -/
structure GridGraph (V : Type) where
  nbr : V → Fin 4 → Option V
  /-- Involution on directions: opposite of 0 is 1, opposite of 2 is 3. -/
  symm : ∀ (v u : V) (dir : Fin 4),
    nbr v dir = some u ↔ nbr u (match dir with | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2) = some v

/-- Opposite direction on `Fin 4` (0↔1, 2↔3). -/
def oppDir : Fin 4 → Fin 4
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | 3 => 2

@[simp] lemma oppDir_oppDir (d : Fin 4) : oppDir (oppDir d) = d := by
  fin_cases d <;> rfl

/-- Read a neighbor value in `s`, falling back to exterior color `ext` when `none`. -/
def readNbr {V : Type} (G : GridGraph V) (ext : Bool) (s : V → Bool) (v : V) (d : Fin 4) : Bool :=
  match G.nbr v d with
  | some u => s u
  | none => ext

/-- Majority vote at site `v` on `G` with fixed exterior color `ext`. -/
def voteG {V : Type} (G : GridGraph V) (ext : Bool) (s : V → Bool) (v : V) : Bool :=
  maj5 (s v) (readNbr G ext s v 0) (readNbr G ext s v 1)
    (readNbr G ext s v 2) (readNbr G ext s v 3)

lemma voteG_mono {V : Type} (G : GridGraph V) {e₁ e₂ : Bool} (he : e₁ ≤ e₂)
    {s₁ s₂ : V → Bool} (hs : ∀ v, s₁ v ≤ s₂ v) (v : V) :
    voteG G e₁ s₁ v ≤ voteG G e₂ s₂ v := by
  unfold voteG
  have hr : ∀ d, readNbr G e₁ s₁ v d ≤ readNbr G e₂ s₂ v d := fun d => by
    unfold readNbr
    cases G.nbr v d with
    | none => exact he
    | some u => exact hs u
  exact maj5_mono (hs v) (hr 0) (hr 1) (hr 2) (hr 3)

lemma voteG_not {V : Type} (G : GridGraph V) (ext : Bool) (s : V → Bool) (v : V) :
    voteG G (!ext) (fun u => !s u) v = !voteG G ext s v := by
  unfold voteG
  have hr : ∀ d, readNbr G (!ext) (fun u => !s u) v d = !readNbr G ext s v d := fun d => by
    unfold readNbr
    cases G.nbr v d <;> rfl
  simp only [hr]
  exact maj5_not _ _ _ _ _

/-- Parallel update step given a ring indicator `r : V → Bool`.
When at most one site rings, this coincides with single-site update;
for arbitrary `r`, it remains monotone in `(ext, s)`. -/
def stepClocks {V : Type} (G : GridGraph V) (ext : Bool)
    (s : V → Bool) (r : V → Bool) : V → Bool :=
  fun v => if r v then voteG G ext s v else s v

lemma stepClocks_mono {V : Type} (G : GridGraph V) {e₁ e₂ : Bool} (he : e₁ ≤ e₂)
    {s₁ s₂ : V → Bool} (hs : ∀ v, s₁ v ≤ s₂ v) (r : V → Bool) (v : V) :
    stepClocks G e₁ s₁ r v ≤ stepClocks G e₂ s₂ r v := by
  unfold stepClocks
  split_ifs
  · exact voteG_mono G he hs v
  · exact hs v

lemma stepClocks_not {V : Type} (G : GridGraph V) (ext : Bool)
    (s : V → Bool) (r : V → Bool) (v : V) :
    stepClocks G (!ext) (fun u => !s u) r v = !stepClocks G ext s r v := by
  unfold stepClocks
  split_ifs
  · exact voteG_not G ext s v
  · rfl

/-- Execute a finite list of ring masks `rs : List (V → Bool)`. -/
def execList {V : Type} (G : GridGraph V) (ext : Bool)
    (s : V → Bool) : List (V → Bool) → (V → Bool)
  | [] => s
  | r :: rs => execList G ext (stepClocks G ext s r) rs

lemma execList_mono {V : Type} (G : GridGraph V) {e₁ e₂ : Bool} (he : e₁ ≤ e₂)
    {s₁ s₂ : V → Bool} (hs : ∀ v, s₁ v ≤ s₂ v) (rs : List (V → Bool)) (v : V) :
    execList G e₁ s₁ rs v ≤ execList G e₂ s₂ rs v := by
  induction rs generalizing s₁ s₂ with
  | nil => exact hs v
  | cons r rs ih => exact ih (stepClocks_mono G he hs r)

lemma execList_not {V : Type} (G : GridGraph V) (ext : Bool)
    (s : V → Bool) (rs : List (V → Bool)) (v : V) :
    execList G (!ext) (fun u => !s u) rs v = !execList G ext s rs v := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih =>
    simp only [execList]
    have hfun : stepClocks G (!ext) (fun u => !s u) r = fun u => !stepClocks G ext s r u :=
      funext (stepClocks_not G ext s r)
    rw [hfun]
    exact ih _

/-- Sandwich lemma: if `φ : V → W` embeds a subgraph `G` into `H` preserving all internal
neighbors (`G.nbr v d = some u → H.nbr (φ v) d = some (φ u)`), and `rsH` restricts to `rsG`
on `φ`, then any execution on `H` is sandwiched between `ext = false` and `ext = true` on `G`. -/
lemma stepClocks_sandwich {V W : Type} (G : GridGraph V) (H : GridGraph W)
    (φ : V → W) (hφ : ∀ v u d, G.nbr v d = some u → H.nbr (φ v) d = some (φ u))
    (extH : Bool) (sL sH sU : _)
    (hL : ∀ v, sL v ≤ sH (φ v)) (hU : ∀ v, sH (φ v) ≤ sU v)
    (rG : V → Bool) (rH : W → Bool) (hr : ∀ v, rH (φ v) = rG v) (v : V) :
    stepClocks G false sL rG v ≤ stepClocks H extH sH rH (φ v) ∧
    stepClocks H extH sH rH (φ v) ≤ stepClocks G true sU rG v := by
  unfold stepClocks
  rw [hr v]
  split_ifs
  · unfold voteG
    have hnrL : ∀ d, readNbr G false sL v d ≤ readNbr H extH sH (φ v) d := fun d => by
      unfold readNbr
      cases hgd : G.nbr v d with
      | none => exact Bool.false_le _
      | some u => rw [hφ v u d hgd]; exact hL u
    have hnrU : ∀ d, readNbr H extH sH (φ v) d ≤ readNbr G true sU v d := fun d => by
      unfold readNbr
      cases hgd : G.nbr v d with
      | none => exact Bool.le_true _
      | some u => rw [hφ v u d hgd]; exact hU u
    exact ⟨maj5_mono (hL v) (hnrL 0) (hnrL 1) (hnrL 2) (hnrL 3),
           maj5_mono (hU v) (hnrU 0) (hnrU 1) (hnrU 2) (hnrU 3)⟩
  · exact ⟨hL v, hU v⟩

lemma execList_sandwich {V W : Type} (G : GridGraph V) (H : GridGraph W)
    (φ : V → W) (hφ : ∀ v u d, G.nbr v d = some u → H.nbr (φ v) d = some (φ u))
    (extH : Bool) (sL sU : V → Bool) (sH : W → Bool)
    (hL : ∀ v, sL v ≤ sH (φ v)) (hU : ∀ v, sH (φ v) ≤ sU v)
    (rs : List ((V → Bool) × (W → Bool)))
    (hr : ∀ p ∈ rs, ∀ v, p.2 (φ v) = p.1 v) (v : V) :
    execList G false sL (rs.map Prod.fst) v ≤
      execList H extH sH (rs.map Prod.snd) (φ v) ∧
    execList H extH sH (rs.map Prod.snd) (φ v) ≤
      execList G true sU (rs.map Prod.fst) v := by
  induction rs generalizing sL sU sH with
  | nil => exact ⟨hL v, hU v⟩
  | cons p ps ih =>
    simp only [List.map_cons, execList]
    have hstep := fun u => stepClocks_sandwich G H φ hφ extH sL sH sU hL hU p.1 p.2
      (hr p (List.mem_cons_self ..)) u
    exact ih _ _ _ (fun u => (hstep u).1) (fun u => (hstep u).2)
      (fun q hq => hr q (List.mem_cons_of_mem _ hq))

/-- Torus graph of side `n + 3` matching `OMA.S_mo_270761.Site n`. -/
def torusGraph (n : ℕ) : GridGraph (Site n) where
  nbr := fun (i, j) d => match d with
    | 0 => some (i + 1, j)
    | 1 => some (i - 1, j)
    | 2 => some (i, j + 1)
    | 3 => some (i, j - 1)
  symm := by
    intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ d
    fin_cases d <;> simp only [Option.some.injEq, Prod.mk.injEq] <;> constructor <;>
      rintro ⟨h1, h2⟩ <;> subst h1 <;> subst h2 <;> simp

lemma voteG_torusGraph (n : ℕ) (ext : Bool) (s : State n) (v : Site n) :
    voteG (torusGraph n) ext s v = OMA.S_mo_270761.vote s v := by
  rcases v with ⟨i, j⟩
  unfold voteG OMA.S_mo_270761.vote
  rw [maj5_eq_ite]
  rfl

/-- Box graph of side `m` (`Fin m × Fin m`) with open boundary (`none` outside). -/
def boxGraph (m : ℕ) : GridGraph (Fin m × Fin m) where
  nbr := fun (i, j) d => match d with
    | 0 => if h : i.val + 1 < m then some (⟨i.val + 1, h⟩, j) else none
    | 1 => if h : 0 < i.val then some (⟨i.val - 1, by omega⟩, j) else none
    | 2 => if h : j.val + 1 < m then some (i, ⟨j.val + 1, h⟩) else none
    | 3 => if h : 0 < j.val then some (i, ⟨j.val - 1, by omega⟩) else none
  symm := by
    intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ d
    fin_cases d <;> dsimp only
    · constructor
      · intro h; split_ifs at h with h1
        · cases h; simp [show 0 < i₁.val + 1 by omega]
      · intro h; split_ifs at h with h1
        · cases h; simp only [show i₂.val - 1 + 1 < m by omega, ↓reduceDIte, Option.some.injEq,
            Prod.mk.injEq, and_true]; exact Fin.ext (by dsimp; omega)
    · constructor
      · intro h; split_ifs at h with h1
        · cases h; simp only [show i₁.val - 1 + 1 < m by omega, ↓reduceDIte, Option.some.injEq,
            Prod.mk.injEq, and_true]; exact Fin.ext (by dsimp; omega)
      · intro h; split_ifs at h with h1
        · cases h; simp [show 0 < i₂.val + 1 by omega]
    · constructor
      · intro h; split_ifs at h with h1
        · cases h; simp [show 0 < j₁.val + 1 by omega]
      · intro h; split_ifs at h with h1
        · cases h; simp only [show j₂.val - 1 + 1 < m by omega, ↓reduceDIte, Option.some.injEq,
            Prod.mk.injEq, true_and]; exact Fin.ext (by dsimp; omega)
    · constructor
      · intro h; split_ifs at h with h1
        · cases h; simp only [show j₁.val - 1 + 1 < m by omega, ↓reduceDIte, Option.some.injEq,
            Prod.mk.injEq, true_and]; exact Fin.ext (by dsimp; omega)
      · intro h; split_ifs at h with h1
        · cases h; simp [show 0 < j₂.val + 1 by omega]


end MO270761


/-!
# Module 2: Finite Bernoulli-clock product probability space, chronological path bound,
exact finite-sum integral formulas for `countLaw`/`ratioLaw`, and TV bridge to `OMA.S_mo_270761.run`.
-/

namespace MO270761

open MeasureTheory ProbabilityTheory Filter BigOperators
open OMA.S_mo_270761

/-! ## 1. Finite product Bernoulli weights -/

/-- Product Bernoulli(`p`) weight on a single-tick ring mask `r : V → Bool`. -/
def bernWeight {V : Type} [Fintype V] (p : ℝ) (r : V → Bool) : ℝ :=
  ∏ v : V, if r v then p else 1 - p

lemma bernWeight_nonneg {V : Type} [Fintype V] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (r : V → Bool) : 0 ≤ bernWeight p r := by
  apply Finset.prod_nonneg
  intro v _
  split_ifs <;> linarith

lemma sum_bernWeight_eq_one {V : Type} [Fintype V] [DecidableEq V] (p : ℝ) :
    ∑ r : V → Bool, bernWeight p r = 1 := by
  unfold bernWeight
  rw [← Fintype.prod_sum (fun (_ : V) (b : Bool) => if b then p else 1 - p)]
  simp

/-- Marginalizing `bernWeight` over sites outside a subset `A : Finset V`. -/
lemma sum_bernWeight_filter_eqOn {V : Type} [Fintype V] [DecidableEq V]
    (p : ℝ) (A : Finset V) (r₀ : V → Bool) :
    ∑ r ∈ Finset.univ.filter (fun r : V → Bool => ∀ v ∈ A, r v = r₀ v), bernWeight p r =
      ∏ v ∈ A, if r₀ v then p else 1 - p := by
  let e : (V → Bool) ≃ ({v // v ∈ A} → Bool) × ({v // v ∉ A} → Bool) :=
    Equiv.piEquivPiSubtypeProd (fun v => v ∈ A) (fun _ => Bool)
  rw [Finset.sum_filter]
  have hsplit : ∀ r : V → Bool,
      bernWeight p r =
        (∏ v : {v // v ∈ A}, if r v.1 then p else 1 - p) *
        (∏ v : {v // v ∉ A}, if r v.1 then p else 1 - p) := by
    intro r
    unfold bernWeight
    convert (Fintype.prod_subtype_mul_prod_subtype (fun v => v ∈ A)
      (fun v => if r v then p else 1 - p)).symm
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have hterm : ∀ (f : {v // v ∈ A} → Bool) (g : {v // v ∉ A} → Bool),
      (if ∀ v ∈ A, e.symm (f, g) v = r₀ v then bernWeight p (e.symm (f, g)) else 0) =
      (if f = fun v => r₀ v.1 then ∏ v : {v // v ∈ A}, if f v then p else 1 - p else 0) *
      (∏ v : {v // v ∉ A}, if g v then p else 1 - p) := by
    intro f g
    have hcond : (∀ v ∈ A, e.symm (f, g) v = r₀ v) ↔ f = fun v => r₀ v.1 := by
      constructor
      · intro h; ext ⟨v, hv⟩; simpa [e, hv] using h v hv
      · intro h v hv; subst h; simp [e, hv]
    rw [hsplit (e.symm (f, g))]
    have hA : (∏ v : {v // v ∈ A}, if e.symm (f, g) v.1 then p else 1 - p) =
        ∏ v : {v // v ∈ A}, if f v then p else 1 - p := by
      apply Finset.prod_congr rfl; intro ⟨v, hv⟩ _; simp [e, hv]
    have hAc : (∏ v : {v // v ∉ A}, if e.symm (f, g) v.1 then p else 1 - p) =
        ∏ v : {v // v ∉ A}, if g v then p else 1 - p := by
      apply Finset.prod_congr rfl; intro ⟨v, hv⟩ _; simp [e, hv]
    rw [hA, hAc]
    by_cases hf : f = fun v => r₀ v.1
    · rw [if_pos (hcond.mpr hf), if_pos hf]
    · rw [if_neg (fun hc => hf (hcond.mp hc)), if_neg hf, zero_mul]
  simp_rw [hterm, ← Finset.mul_sum]
  have hgsum : ∑ g : {v // v ∉ A} → Bool, ∏ v : {v // v ∉ A}, (if g v then p else 1 - p) = 1 := by
    simpa [bernWeight] using sum_bernWeight_eq_one (V := {v // v ∉ A}) p
  simp_rw [hgsum, mul_one]
  rw [Finset.sum_ite_eq' Finset.univ (fun v : {v // v ∈ A} => r₀ v.1)]
  simp only [Finset.mem_univ, ↓reduceIte]
  exact Finset.prod_coe_sort A (fun v => if r₀ v then p else 1 - p)

lemma sum_bernWeight_site_true {V : Type} [Fintype V] [DecidableEq V] (p : ℝ) (v : V) :
    ∑ r ∈ Finset.univ.filter (fun r : V → Bool => r v = true), bernWeight p r = p := by
  simpa using sum_bernWeight_filter_eqOn p {v} (fun _ => true)

lemma sum_bernWeight_pair_true {V : Type} [Fintype V] [DecidableEq V] (p : ℝ) {u v : V}
    (huv : u ≠ v) :
    ∑ r ∈ Finset.univ.filter (fun r : V → Bool => r u = true ∧ r v = true), bernWeight p r =
      p ^ 2 := by
  have h := sum_bernWeight_filter_eqOn p {u, v} (fun _ => true)
  have hfilt :
      Finset.univ.filter (fun r : V → Bool => ∀ w ∈ ({u, v} : Finset V), r w = true) =
      Finset.univ.filter (fun r : V → Bool => r u = true ∧ r v = true) := by
    ext r; simp
  rw [hfilt] at h
  rw [h, Finset.prod_pair huv]
  simp [sq]

lemma sum_bernWeight_none_in {V : Type} [Fintype V] [DecidableEq V] (p : ℝ) (A : Finset V) :
    ∑ r ∈ Finset.univ.filter (fun r : V → Bool => ∀ v ∈ A, r v = false), bernWeight p r =
      (1 - p) ^ A.card := by
  simpa using sum_bernWeight_filter_eqOn p A (fun _ => false)

lemma sum_bernWeight_only_one_in {V : Type} [Fintype V] [DecidableEq V] (p : ℝ)
    (A : Finset V) {v : V} (hv : v ∈ A) :
    ∑ r ∈ Finset.univ.filter (fun r : V → Bool => ∀ u ∈ A, r u = decide (u = v)),
      bernWeight p r = p * (1 - p) ^ (A.card - 1) := by
  have h := sum_bernWeight_filter_eqOn p A (fun u => decide (u = v))
  rw [h, ← Finset.mul_prod_erase A _ hv]
  simp only [decide_true, ↓reduceIte]
  congr 1
  have hrest : ∏ u ∈ A.erase v, (if decide (u = v) then p else 1 - p) =
      ∏ _u ∈ A.erase v, (1 - p) := by
    apply Finset.prod_congr rfl
    intro u hu
    simp [(Finset.mem_erase.mp hu).1]
  rw [hrest, Finset.prod_const, Finset.card_erase_of_mem hv]

lemma sum_biUnion_le {α β : Type*} [DecidableEq β] (s : Finset α) (t : α → Finset β)
    (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hun := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have hint : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg (fun b _ => hf b)
    linarith

lemma sum_bernWeight_multi_le {V : Type} [Fintype V] [DecidableEq V]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (A : Finset V) :
    ∑ r ∈ Finset.univ.filter (fun r : V → Bool => 2 ≤ (A.filter (fun v => r v = true)).card),
      bernWeight p r ≤ (A.card : ℝ) ^ 2 * p ^ 2 := by
  let S := Finset.univ.filter (fun r : V → Bool => 2 ≤ (A.filter (fun v => r v = true)).card)
  let pairs := A.offDiag
  have hsub : S ⊆ pairs.biUnion (fun uv =>
      Finset.univ.filter (fun r : V → Bool => r uv.1 = true ∧ r uv.2 = true)) := by
    intro r hr
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (A.filter (fun v => r v = true)).card)
    simp only [Finset.mem_filter] at hu hv
    exact Finset.mem_biUnion.mpr ⟨(u, v), Finset.mem_offDiag.mpr ⟨hu.1, hv.1, huv⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ r, hu.2, hv.2⟩⟩
  calc
    ∑ r ∈ S, bernWeight p r
        ≤ ∑ r ∈ pairs.biUnion (fun uv =>
            Finset.univ.filter (fun r : V → Bool => r uv.1 = true ∧ r uv.2 = true)),
            bernWeight p r :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun r _ _ => bernWeight_nonneg hp0 hp1 r)
    _ ≤ ∑ uv ∈ pairs, ∑ r ∈ Finset.univ.filter (fun r : V → Bool => r uv.1 = true ∧ r uv.2 = true),
            bernWeight p r :=
          sum_biUnion_le pairs _ _ (bernWeight_nonneg hp0 hp1)
    _ = ∑ _uv ∈ pairs, p ^ 2 := by
          apply Finset.sum_congr rfl
          intro uv huv
          exact sum_bernWeight_pair_true p (Finset.mem_offDiag.mp huv).2.2
    _ = (pairs.card : ℝ) * p ^ 2 := by simp
    _ ≤ (A.card : ℝ) ^ 2 * p ^ 2 := by
          have hcard : pairs.card ≤ A.card ^ 2 := by
            have hoff : pairs ⊆ A ×ˢ A := fun x hx =>
              Finset.mem_product.mpr ⟨(Finset.mem_offDiag.mp hx).1, (Finset.mem_offDiag.mp hx).2.1⟩
            calc pairs.card ≤ (A ×ˢ A).card := Finset.card_le_card hoff
              _ = A.card * A.card := Finset.card_product A A
              _ = A.card ^ 2 := (sq A.card).symm
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg p)

/-! ## 2. Multi-tick clock product weight `clockWeight` -/

def clockWeight {V : Type} [Fintype V] (p : ℝ) (K : ℕ) (ω : Fin K → V → Bool) : ℝ :=
  ∏ t : Fin K, bernWeight p (ω t)

lemma clockWeight_nonneg {V : Type} [Fintype V] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (K : ℕ) (ω : Fin K → V → Bool) : 0 ≤ clockWeight p K ω :=
  Finset.prod_nonneg (fun t _ => bernWeight_nonneg hp0 hp1 (ω t))

lemma sum_clockWeight_eq_one {V : Type} [Fintype V] [DecidableEq V] (p : ℝ) (K : ℕ) :
    ∑ ω : Fin K → V → Bool, clockWeight p K ω = 1 := by
  unfold clockWeight
  rw [← Fintype.prod_sum (fun (_ : Fin K) (r : V → Bool) => bernWeight p r)]
  simp [sum_bernWeight_eq_one]

lemma sum_clockWeight_succ {V : Type} [Fintype V] [DecidableEq V] (p : ℝ) (K : ℕ)
    (f : (Fin (K + 1) → V → Bool) → ℝ) :
    ∑ ω : Fin (K + 1) → V → Bool, clockWeight p (K + 1) ω * f ω =
    ∑ r : V → Bool, bernWeight p r *
      ∑ ω' : Fin K → V → Bool, clockWeight p K ω' * f (Fin.cons r ω') := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (K + 1) => V → Bool))]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω' _
  change clockWeight p (K + 1) (Fin.cons r ω') * f (Fin.cons r ω') =
    bernWeight p r * (clockWeight p K ω' * f (Fin.cons r ω'))
  simp only [clockWeight, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ring

lemma sum_clockWeight_distinct_ticks {V : Type} [Fintype V] [DecidableEq V]
    (p : ℝ) (K : ℕ) (S : Finset (Fin K)) (u : Fin K → V) :
    ∑ ω ∈ Finset.univ.filter (fun ω : Fin K → V → Bool => ∀ t ∈ S, ω t (u t) = true),
      clockWeight p K ω = p ^ S.card := by
  let P (t : Fin K) (r : V → Bool) : ℝ :=
    if t ∈ S then (if r (u t) = true then bernWeight p r else 0) else bernWeight p r
  have h1 :
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin K → V → Bool => ∀ t ∈ S, ω t (u t) = true),
        clockWeight p K ω =
      ∑ ω : Fin K → V → Bool, ∏ t : Fin K, P t (ω t) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro ω _
    by_cases h : ∀ t ∈ S, ω t (u t) = true
    · rw [if_pos h]
      unfold clockWeight
      apply Finset.prod_congr rfl
      intro t _
      dsimp only [P]
      split_ifs with ht htu
      · rfl
      · exact absurd (h t ht) htu
      · rfl
    · rw [if_neg h]
      push Not at h
      obtain ⟨t, htS, htu⟩ := h
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ t)
      simp [P, htS, htu]
  rw [h1, ← Fintype.prod_sum P]
  have hfactor : ∀ t : Fin K, ∑ r : V → Bool, P t r = if t ∈ S then p else 1 := by
    intro t
    dsimp only [P]
    split_ifs with ht
    · rw [← Finset.sum_filter]
      exact sum_bernWeight_site_true p (u t)
    · exact sum_bernWeight_eq_one p
  simp_rw [hfactor]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  congr 1
  simp

lemma sum_clockWeight_no_ring_site {V : Type} [Fintype V] [DecidableEq V]
    (p : ℝ) (K : ℕ) (S : Finset (Fin K)) (v : V) :
    ∑ ω ∈ Finset.univ.filter (fun ω : Fin K → V → Bool => ∀ t ∈ S, ω t v = false),
      clockWeight p K ω = (1 - p) ^ S.card := by
  let P (t : Fin K) (r : V → Bool) : ℝ :=
    if t ∈ S then (if r v = false then bernWeight p r else 0) else bernWeight p r
  have h1 :
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin K → V → Bool => ∀ t ∈ S, ω t v = false),
        clockWeight p K ω =
      ∑ ω : Fin K → V → Bool, ∏ t : Fin K, P t (ω t) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro ω _
    by_cases h : ∀ t ∈ S, ω t v = false
    · rw [if_pos h]
      unfold clockWeight
      apply Finset.prod_congr rfl
      intro t _
      dsimp only [P]
      split_ifs with ht htv
      · rfl
      · exact absurd (h t ht) htv
      · rfl
    · rw [if_neg h]
      push Not at h
      obtain ⟨t, htS, htv⟩ := h
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ t)
      simp [P, htS, htv]
  rw [h1, ← Fintype.prod_sum P]
  have hfactor : ∀ t : Fin K, ∑ r : V → Bool, P t r = if t ∈ S then 1 - p else 1 := by
    intro t
    dsimp only [P]
    split_ifs with ht
    · rw [← Finset.sum_filter]
      simpa using sum_bernWeight_none_in p {v}
    · exact sum_bernWeight_eq_one p
  simp_rw [hfactor]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  congr 1
  simp

/-! ## 3. Chronological path bound (zero Poisson machinery!) -/

/-- Follow a sequence of directions `dirs : Fin D → Fin 4` starting from `v₀` in `G`.
Returns `none` if the walk ever exits the graph. -/
def walkVertex {V : Type} (G : GridGraph V) (v₀ : V) : List (Fin 4) → Option V
  | [] => some v₀
  | d :: ds => (walkVertex G v₀ ds).bind (fun u => G.nbr u d)

/-- `HasChronoPath G K D ω v₀` holds if there exist a `D`-element set of ticks `S ⊆ Fin K`
and a walk of `D` axial steps from `v₀` such that the `i`-th vertex along the walk
rings at the `i`-th tick of `S` (ordered in increasing time). -/
def HasChronoPath {V : Type} (G : GridGraph V) (K D : ℕ) (ω : Fin K → V → Bool) (v₀ : V) : Prop :=
  ∃ (S : Finset (Fin K)) (hS : S.card = D) (dirs : Fin D → Fin 4),
    ∀ i : Fin D, ∃ u : V,
      walkVertex G v₀ ((List.ofFn dirs).take i.val) = some u ∧
      ω (S.orderEmbOfFin hS i) u = true

open scoped Classical in
lemma prob_chrono_path_le {V : Type} [Fintype V] [DecidableEq V]
    (G : GridGraph V) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (K D : ℕ) (v₀ : V) :
    ∑ ω ∈ Finset.univ.filter (fun ω : Fin K → V → Bool => HasChronoPath G K D ω v₀),
      clockWeight p K ω ≤ (4 : ℝ) ^ D * (Nat.choose K D : ℝ) * p ^ D := by
  let E := Finset.univ.filter (fun ω : Fin K → V → Bool => HasChronoPath G K D ω v₀)
  let sets := (Finset.univ : Finset (Fin K)).powersetCard D
  let idx := sets ×ˢ (Finset.univ : Finset (Fin D → Fin 4))
  let cell (sd : Finset (Fin K) × (Fin D → Fin 4)) : Finset (Fin K → V → Bool) :=
    if hS : sd.1.card = D then
      Finset.univ.filter (fun ω =>
        ∀ i : Fin D, ∃ u : V,
          walkVertex G v₀ ((List.ofFn sd.2).take i.val) = some u ∧
          ω (sd.1.orderEmbOfFin hS i) u = true)
    else ∅
  have hsub : E ⊆ idx.biUnion cell := by
    intro ω hω
    have hω' : HasChronoPath G K D ω v₀ := (Finset.mem_filter.mp hω).2
    obtain ⟨S, hS, dirs, h⟩ := hω'
    refine Finset.mem_biUnion.mpr ⟨(S, dirs), ?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS⟩,
        Finset.mem_univ dirs⟩
    · simp only [cell, hS, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
      exact h
  have hcell_le : ∀ sd ∈ idx, ∑ ω ∈ cell sd, clockWeight p K ω ≤ p ^ D := by
    intro ⟨S, dirs⟩ hsd
    have hS : S.card = D := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hsd).1).2
    simp only [cell, hS, ↓reduceDIte]
    by_cases hall : ∀ i : Fin D, (walkVertex G v₀ ((List.ofFn dirs).take i.val)).isSome
    · let uFun : Fin K → V := fun t =>
        if ht : t ∈ S then
          (walkVertex G v₀ ((List.ofFn dirs).take ((S.orderIsoOfFin hS).symm ⟨t, ht⟩).val)).get
            (hall _)
        else v₀
      have hsub_u :
          Finset.univ.filter (fun ω : Fin K → V → Bool =>
            ∀ i : Fin D, ∃ u : V,
              walkVertex G v₀ ((List.ofFn dirs).take i.val) = some u ∧
              ω (S.orderEmbOfFin hS i) u = true) ⊆
          Finset.univ.filter (fun ω : Fin K → V → Bool => ∀ t ∈ S, ω t (uFun t) = true) := by
        intro ω hω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
        intro t ht
        let i : Fin D := (S.orderIsoOfFin hS).symm ⟨t, ht⟩
        obtain ⟨u, hu, hring⟩ := hω i
        have ht_eq : S.orderEmbOfFin hS i = t := by
          change ((S.orderIsoOfFin hS) ((S.orderIsoOfFin hS).symm ⟨t, ht⟩) : Fin K) = t
          simp
        have hu_eq : uFun t = u := by
          simp only [uFun, ht, ↓reduceDIte]
          change (walkVertex G v₀ ((List.ofFn dirs).take i.val)).get _ = u
          simp [hu]
        rw [hu_eq, ← ht_eq]
        exact hring
      calc
        _ ≤ ∑ ω ∈ Finset.univ.filter (fun ω : Fin K → V → Bool => ∀ t ∈ S, ω t (uFun t) = true),
              clockWeight p K ω :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_u
              (fun ω _ _ => clockWeight_nonneg hp0 hp1 K ω)
        _ = p ^ S.card := sum_clockWeight_distinct_ticks p K S uFun
        _ = p ^ D := by rw [hS]
    · push Not at hall
      obtain ⟨i, hi⟩ := hall
      have hemp :
          Finset.univ.filter (fun ω : Fin K → V → Bool =>
            ∀ j : Fin D, ∃ u : V,
              walkVertex G v₀ ((List.ofFn dirs).take j.val) = some u ∧
              ω (S.orderEmbOfFin hS j) u = true) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro ω _ h
        obtain ⟨u, hu, _⟩ := h i
        simp [hu] at hi
      rw [hemp, Finset.sum_empty]
      exact pow_nonneg hp0 D
  calc
    ∑ ω ∈ E, clockWeight p K ω
        ≤ ∑ ω ∈ idx.biUnion cell, clockWeight p K ω :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ω _ _ => clockWeight_nonneg hp0 hp1 K ω)
    _ ≤ ∑ sd ∈ idx, ∑ ω ∈ cell sd, clockWeight p K ω :=
          sum_biUnion_le idx cell _ (clockWeight_nonneg hp0 hp1 K)
    _ ≤ ∑ _sd ∈ idx, p ^ D := Finset.sum_le_sum hcell_le
    _ = (idx.card : ℝ) * p ^ D := by simp
    _ = (4 : ℝ) ^ D * (Nat.choose K D : ℝ) * p ^ D := by
          have hcard : idx.card = Nat.choose K D * 4 ^ D := by
            simp [idx, sets, Finset.card_product, Finset.card_powersetCard, Fintype.card_fin]
          rw [hcard]
          push_cast
          ring

open scoped Classical in
lemma chrono_path_factorial_bound {V : Type} [Fintype V] [DecidableEq V]
    (G : GridGraph V) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (K D : ℕ) (v₀ : V) :
    ∑ ω ∈ Finset.univ.filter (fun ω : Fin K → V → Bool => HasChronoPath G K D ω v₀),
      clockWeight p K ω ≤ (4 * (K : ℝ) * p) ^ D / (Nat.factorial D : ℝ) := by
  refine (prob_chrono_path_le G hp0 hp1 K D v₀).trans ?_
  have hch : (Nat.choose K D : ℝ) * (Nat.factorial D : ℝ) ≤ (K : ℝ) ^ D := by
    have hnat : Nat.choose K D * Nat.factorial D ≤ K ^ D := by
      rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow K D
    exact_mod_cast hnat
  have hfac : (0 : ℝ) < (Nat.factorial D : ℝ) := by exact_mod_cast Nat.factorial_pos D
  rw [le_div_iff₀ hfac]
  calc
    (4 : ℝ) ^ D * (Nat.choose K D : ℝ) * p ^ D * (Nat.factorial D : ℝ)
        = (4 : ℝ) ^ D * p ^ D * ((Nat.choose K D : ℝ) * (Nat.factorial D : ℝ)) := by ring
    _ ≤ (4 : ℝ) ^ D * p ^ D * (K : ℝ) ^ D :=
        mul_le_mul_of_nonneg_left hch (by positivity)
    _ = (4 * (K : ℝ) * p) ^ D := by ring

/-! ## 4. Exact TV bridge from `execFin` to `OMA.S_mo_270761.run` -/

/-- Execute `K` ticks `ω : Fin K → V → Bool` starting from state `s`. -/
def execFin {V : Type} (G : GridGraph V) (ext : Bool)
    (s : V → Bool) {K : ℕ} (ω : Fin K → V → Bool) : V → Bool :=
  execList G ext s (List.ofFn ω)


end MO270761


/-!
# Shared Locality Interface for `mo-270761` (`R2.H1` & `R2.H2`)

Defines the finite-box local approximation `localFinal`, periodic Chebyshev distance
`torusDist`, product weight `torusWeight`, and the exact exponential locality contract
`LocalApproxSpec` proved by `Locality.lean` and consumed by both `Coupling.lean`/`RatioLaw.lean`
(`R2.H1`) and `MomentsH2.lean` (`R2.H2`).
-/

namespace MO270761

open OMA.S_mo_270761

/-- Product probability weight on `(initial state, K-tick Bernoulli clocks)` on the torus `Site n`. -/
noncomputable def torusWeight (n : ℕ) (p : ℝ) (K : ℕ) (_s : State n)
    (ω : Fin K → Site n → Bool) : ℝ :=
  (Fintype.card (State n) : ℝ)⁻¹ * clockWeight p K ω

lemma torusWeight_nonneg (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (K : ℕ) (s : State n) (ω : Fin K → Site n → Bool) :
    0 ≤ torusWeight n p K s ω := by
  unfold torusWeight
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (clockWeight_nonneg hp0 hp1 K ω)

lemma sum_torusWeight_eq_one (n : ℕ) (p : ℝ) (K : ℕ) :
    ∑ s : State n, ∑ ω : Fin K → Site n → Bool, torusWeight n p K s ω = 1 := by
  have h1 : ∀ s : State n,
      ∑ ω : Fin K → Site n → Bool, torusWeight n p K s ω =
      (Fintype.card (State n) : ℝ)⁻¹ := by
    intro s
    unfold torusWeight
    rw [← Finset.mul_sum, sum_clockWeight_eq_one, mul_one]
  rw [Finset.sum_congr rfl (fun s _ => h1 s), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hpos : (Fintype.card (State n) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact mul_inv_cancel₀ hpos

/-- Periodic distance between two coordinates on `Fin m`. -/
def finDist {m : ℕ} (a b : Fin m) : ℕ :=
  min ((a.val + m - b.val) % m) ((b.val + m - a.val) % m)

lemma finDist_symm {m : ℕ} (a b : Fin m) : finDist a b = finDist b a := by
  unfold finDist; exact min_comm _ _

lemma finDist_self {m : ℕ} (a : Fin m) : finDist a a = 0 := by
  unfold finDist
  simp

/-- Periodic Chebyshev (`L∞`) distance on `Site n = Fin (n + 3) × Fin (n + 3)`. -/
def torusDist (n : ℕ) (u v : Site n) : ℕ :=
  max (finDist u.1 v.1) (finDist u.2 v.2)

lemma torusDist_symm (n : ℕ) (u v : Site n) : torusDist n u v = torusDist n v u := by
  unfold torusDist; rw [finDist_symm u.1 v.1, finDist_symm u.2 v.2]

lemma torusDist_self (n : ℕ) (u : Site n) : torusDist n u u = 0 := by
  unfold torusDist; simp [finDist_self]

/-- Embed the `(2*L + 1) × (2*L + 1)` square `Fin (2*L + 1) × Fin (2*L + 1)` into `Site n`,
centered at `v : Site n` so that `(L, L)` maps to `v`. -/
def embedBox (n L : ℕ) (v : Site n) (u : Fin (2 * L + 1) × Fin (2 * L + 1)) : Site n :=
  let m := n + 3
  let dx : Fin m := ⟨(v.1.val + u.1.val + m - (L % m)) % m, Nat.mod_lt _ (by omega)⟩
  let dy : Fin m := ⟨(v.2.val + u.2.val + m - (L % m)) % m, Nat.mod_lt _ (by omega)⟩
  (dx, dy)

/-- Center coordinate `(L, L)` of the `(2*L + 1) × (2*L + 1)` box. -/
def boxCenter (L : ℕ) : Fin (2 * L + 1) × Fin (2 * L + 1) :=
  (⟨L, by omega⟩, ⟨L, by omega⟩)

lemma embedBox_center (n L : ℕ) (v : Site n) :
    embedBox n L v (boxCenter L) = v := by
  unfold embedBox boxCenter
  ext <;> dsimp only
  · have hdm := Nat.div_add_mod L (n + 3)
    have h1 : v.1.val + L + (n + 3) - L % (n + 3) = v.1.val + (n + 3) * (L / (n + 3) + 1) := by
      rw [Nat.mul_add, mul_one]; omega
    rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt v.1.isLt]
  · have hdm := Nat.div_add_mod L (n + 3)
    have h1 : v.2.val + L + (n + 3) - L % (n + 3) = v.2.val + (n + 3) * (L / (n + 3) + 1) := by
      rw [Nat.mul_add, mul_one]; omega
    rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt v.2.isLt]

/-- Local approximation of the terminal bit at `v : Site n`: restrict `(s, ω)` to the
`(2*L + 1) × (2*L + 1)` square centered at `v`, run `boxGraph (2*L + 1)` with fixed `false`
exterior, and read the center site `(L, L)`. -/
def localFinal (n L K : ℕ) (v : Site n) (s : State n)
    (ω : Fin K → Site n → Bool) : Bool :=
  execFin (boxGraph (2 * L + 1)) false
    (fun u => s (embedBox n L v u))
    (fun t u => ω t (embedBox n L v u))
    (boxCenter L)

/-- **Master Exponential Locality Contract**:
There exist universal constants `C, c, p₀, T₀ > 0` (with `p₀ ≤ 1`) such that for every
torus size `n`, every radius `L` with `4 * L + 4 ≤ n + 3`, every site `v : Site n`,
every `0 < p ≤ p₀`, and every `K : ℕ` with `T₀ ≤ K * p`, the torus terminal bit at `v`
agrees with `localFinal n L K v` except with probability at most `C * exp (-c * L)`. -/
structure LocalApproxSpec where
  C : ℝ
  c : ℝ
  p₀ : ℝ
  T₀ : ℝ
  hC : 0 < C
  hc : 0 < c
  hp₀ : 0 < p₀
  hp₀_le : p₀ ≤ 1
  hT₀ : 0 < T₀
  approx : ∀ (n L : ℕ), 4 * L + 4 ≤ n + 3 → ∀ (v : Site n) {p : ℝ},
    0 < p → p ≤ p₀ → ∀ (K : ℕ), T₀ ≤ (K : ℝ) * p →
      ∑ s : State n, ∑ ω : Fin K → Site n → Bool,
        torusWeight n p K s ω *
          (if execFin (torusGraph n) false s ω v ≠ localFinal n L K v s ω then 1 else 0)
        ≤ C * Real.exp (-c * (L : ℝ))

end MO270761


/-!
Covariance for an adaptive search for frozen squares. Each disjoint 2 × 2
block is a uniform letter with sixteen possible values. Letter zero denotes
the all-favored block, with either color chosen as the favored one.
Prepared for bug2k4 using OpenAI Codex with GPT-6.3 Astra.
-/

namespace BlockSearch

abbrev Letter := Fin 16
abbrev Input (ι : Type) := ι → Letter

variable {ι : Type} [DecidableEq ι] [Fintype ι]

/-- Exchange an independent uniform letter with one coordinate. -/
def swapAt (i : ι) : Equiv.Perm (Input ι × Letter) where
  toFun p := (Function.update p.1 i p.2, p.1 i)
  invFun p := (Function.update p.1 i p.2, p.1 i)
  left_inv := by
    rintro ⟨x, a⟩
    simp
  right_inv := by
    rintro ⟨x, a⟩
    simp

/-- Finite product summation with one coordinate resampled. -/
theorem resample (i : ι) (g : Input ι → Letter → ℝ) :
    (∑ x : Input ι, ∑ a : Letter, g (Function.update x i a) (x i)) =
    ∑ x : Input ι, ∑ a : Letter, g x a := by
  have h := Equiv.sum_comp (swapAt i) (fun p => g p.1 p.2)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  exact h

def weight (a : Letter) : ℝ := if a = 0 then 15 else -1

/-- The factor h must not look at coordinate i. Multiplying by the
centered score for i has the same expectation as forcing i to zero and
taking the change in f, with the original factor h held fixed. -/
theorem coordinate_identity (i : ι) (f h : Input ι → ℝ)
    (blind : ∀ (x : Input ι) (a : Letter), h (Function.update x i a) = h x) :
    (∑ x : Input ι, h x * f x * weight (x i)) =
    ∑ x : Input ι, h x * (f (Function.update x i 0) - f x) := by
  have step := resample i (fun x _ => if x i = 0 then h x * f x else 0)
  simp only [blind, Function.update_self, Finset.sum_ite_eq', Finset.mem_univ, if_true] at step
  have eq : (∑ x : Input ι, if x i = 0 then (16 : ℝ) * (h x * f x) else 0) =
      ∑ x : Input ι, h x * f (Function.update x i 0) := by
    rw [step]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x i = 0 <;> simp [hx]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← eq, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  unfold weight
  split <;> ring

theorem centered (i : ι) (h : Input ι → ℝ)
    (blind : ∀ (x : Input ι) (a : Letter), h (Function.update x i a) = h x) :
    (∑ x : Input ι, h x * weight (x i)) = 0 := by
  simpa using coordinate_identity i (fun _ => 1) h blind

theorem variance (i : ι) (h : Input ι → ℝ)
    (blind : ∀ (x : Input ι) (a : Letter), h (Function.update x i a) = h x) :
    (∑ x : Input ι, h x * weight (x i) ^ 2) = 15 * ∑ x, h x := by
  have local_eq (x : Input ι) :
      h x * weight (x i)^2 = 15 * h x + 14 * (h x * weight (x i)) := by
    unfold weight
    split <;> ring
  simp_rw [local_eq]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, centered i h blind]
  ring

/-- A deterministic algorithm reading distinct blocks, with at most M queries.
The next address depends only on the values at addresses previously read.
A missing address is a blank time slot, allowing early stopping. -/
structure Search (ι : Type) (M : ℕ) where
  ask : Fin M → Input ι → Option ι
  fresh : ∀ {s t : Fin M} {x : Input ι} {i : ι}, s < t →
    ask s x = some i → ask t x = some i → False
  causal : ∀ (t : Fin M) (x y : Input ι),
    (∀ s : Fin M, s < t → ∀ i, ask s x = some i → y i = x i) →
    ask t y = ask t x

namespace Search

variable {M : ℕ} (q : Search ι M)

def hit (t : Fin M) (i : ι) (x : Input ι) : ℝ :=
  if q.ask t x = some i then 1 else 0

def inc (t : Fin M) (x : Input ι) : ℝ :=
  ∑ i : ι, q.hit t i x * weight (x i)

def score (x : Input ι) : ℝ := ∑ t, q.inc t x

omit [Fintype ι] in
/-- All addresses through the query of i are insensitive to the letter at i. -/
theorem stable {t : Fin M} {x : Input ι} {i : ι}
    (ht : q.ask t x = some i) (a : Letter) {s : Fin M} (hs : s ≤ t) :
    q.ask s (Function.update x i a) = q.ask s x := by
  apply q.causal
  intro u hu j hj
  have hn : j ≠ i := by
    rintro rfl
    exact q.fresh (lt_of_lt_of_le hu hs) hj ht
  exact Function.update_of_ne hn _ _

omit [Fintype ι] in
theorem hit_blind (t : Fin M) (i : ι) (x : Input ι) (a : Letter) :
    q.hit t i (Function.update x i a) = q.hit t i x := by
  by_cases ht : q.ask t x = some i
  · simp [hit, q.stable ht a le_rfl]
  · have hn : q.ask t (Function.update x i a) ≠ some i := by
      intro h
      have hh := q.stable h (x i) le_rfl
      apply ht
      simpa using hh.trans h
    simp [hit, hn, ht]

theorem past_blind {s t : Fin M} (hst : s < t) (i : ι) (x : Input ι) (a : Letter) :
    q.hit t i (Function.update x i a) * q.inc s (Function.update x i a) =
      q.hit t i x * q.inc s x := by
  rw [q.hit_blind]
  by_cases ht : q.ask t x = some i
  · congr 1
    unfold inc
    apply Finset.sum_congr rfl
    intro j _
    unfold hit
    rw [q.stable ht a hst.le]
    by_cases hj : q.ask s x = some j
    · have hne : j ≠ i := by
        rintro rfl
        exact q.fresh hst hj ht
      rw [Function.update_of_ne hne]
    · simp [hj]
  · simp [hit, ht]

/-- Earlier scores are orthogonal to the next centered score. -/
theorem orthogonal_lt {s t : Fin M} (hst : s < t) :
    (∑ x : Input ι, q.inc s x * q.inc t x) = 0 := by
  calc
    _ = ∑ x : Input ι, ∑ i : ι, (q.hit t i x * q.inc s x) * weight (x i) := by
      apply Finset.sum_congr rfl
      intro x _
      unfold inc
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro i _
      exact centered i (fun x => q.hit t i x * q.inc s x) (q.past_blind hst i)

theorem orthogonal {s t : Fin M} (hst : s ≠ t) :
    (∑ x : Input ι, q.inc s x * q.inc t x) = 0 := by
  rcases lt_or_gt_of_ne hst with h | h
  · exact q.orthogonal_lt h
  · simp_rw [mul_comm (q.inc s _)]
    exact q.orthogonal_lt h

lemma hit_bound (t : Fin M) (x : Input ι) : (∑ i, q.hit t i x) ≤ 1 := by
  cases h : q.ask t x with
  | none => simp [hit, h]
  | some i => simp [hit, h]

lemma inc_sq (t : Fin M) (x : Input ι) :
    (q.inc t x)^2 = ∑ i, q.hit t i x * weight (x i)^2 := by
  cases h : q.ask t x with
  | none => simp [inc, hit, h]
  | some i => simp [inc, hit, h, ite_mul]

theorem one_slot (t : Fin M) :
    (∑ x : Input ι, (q.inc t x)^2) ≤ 15 * (Fintype.card (Input ι) : ℝ) := by
  simp_rw [q.inc_sq]
  rw [Finset.sum_comm]
  calc
    _ = ∑ i, (15 : ℝ) * ∑ x, q.hit t i x := by
      apply Finset.sum_congr rfl
      intro i _
      exact variance i (q.hit t i) (q.hit_blind t i)
    _ ≤ _ := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun x _ => q.hit_bound t x)

/-- A finite-sum version of the stopped score second-moment bound. -/
theorem score_bound :
    (∑ x : Input ι, q.score x ^ 2) ≤ 15 * M * (Fintype.card (Input ι) : ℝ) := by
  calc
    _ = ∑ s : Fin M, ∑ t : Fin M, ∑ x : Input ι, q.inc s x * q.inc t x := by
      simp_rw [score, sq, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.sum_comm]
    _ = ∑ s : Fin M, ∑ x : Input ι, (q.inc s x)^2 := by
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.sum_eq_single s]
      · simp_rw [sq]
      · intro t _ h
        exact q.orthogonal (Ne.symm h)
      · simp
    _ ≤ ∑ _s : Fin M, 15 * (Fintype.card (Input ι) : ℝ) :=
      Finset.sum_le_sum (fun s _ => q.one_slot s)
    _ = _ := by simp; ring


def increase (f : Input ι → Bool) : Prop :=
  ∀ (x : Input ι) (i : ι), f x = true → f (Function.update x i 0) = true

def event (f : Input ι → Bool) (x : Input ι) : ℝ := if f x then 1 else 0

def raises (f : Input ι → Bool) (t : Fin M) (x : Input ι) : Bool :=
  match q.ask t x with
  | none => false
  | some i => !f x && f (Function.update x i 0)

/-- Each query address occurs at most once, so counting pivotal slots
counts the distinct queried blocks whose promotion would force f. -/
def pivots (f : Input ι → Bool) (x : Input ι) : Finset (Fin M) :=
  Finset.univ.filter fun t => q.raises f t x = true

variable {f : Input ι → Bool}

lemma pivot_eq (hf : increase f) (t : Fin M) (x : Input ι) :
    (if q.raises f t x then (1 : ℝ) else 0) =
    ∑ i, q.hit t i x * (event f (Function.update x i 0) - event f x) := by
  cases h : q.ask t x with
  | none => simp [raises, hit, h]
  | some i =>
    rw [Finset.sum_eq_single i]
    · cases hx : f x with
      | true => simp [raises, hit, h, hx, event, hf x i hx]
      | false => simp [raises, hit, h, hx, event]
    · intro j _ hj
      simp [hit, h, Ne.symm hj]
    · simp

lemma slot_covariance (hf : increase f) (t : Fin M) :
    (∑ x : Input ι, if q.raises f t x then (1 : ℝ) else 0) =
    ∑ x : Input ι, event f x * q.inc t x := by
  simp_rw [q.pivot_eq hf]
  rw [Finset.sum_comm]
  calc
    _ = ∑ i, ∑ x : Input ι, q.hit t i x * event f x * weight (x i) := by
      apply Finset.sum_congr rfl
      intro i _
      exact (coordinate_identity i (event f) (q.hit t i) (q.hit_blind t i)).symm
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      unfold inc
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring

theorem pivot_covariance (hf : increase f) :
    (∑ x : Input ι, ((q.pivots f x).card : ℝ)) =
    ∑ x : Input ι, event f x * q.score x := by
  unfold pivots score
  simp_rw [← Finset.sum_boole, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun x t => event f x * q.inc t x)]
  exact Finset.sum_congr rfl (fun t _ => q.slot_covariance hf t)

/-- The square of the expected number of queried upward pivotals is
at most 15 M under the uniform product law. Here 15 = (1-p)/p for p=1/16.
No assumption that the algorithm determines f is needed. -/
theorem pivotal_bound (hf : increase f) :
    (∑ x : Input ι, ((q.pivots f x).card : ℝ)) ^ 2 ≤
      15 * M * (Fintype.card (Input ι) : ℝ)^2 := by
  rw [q.pivot_covariance hf]
  have he : (∑ x : Input ι, event f x ^ 2) ≤ (Fintype.card (Input ι) : ℝ) := by
    have hu (x : Input ι) : event f x ^ 2 ≤ 1 := by
      unfold event
      split <;> norm_num
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun x _ => hu x)
  refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (event f) q.score).trans ?_
  refine (mul_le_mul he q.score_bound (by positivity) (by positivity)).trans_eq ?_
  ring


/-- The expected score vanishes also for an adaptive algorithm. -/
theorem score_zero : (∑ x : Input ι, q.score x) = 0 := by
  simp_rw [score, inc]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro t _
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  exact centered i (q.hit t i) (q.hit_blind t i)

/-- The signed indicator 2 f - 1 has square one. Centering in this way
gives a factor of four in the squared estimate for Boolean events. -/
theorem signed_pivotal_bound (hf : increase f) :
    (2 * ∑ x : Input ι, ((q.pivots f x).card : ℝ)) ^ 2 ≤
      15 * M * (Fintype.card (Input ι) : ℝ)^2 := by
  have he (x : Input ι) : (2 * event f x - 1)^2 = 1 := by
    unfold event
    split <;> norm_num
  have eq : (2 * ∑ x : Input ι, ((q.pivots f x).card : ℝ)) =
      ∑ x : Input ι, (2 * event f x - 1) * q.score x := by
    rw [q.pivot_covariance hf]
    simp_rw [sub_mul, one_mul, mul_assoc]
    rw [Finset.sum_sub_distrib, q.score_zero, sub_zero, Finset.mul_sum]
  rw [eq]
  refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun x => 2 * event f x - 1) q.score).trans ?_
  simp_rw [he]
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ]
  refine (mul_le_mul_of_nonneg_left q.score_bound (by positivity)).trans_eq ?_
  ring

/-- If every input in A has at least k queried upward pivotals, then
4 k² P(A)² ≤ 15 M. No measurability of A at the stopping time is needed. -/
theorem stage_bound (hf : increase f) (A : Finset (Input ι)) (k : ℕ)
    (many : ∀ x ∈ A, k ≤ (q.pivots f x).card) :
    (2 * k * (A.card : ℝ))^2 ≤ 15 * M * (Fintype.card (Input ι) : ℝ)^2 := by
  have hsum : (∑ _x ∈ A, (k : ℝ)) ≤ ∑ x : Input ι, ((q.pivots f x).card : ℝ) := by
    calc
      _ ≤ ∑ x ∈ A, ((q.pivots f x).card : ℝ) := by
        apply Finset.sum_le_sum
        intro x hx
        exact_mod_cast many x hx
      _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg (fun _ => by positivity)
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  refine le_trans ?_ (q.signed_pivotal_bound hf)
  apply pow_le_pow_left₀ (by positivity)
  rw [mul_assoc, mul_comm (k : ℝ)]
  exact mul_le_mul_of_nonneg_left hsum (by norm_num)


end Search



end BlockSearch


/-!
# Module 3A: Triggered-flip square lock, permanence after first ring, and unanchored chains

Formalizes Sections 1 and 2 of @bug2k4's `Proof.md` on `boxGraph m` with discrete
single-ring Bernoulli trajectories, reusing `SquareLock` (credit: @bug2k4, OpenAI Codex GPT-6.3 Astra).
-/

namespace MO270761

open BigOperators

/-! ## 1. SquareLock combinatorics (credit: @bug2k4) -/

namespace SquareLock

theorem first : ∀ a b c : Bool,
    maj5 false false a b c = true → a = true ∧ b = true := by
  decide

theorem last : ∀ a b c : Bool,
    maj5 false true a b c = true → a = true ∨ b = true := by
  decide

inductive During : Bool → Bool → Prop
  | start (u : Bool) : During u true
  | atU {u z : Bool} (h : During u z) (a b : Bool) :
      During (maj5 u false z a b) z
  | atZ {u z : Bool} (h : During u z) (a b : Bool) :
      During u (maj5 z true u a b)

theorem invariant {u z : Bool} (h : During u z) : u = true → z = true := by
  induction h with
  | start => simp
  | @atU u z h a b ih =>
    revert ih; clear h; revert b a z u; decide
  | @atZ u z h a b ih =>
    revert ih; clear h; revert b a z u; decide

theorem completion {u z u' z' c : Bool}
    (h : During u z) (h' : During u' z')
    (hv : maj5 false true u u' c = true) :
    (u = true ∧ z = true) ∨ (u' = true ∧ z' = true) := by
  rcases last u u' c hv with hu | hu'
  · exact Or.inl ⟨hu, invariant h hu⟩
  · exact Or.inr ⟨hu', invariant h' hu'⟩

end SquareLock

/-! ## 2. Box coordinates in `ℤ × ℤ` and discrete trajectories -/

abbrev Box (m : ℕ) := Fin m × Fin m

/-- Extend a box state `s : Box m → Bool` to `ℤ × ℤ` by fixed exterior color `ext`. -/
def readBox {m : ℕ} (ext : Bool) (s : Box m → Bool) (x y : ℤ) : Bool :=
  if h : 0 ≤ x ∧ x < (m : ℤ) ∧ 0 ≤ y ∧ y < (m : ℤ) then
    s (⟨x.toNat, by omega⟩, ⟨y.toNat, by omega⟩)
  else ext

lemma readBox_in {m : ℕ} (ext : Bool) (s : Box m → Bool) (v : Box m) :
    readBox ext s (v.1.val : ℤ) (v.2.val : ℤ) = s v := by
  rcases v with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  unfold readBox
  have hcond : (0 : ℤ) ≤ i ∧ (i : ℤ) < m ∧ (0 : ℤ) ≤ j ∧ (j : ℤ) < m := by omega
  rw [dif_pos hcond]
  simp

lemma readBox_out {m : ℕ} (ext : Bool) (s : Box m → Bool) {x y : ℤ}
    (h : ¬ (0 ≤ x ∧ x < (m : ℤ) ∧ 0 ≤ y ∧ y < (m : ℤ))) :
    readBox ext s x y = ext := by
  unfold readBox
  rw [dif_neg h]

lemma readBox_not {m : ℕ} (ext : Bool) (s : Box m → Bool) (x y : ℤ) :
    readBox (!ext) (fun v => !s v) x y = !readBox ext s x y := by
  unfold readBox
  split_ifs <;> rfl

lemma readNbr_boxGraph {m : ℕ} (ext : Bool) (s : Box m → Bool) (v : Box m) (d : Fin 4) :
    readNbr (boxGraph m) ext s v d =
      match d with
      | 0 => readBox ext s (v.1.val + 1 : ℤ) (v.2.val : ℤ)
      | 1 => readBox ext s (v.1.val - 1 : ℤ) (v.2.val : ℤ)
      | 2 => readBox ext s (v.1.val : ℤ) (v.2.val + 1 : ℤ)
      | 3 => readBox ext s (v.1.val : ℤ) (v.2.val - 1 : ℤ) := by
  rcases v with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  fin_cases d <;> unfold readNbr boxGraph readBox <;> dsimp only
  · by_cases h : i + 1 < m
    · rw [dif_pos h, dif_pos (by omega)]; simp [show ((i : ℤ) + 1).toNat = i + 1 by omega]
    · rw [dif_neg h, dif_neg (by omega)]
  · by_cases h : 0 < i
    · rw [dif_pos h, dif_pos (by omega)]; simp [show ((i : ℤ) - 1).toNat = i - 1 by omega]
    · rw [dif_neg h, dif_neg (by omega)]
  · by_cases h : j + 1 < m
    · rw [dif_pos h, dif_pos (by omega)]; simp [show ((j : ℤ) + 1).toNat = j + 1 by omega]
    · rw [dif_neg h, dif_neg (by omega)]
  · by_cases h : 0 < j
    · rw [dif_pos h, dif_pos (by omega)]; simp [show ((j : ℤ) - 1).toNat = j - 1 by omega]
    · rw [dif_neg h, dif_neg (by omega)]

lemma voteG_boxGraph_eq {m : ℕ} (ext : Bool) (s : Box m → Bool) (v : Box m) :
    voteG (boxGraph m) ext s v =
      maj5 (readBox ext s v.1.val v.2.val)
           (readBox ext s (v.1.val + 1) v.2.val)
           (readBox ext s (v.1.val - 1) v.2.val)
           (readBox ext s v.1.val (v.2.val + 1))
           (readBox ext s v.1.val (v.2.val - 1)) := by
  unfold voteG
  rw [readBox_in, readNbr_boxGraph, readNbr_boxGraph, readNbr_boxGraph, readNbr_boxGraph]

/-- Helper: `maj5` is invariant under permuting its 4 neighbor arguments. -/
lemma maj5_eq_of_neighbors {o a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : Bool}
    (h : a₁.toNat + a₂.toNat + a₃.toNat + a₄.toNat = b₁.toNat + b₂.toNat + b₃.toNat + b₄.toNat) :
    maj5 o a₁ a₂ a₃ a₄ = maj5 o b₁ b₂ b₃ b₄ := by
  unfold maj5
  have : o.toNat + a₁.toNat + a₂.toNat + a₃.toNat + a₄.toNat =
         o.toNat + b₁.toNat + b₂.toNat + b₃.toNat + b₄.toNat := by omega
  rw [this]

/-- Trajectory of `execList` at tick `t : ℕ` on `boxGraph m`. -/
def boxTraj {m K : ℕ} (ext : Bool) (s : Box m → Bool)
    (ω : Fin K → Box m → Bool) (t : ℕ) : Box m → Bool :=
  execList (boxGraph m) ext s ((List.ofFn ω).take t)

lemma boxTraj_zero {m K : ℕ} (ext : Bool) (s : Box m → Bool)
    (ω : Fin K → Box m → Bool) :
    boxTraj ext s ω 0 = s := rfl

lemma boxTraj_succ {m K : ℕ} (ext : Bool) (s : Box m → Bool)
    (ω : Fin K → Box m → Bool) {t : ℕ} (ht : t < K) :
    boxTraj ext s ω (t + 1) =
      stepClocks (boxGraph m) ext (boxTraj ext s ω t) (ω ⟨t, ht⟩) := by
  unfold boxTraj
  have htake : (List.ofFn ω).take (t + 1) = (List.ofFn ω).take t ++ [ω ⟨t, ht⟩] := by
    rw [List.take_succ_eq_append_getElem (by simp [ht])]
    simp
  rw [htake]
  have happ : ∀ (st : Box m → Bool) (l : List (Box m → Bool)) (r : Box m → Bool),
      execList (boxGraph m) ext st (l ++ [r]) = stepClocks (boxGraph m) ext (execList (boxGraph m) ext st l) r := by
    intro st l r
    induction l generalizing st with
    | nil => rfl
    | cons a l ih => exact ih _
  exact happ s _ _

lemma boxTraj_not {m K : ℕ} (ext : Bool) (s : Box m → Bool)
    (ω : Fin K → Box m → Bool) (t : ℕ) (v : Box m) :
    boxTraj (!ext) (fun u => !s u) ω t v = !boxTraj ext s ω t v :=
  execList_not (boxGraph m) ext s _ v

/-- No-collision clock property: at every tick `t`, at most one site in `Box m` rings. -/
def NoCollision {V : Type} [Fintype V] {K : ℕ} (ω : Fin K → V → Bool) : Prop :=
  ∀ t : Fin K, ∀ u v : V, ω t u = true → ω t v = true → u = v

open scoped Classical in
lemma prob_not_noCollision_le {V : Type} [Fintype V] [DecidableEq V]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (K : ℕ) :
    ∑ ω ∈ Finset.univ.filter (fun ω : Fin K → V → Bool => ¬ NoCollision ω),
      clockWeight p K ω ≤ (K : ℝ) * (Fintype.card V : ℝ) ^ 2 * p ^ 2 := by
  let E := Finset.univ.filter (fun ω : Fin K → V → Bool => ¬ NoCollision ω)
  let badAt (t : Fin K) :=
    Finset.univ.filter (fun ω : Fin K → V → Bool =>
      2 ≤ ((Finset.univ : Finset V).filter (fun v => ω t v = true)).card)
  have hsub : E ⊆ (Finset.univ : Finset (Fin K)).biUnion badAt := by
    intro ω hω
    have hnot : ¬ NoCollision ω := (Finset.mem_filter.mp hω).2
    unfold NoCollision at hnot
    push Not at hnot
    obtain ⟨t, u, v, hu, hv, huv⟩ := hnot
    refine Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, ?_⟩
    simp only [badAt, Finset.mem_filter, Finset.mem_univ, true_and]
    have hpair : ({u, v} : Finset V) ⊆ Finset.univ.filter (fun w => ω t w = true) := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> simp [hu, hv]
    have hc := Finset.card_le_card hpair
    rw [Finset.card_pair huv] at hc
    exact hc
  have hbad_le : ∀ t : Fin K, ∑ ω ∈ badAt t, clockWeight p K ω ≤ (Fintype.card V : ℝ) ^ 2 * p ^ 2 := by
    intro t
    let P (s : Fin K) (r : V → Bool) : ℝ :=
      if s = t then
        (if 2 ≤ ((Finset.univ : Finset V).filter (fun v => r v = true)).card then bernWeight p r else 0)
      else bernWeight p r
    have heq : ∑ ω ∈ badAt t, clockWeight p K ω = ∑ ω : Fin K → V → Bool, ∏ s : Fin K, P s (ω s) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro ω _
      by_cases h : 2 ≤ ((Finset.univ : Finset V).filter (fun v => ω t v = true)).card
      · rw [if_pos h]
        unfold clockWeight
        apply Finset.prod_congr rfl
        intro s _; dsimp only [P]
        split_ifs with hst h2
        · rfl
        · subst hst; exact absurd h h2
        · rfl
      · rw [if_neg h]
        symm
        apply Finset.prod_eq_zero (Finset.mem_univ t)
        simp [P, h]
    rw [heq, ← Fintype.prod_sum P]
    have hfac : ∀ s : Fin K, ∑ r : V → Bool, P s r =
        if s = t then
          ∑ r ∈ Finset.univ.filter (fun r : V → Bool =>
            2 ≤ ((Finset.univ : Finset V).filter (fun v => r v = true)).card), bernWeight p r
        else 1 := by
      intro s; dsimp only [P]
      split_ifs with hst
      · rw [← Finset.sum_filter]
      · exact sum_bernWeight_eq_one p
    simp_rw [hfac]
    rw [Finset.prod_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    simpa [Finset.card_univ] using sum_bernWeight_multi_le hp0 hp1 (Finset.univ : Finset V)
  calc
    ∑ ω ∈ E, clockWeight p K ω
        ≤ ∑ ω ∈ (Finset.univ : Finset (Fin K)).biUnion badAt, clockWeight p K ω :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ω _ _ => clockWeight_nonneg hp0 hp1 K ω)
    _ ≤ ∑ t : Fin K, ∑ ω ∈ badAt t, clockWeight p K ω :=
          sum_biUnion_le Finset.univ badAt _ (clockWeight_nonneg hp0 hp1 K)
    _ ≤ ∑ _t : Fin K, (Fintype.card V : ℝ) ^ 2 * p ^ 2 := Finset.sum_le_sum (fun t _ => hbad_le t)
    _ = (K : ℝ) * (Fintype.card V : ℝ) ^ 2 * p ^ 2 := by simp [mul_assoc]

/-! ## 3. Permanence of 2×2 monochromatic squares and triggered flips -/

/-- Under ANY trajectory (even with collisions!), a 2×2 unit square in `ℤ × ℤ`
whose 4 corners all have `readBox = c` stays `c` at all future ticks! -/
lemma unit_square_permanent {m K : ℕ} (ext : Bool) (s : Box m → Bool)
    (ω : Fin K → Box m → Bool) (x y dx dy : ℤ)
    (hdx : dx = 1 ∨ dx = -1) (hdy : dy = 1 ∨ dy = -1) (c : Bool)
    {t₀ : ℕ}
    (h00 : readBox ext (boxTraj ext s ω t₀) x y = c)
    (h10 : readBox ext (boxTraj ext s ω t₀) (x + dx) y = c)
    (h01 : readBox ext (boxTraj ext s ω t₀) x (y + dy) = c)
    (h11 : readBox ext (boxTraj ext s ω t₀) (x + dx) (y + dy) = c) :
    ∀ t ≥ t₀, t ≤ K →
      readBox ext (boxTraj ext s ω t) x y = c ∧
      readBox ext (boxTraj ext s ω t) (x + dx) y = c ∧
      readBox ext (boxTraj ext s ω t) x (y + dy) = c ∧
      readBox ext (boxTraj ext s ω t) (x + dx) (y + dy) = c := by
  -- Helper: if a site (a,b) has color c and two axial neighbors (a+ux,b), (a,b+uy) have color c,
  -- then after one stepClocks its readBox value is still c.
  have hkeep : ∀ (st : Box m → Bool) (r : Box m → Bool) (a b ux uy : ℤ),
      (ux = 1 ∨ ux = -1) → (uy = 1 ∨ uy = -1) →
      readBox ext st a b = c →
      readBox ext st (a + ux) b = c →
      readBox ext st a (b + uy) = c →
      readBox ext (stepClocks (boxGraph m) ext st r) a b = c := by
    intro st r a b ux uy hux huy hab hax hay
    unfold readBox
    split_ifs with h
    · let v : Box m := (⟨a.toNat, by omega⟩, ⟨b.toNat, by omega⟩)
      have hvx : (v.1.val : ℤ) = a := by dsimp [v]; omega
      have hvy : (v.2.val : ℤ) = b := by dsimp [v]; omega
      change stepClocks (boxGraph m) ext st r v = c
      unfold stepClocks
      have hst : st v = c := by
        have h1 := readBox_in ext st v
        rw [hvx, hvy] at h1; exact h1.symm.trans hab
      split_ifs
      · rw [voteG_boxGraph_eq, hvx, hvy, hab]
        rcases hux with rfl | rfl <;> rcases huy with rfl | rfl
        · rw [hax, hay, maj5_perm23]; exact maj5_permanent c _ _
        · rw [show b + -1 = b - 1 by ring] at hay; rw [hax, hay]
          rw [maj5_perm23, maj5_perm34, maj5_perm23]; exact maj5_permanent c _ _
        · rw [show a + -1 = a - 1 by ring] at hax; rw [hax, hay]
          rw [maj5_perm12, maj5_perm23]; exact maj5_permanent c _ _
        · rw [show a + -1 = a - 1 by ring] at hax; rw [show b + -1 = b - 1 by ring] at hay
          rw [hax, hay, maj5_perm12, maj5_perm23, maj5_perm34, maj5_perm23]; exact maj5_permanent c _ _
      · exact hst
    · unfold readBox at hab; simp only [h, ↓reduceDIte] at hab; exact hab
  intro t ht htK
  induction t, ht using Nat.le_induction with
  | base => exact ⟨h00, h10, h01, h11⟩
  | succ t ht ih =>
    obtain ⟨p00, p10, p01, p11⟩ := ih (by omega)
    rw [boxTraj_succ ext s ω (by omega : t < K)]
    have hdx' : -dx = 1 ∨ -dx = -1 := by rcases hdx with rfl | rfl <;> [right; left] <;> norm_num
    have hdy' : -dy = 1 ∨ -dy = -1 := by rcases hdy with rfl | rfl <;> [right; left] <;> norm_num
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact hkeep _ _ x y dx dy hdx hdy p00 p10 p01
    · exact hkeep _ _ (x + dx) y (-dx) dy hdx' hdy p10 (by simpa using p00) p11
    · exact hkeep _ _ x (y + dy) dx (-dy) hdx hdy' p01 p11 (by simpa using p00)
    · exact hkeep _ _ (x + dx) (y + dy) (-dx) (-dy) hdx' hdy' p11 (by simpa using p01) (by simpa using p10)

/-- At a tick `t < K` with `NoCollision ω`, if site `v` does NOT ring (`ω t v = false`),
then `boxTraj (t + 1) v = boxTraj t v`. And if `v` DOES ring, no other site changes! -/
lemma boxTraj_succ_of_ne {m K : ℕ} (ext : Bool) (s : Box m → Bool)
    (ω : Fin K → Box m → Bool) (hnc : NoCollision ω)
    {t : ℕ} (ht : t < K) {v u : Box m} (hvr : ω ⟨t, ht⟩ v = true) (huv : u ≠ v) :
    boxTraj ext s ω (t + 1) u = boxTraj ext s ω t u := by
  rw [boxTraj_succ ext s ω ht]
  unfold stepClocks
  have hu : ω ⟨t, ht⟩ u = false := by
    cases h : ω ⟨t, ht⟩ u
    · rfl
    · exact absurd (hnc ⟨t, ht⟩ u v h hvr) huv
  simp [hu]

/-- If `v` flips at tick `t` (`boxTraj (t+1) v ≠ boxTraj t v`), then `ω t v = true`,
`voteG (boxTraj t) v = !boxTraj t v`, and under `NoCollision` all other sites are unchanged! -/
lemma flip_implies_ring {m K : ℕ} (ext : Bool) (s : Box m → Bool)
    (ω : Fin K → Box m → Bool) {t : ℕ} (ht : t < K) {v : Box m}
    (hf : boxTraj ext s ω (t + 1) v ≠ boxTraj ext s ω t v) :
    ω ⟨t, ht⟩ v = true ∧
    voteG (boxGraph m) ext (boxTraj ext s ω t) v = !boxTraj ext s ω t v ∧
    boxTraj ext s ω (t + 1) v = !boxTraj ext s ω t v := by
  rw [boxTraj_succ ext s ω ht] at hf ⊢
  unfold stepClocks at hf ⊢
  cases hr : ω ⟨t, ht⟩ v with
  | false => simp [hr] at hf
  | true =>
    simp only [hr, ↓reduceIte] at hf ⊢
    refine ⟨trivial, ?_, ?_⟩
    · cases h1 : boxTraj ext s ω t v <;> cases h2 : voteG (boxGraph m) ext (boxTraj ext s ω t) v <;>
        simp_all
    · cases h1 : boxTraj ext s ω t v <;> cases h2 : voteG (boxGraph m) ext (boxTraj ext s ω t) v <;>
        simp_all

-- An ordered pair of perpendicular axial unit vectors.
private def Frame (a b c d : ℤ) : Prop :=
  (b = 0 ∧ c = 0 ∧ (a = 1 ∨ a = -1) ∧ (d = 1 ∨ d = -1)) ∨
  (a = 0 ∧ d = 0 ∧ (b = 1 ∨ b = -1) ∧ (c = 1 ∨ c = -1))

-- At a ring, all other sites retain their readings.
private lemma read_away {m K : ℕ} (ext : Bool) (s : Box m → Bool)
    (ω : Fin K → Box m → Bool) (hnc : NoCollision ω)
    {t : ℕ} (ht : t < K) {v : Box m} (hr : ω ⟨t,ht⟩ v = true)
    {x y : ℤ} (hne : (x,y) ≠ ((v.1.val : ℤ),(v.2.val : ℤ))) :
    readBox ext (boxTraj ext s ω (t + 1)) x y = readBox ext (boxTraj ext s ω t) x y := by
  unfold readBox
  split
  · apply boxTraj_succ_of_ne ext s ω hnc ht hr
    intro he
    have h₁ := congrArg (fun u : Box m => (u.1.val : ℤ)) he
    have h₂ := congrArg (fun u : Box m => (u.2.val : ℤ)) he
    dsimp only at h₁ h₂
    exact hne (Prod.ext (by omega) (by omega))
  · rfl

-- At a changed site we may order the four summands using any such frame.
private lemma read_change {m K : ℕ} (ext : Bool) (s : Box m → Bool)
    (ω : Fin K → Box m → Bool) (hnc : NoCollision ω)
    {t : ℕ} (ht : t < K) {x y : ℤ}
    (h : readBox ext (boxTraj ext s ω (t + 1)) x y ≠ readBox ext (boxTraj ext s ω t) x y) :
    let R := readBox ext (boxTraj ext s ω t)
    let S := readBox ext (boxTraj ext s ω (t+1))
    (∀ {a b c d : ℤ}, Frame a b c d →
      S x y = maj5 (R x y) (R (x+a) (y+b)) (R (x+c) (y+d))
        (R (x-c) (y-d)) (R (x-a) (y-b))) ∧
    (∀ i j, (i,j) ≠ (x,y) → S i j = R i j) := by
  by_cases hh : 0 ≤ x ∧ x < (m : ℤ) ∧ 0 ≤ y ∧ y < (m : ℤ)
  · let w : Box m := (⟨x.toNat,by omega⟩,⟨y.toNat,by omega⟩)
    have hx : (w.1.val : ℤ) = x := by dsimp [w]; omega
    have hy : (w.2.val : ℤ) = y := by dsimp [w]; omega
    rw [← hx,← hy,readBox_in,readBox_in] at h
    obtain ⟨hr,hv,he⟩ := flip_implies_ring ext s ω ht h
    dsimp only
    constructor
    · intro a b c d hF
      rw [← hx,← hy,readBox_in,he,← hv,voteG_boxGraph_eq]
      apply maj5_eq_of_neighbors
      rcases hF with ⟨rfl,rfl,(rfl|rfl),(rfl|rfl)⟩ | ⟨rfl,rfl,(rfl|rfl),(rfl|rfl)⟩ <;>
        simp only [sub_eq_add_neg, add_zero, neg_zero, neg_neg] <;> omega
    · intro i j hij
      exact read_away ext s ω hnc ht hr (by rwa [hx,hy])
  · simp [readBox,hh] at h

-- A full square remains true regardless of the orientation of the two edges.
private lemma frame_permanent {m K : ℕ} (ext : Bool) (s : Box m → Bool)
    (ω : Fin K → Box m → Bool) {x y a b c d : ℤ} (h : Frame a b c d)
    {t₀ : ℕ}
    (h₀ : readBox ext (boxTraj ext s ω t₀) x y = true)
    (h₁ : readBox ext (boxTraj ext s ω t₀) (x+a) (y+b) = true)
    (h₂ : readBox ext (boxTraj ext s ω t₀) (x+c) (y+d) = true)
    (h₃ : readBox ext (boxTraj ext s ω t₀) (x+a+c) (y+b+d) = true)
    (t) (ht : t₀ ≤ t) (htK : t ≤ K) :
    readBox ext (boxTraj ext s ω t) x y = true := by
  rcases h with ⟨rfl,rfl,ha,hd⟩ | ⟨rfl,rfl,hb,hc⟩ <;>
    simp only [add_zero] at h₁ h₂ h₃
  · exact (unit_square_permanent ext s ω x y a d ha hd true h₀ h₁ h₂ h₃ t ht htK).1
  · exact (unit_square_permanent ext s ω x y c b hc hb true h₀ h₂ h₁ h₃ t ht htK).1



/-- Every flip from `false` to `true` after the site has already rung at least once is PERMANENT! -/
theorem flip_false_to_true_permanent {m K : ℕ} (ext : Bool) (s : Box m → Bool)
    (ω : Fin K → Box m → Bool) (hnc : NoCollision ω)
    {t₁ : ℕ} (ht₁ : t₁ < K) {v : Box m}
    (hflip : boxTraj ext s ω t₁ v = false ∧ boxTraj ext s ω (t₁ + 1) v = true)
    (hrang : ∃ (t₀ : ℕ) (_ht₀ : t₀ < t₁), ω ⟨t₀, by omega⟩ v = true) :
    ∀ t ≥ t₁ + 1, t ≤ K → boxTraj ext s ω t v = true := by
  classical
  -- Between the last ring and the present flip the center stays false.
  let T := Finset.univ.filter fun u : Fin K => u.val < t₁ ∧ ω u v = true
  have hT : T.Nonempty := by
    obtain ⟨t,ht,hr⟩ := hrang
    exact ⟨⟨t,by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht,hr⟩⟩
  let u := T.max' hT
  obtain ⟨hu,hr⟩ := (Finset.mem_filter.mp (T.max'_mem hT)).2
  let ts := u.val+1
  have hts_le : ts ≤ t₁ := hu
  have hts_false (t) (ht : ts ≤ t) (ht' : t ≤ t₁) : boxTraj ext s ω t v = false := by
    induction ht' using Nat.decreasingInduction with
    | self => exact hflip.1
    | of_succ t ht' ih =>
      have hn : ω ⟨t,by omega⟩ v ≠ true := by
        intro h
        have hmem : (⟨t,by omega⟩ : Fin K) ∈ T :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht', h⟩
        have : t ≤ u.val := Finset.le_max' T _ hmem
        omega
      specialize ih (by omega)
      rw [boxTraj_succ ext s ω (by omega : t < K),stepClocks,if_neg hn] at ih
      exact ih
  let x : ℤ := v.1.val
  let y : ℤ := v.2.val
  let R (t : ℕ) := readBox ext (boxTraj ext s ω t)
  let adj (d : Fin 4) : ℤ × ℤ :=
    match d with | 0 => (1,0) | 1 => (-1,0) | 2 => (0,1) | 3 => (0,-1)
  -- The vote improved even though the center was false, so one neighbor improved.
  have gain : ∃ d, R t₁ (x+(adj d).1) (y+(adj d).2) = true ∧
      R ts (x+(adj d).1) (y+(adj d).2) = false := by
    by_contra hn
    push Not at hn
    have nb (t d) : readNbr (boxGraph m) ext (boxTraj ext s ω t) v d =
        R t (x+(adj d).1) (y+(adj d).2) := by
      rw [readNbr_boxGraph]
      fin_cases d <;> simp [R,adj,x,y,sub_eq_add_neg]
    have le (d) : readNbr (boxGraph m) ext (boxTraj ext s ω t₁) v d ≤
        readNbr (boxGraph m) ext (boxTraj ext s ω u.val) v d := by
      have same : R ts (x+(adj d).1) (y+(adj d).2) = R u.val (x+(adj d).1) (y+(adj d).2) :=
        read_away ext s ω hnc u.isLt hr
        (x := x+(adj d).1) (y := y+(adj d).2)
        (by fin_cases d <;> simp [x,y,adj])
      rw [nb,nb,← same]
      cases h : R t₁ (x+(adj d).1) (y+(adj d).2)
      · exact Bool.false_le _
      · exact (Bool.eq_true_of_not_eq_false (hn d h)).ge
    have step := hts_false ts le_rfl hts_le
    unfold ts at step
    rw [boxTraj_succ ext s ω u.isLt,stepClocks,if_pos hr] at step
    have vote := (flip_implies_ring ext s ω ht₁
      (v := v) (by rw [hflip.1,hflip.2]; decide)).2.1
    rw [hflip.1] at vote
    have cmp : voteG (boxGraph m) ext (boxTraj ext s ω t₁) v ≤
        voteG (boxGraph m) ext (boxTraj ext s ω u.val) v :=
      maj5_mono (hflip.1.trans_le (Bool.false_le _)) (le 0) (le 1) (le 2) (le 3)
    rw [vote,step] at cmp
    exact (by decide : ¬ true ≤ false) cmp
  obtain ⟨d,hd_true,hd⟩ := gain
  let dx := (adj d).1
  let dy := (adj d).2
  change R t₁ (x+dx) (y+dy) = true at hd_true
  change R ts (x+dx) (y+dy) = false at hd
  let W := (Finset.Icc ts t₁).filter fun t => R t (x+dx) (y+dy) = false
  have hw : W.Nonempty := ⟨ts,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,hts_le⟩,hd⟩⟩
  let tw := W.max' hw
  obtain ⟨hmem,htw_false⟩ := Finset.mem_filter.mp (W.max'_mem hw)
  change R tw (x+dx) (y+dy) = false at htw_false
  obtain ⟨htw_ge,htw_le⟩ := Finset.mem_Icc.mp hmem
  change ts ≤ tw at htw_ge
  have htw_lt : tw < t₁ := lt_of_le_of_ne htw_le (by
    intro he
    rw [he,hd_true] at htw_false
    contradiction)
  have htw_after (t) (ht : tw+1 ≤ t) (ht' : t ≤ t₁) : R t (x+dx) (y+dy) = true := by
    apply Bool.eq_true_of_not_eq_false
    intro h
    have hmem : t ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,ht'⟩,h⟩
    exact (not_lt_of_ge (Finset.le_max' W t hmem)) ht

  have center (t) (h : ts ≤ t) (h' : t ≤ t₁) : R t x y = false := by
    unfold R
    rw [readBox_in]
    exact hts_false t h h'
  have wnext : R (tw+1) (x+dx) (y+dy) = true := htw_after _ le_rfl htw_lt
  have hw := read_change ext s ω hnc (by omega : tw < K) (x := x+dx) (y := y+dy)
    (show R (tw+1) (x+dx) (y+dy) ≠ R tw (x+dx) (y+dy) by rw [wnext,htw_false]; decide)
  have frame : Frame dx dy dy dx := by fin_cases d <;> norm_num [Frame,dx,dy,adj]
  -- At the first flip both diagonals were true. Until v flips, a true
  -- perpendicular neighbor still entails a true diagonal on the same side.
  have locked (a b) (hf : Frame dx dy a b) :
      ∀ t, tw+1 ≤ t → t ≤ t₁ →
        SquareLock.During (R t (x+a) (y+b)) (R t (x+dx+a) (y+dy+b)) := by
    have dxne : dx ≠ 0 ∨ dy ≠ 0 := by unfold Frame at hf; omega
    have ane : a ≠ 0 ∨ b ≠ 0 := by unfold Frame at hf; omega
    intro t ht ht'
    induction t, ht using Nat.le_induction with
    | base =>
      have eq := hw.1 (show Frame (-dx) (-dy) a b by unfold Frame at hf ⊢; omega)
      change R (tw+1) _ _ = maj5 (R tw _ _) (R tw _ _) (R tw _ _) _ _ at eq
      rw [wnext,htw_false,add_neg_cancel_right,add_neg_cancel_right,center tw htw_ge htw_lt.le] at eq
      have hz := (SquareLock.first _ _ _ eq.symm).1
      have he : R (tw+1) (x+dx+a) (y+dy+b) = R tw (x+dx+a) (y+dy+b) :=
        hw.2 _ _ (by simp only [ne_eq, Prod.mk.injEq]; omega)
      rw [he,hz]
      exact .start _
    | succ t ht ih =>
      specialize ih (by omega)
      by_cases u : R (t+1) (x+a) (y+b) = R t (x+a) (y+b)
      · rw [u]
        by_cases z : R (t+1) (x+dx+a) (y+dy+b) = R t (x+dx+a) (y+dy+b)
        · rwa [z]
        have changeZ := read_change ext s ω hnc (by omega : t < K)
          (x := x+dx+a) (y := y+dy+b) z
        have e := changeZ.1 (show Frame (-a) (-b) (-dx) (-dy) by unfold Frame at hf ⊢; omega)
        change R (t+1) _ _ = maj5 (R t _ _) (R t _ _) (R t _ _) _ _ at e
        rw [add_neg_cancel_right, add_neg_cancel_right, htw_after t ht (by omega),
          show x+dx+a+ -dx = x+a by omega, show y+dy+b+ -dy = y+b by omega] at e
        rw [e]
        exact .atZ ih _ _
      · have changeU := read_change ext s ω hnc (by omega : t < K) (x := x+a) (y := y+b) u
        have e := changeU.1 (show Frame (-a) (-b) dx dy by unfold Frame at hf ⊢; omega)
        change R (t+1) _ _ = maj5 (R t _ _) (R t _ _) (R t _ _) _ _ at e
        rw [add_neg_cancel_right, add_neg_cancel_right, center t (by omega) (by omega),
          add_right_comm x a dx, add_right_comm y b dy] at e
        have ez : R (t+1) (x+dx+a) (y+dy+b) = R t (x+dx+a) (y+dy+b) :=
          changeU.2 _ _ (by simp only [ne_eq, Prod.mk.injEq]; omega)
        rw [e,ez]
        exact .atU ih _ _
  have zero : R t₁ x y = false := center _ hts_le le_rfl
  have one : R (t₁+1) x y = true := by unfold R; rw [readBox_in]; exact hflip.2
  have hv := read_change ext s ω hnc ht₁ (x := x) (y := y)
    (show R (t₁+1) x y ≠ R t₁ x y by rw [one,zero]; decide)
  have e := hv.1 frame
  change R (t₁+1) _ _ = maj5 (R t₁ _ _) (R t₁ _ _) (R t₁ _ _) (R t₁ _ _) _ at e
  rw [one,zero,hd_true,sub_eq_add_neg x dy,sub_eq_add_neg y dx] at e
  have frame' : Frame dx dy (-dy) (-dx) := by unfold Frame at frame ⊢; omega
  have comp := SquareLock.completion (locked _ _ frame t₁ htw_lt le_rfl)
    (locked _ _ frame' t₁ htw_lt le_rfl) e.symm
  intro t ht htK
  have done (a b) (hf : Frame dx dy a b)
      (p : R t₁ (x+a) (y+b) = true ∧ R t₁ (x+dx+a) (y+dy+b) = true) :
      R t x y = true := by
    refine frame_permanent ext s ω hf one ?_ ?_ ?_ t ht htK
    all_goals
      rw [hv.2 _ _ (by simp only [ne_eq, Prod.mk.injEq]; unfold Frame at hf; omega)]
      first | exact hd_true | exact p.1 | exact p.2
  rw [← readBox_in ext (boxTraj ext s ω t) v]
  exact comp.elim (done _ _ frame) (done _ _ frame')

/-- Symmetry corollary: EVERY flip (either direction!) after a site has rung at least once is permanent! -/
theorem flip_after_first_ring_permanent {m K : ℕ} (ext : Bool) (s : Box m → Bool)
    (ω : Fin K → Box m → Bool) (hnc : NoCollision ω)
    {t₁ : ℕ} (ht₁ : t₁ < K) {v : Box m}
    (hflip : boxTraj ext s ω (t₁ + 1) v ≠ boxTraj ext s ω t₁ v)
    (hrang : ∃ (t₀ : ℕ) (_ht₀ : t₀ < t₁), ω ⟨t₀, by omega⟩ v = true) :
    ∀ t ≥ t₁ + 1, t ≤ K → boxTraj ext s ω t v = boxTraj ext s ω (t₁ + 1) v := by
  cases hcur : boxTraj ext s ω t₁ v with
  | false =>
    have hnxt : boxTraj ext s ω (t₁ + 1) v = true := by
      rw [hcur] at hflip; exact Bool.eq_true_of_not_eq_false hflip
    intro t ht htK
    rw [hnxt]
    exact flip_false_to_true_permanent ext s ω hnc ht₁ ⟨hcur, hnxt⟩ hrang t ht htK
  | true =>
    have hnxt : boxTraj ext s ω (t₁ + 1) v = false := by
      rw [hcur] at hflip; exact Bool.eq_false_of_not_eq_true hflip
    have hflip' : boxTraj (!ext) (fun u => !s u) ω t₁ v = false ∧
        boxTraj (!ext) (fun u => !s u) ω (t₁ + 1) v = true := by
      rw [boxTraj_not, boxTraj_not, hcur, hnxt]; exact ⟨rfl, rfl⟩
    intro t ht htK
    have hres := flip_false_to_true_permanent (!ext) (fun u => !s u) ω hnc ht₁ hflip' hrang t ht htK
    rw [boxTraj_not] at hres
    rw [hnxt]
    cases hc : boxTraj ext s ω t v <;> simp_all

end MO270761


/-!
# Tile Percolation & Master Exponential Locality (`TilePercolation.lean`)

Proves `localApproxSpec_of_H : HypH → LocalApproxSpec`:
Given a single finite scale `r ≥ 2` (even) and horizon `T₀ > 0` where the coupled `2r × 2r`
test box fails to stabilize and agree on its central `r × r` tile with probability `≤ b < 1/9`,
we establish uniform exponential local approximation on every torus `Site n` (`4*L + 4 ≤ n + 3`).

Incorporates the exit-move and relaxed-walk count `12 * 9^{k-1}` from `@bug2k4`'s `Paths.lean`.
-/

namespace MO270761

open OMA.S_mo_270761

/-! ## 1. Finite-test hypothesis (H) and box probability weights -/

/-- A `2r × 2r` box site `u` lies in the central `r × r` tile. -/
def inCenter (r : ℕ) (u : Fin (2 * r) × Fin (2 * r)) : Prop :=
  r / 2 ≤ u.1.val ∧ u.1.val < r / 2 + r ∧ r / 2 ≤ u.2.val ∧ u.2.val < r / 2 + r

instance (r : ℕ) (u : Fin (2 * r) × Fin (2 * r)) : Decidable (inCenter r u) := by
  unfold inCenter; infer_instance

/-- A `2r × 2r` box is **good** at horizon `K₀` if both `ext = false` and `ext = true`
evolutions are completely frozen on `Box (2*r)` at tick `K₀` and agree on the central `r × r` tile. -/
def isGoodBox (r K₀ : ℕ) (s : Fin (2 * r) × Fin (2 * r) → Bool)
    (ω : Fin K₀ → Fin (2 * r) × Fin (2 * r) → Bool) : Prop :=
  let s0 := execFin (boxGraph (2 * r)) false s ω
  let s1 := execFin (boxGraph (2 * r)) true s ω
  (∀ u, voteG (boxGraph (2 * r)) false s0 u = s0 u) ∧
  (∀ u, voteG (boxGraph (2 * r)) true s1 u = s1 u) ∧
  (∀ u, inCenter r u → s0 u = s1 u)

instance (r K₀ : ℕ) (s : Fin (2 * r) × Fin (2 * r) → Bool)
    (ω : Fin K₀ → Fin (2 * r) × Fin (2 * r) → Bool) : Decidable (isGoodBox r K₀ s ω) := by
  unfold isGoodBox; infer_instance

/-- Product weight on any finite vertex set `V` for `(initial state, K ticks)`. -/
noncomputable def prodWeight (V : Type) [Fintype V] [DecidableEq V] (p : ℝ) (K : ℕ)
    (_s : V → Bool) (ω : Fin K → V → Bool) : ℝ :=
  (Fintype.card (V → Bool) : ℝ)⁻¹ * clockWeight p K ω

lemma prodWeight_nonneg {V : Type} [Fintype V] [DecidableEq V] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (K : ℕ) (s : V → Bool) (ω : Fin K → V → Bool) :
    0 ≤ prodWeight V p K s ω := by
  unfold prodWeight
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (clockWeight_nonneg hp0 hp1 K ω)

lemma sum_prodWeight_eq_one {V : Type} [Fintype V] [DecidableEq V] (p : ℝ) (K : ℕ) :
    ∑ s : V → Bool, ∑ ω : Fin K → V → Bool, prodWeight V p K s ω = 1 := by
  unfold prodWeight
  simp_rw [← Finset.mul_sum, sum_clockWeight_eq_one]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hpos : (Fintype.card (V → Bool) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact inv_mul_cancel₀ hpos

/-- Bad probability of the `2r × 2r` test box at parameters `(p, K₀)`. -/
noncomputable def badBoxProb (r : ℕ) (p : ℝ) (K₀ : ℕ) : ℝ :=
  ∑ s : Fin (2 * r) × Fin (2 * r) → Bool,
    ∑ ω : Fin K₀ → Fin (2 * r) × Fin (2 * r) → Bool,
      prodWeight (Fin (2 * r) × Fin (2 * r)) p K₀ s ω *
        (if isGoodBox r K₀ s ω then 0 else 1)

/-- Finite-test hypothesis (H): there exist even `r ≥ 2`, `T₀ > 0`, `p₀ ∈ (0, 1]`, and `b < 1/9`
such that for all `0 < p ≤ p₀` and `K₀ = ⌈T₀ / p⌉`, the bad-box probability is `≤ b`. -/
structure HypH where
  r : ℕ
  hr_even : Even r
  hr_ge : 2 ≤ r
  T₀ : ℝ
  hT₀ : 0 < T₀
  p₀ : ℝ
  hp₀ : 0 < p₀
  hp₀_le : p₀ ≤ 1
  b : ℝ
  hb0 : 0 ≤ b
  hb9 : 9 * b < 1
  hbad : ∀ {p : ℝ}, 0 < p → p ≤ p₀ →
    badBoxProb r p (Nat.ceil (T₀ / p)) ≤ b

/-! ## 2. Product-measure factorization on prefixes and disjoint subsets -/

/-- Restricting clocks from `K` ticks to the first `K₀ ≤ K` ticks integrates out the tail. -/
lemma sum_clockWeight_prefix {V : Type} [Fintype V] [DecidableEq V]
    (p : ℝ) {K₀ K : ℕ} (hK : K₀ ≤ K)
    (g : (Fin K₀ → V → Bool) → ℝ) :
    (∑ ω : Fin K → V → Bool, clockWeight p K ω * g (fun t => ω ⟨t.val, by omega⟩)) =
    ∑ ω₀ : Fin K₀ → V → Bool, clockWeight p K₀ ω₀ * g ω₀ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hK
  induction d with
  | zero =>
    simp
  | succ d ih =>
    -- Split off the last tick `K₀ + d`
    let e : (Fin (K₀ + (d + 1)) → V → Bool) ≃ (Fin (K₀ + d) → V → Bool) × (V → Bool) :=
      { toFun := fun ω => (fun t => ω ⟨t.val, by omega⟩, ω ⟨K₀ + d, by omega⟩)
        invFun := fun p t => if h : t.val < K₀ + d then p.1 ⟨t.val, h⟩ else p.2
        left_inv := fun ω => by
          funext t
          dsimp only
          split_ifs with ht
          · rfl
          · congr 1; ext; dsimp only; have hlt : t.val < K₀ + d + 1 := t.isLt; omega
        right_inv := fun ⟨ω₁, r⟩ => by
          ext t v
          · simp [t.isLt]
          · simp }
    rw [← Equiv.sum_comp e.symm]
    rw [Fintype.sum_prod_type]
    have hcw : ∀ (ω₁ : Fin (K₀ + d) → V → Bool) (r : V → Bool),
        clockWeight p (K₀ + (d + 1)) (e.symm (ω₁, r)) =
        clockWeight p (K₀ + d) ω₁ * bernWeight p r := by
      intro ω₁ r
      unfold clockWeight
      change (∏ t : Fin ((K₀ + d) + 1), bernWeight p (e.symm (ω₁, r) t)) =
        (∏ t : Fin (K₀ + d), bernWeight p (ω₁ t)) * bernWeight p r
      rw [Fin.prod_univ_castSucc]
      congr 1
      · apply Finset.prod_congr rfl; intro t _
        simp [e, t.isLt]
      · simp [e]
    have hg : ∀ (ω₁ : Fin (K₀ + d) → V → Bool) (r : V → Bool),
        g (fun t => e.symm (ω₁, r) ⟨t.val, by have := t.isLt; omega⟩) =
        g (fun t => ω₁ ⟨t.val, by have := t.isLt; omega⟩) := by
      intro ω₁ r
      congr 1; funext t
      have ht : t.val < K₀ + d := Nat.lt_of_lt_of_le t.isLt (Nat.le_add_right K₀ d)
      simp [e, ht]
    simp_rw [hcw, hg]
    calc
      ∑ ω₁ : Fin (K₀ + d) → V → Bool, ∑ r : V → Bool,
          clockWeight p (K₀ + d) ω₁ * bernWeight p r * g (fun t => ω₁ ⟨t.val, by omega⟩)
          = ∑ ω₁ : Fin (K₀ + d) → V → Bool,
              clockWeight p (K₀ + d) ω₁ * g (fun t => ω₁ ⟨t.val, by omega⟩) *
              (∑ r : V → Bool, bernWeight p r) := by
            apply Finset.sum_congr rfl; intro ω₁ _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro r _; ring
      _ = ∑ ω₁ : Fin (K₀ + d) → V → Bool,
            clockWeight p (K₀ + d) ω₁ * g (fun t => ω₁ ⟨t.val, by omega⟩) := by
            simp_rw [sum_bernWeight_eq_one, mul_one]
      _ = ∑ ω₀ : Fin K₀ → V → Bool, clockWeight p K₀ ω₀ * g ω₀ := ih (Nat.le_add_right K₀ d)

/-- Reversing ticks preserves `clockWeight`. -/
lemma clockWeight_rev {V : Type} [Fintype V] (p : ℝ) (K : ℕ) (ω : Fin K → V → Bool) :
    clockWeight p K (fun t => ω t.rev) = clockWeight p K ω := by
  unfold clockWeight
  exact Equiv.prod_comp Fin.revPerm (fun t => bernWeight p (ω t))

/-- Factorization of `prodWeight` across a subset `S ⊆ V` and its complement `Sᶜ`. -/
lemma sum_prodWeight_split {V : Type} [Fintype V] [DecidableEq V]
    (S : Finset V) (p : ℝ) (K : ℕ)
    (f₁ : ({v // v ∈ S} → Bool) → (Fin K → {v // v ∈ S} → Bool) → ℝ)
    (f₂ : ({v // v ∉ S} → Bool) → (Fin K → {v // v ∉ S} → Bool) → ℝ) :
    (∑ s : V → Bool, ∑ ω : Fin K → V → Bool,
      prodWeight V p K s ω *
        (f₁ (fun v => s v.1) (fun t v => ω t v.1) *
         f₂ (fun v => s v.1) (fun t v => ω t v.1))) =
    (∑ s₁ : {v // v ∈ S} → Bool, ∑ ω₁ : Fin K → {v // v ∈ S} → Bool,
      prodWeight {v // v ∈ S} p K s₁ ω₁ * f₁ s₁ ω₁) *
    (∑ s₂ : {v // v ∉ S} → Bool, ∑ ω₂ : Fin K → {v // v ∉ S} → Bool,
      prodWeight {v // v ∉ S} p K s₂ ω₂ * f₂ s₂ ω₂) := by
  let eS : (V → Bool) ≃ ({v // v ∈ S} → Bool) × ({v // v ∉ S} → Bool) :=
    { toFun := fun s => (fun v => s v.1, fun v => s v.1)
      invFun := fun p v => if h : v ∈ S then p.1 ⟨v, h⟩ else p.2 ⟨v, h⟩
      left_inv := fun s => by funext v; by_cases h : v ∈ S <;> simp [h]
      right_inv := fun ⟨s₁, s₂⟩ => by ext ⟨v, hv⟩ <;> simp [hv] }
  let eW : (Fin K → V → Bool) ≃
      (Fin K → {v // v ∈ S} → Bool) × (Fin K → {v // v ∉ S} → Bool) :=
    { toFun := fun ω => (fun t v => ω t v.1, fun t v => ω t v.1)
      invFun := fun p t v => if h : v ∈ S then p.1 t ⟨v, h⟩ else p.2 t ⟨v, h⟩
      left_inv := fun ω => by funext t v; by_cases h : v ∈ S <;> simp [h]
      right_inv := fun ⟨ω₁, ω₂⟩ => by ext t ⟨v, hv⟩ <;> simp [hv] }
  have hcard : (Fintype.card (V → Bool) : ℝ) =
      (Fintype.card ({v // v ∈ S} → Bool) : ℝ) * (Fintype.card ({v // v ∉ S} → Bool) : ℝ) := by
    exact_mod_cast (Fintype.card_congr eS).trans (Fintype.card_prod _ _)
  have hbern : ∀ (r₁ : {v // v ∈ S} → Bool) (r₂ : {v // v ∉ S} → Bool),
      bernWeight p (eS.symm (r₁, r₂)) = bernWeight p r₁ * bernWeight p r₂ := by
    intro r₁ r₂
    unfold bernWeight
    rw [← Finset.prod_mul_prod_compl S]
    congr 1
    · rw [← Finset.prod_attach S]
      refine Finset.prod_congr rfl fun v _ => ?_
      simp [eS, v.2]
    · rw [← Finset.prod_coe_sort Sᶜ]
      let ec : {v // v ∉ S} ≃ {v // v ∈ Sᶜ} :=
        ⟨fun x => ⟨x.1, Finset.mem_compl.mpr x.2⟩,
         fun x => ⟨x.1, Finset.mem_compl.mp x.2⟩,
         fun _ => rfl, fun _ => rfl⟩
      rw [← Equiv.prod_comp ec]
      refine Finset.prod_congr rfl fun v _ => ?_
      simp [eS, ec, v.2]
  have hcw : ∀ (ω₁ : Fin K → {v // v ∈ S} → Bool) (ω₂ : Fin K → {v // v ∉ S} → Bool),
      clockWeight p K (eW.symm (ω₁, ω₂)) = clockWeight p K ω₁ * clockWeight p K ω₂ := by
    intro ω₁ ω₂
    unfold clockWeight
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t _ => ?_
    exact hbern (ω₁ t) (ω₂ t)
  rw [← Equiv.sum_comp eS.symm, Fintype.sum_prod_type]
  simp_rw [← Equiv.sum_comp eW.symm, Fintype.sum_prod_type]
  have hsimp : ∀ (s₁ : {v // v ∈ S} → Bool) (s₂ : {v // v ∉ S} → Bool)
      (ω₁ : Fin K → {v // v ∈ S} → Bool) (ω₂ : Fin K → {v // v ∉ S} → Bool),
      prodWeight V p K (eS.symm (s₁, s₂)) (eW.symm (ω₁, ω₂)) *
        (f₁ (fun v => eS.symm (s₁, s₂) v.1) (fun t v => eW.symm (ω₁, ω₂) t v.1) *
         f₂ (fun v => eS.symm (s₁, s₂) v.1) (fun t v => eW.symm (ω₁, ω₂) t v.1)) =
      (prodWeight {v // v ∈ S} p K s₁ ω₁ * f₁ s₁ ω₁) *
      (prodWeight {v // v ∉ S} p K s₂ ω₂ * f₂ s₂ ω₂) := by
    intro s₁ s₂ ω₁ ω₂
    have h1 : (fun v : {v // v ∈ S} => eS.symm (s₁, s₂) v.1) = s₁ := by
      funext v; simp [eS, v.2]
    have h2 : (fun v : {v // v ∉ S} => eS.symm (s₁, s₂) v.1) = s₂ := by
      funext v; simp [eS, v.2]
    have h3 : (fun t (v : {v // v ∈ S}) => eW.symm (ω₁, ω₂) t v.1) = ω₁ := by
      funext t v; simp [eW, v.2]
    have h4 : (fun t (v : {v // v ∉ S}) => eW.symm (ω₁, ω₂) t v.1) = ω₂ := by
      funext t v; simp [eW, v.2]
    rw [h1, h2, h3, h4]
    unfold prodWeight
    rw [hcard, mul_inv, hcw]
    ring
  simp_rw [hsimp]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro s₁ _
  rw [Finset.sum_mul]
  calc
    ∑ s₂, ∑ ω₁, ∑ ω₂, (prodWeight {v // v ∈ S} p K s₁ ω₁ * f₁ s₁ ω₁) *
        (prodWeight {v // v ∉ S} p K s₂ ω₂ * f₂ s₂ ω₂)
        = ∑ ω₁, ∑ s₂, ∑ ω₂, (prodWeight {v // v ∈ S} p K s₁ ω₁ * f₁ s₁ ω₁) *
            (prodWeight {v // v ∉ S} p K s₂ ω₂ * f₂ s₂ ω₂) := Finset.sum_comm
    _ = ∑ ω₁, (prodWeight {v // v ∈ S} p K s₁ ω₁ * f₁ s₁ ω₁) *
          (∑ s₂, ∑ ω₂, prodWeight {v // v ∉ S} p K s₂ ω₂ * f₂ s₂ ω₂) := by
          apply Finset.sum_congr rfl; intro ω₁ _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro s₂ _
          rw [Finset.mul_sum]

/-- Reindexing `prodWeight` along an equivalence `e : W ≃ V`. -/
lemma sum_prodWeight_equiv {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (e : W ≃ V) (p : ℝ) (K : ℕ)
    (f : (V → Bool) → (Fin K → V → Bool) → ℝ) :
    (∑ s : V → Bool, ∑ ω : Fin K → V → Bool, prodWeight V p K s ω * f s ω) =
    ∑ s' : W → Bool, ∑ ω' : Fin K → W → Bool,
      prodWeight W p K s' ω' * f (fun v => s' (e.symm v)) (fun t v => ω' t (e.symm v)) := by
  let eS : (W → Bool) ≃ (V → Bool) := Equiv.arrowCongr e (Equiv.refl Bool)
  let eW : (Fin K → W → Bool) ≃ (Fin K → V → Bool) :=
    Equiv.arrowCongr (Equiv.refl (Fin K)) eS
  rw [← Equiv.sum_comp eS]
  apply Finset.sum_congr rfl; intro s' _
  rw [← Equiv.sum_comp eW]
  apply Finset.sum_congr rfl; intro ω' _
  have hcard : Fintype.card (V → Bool) = Fintype.card (W → Bool) :=
    Fintype.card_congr eS.symm
  have hcw : clockWeight p K (eW ω') = clockWeight p K ω' := by
    unfold clockWeight bernWeight
    apply Finset.prod_congr rfl; intro t _
    exact (Equiv.prod_comp e (fun v => if ω' t (e.symm v) then p else 1 - p)).symm.trans (by
      apply Finset.prod_congr rfl; intro w _; simp)
  unfold prodWeight
  rw [hcard, hcw]
  rfl

/-- Product bound for `k` pairwise disjoint injective embeddings of a domain `B` into `V`. -/
lemma sum_prodWeight_disjoint_all {V B : Type} [Fintype V] [DecidableEq V]
    [Fintype B] [DecidableEq B] (p : ℝ) (K : ℕ)
    (P : (B → Bool) → (Fin K → B → Bool) → Prop) [∀ s ω, Decidable (P s ω)]
    {k : ℕ} (φ : Fin k → B → V)
    (hinj : ∀ i, Function.Injective (φ i))
    (hdisj : ∀ i j, i ≠ j → ∀ a b, φ i a ≠ φ j b) :
    (∑ s : V → Bool, ∑ ω : Fin K → V → Bool,
      prodWeight V p K s ω *
        (if ∀ i : Fin k, P (fun b => s (φ i b)) (fun t b => ω t (φ i b)) then 1 else 0)) =
    (∑ s : B → Bool, ∑ ω : Fin K → B → Bool,
      prodWeight B p K s ω * (if P s ω then 1 else 0)) ^ k := by
  induction k generalizing V with
  | zero =>
    simp [sum_prodWeight_eq_one]
  | succ k ih =>
    let S : Finset V := Finset.univ.image (φ 0)
    have hmem0 : ∀ b : B, φ 0 b ∈ S := fun b => Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩
    have hnotmem : ∀ (i : Fin k) (b : B), φ i.succ b ∉ S := by
      intro i b hmem
      obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hmem
      exact hdisj 0 i.succ (Fin.succ_ne_zero i).symm a b ha
    let e0 : B ≃ {v // v ∈ S} :=
      Equiv.ofBijective (fun b => ⟨φ 0 b, hmem0 b⟩)
        ⟨fun a b h => hinj 0 (congrArg Subtype.val h),
         fun ⟨v, hv⟩ => by
           obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hv
           exact ⟨b, rfl⟩⟩
    let φ' : Fin k → B → {v // v ∉ S} := fun i b => ⟨φ i.succ b, hnotmem i b⟩
    have hinj' : ∀ i, Function.Injective (φ' i) := fun i a b h =>
      hinj i.succ (congrArg Subtype.val h)
    have hdisj' : ∀ i j, i ≠ j → ∀ a b, φ' i a ≠ φ' j b := fun i j hij a b h =>
      hdisj i.succ j.succ (fun heq => hij (Fin.succ_injective _ heq)) a b (congrArg Subtype.val h)
    let f₁ : ({v // v ∈ S} → Bool) → (Fin K → {v // v ∈ S} → Bool) → ℝ :=
      fun s₁ ω₁ => if P (fun b => s₁ (e0 b)) (fun t b => ω₁ t (e0 b)) then 1 else 0
    let f₂ : ({v // v ∉ S} → Bool) → (Fin K → {v // v ∉ S} → Bool) → ℝ :=
      fun s₂ ω₂ => if ∀ i : Fin k, P (fun b => s₂ (φ' i b)) (fun t b => ω₂ t (φ' i b)) then 1 else 0
    have hsplit : ∀ (s : V → Bool) (ω : Fin K → V → Bool),
        (if ∀ i : Fin (k + 1), P (fun b => s (φ i b)) (fun t b => ω t (φ i b)) then (1 : ℝ) else 0) =
        f₁ (fun v => s v.1) (fun t v => ω t v.1) *
        f₂ (fun v => s v.1) (fun t v => ω t v.1) := by
      intro s ω
      have hall : (∀ i : Fin (k + 1), P (fun b => s (φ i b)) (fun t b => ω t (φ i b))) ↔
          P (fun b => s (φ 0 b)) (fun t b => ω t (φ 0 b)) ∧
          (∀ i : Fin k, P (fun b => s (φ i.succ b)) (fun t b => ω t (φ i.succ b))) :=
        Fin.forall_fin_succ
      have he0 : ∀ b : B, (e0 b).1 = φ 0 b := fun _ => rfl
      simp only [f₁, f₂, he0, φ']
      by_cases h0 : P (fun b => s (φ 0 b)) (fun t b => ω t (φ 0 b))
      · by_cases hk : ∀ i : Fin k, P (fun b => s (φ i.succ b)) (fun t b => ω t (φ i.succ b))
        · rw [if_pos (hall.mpr ⟨h0, hk⟩), if_pos h0, if_pos hk, mul_one]
        · rw [if_neg (fun h => hk (hall.mp h).2), if_pos h0, if_neg hk, mul_zero]
      · rw [if_neg (fun h => h0 (hall.mp h).1), if_neg h0, zero_mul]
    simp_rw [hsplit]
    rw [sum_prodWeight_split S p K f₁ f₂]
    have hfirst : (∑ s₁ : {v // v ∈ S} → Bool, ∑ ω₁ : Fin K → {v // v ∈ S} → Bool,
        prodWeight {v // v ∈ S} p K s₁ ω₁ * f₁ s₁ ω₁) =
        ∑ s : B → Bool, ∑ ω : Fin K → B → Bool,
          prodWeight B p K s ω * (if P s ω then 1 else 0) := by
      rw [sum_prodWeight_equiv e0 p K f₁]
      apply Finset.sum_congr rfl; intro s _
      apply Finset.sum_congr rfl; intro ω _
      simp [f₁]
    rw [hfirst, ih φ' hinj' hdisj', pow_succ']

/-! ## 3. Exit geometry & relaxed walk count `12 * 9^{k-1}` (from `@bug2k4`'s `Paths.lean`) -/

abbrev Step := ℤ × ℤ

def moves : List Step :=
  [(2,-1),(2,0),(2,1),(-2,-1),(-2,0),(-2,1),
   (-1,2),(0,2),(1,2),(-1,-2),(0,-2),(1,-2)]

def outside (x y : ℤ) : Prop := x < -1 ∨ 1 < x ∨ y < -1 ∨ 1 < y

instance (x y : ℤ) : Decidable (outside x y) := by
  unfold outside; infer_instance

lemma exit_move (x y a b : ℤ) (h : ¬ outside x y)
    (step : (a = x ∧ (b = y + 1 ∨ b = y - 1)) ∨
            (b = y ∧ (a = x + 1 ∨ a = x - 1))) (e : outside a b) :
    (a, b) ∈ moves := by
  unfold outside at h e
  have form : ((a = 2 ∨ a = -2) ∧ (b = -1 ∨ b = 0 ∨ b = 1)) ∨
      ((b = 2 ∨ b = -2) ∧ (a = -1 ∨ a = 0 ∨ a = 1)) := by omega
  rcases form with ⟨rfl | rfl, rfl | rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl | rfl⟩ <;>
    decide

def allowed (u v : Step) : Bool :=
  decide (2 ≤ (u.1 + v.1).natAbs ∨ 2 ≤ (u.2 + v.2).natAbs)

lemma allowed_iff (u v : Step) :
    allowed u v = true ↔ outside (u.1 + v.1) (u.2 + v.2) := by
  simp only [allowed, decide_eq_true_eq, outside]
  omega

def nextMoves (u : Step) : List Step := moves.filter (allowed u)

lemma choices : ∀ u ∈ moves, (nextMoves u).length = 9 := by
  decide +kernel

/-- Explicit list of all relaxed `k`-step move lists (`k ≥ 1`) starting from a move in `moves`. -/
def relaxedTail : ℕ → Step → List (List Step)
  | 0, _ => [[]]
  | n + 1, u => (nextMoves u).flatMap (fun v => (relaxedTail n v).map (fun l => v :: l))

def relaxedWalks : ℕ → List (List Step)
  | 0 => [[]]
  | k + 1 => moves.flatMap (fun u => (relaxedTail k u).map (fun l => u :: l))

lemma relaxedTail_length (n : ℕ) : ∀ u ∈ moves, (relaxedTail n u).length = 9 ^ n := by
  induction n with
  | zero => intro u _; rfl
  | succ n ih =>
    intro u hu
    rw [relaxedTail, List.length_flatMap]
    have hmap : ∀ v ∈ nextMoves u, ((relaxedTail n v).map (fun l => v :: l)).length = 9 ^ n := by
      intro v hv
      rw [List.length_map]
      exact ih v (List.mem_filter.mp hv).1
    have hsum : ∀ (l : List Step), (∀ v ∈ l, ((relaxedTail n v).map (fun r => v :: r)).length = 9 ^ n) →
        (l.map (fun v => ((relaxedTail n v).map (fun r => v :: r)).length)).sum = l.length * 9 ^ n := by
      intro l hl
      induction l with
      | nil => simp
      | cons a t iht =>
        rw [List.map_cons, List.sum_cons, hl a (by simp),
            iht (fun v hv => hl v (by simp [hv])), List.length_cons, Nat.succ_mul, Nat.add_comm]
    rw [hsum _ hmap, choices u hu, Nat.pow_succ, Nat.mul_comm]

lemma relaxedWalks_length (k : ℕ) : (relaxedWalks (k + 1)).length = 12 * 9 ^ k := by
  rw [relaxedWalks, List.length_flatMap]
  have hsum : ∀ (l : List Step), (∀ u ∈ l, ((relaxedTail k u).map (fun r => u :: r)).length = 9 ^ k) →
      (l.map (fun u => ((relaxedTail k u).map (fun r => u :: r)).length)).sum = l.length * 9 ^ k := by
    intro l hl
    induction l with
    | nil => simp
    | cons a t iht =>
      rw [List.map_cons, List.sum_cons, hl a (by simp),
          iht (fun v hv => hl v (by simp [hv])), List.length_cons, Nat.succ_mul, Nat.add_comm]
  rw [hsum moves (fun u hu => by rw [List.length_map]; exact relaxedTail_length k u hu)]
  rfl

def AllowedChain : List Step → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => allowed a b = true ∧ AllowedChain (b :: t)

lemma allowedChain_of_getElem {l : List Step}
    (h : ∀ i : ℕ, (hi : i + 1 < l.length) → allowed (l[i]'(by omega)) (l[i + 1]'hi) = true) :
    AllowedChain l := by
  induction l with
  | nil => trivial
  | cons a rest ih =>
    cases rest with
    | nil => trivial
    | cons b bs =>
      refine ⟨h 0 (by simp), ih (fun i hi => ?_)⟩
      have := h (i + 1) (by simpa using hi)
      simpa using this

lemma mem_relaxedTail : ∀ {n : ℕ} {u : Step} {l : List Step},
    l.length = n →
    (∀ d ∈ l, d ∈ moves) →
    (match l with | [] => True | v :: _ => allowed u v = true) →
    AllowedChain l →
    l ∈ relaxedTail n u
  | 0, _, [], _, _, _, _ => by simp [relaxedTail]
  | n + 1, u, v :: rest, hlen, hmem, hall0, hch => by
    rw [relaxedTail, List.mem_flatMap]
    refine ⟨v, List.mem_filter.mpr ⟨hmem v (by simp), hall0⟩, ?_⟩
    rw [List.mem_map]
    refine ⟨rest, mem_relaxedTail (by simpa using hlen)
      (fun d hd => hmem d (by simp [hd])) ?_ ?_, rfl⟩
    · cases rest with
      | nil => trivial
      | cons w ws => exact hch.1
    · cases rest with
      | nil => trivial
      | cons w ws => exact hch.2

lemma mem_relaxedWalks {k : ℕ} {l : List Step} (hlen : l.length = k + 1)
    (hmem : ∀ d ∈ l, d ∈ moves)
    (hch : AllowedChain l) :
    l ∈ relaxedWalks (k + 1) := by
  cases l with
  | nil => simp at hlen
  | cons u rest =>
    rw [relaxedWalks, List.mem_flatMap]
    refine ⟨u, hmem u (by simp), List.mem_map.mpr ⟨rest, ?_, rfl⟩⟩
    refine mem_relaxedTail (by simpa using hlen) (fun d hd => hmem d (by simp [hd])) ?_ ?_
    · cases rest with
      | nil => trivial
      | cons v vs => exact hch.1
    · cases rest with
      | nil => trivial
      | cons v vs => exact hch.2

/-! ## 4. Greedy exit-subsequence extraction from a 4-connected lattice path -/

/-- Partial sums of a list of steps starting at `(0, 0)`. -/
def walkPos (l : List Step) (i : ℕ) : Step :=
  ((l.take i).foldl (fun acc d => (acc.1 + d.1, acc.2 + d.2)) (0, 0))

lemma walkPos_zero (l : List Step) : walkPos l 0 = (0, 0) := rfl

lemma walkPos_succ (l : List Step) {i : ℕ} (hi : i < l.length) :
    walkPos l (i + 1) = ((walkPos l i).1 + (l[i]).1, (walkPos l i).2 + (l[i]).2) := by
  unfold walkPos
  rw [List.take_succ_eq_append_getElem hi, List.foldl_append]
  rfl

/-- Two lattice points are 4-adjacent. -/
def adj4 (p q : Step) : Prop :=
  (q.1 = p.1 ∧ (q.2 = p.2 + 1 ∨ q.2 = p.2 - 1)) ∨
  (q.2 = p.2 ∧ (q.1 = p.1 + 1 ∨ q.1 = p.1 - 1))

/-- Greedy extraction on a 4-connected path `g : Fin m → Step` (`m ≥ 1`) starting at `(0, 0)`
and ending at Chebyshev distance `≥ R` (`R ≥ 2`): extracts `k = (R - 1) / 2 ≥ 1` increments in
`relaxedWalks k` whose `k + 1` vertices all lie in the range of `g` and have pairwise Chebyshev
distance `≥ 2`. -/
lemma greedy_extract {m R : ℕ} (hm : 0 < m) (hR : 3 ≤ R) (g : Fin m → Step)
    (hstart : g ⟨0, hm⟩ = (0, 0))
    (hstep : ∀ i : ℕ, (hi : i + 1 < m) → adj4 (g ⟨i, by omega⟩) (g ⟨i + 1, hi⟩))
    (hend : (R : ℤ) ≤ max (g ⟨m - 1, by omega⟩).1.natAbs (g ⟨m - 1, by omega⟩).2.natAbs) :
    let k := (R - 1) / 2
    ∃ l ∈ relaxedWalks k,
      l.length = k ∧
      (∀ i : Fin (k + 1), ∃ j : Fin m, walkPos l i.val = g j) ∧
      (∀ i j : Fin (k + 1), i ≠ j →
        outside ((walkPos l j.val).1 - (walkPos l i.val).1)
                ((walkPos l j.val).2 - (walkPos l i.val).2)) := by
  -- Step 1: construct greedy index list by strong induction on `fuel = m - idx.val`.
  have hbuild : ∀ (fuel : ℕ) (idx : Fin m), m - idx.val ≤ fuel →
      ∃ (idxs : List (Fin m)),
        ∃ (hne : idxs ≠ []),
          idxs.head hne = idx ∧
          idxs.Pairwise (· < ·) ∧
          (∀ a ∈ idxs, ∀ b ∈ idxs, a < b →
            outside ((g b).1 - (g a).1) ((g b).2 - (g a).2)) ∧
          (∀ t : ℕ, (ht : t + 1 < idxs.length) →
            ((g (idxs[t + 1])).1 - (g (idxs[t])).1,
             (g (idxs[t + 1])).2 - (g (idxs[t])).2) ∈ moves) ∧
          ¬ outside ((g ⟨m - 1, by omega⟩).1 - (g (idxs.getLast hne)).1)
                    ((g ⟨m - 1, by omega⟩).2 - (g (idxs.getLast hne)).2) := by
    intro fuel
    induction fuel with
    | zero =>
      intro idx hle
      exfalso; have := idx.isLt; omega
    | succ fuel ih =>
      intro idx hle
      let S : Finset (Fin m) :=
        Finset.univ.filter (fun j : Fin m => idx ≤ j ∧ ¬ outside ((g j).1 - (g idx).1) ((g j).2 - (g idx).2))
      have hidxS : idx ∈ S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, ?_⟩
        simp [outside]
      let jmax : Fin m := S.max' ⟨idx, hidxS⟩
      have hjmaxS : jmax ∈ S := Finset.max'_mem S ⟨idx, hidxS⟩
      have hjmax_ge : idx ≤ jmax := (Finset.mem_filter.mp hjmaxS).2.1
      have hjmax_in : ¬ outside ((g jmax).1 - (g idx).1) ((g jmax).2 - (g idx).2) :=
        (Finset.mem_filter.mp hjmaxS).2.2
      by_cases hlast : jmax.val + 1 < m
      · let nxt : Fin m := ⟨jmax.val + 1, hlast⟩
        have hgt_out : ∀ j : Fin m, nxt ≤ j → outside ((g j).1 - (g idx).1) ((g j).2 - (g idx).2) := by
          intro j hj
          by_contra hnot
          have hjS : j ∈ S := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, le_trans hjmax_ge (le_trans (show jmax ≤ nxt by exact Nat.le_succ _) hj), hnot⟩
          have hle_max := Finset.le_max' S j hjS
          have : j.val ≤ jmax.val := hle_max
          have : jmax.val + 1 ≤ j.val := hj
          omega
        have hmove : ((g nxt).1 - (g idx).1, (g nxt).2 - (g idx).2) ∈ moves := by
          have hs : adj4 (g jmax) (g nxt) := hstep jmax.val hlast
          have hs' : ((g nxt).1 - (g idx).1 = (g jmax).1 - (g idx).1 ∧
              ((g nxt).2 - (g idx).2 = ((g jmax).2 - (g idx).2) + 1 ∨
               (g nxt).2 - (g idx).2 = ((g jmax).2 - (g idx).2) - 1)) ∨
              ((g nxt).2 - (g idx).2 = (g jmax).2 - (g idx).2 ∧
              ((g nxt).1 - (g idx).1 = ((g jmax).1 - (g idx).1) + 1 ∨
               (g nxt).1 - (g idx).1 = ((g jmax).1 - (g idx).1) - 1)) := by
            rcases hs with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
            · left; exact ⟨by omega, Or.inl (by omega)⟩
            · left; exact ⟨by omega, Or.inr (by omega)⟩
            · right; exact ⟨by omega, Or.inl (by omega)⟩
            · right; exact ⟨by omega, Or.inr (by omega)⟩
          exact exit_move _ _ _ _ hjmax_in hs' (hgt_out nxt le_rfl)
        have hfuel' : m - nxt.val ≤ fuel := by
          have : idx.val ≤ jmax.val := hjmax_ge
          dsimp only [nxt]; omega
        obtain ⟨rest, hrest_ne, hrest_head, hrest_pw, hrest_out, hrest_mv, hrest_last⟩ :=
          ih nxt hfuel'
        have hrest_ge : ∀ b ∈ rest, nxt ≤ b := by
          cases rest with
          | nil => contradiction
          | cons r rs =>
            simp only [List.head_cons] at hrest_head
            subst hrest_head
            intro b hb
            rcases List.mem_cons.mp hb with rfl | hb'
            · exact le_rfl
            · exact le_of_lt ((List.pairwise_cons.mp hrest_pw).1 b hb')
        refine ⟨idx :: rest, List.cons_ne_nil _ _, rfl, ?_, ?_, ?_, ?_⟩
        · exact List.pairwise_cons.mpr ⟨fun b hb => lt_of_le_of_lt hjmax_ge
            (lt_of_lt_of_le (show jmax < nxt by exact Nat.lt_succ_self _) (hrest_ge b hb)), hrest_pw⟩
        · intro a ha b hb hab
          rcases List.mem_cons.mp ha with rfl | ha'
          · rcases List.mem_cons.mp hb with rfl | hb'
            · exact absurd hab (lt_irrefl _)
            · exact hgt_out b (hrest_ge b hb')
          · rcases List.mem_cons.mp hb with hb_eq | hb'
            · rw [hb_eq] at hab
              have hlt : idx < a := lt_of_le_of_lt hjmax_ge
                (lt_of_lt_of_le (show jmax < nxt by exact Nat.lt_succ_self _) (hrest_ge a ha'))
              exact absurd (lt_trans hab hlt) (lt_irrefl _)
            · exact hrest_out a ha' b hb' hab
        · intro t ht
          cases t with
          | zero =>
            cases rest with
            | nil => contradiction
            | cons r rs =>
              simp only [List.head_cons] at hrest_head
              subst hrest_head
              simpa using hmove
          | succ t =>
            simpa using hrest_mv t (by simpa using ht)
        · simpa [List.getLast_cons hrest_ne] using hrest_last
      · -- `jmax = m - 1`
        have hjmax_eq : jmax = ⟨m - 1, by omega⟩ := by
          ext; dsimp only; have := jmax.isLt; omega
        refine ⟨[idx], List.cons_ne_nil _ _, rfl, List.pairwise_singleton _ _, ?_, ?_, ?_⟩
        · intro a ha b hb hab
          simp only [List.mem_singleton] at ha hb; subst ha; subst hb
          exact absurd hab (lt_irrefl _)
        · intro t ht; simp at ht
        · simpa [hjmax_eq] using hjmax_in
  -- Apply `hbuild` at `idx = 0`
  obtain ⟨idxs, hne, hhead, hpw, hout, hmv, hlast⟩ := hbuild m ⟨0, hm⟩ (by omega)
  -- Build the full increment list `L_full`
  let Llen := idxs.length - 1
  have hlen_pos : 0 < idxs.length := List.length_pos_of_ne_nil hne
  let Lfull : List Step := List.ofFn (fun t : Fin Llen =>
    ((g (idxs[t.val + 1]'(by have := t.isLt; dsimp only [Llen] at this; omega))).1 -
     (g (idxs[t.val]'(by have := t.isLt; dsimp only [Llen] at this; omega))).1,
     (g (idxs[t.val + 1]'(by have := t.isLt; dsimp only [Llen] at this; omega))).2 -
     (g (idxs[t.val]'(by have := t.isLt; dsimp only [Llen] at this; omega))).2))
  have hLfull_len : Lfull.length = Llen := by simp [Lfull]
  have hwalk_eq : ∀ i : ℕ, (hi : i < idxs.length) → walkPos Lfull i = g (idxs[i]'hi) := by
    intro i
    induction i with
    | zero =>
      intro hi
      rw [walkPos_zero]
      have h0 : idxs[0]'hi = idxs.head hne := by
        cases idxs with
        | nil => exact absurd rfl hne
        | cons a as => rfl
      rw [h0, hhead, hstart]
    | succ i ih =>
      intro hi
      have hi' : i < Lfull.length := by rw [hLfull_len]; omega
      rw [walkPos_succ Lfull hi', ih (by omega)]
      simp only [Lfull, List.getElem_ofFn]
      ext <;> dsimp only <;> ring
  -- Bound `R ≤ 2 * Llen + 1`
  have hstep_le2 : ∀ d ∈ Lfull, d.1.natAbs ≤ 2 ∧ d.2.natAbs ≤ 2 := by
    intro d hd
    rw [List.mem_ofFn] at hd
    obtain ⟨t, rfl⟩ := hd
    have hmem := hmv t.val (by omega)
    revert hmem
    generalize ((g (idxs[t.val + 1]'(by omega))).1 - (g (idxs[t.val]'(by omega))).1,
                (g (idxs[t.val + 1]'(by omega))).2 - (g (idxs[t.val]'(by omega))).2) = p
    intro hmem
    fin_cases hmem <;> decide
  have hpos_bound : ∀ i : ℕ, i ≤ Lfull.length →
      (walkPos Lfull i).1.natAbs ≤ 2 * i ∧ (walkPos Lfull i).2.natAbs ≤ 2 * i := by
    intro i
    induction i with
    | zero => intro _; simp [walkPos_zero]
    | succ i ih =>
      intro hi
      rw [walkPos_succ Lfull (by omega)]
      have hprev := ih (by omega)
      have hcur := hstep_le2 (Lfull[i]'(by omega)) (List.getElem_mem _)
      constructor <;> omega
  have hlast_idx : idxs[Llen]'(by omega) = idxs.getLast hne := by
    rw [List.getLast_eq_getElem]
  have hR_le : R ≤ 2 * Llen + 1 := by
    have hb := hpos_bound Llen (by rw [hLfull_len])
    rw [hwalk_eq Llen (by omega), hlast_idx] at hb
    rcases hb with ⟨hb1, hb2⟩
    have hend' : R ≤ max (g ⟨m - 1, by omega⟩).1.natAbs (g ⟨m - 1, by omega⟩).2.natAbs := by
      exact_mod_cast hend
    unfold outside at hlast
    omega
  -- Truncate to `k = (R - 1) / 2 ≥ 1`
  intro k
  have hk_pos : 1 ≤ k := by dsimp only [k]; omega
  have hk_le : k ≤ Llen := by dsimp only [k]; omega
  let l := Lfull.take k
  have hl_len : l.length = k := by simp [l, hLfull_len, hk_le]
  have hl_walk : ∀ i : ℕ, i ≤ k → walkPos l i = walkPos Lfull i := by
    intro i hi
    unfold walkPos
    rw [List.take_take, Nat.min_eq_left hi]
  have hl_mem : ∀ d ∈ l, d ∈ moves := by
    intro d hd
    have hd' := List.mem_of_mem_take hd
    rw [List.mem_ofFn] at hd'
    obtain ⟨t, rfl⟩ := hd'
    exact hmv t.val (by omega)
  have hl_chain : AllowedChain l := by
    apply allowedChain_of_getElem
    intro i hi
    rw [allowed_iff]
    have hi_k : i + 1 < k := by rw [hl_len] at hi; exact hi
    have heq1 : l[i]'(by omega) = Lfull[i]'(by omega) := List.getElem_take
    have heq2 : l[i + 1]'hi = Lfull[i + 1]'(by omega) := List.getElem_take
    rw [heq1, heq2]
    simp only [Lfull, List.getElem_ofFn]
    have hlt : idxs[i]'(by omega) < idxs[i + 2]'(by omega) :=
      List.pairwise_iff_getElem.mp hpw i (i + 2) (by omega) (by omega) (by omega)
    have hsum1 : ((g (idxs[i + 1]'(by omega))).1 - (g (idxs[i]'(by omega))).1) +
        ((g (idxs[i + 2]'(by omega))).1 - (g (idxs[i + 1]'(by omega))).1) =
        (g (idxs[i + 2]'(by omega))).1 - (g (idxs[i]'(by omega))).1 := by ring
    have hsum2 : ((g (idxs[i + 1]'(by omega))).2 - (g (idxs[i]'(by omega))).2) +
        ((g (idxs[i + 2]'(by omega))).2 - (g (idxs[i + 1]'(by omega))).2) =
        (g (idxs[i + 2]'(by omega))).2 - (g (idxs[i]'(by omega))).2 := by ring
    rw [hsum1, hsum2]
    exact hout _ (List.getElem_mem _) _ (List.getElem_mem _) hlt
  have hl_in : l ∈ relaxedWalks k := by
    obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [hk'] at hl_len ⊢
    exact mem_relaxedWalks hl_len hl_mem hl_chain
  refine ⟨l, hl_in, hl_len, ?_, ?_⟩
  · intro i
    refine ⟨idxs[i.val]'(by omega), ?_⟩
    rw [hl_walk i.val (by omega), hwalk_eq i.val (by omega)]
  · intro i j hij
    rw [hl_walk i.val (by omega), hl_walk j.val (by omega),
        hwalk_eq i.val (by omega), hwalk_eq j.val (by omega)]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact hout _ (List.getElem_mem _) _ (List.getElem_mem _)
        (List.pairwise_iff_getElem.mp hpw i.val j.val (by omega) (by omega) hlt)
    · have ho := hout _ (List.getElem_mem _) _ (List.getElem_mem _)
        (List.pairwise_iff_getElem.mp hpw j.val i.val (by omega) (by omega) hgt)
      unfold outside at ho ⊢; omega

/-! ## 5. Time-sliced trajectory, backward chronological agreement, and good-tile permanence -/

/-- Trajectory of `execFin` up to tick `t ≤ K`. -/
def graphTraj {V : Type} (G : GridGraph V) (ext : Bool) (s : V → Bool)
    {K : ℕ} (ω : Fin K → V → Bool) (t : ℕ) : V → Bool :=
  execList G ext s ((List.ofFn ω).take t)

lemma graphTraj_zero {V : Type} (G : GridGraph V) (ext : Bool) (s : V → Bool)
    {K : ℕ} (ω : Fin K → V → Bool) :
    graphTraj G ext s ω 0 = s := rfl

lemma graphTraj_end {V : Type} (G : GridGraph V) (ext : Bool) (s : V → Bool)
    {K : ℕ} (ω : Fin K → V → Bool) :
    graphTraj G ext s ω K = execFin G ext s ω := by
  unfold graphTraj execFin
  rw [List.take_of_length_le (by simp)]

lemma graphTraj_succ {V : Type} (G : GridGraph V) (ext : Bool) (s : V → Bool)
    {K : ℕ} (ω : Fin K → V → Bool) {t : ℕ} (ht : t < K) :
    graphTraj G ext s ω (t + 1) = stepClocks G ext (graphTraj G ext s ω t) (ω ⟨t, ht⟩) := by
  unfold graphTraj
  have hlt : t < (List.ofFn ω).length := by simp [ht]
  rw [List.take_succ_eq_append_getElem hlt]
  have hel : (List.ofFn ω)[t]'hlt = ω ⟨t, ht⟩ := by simp
  rw [hel]
  -- `execList` over `l ++ [r]`
  have h_app : ∀ (l : List (V → Bool)) (st : V → Bool) (r : V → Bool),
      execList G ext st (l ++ [r]) = stepClocks G ext (execList G ext st l) r := by
    intro l
    induction l with
    | nil => intro st r; rfl
    | cons a as ih => intro st r; simp [execList, ih]
  exact h_app _ s _

/-- If `s` is frozen on `G`, `execList` leaves `s` unchanged forever. -/
lemma execList_eq_of_frozen {V : Type} (G : GridGraph V) (ext : Bool) (s : V → Bool)
    (hf : ∀ v, voteG G ext s v = s v) (rs : List (V → Bool)) :
    execList G ext s rs = s := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have hstep : stepClocks G ext s r = s := by
      funext v; unfold stepClocks; split_ifs <;> [exact hf v; rfl]
    simp [execList, hstep, ih]

/-- `graphTraj` is invariant after a frozen tick `K₀`. -/
lemma graphTraj_eq_of_frozen {V : Type} (G : GridGraph V) (ext : Bool) (s : V → Bool)
    {K : ℕ} (ω : Fin K → V → Bool) {K₀ : ℕ} (hK₀ : K₀ ≤ K)
    (hf : ∀ v, voteG G ext (graphTraj G ext s ω K₀) v = graphTraj G ext s ω K₀ v)
    {t : ℕ} (ht1 : K₀ ≤ t) (ht2 : t ≤ K) :
    graphTraj G ext s ω t = graphTraj G ext s ω K₀ := by
  induction t with
  | zero =>
    have : K₀ = 0 := by omega
    subst this
    rfl
  | succ t ih =>
    by_cases heq : K₀ = t + 1
    · rw [heq]
    · rw [graphTraj_succ G ext s ω (by omega : t < K), ih (by omega) (by omega)]
      funext v; unfold stepClocks; split_ifs <;> [exact hf v; rfl]

/-- Prefix of `graphTraj` agrees with `execFin` on the truncated clock vector. -/
lemma graphTraj_eq_execFin_prefix {V : Type} (G : GridGraph V) (ext : Bool) (s : V → Bool)
    {K₀ K : ℕ} (hK : K₀ ≤ K) (ω : Fin K → V → Bool) :
    graphTraj G ext s ω K₀ = execFin G ext s (fun t : Fin K₀ => ω ⟨t.val, by omega⟩) := by
  unfold graphTraj execFin
  congr 1
  apply List.ext_getElem
  · simp [hK]
  · intro i h1 h2
    simp

/-- **Good-box permanence lemma**: If an embedding `φ : Box (2*r) → V` preserves all internal
neighbors of `boxGraph (2*r)` inside `G`, and `(s ∘ φ, ω|_{0..K₀} ∘ φ)` satisfies `isGoodBox`,
then for ALL ticks `t ∈ [K₀, K]` and ALL central sites `u` (`inCenter r u`),
`graphTraj G ext s ω t (φ u)` equals `execFin (boxGraph (2*r)) false (s ∘ φ) (ω|_{0..K₀} ∘ φ) u`! -/
lemma goodBox_permanent {V : Type} (G : GridGraph V) (ext : Bool)
    (r K₀ K : ℕ) (hK : K₀ ≤ K)
    (φ : Fin (2 * r) × Fin (2 * r) → V)
    (hmap : ∀ (u w : Fin (2 * r) × Fin (2 * r)) (d : Fin 4),
      (boxGraph (2 * r)).nbr u d = some w → G.nbr (φ u) d = some (φ w))
    (s : V → Bool) (ω : Fin K → V → Bool)
    (hgood : isGoodBox r K₀ (fun u => s (φ u))
      (fun t u => ω ⟨t.val, Nat.lt_of_lt_of_le t.isLt hK⟩ (φ u)))
    {t : ℕ} (ht1 : K₀ ≤ t) (ht2 : t ≤ K)
    {u : Fin (2 * r) × Fin (2 * r)} (hu : inCenter r u) :
    graphTraj G ext s ω t (φ u) =
      execFin (boxGraph (2 * r)) false (fun w => s (φ w))
        (fun k w => ω ⟨k.val, Nat.lt_of_lt_of_le k.isLt hK⟩ (φ w)) u := by
  let s_box := fun w => s (φ w)
  let ω_box : Fin K → Fin (2 * r) × Fin (2 * r) → Bool := fun k w => ω k (φ w)
  let rs : List ((Fin (2 * r) × Fin (2 * r) → Bool) × (V → Bool)) :=
    ((List.ofFn ω).take t).map (fun r => (fun w => r (φ w), r))
  have hsand := execList_sandwich (boxGraph (2 * r)) G φ hmap ext
    s_box s_box s (fun _ => le_rfl) (fun _ => le_rfl) rs
    (fun p hp w => by rcases List.mem_map.mp hp with ⟨r, _, rfl⟩; rfl) u
  have hfst : rs.map Prod.fst = (List.ofFn ω_box).take t := by
    apply List.ext_getElem
    · simp [rs]
    · intro i h1 h2; simp [rs, ω_box]
  have hsnd : rs.map Prod.snd = (List.ofFn ω).take t := by
    apply List.ext_getElem
    · simp [rs]
    · intro i h1 h2; simp [rs]
  rw [hfst, hsnd] at hsand
  have hlo : graphTraj (boxGraph (2 * r)) false s_box ω_box t u ≤ graphTraj G ext s ω t (φ u) :=
    hsand.1
  have hhi : graphTraj G ext s ω t (φ u) ≤ graphTraj (boxGraph (2 * r)) true s_box ω_box t u :=
    hsand.2
  have hf0 : ∀ w, voteG (boxGraph (2 * r)) false (graphTraj (boxGraph (2 * r)) false s_box ω_box K₀) w =
      graphTraj (boxGraph (2 * r)) false s_box ω_box K₀ w := by
    rw [graphTraj_eq_execFin_prefix _ _ _ hK]; exact hgood.1
  have hf1 : ∀ w, voteG (boxGraph (2 * r)) true (graphTraj (boxGraph (2 * r)) true s_box ω_box K₀) w =
      graphTraj (boxGraph (2 * r)) true s_box ω_box K₀ w := by
    rw [graphTraj_eq_execFin_prefix _ _ _ hK]; exact hgood.2.1
  rw [graphTraj_eq_of_frozen _ _ _ _ hK hf0 ht1 ht2,
      graphTraj_eq_execFin_prefix _ _ _ hK] at hlo
  rw [graphTraj_eq_of_frozen _ _ _ _ hK hf1 ht1 ht2,
      graphTraj_eq_execFin_prefix _ _ _ hK] at hhi
  have heq : execFin (boxGraph (2 * r)) false s_box (fun k => ω_box ⟨k.val, Nat.lt_of_lt_of_le k.isLt hK⟩) u =
      execFin (boxGraph (2 * r)) true s_box (fun k => ω_box ⟨k.val, Nat.lt_of_lt_of_le k.isLt hK⟩) u :=
    hgood.2.2 u hu
  rw [← heq] at hhi
  exact le_antisymm hhi hlo

/-- Axial offset of direction `d : Fin 4` in `boxGraph`. -/
def dirDelta : Fin 4 → ℤ × ℤ
  | 0 => (1, 0)
  | 1 => (-1, 0)
  | 2 => (0, 1)
  | 3 => (0, -1)

/-- On an interior vertex of `boxGraph m` at distance `≥ ds.length` from the boundary,
`walkVertex` equals exact coordinate addition `u + ∑ dirDelta`. -/
lemma walkVertex_boxGraph_interior {m : ℕ} (u : Fin m × Fin m) (ds : List (Fin 4))
    (hx1 : ds.length ≤ u.1.val) (hx2 : u.1.val + ds.length < m)
    (hy1 : ds.length ≤ u.2.val) (hy2 : u.2.val + ds.length < m) :
    ∃ w : Fin m × Fin m,
      walkVertex (boxGraph m) u ds = some w ∧
      (w.1.val : ℤ) = (u.1.val : ℤ) + (ds.map (fun d => (dirDelta d).1)).sum ∧
      (w.2.val : ℤ) = (u.2.val : ℤ) + (ds.map (fun d => (dirDelta d).2)).sum := by
  induction ds with
  | nil =>
    exact ⟨u, rfl, by simp, by simp⟩
  | cons d rest ih =>
    simp only [List.length_cons] at hx1 hx2 hy1 hy2
    obtain ⟨w', hw', hwx, hwy⟩ := ih (by omega) (by omega) (by omega) (by omega)
    have hsum_le : ∀ (l : List (Fin 4)),
        |(l.map (fun d => (dirDelta d).1)).sum| ≤ (l.length : ℤ) ∧
        |(l.map (fun d => (dirDelta d).2)).sum| ≤ (l.length : ℤ) := by
      intro l
      induction l with
      | nil => simp
      | cons a as iha =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        have ha : |(dirDelta a).1| ≤ 1 ∧ |(dirDelta a).2| ≤ 1 := by
          fin_cases a <;> decide
        constructor <;> exact (abs_add_le _ _).trans (by linarith)
    have hbd := hsum_le rest
    have hwx_bd : 1 ≤ w'.1.val ∧ w'.1.val + 1 < m := by
      have h1 := (abs_le.mp hbd.1).1
      have h2 := (abs_le.mp hbd.1).2
      omega
    have hwy_bd : 1 ≤ w'.2.val ∧ w'.2.val + 1 < m := by
      have h1 := (abs_le.mp hbd.2).1
      have h2 := (abs_le.mp hbd.2).2
      omega
    rcases hwx_bd with ⟨hwx1, hwx2⟩
    rcases hwy_bd with ⟨hwy1, hwy2⟩
    rw [walkVertex, hw', Option.bind_some]
    fin_cases d
    · refine ⟨(⟨w'.1.val + 1, by omega⟩, w'.2), ?_, ?_, ?_⟩
      · unfold boxGraph; dsimp only; rw [dif_pos (by omega)]
      · dsimp only; rw [List.map_cons, List.sum_cons]; change ((w'.1.val + 1 : ℕ) : ℤ) = (u.1.val : ℤ) + (1 + _); push_cast; omega
      · dsimp only; rw [List.map_cons, List.sum_cons]; change (w'.2.val : ℤ) = (u.2.val : ℤ) + (0 + _); omega
    · refine ⟨(⟨w'.1.val - 1, by omega⟩, w'.2), ?_, ?_, ?_⟩
      · unfold boxGraph; dsimp only; rw [dif_pos (by omega)]
      · dsimp only; rw [List.map_cons, List.sum_cons]; change ((w'.1.val - 1 : ℕ) : ℤ) = (u.1.val : ℤ) + (-1 + _)
        have : ((w'.1.val - 1 : ℕ) : ℤ) = (w'.1.val : ℤ) - 1 := by omega
        omega
      · dsimp only; rw [List.map_cons, List.sum_cons]; change (w'.2.val : ℤ) = (u.2.val : ℤ) + (0 + _); omega
    · refine ⟨(w'.1, ⟨w'.2.val + 1, by omega⟩), ?_, ?_, ?_⟩
      · unfold boxGraph; dsimp only; rw [dif_pos (by omega)]
      · dsimp only; rw [List.map_cons, List.sum_cons]; change (w'.1.val : ℤ) = (u.1.val : ℤ) + (0 + _); omega
      · dsimp only; rw [List.map_cons, List.sum_cons]; change ((w'.2.val + 1 : ℕ) : ℤ) = (u.2.val : ℤ) + (1 + _); push_cast; omega
    · refine ⟨(w'.1, ⟨w'.2.val - 1, by omega⟩), ?_, ?_, ?_⟩
      · unfold boxGraph; dsimp only; rw [dif_pos (by omega)]
      · dsimp only; rw [List.map_cons, List.sum_cons]; change (w'.1.val : ℤ) = (u.1.val : ℤ) + (0 + _); omega
      · dsimp only; rw [List.map_cons, List.sum_cons]; change ((w'.2.val - 1 : ℕ) : ℤ) = (u.2.val : ℤ) + (-1 + _)
        have : ((w'.2.val - 1 : ℕ) : ℤ) = (w'.2.val : ℤ) - 1 := by omega
        omega

/-- Shared helper: inserting a strictly smaller element `t₀ < S'` into a `d`-element `Finset (Fin K)`
produces a `(d + 1)`-element set whose `orderEmbOfFin` maps `0 ↦ t₀` and `i.succ ↦ S'.orderEmbOfFin i`. -/
lemma orderEmbOfFin_insert_lt {K d : ℕ} {S' : Finset (Fin K)} (hS' : S'.card = d)
    {t₀ : Fin K} (hlt : ∀ x ∈ S', t₀ < x) :
    ∃ (hS : (insert t₀ S').card = d + 1),
      (insert t₀ S').orderEmbOfFin hS 0 = t₀ ∧
      ∀ i : Fin d, (insert t₀ S').orderEmbOfFin hS i.succ = S'.orderEmbOfFin hS' i := by
  have ht_notmem : t₀ ∉ S' := fun h => lt_irrefl _ (hlt t₀ h)
  have hS : (insert t₀ S').card = d + 1 := by rw [Finset.card_insert_of_notMem ht_notmem, hS']
  have hsort := Finset.sort_insert (· ≤ ·) (s := S') (a := t₀)
    (fun x hx => (hlt x hx).le) ht_notmem
  refine ⟨hS, ?_, fun i => ?_⟩ <;>
    simp only [Finset.orderEmbOfFin_apply, hsort] <;> rfl

/-- Disagreement between two graphs agreeing on `Box M` up to tick `t ≤ K₀` at a site `u`
at distance `≥ D` from the boundary forces `HasChronoPath (boxGraph M) K₀ D ω_rev u`! -/
lemma disagree_implies_rev_chrono {V : Type} (G : GridGraph V) (extG extB : Bool)
    (M K₀ : ℕ) (φ : Fin M × Fin M → V)
    (hmap : ∀ (u w : Fin M × Fin M) (d : Fin 4),
      (boxGraph M).nbr u d = some w → G.nbr (φ u) d = some (φ w))
    (s : V → Bool) (ω : Fin K₀ → V → Bool) :
    ∀ (D : ℕ) (t : ℕ), t ≤ K₀ →
    ∀ (u : Fin M × Fin M),
      D ≤ u.1.val → u.1.val + D < M → D ≤ u.2.val → u.2.val + D < M →
      graphTraj G extG s ω t (φ u) ≠
        graphTraj (boxGraph M) extB (fun w => s (φ w)) (fun k w => ω k (φ w)) t u →
      ∃ (S : Finset (Fin K₀)) (hS : S.card = D) (dirs : Fin D → Fin 4),
        (∀ i : Fin D, (S.orderEmbOfFin hS i).val ≥ K₀ - t) ∧
        ∀ i : Fin D, ∃ w : Fin M × Fin M,
          walkVertex (boxGraph M) u ((List.ofFn dirs).take i.val) = some w ∧
          ω (S.orderEmbOfFin hS i).rev (φ w) = true := by
  intro D
  induction D with
  | zero =>
    intro t _ u _ _ _ _ _
    exact ⟨∅, rfl, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ D ih =>
    intro t htK u hx1 hx2 hy1 hy2 hneq
    let sB := fun w => s (φ w)
    let ωB : Fin K₀ → Fin M × Fin M → Bool := fun k w => ω k (φ w)
    -- Find the smallest `t₁ < t` where they disagree at `t₁ + 1` (so they agree at `t₁`).
    have hex_first : ∃ t₁ < t,
        graphTraj G extG s ω t₁ (φ u) = graphTraj (boxGraph M) extB sB ωB t₁ u ∧
        graphTraj G extG s ω (t₁ + 1) (φ u) ≠ graphTraj (boxGraph M) extB sB ωB (t₁ + 1) u := by
      have h0 : graphTraj G extG s ω 0 (φ u) = graphTraj (boxGraph M) extB sB ωB 0 u := rfl
      induction t with
      | zero => exact absurd h0 hneq
      | succ t' iht =>
        by_cases heq : graphTraj G extG s ω t' (φ u) = graphTraj (boxGraph M) extB sB ωB t' u
        · exact ⟨t', Nat.lt_succ_self _, heq, hneq⟩
        · obtain ⟨t₁, ht₁, h1, h2⟩ := iht (by omega) heq
          exact ⟨t₁, by omega, h1, h2⟩
    obtain ⟨t₁, ht₁_lt, hagree_t₁, hdis_t₁⟩ := hex_first
    have ht₁K : t₁ < K₀ := by omega
    -- At tick `t₁`, `u` must ring (`ω ⟨t₁, ht₁K⟩ (φ u) = true`)!
    have hring : ω ⟨t₁, ht₁K⟩ (φ u) = true := by
      rw [graphTraj_succ G extG s ω ht₁K, graphTraj_succ (boxGraph M) extB sB ωB ht₁K] at hdis_t₁
      unfold stepClocks at hdis_t₁
      by_contra hno
      have hfalse : ω ⟨t₁, ht₁K⟩ (φ u) = false := Bool.eq_false_iff.mpr hno
      simp [ωB, hfalse, hagree_t₁] at hdis_t₁
    -- Since `u` is interior (`D + 1 ≥ 1`), all 4 neighbors exist in `boxGraph M` and match in `G`;
    -- so at least one neighbor `u'` disagrees at `t₁`!
    have hnbr_exists : ∀ d : Fin 4, ∃ u' : Fin M × Fin M,
        (boxGraph M).nbr u d = some u' ∧
        (u'.1.val : ℤ) = (u.1.val : ℤ) + (dirDelta d).1 ∧
        (u'.2.val : ℤ) = (u.2.val : ℤ) + (dirDelta d).2 := by
      intro d
      obtain ⟨w, hw, hwx, hwy⟩ := walkVertex_boxGraph_interior u [d] (by simp; omega) (by simp; omega)
        (by simp; omega) (by simp; omega)
      simp only [walkVertex, Option.bind_some, List.map_singleton, List.sum_singleton] at hw hwx hwy
      exact ⟨w, hw, hwx, hwy⟩
    have hex_nbr : ∃ d₀ : Fin 4, ∃ u' : Fin M × Fin M,
        (boxGraph M).nbr u d₀ = some u' ∧
        (u'.1.val : ℤ) = (u.1.val : ℤ) + (dirDelta d₀).1 ∧
        (u'.2.val : ℤ) = (u.2.val : ℤ) + (dirDelta d₀).2 ∧
        graphTraj G extG s ω t₁ (φ u') ≠ graphTraj (boxGraph M) extB sB ωB t₁ u' := by
      by_contra hall
      push_neg at hall
      rw [graphTraj_succ G extG s ω ht₁K, graphTraj_succ (boxGraph M) extB sB ωB ht₁K] at hdis_t₁
      unfold stepClocks at hdis_t₁
      simp only [ωB, hring, ↓reduceIte] at hdis_t₁
      apply hdis_t₁
      unfold voteG
      rw [hagree_t₁]
      have hr : ∀ d : Fin 4,
          readNbr G extG (graphTraj G extG s ω t₁) (φ u) d =
          readNbr (boxGraph M) extB (graphTraj (boxGraph M) extB sB ωB t₁) u d := by
        intro d
        obtain ⟨u', hu', hux, huy⟩ := hnbr_exists d
        unfold readNbr
        rw [hu', hmap u u' d hu']
        exact hall d u' hu' hux huy
      rw [hr 0, hr 1, hr 2, hr 3]
    obtain ⟨d₀, u', hu', hux, huy, hdis_u'⟩ := hex_nbr
    have hd0 : |(dirDelta d₀).1| ≤ 1 ∧ |(dirDelta d₀).2| ≤ 1 := by fin_cases d₀ <;> decide
    have hu'x1 : D ≤ u'.1.val := by have := (abs_le.mp hd0.1).1; omega
    have hu'x2 : u'.1.val + D < M := by have := (abs_le.mp hd0.1).2; omega
    have hu'y1 : D ≤ u'.2.val := by have := (abs_le.mp hd0.2).1; omega
    have hu'y2 : u'.2.val + D < M := by have := (abs_le.mp hd0.2).2; omega
    obtain ⟨S', hS', dirs', hS'_ge, hwalk'⟩ := ih t₁ (by omega) u' hu'x1 hu'x2 hu'y1 hu'y2 hdis_u'
    -- Prepend `t_rev := (⟨t₁, ht₁K⟩ : Fin K₀).rev` (strictly smaller than every element of `S'`)!
    let t_rev : Fin K₀ := (⟨t₁, ht₁K⟩ : Fin K₀).rev
    have ht_rev_val : t_rev.val = K₀ - 1 - t₁ := by
      simp only [t_rev, Fin.val_rev]; omega
    have ht_lt_S' : ∀ x ∈ S', t_rev < x := by
      intro x hx
      have hx' : x ∈ Set.range (S'.orderEmbOfFin hS') := by
        rw [Finset.range_orderEmbOfFin]; exact hx
      obtain ⟨j, rfl⟩ := hx'
      have hge := hS'_ge j
      show t_rev.val < (S'.orderEmbOfFin hS' j).val
      rw [ht_rev_val]; omega
    obtain ⟨hS, hemb0, hemb_succ⟩ := orderEmbOfFin_insert_lt hS' ht_lt_S'
    let dirs : Fin (D + 1) → Fin 4 := Fin.cons d₀ dirs'
    refine ⟨insert t_rev S', hS, dirs, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => rw [hemb0]; omega
      | succ i => rw [hemb_succ i]; have := hS'_ge i; omega
    · intro i
      cases i using Fin.cases with
      | zero =>
        refine ⟨u, rfl, ?_⟩
        rw [hemb0]
        simpa [t_rev, Fin.rev_rev] using hring
      | succ i =>
        rw [hemb_succ i]
        obtain ⟨w', hw'_walk, hw'_ring⟩ := hwalk' i
        have hlen1 : ((List.ofFn dirs).take (i.val + 1)).length = i.val + 1 := by simp
        have hlen2 : ((List.ofFn dirs').take i.val).length = i.val := by simp
        obtain ⟨w1, hw1, hw1x, hw1y⟩ := walkVertex_boxGraph_interior u
          ((List.ofFn dirs).take (i.val + 1)) (by omega) (by omega) (by omega) (by omega)
        obtain ⟨w2, hw2, hw2x, hw2y⟩ := walkVertex_boxGraph_interior u'
          ((List.ofFn dirs').take i.val) (by omega) (by omega) (by omega) (by omega)
        have htake_eq : (List.ofFn dirs).take (i.val + 1) = d₀ :: (List.ofFn dirs').take i.val := by
          simp [dirs, List.ofFn_succ]
        rw [htake_eq, List.map_cons, List.sum_cons] at hw1x hw1y
        have hw1_eq_w2 : w1 = w2 := by
          ext <;> omega
        have hw2_eq_w' : w2 = w' := Option.some.inj (hw2.symm.trans hw'_walk)
        exact ⟨w1, hw1, by rwa [hw1_eq_w2, hw2_eq_w']⟩

/-! ## 6. Embedding tiles inside `Box (2*L + 1)` and proving `localApproxSpec_of_H` -/

/-- `embedBox` preserves all internal neighbors of `boxGraph (2*L + 1)` into `torusGraph n`. -/
lemma embedBox_nbr (n L : ℕ) (v : Site n) (hL : 2 * L + 1 ≤ n + 3)
    (u w : Fin (2 * L + 1) × Fin (2 * L + 1)) (d : Fin 4)
    (h : (boxGraph (2 * L + 1)).nbr u d = some w) :
    (torusGraph n).nbr (embedBox n L v u) d = some (embedBox n L v w) := by
  have hm : 0 < n + 3 := by omega
  have hLmod : L % (n + 3) = L := Nat.mod_eq_of_lt (by omega)
  have add_one_mod : ∀ a b : ℕ,
      (⟨(a + (b + 1)) % (n + 3), Nat.mod_lt _ hm⟩ : Fin (n + 3)) =
      ⟨(a + b) % (n + 3), Nat.mod_lt _ hm⟩ + 1 := by
    intro a b
    ext
    have h1 : (1 : Fin (n + 3)).val = 1 := by
      rw [Fin.val_one' (n := n + 3)]; exact Nat.mod_eq_of_lt (by omega)
    rw [Fin.val_add, h1]
    simp only [Nat.mod_add_mod, Nat.add_assoc]
  have sub_one_mod : ∀ a b : ℕ, 1 ≤ b →
      (⟨(a + (b - 1)) % (n + 3), Nat.mod_lt _ hm⟩ : Fin (n + 3)) =
      ⟨(a + b) % (n + 3), Nat.mod_lt _ hm⟩ - 1 := by
    intro a b hb
    have h1 := add_one_mod a (b - 1)
    rw [show b - 1 + 1 = b by omega] at h1
    exact eq_sub_of_add_eq h1.symm
  fin_cases d <;> unfold boxGraph at h <;> dsimp only at h <;> split_ifs at h with hc <;> cases h
  · -- d = 0: +x
    unfold torusGraph; dsimp only; congr 1
    refine Prod.ext ?_ rfl
    have heq := add_one_mod (v.1.val + (n + 3) - L) u.1.val
    apply Fin.ext
    have h1 : (embedBox n L v u + (1, 0)).1.val = ((embedBox n L v u).1 + 1).val := rfl
    have heq1 : (embedBox n L v u).1 = ⟨(v.1.val + (n + 3) - L + u.1.val) % (n + 3), Nat.mod_lt _ hm⟩ := by
      ext; simp only [embedBox, hLmod]; congr 1; omega
    have heq2 : (embedBox n L v (⟨u.1.val + 1, hc⟩, u.2)).1 =
        ⟨(v.1.val + (n + 3) - L + (u.1.val + 1)) % (n + 3), Nat.mod_lt _ hm⟩ := by
      ext; simp only [embedBox, hLmod]; congr 1; omega
    rw [heq1, heq2]; exact congrArg Fin.val heq.symm
  · -- d = 1: -x
    unfold torusGraph; dsimp only; congr 1
    refine Prod.ext ?_ rfl
    have heq := sub_one_mod (v.1.val + (n + 3) - L) u.1.val (by omega)
    have heq1 : (embedBox n L v u).1 = ⟨(v.1.val + (n + 3) - L + u.1.val) % (n + 3), Nat.mod_lt _ hm⟩ := by
      ext; simp only [embedBox, hLmod]; congr 1; omega
    have heq2 : (embedBox n L v (⟨u.1.val - 1, by omega⟩, u.2)).1 =
        ⟨(v.1.val + (n + 3) - L + (u.1.val - 1)) % (n + 3), Nat.mod_lt _ hm⟩ := by
      ext; simp only [embedBox, hLmod]; congr 1; omega
    rw [heq1, heq2]; exact heq.symm
  · -- d = 2: +y
    unfold torusGraph; dsimp only; congr 1
    refine Prod.ext rfl ?_
    have heq := add_one_mod (v.2.val + (n + 3) - L) u.2.val
    have heq1 : (embedBox n L v u).2 = ⟨(v.2.val + (n + 3) - L + u.2.val) % (n + 3), Nat.mod_lt _ hm⟩ := by
      ext; simp only [embedBox, hLmod]; congr 1; omega
    have heq2 : (embedBox n L v (u.1, ⟨u.2.val + 1, hc⟩)).2 =
        ⟨(v.2.val + (n + 3) - L + (u.2.val + 1)) % (n + 3), Nat.mod_lt _ hm⟩ := by
      ext; simp only [embedBox, hLmod]; congr 1; omega
    rw [heq1, heq2]; exact heq.symm
  · -- d = 3: -y
    unfold torusGraph; dsimp only; congr 1
    refine Prod.ext rfl ?_
    have heq := sub_one_mod (v.2.val + (n + 3) - L) u.2.val (by omega)
    have heq1 : (embedBox n L v u).2 = ⟨(v.2.val + (n + 3) - L + u.2.val) % (n + 3), Nat.mod_lt _ hm⟩ := by
      ext; simp only [embedBox, hLmod]; congr 1; omega
    have heq2 : (embedBox n L v (u.1, ⟨u.2.val - 1, by omega⟩)).2 =
        ⟨(v.2.val + (n + 3) - L + (u.2.val - 1)) % (n + 3), Nat.mod_lt _ hm⟩ := by
      ext; simp only [embedBox, hLmod]; congr 1; omega
    rw [heq1, heq2]; exact heq.symm

/-- `embedBox` is injective whenever `2 * L + 1 ≤ n + 3`. -/
lemma embedBox_injective (n L : ℕ) (v : Site n) (hL : 2 * L + 1 ≤ n + 3) :
    Function.Injective (embedBox n L v) := by
  have hLmod : L % (n + 3) = L := Nat.mod_eq_of_lt (by omega)
  intro a b hab
  unfold embedBox at hab
  have hx := congrArg (fun p : Site n => p.1.val) hab
  have hy := congrArg (fun p : Site n => p.2.val) hab
  dsimp only at hx hy
  rw [hLmod] at hx hy
  have mod_inj : ∀ c x y : ℕ, x < 2 * L + 1 → y < 2 * L + 1 →
      (c + x) % (n + 3) = (c + y) % (n + 3) → x = y := by
    intro c x y hxlt hylt hmod
    have hd1 : (c + x) % (n + 3) = (c % (n + 3) + x) % (n + 3) := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : x < n + 3)]
    have hd2 : (c + y) % (n + 3) = (c % (n + 3) + y) % (n + 3) := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : y < n + 3)]
    rw [hd1, hd2] at hmod
    have hc : c % (n + 3) < n + 3 := Nat.mod_lt c (by omega)
    by_cases h1 : c % (n + 3) + x < n + 3 <;> by_cases h2 : c % (n + 3) + y < n + 3
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod; omega
    · have hge2 : n + 3 ≤ c % (n + 3) + y := by omega
      have hsub : c % (n + 3) + y - (n + 3) < n + 3 := by omega
      rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod hge2, Nat.mod_eq_of_lt hsub] at hmod
      omega
    · have hge1 : n + 3 ≤ c % (n + 3) + x := by omega
      have hsub : c % (n + 3) + x - (n + 3) < n + 3 := by omega
      rw [Nat.mod_eq_sub_mod hge1, Nat.mod_eq_of_lt hsub, Nat.mod_eq_of_lt h2] at hmod
      omega
    · have hge1 : n + 3 ≤ c % (n + 3) + x := by omega
      have hge2 : n + 3 ≤ c % (n + 3) + y := by omega
      have hsub1 : c % (n + 3) + x - (n + 3) < n + 3 := by omega
      have hsub2 : c % (n + 3) + y - (n + 3) < n + 3 := by omega
      rw [Nat.mod_eq_sub_mod hge1, Nat.mod_eq_of_lt hsub1,
          Nat.mod_eq_sub_mod hge2, Nat.mod_eq_of_lt hsub2] at hmod
      omega
  have ha1 : v.1.val + a.1.val + (n + 3) - L = (v.1.val + (n + 3) - L) + a.1.val := by omega
  have hb1 : v.1.val + b.1.val + (n + 3) - L = (v.1.val + (n + 3) - L) + b.1.val := by omega
  have ha2 : v.2.val + a.2.val + (n + 3) - L = (v.2.val + (n + 3) - L) + a.2.val := by omega
  have hb2 : v.2.val + b.2.val + (n + 3) - L = (v.2.val + (n + 3) - L) + b.2.val := by omega
  rw [ha1, hb1] at hx
  rw [ha2, hb2] at hy
  ext
  · exact mod_inj _ a.1.val b.1.val a.1.isLt b.1.isLt hx
  · exact mod_inj _ a.2.val b.2.val a.2.isLt b.2.isLt hy

lemma int_mul_natAbs_bounds (z : ℤ) (r : ℕ) :
    -((z.natAbs * r : ℕ) : ℤ) ≤ z * (r : ℤ) ∧ z * (r : ℤ) ≤ ((z.natAbs * r : ℕ) : ℤ) := by
  push_cast
  have hr : (0 : ℤ) ≤ (r : ℤ) := Nat.cast_nonneg r
  have h1 := neg_abs_le z
  have h2 := le_abs_self z
  exact ⟨by nlinarith, by nlinarith⟩

/-- Embed the `2r × 2r` test square of tile `(a, b)` into `Box (2*L + 1)` (valid when
`(max(|a|, |b|) + 1) * r ≤ L`). -/
def tileBoxEmb (r L : ℕ) (τ : Step) (hτ : (max τ.1.natAbs τ.2.natAbs + 1) * r ≤ L)
    (u : Fin (2 * r) × Fin (2 * r)) : Fin (2 * L + 1) × Fin (2 * L + 1) :=
  let ox : ℕ := ((L : ℤ) + τ.1 * (r : ℤ) - (r : ℤ) + (u.1.val : ℤ)).toNat
  let oy : ℕ := ((L : ℤ) + τ.2 * (r : ℤ) - (r : ℤ) + (u.2.val : ℤ)).toNat
  (⟨ox, by
      have ha : τ.1.natAbs * r + r ≤ L := by
        have := le_max_left τ.1.natAbs τ.2.natAbs; nlinarith
      have hba := int_mul_natAbs_bounds τ.1 r
      have hu1 := u.1.isLt
      have hhi : (L : ℤ) + τ.1 * (r : ℤ) - (r : ℤ) + (u.1.val : ℤ) < 2 * L + 1 := by omega
      have hlo : 0 ≤ (L : ℤ) + τ.1 * (r : ℤ) - (r : ℤ) + (u.1.val : ℤ) := by omega
      omega⟩,
   ⟨oy, by
      have hb : τ.2.natAbs * r + r ≤ L := by
        have := le_max_right τ.1.natAbs τ.2.natAbs; nlinarith
      have hbb := int_mul_natAbs_bounds τ.2 r
      have hu2 := u.2.isLt
      have hhi : (L : ℤ) + τ.2 * (r : ℤ) - (r : ℤ) + (u.2.val : ℤ) < 2 * L + 1 := by omega
      have hlo : 0 ≤ (L : ℤ) + τ.2 * (r : ℤ) - (r : ℤ) + (u.2.val : ℤ) := by omega
      omega⟩)

lemma tileBoxEmb_val (r L : ℕ) (τ : Step) (hτ : (max τ.1.natAbs τ.2.natAbs + 1) * r ≤ L)
    (u : Fin (2 * r) × Fin (2 * r)) :
    ((tileBoxEmb r L τ hτ u).1.val : ℤ) = (L : ℤ) + τ.1 * (r : ℤ) - (r : ℤ) + (u.1.val : ℤ) ∧
    ((tileBoxEmb r L τ hτ u).2.val : ℤ) = (L : ℤ) + τ.2 * (r : ℤ) - (r : ℤ) + (u.2.val : ℤ) := by
  have ha : τ.1.natAbs * r + r ≤ L := by have := le_max_left τ.1.natAbs τ.2.natAbs; nlinarith
  have hb : τ.2.natAbs * r + r ≤ L := by have := le_max_right τ.1.natAbs τ.2.natAbs; nlinarith
  have hba := int_mul_natAbs_bounds τ.1 r
  have hbb := int_mul_natAbs_bounds τ.2 r
  unfold tileBoxEmb
  constructor <;> dsimp only <;> omega

lemma tileBoxEmb_injective (r L : ℕ) (τ : Step) (hτ : (max τ.1.natAbs τ.2.natAbs + 1) * r ≤ L) :
    Function.Injective (tileBoxEmb r L τ hτ) := by
  intro a b hab
  have ha := tileBoxEmb_val r L τ hτ a
  have hb := tileBoxEmb_val r L τ hτ b
  have h1 := congrArg (fun p : Fin (2 * L + 1) × Fin (2 * L + 1) => (p.1.val : ℤ)) hab
  have h2 := congrArg (fun p : Fin (2 * L + 1) × Fin (2 * L + 1) => (p.2.val : ℤ)) hab
  ext <;> omega

lemma tileBoxEmb_disjoint (r L : ℕ) (τ₁ τ₂ : Step)
    (h1 : (max τ₁.1.natAbs τ₁.2.natAbs + 1) * r ≤ L)
    (h2 : (max τ₂.1.natAbs τ₂.2.natAbs + 1) * r ≤ L)
    (hout : outside (τ₂.1 - τ₁.1) (τ₂.2 - τ₁.2))
    (a b : Fin (2 * r) × Fin (2 * r)) :
    tileBoxEmb r L τ₁ h1 a ≠ tileBoxEmb r L τ₂ h2 b := by
  intro heq
  have ha := tileBoxEmb_val r L τ₁ h1 a
  have hb := tileBoxEmb_val r L τ₂ h2 b
  have hx := congrArg (fun p : Fin (2 * L + 1) × Fin (2 * L + 1) => (p.1.val : ℤ)) heq
  have hy := congrArg (fun p : Fin (2 * L + 1) × Fin (2 * L + 1) => (p.2.val : ℤ)) heq
  have ha1 := a.1.isLt; have ha2 := a.2.isLt
  have hb1 := b.1.isLt; have hb2 := b.2.isLt
  unfold outside at hout
  rcases hout with h | h | h | h
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith

lemma tileBoxEmb_nbr (r L : ℕ) (τ : Step) (hτ : (max τ.1.natAbs τ.2.natAbs + 1) * r ≤ L)
    (u w : Fin (2 * r) × Fin (2 * r)) (d : Fin 4)
    (h : (boxGraph (2 * r)).nbr u d = some w) :
    (boxGraph (2 * L + 1)).nbr (tileBoxEmb r L τ hτ u) d = some (tileBoxEmb r L τ hτ w) := by
  have hu := tileBoxEmb_val r L τ hτ u
  have hw := tileBoxEmb_val r L τ hτ w
  rcases hu with ⟨hu1, hu2⟩
  rcases hw with ⟨hw1, hw2⟩
  have hba := int_mul_natAbs_bounds τ.1 r
  have hbb := int_mul_natAbs_bounds τ.2 r
  have ha : τ.1.natAbs * r + r ≤ L := by have := le_max_left τ.1.natAbs τ.2.natAbs; nlinarith
  have hb : τ.2.natAbs * r + r ≤ L := by have := le_max_right τ.1.natAbs τ.2.natAbs; nlinarith
  have hu1lt := u.1.isLt; have hu2lt := u.2.isLt
  have hw1lt := w.1.isLt; have hw2lt := w.2.isLt
  fin_cases d <;> unfold boxGraph at h ⊢ <;> dsimp only at h ⊢ <;> split_ifs at h with hc <;> cases h
  · rw [dif_pos (by omega)]; congr 1; ext <;> dsimp only at hw1 hw2 ⊢ <;> omega
  · rw [dif_pos (by omega)]; congr 1; ext <;> dsimp only at hw1 hw2 ⊢ <;> omega
  · rw [dif_pos (by omega)]; congr 1; ext <;> dsimp only at hw1 hw2 ⊢ <;> omega
  · rw [dif_pos (by omega)]; congr 1; ext <;> dsimp only at hw1 hw2 ⊢ <;> omega

/-- Elementary factorial bound: for any `M ≥ 0` and `D : ℕ`, `M^D / D! ≤ exp(2*M) * (1/2)^D`. -/
lemma pow_div_factorial_le_exp_half (M : ℝ) (hM : 0 ≤ M) (D : ℕ) :
    M ^ D / (Nat.factorial D : ℝ) ≤ Real.exp (2 * M) * (1 / 2 : ℝ) ^ D := by
  have h1 : (2 * M) ^ D / (Nat.factorial D : ℝ) ≤ Real.exp (2 * M) := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * M) (D + 1)
    have hmem : D ∈ Finset.range (D + 1) := Finset.mem_range.mpr (Nat.lt_succ_self D)
    have hle : (2 * M) ^ D / (Nat.factorial D : ℝ) ≤
        ∑ i ∈ Finset.range (D + 1), (2 * M) ^ i / (Nat.factorial i : ℝ) :=
      Finset.single_le_sum (f := fun i => (2 * M) ^ i / (Nat.factorial i : ℝ))
        (fun i _ => by positivity) hmem
    exact hle.trans hsum
  have hpow : M ^ D = (2 * M) ^ D * (1 / 2 : ℝ) ^ D := by
    rw [← mul_pow]; congr 1; ring
  rw [hpow, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right h1 (by positivity)

/-- Polynomial-vs-exponential bound: `(2*L + 1)^2 * (1/2)^(L/2) ≤ 2048 * exp (-(log 2 / 4) * L)`. -/
lemma poly_mul_half_le_exp (L : ℕ) :
    ((2 * (L : ℝ) + 1) ^ 2) * (1 / 2 : ℝ) ^ (L / 2) ≤
      2048 * Real.exp (-(Real.log 2 / 4) * (L : ℝ)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hhalf : (1 / 2 : ℝ) ^ (L / 2) ≤ 2 * Real.exp (-(Real.log 2 / 2) * (L : ℝ)) := by
    have h1 : (1 / 2 : ℝ) ^ (L / 2) = Real.exp (-(Real.log 2) * ((L / 2 : ℕ) : ℝ)) := by
      rw [show -(Real.log 2) * ((L / 2 : ℕ) : ℝ) = ((L / 2 : ℕ) : ℝ) * (-Real.log 2) by ring,
          Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
    have h2 : (2 : ℝ) * Real.exp (-(Real.log 2 / 2) * (L : ℝ)) =
        Real.exp (Real.log 2 - (Real.log 2 / 2) * (L : ℝ)) := by
      rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2),
          show -(Real.log 2 / 2) * (L : ℝ) = -((Real.log 2 / 2) * (L : ℝ)) by ring,
          Real.exp_neg, ← div_eq_mul_inv]
    rw [h1, h2]
    apply Real.exp_le_exp.mpr
    have hdiv : (L : ℝ) ≤ 2 * ((L / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (show L ≤ 2 * (L / 2) + 1 by omega)
    nlinarith
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    rw [← Real.exp_le_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    have he : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  -- Use `1 + x ≤ exp x` at `x = (log 2 / 8) * L ≥ L / 16`:
  -- `2*L + 1 ≤ 32 * (1 + L/16) ≤ 32 * exp((log 2 / 8) * L)`, so `(2*L+1)^2 ≤ 1024 * exp((log 2 / 4) * L)`!
  have hlin : (2 * (L : ℝ) + 1) ≤ 32 * Real.exp ((Real.log 2 / 8) * (L : ℝ)) := by
    have h1 := Real.add_one_le_exp ((Real.log 2 / 8) * (L : ℝ))
    have h2 : (L : ℝ) / 16 ≤ (Real.log 2 / 8) * (L : ℝ) := by nlinarith
    linarith
  have hsq : (2 * (L : ℝ) + 1) ^ 2 ≤ 1024 * Real.exp ((Real.log 2 / 4) * (L : ℝ)) := by
    have h0 : 0 ≤ 2 * (L : ℝ) + 1 := by positivity
    have hpow := pow_le_pow_left₀ h0 hlin 2
    have hexp2 : (Real.exp ((Real.log 2 / 8) * (L : ℝ))) ^ 2 = Real.exp ((Real.log 2 / 4) * (L : ℝ)) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [mul_pow, hexp2] at hpow
    linarith
  calc
    (2 * (L : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ (L / 2)
        ≤ (1024 * Real.exp ((Real.log 2 / 4) * (L : ℝ))) *
          (2 * Real.exp (-(Real.log 2 / 2) * (L : ℝ))) :=
          mul_le_mul hsq hhalf (by positivity) (by positivity)
    _ = 2048 * (Real.exp ((Real.log 2 / 4) * (L : ℝ)) * Real.exp (-(Real.log 2 / 2) * (L : ℝ))) := by
          ring
    _ = 2048 * Real.exp (-(Real.log 2 / 4) * (L : ℝ)) := by
          rw [← Real.exp_add]; congr 2; ring

/-- **Master Theorem of `TilePercolation.lean`**: Hypothesis (H) implies `LocalApproxSpec`! -/
noncomputable def localApproxSpec_of_H (H : HypH) : LocalApproxSpec := by
  -- Use `b' = max H.b (1/18)` so `0 < b'` and `9 * b' < 1` cleanly.
  let b' : ℝ := max H.b (1 / 18)
  have hb'_pos : 0 < b' := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hb'_ge : H.b ≤ b' := le_max_left _ _
  have hb'_9 : 9 * b' < 1 := by
    unfold b'
    rcases max_cases H.b (1 / 18 : ℝ) with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; exact H.hb9
    · rw [h]; norm_num
  have hlog9b : Real.log (9 * b') < 0 := Real.log_neg (by positivity) hb'_9
  let c₁ : ℝ := -Real.log (9 * b') / (16 * (H.r : ℝ))
  have hc₁ : 0 < c₁ := by
    dsimp only [c₁]
    have hrpos : (0 : ℝ) < 16 * (H.r : ℝ) := by
      have := H.hr_ge; positivity
    exact div_pos (neg_pos.mpr hlog9b) hrpos
  let c : ℝ := min c₁ (Real.log 2 / 4)
  have hc : 0 < c := lt_min hc₁ (div_pos (Real.log_pos (by norm_num)) (by norm_num))
  -- Explicit constants `C_A`, `C_B`, `C`
  let C_A : ℝ := (12 / 9 : ℝ) * b' * Real.exp (-Real.log (9 * b'))
  let C_B : ℝ := 2048 * Real.exp (8 * (H.T₀ + 1))
  let C : ℝ := max (C_A + C_B) (Real.exp (c * (12 * (H.r : ℝ))))
  have hC : 0 < C := lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)
  refine ⟨C, c, H.p₀, H.T₀, hC, hc, H.hp₀, H.hp₀_le, H.hT₀, ?_⟩
  intro n L h4L v p hp0 hp_le K hKp
  have hp1 : p ≤ 1 := hp_le.trans H.hp₀_le
  -- Case 1: Small `L < 12 * H.r`: probability ≤ 1 ≤ C * exp(-c * L)
  by_cases hL_small : L < 12 * H.r
  · have hle1 : (∑ s : State n, ∑ ω : Fin K → Site n → Bool,
        torusWeight n p K s ω *
          (if execFin (torusGraph n) false s ω v ≠ localFinal n L K v s ω then 1 else 0)) ≤ 1 := by
      calc
        _ ≤ ∑ s : State n, ∑ ω : Fin K → Site n → Bool, torusWeight n p K s ω := by
          apply Finset.sum_le_sum; intro s _
          apply Finset.sum_le_sum; intro ω _
          have hw := torusWeight_nonneg n hp0.le hp1 K s ω
          split_ifs <;> linarith
        _ = 1 := sum_torusWeight_eq_one n p K
    have hCge : 1 ≤ C * Real.exp (-c * (L : ℝ)) := by
      have h1 : Real.exp (c * (12 * (H.r : ℝ))) ≤ C := le_max_right _ _
      calc
        (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
        _ ≤ Real.exp (c * (12 * (H.r : ℝ)) + (-c * (L : ℝ))) := by
          apply Real.exp_le_exp.mpr
          have hLr : (L : ℝ) ≤ 12 * (H.r : ℝ) := by exact_mod_cast hL_small.le
          nlinarith
        _ = Real.exp (c * (12 * (H.r : ℝ))) * Real.exp (-c * (L : ℝ)) := Real.exp_add _ _
        _ ≤ C * Real.exp (-c * (L : ℝ)) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    exact hle1.trans hCge
  -- Case 2: Large `L ≥ 12 * H.r`
  push Not at hL_small
  let K₀ : ℕ := Nat.ceil (H.T₀ / p)
  have hK₀_le : K₀ ≤ K := by
    exact Nat.ceil_le.mpr ((div_le_iff₀ hp0).mpr hKp)
  have hK₀p_le : (K₀ : ℝ) * p ≤ H.T₀ + 1 := by
    have hT0 := H.hT₀
    have hlt : (K₀ : ℝ) < H.T₀ / p + 1 := Nat.ceil_lt_add_one (by positivity)
    have hmul : (K₀ : ℝ) * p < (H.T₀ / p + 1) * p := mul_lt_mul_of_pos_right hlt hp0
    rw [add_mul, div_mul_cancel₀ _ hp0.ne', one_mul] at hmul
    linarith
  let R : ℕ := L / (4 * H.r)
  have hR_ge3 : 3 ≤ R := by
    dsimp only [R]
    have hrpos : 0 < 4 * H.r := by have := H.hr_ge; omega
    exact (Nat.le_div_iff_mul_le hrpos).mpr (by omega)
  have hR_ge : 2 ≤ R := by omega
  have hRr_le : (R + 1) * H.r ≤ L / 2 := by
    have h1 : R * (4 * H.r) ≤ L := Nat.div_mul_le_self L (4 * H.r)
    have hr := H.hr_ge
    have h2 : 2 * ((R + 1) * H.r) ≤ L := by nlinarith
    omega
  have hR_emb : ∀ τ : Step, max τ.1.natAbs τ.2.natAbs ≤ R →
      (max τ.1.natAbs τ.2.natAbs + 1) * H.r ≤ L := by
    intro τ hτ
    have := Nat.mul_le_mul_right H.r (Nat.add_le_add_right hτ 1)
    omega
  -- Define tile predicate `goodTile s ω τ` on `State n × (Fin K → Site n → Bool)` for `max |τ| ≤ R`
  let φB := embedBox n L v
  have h2L : 2 * L + 1 ≤ n + 3 := by omega
  let tileGood (s : State n) (ω : Fin K → Site n → Bool) (τ : Step) : Prop :=
    ∃ hτ : (max τ.1.natAbs τ.2.natAbs + 1) * H.r ≤ L,
      isGoodBox H.r K₀
        (fun u => s (φB (tileBoxEmb H.r L τ hτ u)))
        (fun t u => ω ⟨t.val, by omega⟩ (φB (tileBoxEmb H.r L τ hτ u)))
  -- Event A: there exists a 4-connected path of bad tiles from `(0, 0)` to `max |τ| = R`
  let evA (s : State n) (ω : Fin K → Site n → Bool) : Prop :=
    ∃ (m : ℕ) (hm : 0 < m) (g : Fin m → Step),
      g ⟨0, hm⟩ = (0, 0) ∧
      (∀ i : ℕ, (hi : i + 1 < m) → adj4 (g ⟨i, by omega⟩) (g ⟨i + 1, hi⟩)) ∧
      (∀ i : Fin m, max (g i).1.natAbs (g i).2.natAbs ≤ R ∧ ¬ tileGood s ω (g i)) ∧
      (R : ℤ) ≤ max (g ⟨m - 1, by omega⟩).1.natAbs (g ⟨m - 1, by omega⟩).2.natAbs
  -- Event B: there exists an inner site `u` of `Box (2*L + 1)` with a backward chronological path
  -- of length `D = L / 2` in `ω|_{0..K₀}`
  let D : ℕ := L / 2
  let inInner (u : Fin (2 * L + 1) × Fin (2 * L + 1)) : Prop :=
    D ≤ u.1.val ∧ u.1.val + D < 2 * L + 1 ∧ D ≤ u.2.val ∧ u.2.val + D < 2 * L + 1
  let evB (ω : Fin K → Site n → Bool) : Prop :=
    ∃ u : Fin (2 * L + 1) × Fin (2 * L + 1), inInner u ∧
      HasChronoPath (boxGraph (2 * L + 1)) K₀ D
        (fun t w => ω ⟨t.rev.val, by omega⟩ (φB w)) u
  -- Deterministic containment: `disagree → evA ∨ evB`!
  have hdet : ∀ (s : State n) (ω : Fin K → Site n → Bool),
      execFin (torusGraph n) false s ω v ≠ localFinal n L K v s ω →
      evA s ω ∨ evB ω := by
    intro s ω hdis
    by_contra hnot
    push Not at hnot
    obtain ⟨hnoA, hnoB⟩ := hnot
    let ω₀ : Fin K₀ → Site n → Bool := fun t => ω ⟨t.val, by omega⟩
    let sB := fun w => s (φB w)
    let ωB : Fin K → Fin (2 * L + 1) × Fin (2 * L + 1) → Bool := fun t w => ω t (φB w)
    -- Step A: By `¬ evB`, at tick `K₀` the torus and `Box (2*L + 1)` agree on every `u` with `inInner u`!
    have hagree_K₀ : ∀ u : Fin (2 * L + 1) × Fin (2 * L + 1), inInner u →
        graphTraj (torusGraph n) false s ω K₀ (φB u) =
        graphTraj (boxGraph (2 * L + 1)) false sB ωB K₀ u := by
      intro u hu
      by_contra hne
      rw [graphTraj_eq_execFin_prefix _ _ _ hK₀_le, graphTraj_eq_execFin_prefix _ _ _ hK₀_le] at hne
      rw [← graphTraj_end, ← graphTraj_end] at hne
      obtain ⟨S, hS, dirs, _, hwalk⟩ := disagree_implies_rev_chrono (torusGraph n) false false
        (2 * L + 1) K₀ φB (embedBox_nbr n L v h2L) s ω₀ D K₀ le_rfl u hu.1 hu.2.1 hu.2.2.1 hu.2.2.2 hne
      exact hnoB ⟨u, hu, S, hS, dirs, hwalk⟩
    -- Step B: For any tile `τ` with `tileGood s ω τ`, BOTH torus and `Box (2*L + 1)` agree on
    -- every central site of `τ` for ALL `t ∈ [K₀, K]`!
    have hgood_agree : ∀ (τ : Step) (hgood : tileGood s ω τ)
        (u : Fin (2 * H.r) × Fin (2 * H.r)) (hu : inCenter H.r u)
        {t : ℕ} (ht1 : K₀ ≤ t) (ht2 : t ≤ K),
        graphTraj (torusGraph n) false s ω t (φB (tileBoxEmb H.r L τ hgood.1 u)) =
        graphTraj (boxGraph (2 * L + 1)) false sB ωB t (tileBoxEmb H.r L τ hgood.1 u) := by
      intro τ ⟨hτ, hgb⟩ u hu t ht1 ht2
      have hmapB : ∀ a b d, (boxGraph (2 * H.r)).nbr a d = some b →
          (boxGraph (2 * L + 1)).nbr (tileBoxEmb H.r L τ hτ a) d = some (tileBoxEmb H.r L τ hτ b) :=
        tileBoxEmb_nbr H.r L τ hτ
      have hmapT : ∀ a b d, (boxGraph (2 * H.r)).nbr a d = some b →
          (torusGraph n).nbr (φB (tileBoxEmb H.r L τ hτ a)) d = some (φB (tileBoxEmb H.r L τ hτ b)) :=
        fun a b d h => embedBox_nbr n L v h2L _ _ d (hmapB a b d h)
      have h1 := goodBox_permanent (torusGraph n) false H.r K₀ K hK₀_le
        (fun w => φB (tileBoxEmb H.r L τ hτ w)) hmapT s ω hgb ht1 ht2 hu
      have h2 := goodBox_permanent (boxGraph (2 * L + 1)) false H.r K₀ K hK₀_le
        (tileBoxEmb H.r L τ hτ) hmapB sB ωB hgb ht1 ht2 hu
      exact h1.trans h2.symm
    -- Step C: Define `tileOf w` mapping every site `w` in the inner region to its unique tile `τ`,
    -- and `BadReach τ` = reachable from `(0, 0)` by a 4-connected path of bad tiles in `[-R, R]²`.
    -- Show every tile center site in `BadReach` agrees at all `t ∈ [K₀, K]`!
    let BadReach (τ : Step) : Prop :=
      ∃ (m : ℕ) (hm : 0 < m) (g : Fin m → Step),
        g ⟨0, hm⟩ = (0, 0) ∧ g ⟨m - 1, by omega⟩ = τ ∧
        (∀ i : ℕ, (hi : i + 1 < m) → adj4 (g ⟨i, by omega⟩) (g ⟨i + 1, hi⟩)) ∧
        (∀ i : Fin m, max (g i).1.natAbs (g i).2.natAbs ≤ R ∧ ¬ tileGood s ω (g i))
    have hbad_lt : ∀ τ, BadReach τ → max τ.1.natAbs τ.2.natAbs < R := by
      intro τ ⟨m, hm, g, h0, hend, hst, hbd⟩
      have hle := (hbd ⟨m - 1, by omega⟩).1
      rw [hend] at hle
      by_contra hnotlt
      have heq : (R : ℤ) ≤ max τ.1.natAbs τ.2.natAbs := by omega
      exact hnoA ⟨m, hm, g, h0, hst, hbd, by rwa [hend]⟩
    -- Coordinate characterization of `tileCenter`: `w` belongs to tile `τ` iff
    -- `(w.1 - L) ∈ [τ.1 * r - r/2, τ.1 * r + r/2)` and same for `w.2`.
    let inTile (τ : Step) (w : Fin (2 * L + 1) × Fin (2 * L + 1)) : Prop :=
      τ.1 * (H.r : ℤ) - (H.r / 2 : ℕ) ≤ (w.1.val : ℤ) - (L : ℤ) ∧
      (w.1.val : ℤ) - (L : ℤ) < τ.1 * (H.r : ℤ) + (H.r / 2 : ℕ) ∧
      τ.2 * (H.r : ℤ) - (H.r / 2 : ℕ) ≤ (w.2.val : ℤ) - (L : ℤ) ∧
      (w.2.val : ℤ) - (L : ℤ) < τ.2 * (H.r : ℤ) + (H.r / 2 : ℕ)
    have hr_half : 2 * (H.r / 2) = H.r := by
      obtain ⟨k, hk⟩ := H.hr_even; omega
    -- Any site `w` with `inTile τ w` and `max |τ| ≤ R` is the `tileBoxEmb` image of a central site `u`!
    have hinTile_emb : ∀ (τ : Step) (hτ : (max τ.1.natAbs τ.2.natAbs + 1) * H.r ≤ L)
        (w : Fin (2 * L + 1) × Fin (2 * L + 1)), inTile τ w →
        ∃ u : Fin (2 * H.r) × Fin (2 * H.r), inCenter H.r u ∧ tileBoxEmb H.r L τ hτ u = w := by
      intro τ hτ w hw
      have ux_lt : ((w.1.val : ℤ) - (L : ℤ) - τ.1 * (H.r : ℤ) + (H.r : ℤ)).toNat < 2 * H.r := by
        unfold inTile at hw; omega
      have uy_lt : ((w.2.val : ℤ) - (L : ℤ) - τ.2 * (H.r : ℤ) + (H.r : ℤ)).toNat < 2 * H.r := by
        unfold inTile at hw; omega
      let u : Fin (2 * H.r) × Fin (2 * H.r) :=
        (⟨((w.1.val : ℤ) - (L : ℤ) - τ.1 * (H.r : ℤ) + (H.r : ℤ)).toNat, ux_lt⟩,
         ⟨((w.2.val : ℤ) - (L : ℤ) - τ.2 * (H.r : ℤ) + (H.r : ℤ)).toNat, uy_lt⟩)
      refine ⟨u, ?_, ?_⟩
      · unfold inTile at hw; unfold inCenter; dsimp only [u]; omega
      · have hv := tileBoxEmb_val H.r L τ hτ u
        unfold inTile at hw; dsimp only [u] at hv ⊢
        ext <;> omega
    -- Any site `w` with `inTile τ w` and `max |τ| ≤ R` lies in `inInner w`!
    have hinTile_inner : ∀ (τ : Step), max τ.1.natAbs τ.2.natAbs ≤ R →
        ∀ w, inTile τ w → inInner w := by
      intro τ hτ w hw
      have ha : τ.1.natAbs * H.r ≤ R * H.r := Nat.mul_le_mul_right H.r ((le_max_left _ _).trans hτ)
      have hb : τ.2.natAbs * H.r ≤ R * H.r := Nat.mul_le_mul_right H.r ((le_max_right _ _).trans hτ)
      have hba := int_mul_natAbs_bounds τ.1 H.r
      have hbb := int_mul_natAbs_bounds τ.2 H.r
      rcases hba with ⟨hba1, hba2⟩
      rcases hbb with ⟨hbb1, hbb2⟩
      have hRr' : R * H.r + H.r ≤ L / 2 := by nlinarith
      unfold inTile at hw
      unfold inInner
      dsimp only [D]
      omega
    -- Every neighbor `w'` of `w ∈ inTile τ` (with `max |τ| < R`) lies in `inTile τ'` for some
    -- `τ'` with `τ' = τ ∨ adj4 τ τ'` (hence `max |τ'| ≤ R`)!
    have hnbr_tile : ∀ (τ : Step), max τ.1.natAbs τ.2.natAbs < R →
        ∀ w, inTile τ w → ∀ (d : Fin 4) (w' : Fin (2 * L + 1) × Fin (2 * L + 1)),
        (boxGraph (2 * L + 1)).nbr w d = some w' →
        ∃ τ' : Step, (τ' = τ ∨ adj4 τ τ') ∧ inTile τ' w' := by
      intro τ hτ w hw d w' hnbr
      have hinner := hinTile_inner τ (le_of_lt hτ) w hw
      have hbd : 1 ≤ w.1.val ∧ w.1.val + 1 < 2 * L + 1 ∧ 1 ≤ w.2.val ∧ w.2.val + 1 < 2 * L + 1 := by
        unfold inInner at hinner; dsimp only [D] at hinner; have := H.hr_ge; omega
      have htxp : (τ.1 + 1) * (H.r : ℤ) = τ.1 * (H.r : ℤ) + (H.r : ℤ) := by ring
      have htxm : (τ.1 - 1) * (H.r : ℤ) = τ.1 * (H.r : ℤ) - (H.r : ℤ) := by ring
      have htyp : (τ.2 + 1) * (H.r : ℤ) = τ.2 * (H.r : ℤ) + (H.r : ℤ) := by ring
      have htym : (τ.2 - 1) * (H.r : ℤ) = τ.2 * (H.r : ℤ) - (H.r : ℤ) := by ring
      fin_cases d <;> unfold boxGraph at hnbr <;> dsimp only at hnbr <;> split_ifs at hnbr <;> cases hnbr
      · -- +x
        by_cases hcross : (w.1.val : ℤ) + 1 - (L : ℤ) < τ.1 * (H.r : ℤ) + (H.r / 2 : ℕ)
        · exact ⟨τ, Or.inl rfl, by unfold inTile at hw ⊢; dsimp only; omega⟩
        · exact ⟨(τ.1 + 1, τ.2), Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩), by unfold inTile at hw ⊢; dsimp only; omega⟩
      · -- -x
        by_cases hcross : τ.1 * (H.r : ℤ) - (H.r / 2 : ℕ) ≤ (w.1.val : ℤ) - 1 - (L : ℤ)
        · exact ⟨τ, Or.inl rfl, by unfold inTile at hw ⊢; dsimp only; omega⟩
        · exact ⟨(τ.1 - 1, τ.2), Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩), by unfold inTile at hw ⊢; dsimp only; omega⟩
      · -- +y
        by_cases hcross : (w.2.val : ℤ) + 1 - (L : ℤ) < τ.2 * (H.r : ℤ) + (H.r / 2 : ℕ)
        · exact ⟨τ, Or.inl rfl, by unfold inTile at hw ⊢; dsimp only; omega⟩
        · exact ⟨(τ.1, τ.2 + 1), Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩), by unfold inTile at hw ⊢; dsimp only; omega⟩
      · -- -y
        by_cases hcross : τ.2 * (H.r : ℤ) - (H.r / 2 : ℕ) ≤ (w.2.val : ℤ) - 1 - (L : ℤ)
        · exact ⟨τ, Or.inl rfl, by unfold inTile at hw ⊢; dsimp only; omega⟩
        · exact ⟨(τ.1, τ.2 - 1), Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩), by unfold inTile at hw ⊢; dsimp only; omega⟩
    -- Induction on `t ∈ [K₀, K]`: torus and `Box (2*L + 1)` agree on every `w` in any `BadReach` tile!
    have hbad_agree : ∀ t : ℕ, K₀ ≤ t → t ≤ K →
        ∀ τ : Step, BadReach τ → ∀ w, inTile τ w →
          graphTraj (torusGraph n) false s ω t (φB w) =
          graphTraj (boxGraph (2 * L + 1)) false sB ωB t w := by
      intro t ht1 ht2
      induction t with
      | zero =>
        intro τ hbr w hw
        have h0 : 0 = K₀ := by omega
        rw [h0]
        exact hagree_K₀ w (hinTile_inner τ (le_of_lt (hbad_lt τ hbr)) w hw)
      | succ t ih =>
        by_cases hbase : K₀ = t + 1
        · intro τ hbr w hw
          rw [← hbase]
          exact hagree_K₀ w (hinTile_inner τ (le_of_lt (hbad_lt τ hbr)) w hw)
        · have ht1' : K₀ ≤ t := by omega
          have ht_lt : t < K := by omega
          intro τ hbr w hw
          rw [graphTraj_succ (torusGraph n) false s ω ht_lt,
              graphTraj_succ (boxGraph (2 * L + 1)) false sB ωB ht_lt]
          unfold stepClocks
          dsimp only [ωB]
          split_ifs with hring
          · unfold voteG
            rw [ih ht1' (by omega) τ hbr w hw]
            have hread : ∀ d : Fin 4,
                readNbr (torusGraph n) false (graphTraj (torusGraph n) false s ω t) (φB w) d =
                readNbr (boxGraph (2 * L + 1)) false (graphTraj (boxGraph (2 * L + 1)) false sB ωB t) w d := by
              intro d
              have hinner := hinTile_inner τ (le_of_lt (hbad_lt τ hbr)) w hw
              have hbd : 1 ≤ w.1.val ∧ w.1.val + 1 < 2 * L + 1 ∧ 1 ≤ w.2.val ∧ w.2.val + 1 < 2 * L + 1 := by
                unfold inInner at hinner; dsimp only [D] at hinner; have := H.hr_ge; omega
              obtain ⟨w', hw', _, _⟩ := walkVertex_boxGraph_interior w [d] (by simp; omega)
                (by simp; omega) (by simp; omega) (by simp; omega)
              simp only [walkVertex, Option.bind_some] at hw'
              unfold readNbr
              rw [hw', embedBox_nbr n L v h2L w w' d hw']
              obtain ⟨τ', hτ'adj, hw'in⟩ := hnbr_tile τ (hbad_lt τ hbr) w hw d w' hw'
              rcases hτ'adj with rfl | hadj
              · exact ih ht1' (by omega) τ' hbr w' hw'in
              · by_cases hgood' : tileGood s ω τ'
                · obtain ⟨u', hu'c, hu'eq⟩ := hinTile_emb τ' hgood'.1 w' hw'in
                  rw [← hu'eq]
                  exact hgood_agree τ' hgood' u' hu'c ht1' (by omega)
                · -- Extend `BadReach τ` by `τ'`!
                  have hτ'_le : max τ'.1.natAbs τ'.2.natAbs ≤ R := by
                    have hlt := hbad_lt τ hbr
                    unfold adj4 at hadj; omega
                  have hbr' : BadReach τ' := by
                    obtain ⟨m, hm, g, hg0, hgend, hgst, hgbd⟩ := hbr
                    refine ⟨m + 1, by omega,
                      fun i => if hi : i.val < m then g ⟨i.val, hi⟩ else τ', ?_, ?_, ?_, ?_⟩
                    · simp [hm, hg0]
                    · simp
                    · intro i hi
                      by_cases hi' : i + 1 < m
                      · simp only [hi', ↓reduceDIte, show i < m by omega]; exact hgst i hi'
                      · have hieq : i = m - 1 := by omega
                        simp only [show i < m by omega, ↓reduceDIte, show ¬(i + 1 < m) by omega]
                        have : (⟨i, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := by ext; exact hieq
                        rw [this, hgend]; exact hadj
                    · intro i
                      by_cases hi : i.val < m
                      · simp only [hi, ↓reduceDIte]; exact hgbd ⟨i.val, hi⟩
                      · simp only [hi, ↓reduceDIte]; exact ⟨hτ'_le, hgood'⟩
                  exact ih ht1' (by omega) τ' hbr' w' hw'in
            rw [hread 0, hread 1, hread 2, hread 3]
          · exact ih ht1' (by omega) τ hbr w hw
    -- Conclude at `boxCenter L` (which lies in tile `(0, 0)`)!
    have hcenter_in : inTile (0, 0) (boxCenter L) := by
      unfold inTile boxCenter; dsimp only; have := H.hr_ge; omega
    have hfinal : graphTraj (torusGraph n) false s ω K (φB (boxCenter L)) =
        graphTraj (boxGraph (2 * L + 1)) false sB ωB K (boxCenter L) := by
      by_cases h0 : tileGood s ω (0, 0)
      · obtain ⟨u0, hu0c, hu0eq⟩ := hinTile_emb (0, 0) h0.1 (boxCenter L) hcenter_in
        rw [← hu0eq]
        exact hgood_agree (0, 0) h0 u0 hu0c hK₀_le le_rfl
      · have hbr0 : BadReach (0, 0) :=
          ⟨1, Nat.one_pos, fun _ => (0, 0), rfl, rfl, fun i hi => by omega,
           fun _ => ⟨by simp, h0⟩⟩
        exact hbad_agree K hK₀_le le_rfl (0, 0) hbr0 (boxCenter L) hcenter_in
    rw [graphTraj_end, graphTraj_end] at hfinal
    dsimp only [φB] at hfinal
    rw [embedBox_center] at hfinal
    exact hdis hfinal
  -- Now bound `Pr(disagree) ≤ Pr(evA) + Pr(evB) ≤ C_A * exp(-c * L) + C_B * exp(-c * L) ≤ C * exp(-c * L)`!
  open scoped Classical in
  have hsplit_AB : (∑ s : State n, ∑ ω : Fin K → Site n → Bool,
      torusWeight n p K s ω *
        (if execFin (torusGraph n) false s ω v ≠ localFinal n L K v s ω then 1 else 0)) ≤
      (∑ s : State n, ∑ ω : Fin K → Site n → Bool,
        torusWeight n p K s ω * (if evA s ω then 1 else 0)) +
      (∑ s : State n, ∑ ω : Fin K → Site n → Bool,
        torusWeight n p K s ω * (if evB ω then 1 else 0)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro s _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro ω _
    have hw := torusWeight_nonneg n hp0.le hp1 K s ω
    by_cases hd : execFin (torusGraph n) false s ω v ≠ localFinal n L K v s ω
    · rcases hdet s ω hd with hA | hB
      · by_cases hB' : evB ω <;> simp [hd, hA, hB'] <;> linarith
      · by_cases hA' : evA s ω <;> simp [hd, hA', hB] <;> linarith
    · simp only [hd, ↓reduceIte, mul_zero]
      have h1 : 0 ≤ torusWeight n p K s ω * (if evA s ω then 1 else 0) := by
        split_ifs <;> linarith
      have h2 : 0 ≤ torusWeight n p K s ω * (if evB ω then 1 else 0) := by
        split_ifs <;> linarith
      linarith
  -- Bound `Pr(evA) ≤ C_A * exp(-c * L)`
  have hPrA : (∑ s : State n, ∑ ω : Fin K → Site n → Bool,
      torusWeight n p K s ω * (if evA s ω then 1 else 0)) ≤ C_A * Real.exp (-c * (L : ℝ)) := by
    let k : ℕ := (R - 1) / 2
    have hk_pos : 1 ≤ k := by dsimp only [k]; omega
    -- Valid move lists in `relaxedWalks k` whose `k + 1` vertices stay in `[-R, R]²` and are pairwise `outside`
    let goodList (l : List Step) : Prop :=
      l.length = k ∧
      (∀ i : Fin (k + 1), max (walkPos l i.val).1.natAbs (walkPos l i.val).2.natAbs ≤ R) ∧
      (∀ i j : Fin (k + 1), i ≠ j →
        outside ((walkPos l j.val).1 - (walkPos l i.val).1)
                ((walkPos l j.val).2 - (walkPos l i.val).2))
    let candLists : Finset (List Step) :=
      (relaxedWalks k).toFinset.filter goodList
    have hcand_card : (candLists.card : ℝ) ≤ 12 * 9 ^ (k - 1) := by
      have h1 : candLists.card ≤ (relaxedWalks k).length := by
        calc candLists.card ≤ (relaxedWalks k).toFinset.card := Finset.card_filter_le _ _
          _ ≤ (relaxedWalks k).length := List.toFinset_card_le _
      have hlen : (relaxedWalks k).length = 12 * 9 ^ (k - 1) := by
        obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        rw [hk', Nat.add_sub_cancel]; exact relaxedWalks_length k'
      exact_mod_cast (h1.trans_eq hlen)
    -- Union bound over `l ∈ candLists`
    have hA_sub : ∀ (s : State n) (ω : Fin K → Site n → Bool),
        (if evA s ω then (1 : ℝ) else 0) ≤
        ∑ l ∈ candLists,
          if ∀ i : Fin (k + 1), ¬ tileGood s ω (walkPos l i.val) then 1 else 0 := by
      intro s ω
      by_cases hA : evA s ω
      · rw [if_pos hA]
        obtain ⟨m, hm, g, hg0, hgst, hgbd, hgend⟩ := hA
        obtain ⟨l, hl_mem, hl_len, hl_in, hl_out⟩ := greedy_extract hm hR_ge3 g hg0 hgst hgend
        have hgl : goodList l := by
          refine ⟨hl_len, fun i => ?_, hl_out⟩
          obtain ⟨j, hj⟩ := hl_in i
          rw [hj]; exact (hgbd j).1
        have hl_cand : l ∈ candLists :=
          Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hl_mem, hgl⟩
        have hall_bad : ∀ i : Fin (k + 1), ¬ tileGood s ω (walkPos l i.val) := by
          intro i
          obtain ⟨j, hj⟩ := hl_in i
          rw [hj]; exact (hgbd j).2
        calc (1 : ℝ) = (if ∀ i : Fin (k + 1), ¬ tileGood s ω (walkPos l i.val) then 1 else 0) := by
                rw [if_pos hall_bad]
          _ ≤ _ := Finset.single_le_sum
                (f := fun l => if ∀ i : Fin (k + 1), ¬ tileGood s ω (walkPos l i.val) then (1 : ℝ) else 0)
                (fun _ _ => by split_ifs <;> norm_num) hl_cand
      · rw [if_neg hA]
        exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
    -- Each `l ∈ candLists` has probability `≤ b'^(k + 1)` by `sum_prodWeight_disjoint_all`!
    have hsingle : ∀ l ∈ candLists,
        (∑ s : State n, ∑ ω : Fin K → Site n → Bool,
          torusWeight n p K s ω *
            (if ∀ i : Fin (k + 1), ¬ tileGood s ω (walkPos l i.val) then 1 else 0)) ≤
        b' ^ (k + 1) := by
      intro l hl
      have hgl := (Finset.mem_filter.mp hl).2
      let emb : Fin (k + 1) → Fin (2 * H.r) × Fin (2 * H.r) → Site n :=
        fun i u => φB (tileBoxEmb H.r L (walkPos l i.val) (hR_emb _ (hgl.2.1 i)) u)
      have hinj : ∀ i, Function.Injective (emb i) := fun i =>
        (embedBox_injective n L v h2L).comp (tileBoxEmb_injective H.r L _ _)
      have hdisj : ∀ i j, i ≠ j → ∀ a b, emb i a ≠ emb j b := by
        intro i j hij a b heq
        have h1 := embedBox_injective n L v h2L heq
        exact tileBoxEmb_disjoint H.r L _ _ _ _ (hgl.2.2 i j hij) a b h1
      -- Rewrite `¬ tileGood s ω (walkPos l i)` as `¬ isGoodBox H.r K₀` on `emb i`
      have hiff : ∀ (s : State n) (ω : Fin K → Site n → Bool),
          (∀ i : Fin (k + 1), ¬ tileGood s ω (walkPos l i.val)) ↔
          (∀ i : Fin (k + 1), ¬ isGoodBox H.r K₀
            (fun u => s (emb i u))
            (fun t u => ω ⟨t.val, by omega⟩ (emb i u))) := by
        intro s ω
        constructor
        · intro h i hgb
          exact h i ⟨hR_emb _ (hgl.2.1 i), hgb⟩
        · intro h i ⟨hτ, hgb⟩
          exact h i hgb
      simp_rw [hiff]
      -- Restrict from `K` ticks to `K₀` ticks using `sum_clockWeight_prefix`
      have hpref : (∑ s : State n, ∑ ω : Fin K → Site n → Bool,
          torusWeight n p K s ω *
            (if ∀ i : Fin (k + 1), ¬ isGoodBox H.r K₀ (fun u => s (emb i u))
                (fun t u => ω ⟨t.val, by omega⟩ (emb i u)) then 1 else 0)) =
          ∑ s : State n, ∑ ω₀ : Fin K₀ → Site n → Bool,
            prodWeight (Site n) p K₀ s ω₀ *
              (if ∀ i : Fin (k + 1), ¬ isGoodBox H.r K₀ (fun u => s (emb i u))
                  (fun t u => ω₀ t (emb i u)) then 1 else 0) := by
        apply Finset.sum_congr rfl; intro s _
        unfold torusWeight prodWeight
        simp_rw [mul_assoc, ← Finset.mul_sum]
        congr 1
        exact sum_clockWeight_prefix p hK₀_le
          (fun ω₀ => if ∀ i : Fin (k + 1), ¬ isGoodBox H.r K₀ (fun u => s (emb i u))
              (fun t u => ω₀ t (emb i u)) then 1 else 0)
      rw [hpref, sum_prodWeight_disjoint_all p K₀ (fun s ω => ¬ isGoodBox H.r K₀ s ω) emb hinj hdisj]
      have hbad_eq : (∑ s : Fin (2 * H.r) × Fin (2 * H.r) → Bool,
          ∑ ω : Fin K₀ → Fin (2 * H.r) × Fin (2 * H.r) → Bool,
            prodWeight (Fin (2 * H.r) × Fin (2 * H.r)) p K₀ s ω *
              (if ¬ isGoodBox H.r K₀ s ω then 1 else 0)) = badBoxProb H.r p K₀ := by
        unfold badBoxProb
        apply Finset.sum_congr rfl; intro s _
        apply Finset.sum_congr rfl; intro ω _
        by_cases h : isGoodBox H.r K₀ s ω <;> simp [h]
      rw [hbad_eq]
      have hbad_nonneg : 0 ≤ badBoxProb H.r p K₀ := by
        unfold badBoxProb
        apply Finset.sum_nonneg; intro s _
        apply Finset.sum_nonneg; intro ω _
        have := prodWeight_nonneg (V := Fin (2 * H.r) × Fin (2 * H.r)) hp0.le hp1 K₀ s ω
        split_ifs <;> linarith
      exact pow_le_pow_left₀ hbad_nonneg ((H.hbad hp0 hp_le).trans hb'_ge) (k + 1)
    -- Combine union bound and exponential decay
    calc
      (∑ s : State n, ∑ ω : Fin K → Site n → Bool,
          torusWeight n p K s ω * (if evA s ω then 1 else 0))
          ≤ ∑ s : State n, ∑ ω : Fin K → Site n → Bool,
              torusWeight n p K s ω *
                (∑ l ∈ candLists, if ∀ i : Fin (k + 1), ¬ tileGood s ω (walkPos l i.val) then 1 else 0) := by
            apply Finset.sum_le_sum; intro s _
            apply Finset.sum_le_sum; intro ω _
            exact mul_le_mul_of_nonneg_left (hA_sub s ω) (torusWeight_nonneg n hp0.le hp1 K s ω)
      _ = ∑ l ∈ candLists, ∑ s : State n, ∑ ω : Fin K → Site n → Bool,
            torusWeight n p K s ω *
              (if ∀ i : Fin (k + 1), ¬ tileGood s ω (walkPos l i.val) then 1 else 0) := by
            simp_rw [Finset.mul_sum]
            trans (∑ s : State n, ∑ l ∈ candLists, ∑ ω : Fin K → Site n → Bool,
              torusWeight n p K s ω *
                (if ∀ i : Fin (k + 1), ¬ tileGood s ω (walkPos l i.val) then 1 else 0))
            · apply Finset.sum_congr rfl; intro s _; exact Finset.sum_comm
            · exact Finset.sum_comm
      _ ≤ ∑ _l ∈ candLists, b' ^ (k + 1) := Finset.sum_le_sum hsingle
      _ = (candLists.card : ℝ) * b' ^ (k + 1) := by simp
      _ ≤ (12 * 9 ^ (k - 1)) * b' ^ (k + 1) :=
            mul_le_mul_of_nonneg_right hcand_card (by positivity)
      _ = (12 / 9 : ℝ) * b' * (9 * b') ^ k := by
            obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
            rw [hk', Nat.add_sub_cancel]; ring
      _ ≤ C_A * Real.exp (-c * (L : ℝ)) := by
            -- `(9 * b') ^ k = exp (k * log (9 * b')) ≤ exp (-log(9*b')) * exp (-c₁ * L) ≤ exp (-log(9*b')) * exp (-c * L)`
            have hk_lb : (L : ℝ) / (16 * (H.r : ℝ)) - 1 ≤ (k : ℝ) := by
              have h1 : L ≤ 16 * H.r * (k + 1) := by
                have hR1 : L < (R + 1) * (4 * H.r) := by
                  have hrpos : 0 < 4 * H.r := by have := H.hr_ge; omega
                  exact (Nat.div_lt_iff_lt_mul hrpos).mp (Nat.lt_succ_self R)
                have hk1 : R - 1 < 2 * (k + 1) := by dsimp only [k]; omega
                have hR_le : R + 1 ≤ 4 * (k + 1) := by omega
                have h2 : (R + 1) * (4 * H.r) ≤ (4 * (k + 1)) * (4 * H.r) :=
                  Nat.mul_le_mul_right _ hR_le
                have h3 : (4 * (k + 1)) * (4 * H.r) = 16 * H.r * (k + 1) := by ring
                omega
              have hrpos : (0 : ℝ) < 16 * (H.r : ℝ) := by have := H.hr_ge; positivity
              rw [sub_le_iff_le_add, div_le_iff₀ hrpos]
              have h1r : (L : ℝ) ≤ 16 * (H.r : ℝ) * ((k : ℝ) + 1) := by exact_mod_cast h1
              nlinarith
            have hpow_eq : (9 * b') ^ k = Real.exp ((k : ℝ) * Real.log (9 * b')) := by
              conv_lhs => rw [← Real.exp_log (by positivity : 0 < 9 * b')]
              rw [← Real.exp_nat_mul]
            have hexp_le : Real.exp ((k : ℝ) * Real.log (9 * b')) ≤
                Real.exp (-Real.log (9 * b')) * Real.exp (-c * (L : ℝ)) := by
              rw [← Real.exp_add]
              apply Real.exp_le_exp.mpr
              have hc_le : c ≤ c₁ := min_le_left _ _
              have h1 : (k : ℝ) * Real.log (9 * b') ≤ ((L : ℝ) / (16 * (H.r : ℝ)) - 1) * Real.log (9 * b') :=
                mul_le_mul_of_nonpos_right hk_lb hlog9b.le
              have h2 : ((L : ℝ) / (16 * (H.r : ℝ)) - 1) * Real.log (9 * b') =
                  -Real.log (9 * b') + (-c₁ * (L : ℝ)) := by
                dsimp only [c₁]; ring
              nlinarith
            rw [hpow_eq]
            dsimp only [C_A]
            rw [mul_assoc ((12 / 9 : ℝ) * b')]
            exact mul_le_mul_of_nonneg_left hexp_le (by positivity : (0 : ℝ) ≤ (12 / 9 : ℝ) * b')
  -- Bound `Pr(evB) ≤ C_B * exp(-c * L)`
  have hPrB : (∑ s : State n, ∑ ω : Fin K → Site n → Bool,
      torusWeight n p K s ω * (if evB ω then 1 else 0)) ≤ C_B * Real.exp (-c * (L : ℝ)) := by
    -- Integrate out `s` and tail ticks `K₀..K`, then union bound over `u : Box (2*L + 1)`
    have hsum_s : (∑ s : State n, ∑ ω : Fin K → Site n → Bool,
        torusWeight n p K s ω * (if evB ω then 1 else 0)) =
        ∑ ω : Fin K → Site n → Bool, clockWeight p K ω * (if evB ω then 1 else 0) := by
      unfold torusWeight
      simp_rw [mul_assoc, ← Finset.mul_sum]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
      have hpos : (Fintype.card (State n) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      rw [inv_mul_cancel₀ hpos, one_mul]
    rw [hsum_s]
    -- Restrict to prefix `K₀` ticks
    have hB_pref : (∑ ω : Fin K → Site n → Bool, clockWeight p K ω * (if evB ω then 1 else 0)) =
        ∑ ω₀ : Fin K₀ → Site n → Bool, clockWeight p K₀ ω₀ *
          (if ∃ u : Fin (2 * L + 1) × Fin (2 * L + 1), inInner u ∧
              HasChronoPath (boxGraph (2 * L + 1)) K₀ D (fun t w => ω₀ t.rev (φB w)) u
           then 1 else 0) := by
      exact sum_clockWeight_prefix p hK₀_le
        (fun ω₀ => if ∃ u : Fin (2 * L + 1) × Fin (2 * L + 1), inInner u ∧
            HasChronoPath (boxGraph (2 * L + 1)) K₀ D (fun t w => ω₀ t.rev (φB w)) u
          then 1 else 0)
    rw [hB_pref]
    -- Union bound over `u : Box (2*L + 1)`
    have hB_le : ∀ ω₀ : Fin K₀ → Site n → Bool,
        (if ∃ u : Fin (2 * L + 1) × Fin (2 * L + 1), inInner u ∧
            HasChronoPath (boxGraph (2 * L + 1)) K₀ D (fun t w => ω₀ t.rev (φB w)) u
         then (1 : ℝ) else 0) ≤
        ∑ u : Fin (2 * L + 1) × Fin (2 * L + 1),
          if HasChronoPath (boxGraph (2 * L + 1)) K₀ D (fun t w => ω₀ t.rev (φB w)) u then 1 else 0 := by
      intro ω₀
      by_cases h : ∃ u, inInner u ∧
          HasChronoPath (boxGraph (2 * L + 1)) K₀ D (fun t w => ω₀ t.rev (φB w)) u
      · rw [if_pos h]
        obtain ⟨u, _, hu⟩ := h
        calc (1 : ℝ) = (if HasChronoPath (boxGraph (2 * L + 1)) K₀ D
                (fun t w => ω₀ t.rev (φB w)) u then 1 else 0) := by rw [if_pos hu]
          _ ≤ _ := Finset.single_le_sum
                (f := fun u => if HasChronoPath (boxGraph (2 * L + 1)) K₀ D
                    (fun t w => ω₀ t.rev (φB w)) u then (1 : ℝ) else 0)
                (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ u)
      · rw [if_neg h]
        exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
    -- For each `u`, bound `∑ ω₀, clockWeight p K₀ ω₀ * indicator(HasChronoPath ω₀_rev|_Box u)`
    -- by restricting to `Box (2*L + 1)` (using `sum_prodWeight_split` + `embedBox_injective`) + `clockWeight_rev` + `chrono_path_factorial_bound`!
    have hsingle_u : ∀ u : Fin (2 * L + 1) × Fin (2 * L + 1),
        (∑ ω₀ : Fin K₀ → Site n → Bool, clockWeight p K₀ ω₀ *
          (if HasChronoPath (boxGraph (2 * L + 1)) K₀ D (fun t w => ω₀ t.rev (φB w)) u then 1 else 0)) ≤
        (4 * (K₀ : ℝ) * p) ^ D / (Nat.factorial D : ℝ) := by
      intro u
      -- Lift to `prodWeight` over `Site n` (with dummy `s`), apply `sum_prodWeight_disjoint_all` with `k = 1`!
      have h1 : (∑ ω₀ : Fin K₀ → Site n → Bool, clockWeight p K₀ ω₀ *
            (if HasChronoPath (boxGraph (2 * L + 1)) K₀ D (fun t w => ω₀ t.rev (φB w)) u then 1 else 0)) =
          ∑ s : State n, ∑ ω₀ : Fin K₀ → Site n → Bool, prodWeight (Site n) p K₀ s ω₀ *
            (if ∀ _ : Fin 1, HasChronoPath (boxGraph (2 * L + 1)) K₀ D
                (fun t w => ω₀ t.rev (φB w)) u then 1 else 0) := by
        unfold prodWeight
        simp_rw [mul_assoc, ← Finset.mul_sum]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
        have hpos : (Fintype.card (State n) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        rw [inv_mul_cancel₀ hpos, one_mul]
        apply Finset.sum_congr rfl; intro ω₀ _; simp
      rw [h1]
      have hdisj1 := sum_prodWeight_disjoint_all (V := Site n) (B := Fin (2 * L + 1) × Fin (2 * L + 1))
        p K₀ (fun _ ωB => HasChronoPath (boxGraph (2 * L + 1)) K₀ D (fun t w => ωB t.rev w) u)
        (k := 1) (fun _ => φB) (fun _ => embedBox_injective n L v h2L)
        (fun i j hij => absurd (Subsingleton.elim i j) hij)
      rw [hdisj1, pow_one]
      -- Drop dummy `s` on `Box (2*L + 1)`
      have hdrop : (∑ s : Fin (2 * L + 1) × Fin (2 * L + 1) → Bool,
          ∑ ωB : Fin K₀ → Fin (2 * L + 1) × Fin (2 * L + 1) → Bool,
            prodWeight (Fin (2 * L + 1) × Fin (2 * L + 1)) p K₀ s ωB *
              (if HasChronoPath (boxGraph (2 * L + 1)) K₀ D (fun t w => ωB t.rev w) u then 1 else 0)) =
          ∑ ωB : Fin K₀ → Fin (2 * L + 1) × Fin (2 * L + 1) → Bool,
            clockWeight p K₀ ωB *
              (if HasChronoPath (boxGraph (2 * L + 1)) K₀ D (fun t w => ωB t.rev w) u then 1 else 0) := by
        unfold prodWeight
        simp_rw [mul_assoc, ← Finset.mul_sum]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
        have hpos : (Fintype.card (Fin (2 * L + 1) × Fin (2 * L + 1) → Bool) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        rw [inv_mul_cancel₀ hpos, one_mul]
      rw [hdrop]
      -- Reindex by time reversal `ωB ↦ fun t => ωB t.rev`!
      let revE : (Fin K₀ → Fin (2 * L + 1) × Fin (2 * L + 1) → Bool) ≃
          (Fin K₀ → Fin (2 * L + 1) × Fin (2 * L + 1) → Bool) :=
        Equiv.arrowCongr Fin.revPerm (Equiv.refl _)
      rw [← Equiv.sum_comp revE]
      have hrew : ∀ ωB : Fin K₀ → Fin (2 * L + 1) × Fin (2 * L + 1) → Bool,
          clockWeight p K₀ (revE ωB) *
            (if HasChronoPath (boxGraph (2 * L + 1)) K₀ D (fun t w => revE ωB t.rev w) u then 1 else 0) =
          clockWeight p K₀ ωB *
            (if HasChronoPath (boxGraph (2 * L + 1)) K₀ D ωB u then 1 else 0) := by
        intro ωB
        have hcw : clockWeight p K₀ (revE ωB) = clockWeight p K₀ ωB := clockWeight_rev p K₀ ωB
        have hfn : (fun t w => revE ωB t.rev w) = ωB := by
          funext t w; simp [revE, Fin.revPerm]
        rw [hcw, hfn]
      simp_rw [hrew]
      have hfilt : (∑ ωB : Fin K₀ → Fin (2 * L + 1) × Fin (2 * L + 1) → Bool,
            clockWeight p K₀ ωB *
              (if HasChronoPath (boxGraph (2 * L + 1)) K₀ D ωB u then 1 else 0)) =
          ∑ ωB ∈ Finset.univ.filter (fun ωB => HasChronoPath (boxGraph (2 * L + 1)) K₀ D ωB u),
            clockWeight p K₀ ωB := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl; intro ωB _; split_ifs <;> ring
      rw [hfilt]
      exact chrono_path_factorial_bound (boxGraph (2 * L + 1)) hp0.le hp1 K₀ D u
    calc
      (∑ ω₀ : Fin K₀ → Site n → Bool, clockWeight p K₀ ω₀ *
          (if ∃ u : Fin (2 * L + 1) × Fin (2 * L + 1), inInner u ∧
              HasChronoPath (boxGraph (2 * L + 1)) K₀ D (fun t w => ω₀ t.rev (φB w)) u
           then 1 else 0))
          ≤ ∑ ω₀ : Fin K₀ → Site n → Bool, clockWeight p K₀ ω₀ *
              (∑ u : Fin (2 * L + 1) × Fin (2 * L + 1),
                if HasChronoPath (boxGraph (2 * L + 1)) K₀ D (fun t w => ω₀ t.rev (φB w)) u then 1 else 0) := by
            apply Finset.sum_le_sum; intro ω₀ _
            exact mul_le_mul_of_nonneg_left (hB_le ω₀) (clockWeight_nonneg hp0.le hp1 K₀ ω₀)
      _ = ∑ u : Fin (2 * L + 1) × Fin (2 * L + 1), ∑ ω₀ : Fin K₀ → Site n → Bool,
            clockWeight p K₀ ω₀ *
              (if HasChronoPath (boxGraph (2 * L + 1)) K₀ D (fun t w => ω₀ t.rev (φB w)) u then 1 else 0) := by
            simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      _ ≤ ∑ _u : Fin (2 * L + 1) × Fin (2 * L + 1), (4 * (K₀ : ℝ) * p) ^ D / (Nat.factorial D : ℝ) :=
            Finset.sum_le_sum (fun u _ => hsingle_u u)
      _ = (2 * (L : ℝ) + 1) ^ 2 * ((4 * (K₀ : ℝ) * p) ^ D / (Nat.factorial D : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            have hc : (Fintype.card (Fin (2 * L + 1) × Fin (2 * L + 1)) : ℝ) = (2 * (L : ℝ) + 1) ^ 2 := by
              simp [sq]
            rw [hc]
      _ ≤ (2 * (L : ℝ) + 1) ^ 2 * ((4 * (H.T₀ + 1)) ^ D / (Nat.factorial D : ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
            exact pow_le_pow_left₀ (by positivity) (by linarith) D
      _ ≤ (2 * (L : ℝ) + 1) ^ 2 * (Real.exp (2 * (4 * (H.T₀ + 1))) * (1 / 2 : ℝ) ^ D) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact pow_div_factorial_le_exp_half (4 * (H.T₀ + 1)) (by have := H.hT₀; positivity) D
      _ = Real.exp (8 * (H.T₀ + 1)) * ((2 * (L : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ (L / 2)) := by
            dsimp only [D]; ring
      _ ≤ Real.exp (8 * (H.T₀ + 1)) * (2048 * Real.exp (-(Real.log 2 / 4) * (L : ℝ))) :=
            mul_le_mul_of_nonneg_left (poly_mul_half_le_exp L) (Real.exp_pos _).le
      _ ≤ C_B * Real.exp (-c * (L : ℝ)) := by
            dsimp only [C_B]
            rw [show Real.exp (8 * (H.T₀ + 1)) * (2048 * Real.exp (-(Real.log 2 / 4) * (L : ℝ))) =
                2048 * Real.exp (8 * (H.T₀ + 1)) * Real.exp (-(Real.log 2 / 4) * (L : ℝ)) by ring]
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply Real.exp_le_exp.mpr
            have hc_le : c ≤ Real.log 2 / 4 := min_le_right _ _
            nlinarith
  calc
    (∑ s : State n, ∑ ω : Fin K → Site n → Bool,
        torusWeight n p K s ω *
          (if execFin (torusGraph n) false s ω v ≠ localFinal n L K v s ω then 1 else 0))
        ≤ (∑ s : State n, ∑ ω : Fin K → Site n → Bool,
            torusWeight n p K s ω * (if evA s ω then 1 else 0)) +
          (∑ s : State n, ∑ ω : Fin K → Site n → Bool,
            torusWeight n p K s ω * (if evB ω then 1 else 0)) := hsplit_AB
    _ ≤ C_A * Real.exp (-c * (L : ℝ)) + C_B * Real.exp (-c * (L : ℝ)) :=
          add_le_add hPrA hPrB
    _ = (C_A + C_B) * Real.exp (-c * (L : ℝ)) := by ring
    _ ≤ C * Real.exp (-c * (L : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le

end MO270761


/-!
# Late Flips Force an Unanchored Monochromatic Path (`LateFlips.lean`)

Formalizes Section 2 of `@bug2k4`'s `Proof.md`:
Under the deterministic clock conditions (`NoCollision`, every site rings before `K_T`,
every site rings in every `K_Δ` grid interval of `[K_T, K_H]` and in `[K_H, K₀)`):
1. If no site flips in `[K_H, K₀)`, the state at `K₀` is completely frozen.
2. If some site flips in `[K_H, K₀)`, there exist a root site `x : Box (2*r)` and color
   `col : Bool` such that the `col`-component of `x` at tick `K_T` restricted to `U(x, L)`
   reaches Chebyshev distance `L` from `x` and contains no site of any initial `2×2` `col`-anchor.
-/

namespace MO270761

open scoped Classical

/-- A list of sites in `Box m` forms a 4-connected path in `boxGraph m`. -/
def BoxPath {m : ℕ} (P : List (Box m)) : Prop :=
  ∀ i : ℕ, (hi : i + 1 < P.length) →
    ∃ d : Fin 4, (boxGraph m).nbr (P[i]'(by omega)) d = some (P[i + 1]'hi)

lemma boxPath_singleton {m : ℕ} (u : Box m) : BoxPath [u] :=
  fun _ hi => by simp at hi

lemma boxPath_cons {m : ℕ} {u v : Box m} {rest : List (Box m)} {d : Fin 4}
    (hd : (boxGraph m).nbr u d = some v) (hrest : BoxPath (v :: rest)) :
    BoxPath (u :: v :: rest) := by
  intro i hi
  cases i with
  | zero => exact ⟨d, hd⟩
  | succ i => exact hrest i (by simpa using hi)

lemma boxPath_append_singleton {m : ℕ} {Q : List (Box m)} (hQne : Q ≠ [])
    {v : Box m} {d : Fin 4} (hQ : BoxPath Q)
    (hd : (boxGraph m).nbr (Q.getLast hQne) d = some v) :
    BoxPath (Q ++ [v]) := by
  intro i hi
  have hQpos : 0 < Q.length := List.length_pos_of_ne_nil hQne
  have hi_lt : i + 1 < Q.length + 1 := by simpa using hi
  by_cases hi' : i + 1 < Q.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left hi']
    exact hQ i hi'
  · have hieq : i = Q.length - 1 := by omega
    rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
    have h1 : Q[i]'(by omega) = Q.getLast hQne := by rw [List.getLast_eq_getElem hQne]; congr 1
    have h2 : ([v])[i + 1 - Q.length]'(by simp only [List.length_singleton]; omega) = v := by
      simp [show i + 1 - Q.length = 0 by omega]
    rw [h1, h2]
    exact ⟨d, hd⟩

lemma maj5_eq_of_two_eq (c a0 a1 a2 a3 : Bool) (d1 d2 : Fin 4) (hne : d1 ≠ d2)
    (h1 : ![a0, a1, a2, a3] d1 = c) (h2 : ![a0, a1, a2, a3] d2 = c) :
    maj5 c a0 a1 a2 a3 = c := by
  revert c a0 a1 a2 a3 d1 d2 hne h1 h2; decide

lemma maj5_mono_col (c a0 a1 a2 a3 b0 b1 b2 b3 : Bool)
    (h0 : a0 = c → b0 = c) (h1 : a1 = c → b1 = c)
    (h2 : a2 = c → b2 = c) (h3 : a3 = c → b3 = c)
    (ha : maj5 c a0 a1 a2 a3 = c) : maj5 c b0 b1 b2 b3 = c := by
  revert c a0 a1 a2 a3 b0 b1 b2 b3 h0 h1 h2 h3 ha; decide

/-! ## 1. Basic box geometry & `2×2` anchors -/

/-- Chebyshev (`L∞`) distance on `Box m = Fin m × Fin m`. -/
def boxDist {m : ℕ} (u v : Box m) : ℕ :=
  max ((u.1.val : ℤ) - (v.1.val : ℤ)).natAbs ((u.2.val : ℤ) - (v.2.val : ℤ)).natAbs

lemma boxDist_self {m : ℕ} (u : Box m) : boxDist u u = 0 := by
  simp [boxDist]

lemma boxDist_symm {m : ℕ} (u v : Box m) : boxDist u v = boxDist v u := by
  unfold boxDist
  have h1 : ((u.1.val : ℤ) - (v.1.val : ℤ)).natAbs = ((v.1.val : ℤ) - (u.1.val : ℤ)).natAbs := by omega
  have h2 : ((u.2.val : ℤ) - (v.2.val : ℤ)).natAbs = ((v.2.val : ℤ) - (u.2.val : ℤ)).natAbs := by omega
  rw [h1, h2]

lemma boxDist_nbr {m : ℕ} {u v : Box m} {d : Fin 4}
    (h : (boxGraph m).nbr u d = some v) : boxDist u v = 1 := by
  fin_cases d <;> unfold boxGraph at h <;> dsimp only at h <;> split_ifs at h <;> cases h <;>
    (unfold boxDist; dsimp only; omega)

lemma boxDist_triangle {m : ℕ} (u v w : Box m) :
    boxDist u w ≤ boxDist u v + boxDist v w := by
  unfold boxDist; omega

/-- A `2×2` block `(bx, by) : Fin r × Fin r` in `Box (2*r)` is a `col`-anchor in `s`
if all 4 of its sites have initial color `col`. -/
def isAnchor {r : ℕ} (s : Box (2 * r) → Bool) (col : Bool) (u : Box (2 * r)) : Prop :=
  let bx := u.1.val / 2
  let by_ := u.2.val / 2
  ∀ dx dy : Fin 2,
    s (⟨2 * bx + dx.val, by have := u.1.isLt; omega⟩,
       ⟨2 * by_ + dy.val, by have := u.2.isLt; omega⟩) = col

/-- Every site in an initial `2×2` `col`-anchor remains `col` forever! -/
lemma isAnchor_permanent {r K : ℕ} (ext : Bool) (s : Box (2 * r) → Bool)
    (ω : Fin K → Box (2 * r) → Bool) {col : Bool} {u : Box (2 * r)}
    (ha : isAnchor s col u) (t : ℕ) (ht : t ≤ K) :
    boxTraj ext s ω t u = col := by
  let x0 : ℤ := (2 * (u.1.val / 2) : ℕ)
  let y0 : ℤ := (2 * (u.2.val / 2) : ℕ)
  have hsq : ∀ (dx dy : ℕ), dx < 2 → dy < 2 →
      readBox ext (boxTraj ext s ω 0) (x0 + (dx : ℤ)) (y0 + (dy : ℤ)) = col := by
    intro dx dy hdx hdy
    rw [boxTraj_zero]
    let v : Box (2 * r) :=
      (⟨2 * (u.1.val / 2) + dx, by have := u.1.isLt; omega⟩,
       ⟨2 * (u.2.val / 2) + dy, by have := u.2.isLt; omega⟩)
    have hv := readBox_in ext s v
    have h1 : (v.1.val : ℤ) = x0 + (dx : ℤ) := Nat.cast_add _ _
    have h2 : (v.2.val : ℤ) = y0 + (dy : ℤ) := Nat.cast_add _ _
    rw [← h1, ← h2, hv]
    exact ha ⟨dx, hdx⟩ ⟨dy, hdy⟩
  have hperm := unit_square_permanent ext s ω x0 y0 1 1 (Or.inl rfl) (Or.inl rfl) col (t₀ := 0)
    (by simpa using hsq 0 0 (by omega) (by omega))
    (by simpa using hsq 1 0 (by omega) (by omega))
    (by simpa using hsq 0 1 (by omega) (by omega))
    (by simpa using hsq 1 1 (by omega) (by omega))
    t (Nat.zero_le t) ht
  have hux : (u.1.val : ℤ) = x0 ∨ (u.1.val : ℤ) = x0 + 1 := by dsimp [x0]; omega
  have huy : (u.2.val : ℤ) = y0 ∨ (u.2.val : ℤ) = y0 + 1 := by dsimp [y0]; omega
  have hin := readBox_in ext (boxTraj ext s ω t) u
  rw [← hin]
  rcases hux with h1 | h1 <;> rcases huy with h2 | h2
  · rw [h1, h2]; exact hperm.1
  · rw [h1, h2]; exact hperm.2.2.1
  · rw [h1, h2]; exact hperm.2.1
  · rw [h1, h2]; exact hperm.2.2.2

/-- Cardinality of the closed Chebyshev ball `U(x, L)` in `Box m` is at most `(2*L + 1)^2`. -/
lemma card_ball_le {m : ℕ} (x : Box m) (L : ℕ) :
    (Finset.univ.filter (fun u : Box m => boxDist u x ≤ L)).card ≤ (2 * L + 1) ^ 2 := by
  let fx : Box m → Fin (2 * L + 1) × Fin (2 * L + 1) := fun u =>
    if h : boxDist u x ≤ L then
      (⟨((u.1.val : ℤ) - (x.1.val : ℤ) + (L : ℤ)).toNat, by unfold boxDist at h; omega⟩,
       ⟨((u.2.val : ℤ) - (x.2.val : ℤ) + (L : ℤ)).toNat, by unfold boxDist at h; omega⟩)
    else (⟨0, by omega⟩, ⟨0, by omega⟩)
  have hinj : Set.InjOn fx (Finset.univ.filter (fun u : Box m => boxDist u x ≤ L)) := by
    intro a ha b hb hab
    have ha' : boxDist a x ≤ L := (Finset.mem_filter.mp ha).2
    have hb' : boxDist b x ≤ L := (Finset.mem_filter.mp hb).2
    simp only [fx, ha', hb', ↓reduceDIte, Prod.mk.injEq, Fin.mk.injEq] at hab
    unfold boxDist at ha' hb'
    ext <;> omega
  have hle := Finset.card_le_card_of_injOn fx (fun _ _ => Finset.mem_univ _) hinj
  simpa [sq] using hle

/-! ## 2. No late flips implies frozen state -/

/-- If every site rings at least once in `[K_H, K₀)` and no site flips in `[K_H, K₀)`,
then `boxTraj ext s ω K₀` is completely frozen on `Box m`! -/
lemma frozen_of_no_late_flips {m K₀ K_H : ℕ} (ext : Bool) (s : Box m → Bool)
    (ω : Fin K₀ → Box m → Bool) (hH : K_H ≤ K₀)
    (hring : ∀ u : Box m, ∃ t : ℕ, K_H ≤ t ∧ ∃ ht : t < K₀, ω ⟨t, ht⟩ u = true)
    (hnoflip : ∀ t : ℕ, K_H ≤ t → t < K₀ → ∀ u : Box m,
      boxTraj ext s ω (t + 1) u = boxTraj ext s ω t u) :
    ∀ u : Box m, voteG (boxGraph m) ext (boxTraj ext s ω K₀) u = boxTraj ext s ω K₀ u := by
  have hconst : ∀ t : ℕ, K_H ≤ t → t ≤ K₀ → boxTraj ext s ω t = boxTraj ext s ω K_H := by
    intro t ht1 ht2
    induction t with
    | zero =>
      have : K_H = 0 := by omega
      subst this
      rfl
    | succ t ih =>
      by_cases heq : K_H = t + 1
      · rw [heq]
      · funext u
        rw [hnoflip t (by omega) (by omega) u, ih (by omega) (by omega)]
  intro u
  obtain ⟨t, ht1, ht2, hrt⟩ := hring u
  have hstep := hnoflip t ht1 ht2 u
  rw [boxTraj_succ ext s ω ht2] at hstep
  unfold stepClocks at hstep
  simp only [hrt, ↓reduceIte] at hstep
  rw [hconst K₀ hH le_rfl, ← hconst t ht1 (by omega)]
  exact hstep

/-! ## 3. Unified Cycle / Two-Attachment Protection Lemma -/

/-- A vertex `v` belongs to `FlipSet` for color `col` if it has color `col` at tick `K_T`
and flips to `!col` by tick `K₀`. -/
def inFlipSet {m K₀ : ℕ} (ext : Bool) (s : Box m → Bool) (ω : Fin K₀ → Box m → Bool)
    (K_T : ℕ) (col : Bool) (v : Box m) : Prop :=
  boxTraj ext s ω K_T v = col ∧ boxTraj ext s ω K₀ v = !col

/-- Under `NoCollision` and `allRangBy K_T`, every site that is `col` at `K_T` and NOT in
`FlipSet` stays `col` throughout `[K_T, K₀]`. -/
lemma stay_color_of_not_inFlipSet {m K₀ : ℕ} (ext : Bool) (s : Box m → Bool)
    (ω : Fin K₀ → Box m → Bool) (hnc : NoCollision ω)
    {K_T : ℕ} (hKT : K_T ≤ K₀)
    (hallT : ∀ u : Box m, ∃ (t₀ : ℕ) (_ht₀ : t₀ < K_T), ω ⟨t₀, by omega⟩ u = true)
    {col : Bool} {v : Box m}
    (hT : boxTraj ext s ω K_T v = col) (hnot : ¬ inFlipSet ext s ω K_T col v) :
    ∀ t : ℕ, K_T ≤ t → t ≤ K₀ → boxTraj ext s ω t v = col := by
  intro t ht1 ht2
  by_contra hne
  -- Find first tick `t₁ ∈ [K_T, t)` where `v` flips away from `col`
  have hex : ∃ t₁, K_T ≤ t₁ ∧ t₁ < t ∧
      boxTraj ext s ω t₁ v = col ∧ boxTraj ext s ω (t₁ + 1) v ≠ col := by
    induction t with
    | zero =>
      have : K_T = 0 := by omega
      subst this
      exact absurd hT hne
    | succ t ih =>
      by_cases hbase : K_T = t + 1
      · subst hbase; exact absurd hT hne
      · by_cases hp : boxTraj ext s ω t v = col
        · exact ⟨t, by omega, Nat.lt_succ_self _, hp, hne⟩
        · obtain ⟨t₁, h1, h2, h3, h4⟩ := ih (by omega) (by omega) hp
          exact ⟨t₁, h1, by omega, h3, h4⟩
  obtain ⟨t₁, ht₁1, ht₁2, hcur, hnxt⟩ := hex
  obtain ⟨t₀, ht₀, hrt₀⟩ := hallT v
  have hflip : boxTraj ext s ω (t₁ + 1) v ≠ boxTraj ext s ω t₁ v := by rwa [hcur]
  have hperm := flip_after_first_ring_permanent ext s ω hnc (by omega : t₁ < K₀) hflip
    ⟨t₀, by omega, hrt₀⟩ K₀ (by omega) le_rfl
  have hK0 : boxTraj ext s ω K₀ v = !col := by
    rw [hperm]; cases h1 : boxTraj ext s ω (t₁ + 1) v <;> cases col <;> simp_all
  exact hnot ⟨hT, hK0⟩

/-- **Unified Protection Lemma**: Let `p : List (Box m)` be a nonempty list of vertices in `FlipSet`
such that EVERY vertex `p[i]` has two distinct directions `d₁ ≠ d₂ : Fin 4` whose neighbor in
`boxGraph m` is either another vertex in `p` OR a permanently `col`-valued neighbor (`readNbr = col`
for all `t ∈ [K_T, K₀]`). Then `p` MUST BE EMPTY — contradiction! -/
lemma no_protected_flipset_subset {m K₀ : ℕ} (ext : Bool) (s : Box m → Bool)
    (ω : Fin K₀ → Box m → Bool) {K_T : ℕ} (hKT : K_T ≤ K₀) {col : Bool}
    (S : Finset (Box m)) (hS_ne : S.Nonempty)
    (hS_flip : ∀ u ∈ S, inFlipSet ext s ω K_T col u)
    (hS_prot : ∀ u ∈ S, ∃ d₁ d₂ : Fin 4, d₁ ≠ d₂ ∧
      (∀ t, K_T ≤ t → t ≤ K₀ → (∀ w ∈ S, boxTraj ext s ω t w = col) →
        readNbr (boxGraph m) ext (boxTraj ext s ω t) u d₁ = col ∧
        readNbr (boxGraph m) ext (boxTraj ext s ω t) u d₂ = col)) :
    False := by
  -- Prove by induction on `t ∈ [K_T, K₀]` that ALL `w ∈ S` stay at color `col`!
  have hall : ∀ t : ℕ, K_T ≤ t → t ≤ K₀ → ∀ w ∈ S, boxTraj ext s ω t w = col := by
    intro t ht1 ht2
    induction t with
    | zero =>
      intro w hw
      have : K_T = 0 := by omega
      subst this; exact (hS_flip w hw).1
    | succ t ih =>
      by_cases hbase : K_T = t + 1
      · subst hbase; intro w hw; exact (hS_flip w hw).1
      · intro w hw
        have hprev := ih (by omega) (by omega)
        rw [boxTraj_succ ext s ω (by omega : t < K₀)]
        unfold stepClocks
        split_ifs
        · obtain ⟨d₁, d₂, hne, hread⟩ := hS_prot w hw
          obtain ⟨hr1, hr2⟩ := hread t (by omega) (by omega) hprev
          unfold voteG
          rw [hprev w hw]
          have hvec : ∀ d : Fin 4,
              ![readNbr (boxGraph m) ext (boxTraj ext s ω t) w 0,
                readNbr (boxGraph m) ext (boxTraj ext s ω t) w 1,
                readNbr (boxGraph m) ext (boxTraj ext s ω t) w 2,
                readNbr (boxGraph m) ext (boxTraj ext s ω t) w 3] d =
              readNbr (boxGraph m) ext (boxTraj ext s ω t) w d := by
            intro d; fin_cases d <;> rfl
          exact maj5_eq_of_two_eq col _ _ _ _ d₁ d₂ hne
            (by rw [hvec]; exact hr1) (by rw [hvec]; exact hr2)
        · exact hprev w hw
  obtain ⟨u, hu⟩ := hS_ne
  have h1 := hall K₀ hKT le_rfl u hu
  have h2 := (hS_flip u hu).2
  rw [h1] at h2
  cases col <;> simp at h2

/-- Helper: opposite direction in `boxGraph`. -/
lemma boxGraph_nbr_symm {m : ℕ} {u v : Box m} {d : Fin 4}
    (h : (boxGraph m).nbr u d = some v) :
    (boxGraph m).nbr v (oppDir d) = some u := by
  fin_cases d <;> unfold boxGraph at h ⊢ <;> unfold oppDir <;> dsimp only at h ⊢ <;>
    split_ifs at h with hc <;> cases h <;> dsimp only
  · rw [dif_pos (by omega)]; congr 1
  · rw [dif_pos (by omega)]; congr 1; exact Prod.ext (Fin.ext (by dsimp only; omega)) rfl
  · rw [dif_pos (by omega)]; congr 1
  · rw [dif_pos (by omega)]; congr 1; exact Prod.ext rfl (Fin.ext (by dsimp only; omega))

lemma boxPath_reverse {m : ℕ} {P : List (Box m)} (hP : BoxPath P) : BoxPath P.reverse := by
  intro i hi
  simp only [List.length_reverse] at hi
  rw [List.getElem_reverse, List.getElem_reverse]
  obtain ⟨d, hd⟩ := hP (P.length - 1 - (i + 1)) (by omega)
  refine ⟨oppDir d, ?_⟩
  have hsym := boxGraph_nbr_symm hd
  convert hsym using 2 <;> congr 1 <;> omega

/-- An **attachment** of `FlipSet(col)` is a pair `(u, d)` where `u ∈ FlipSet(col)`,
`readNbr (boxTraj K_T) u d = col`, and `nbr u d` is NOT in `FlipSet(col)`. -/
def isAttachment {m K₀ : ℕ} (ext : Bool) (s : Box m → Bool) (ω : Fin K₀ → Box m → Bool)
    (K_T : ℕ) (col : Bool) (u : Box m) (d : Fin 4) : Prop :=
  inFlipSet ext s ω K_T col u ∧
  readNbr (boxGraph m) ext (boxTraj ext s ω K_T) u d = col ∧
  (∀ w : Box m, (boxGraph m).nbr u d = some w → ¬ inFlipSet ext s ω K_T col w)

/-- Two attachments in the same connected component of `FlipSet(col)` must be IDENTICAL! -/
lemma unique_attachment_in_flipComp {m K₀ : ℕ} (ext : Bool) (s : Box m → Bool)
    (ω : Fin K₀ → Box m → Bool) (hnc : NoCollision ω)
    {K_T : ℕ} (hKT : K_T ≤ K₀)
    (hallT : ∀ u : Box m, ∃ (t₀ : ℕ) (_ht₀ : t₀ < K_T), ω ⟨t₀, by omega⟩ u = true)
    {col : Bool}
    {u₁ u₂ : Box m} {d₁ d₂ : Fin 4}
    (ha1 : isAttachment ext s ω K_T col u₁ d₁)
    (ha2 : isAttachment ext s ω K_T col u₂ d₂)
    (hconn : ∃ (L : List (Box m)) (hne : L ≠ []),
      L.head hne = u₁ ∧ L.getLast hne = u₂ ∧
      (∀ w ∈ L, inFlipSet ext s ω K_T col w) ∧
      BoxPath L) :
    u₁ = u₂ ∧ d₁ = d₂ := by
  by_contra hne_att
  -- Take a shortest (hence Nodup!) path `P` in `FlipSet(col)` from `u₁` to `u₂`!
  have hex_len : ∃ len : ℕ, ∃ (P : List (Box m)) (hne : P ≠ []),
      P.length = len ∧ P.head hne = u₁ ∧ P.getLast hne = u₂ ∧
      (∀ w ∈ P, inFlipSet ext s ω K_T col w) ∧
      BoxPath P := by
    obtain ⟨L, hne, h1, h2, h3, h4⟩ := hconn
    exact ⟨L.length, L, hne, rfl, h1, h2, h3, h4⟩
  let minLen := Nat.find hex_len
  obtain ⟨P, hPne, hPlen, hPhead, hPlast, hPflip, hPchain⟩ := Nat.find_spec hex_len
  have hPnodup : P.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    by_contra hne_ij
    wlog hlt : i.val < j.val generalizing i j
    · exact this hij.symm (Ne.symm hne_ij) (by omega)
    -- Shortcut `P.take (i + 1) ++ P.drop (j + 1)` is strictly shorter!
    let Q := P.take (i.val + 1) ++ P.drop (j.val + 1)
    have hQne : Q ≠ [] := by
      intro h; have : (P.take (i.val + 1)).length = 0 := by
        have := congrArg List.length h; simp [Q] at this
      simp at this
    have hQlen : Q.length < minLen := by
      simp [Q]; omega
    have hQhead : Q.head hQne = u₁ := by
      have htne : P.take (i.val + 1) ≠ [] := by intro h; have := congrArg List.length h; simp at this
      rw [show Q.head hQne = (P.take (i.val + 1)).head htne from List.head_append_of_ne_nil htne]
      rw [List.head_eq_getElem_zero htne, List.getElem_take, ← List.head_eq_getElem_zero hPne, hPhead]
    have hQlast : Q.getLast hQne = u₂ := by
      by_cases hdrop : P.drop (j.val + 1) = []
      · have hjlast : j.val = P.length - 1 := by
          have := congrArg List.length hdrop; simp at this; omega
        simp only [Q, hdrop, List.append_nil]
        rw [List.getLast_eq_getElem]
        have heq : (P.take (i.val + 1))[(P.take (i.val + 1)).length - 1]'(by simp) = P[i.val]'i.isLt := by
          rw [List.getElem_take]; congr 1; simp
        dsimp only at hij
        rw [heq, hij, ← hPlast, List.getLast_eq_getElem hPne]; congr 1
      · rw [List.getLast_append_of_ne_nil _ hdrop, List.getLast_drop hdrop, hPlast]
    have hQflip : ∀ w ∈ Q, inFlipSet ext s ω K_T col w := by
      intro w hw
      rcases List.mem_append.mp hw with h1 | h2
      · exact hPflip w (List.mem_of_mem_take h1)
      · exact hPflip w (List.mem_of_mem_drop h2)
    have hQchain : BoxPath Q := by
      intro k hk
      by_cases hk1 : k + 1 < i.val + 1
      · have h1 : Q[k]'(by omega) = P[k]'(by omega) := by
          rw [List.getElem_append_left (by simp; omega), List.getElem_take]
        have h2 : Q[k + 1]'hk = P[k + 1]'(by omega) := by
          rw [List.getElem_append_left (by simp; omega), List.getElem_take]
        rw [h1, h2]; exact hPchain k (by omega)
      · by_cases hk2 : k = i.val
        · have h1 : Q[k]'(by omega) = P[j.val]'j.isLt := by
            rw [List.getElem_append_left (by simp; omega), List.getElem_take]
            simpa [hk2] using hij
          have h2 : Q[k + 1]'hk = P[j.val + 1]'(by simp [Q] at hk; omega) := by
            rw [List.getElem_append_right (by simp; omega), List.getElem_drop]
            congr 1; simp [hk2]
          rw [h1, h2]; exact hPchain j.val (by simp [Q] at hk; omega)
        · have h1 : Q[k]'(by omega) = P[j.val + 1 + (k - (i.val + 1))]'(by simp [Q] at hk; omega) := by
            rw [List.getElem_append_right (by simp; omega), List.getElem_drop]
            congr 1; simp
          have h2 : Q[k + 1]'hk = P[j.val + 1 + (k - (i.val + 1)) + 1]'(by simp [Q] at hk; omega) := by
            rw [List.getElem_append_right (by simp; omega), List.getElem_drop]
            congr 1; simp; omega
          rw [h1, h2]; exact hPchain (j.val + 1 + (k - (i.val + 1))) (by simp [Q] at hk; omega)
    exact Nat.find_min hex_len hQlen ⟨Q, hQne, rfl, hQhead, hQlast, hQflip, hQchain⟩
  -- Helper: any attachment `(u, d)` stays `col` for ALL `t ∈ [K_T, K₀]`!
  have hatt_stay : ∀ (u : Box m) (d : Fin 4), isAttachment ext s ω K_T col u d →
      ∀ t, K_T ≤ t → t ≤ K₀ → readNbr (boxGraph m) ext (boxTraj ext s ω t) u d = col := by
    intro u d ⟨_, hreadT, hnotF⟩ t ht1 ht2
    unfold readNbr at hreadT ⊢
    cases hnbr : (boxGraph m).nbr u d with
    | none => simpa [hnbr] using hreadT
    | some w =>
      simp only [hnbr] at hreadT ⊢
      exact stay_color_of_not_inFlipSet ext s ω hnc hKT hallT hreadT (hnotF w hnbr) t ht1 ht2
  -- Apply `no_protected_flipset_subset` to `S = P.toFinset`!
  apply no_protected_flipset_subset ext s ω hKT P.toFinset
    ⟨u₁, List.mem_toFinset.mpr (hPhead ▸ List.head_mem hPne)⟩
    (fun w hw => hPflip w (List.mem_toFinset.mp hw))
  intro w hw
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hw)
  have hlen_pos : 0 < P.length := List.length_pos_of_ne_nil hPne
  by_cases hsingle : P.length = 1
  · -- `u₁ = u₂ = P[0]` and `d₁ ≠ d₂`!
    have hk0 : k = 0 := by omega
    subst hk0
    have hu1 : P[0]'hk = u₁ := by rw [← List.head_eq_getElem_zero hPne, hPhead]
    have hu2 : P[0]'hk = u₂ := by
      rw [← hPlast, List.getLast_eq_getElem hPne]; congr 1; omega
    have hd_ne : d₁ ≠ d₂ := by
      intro heq; exact hne_att ⟨hu1.symm.trans hu2, heq⟩
    refine ⟨d₁, d₂, hd_ne, fun t ht1 ht2 _ => ⟨?_, ?_⟩⟩
    · rw [hu1]; exact hatt_stay u₁ d₁ ha1 t ht1 ht2
    · rw [hu2]; exact hatt_stay u₂ d₂ ha2 t ht1 ht2
  · -- `P.length ≥ 2`: endpoints have attachment + path step; interior vertices have 2 path steps!
    have hch := hPchain
    by_cases hk0 : k = 0
    · subst hk0
      have hu1 : P[0]'hk = u₁ := by rw [← List.head_eq_getElem_zero hPne, hPhead]
      obtain ⟨dn, hdn⟩ := hch 0 (by omega)
      have hne_d : d₁ ≠ dn := by
        intro heq; subst heq
        rw [hu1] at hdn
        exact ha1.2.2 (P[1]'(by omega)) hdn (hPflip _ (List.getElem_mem _))
      refine ⟨d₁, dn, hne_d, fun t ht1 ht2 hallS => ⟨?_, ?_⟩⟩
      · rw [hu1]; exact hatt_stay u₁ d₁ ha1 t ht1 ht2
      · unfold readNbr; rw [hdn]; exact hallS _ (List.mem_toFinset.mpr (List.getElem_mem _))
    · by_cases hklast : k = P.length - 1
      · have hu2 : P[k]'hk = u₂ := by
          rw [← hPlast, List.getLast_eq_getElem]; congr 1
        obtain ⟨dp, hdp⟩ := hch (k - 1) (by omega)
        have hdp' : (boxGraph m).nbr (P[k]'hk) (oppDir dp) = some (P[k - 1]'(by omega)) := by
          have := boxGraph_nbr_symm hdp
          convert this using 2; congr 1; omega
        have hne_d : d₂ ≠ oppDir dp := by
          intro heq; subst heq
          rw [hu2] at hdp'
          exact ha2.2.2 (P[k - 1]'(by omega)) hdp' (hPflip _ (List.getElem_mem _))
        refine ⟨d₂, oppDir dp, hne_d, fun t ht1 ht2 hallS => ⟨?_, ?_⟩⟩
        · rw [hu2]; exact hatt_stay u₂ d₂ ha2 t ht1 ht2
        · unfold readNbr; rw [hdp']; exact hallS _ (List.mem_toFinset.mpr (List.getElem_mem _))
      · -- Interior vertex `0 < k < P.length - 1`: two distinct neighbors `P[k-1] ≠ P[k+1]`!
        obtain ⟨dp, hdp⟩ := hch (k - 1) (by omega)
        have hdp' : (boxGraph m).nbr (P[k]'hk) (oppDir dp) = some (P[k - 1]'(by omega)) := by
          have := boxGraph_nbr_symm hdp
          convert this using 2; congr 1; omega
        obtain ⟨dn, hdn⟩ := hch k (by omega)
        have hne_d : oppDir dp ≠ dn := by
          intro heq
          rw [heq] at hdp'
          have hveq : P[k - 1]'(by omega) = P[k + 1]'(by omega) := Option.some.inj (hdp'.symm.trans hdn)
          have hinj := List.nodup_iff_injective_getElem.mp hPnodup
          have hfin : (⟨k - 1, by omega⟩ : Fin P.length) = ⟨k + 1, by omega⟩ := hinj hveq
          have : k - 1 = k + 1 := congrArg Fin.val hfin
          omega
        refine ⟨oppDir dp, dn, hne_d, fun t ht1 ht2 hallS => ⟨?_, ?_⟩⟩
        · unfold readNbr; rw [hdp']; exact hallS _ (List.mem_toFinset.mpr (List.getElem_mem _))
        · unfold readNbr; rw [hdn]; exact hallS _ (List.mem_toFinset.mpr (List.getElem_mem _))

/-! ## 4. Backward flip chain from a late flip at `t ≥ K_H` -/

/-- If a site flips at `t_flip ∈ [K_H, K₀)`, and every site rings in every `K_Δ` grid block
covering `[K_T, K_H]`, then there is a simple path in `FlipSet(col)` of length at least
`(K_H - K_T) / (2 * K_Δ) + 1`! -/
lemma late_flip_chain {m K₀ K_T K_H K_Δ : ℕ} (ext : Bool) (s : Box m → Bool)
    (ω : Fin K₀ → Box m → Bool) (hnc : NoCollision ω)
    (hT_le : K_T ≤ K_H) (hH_le : K_H ≤ K₀) (hΔ_pos : 0 < K_Δ)
    (hallT : ∀ u : Box m, ∃ (t₀ : ℕ) (_ht₀ : t₀ < K_T), ω ⟨t₀, by omega⟩ u = true)
    (hgrid : ∀ u : Box m, ∀ t1 t2 : ℕ, K_T ≤ t1 → t1 + 2 * K_Δ ≤ t2 → (ht2 : t2 ≤ K_H) →
      ∃ t : ℕ, t1 ≤ t ∧ ∃ ht : t < t2, ω ⟨t, by omega⟩ u = true)
    {v₀ : Box m} {t₀ : ℕ} (ht₀1 : K_H ≤ t₀) (ht₀2 : t₀ < K₀)
    (hflip₀ : boxTraj ext s ω (t₀ + 1) v₀ ≠ boxTraj ext s ω t₀ v₀) :
    let col := boxTraj ext s ω t₀ v₀
    ∃ (L : List (Box m)),
      L.Nodup ∧
      (∀ w ∈ L, inFlipSet ext s ω K_T col w) ∧
      BoxPath L ∧
      K_H - K_T < L.length * (2 * K_Δ) := by
  intro col
  have hbool_not : ∀ a b : Bool, a ≠ b → a = !b := by decide
  have hbool_ne_not : ∀ b : Bool, (!b) ≠ b := by decide
  -- Helper: any site `u` flipping `col → !col` at `t ∈ [K_T, K₀)` belongs to `FlipSet(col)`.
  have hmem_flip : ∀ (u : Box m) (t : ℕ), K_T ≤ t → t < K₀ →
      boxTraj ext s ω t u = col → boxTraj ext s ω (t + 1) u = !col →
      inFlipSet ext s ω K_T col u := by
    intro u t ht1 ht2 h1 h2
    obtain ⟨t_r, ht_r, hrt⟩ := hallT u
    have hfl : boxTraj ext s ω (t + 1) u ≠ boxTraj ext s ω t u := by
      rw [h1, h2]; exact hbool_ne_not col
    have hK0 : boxTraj ext s ω K₀ u = !col := by
      rw [flip_after_first_ring_permanent ext s ω hnc ht2 hfl ⟨t_r, by omega, hrt⟩ K₀ (by omega) le_rfl, h2]
    have hKT_eq : boxTraj ext s ω K_T u = col := by
      by_contra hne
      have hT_neg : boxTraj ext s ω K_T u = !col := hbool_not _ _ hne
      have hex_gen : ∀ t' : ℕ, K_T ≤ t' → boxTraj ext s ω t' u = col →
          ∃ s₁, K_T ≤ s₁ ∧ s₁ < t' ∧
            boxTraj ext s ω s₁ u = !col ∧ boxTraj ext s ω (s₁ + 1) u = col := by
        intro t'
        induction t' with
        | zero =>
          intro hkt' hcol'
          have hkt0 : K_T = 0 := by omega
          rw [hkt0] at hT_neg
          exact absurd (hT_neg.symm.trans hcol') (hbool_ne_not col)
        | succ t' ih =>
          intro hkt' hcol'
          by_cases hbase : K_T = t' + 1
          · rw [← hbase] at hcol'
            exact absurd (hT_neg.symm.trans hcol') (hbool_ne_not col)
          · by_cases hp : boxTraj ext s ω t' u = !col
            · exact ⟨t', by omega, Nat.lt_succ_self _, hp, hcol'⟩
            · have hp' : boxTraj ext s ω t' u = col := by
                have := hbool_not _ _ hp; simpa using this
              obtain ⟨s₁, a1, a2, a3, a4⟩ := ih (by omega) hp'
              exact ⟨s₁, a1, by omega, a3, a4⟩
      obtain ⟨s₁, hs1, hs2, hfl1, hfl2⟩ := hex_gen t ht1 h1
      have hfl' : boxTraj ext s ω (s₁ + 1) u ≠ boxTraj ext s ω s₁ u := by
        rw [hfl1, hfl2]; exact (hbool_ne_not col).symm
      have hperm := flip_after_first_ring_permanent ext s ω hnc (by omega : s₁ < K₀) hfl'
        ⟨t_r, by omega, hrt⟩ (t + 1) (by omega) (by omega)
      rw [h2, hfl2] at hperm
      exact hbool_ne_not col hperm
    exact ⟨hKT_eq, hK0⟩
  -- Strong induction on `t` to build a Nodup chain from `(u, t)` down to `K_T`!
  have hchain : ∀ (t : ℕ), K_T ≤ t → t < K₀ → ∀ (u : Box m),
      boxTraj ext s ω t u = col → boxTraj ext s ω (t + 1) u = !col →
      ∃ (L : List (Box m)) (hne : L ≠ []),
        L.Nodup ∧
        L.head hne = u ∧
        (∀ w ∈ L, inFlipSet ext s ω K_T col w) ∧
        (∀ w ∈ L, ∃ tw ≤ t, K_T ≤ tw ∧ tw < K₀ ∧
          boxTraj ext s ω tw w = col ∧ boxTraj ext s ω (tw + 1) w = !col) ∧
        BoxPath L ∧
        min t K_H - K_T < L.length * (2 * K_Δ) := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro ht1 ht2 u hu1 hu2
      have hfl_u : boxTraj ext s ω (t + 1) u ≠ boxTraj ext s ω t u := by
        rw [hu1, hu2]; exact hbool_ne_not col
      have hinfo := flip_implies_ring ext s ω ht2 hfl_u
      have hvu : voteG (boxGraph m) ext (boxTraj ext s ω t) u = !col := by
        rw [hinfo.2.1, hu1]
      -- Find earliest `ts ∈ [K_T, t]` such that for all `s' ∈ [ts, t]`, `boxTraj s' u = col` and `voteG (boxTraj s') u = !col`
      have hex_ts : ∃ ts, K_T ≤ ts ∧ ts ≤ t ∧
          (∀ s', ts ≤ s' → s' ≤ t → boxTraj ext s ω s' u = col ∧ voteG (boxGraph m) ext (boxTraj ext s ω s') u = !col) :=
        ⟨t, ht1, le_rfl, fun s' h1 h2 => by
          have : s' = t := by omega
          subst this
          exact ⟨hu1, hvu⟩⟩
      let ts := Nat.find hex_ts
      obtain ⟨hts1, hts2, hts_prop⟩ := Nat.find_spec hex_ts
      -- `u` cannot ring at any `s' ∈ [ts, t)` (otherwise `u` would flip to `!col` at `s'+1 ≤ t`, contradicting `hts_prop`!)
      have hno_ring : ∀ s' : ℕ, ts ≤ s' → (hs2 : s' < t) → ω ⟨s', by omega⟩ u = false := by
        intro s' hs1 hs2
        by_contra hne
        have hrt : ω ⟨s', by omega⟩ u = true := Bool.eq_true_of_not_eq_false hne
        have hstep : boxTraj ext s ω (s' + 1) u = !col := by
          rw [boxTraj_succ ext s ω (by omega : s' < K₀)]
          unfold stepClocks
          simp only [hrt, ↓reduceIte]
          exact (hts_prop s' hs1 (by omega)).2
        have hcol := (hts_prop (s' + 1) (by omega) (by omega)).1
        rw [hstep] at hcol
        exact hbool_ne_not col hcol
      -- Hence `min t K_H - ts < 2 * K_Δ`!
      have hgap : min t K_H - ts < 2 * K_Δ := by
        by_contra hge
        push Not at hge
        have hm1 : min t K_H ≤ t := min_le_left t K_H
        have hm2 : min t K_H ≤ K_H := min_le_right t K_H
        by_cases htsH : ts ≤ min t K_H
        · obtain ⟨r_t, hr1, hr2, hrt⟩ := hgrid u ts (min t K_H) hts1 (by omega) hm2
          have hrf := hno_ring r_t hr1 (lt_of_lt_of_le hr2 hm1)
          rw [hrt] at hrf; cases hrf
        · omega
      by_cases hts_base : ts = K_T
      · -- Base case: unstable all the way back to `K_T`, so `[u]` suffices!
        refine ⟨[u], List.cons_ne_nil _ _, List.nodup_singleton u, rfl,
          fun w hw => by rw [List.mem_singleton.mp hw]; exact hmem_flip u t ht1 ht2 hu1 hu2,
          fun w hw => by rw [List.mem_singleton.mp hw]; exact ⟨t, le_rfl, ht1, ht2, hu1, hu2⟩,
          boxPath_singleton u, ?_⟩
        simp only [List.length_singleton, one_mul]; omega
      · -- Inductive step: `K_T < ts`, so at tick `ts - 1` `u` was NOT yet unstable (since `u` stayed `col`!)
        have hts_pos : K_T < ts := by omega
        have hu_prev : boxTraj ext s ω (ts - 1) u = col := by
          by_contra hne
          have hfl_p : boxTraj ext s ω ts u ≠ boxTraj ext s ω (ts - 1) u := by
            rw [(hts_prop ts le_rfl hts2).1]; exact Ne.symm hne
          obtain ⟨t_r, ht_r, hrt⟩ := hallT u
          have hperm := flip_after_first_ring_permanent ext s ω hnc (by omega : ts - 1 < K₀)
            (by simpa [show ts - 1 + 1 = ts by omega] using hfl_p) ⟨t_r, by omega, hrt⟩
            (t + 1) (by omega) (by omega)
          rw [show ts - 1 + 1 = ts by omega, (hts_prop ts le_rfl hts2).1, hu2] at hperm
          exact hbool_ne_not col hperm
        have hvote_prev : voteG (boxGraph m) ext (boxTraj ext s ω (ts - 1)) u = col := by
          by_contra hne
          have hvp : voteG (boxGraph m) ext (boxTraj ext s ω (ts - 1)) u = !col := hbool_not _ _ hne
          have hmin := Nat.find_min hex_ts (show ts - 1 < ts by omega)
          apply hmin
          refine ⟨by omega, by omega, fun s' h1 h2 => ?_⟩
          by_cases heq : s' = ts - 1
          · subst heq; exact ⟨hu_prev, hvp⟩
          · exact hts_prop s' (by omega) h2
        -- Since `voteG` changed from `col` at `ts - 1` to `!col` at `ts`, some axial neighbor `w`
        -- of `u` MUST have changed from `col` to `!col` at tick `ts - 1`!
        have hex_nbr : ∃ d : Fin 4, ∃ w : Box m,
            (boxGraph m).nbr u d = some w ∧
            boxTraj ext s ω (ts - 1) w = col ∧ boxTraj ext s ω ts w = !col := by
          by_contra hall
          push Not at hall
          have hvote_ts := (hts_prop ts le_rfl hts2).2
          have hdir : ∀ d : Fin 4,
              readNbr (boxGraph m) ext (boxTraj ext s ω (ts - 1)) u d = col →
              readNbr (boxGraph m) ext (boxTraj ext s ω ts) u d = col := by
            intro d hd
            unfold readNbr at hd ⊢
            cases hnb : (boxGraph m).nbr u d with
            | none => simpa [hnb] using hd
            | some w =>
              simp only [hnb] at hd ⊢
              have hne := hall d w hnb hd
              have := hbool_not _ _ hne
              simpa using this
          unfold voteG at hvote_prev hvote_ts
          rw [hu_prev] at hvote_prev
          rw [(hts_prop ts le_rfl hts2).1] at hvote_ts
          have hmono := maj5_mono_col col _ _ _ _ _ _ _ _ (hdir 0) (hdir 1) (hdir 2) (hdir 3) hvote_prev
          rw [hvote_ts] at hmono
          exact hbool_ne_not col hmono
        obtain ⟨d, w, hnb, hw1, hw2⟩ := hex_nbr
        obtain ⟨rest, hrest_ne, hrest_nodup, hrest_hd, hrest_fl, hrest_tw, hrest_ch, hrest_len⟩ :=
          ih (ts - 1) (by omega) (by omega) (by omega) w hw1 (by simpa [show ts - 1 + 1 = ts by omega] using hw2)
        have hu_not_rest : u ∉ rest := by
          intro hmem
          obtain ⟨tw, htw_le, htw1, htw2, htw_c1, htw_c2⟩ := hrest_tw u hmem
          obtain ⟨t_r, ht_r, hrt⟩ := hallT u
          have hfl' : boxTraj ext s ω (tw + 1) u ≠ boxTraj ext s ω tw u := by
            rw [htw_c1, htw_c2]; exact hbool_ne_not col
          have hperm := flip_after_first_ring_permanent ext s ω hnc htw2 hfl'
            ⟨t_r, by omega, hrt⟩ t (by omega) (by omega)
          rw [hu1, htw_c2] at hperm
          exact hbool_ne_not col hperm.symm
        refine ⟨u :: rest, List.cons_ne_nil _ _, List.nodup_cons.mpr ⟨hu_not_rest, hrest_nodup⟩, rfl, ?_, ?_, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hmem_flip x t ht1 ht2 hu1 hu2
          · exact hrest_fl x hx'
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact ⟨t, le_rfl, ht1, ht2, hu1, hu2⟩
          · obtain ⟨tw, htw1, htw2, htw3, htw4, htw5⟩ := hrest_tw x hx'
            exact ⟨tw, by omega, htw2, htw3, htw4, htw5⟩
        · cases rest with
          | nil => contradiction
          | cons r rs =>
            simp only [List.head_cons] at hrest_hd
            subst hrest_hd
            exact boxPath_cons hnb hrest_ch
        · rw [List.length_cons, Nat.succ_mul]
          -- `min t K_H - K_T ≤ (min t K_H - ts) + (min (ts - 1) K_H - K_T) + 1`
          have hsplit : min t K_H - K_T ≤ (min t K_H - ts) + (min (ts - 1) K_H - K_T) + 1 := by omega
          omega
  -- Apply `hchain` at `(v₀, t₀)`!
  have hu2 : boxTraj ext s ω (t₀ + 1) v₀ = !col := hbool_not _ _ hflip₀
  obtain ⟨L, hLne, hLnodup, _, hLfl, _, hLch, hLlen⟩ := hchain t₀ (by omega) ht₀2 v₀ rfl hu2
  rw [Nat.min_eq_right ht₀1] at hLlen
  exact ⟨L, hLnodup, hLfl, hLch, hLlen⟩

/-- **Main Theorem of `LateFlips.lean`**:
If some site flips at `t₀ ∈ [K_H, K₀)` and `(2*L + 1)^2 < (K_H - K_T) / (2 * K_Δ)`,
then there exist a root `x : Box (2*r)` and color `col : Bool` such that inside `U(x, L)`,
the `col`-component of `x` at tick `K_T` reaches distance `L` from `x` and contains no
initial `2×2` `col`-anchor! -/
theorem late_flip_forces_unanchored_path {r K₀ K_T K_H K_Δ L : ℕ}
    (ext : Bool) (s : Box (2 * r) → Bool) (ω : Fin K₀ → Box (2 * r) → Bool)
    (hnc : NoCollision ω) (hT_le : K_T ≤ K_H) (hH_le : K_H ≤ K₀) (hΔ_pos : 0 < K_Δ)
    (hL_pos : 0 < L)
    (hbig : (2 * L + 1) ^ 2 * (2 * K_Δ) ≤ K_H - K_T)
    (hallT : ∀ u : Box (2 * r), ∃ (t₀ : ℕ) (_ht₀ : t₀ < K_T), ω ⟨t₀, by omega⟩ u = true)
    (hgrid : ∀ u : Box (2 * r), ∀ t1 t2 : ℕ, K_T ≤ t1 → t1 + 2 * K_Δ ≤ t2 → (ht2 : t2 ≤ K_H) →
      ∃ t : ℕ, t1 ≤ t ∧ ∃ ht : t < t2, ω ⟨t, by omega⟩ u = true)
    {v₀ : Box (2 * r)} {t₀ : ℕ} (ht₀1 : K_H ≤ t₀) (ht₀2 : t₀ < K₀)
    (hflip₀ : boxTraj ext s ω (t₀ + 1) v₀ ≠ boxTraj ext s ω t₀ v₀) :
    ∃ (x : Box (2 * r)) (col : Bool),
      -- (1) There is a `col`-path at `K_T` inside `U(x, L)` from `x` to distance `L`
      (∃ (P : List (Box (2 * r))) (hne : P ≠ []),
        P.head hne = x ∧ boxDist (P.getLast hne) x = L ∧
        (∀ w ∈ P, boxDist w x ≤ L ∧ boxTraj ext s ω K_T w = col) ∧
        BoxPath P) ∧
      -- (2) Every `col`-path at `K_T` inside `U(x, L)` starting at `x` avoids all initial `2×2` `col`-anchors
      (∀ (P : List (Box (2 * r))) (hne : P ≠ []),
        P.head hne = x →
        (∀ w ∈ P, boxDist w x ≤ L ∧ boxTraj ext s ω K_T w = col) →
        BoxPath P →
        ∀ w ∈ P, ¬ isAnchor s col w) := by
  let col := boxTraj ext s ω t₀ v₀
  obtain ⟨chain, hnodup, hflip, hch, hlen⟩ :=
    late_flip_chain ext s ω hnc hT_le hH_le hΔ_pos hallT hgrid ht₀1 ht₀2 hflip₀
  have hchain_big : (2 * L + 1) ^ 2 < chain.length := by nlinarith
  -- Find a vertex `x ∈ chain` outside `U(u_att, L)` for any attachment `u_att` of `chain`'s FlipSet component!
  have hex_x : ∃ x ∈ chain, ∀ (u : Box (2 * r)) (d : Fin 4),
      isAttachment ext s ω K_T col u d →
      (∃ (Q : List (Box (2 * r))) (hne : Q ≠ []),
        Q.head hne = x ∧ Q.getLast hne = u ∧
        (∀ w ∈ Q, inFlipSet ext s ω K_T col w) ∧
        BoxPath Q) →
      L < boxDist u x := by
    by_cases hatt : ∃ (u : Box (2 * r)) (d : Fin 4) (y : Box (2 * r)),
        y ∈ chain ∧ isAttachment ext s ω K_T col u d ∧
        (∃ (Q : List (Box (2 * r))) (hne : Q ≠ []),
          Q.head hne = y ∧ Q.getLast hne = u ∧
          (∀ w ∈ Q, inFlipSet ext s ω K_T col w) ∧
          BoxPath Q)
    · obtain ⟨u0, d0, y0, hy0, ha0, hconn0⟩ := hatt
      -- Since `chain.toFinset.card = chain.length > (2*L + 1)^2 ≥ |U(u0, L)|`, pick `x ∈ chain \ U(u0, L)`!
      have hcard_chain : (Finset.univ.filter (fun w : Box (2 * r) => boxDist w u0 ≤ L)).card <
          chain.toFinset.card := by
        rw [List.toFinset_card_of_nodup hnodup]
        exact lt_of_le_of_lt (card_ball_le u0 L) hchain_big
      have hex_not : ∃ x ∈ chain.toFinset, x ∉ Finset.univ.filter (fun w => boxDist w u0 ≤ L) := by
        by_contra hall
        push Not at hall
        exact not_le_of_gt hcard_chain (Finset.card_le_card hall)
      obtain ⟨x, hx_fin, hx_out⟩ := hex_not
      have hx : x ∈ chain := List.mem_toFinset.mp hx_fin
      have hdist_x : L < boxDist u0 x := by
        rw [boxDist_symm]; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hx_out; exact hx_out
      refine ⟨x, hx, fun u d ha hconn_xu => ?_⟩
      -- Helper: path concatenation on `FlipSet` chains
      have hcat : ∀ {A B : List (Box (2 * r))} (hA : A ≠ []) (hB : B ≠ []),
          A.getLast hA = B.head hB →
          BoxPath A → BoxPath B →
          (∀ w ∈ A, inFlipSet ext s ω K_T col w) →
          (∀ w ∈ B, inFlipSet ext s ω K_T col w) →
          ∃ (C : List (Box (2 * r))) (hC : C ≠ []),
            C.head hC = A.head hA ∧ C.getLast hC = B.getLast hB ∧
            (∀ w ∈ C, inFlipSet ext s ω K_T col w) ∧
            BoxPath C := by
        intro A B hA hB hjoin hcA hcB hfA hfB
        cases B with
        | nil => contradiction
        | cons b bs =>
          simp only [List.head_cons] at hjoin
          cases bs with
          | nil =>
            refine ⟨A, hA, rfl, by simpa using hjoin, hfA, hcA⟩
          | cons b2 bs2 =>
            refine ⟨A ++ (b2 :: bs2), List.append_ne_nil_of_left_ne_nil hA _,
              List.head_append_of_ne_nil hA, by simp, ?_, ?_⟩
            · intro w hw
              rcases List.mem_append.mp hw with h1 | h2
              · exact hfA w h1
              · exact hfB w (List.mem_cons_of_mem b h2)
            · intro i hi
              have hi_lt : i + 1 < A.length + (b2 :: bs2).length := by simpa using hi
              by_cases hi1 : i + 1 < A.length
              · rw [List.getElem_append_left (by omega), List.getElem_append_left hi1]
                exact hcA i hi1
              · by_cases hi2 : i + 1 = A.length
                · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
                  have h1 : A[i]'(by omega) = b := by
                    rw [show A[i]'(by omega) = A.getLast hA by rw [List.getLast_eq_getElem hA]; congr 1; omega]
                    exact hjoin
                  have h2 : (b2 :: bs2)[i + 1 - A.length]'(by omega) = b2 := by
                    simp [show i + 1 - A.length = 0 by omega]
                  rw [h1, h2]
                  exact hcB 0 (by simp)
                · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
                  have hige : A.length ≤ i := by omega
                  have hlen_b : (b2 :: bs2).length = bs2.length + 1 := rfl
                  have hi_lt' : i + 1 < A.length + (bs2.length + 1) := by omega
                  have hst := hcB (i - A.length + 1) (by simp only [List.length_cons]; omega)
                  have heq1 : (b2 :: bs2)[i - A.length]'(by omega) =
                      (b :: b2 :: bs2)[i - A.length + 1]'(by simp only [List.length_cons]; omega) := rfl
                  have heq2 : (b2 :: bs2)[i + 1 - A.length]'(by omega) =
                      (b :: b2 :: bs2)[i - A.length + 1 + 1]'(by simp only [List.length_cons]; omega) := by
                    have : i + 1 - A.length = i - A.length + 1 := by omega
                    simp [this]
                  rw [heq1, heq2]; exact hst
      -- Connect `y0` to `x` along `chain` (forward or reversed subsegment)
      have hconn_y0x : ∃ (M : List (Box (2 * r))) (hM : M ≠ []),
          M.head hM = y0 ∧ M.getLast hM = x ∧
          (∀ w ∈ M, inFlipSet ext s ω K_T col w) ∧
          BoxPath M := by
        obtain ⟨iy, hiy, rfl⟩ := List.getElem_of_mem hy0
        obtain ⟨ix, hix, rfl⟩ := List.getElem_of_mem hx
        have hsub : ∀ i j : ℕ, (hi : i < chain.length) → (hj : j < chain.length) → i ≤ j →
            ∃ (M : List (Box (2 * r))) (hM : M ≠ []),
              M.head hM = chain[i]'hi ∧ M.getLast hM = chain[j]'hj ∧
              (∀ w ∈ M, inFlipSet ext s ω K_T col w) ∧
              BoxPath M := by
          intro i j hi hj hij
          let M := (chain.drop i).take (j - i + 1)
          have hMlen : M.length = j - i + 1 := by simp [M]; omega
          have hMne : M ≠ [] := by intro h; rw [h] at hMlen; simp at hMlen
          have hMel : ∀ k : ℕ, (hk : k < M.length) → M[k]'hk = chain[i + k]'(by omega) := by
            intro k hk; simp [M]
          refine ⟨M, hMne, ?_, ?_, ?_, ?_⟩
          · rw [List.head_eq_getElem_zero, hMel 0 (by omega)]; simp
          · rw [List.getLast_eq_getElem, hMel (M.length - 1) (by omega)]; congr 1; omega
          · intro w hw
            obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
            rw [hMel k hk]; exact hflip _ (List.getElem_mem _)
          · intro k hk
            rw [hMel k (by omega), hMel (k + 1) hk]
            simpa [Nat.add_assoc] using hch (i + k) (by omega)
        rcases le_total iy ix with hle | hle
        · exact hsub iy ix hiy hix hle
        · obtain ⟨M, hMne, hMhd, hMlast, hMfl, hMch⟩ := hsub ix iy hix hiy hle
          refine ⟨M.reverse, List.reverse_ne_nil_iff.mpr hMne,
            by rw [List.head_reverse, hMlast], by rw [List.getLast_reverse, hMhd],
            fun w hw => hMfl w (List.mem_reverse.mp hw), boxPath_reverse hMch⟩
      -- Chain `u0 <- y0 -> x -> u`
      obtain ⟨Q0, hQ0ne, hQ0hd, hQ0last, hQ0fl, hQ0ch⟩ := hconn0
      obtain ⟨M, hMne, hMhd, hMlast, hMfl, hMch⟩ := hconn_y0x
      obtain ⟨Q1, hQ1ne, hQ1hd, hQ1last, hQ1fl, hQ1ch⟩ := hconn_xu
      obtain ⟨C1, hC1ne, hC1hd, hC1last, hC1fl, hC1ch⟩ :=
        hcat (List.reverse_ne_nil_iff.mpr hQ0ne) hMne
          (by rw [List.getLast_reverse, hQ0hd, hMhd])
          (boxPath_reverse hQ0ch) hMch (fun w hw => hQ0fl w (List.mem_reverse.mp hw)) hMfl
      obtain ⟨C2, hC2ne, hC2hd, hC2last, hC2fl, hC2ch⟩ :=
        hcat hC1ne hQ1ne (by rw [hC1last, hMlast, hQ1hd]) hC1ch hQ1ch hC1fl hQ1fl
      have huniq := unique_attachment_in_flipComp ext s ω hnc (by omega : K_T ≤ K₀) hallT ha0 ha
        ⟨C2, hC2ne, by rw [hC2hd, hC1hd, List.head_reverse, hQ0last], by rw [hC2last, hQ1last], hC2fl, hC2ch⟩
      rw [← huniq.1]
      exact hdist_x
    · have hne : chain ≠ [] := by intro h; rw [h] at hchain_big; simp at hchain_big
      refine ⟨chain.head hne, List.head_mem hne, fun u d ha hconn => ?_⟩
      exact absurd ⟨u, d, chain.head hne, List.head_mem hne, ha, hconn⟩ hatt
  obtain ⟨x, hx_mem, hx_far⟩ := hex_x
  refine ⟨x, col, ?_, ?_⟩
  · -- (1) Since `chain` is Nodup with length > `(2*L + 1)^2 ≥ |U(x, L)|`, some vertex `z ∈ chain` has `boxDist z x > L`.
    -- Follow `chain` from `x` to `z` and stop at the first vertex reaching distance `L`!
    have hcard_x : (Finset.univ.filter (fun w : Box (2 * r) => boxDist w x ≤ L)).card <
        chain.toFinset.card := by
      rw [List.toFinset_card_of_nodup hnodup]
      exact lt_of_le_of_lt (card_ball_le x L) hchain_big
    have hex_z : ∃ z ∈ chain.toFinset, z ∉ Finset.univ.filter (fun w => boxDist w x ≤ L) := by
      by_contra hall; push Not at hall
      exact not_le_of_gt hcard_x (Finset.card_le_card hall)
    obtain ⟨z, hz_fin, hz_out⟩ := hex_z
    have hz : z ∈ chain := List.mem_toFinset.mp hz_fin
    have hdist_z : L < boxDist z x := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hz_out; exact hz_out
    -- Extract a path `M` along `chain` from `x` to `z`
    obtain ⟨ix, hix, rfl⟩ := List.getElem_of_mem hx_mem
    obtain ⟨iz, hiz, rfl⟩ := List.getElem_of_mem hz
    have hsubM : ∃ (M : List (Box (2 * r))) (hM : M ≠ []),
        M.head hM = chain[ix]'hix ∧ M.getLast hM = chain[iz]'hiz ∧
        (∀ w ∈ M, inFlipSet ext s ω K_T col w) ∧
        BoxPath M := by
      have hseg : ∀ i j : ℕ, (hi : i < chain.length) → (hj : j < chain.length) → i ≤ j →
          ∃ (M : List (Box (2 * r))) (hM : M ≠ []),
            M.head hM = chain[i]'hi ∧ M.getLast hM = chain[j]'hj ∧
            (∀ w ∈ M, inFlipSet ext s ω K_T col w) ∧
            BoxPath M := by
        intro i j hi hj hij
        let M := (chain.drop i).take (j - i + 1)
        have hMlen : M.length = j - i + 1 := by simp [M]; omega
        have hMne : M ≠ [] := by intro h; rw [h] at hMlen; simp at hMlen
        have hMel : ∀ k : ℕ, (hk : k < M.length) → M[k]'hk = chain[i + k]'(by omega) := by
          intro k hk; simp [M]
        refine ⟨M, hMne, ?_, ?_, ?_, ?_⟩
        · rw [List.head_eq_getElem_zero, hMel 0 (by omega)]; simp
        · rw [List.getLast_eq_getElem, hMel (M.length - 1) (by omega)]; congr 1; omega
        · intro w hw
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
          rw [hMel k hk]; exact hflip _ (List.getElem_mem _)
        · intro k hk
          rw [hMel k (by omega), hMel (k + 1) hk]
          simpa [Nat.add_assoc] using hch (i + k) (by omega)
      rcases le_total ix iz with hle | hle
      · exact hseg ix iz hix hiz hle
      · obtain ⟨M, hMne, hMhd, hMlast, hMfl, hMch⟩ := hseg iz ix hiz hix hle
        refine ⟨M.reverse, List.reverse_ne_nil_iff.mpr hMne,
          by rw [List.head_reverse, hMlast], by rw [List.getLast_reverse, hMhd],
          fun w hw => hMfl w (List.mem_reverse.mp hw), boxPath_reverse hMch⟩
    obtain ⟨M, hMne, hMhd, hMlast, hMfl, hMch⟩ := hsubM
    -- Take the FIRST index `k` in `M` with `boxDist (M[k]) x ≥ L`!
    have hex_k : ∃ k : ℕ, ∃ hk : k < M.length, L ≤ boxDist (M[k]'hk) (chain[ix]'hix) := by
      refine ⟨M.length - 1, by have := List.length_pos_of_ne_nil hMne; omega, ?_⟩
      rw [← List.getLast_eq_getElem hMne, hMlast]; omega
    let k0 := Nat.find hex_k
    obtain ⟨hk0_lt, hk0_ge⟩ := Nat.find_spec hex_k
    have hk0_lt' : k0 < M.length := hk0_lt
    have hk0_ge' : L ≤ boxDist (M[k0]'hk0_lt') (chain[ix]'hix) := hk0_ge
    have hk0_pos : 0 < k0 := by
      by_contra h0
      have hk0z : k0 = 0 := by omega
      have h0eq : M[k0]'hk0_lt' = chain[ix]'hix := by
        simp only [hk0z]; rw [← List.head_eq_getElem_zero hMne, hMhd]
      rw [h0eq, boxDist_self] at hk0_ge'; omega
    have hk0_eq : boxDist (M[k0]'hk0_lt') (chain[ix]'hix) = L := by
      have hprev_lt : boxDist (M[k0 - 1]'(by omega)) (chain[ix]'hix) < L := by
        by_contra hge; push Not at hge
        exact Nat.find_min hex_k (show k0 - 1 < k0 by omega) ⟨by omega, hge⟩
      obtain ⟨d, hd⟩ := hMch (k0 - 1) (by omega)
      have hstep1 : boxDist (M[k0]'hk0_lt') (M[k0 - 1]'(by omega)) = 1 := by
        rw [boxDist_symm]; convert boxDist_nbr hd using 2; congr 1; omega
      have htri := boxDist_triangle (M[k0]'hk0_lt') (M[k0 - 1]'(by omega)) (chain[ix]'hix)
      omega
    let P := M.take (k0 + 1)
    have hPlen : P.length = k0 + 1 := by simp [P]; omega
    have hPne : P ≠ [] := by intro h; rw [h] at hPlen; simp at hPlen
    refine ⟨P, hPne, ?_, ?_, ?_, ?_⟩
    · rw [List.head_eq_getElem_zero hPne, List.getElem_take, ← List.head_eq_getElem_zero hMne, hMhd]
    · rw [List.getLast_eq_getElem hPne]
      have hel : P[P.length - 1]'(by omega) = M[k0]'hk0_lt' := by
        rw [List.getElem_take]; congr 1; omega
      rw [hel, hk0_eq]
    · intro w hw
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
      rw [List.getElem_take]
      refine ⟨?_, (hMfl _ (List.getElem_mem _)).1⟩
      by_cases hjeq : j = k0
      · subst hjeq; exact hk0_eq.le
      · by_contra hgt; push Not at hgt
        exact Nat.find_min hex_k (show j < k0 by omega) ⟨by omega, hgt.le⟩
    · intro j hj
      rw [List.getElem_take, List.getElem_take]
      exact hMch j (by omega)
  · -- (2) Any `col`-path `P` inside `U(x, L)` starting at `x` stays inside `FlipSet(col)`, hence avoids all anchors!
    intro P hPne hPhead hPball hPch w hw
    have hP_flip : ∀ i : ℕ, (hi : i < P.length) →
        inFlipSet ext s ω K_T col (P[i]'hi) ∧
        (∃ (Q : List (Box (2 * r))) (hne : Q ≠ []),
          Q.head hne = x ∧ Q.getLast hne = P[i]'hi ∧
          (∀ z ∈ Q, inFlipSet ext s ω K_T col z) ∧
          BoxPath Q) := by
      intro i
      induction i with
      | zero =>
        intro hi
        have h0 : P[0]'hi = x := by rw [← List.head_eq_getElem_zero hPne, hPhead]
        rw [h0]
        exact ⟨hflip x hx_mem, [x], List.cons_ne_nil _ _, rfl, rfl,
          fun z hz => by rw [List.mem_singleton.mp hz]; exact hflip x hx_mem, boxPath_singleton x⟩
      | succ i ih =>
        intro hi
        obtain ⟨hfl_i, Q, hQne, hQhd, hQlast, hQfl, hQch⟩ := ih (by omega)
        obtain ⟨d, hd⟩ := hPch i hi
        have hfl_next : inFlipSet ext s ω K_T col (P[i + 1]'hi) := by
          by_contra hnot
          have hatt : isAttachment ext s ω K_T col (P[i]'(by omega)) d := by
            refine ⟨hfl_i, ?_, ?_⟩
            · unfold readNbr; rw [hd]; exact (hPball _ (List.getElem_mem _)).2
            · intro z hz; rw [← Option.some.inj (hd.symm.trans hz)]; exact hnot
          have hfar := hx_far (P[i]'(by omega)) d hatt ⟨Q, hQne, hQhd, hQlast, hQfl, hQch⟩
          have hle := (hPball (P[i]'(by omega)) (List.getElem_mem (by omega))).1
          omega
        refine ⟨hfl_next, Q ++ [P[i + 1]'hi], by simp, ?_, by simp, ?_, ?_⟩
        · rw [List.head_append_of_ne_nil hQne, hQhd]
        · intro z hz
          rcases List.mem_append.mp hz with hz1 | hz2
          · exact hQfl z hz1
          · rw [List.mem_singleton.mp hz2]; exact hfl_next
        · exact boxPath_append_singleton hQne hQch (by rwa [hQlast])
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    have hfl_w := (hP_flip i hi).1
    intro hanc
    have hperm := isAnchor_permanent ext s ω hanc K₀ le_rfl
    rw [hfl_w.2] at hperm
    cases col <;> simp at hperm

end MO270761


/-!
# Proof of Finite-Test Hypothesis (H) (`ProofH.lean`)

Formalizes Sections 3–5 of `@bug2k4`'s `Proof.md` using `BlockQueries.lean` (`BlockSearch.Search.stage_bound`),
`LateFlips.lean`, and `TilePercolation.lean`, proving `theorem exists_H : HypH`!
-/

namespace MO270761

/-! ## 1. Generic history-driven adaptive search builder (`mkSearch`) -/

section MkSearch

variable {ι : Type} [DecidableEq ι] [Fintype ι]

/-- Run a deterministic history-driven selector `choose : List (ι × BlockSearch.Letter) → Option ι`
for `t` steps on input `x : BlockSearch.Input ι`, returning the history list of queried
`(address, letter)` pairs (without duplicates). -/
def runHist (choose : List (ι × BlockSearch.Letter) → Option ι)
    (x : BlockSearch.Input ι) : ℕ → List (ι × BlockSearch.Letter)
  | 0 => []
  | t + 1 =>
    let h := runHist choose x t
    match choose h with
    | none => h
    | some i => if i ∈ h.map Prod.fst then h else h ++ [(i, x i)]

/-- Address queried at step `t` by `runHist`. -/
def runAsk (choose : List (ι × BlockSearch.Letter) → Option ι)
    (x : BlockSearch.Input ι) (t : ℕ) : Option ι :=
  let h := runHist choose x t
  match choose h with
  | none => none
  | some i => if i ∈ h.map Prod.fst then none else some i

lemma mem_runHist_iff (choose : List (ι × BlockSearch.Letter) → Option ι)
    (x : BlockSearch.Input ι) (i : ι) :
    ∀ t : ℕ, i ∈ (runHist choose x t).map Prod.fst ↔ ∃ s < t, runAsk choose x s = some i := by
  intro t
  induction t with
  | zero => simp [runHist]
  | succ t ih =>
    simp only [runHist]
    cases hc : choose (runHist choose x t) with
    | none =>
      rw [ih]
      constructor
      · rintro ⟨s, hs, h⟩; exact ⟨s, by omega, h⟩
      · rintro ⟨s, hs, h⟩
        by_cases hst : s < t
        · exact ⟨s, hst, h⟩
        · have : s = t := by omega
          subst this; simp [runAsk, hc] at h
    | some j =>
      by_cases hmem : j ∈ (runHist choose x t).map Prod.fst
      · simp only [hmem, ↓reduceIte]
        rw [ih]
        constructor
        · rintro ⟨s, hs, h⟩; exact ⟨s, by omega, h⟩
        · rintro ⟨s, hs, h⟩
          by_cases hst : s < t
          · exact ⟨s, hst, h⟩
          · have : s = t := by omega
            subst this; simp [runAsk, hc, hmem] at h
      · simp only [hmem, ↓reduceIte, List.map_append, List.map_singleton, List.mem_append,
          List.mem_singleton]
        rw [ih]
        constructor
        · rintro (⟨s, hs, h⟩ | rfl)
          · exact ⟨s, by omega, h⟩
          · exact ⟨t, Nat.lt_succ_self t, by simp [runAsk, hc, hmem]⟩
        · rintro ⟨s, hs, h⟩
          by_cases hst : s < t
          · exact Or.inl ⟨s, hst, h⟩
          · have : s = t := by omega
            subst this
            simp [runAsk, hc, hmem] at h
            exact Or.inr h.symm

lemma runHist_causal (choose : List (ι × BlockSearch.Letter) → Option ι)
    (x y : BlockSearch.Input ι) :
    ∀ t : ℕ, (∀ s < t, ∀ i, runAsk choose x s = some i → y i = x i) →
      runHist choose y t = runHist choose x t := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro hxy
    have hprev : runHist choose y t = runHist choose x t :=
      ih (fun s hs i hi => hxy s (by omega) i hi)
    simp only [runHist, hprev]
    cases hc : choose (runHist choose x t) with
    | none => rfl
    | some j =>
      by_cases hmem : j ∈ (runHist choose x t).map Prod.fst
      · simp [hmem]
      · simp only [hmem, ↓reduceIte]
        have hxj : y j = x j := hxy t (Nat.lt_succ_self t) j (by simp [runAsk, hc, hmem])
        rw [hxj]

lemma runHist_nodup (choose : List (ι × BlockSearch.Letter) → Option ι)
    (x : BlockSearch.Input ι) :
    ∀ t : ℕ, ((runHist choose x t).map Prod.fst).Nodup := by
  intro t
  induction t with
  | zero => simp [runHist]
  | succ t ih =>
    simp only [runHist]
    cases hc : choose (runHist choose x t) with
    | none => exact ih
    | some j =>
      by_cases hmem : j ∈ (runHist choose x t).map Prod.fst
      · simp [hmem, ih]
      · simp only [hmem, ↓reduceIte, List.map_append, List.map_singleton]
        rw [List.nodup_append]
        refine ⟨ih, List.nodup_singleton j, ?_⟩
        intro a ha b hb
        rw [List.mem_singleton.mp hb]
        intro heq; subst heq; exact hmem ha

lemma runHist_sound (choose : List (ι × BlockSearch.Letter) → Option ι)
    (x : BlockSearch.Input ι) :
    ∀ t : ℕ, ∀ p ∈ runHist choose x t, p.2 = x p.1 := by
  intro t
  induction t with
  | zero => simp [runHist]
  | succ t ih =>
    simp only [runHist]
    cases choose (runHist choose x t) with
    | none => exact ih
    | some j =>
      by_cases hmem : j ∈ (runHist choose x t).map Prod.fst
      · simp only [hmem, ↓reduceIte]; exact ih
      · simp only [hmem, ↓reduceIte, List.mem_append, List.mem_singleton]
        rintro p (hp | rfl)
        · exact ih p hp
        · rfl

/-- Build a verified `BlockSearch.Search ι M` from any deterministic selector `choose`. -/
def mkSearch (M : ℕ) (choose : List (ι × BlockSearch.Letter) → Option ι) :
    BlockSearch.Search ι M where
  ask t x := runAsk choose x t.val
  fresh {s t x i} hst hs ht := by
    have hmem : i ∈ (runHist choose x t.val).map Prod.fst :=
      (mem_runHist_iff choose x i t.val).mpr ⟨s.val, hst, hs⟩
    unfold runAsk at ht
    cases hc : choose (runHist choose x t.val) with
    | none => simp [hc] at ht
    | some j =>
      simp only [hc] at ht
      by_cases hj : j ∈ (runHist choose x t.val).map Prod.fst
      · simp [hj] at ht
      · simp only [hj, ↓reduceIte, Option.some.injEq] at ht
        subst ht
        exact hj hmem
  causal t x y hxy := by
    have hhist : runHist choose y t.val = runHist choose x t.val :=
      runHist_causal choose x y t.val (fun s hs i hi => hxy ⟨s, by omega⟩ hs i hi)
    simp [runAsk, hhist]

end MkSearch

/-! ## 2. Bijection between `Box (2*r) → Bool` and `2×2`-block words `Fin r × Fin r → Fin 16` -/

abbrev BlockIdx (r : ℕ) := Fin r × Fin r

/-- Block containing site `u : Box (2*r)`. -/
def blockOf {r : ℕ} (u : Box (2 * r)) : BlockIdx r :=
  (⟨u.1.val / 2, by have := u.1.isLt; omega⟩, ⟨u.2.val / 2, by have := u.2.isLt; omega⟩)

/-- Corner offset `0..3` of site `u` inside its `2×2` block. -/
def cornerOf {r : ℕ} (u : Box (2 * r)) : Fin 4 :=
  ⟨2 * (u.1.val % 2) + (u.2.val % 2), by omega⟩

/-- Encode 4 bits of a `2×2` block (relative to favored color `col`) as a `Fin 16` letter,
where letter `0` means all 4 bits equal `col`! -/
def bitsToLetter (col : Bool) (b0 b1 b2 b3 : Bool) : BlockSearch.Letter :=
  let bit (b : Bool) : ℕ := if b = col then 0 else 1
  ⟨bit b0 + 2 * bit b1 + 4 * bit b2 + 8 * bit b3, by
    have : bit b0 ≤ 1 := by dsimp [bit]; split_ifs <;> omega
    have : bit b1 ≤ 1 := by dsimp [bit]; split_ifs <;> omega
    have : bit b2 ≤ 1 := by dsimp [bit]; split_ifs <;> omega
    have : bit b3 ≤ 1 := by dsimp [bit]; split_ifs <;> omega
    omega⟩

/-- Decode corner `c : Fin 4` of a `Fin 16` letter relative to favored color `col`. -/
def letterToBit (col : Bool) (a : BlockSearch.Letter) (c : Fin 4) : Bool :=
  if (a.val / (2 ^ c.val)) % 2 = 0 then col else !col

lemma letterToBit_zero (col : Bool) (c : Fin 4) : letterToBit col 0 c = col := by
  simp [letterToBit]

lemma letterToBit_bitsToLetter (col b0 b1 b2 b3 : Bool) :
    letterToBit col (bitsToLetter col b0 b1 b2 b3) 0 = b0 ∧
    letterToBit col (bitsToLetter col b0 b1 b2 b3) 1 = b1 ∧
    letterToBit col (bitsToLetter col b0 b1 b2 b3) 2 = b2 ∧
    letterToBit col (bitsToLetter col b0 b1 b2 b3) 3 = b3 := by
  revert col b0 b1 b2 b3; decide

/-- Bijection between `Box (2*r) → Bool` and `BlockSearch.Input (BlockIdx r)`,
sending all-`col` `2×2` blocks to letter `0`! -/
def stateToBlocks (r : ℕ) (col : Bool) : (Box (2 * r) → Bool) ≃ BlockSearch.Input (BlockIdx r) where
  toFun s b :=
    bitsToLetter col
      (s (⟨2 * b.1.val, by have := b.1.isLt; omega⟩, ⟨2 * b.2.val, by have := b.2.isLt; omega⟩))
      (s (⟨2 * b.1.val, by have := b.1.isLt; omega⟩, ⟨2 * b.2.val + 1, by have := b.2.isLt; omega⟩))
      (s (⟨2 * b.1.val + 1, by have := b.1.isLt; omega⟩, ⟨2 * b.2.val, by have := b.2.isLt; omega⟩))
      (s (⟨2 * b.1.val + 1, by have := b.1.isLt; omega⟩, ⟨2 * b.2.val + 1, by have := b.2.isLt; omega⟩))
  invFun x u := letterToBit col (x (blockOf u)) (cornerOf u)
  left_inv s := by
    funext u
    dsimp only [blockOf, cornerOf]
    have h0 : u.1.val % 2 = 0 ∨ u.1.val % 2 = 1 := by omega
    have h1 : u.2.val % 2 = 0 ∨ u.2.val % 2 = 1 := by omega
    rcases h0 with hx | hx <;> rcases h1 with hy | hy
    · have hc : (⟨2 * (u.1.val % 2) + u.2.val % 2, by omega⟩ : Fin 4) = 0 := by ext; simp [hx, hy]
      rw [hc, (letterToBit_bitsToLetter col _ _ _ _).1]
      congr 1; ext <;> dsimp only <;> omega
    · have hc : (⟨2 * (u.1.val % 2) + u.2.val % 2, by omega⟩ : Fin 4) = 1 := by ext; simp [hx, hy]
      rw [hc, (letterToBit_bitsToLetter col _ _ _ _).2.1]
      congr 1; ext <;> dsimp only <;> omega
    · have hc : (⟨2 * (u.1.val % 2) + u.2.val % 2, by omega⟩ : Fin 4) = 2 := by ext; simp [hx, hy]
      rw [hc, (letterToBit_bitsToLetter col _ _ _ _).2.2.1]
      congr 1; ext <;> dsimp only <;> omega
    · have hc : (⟨2 * (u.1.val % 2) + u.2.val % 2, by omega⟩ : Fin 4) = 3 := by ext; simp [hx, hy]
      rw [hc, (letterToBit_bitsToLetter col _ _ _ _).2.2.2]
      congr 1; ext <;> dsimp only <;> omega
  right_inv x := by
    funext b
    ext
    dsimp only [bitsToLetter, letterToBit, blockOf, cornerOf]
    have ha := (x b).isLt
    have h0 : 2 * b.1.val / 2 = b.1.val := by omega
    have h1 : (2 * b.1.val + 1) / 2 = b.1.val := by omega
    have h2 : 2 * b.2.val / 2 = b.2.val := by omega
    have h3 : (2 * b.2.val + 1) / 2 = b.2.val := by omega
    have m0 : 2 * b.1.val % 2 = 0 := by omega
    have m1 : (2 * b.1.val + 1) % 2 = 1 := by omega
    have m2 : 2 * b.2.val % 2 = 0 := by omega
    have m3 : (2 * b.2.val + 1) % 2 = 1 := by omega
    simp only [h0, h1, h2, h3, m0, m1, m2, m3]
    cases col <;> (generalize hv : (x b).val = n at ha ⊢; interval_cases n <;> decide)

lemma stateToBlocks_symm_apply (r : ℕ) (col : Bool) (x : BlockSearch.Input (BlockIdx r))
    (u : Box (2 * r)) :
    (stateToBlocks r col).symm x u = letterToBit col (x (blockOf u)) (cornerOf u) := rfl

lemma isAnchor_iff_block_zero {r : ℕ} (col : Bool) (x : BlockSearch.Input (BlockIdx r))
    (u : Box (2 * r)) :
    isAnchor ((stateToBlocks r col).symm x) col u ↔ x (blockOf u) = 0 := by
  constructor
  · intro ha
    have heq : (stateToBlocks r col) ((stateToBlocks r col).symm x) (blockOf u) = x (blockOf u) := by
      simp
    rw [← heq]
    have h00 := ha ⟨0, by omega⟩ ⟨0, by omega⟩
    have h01 := ha ⟨0, by omega⟩ ⟨1, by omega⟩
    have h10 := ha ⟨1, by omega⟩ ⟨0, by omega⟩
    have h11 := ha ⟨1, by omega⟩ ⟨1, by omega⟩
    simp only [Nat.add_zero] at h00 h01 h10
    change bitsToLetter col
      ((stateToBlocks r col).symm x (⟨2 * (u.1.val / 2), _⟩, ⟨2 * (u.2.val / 2), _⟩))
      ((stateToBlocks r col).symm x (⟨2 * (u.1.val / 2), _⟩, ⟨2 * (u.2.val / 2) + 1, _⟩))
      ((stateToBlocks r col).symm x (⟨2 * (u.1.val / 2) + 1, _⟩, ⟨2 * (u.2.val / 2), _⟩))
      ((stateToBlocks r col).symm x (⟨2 * (u.1.val / 2) + 1, _⟩, ⟨2 * (u.2.val / 2) + 1, _⟩)) = 0
    rw [h00, h01, h10, h11]
    ext; simp [bitsToLetter]
  · intro hz dx dy
    rw [stateToBlocks_symm_apply]
    have hbl : blockOf (⟨2 * (u.1.val / 2) + dx.val, by have := u.1.isLt; omega⟩,
                        ⟨2 * (u.2.val / 2) + dy.val, by have := u.2.isLt; omega⟩) = blockOf u := by
      unfold blockOf; ext <;> dsimp only <;> omega
    rw [hbl, hz, letterToBit_zero]

/-- Monotonicity of the `col`-indicator of `boxTraj` when updating any block to `0` (all-`col`)! -/
lemma boxTraj_col_mono {r K : ℕ} (ext : Bool) (col : Bool)
    (ω : Fin K → Box (2 * r) → Bool) (t : ℕ) (x : BlockSearch.Input (BlockIdx r))
    (b : BlockIdx r) (u : Box (2 * r))
    (h : boxTraj ext ((stateToBlocks r col).symm x) ω t u = col) :
    boxTraj ext ((stateToBlocks r col).symm (Function.update x b 0)) ω t u = col := by
  cases col
  · have hle : ∀ w, (stateToBlocks r false).symm (Function.update x b 0) w ≤
        (stateToBlocks r false).symm x w := by
      intro w
      rw [stateToBlocks_symm_apply, stateToBlocks_symm_apply]
      by_cases hb : blockOf w = b
      · rw [hb, Function.update_self, letterToBit_zero]; exact Bool.false_le _
      · rw [Function.update_of_ne hb]
    have hm := execList_mono (boxGraph (2 * r)) (e₁ := ext) (e₂ := ext) le_rfl hle ((List.ofFn ω).take t) u
    change boxTraj ext ((stateToBlocks r false).symm (Function.update x b 0)) ω t u ≤
      boxTraj ext ((stateToBlocks r false).symm x) ω t u at hm
    rw [h] at hm
    exact Bool.eq_false_of_le_false hm
  · have hle : ∀ w, (stateToBlocks r true).symm x w ≤
        (stateToBlocks r true).symm (Function.update x b 0) w := by
      intro w
      rw [stateToBlocks_symm_apply, stateToBlocks_symm_apply]
      by_cases hb : blockOf w = b
      · rw [hb, Function.update_self, letterToBit_zero]; exact Bool.le_true _
      · rw [Function.update_of_ne hb]
    have hm := execList_mono (boxGraph (2 * r)) (e₁ := ext) (e₂ := ext) le_rfl hle ((List.ofFn ω).take t) u
    change boxTraj ext ((stateToBlocks r true).symm x) ω t u ≤
      boxTraj ext ((stateToBlocks r true).symm (Function.update x b 0)) ω t u at hm
    rw [h] at hm
    exact Bool.eq_true_of_true_le hm

/-! ## 3. Forward-order chronological paths (works cleanly at boundary sites of `Box m`!) -/

/-- Follow directions `ds` in forward list order starting at `v₀` in `G`. -/
def walkFwd {V : Type} (G : GridGraph V) : V → List (Fin 4) → Option V
  | v₀, [] => some v₀
  | v₀, d :: ds => (G.nbr v₀ d).bind (fun u => walkFwd G u ds)

/-- Forward chronological path of length `D` starting at `v₀` in `K`-tick clocks `ω`. -/
def HasChronoFwd {V : Type} (G : GridGraph V) (K D : ℕ) (ω : Fin K → V → Bool) (v₀ : V) : Prop :=
  ∃ (S : Finset (Fin K)) (hS : S.card = D) (dirs : Fin D → Fin 4),
    ∀ i : Fin D, ∃ u : V,
      walkFwd G v₀ ((List.ofFn dirs).take i.val) = some u ∧
      ω (S.orderEmbOfFin hS i) u = true

open scoped Classical in
lemma prob_chrono_fwd_le {V : Type} [Fintype V] [DecidableEq V]
    (G : GridGraph V) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (K D : ℕ) (v₀ : V) :
    ∑ ω ∈ Finset.univ.filter (fun ω : Fin K → V → Bool => HasChronoFwd G K D ω v₀),
      clockWeight p K ω ≤ (4 * (K : ℝ) * p) ^ D / (Nat.factorial D : ℝ) := by
  let E := Finset.univ.filter (fun ω : Fin K → V → Bool => HasChronoFwd G K D ω v₀)
  let sets := (Finset.univ : Finset (Fin K)).powersetCard D
  let idx := sets ×ˢ (Finset.univ : Finset (Fin D → Fin 4))
  let cell (sd : Finset (Fin K) × (Fin D → Fin 4)) : Finset (Fin K → V → Bool) :=
    if hS : sd.1.card = D then
      Finset.univ.filter (fun ω =>
        ∀ i : Fin D, ∃ u : V,
          walkFwd G v₀ ((List.ofFn sd.2).take i.val) = some u ∧
          ω (sd.1.orderEmbOfFin hS i) u = true)
    else ∅
  have hsub : E ⊆ idx.biUnion cell := by
    intro ω hω
    obtain ⟨S, hS, dirs, h⟩ := (Finset.mem_filter.mp hω).2
    refine Finset.mem_biUnion.mpr ⟨(S, dirs), ?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩, Finset.mem_univ _⟩
    · simp only [cell, hS, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]; exact h
  have hcell_le : ∀ sd ∈ idx, ∑ ω ∈ cell sd, clockWeight p K ω ≤ p ^ D := by
    intro ⟨S, dirs⟩ hsd
    have hS : S.card = D := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hsd).1).2
    simp only [cell, hS, ↓reduceDIte]
    by_cases hall : ∀ i : Fin D, ∃ u : V, walkFwd G v₀ ((List.ofFn dirs).take i.val) = some u
    · choose uf huf using hall
      have hidx_of : ∀ t ∈ S, ∃ i : Fin D, S.orderEmbOfFin hS i = t := fun t ht => by
        have ht' : t ∈ Set.range (S.orderEmbOfFin hS) := by
          rw [Finset.range_orderEmbOfFin]; exact ht
        exact ht'
      let uMap : Fin K → V := fun t =>
        if ht : t ∈ S then uf (Classical.choose (hidx_of t ht)) else v₀
      have hsub_c : Finset.univ.filter (fun ω : Fin K → V → Bool =>
            ∀ i : Fin D, ∃ u : V, walkFwd G v₀ ((List.ofFn dirs).take i.val) = some u ∧
              ω (S.orderEmbOfFin hS i) u = true) ⊆
          Finset.univ.filter (fun ω : Fin K → V → Bool => ∀ t ∈ S, ω t (uMap t) = true) := by
        intro ω hω
        have h1 := (Finset.mem_filter.mp hω).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t ht => ?_⟩
        simp only [uMap, ht, ↓reduceDIte]
        set i := Classical.choose (hidx_of t ht)
        have hi : S.orderEmbOfFin hS i = t := Classical.choose_spec (hidx_of t ht)
        obtain ⟨u, hu1, hu2⟩ := h1 i
        have hueq : uf i = u := Option.some.inj ((huf i).symm.trans hu1)
        rw [hueq, ← hi]; exact hu2
      calc
        _ ≤ ∑ ω ∈ Finset.univ.filter (fun ω : Fin K → V → Bool => ∀ t ∈ S, ω t (uMap t) = true),
              clockWeight p K ω :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_c (fun _ _ _ => clockWeight_nonneg hp0 hp1 K _)
        _ = p ^ S.card := sum_clockWeight_distinct_ticks p K S uMap
        _ = p ^ D := by rw [hS]
    · push Not at hall
      obtain ⟨i, hi⟩ := hall
      have hemp : Finset.univ.filter (fun ω : Fin K → V → Bool =>
            ∀ j : Fin D, ∃ u : V, walkFwd G v₀ ((List.ofFn dirs).take j.val) = some u ∧
              ω (S.orderEmbOfFin hS j) u = true) = ∅ := by
        ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro h; obtain ⟨u, hu, _⟩ := h i; exact hi u hu
      rw [hemp, Finset.sum_empty]; positivity
  have h1 : ∑ ω ∈ E, clockWeight p K ω ≤ (4 : ℝ) ^ D * (Nat.choose K D : ℝ) * p ^ D := by
    calc
      ∑ ω ∈ E, clockWeight p K ω
          ≤ ∑ ω ∈ idx.biUnion cell, clockWeight p K ω :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => clockWeight_nonneg hp0 hp1 K _)
      _ ≤ ∑ sd ∈ idx, ∑ ω ∈ cell sd, clockWeight p K ω :=
            sum_biUnion_le idx cell _ (clockWeight_nonneg hp0 hp1 K)
      _ ≤ ∑ _sd ∈ idx, p ^ D := Finset.sum_le_sum hcell_le
      _ = (idx.card : ℝ) * p ^ D := by simp
      _ = (4 : ℝ) ^ D * (Nat.choose K D : ℝ) * p ^ D := by
            have hcard : idx.card = Nat.choose K D * 4 ^ D := by
              simp [idx, sets, Finset.card_product, Finset.card_powersetCard, Fintype.card_fin]
            rw [hcard]; push_cast; ring
  refine h1.trans ?_
  have hch : (Nat.choose K D : ℝ) * (Nat.factorial D : ℝ) ≤ (K : ℝ) ^ D := by
    have hnat : Nat.choose K D * Nat.factorial D ≤ K ^ D := by
      rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow K D
    exact_mod_cast hnat
  have hfac : (0 : ℝ) < (Nat.factorial D : ℝ) := by exact_mod_cast Nat.factorial_pos D
  rw [le_div_iff₀ hfac]
  calc
    (4 : ℝ) ^ D * (Nat.choose K D : ℝ) * p ^ D * (Nat.factorial D : ℝ)
        = (4 : ℝ) ^ D * p ^ D * ((Nat.choose K D : ℝ) * (Nat.factorial D : ℝ)) := by ring
    _ ≤ (4 : ℝ) ^ D * p ^ D * (K : ℝ) ^ D := mul_le_mul_of_nonneg_left hch (by positivity)
    _ = (4 * (K : ℝ) * p) ^ D := by ring

/-- Disagreement between two initial states `s₁, s₂` agreeing on `U(u, d)` at tick `t ≤ K_T`
forces a forward chronological path of length `d` from `u` in time-reversed clocks `ω|_{0..K_T}`! -/
lemma disagree_init_implies_chrono_fwd {m K₀ K_T : ℕ} (ext : Bool) (hKT : K_T ≤ K₀)
    (ω : Fin K₀ → Box m → Bool) :
    ∀ (d : ℕ) (t : ℕ), t ≤ K_T → ∀ (s₁ s₂ : Box m → Bool) (u : Box m),
      (∀ w : Box m, boxDist w u ≤ d → s₁ w = s₂ w) →
      boxTraj ext s₁ ω t u ≠ boxTraj ext s₂ ω t u →
      ∃ (S : Finset (Fin K_T)) (hS : S.card = d) (dirs : Fin d → Fin 4),
        (∀ i : Fin d, (S.orderEmbOfFin hS i).val ≥ K_T - t) ∧
        ∀ i : Fin d, ∃ w : Box m,
          walkFwd (boxGraph m) u ((List.ofFn dirs).take i.val) = some w ∧
          ω ⟨(S.orderEmbOfFin hS i).rev.val, by omega⟩ w = true := by
  intro d
  induction d with
  | zero =>
    intro t _ s₁ s₂ u _ _
    exact ⟨∅, rfl, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ d ih =>
    intro t htK s₁ s₂ u hag hneq
    have hex_first : ∃ t₁ < t,
        boxTraj ext s₁ ω t₁ u = boxTraj ext s₂ ω t₁ u ∧
        boxTraj ext s₁ ω (t₁ + 1) u ≠ boxTraj ext s₂ ω (t₁ + 1) u := by
      have h0 : boxTraj ext s₁ ω 0 u = boxTraj ext s₂ ω 0 u := hag u (by simp [boxDist_self])
      induction t with
      | zero => exact absurd h0 hneq
      | succ t' iht =>
        by_cases heq : boxTraj ext s₁ ω t' u = boxTraj ext s₂ ω t' u
        · exact ⟨t', Nat.lt_succ_self _, heq, hneq⟩
        · obtain ⟨t₁, ht₁, h1, h2⟩ := iht (by omega) heq
          exact ⟨t₁, by omega, h1, h2⟩
    obtain ⟨t₁, ht₁_lt, hagree_t₁, hdis_t₁⟩ := hex_first
    have ht₁K : t₁ < K_T := by omega
    have hring : ω ⟨t₁, by omega⟩ u = true := by
      rw [boxTraj_succ ext s₁ ω (by omega), boxTraj_succ ext s₂ ω (by omega)] at hdis_t₁
      unfold stepClocks at hdis_t₁
      by_contra hno
      have hf : ω ⟨t₁, by omega⟩ u = false := Bool.eq_false_iff.mpr hno
      simp [hf, hagree_t₁] at hdis_t₁
    have hex_nbr : ∃ d₀ : Fin 4, ∃ u' : Box m,
        (boxGraph m).nbr u d₀ = some u' ∧
        boxTraj ext s₁ ω t₁ u' ≠ boxTraj ext s₂ ω t₁ u' := by
      by_contra hall
      push Not at hall
      rw [boxTraj_succ ext s₁ ω (by omega), boxTraj_succ ext s₂ ω (by omega)] at hdis_t₁
      unfold stepClocks at hdis_t₁
      simp only [hring, ↓reduceIte] at hdis_t₁
      apply hdis_t₁
      unfold voteG
      rw [hagree_t₁]
      have hr : ∀ d : Fin 4,
          readNbr (boxGraph m) ext (boxTraj ext s₁ ω t₁) u d =
          readNbr (boxGraph m) ext (boxTraj ext s₂ ω t₁) u d := by
        intro d
        unfold readNbr
        cases hnb : (boxGraph m).nbr u d with
        | none => rfl
        | some u' => exact hall d u' hnb
      rw [hr 0, hr 1, hr 2, hr 3]
    obtain ⟨d₀, u', hu', hdis_u'⟩ := hex_nbr
    have hag' : ∀ w : Box m, boxDist w u' ≤ d → s₁ w = s₂ w := by
      intro w hw
      have hstep : boxDist u' u = 1 := by rw [boxDist_symm]; exact boxDist_nbr hu'
      have htri := boxDist_triangle w u' u
      exact hag w (by omega)
    obtain ⟨S', hS', dirs', hS'_ge, hwalk'⟩ := ih t₁ (by omega) s₁ s₂ u' hag' hdis_u'
    let t_rev : Fin K_T := (⟨t₁, ht₁K⟩ : Fin K_T).rev
    have ht_lt_S' : ∀ x ∈ S', t_rev < x := by
      intro x hx
      have hx' : x ∈ Set.range (S'.orderEmbOfFin hS') := by rw [Finset.range_orderEmbOfFin]; exact hx
      obtain ⟨j, rfl⟩ := hx'
      have hge := hS'_ge j
      show t_rev.val < (S'.orderEmbOfFin hS' j).val
      simp only [t_rev, Fin.val_rev]; omega
    obtain ⟨hS, hemb0, hemb_succ⟩ := orderEmbOfFin_insert_lt hS' ht_lt_S'
    let dirs : Fin (d + 1) → Fin 4 := Fin.cons d₀ dirs'
    refine ⟨insert t_rev S', hS, dirs, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => rw [hemb0]; simp only [t_rev, Fin.val_rev]; omega
      | succ i => rw [hemb_succ i]; have := hS'_ge i; omega
    · intro i
      cases i using Fin.cases with
      | zero =>
        refine ⟨u, rfl, ?_⟩
        have hidx : (⟨((insert t_rev S').orderEmbOfFin hS 0).rev.val, by omega⟩ : Fin K₀) =
            ⟨t₁, by omega⟩ := by
          ext; dsimp only; rw [hemb0]; simp [t_rev, Fin.rev_rev]
        rw [hidx]; exact hring
      | succ i =>
        obtain ⟨w', hw'_walk, hw'_ring⟩ := hwalk' i
        have hidx : (⟨((insert t_rev S').orderEmbOfFin hS i.succ).rev.val, by omega⟩ : Fin K₀) =
            ⟨(S'.orderEmbOfFin hS' i).rev.val, by omega⟩ := by
          ext; dsimp only; rw [hemb_succ i]
        have htake : (List.ofFn dirs).take (i.val + 1) = d₀ :: (List.ofFn dirs').take i.val := by
          simp [dirs, List.ofFn_succ]
        rw [Fin.val_succ, htake, walkFwd, hu', Option.bind_some, hidx]
        exact ⟨w', hw'_walk, hw'_ring⟩

/-- Boundary-disagreement specialization: if `boxTraj false s ω K_H u ≠ boxTraj true s ω K_H u`
for a central site `u` (`inCenter r u`), then there is a forward chronological path of length `r / 2`
from `u` in time-reversed clocks `ω|_{0..K_H}`! -/
lemma center_ext_disagree_implies_chrono_fwd {r K₀ K_H : ℕ} (hKH : K_H ≤ K₀)
    (s : Box (2 * r) → Bool) (ω : Fin K₀ → Box (2 * r) → Bool) :
    ∀ (d : ℕ) (t : ℕ), t ≤ K_H → ∀ (u : Box (2 * r)),
      d ≤ u.1.val → u.1.val + d < 2 * r → d ≤ u.2.val → u.2.val + d < 2 * r →
      boxTraj false s ω t u ≠ boxTraj true s ω t u →
      ∃ (S : Finset (Fin K_H)) (hS : S.card = d) (dirs : Fin d → Fin 4),
        (∀ i : Fin d, (S.orderEmbOfFin hS i).val ≥ K_H - t) ∧
        ∀ i : Fin d, ∃ w : Box (2 * r),
          walkFwd (boxGraph (2 * r)) u ((List.ofFn dirs).take i.val) = some w ∧
          ω ⟨(S.orderEmbOfFin hS i).rev.val, by omega⟩ w = true := by
  intro d
  induction d with
  | zero =>
    intro t _ u _ _ _ _ _
    exact ⟨∅, rfl, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ d ih =>
    intro t htK u hx1 hx2 hy1 hy2 hneq
    have hex_first : ∃ t₁ < t,
        boxTraj false s ω t₁ u = boxTraj true s ω t₁ u ∧
        boxTraj false s ω (t₁ + 1) u ≠ boxTraj true s ω (t₁ + 1) u := by
      have h0 : boxTraj false s ω 0 u = boxTraj true s ω 0 u := rfl
      induction t with
      | zero => exact absurd h0 hneq
      | succ t' iht =>
        by_cases heq : boxTraj false s ω t' u = boxTraj true s ω t' u
        · exact ⟨t', Nat.lt_succ_self _, heq, hneq⟩
        · obtain ⟨t₁, ht₁, h1, h2⟩ := iht (by omega) heq
          exact ⟨t₁, by omega, h1, h2⟩
    obtain ⟨t₁, ht₁_lt, hagree_t₁, hdis_t₁⟩ := hex_first
    have ht₁K : t₁ < K_H := by omega
    have hring : ω ⟨t₁, by omega⟩ u = true := by
      rw [boxTraj_succ false s ω (by omega), boxTraj_succ true s ω (by omega)] at hdis_t₁
      unfold stepClocks at hdis_t₁
      by_contra hno
      have hf : ω ⟨t₁, by omega⟩ u = false := Bool.eq_false_iff.mpr hno
      simp [hf, hagree_t₁] at hdis_t₁
    have hex_nbr : ∃ d₀ : Fin 4, ∃ u' : Box (2 * r),
        (boxGraph (2 * r)).nbr u d₀ = some u' ∧
        boxTraj false s ω t₁ u' ≠ boxTraj true s ω t₁ u' := by
      by_contra hall
      push Not at hall
      rw [boxTraj_succ false s ω (by omega), boxTraj_succ true s ω (by omega)] at hdis_t₁
      unfold stepClocks at hdis_t₁
      simp only [hring, ↓reduceIte] at hdis_t₁
      apply hdis_t₁
      unfold voteG
      rw [hagree_t₁]
      have hr : ∀ d' : Fin 4,
          readNbr (boxGraph (2 * r)) false (boxTraj false s ω t₁) u d' =
          readNbr (boxGraph (2 * r)) true (boxTraj true s ω t₁) u d' := by
        intro d'
        have hnb_some : ∃ u', (boxGraph (2 * r)).nbr u d' = some u' := by
          fin_cases d' <;> unfold boxGraph <;> dsimp only <;> rw [dif_pos (by omega)] <;> exact ⟨_, rfl⟩
        obtain ⟨u', hu'⟩ := hnb_some
        unfold readNbr; rw [hu']; exact hall d' u' hu'
      rw [hr 0, hr 1, hr 2, hr 3]
    obtain ⟨d₀, u', hu', hdis_u'⟩ := hex_nbr
    have hstep1 : boxDist u u' = 1 := boxDist_nbr hu'
    have hu'x1 : d ≤ u'.1.val := by unfold boxDist at hstep1; omega
    have hu'x2 : u'.1.val + d < 2 * r := by unfold boxDist at hstep1; omega
    have hu'y1 : d ≤ u'.2.val := by unfold boxDist at hstep1; omega
    have hu'y2 : u'.2.val + d < 2 * r := by unfold boxDist at hstep1; omega
    obtain ⟨S', hS', dirs', hS'_ge, hwalk'⟩ := ih t₁ (by omega) u' hu'x1 hu'x2 hu'y1 hu'y2 hdis_u'
    let t_rev : Fin K_H := (⟨t₁, ht₁K⟩ : Fin K_H).rev
    have ht_lt_S' : ∀ x ∈ S', t_rev < x := by
      intro x hx
      have hx' : x ∈ Set.range (S'.orderEmbOfFin hS') := by rw [Finset.range_orderEmbOfFin]; exact hx
      obtain ⟨j, rfl⟩ := hx'
      have hge := hS'_ge j
      show t_rev.val < (S'.orderEmbOfFin hS' j).val
      simp only [t_rev, Fin.val_rev]; omega
    obtain ⟨hS, hemb0, hemb_succ⟩ := orderEmbOfFin_insert_lt hS' ht_lt_S'
    let dirs : Fin (d + 1) → Fin 4 := Fin.cons d₀ dirs'
    refine ⟨insert t_rev S', hS, dirs, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => rw [hemb0]; simp only [t_rev, Fin.val_rev]; omega
      | succ i => rw [hemb_succ i]; have := hS'_ge i; omega
    · intro i
      cases i using Fin.cases with
      | zero =>
        refine ⟨u, rfl, ?_⟩
        have hidx : (⟨((insert t_rev S').orderEmbOfFin hS 0).rev.val, by omega⟩ : Fin K₀) =
            ⟨t₁, by omega⟩ := by
          ext; dsimp only; rw [hemb0]; simp [t_rev, Fin.rev_rev]
        rw [hidx]; exact hring
      | succ i =>
        obtain ⟨w', hw'_walk, hw'_ring⟩ := hwalk' i
        have hidx : (⟨((insert t_rev S').orderEmbOfFin hS i.succ).rev.val, by omega⟩ : Fin K₀) =
            ⟨(S'.orderEmbOfFin hS' i).rev.val, by omega⟩ := by
          ext; dsimp only; rw [hemb_succ i]
        have htake : (List.ofFn dirs).take (i.val + 1) = d₀ :: (List.ofFn dirs').take i.val := by
          simp [dirs, List.ofFn_succ]
        rw [Fin.val_succ, htake, walkFwd, hu', Option.bind_some, hidx]
        exact ⟨w', hw'_walk, hw'_ring⟩

/-! ## 4. Single-stage adaptive BFS bound using `BlockSearch.Search.stage_bound` -/

/-- Blocks touching the closed Chebyshev ball `U(u, D)` in `Box (2*r)`. -/
def blocksTouching {r : ℕ} (u : Box (2 * r)) (D : ℕ) : Finset (BlockIdx r) :=
  (Finset.univ.filter (fun w : Box (2 * r) => boxDist w u ≤ D)).image blockOf

lemma blockOf_mem_blocksTouching {r : ℕ} (u : Box (2 * r)) (D : ℕ) :
    blockOf u ∈ blocksTouching u D :=
  Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [boxDist_self]⟩, rfl⟩

lemma card_blocksTouching_le {r : ℕ} (u : Box (2 * r)) (D : ℕ) :
    (blocksTouching u D).card ≤ (2 * D + 1) ^ 2 :=
  (Finset.card_image_le).trans (card_ball_le u D)

/-- Number of sites `u ∈ U(x, d_hi)` with `d_lo < boxDist u x ≤ d_mid` is at most
`4 * (d_mid - d_lo) * (2 * d_hi + 1)`! -/
lemma card_annulus_le {m : ℕ} (x : Box m) (d_lo d_mid d_hi : ℕ) :
    (Finset.univ.filter (fun u : Box m =>
      boxDist u x ≤ d_hi ∧ d_lo < boxDist u x ∧ boxDist u x ≤ d_mid)).card ≤
    4 * (d_mid - d_lo) * (2 * d_hi + 1) := by
  -- Every such `u` has either `d_lo < |u.1 - x.1| ≤ d_mid` (and `|u.2 - x.2| ≤ d_hi`)
  -- or `d_lo < |u.2 - x.2| ≤ d_mid` (and `|u.1 - x.1| ≤ d_hi`).
  let A1 := Finset.univ.filter (fun u : Box m =>
    d_lo < ((u.1.val : ℤ) - (x.1.val : ℤ)).natAbs ∧
    ((u.1.val : ℤ) - (x.1.val : ℤ)).natAbs ≤ d_mid ∧
    ((u.2.val : ℤ) - (x.2.val : ℤ)).natAbs ≤ d_hi)
  let A2 := Finset.univ.filter (fun u : Box m =>
    d_lo < ((u.2.val : ℤ) - (x.2.val : ℤ)).natAbs ∧
    ((u.2.val : ℤ) - (x.2.val : ℤ)).natAbs ≤ d_mid ∧
    ((u.1.val : ℤ) - (x.1.val : ℤ)).natAbs ≤ d_hi)
  have hsub : Finset.univ.filter (fun u : Box m =>
      boxDist u x ≤ d_hi ∧ d_lo < boxDist u x ∧ boxDist u x ≤ d_mid) ⊆ A1 ∪ A2 := by
    intro u hu
    have hu' := (Finset.mem_filter.mp hu).2
    unfold boxDist at hu'
    simp only [Finset.mem_union, A1, A2, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases le_total ((u.1.val : ℤ) - (x.1.val : ℤ)).natAbs ((u.2.val : ℤ) - (x.2.val : ℤ)).natAbs with h | h
    · right; rw [max_eq_right h] at hu'; omega
    · left; rw [max_eq_left h] at hu'; omega
  have hcardA1 : A1.card ≤ 2 * (d_mid - d_lo) * (2 * d_hi + 1) := by
    by_cases hlt : d_lo < d_mid
    · let f : Box m → Bool × Fin (d_mid - d_lo) × Fin (2 * d_hi + 1) := fun u =>
        if h : u ∈ A1 then
          have h' := (Finset.mem_filter.mp h).2
          (decide ((x.1.val : ℤ) ≤ (u.1.val : ℤ)),
           ⟨((u.1.val : ℤ) - (x.1.val : ℤ)).natAbs - d_lo - 1, by omega⟩,
           ⟨((u.2.val : ℤ) - (x.2.val : ℤ) + (d_hi : ℤ)).toNat, by omega⟩)
        else (false, ⟨0, by omega⟩, ⟨0, by omega⟩)
      have hinj : Set.InjOn f A1 := by
        intro a ha b hb hab
        have haM : a ∈ A1 := Finset.mem_coe.mp ha
        have hbM : b ∈ A1 := Finset.mem_coe.mp hb
        dsimp only [f] at hab
        rw [dif_pos haM, dif_pos hbM] at hab
        simp only [Prod.mk.injEq, Fin.mk.injEq, decide_eq_decide] at hab
        rcases hab with ⟨hsign, h1, h2⟩
        have ha' : d_lo < ((a.1.val : ℤ) - (x.1.val : ℤ)).natAbs ∧
            ((a.1.val : ℤ) - (x.1.val : ℤ)).natAbs ≤ d_mid ∧
            ((a.2.val : ℤ) - (x.2.val : ℤ)).natAbs ≤ d_hi := (Finset.mem_filter.mp haM).2
        have hb' : d_lo < ((b.1.val : ℤ) - (x.1.val : ℤ)).natAbs ∧
            ((b.1.val : ℤ) - (x.1.val : ℤ)).natAbs ≤ d_mid ∧
            ((b.2.val : ℤ) - (x.2.val : ℤ)).natAbs ≤ d_hi := (Finset.mem_filter.mp hbM).2
        rcases ha' with ⟨ha1, ha2, ha3⟩; rcases hb' with ⟨hb1, hb2, hb3⟩
        ext
        · by_cases hax : (x.1.val : ℤ) ≤ (a.1.val : ℤ)
          · have hbx : (x.1.val : ℤ) ≤ (b.1.val : ℤ) := hsign.mp hax
            omega
          · have hbx : ¬ (x.1.val : ℤ) ≤ (b.1.val : ℤ) := fun h => hax (hsign.mpr h)
            omega
        · omega
      have hle := Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
      simpa [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, mul_assoc] using hle
    · have hemp : A1 = ∅ := by
        ext u; simp only [A1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        omega
      rw [hemp]; simp
  have hcardA2 : A2.card ≤ 2 * (d_mid - d_lo) * (2 * d_hi + 1) := by
    by_cases hlt : d_lo < d_mid
    · let f : Box m → Bool × Fin (d_mid - d_lo) × Fin (2 * d_hi + 1) := fun u =>
        if h : u ∈ A2 then
          have h' := (Finset.mem_filter.mp h).2
          (decide ((x.2.val : ℤ) ≤ (u.2.val : ℤ)),
           ⟨((u.2.val : ℤ) - (x.2.val : ℤ)).natAbs - d_lo - 1, by omega⟩,
           ⟨((u.1.val : ℤ) - (x.1.val : ℤ) + (d_hi : ℤ)).toNat, by omega⟩)
        else (false, ⟨0, by omega⟩, ⟨0, by omega⟩)
      have hinj : Set.InjOn f A2 := by
        intro a ha b hb hab
        have haM : a ∈ A2 := Finset.mem_coe.mp ha
        have hbM : b ∈ A2 := Finset.mem_coe.mp hb
        dsimp only [f] at hab
        rw [dif_pos haM, dif_pos hbM] at hab
        simp only [Prod.mk.injEq, Fin.mk.injEq, decide_eq_decide] at hab
        rcases hab with ⟨hsign, h1, h2⟩
        have ha' : d_lo < ((a.2.val : ℤ) - (x.2.val : ℤ)).natAbs ∧
            ((a.2.val : ℤ) - (x.2.val : ℤ)).natAbs ≤ d_mid ∧
            ((a.1.val : ℤ) - (x.1.val : ℤ)).natAbs ≤ d_hi := (Finset.mem_filter.mp haM).2
        have hb' : d_lo < ((b.2.val : ℤ) - (x.2.val : ℤ)).natAbs ∧
            ((b.2.val : ℤ) - (x.2.val : ℤ)).natAbs ≤ d_mid ∧
            ((b.1.val : ℤ) - (x.1.val : ℤ)).natAbs ≤ d_hi := (Finset.mem_filter.mp hbM).2
        rcases ha' with ⟨ha1, ha2, ha3⟩; rcases hb' with ⟨hb1, hb2, hb3⟩
        ext
        · omega
        · by_cases hay : (x.2.val : ℤ) ≤ (a.2.val : ℤ)
          · have hby : (x.2.val : ℤ) ≤ (b.2.val : ℤ) := hsign.mp hay
            omega
          · have hby : ¬ (x.2.val : ℤ) ≤ (b.2.val : ℤ) := fun h => hay (hsign.mpr h)
            omega
      have hle := Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
      simpa [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, mul_assoc] using hle
    · have hemp : A2 = ∅ := by
        ext u; simp only [A2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        omega
      rw [hemp]; simp
  calc
    (Finset.univ.filter (fun u : Box m =>
        boxDist u x ≤ d_hi ∧ d_lo < boxDist u x ∧ boxDist u x ≤ d_mid)).card
        ≤ (A1 ∪ A2).card := Finset.card_le_card hsub
    _ ≤ A1.card + A2.card := Finset.card_union_le A1 A2
    _ ≤ 2 * (d_mid - d_lo) * (2 * d_hi + 1) + 2 * (d_mid - d_lo) * (2 * d_hi + 1) :=
          Nat.add_le_add hcardA1 hcardA2
    _ = 4 * (d_mid - d_lo) * (2 * d_hi + 1) := by ring

/-- Every block `b : BlockIdx r` contains at most 4 sites of `Box (2*r)`. -/
lemma card_blockOf_preimage_le {r : ℕ} (S : Finset (Box (2 * r))) :
    S.card ≤ 4 * (S.image blockOf).card := by
  have hfib : ∀ b ∈ S.image blockOf, (S.filter (fun u => blockOf u = b)).card ≤ 4 := by
    intro b _
    have hsub : S.filter (fun u => blockOf u = b) ⊆
        Finset.univ.filter (fun u : Box (2 * r) => blockOf u = b) :=
      Finset.filter_subset_filter _ (Finset.subset_univ _)
    refine (Finset.card_le_card hsub).trans ?_
    have hinj : Set.InjOn cornerOf (↑(Finset.univ.filter (fun u : Box (2 * r) => blockOf u = b)) : Set (Box (2 * r))) := by
      intro u hu v hv huv
      have hu' : blockOf u = b := (Finset.mem_filter.mp hu).2
      have hv' : blockOf v = b := (Finset.mem_filter.mp hv).2
      have hbx : u.1.val / 2 = v.1.val / 2 := congrArg (fun p : BlockIdx r => p.1.val) (hu'.trans hv'.symm)
      have hby : u.2.val / 2 = v.2.val / 2 := congrArg (fun p : BlockIdx r => p.2.val) (hu'.trans hv'.symm)
      have hc : 2 * (u.1.val % 2) + u.2.val % 2 = 2 * (v.1.val % 2) + v.2.val % 2 :=
        congrArg Fin.val huv
      ext <;> omega
    have hle := Finset.card_le_card_of_injOn cornerOf (fun _ _ => Finset.mem_univ _) hinj
    simpa [Fintype.card_fin] using hle
  rw [Finset.card_eq_sum_card_fiberwise (f := blockOf) (t := S.image blockOf)
      (fun u hu => Finset.mem_image_of_mem blockOf hu)]
  calc
    ∑ b ∈ S.image blockOf, (S.filter (fun u => blockOf u = b)).card
        ≤ ∑ _b ∈ S.image blockOf, 4 := Finset.sum_le_sum hfib
    _ = 4 * (S.image blockOf).card := by simp [mul_comm]

/-- Snapshot-color predicate at tick `K_T` for a block word `X : BlockSearch.Input (BlockIdx r)`. -/
def snapColor {r K₀ : ℕ} (ext col : Bool) (ω : Fin K₀ → Box (2 * r) → Bool) (K_T : ℕ)
    (X : BlockSearch.Input (BlockIdx r)) (u : Box (2 * r)) : Bool :=
  decide (boxTraj ext ((stateToBlocks r col).symm X) ω K_T u = col)

/-- Reachability inside `U(x, d)` via `snapColor`-true paths in `boxGraph (2*r)`. -/
def snapReach {r K₀ : ℕ} (ext col : Bool) (ω : Fin K₀ → Box (2 * r) → Bool) (K_T : ℕ)
    (x : Box (2 * r)) (d : ℕ) (X : BlockSearch.Input (BlockIdx r)) (u : Box (2 * r)) : Prop :=
  ∃ (P : List (Box (2 * r))) (hne : P ≠ []),
    P.head hne = x ∧ P.getLast hne = u ∧
    (∀ w ∈ P, boxDist w x ≤ d ∧ snapColor ext col ω K_T X w = true) ∧
    BoxPath P

/-- Stage-`i` anchor-hit event `f_i`: some vertex in `C_i(X)` belongs to an all-`col` block (`letter 0`). -/
def stageHit {r K₀ : ℕ} (ext col : Bool) (ω : Fin K₀ → Box (2 * r) → Bool) (K_T : ℕ)
    (x : Box (2 * r)) (d : ℕ) (X : BlockSearch.Input (BlockIdx r)) : Prop :=
  ∃ u : Box (2 * r), snapReach ext col ω K_T x d X u ∧ X (blockOf u) = 0

/-- Stage-`i` bad event `E_i`: `C_i(X)` reaches distance `d` from `x` AND `stageHit` is false! -/
def stageBad {r K₀ : ℕ} (ext col : Bool) (ω : Fin K₀ → Box (2 * r) → Bool) (K_T : ℕ)
    (x : Box (2 * r)) (d : ℕ) (X : BlockSearch.Input (BlockIdx r)) : Prop :=
  (∃ u : Box (2 * r), snapReach ext col ω K_T x d X u ∧ boxDist u x = d) ∧
  ¬ stageHit ext col ω K_T x d X

/-- Combine a fixed `Past` assignment and a variable `Fresh` assignment into a full `BlockIdx r` word. -/
def combineBlocks {r : ℕ} (Past : Finset (BlockIdx r))
    (xp : {b // b ∈ Past} → BlockSearch.Letter)
    (xf : {b // b ∉ Past} → BlockSearch.Letter) : BlockSearch.Input (BlockIdx r) :=
  fun b => if h : b ∈ Past then xp ⟨b, h⟩ else xf ⟨b, h⟩

open scoped Classical in
/-- **Single-stage conditional adaptive BFS bound** (Section 4 of `Proof.md`):
Fix `ω` with no length-`D` backward chronological path up to `K_T`, fix `d_lo < d_hi` with
`d_lo + D + 2 + k ≤ d_hi` (`k ≥ 4`), let `Past := blocksTouching x (d_lo + D)`, and fix ANY
realization `xp` on `Past`. Then the number `A.card` of fresh assignments `xf` on `Pastᶜ`
satisfying `stageBad ... d_hi (combineBlocks Past xp xf)` obeys
`(2 * (k / 4) * A.card)^2 ≤ 15 * M * (Fintype.card (Input Fresh))^2`,
where `M = (4 * (D + 3) * (2 * d_hi + 1) + 4 * k) * (2 * D + 1)^2 + 1`! -/
lemma single_stage_bound {r K₀ K_T D : ℕ} (ext col : Bool) (hKT : K_T ≤ K₀)
    (ω : Fin K₀ → Box (2 * r) → Bool)
    (hnoD : ∀ u : Box (2 * r), ¬ HasChronoFwd (boxGraph (2 * r)) K_T D
      (fun t w => ω ⟨t.rev.val, by omega⟩ w) u)
    (x : Box (2 * r)) {d_lo d_hi k : ℕ}
    (hk_gap : d_lo + D + 2 + k ≤ d_hi)
    (xp : {b // b ∈ blocksTouching x (d_lo + D)} → BlockSearch.Letter) :
    let Past := blocksTouching x (d_lo + D)
    let Fresh := {b : BlockIdx r // b ∉ Past}
    let M : ℕ := (4 * (D + 3) * (2 * d_hi + 1) + 4 * k) * (2 * D + 1) ^ 2 + 1
    let A := (Finset.univ : Finset (BlockSearch.Input Fresh)).filter
      (fun xf => stageBad ext col ω K_T x d_hi (combineBlocks Past xp xf))
    (2 * (k / 4 : ℕ) * (A.card : ℝ)) ^ 2 ≤
      15 * (M : ℝ) * (Fintype.card (BlockSearch.Input Fresh) : ℝ) ^ 2 := by
  intro Past Fresh M A
  -- Local dependence: if `X₁, X₂` agree on `blocksTouching u D`, then `snapColor X₁ u = snapColor X₂ u`!
  have hsnap_local : ∀ (X₁ X₂ : BlockSearch.Input (BlockIdx r)) (u : Box (2 * r)),
      (∀ b ∈ blocksTouching u D, X₁ b = X₂ b) →
      snapColor ext col ω K_T X₁ u = snapColor ext col ω K_T X₂ u := by
    intro X₁ X₂ u hag
    have hbox : boxTraj ext ((stateToBlocks r col).symm X₁) ω K_T u =
        boxTraj ext ((stateToBlocks r col).symm X₂) ω K_T u := by
      by_contra hne
      have hbit : ∀ w : Box (2 * r), boxDist w u ≤ D →
          (stateToBlocks r col).symm X₁ w = (stateToBlocks r col).symm X₂ w := by
        intro w hw
        rw [stateToBlocks_symm_apply, stateToBlocks_symm_apply]
        have hbm : blockOf w ∈ blocksTouching u D :=
          Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩
        rw [hag (blockOf w) hbm]
      obtain ⟨S, hS, dirs, _, hwalk⟩ :=
        disagree_init_implies_chrono_fwd ext hKT ω D K_T le_rfl _ _ u hbit hne
      exact hnoD u ⟨S, hS, dirs, hwalk⟩
    simp [snapColor, hbox]
  -- Build the history-driven adaptive search on `Fresh`!
  let fillHist (hist : List (Fresh × BlockSearch.Letter)) : BlockSearch.Input (BlockIdx r) :=
    combineBlocks Past xp (fun bf =>
      match hist.find? (fun p => decide (p.1 = bf)) with
      | some p => p.2
      | none => 0)
  let isEval (hist : List (Fresh × BlockSearch.Letter)) (u : Box (2 * r)) : Bool :=
    decide (∀ b ∈ blocksTouching u D, ∀ hb : b ∉ Past, (⟨b, hb⟩ : Fresh) ∈ hist.map Prod.fst)
  let evalSnap (hist : List (Fresh × BlockSearch.Letter)) (u : Box (2 * r)) : Bool :=
    snapColor ext col ω K_T (fillHist hist) u
  -- `Confirmed hist` = sites in `U(x, d_hi)` reachable from `x` via `isEval ∧ evalSnap` vertices!
  let confirmed (hist : List (Fresh × BlockSearch.Letter)) : Finset (Box (2 * r)) :=
    Finset.univ.filter (fun u : Box (2 * r) =>
      ∃ (P : List (Box (2 * r))) (hne : P ≠ []),
        P.head hne = x ∧ P.getLast hne = u ∧
        (∀ w ∈ P, boxDist w x ≤ d_hi ∧ isEval hist w = true ∧ evalSnap hist w = true) ∧
        BoxPath P)
  let extDisc (hist : List (Fresh × BlockSearch.Letter)) : Finset (Box (2 * r)) :=
    (confirmed hist).filter (fun u => d_lo + D + 2 < boxDist u x)
  -- Frontier: sites `u ∈ U(x, d_hi)` that are `x` or adjacent to `confirmed hist`, not yet evaluated!
  let frontier (hist : List (Fresh × BlockSearch.Letter)) : Finset (Box (2 * r)) :=
    Finset.univ.filter (fun u : Box (2 * r) =>
      boxDist u x ≤ d_hi ∧ isEval hist u = false ∧
      (u = x ∨ ∃ w ∈ confirmed hist, ∃ dir : Fin 4, (boxGraph (2 * r)).nbr w dir = some u))
  -- Deterministic selector `choose hist`: stop if `|extDisc| ≥ k` or `frontier = ∅`;
  -- otherwise pick an arbitrary `(u ∈ frontier, b ∈ blocksTouching u D \ Past \ hist)`.
  let choose (hist : List (Fresh × BlockSearch.Letter)) : Option Fresh :=
    if hstop : k ≤ (extDisc hist).card then none
    else
      if hf : (frontier hist).Nonempty then
        let u := (Finset.univ.toList.filter (· ∈ frontier hist)).head (by
          obtain ⟨u0, hu0⟩ := hf
          intro he
          have : u0 ∈ Finset.univ.toList.filter (· ∈ frontier hist) :=
            List.mem_filter.mpr ⟨Finset.mem_toList.mpr (Finset.mem_univ _), by simpa using hu0⟩
          rw [he] at this; simp at this)
        let rem := Finset.univ.toList.filter (fun bf : Fresh =>
          bf.1 ∈ blocksTouching u D ∧ bf ∉ hist.map Prod.fst)
        rem.head?
      else none
  let q : BlockSearch.Search Fresh M := mkSearch M choose
  -- Define Boolean event `f : Input Fresh → Bool` = `stageHit`
  let f : BlockSearch.Input Fresh → Bool :=
    fun xf => decide (stageHit ext col ω K_T x d_hi (combineBlocks Past xp xf))
  -- (1) `f` is increasing (`BlockSearch.Search.increase f`)!
  have hf_inc : BlockSearch.Search.increase f := by
    intro xf bf hfx
    simp only [f, decide_eq_true_eq] at hfx ⊢
    obtain ⟨u, ⟨P, hPne, hPhd, hPlast, hPcond, hPch⟩, hanc⟩ := hfx
    have hupd_eq : combineBlocks Past xp (Function.update xf bf 0) =
        Function.update (combineBlocks Past xp xf) bf.1 0 := by
      funext b
      unfold combineBlocks
      by_cases hbP : b ∈ Past
      · have hne : b ≠ bf.1 := fun heq => bf.2 (heq ▸ hbP)
        simp [hbP, Function.update_of_ne hne]
      · by_cases hbe : b = bf.1
        · subst hbe; simp [hbP]
        · have hne' : (⟨b, hbP⟩ : Fresh) ≠ bf := fun heq => hbe (congrArg Subtype.val heq)
          simp [hbP, Function.update_of_ne hbe, Function.update_of_ne hne']
    rw [hupd_eq]
    refine ⟨u, ⟨P, hPne, hPhd, hPlast, fun w hw => ⟨(hPcond w hw).1, ?_⟩, hPch⟩, ?_⟩
    · have hw_col : boxTraj ext ((stateToBlocks r col).symm (combineBlocks Past xp xf)) ω K_T w = col := by
        simpa [snapColor] using (hPcond w hw).2
      simpa [snapColor] using boxTraj_col_mono ext col ω K_T (combineBlocks Past xp xf) bf.1 w hw_col
    · by_cases hbe : blockOf u = bf.1
      · rw [hbe, Function.update_self]
      · rw [Function.update_of_ne hbe]; exact hanc
  -- (2) Key property of `runHist`: for any `xf`, `fillHist (runHist choose xf t)` agrees with
  -- `combineBlocks Past xp xf` on every block in `Past` and every block in `runHist`!
  have hfill_agree : ∀ (xf : BlockSearch.Input Fresh) (t : ℕ) (u : Box (2 * r)),
      isEval (runHist choose xf t) u = true →
      evalSnap (runHist choose xf t) u = snapColor ext col ω K_T (combineBlocks Past xp xf) u := by
    intro xf t u hev
    apply hsnap_local
    intro b hb
    unfold fillHist combineBlocks
    by_cases hbP : b ∈ Past
    · simp [hbP]
    · simp only [hbP, ↓reduceDIte]
      have hmem : (⟨b, hbP⟩ : Fresh) ∈ (runHist choose xf t).map Prod.fst := by
        simp only [isEval, decide_eq_true_eq] at hev
        exact hev b hb hbP
      obtain ⟨p, hp_mem, hp_fst⟩ := List.mem_map.mp hmem
      cases hfind : (runHist choose xf t).find? (fun p => decide (p.1 = ⟨b, hbP⟩)) with
      | none =>
        exfalso
        have := List.find?_eq_none.mp hfind p hp_mem
        simp [hp_fst] at this
      | some p' =>
        have hp'_mem := List.mem_of_find?_eq_some hfind
        have hp'_eq : p'.1 = ⟨b, hbP⟩ := by
          simpa using List.find?_some hfind
        dsimp only
        rw [runHist_sound choose xf t p' hp'_mem, hp'_eq]
  -- (3) `confirmed` is monotone in `t`, and whenever `choose (runHist t) = none`, EITHER
  -- `k ≤ (extDisc (runHist t)).card` OR `frontier (runHist t) = ∅`!
  have hchoose_none : ∀ (hist : List (Fresh × BlockSearch.Letter)),
      choose hist = none → k ≤ (extDisc hist).card ∨ frontier hist = ∅ := by
    intro hist hc
    unfold choose at hc
    split_ifs at hc with hstop hf
    · exact Or.inl hstop
    · exfalso
      -- `u ∈ frontier hist` has `isEval hist u = false`, so `rem` is nonempty!
      have hfl_ne : Finset.univ.toList.filter (· ∈ frontier hist) ≠ [] := by
        obtain ⟨u₀, hu₀⟩ := hf
        intro hemp
        have hmem : u₀ ∈ Finset.univ.toList.filter (· ∈ frontier hist) :=
          List.mem_filter.mpr ⟨Finset.mem_toList.mpr (Finset.mem_univ _), by simpa using hu₀⟩
        rw [hemp] at hmem; simp at hmem
      set u := (Finset.univ.toList.filter (· ∈ frontier hist)).head hfl_ne
      have hu_mem : u ∈ frontier hist := by
        have h1 := List.head_mem hfl_ne
        exact of_decide_eq_true (List.mem_filter.mp h1).2
      have hnot_ev : isEval hist u = false := (Finset.mem_filter.mp hu_mem).2.2.1
      simp only [isEval, decide_eq_false_iff_not] at hnot_ev
      push Not at hnot_ev
      obtain ⟨b, hb_touch, hbP, hb_not⟩ := hnot_ev
      have hrem_mem : (⟨b, hbP⟩ : Fresh) ∈ Finset.univ.toList.filter (fun bf : Fresh =>
          bf.1 ∈ blocksTouching u D ∧ bf ∉ hist.map Prod.fst) :=
        List.mem_filter.mpr ⟨Finset.mem_toList.mpr (Finset.mem_univ _), by simp [hb_touch, hb_not]⟩
      dsimp only at hc
      cases hrem : Finset.univ.toList.filter (fun bf : Fresh =>
          bf.1 ∈ blocksTouching u D ∧ bf ∉ hist.map Prod.fst) with
      | nil => rw [hrem] at hrem_mem; simp at hrem_mem
      | cons a as => rw [hrem] at hc; simp at hc
    · exact Or.inr (Finset.not_nonempty_iff_eq_empty.mp hf)
  -- (4) Show that for EVERY `xf`, at step `M` the search MUST have stopped (`choose (runHist M) = none`)!
  have hstop_M : ∀ xf : BlockSearch.Input Fresh,
      k ≤ (extDisc (runHist choose xf M)).card ∨ frontier (runHist choose xf M) = ∅ := by
    intro xf
    -- First show `confirmed` is monotone in `t`
    have hconf_mono : ∀ {t₁ t₂ : ℕ}, t₁ ≤ t₂ →
        confirmed (runHist choose xf t₁) ⊆ confirmed (runHist choose xf t₂) := by
      intro t₁ t₂ hle u hu
      have hhist_sub : ∀ bf, bf ∈ (runHist choose xf t₁).map Prod.fst →
          bf ∈ (runHist choose xf t₂).map Prod.fst := by
        intro bf hbf
        rw [mem_runHist_iff] at hbf ⊢
        obtain ⟨s, hs, h⟩ := hbf
        exact ⟨s, by omega, h⟩
      obtain ⟨P, hPne, hPhd, hPlast, hPcond, hPch⟩ := (Finset.mem_filter.mp hu).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, P, hPne, hPhd, hPlast, ?_, hPch⟩
      intro w hw
      have hev1 : isEval (runHist choose xf t₁) w = true := (hPcond w hw).2.1
      have hev2 : isEval (runHist choose xf t₂) w = true := by
        simp only [isEval, decide_eq_true_eq] at hev1 ⊢
        intro b hb hbP; exact hhist_sub _ (hev1 b hb hbP)
      refine ⟨(hPcond w hw).1, hev2, ?_⟩
      rw [hfill_agree xf t₂ w hev2, ← hfill_agree xf t₁ w hev1]
      exact (hPcond w hw).2.2
    -- If `choose (runHist t) = none` for ANY `t ≤ M`, `runHist` stays constant forever and we are done!
    by_cases hex_stop : ∃ t ≤ M, choose (runHist choose xf t) = none
    · obtain ⟨t0, ht0_le, ht0_none⟩ := hex_stop
      have hconst : ∀ s, t0 ≤ s → runHist choose xf s = runHist choose xf t0 := by
        intro s hs
        induction s, hs using Nat.le_induction with
        | base => rfl
        | succ s hs ih => simp [runHist, ih, ht0_none]
      rw [hconst M ht0_le]
      exact hchoose_none _ ht0_none
    · -- Otherwise, for EVERY `t < M`, `choose (runHist t)` returns `some bf` with `bf ∉ runHist t`,
      -- so `(runHist M).length = M` and `|(extDisc (runHist (M - 1)))| < k`!
      -- Yet EVERY queried block in `runHist M` belongs to `blocksTouching u D` for some `u` in
      -- `Annulus(d_lo, d_lo + D + 3) ∪ Nbrs(extDisc (runHist (M - 1)))`, which has `< M` blocks! Contradiction!
      exfalso
      push Not at hex_stop
      have hlen_M : (runHist choose xf M).length = M := by
        have hstep : ∀ t ≤ M, (runHist choose xf t).length = t := by
          intro t
          induction t with
          | zero => intro _; rfl
          | succ t ih =>
            intro ht
            have hne : choose (runHist choose xf t) ≠ none := hex_stop t (by omega)
            cases hc : choose (runHist choose xf t) with
            | none => exact absurd hc hne
            | some bf =>
              -- Show `bf ∉ (runHist t).map Prod.fst` (guaranteed by `rem` filter in `choose`!)
              have hnotmem : bf ∉ (runHist choose xf t).map Prod.fst := by
                unfold choose at hc
                by_cases hstop : k ≤ (extDisc (runHist choose xf t)).card
                · rw [dif_pos hstop] at hc; cases hc
                · rw [dif_neg hstop] at hc
                  by_cases hf : (frontier (runHist choose xf t)).Nonempty
                  · rw [dif_pos hf] at hc
                    have hmem := List.mem_of_head? hc
                    exact (of_decide_eq_true (List.mem_filter.mp hmem).2).2
                  · rw [dif_neg hf] at hc; cases hc
              simp [runHist, hc, hnotmem, ih (by omega)]
        exact hstep M le_rfl
      -- Bound `(runHist M).map Prod.fst |>.toFinset.card < M` via Bucket 2 + Bucket 3!
      let U_ann : Finset (Box (2 * r)) :=
        Finset.univ.filter (fun u => boxDist u x ≤ d_hi ∧ d_lo < boxDist u x ∧ boxDist u x ≤ d_lo + D + 3)
      let E_prev : Finset (Box (2 * r)) := extDisc (runHist choose xf (M - 1))
      have hE_prev_lt : E_prev.card < k := by
        have hne := hex_stop (M - 1) (by omega)
        by_contra hge; push Not at hge
        unfold choose at hne; rw [dif_pos hge] at hne; exact hne rfl
      let U_nbr : Finset (Box (2 * r)) :=
        E_prev.biUnion (fun w => (Finset.univ : Finset (Fin 4)).biUnion (fun dir =>
          match (boxGraph (2 * r)).nbr w dir with | some u => {u} | none => ∅))
      let AllowedBlocks : Finset (BlockIdx r) :=
        (U_ann ∪ U_nbr).biUnion (fun u => blocksTouching u D)
      have hsub_all : ((runHist choose xf M).map Prod.fst).toFinset.image Subtype.val ⊆ AllowedBlocks := by
        intro b hb
        obtain ⟨bf, hbf_mem, rfl⟩ := Finset.mem_image.mp hb
        have hmem_list : bf ∈ (runHist choose xf M).map Prod.fst := List.mem_toFinset.mp hbf_mem
        obtain ⟨s, hs_lt, hs_ask⟩ := (mem_runHist_iff choose xf bf M).mp hmem_list
        -- Extract the frontier vertex `u` at step `s < M` for which `bf` was chosen!
        unfold runAsk at hs_ask
        cases hc : choose (runHist choose xf s) with
        | none => simp [hc] at hs_ask
        | some bf' =>
          simp only [hc] at hs_ask
          by_cases hdup : bf' ∈ (runHist choose xf s).map Prod.fst
          · simp [hdup] at hs_ask
          · simp only [hdup, ↓reduceIte, Option.some.injEq] at hs_ask
            rw [hs_ask] at hc
            unfold choose at hc
            by_cases hstop : k ≤ (extDisc (runHist choose xf s)).card
            · rw [dif_pos hstop] at hc; cases hc
            · rw [dif_neg hstop] at hc
              by_cases hf : (frontier (runHist choose xf s)).Nonempty
              · rw [dif_pos hf] at hc
                have hfl_ne : Finset.univ.toList.filter (· ∈ frontier (runHist choose xf s)) ≠ [] := by
                  obtain ⟨u₀, hu₀⟩ := hf
                  intro hemp
                  have hmem : u₀ ∈ Finset.univ.toList.filter (· ∈ frontier (runHist choose xf s)) :=
                    List.mem_filter.mpr ⟨Finset.mem_toList.mpr (Finset.mem_univ _), by simpa using hu₀⟩
                  rw [hemp] at hmem; simp at hmem
                set u := (Finset.univ.toList.filter (· ∈ frontier (runHist choose xf s))).head hfl_ne
                have hu_fr : u ∈ frontier (runHist choose xf s) := by
                  have h1 := List.head_mem hfl_ne
                  exact of_decide_eq_true (List.mem_filter.mp h1).2
                have hbf_touch : bf.1 ∈ blocksTouching u D := by
                  have h1 := List.mem_of_head? hc
                  exact (of_decide_eq_true (List.mem_filter.mp h1).2).1
                have hu_gt : d_lo < boxDist u x := by
                  by_contra hle; push Not at hle
                  apply bf.2
                  obtain ⟨w, hw_mem, hw_eq⟩ := Finset.mem_image.mp hbf_touch
                  have hw_d : boxDist w u ≤ D := (Finset.mem_filter.mp hw_mem).2
                  have htri := boxDist_triangle w u x
                  exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, hw_eq⟩
                have hu_hi : boxDist u x ≤ d_hi := (Finset.mem_filter.mp hu_fr).2.1
                refine Finset.mem_biUnion.mpr ⟨u, ?_, hbf_touch⟩
                by_cases hu_mid : boxDist u x ≤ d_lo + D + 3
                · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_hi, hu_gt, hu_mid⟩)
                · have hne_x : u ≠ x := by intro heq; rw [heq, boxDist_self] at hu_mid; omega
                  rcases (Finset.mem_filter.mp hu_fr).2.2.2 with hxx | ⟨w, hw_conf, dir, hdir⟩
                  · exact absurd hxx hne_x
                  · have hw_dist : d_lo + D + 2 < boxDist w x := by
                      have h1 := boxDist_nbr hdir
                      have htri := boxDist_triangle u w x
                      rw [boxDist_symm] at h1; omega
                    have hw_prev : w ∈ E_prev :=
                      Finset.mem_filter.mpr ⟨hconf_mono (by omega : s ≤ M - 1) hw_conf, hw_dist⟩
                    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w, hw_prev,
                      Finset.mem_biUnion.mpr ⟨dir, Finset.mem_univ _, ?_⟩⟩)
                    simp [hdir]
              · rw [dif_neg hf] at hc; cases hc
      have hcard_lt : AllowedBlocks.card < M := by
        have hU_ann : U_ann.card ≤ 4 * (D + 3) * (2 * d_hi + 1) := by
          have := card_annulus_le x d_lo (d_lo + D + 3) d_hi
          rwa [show d_lo + D + 3 - d_lo = D + 3 by omega] at this
        have hU_nbr : U_nbr.card ≤ 4 * k := by
          calc
            U_nbr.card ≤ ∑ w ∈ E_prev, ((Finset.univ : Finset (Fin 4)).biUnion (fun dir =>
                match (boxGraph (2 * r)).nbr w dir with | some u => {u} | none => ∅)).card :=
              Finset.card_biUnion_le
            _ ≤ ∑ _w ∈ E_prev, 4 := by
              apply Finset.sum_le_sum; intro w _
              calc _ ≤ ∑ dir : Fin 4, (match (boxGraph (2 * r)).nbr w dir with | some u => ({u} : Finset _) | none => ∅).card :=
                    Finset.card_biUnion_le
                _ ≤ ∑ _dir : Fin 4, 1 := by
                    apply Finset.sum_le_sum; intro dir _
                    cases (boxGraph (2 * r)).nbr w dir <;> simp
                _ = 4 := by simp
            _ = E_prev.card * 4 := by simp
            _ ≤ 4 * k := by omega
        calc
          AllowedBlocks.card ≤ ∑ u ∈ U_ann ∪ U_nbr, (blocksTouching u D).card := Finset.card_biUnion_le
          _ ≤ ∑ _u ∈ U_ann ∪ U_nbr, (2 * D + 1) ^ 2 := Finset.sum_le_sum (fun u _ => card_blocksTouching_le u D)
          _ = (U_ann ∪ U_nbr).card * (2 * D + 1) ^ 2 := by simp
          _ ≤ (U_ann.card + U_nbr.card) * (2 * D + 1) ^ 2 :=
                Nat.mul_le_mul_right _ (Finset.card_union_le U_ann U_nbr)
          _ ≤ (4 * (D + 3) * (2 * d_hi + 1) + 4 * k) * (2 * D + 1) ^ 2 :=
                Nat.mul_le_mul_right _ (Nat.add_le_add hU_ann hU_nbr)
          _ < M := Nat.lt_succ_self _
      have hcard_eq : (((runHist choose xf M).map Prod.fst).toFinset.image Subtype.val).card = M := by
        rw [Finset.card_image_of_injective _ Subtype.val_injective,
            List.toFinset_card_of_nodup (runHist_nodup choose xf M), List.length_map, hlen_M]
      have hle := Finset.card_le_card hsub_all
      omega
  -- (5) For every `xf ∈ A`, show `k / 4 ≤ (q.pivots f xf).card`!
  have hmany : ∀ xf ∈ A, k / 4 ≤ (q.pivots f xf).card := by
    intro xf hxf
    have hbad : stageBad ext col ω K_T x d_hi (combineBlocks Past xp xf) :=
      (Finset.mem_filter.mp hxf).2
    -- First show `k ≤ (extDisc (runHist M)).card`!
    have hk_ext : k ≤ (extDisc (runHist choose xf M)).card := by
      rcases hstop_M xf with hk | hfr_empty
      · exact hk
      · -- `frontier = ∅`: every vertex on the reaching path `P` in `hbad.1` must be in `confirmed (runHist M)`!
        obtain ⟨u_end, ⟨P, hPne, hPhd, hPlast, hPcond, hPch⟩, hu_dist⟩ := hbad.1
        have hP_conf : ∀ i : ℕ, (hi : i < P.length) → P[i]'hi ∈ confirmed (runHist choose xf M) := by
          intro i
          induction i with
          | zero =>
            intro hi
            have h0 : P[0]'hi = x := by rw [← List.head_eq_getElem_zero hPne, hPhd]
            have hx_ev : isEval (runHist choose xf M) x = true := by
              by_contra hne
              have hf : isEval (runHist choose xf M) x = false := Bool.eq_false_iff.mpr hne
              have hmem : x ∈ frontier (runHist choose xf M) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [boxDist_self], hf, Or.inl rfl⟩
              rw [hfr_empty] at hmem; exact Finset.notMem_empty _ hmem
            rw [h0]
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, [x], List.cons_ne_nil _ _, rfl, rfl, ?_,
              boxPath_singleton x⟩
            intro w hw; rw [List.mem_singleton.mp hw]
            refine ⟨by simp [boxDist_self], hx_ev, ?_⟩
            rw [hfill_agree xf M x hx_ev]
            have := (hPcond (P[0]'hi) (List.getElem_mem hi)).2
            rwa [h0] at this
          | succ i ih =>
            intro hi
            have hprev := ih (by omega)
            obtain ⟨dir, hdir⟩ := hPch i hi
            have hnext_ev : isEval (runHist choose xf M) (P[i + 1]'hi) = true := by
              by_contra hne
              have hf : isEval (runHist choose xf M) (P[i + 1]'hi) = false := Bool.eq_false_iff.mpr hne
              have hmem : P[i + 1]'hi ∈ frontier (runHist choose xf M) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hPcond _ (List.getElem_mem hi)).1, hf,
                  Or.inr ⟨P[i]'(by omega), hprev, dir, hdir⟩⟩
              rw [hfr_empty] at hmem; exact Finset.notMem_empty _ hmem
            obtain ⟨Q, hQne, hQhd, hQlast, hQcond, hQch⟩ := (Finset.mem_filter.mp hprev).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Q ++ [P[i + 1]'hi], by simp,
              by rw [List.head_append_of_ne_nil hQne, hQhd], by simp, ?_, ?_⟩
            · intro w hw
              rcases List.mem_append.mp hw with h1 | h2
              · exact hQcond w h1
              · rw [List.mem_singleton.mp h2]
                refine ⟨(hPcond _ (List.getElem_mem hi)).1, hnext_ev, ?_⟩
                rw [hfill_agree xf M _ hnext_ev]
                exact (hPcond _ (List.getElem_mem hi)).2
            · exact boxPath_append_singleton hQne hQch (by rwa [hQlast])
        -- Discrete IVT along `P`: for every radius `rad ∈ [d_lo + D + 3, d_lo + D + 2 + k]`,
        -- some vertex `w ∈ P` has `boxDist w x = rad` (hence `w ∈ extDisc`)!
        have hrad_hit : ∀ rad : ℕ, d_lo + D + 3 ≤ rad → rad ≤ d_lo + D + 2 + k →
            ∃ w ∈ extDisc (runHist choose xf M), boxDist w x = rad := by
          intro rad hr1 hr2
          have hex_j : ∃ j : ℕ, ∃ hj : j < P.length, rad ≤ boxDist (P[j]'hj) x := by
            refine ⟨P.length - 1, by have := List.length_pos_of_ne_nil hPne; omega, ?_⟩
            rw [← List.getLast_eq_getElem hPne, hPlast, hu_dist]; omega
          let j0 := Nat.find hex_j
          obtain ⟨hj0, hj0_ge⟩ := Nat.find_spec hex_j
          have hj0' : j0 < P.length := hj0
          have hj0_ge' : rad ≤ boxDist (P[j0]'hj0') x := hj0_ge
          have hj0_pos : 0 < j0 := by
            by_contra h0; have : j0 = 0 := by omega
            have h0eq : P[j0]'hj0' = x := by simp only [this]; rw [← List.head_eq_getElem_zero hPne, hPhd]
            rw [h0eq, boxDist_self] at hj0_ge'; omega
          have hj0_eq : boxDist (P[j0]'hj0') x = rad := by
            have hprev_lt : boxDist (P[j0 - 1]'(by omega)) x < rad := by
              by_contra hge; push Not at hge
              exact Nat.find_min hex_j (show j0 - 1 < j0 by omega) ⟨by omega, hge⟩
            obtain ⟨dir, hdir⟩ := hPch (j0 - 1) (by omega)
            have hstep1 : boxDist (P[j0]'hj0') (P[j0 - 1]'(by omega)) = 1 := by
              rw [boxDist_symm]; convert boxDist_nbr hdir using 2; congr 1; omega
            have htri := boxDist_triangle (P[j0]'hj0') (P[j0 - 1]'(by omega)) x
            omega
          exact ⟨P[j0]'hj0', Finset.mem_filter.mpr ⟨hP_conf j0 hj0', by omega⟩, hj0_eq⟩
        have hcard_rad : (Finset.Icc (d_lo + D + 3) (d_lo + D + 2 + k)).card ≤
            (extDisc (runHist choose xf M)).card := by
          have hsub_img : Finset.Icc (d_lo + D + 3) (d_lo + D + 2 + k) ⊆
              (extDisc (runHist choose xf M)).image (fun w => boxDist w x) := by
            intro rad hrad
            obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.mp hrad
            obtain ⟨w, hw, hweq⟩ := hrad_hit rad hr1 hr2
            exact Finset.mem_image.mpr ⟨w, hw, hweq⟩
          exact (Finset.card_le_card hsub_img).trans Finset.card_image_le
        have hIcc : (Finset.Icc (d_lo + D + 3) (d_lo + D + 2 + k)).card = k := by
          rw [Nat.card_Icc]; omega
        omega
    -- Every `u ∈ extDisc (runHist M)` has `blockOf u ∉ Past` AND `blockOf u` queried at some slot `t ∈ q.pivots f xf`!
    let extBlocks : Finset (BlockIdx r) := (extDisc (runHist choose xf M)).image blockOf
    have hcard_bl : k / 4 ≤ extBlocks.card := by
      have h1 := card_blockOf_preimage_le (extDisc (runHist choose xf M))
      change (extDisc (runHist choose xf M)).card ≤ 4 * extBlocks.card at h1
      omega
    have hbl_piv : ∀ (b : BlockIdx r) (hb : b ∈ extBlocks), ∃ t ∈ q.pivots f xf, q.ask t xf = some ⟨b, by
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hb
        have hu_gt : d_lo + D + 2 < boxDist u x := (Finset.mem_filter.mp hu).2
        intro hbP
        obtain ⟨w, hw_mem, hw_eq⟩ := Finset.mem_image.mp hbP
        have hw_d : boxDist w x ≤ d_lo + D := (Finset.mem_filter.mp hw_mem).2
        have huw : boxDist u w ≤ 1 := by
          have hbx : u.1.val / 2 = w.1.val / 2 := congrArg (fun p : BlockIdx r => p.1.val) hw_eq.symm
          have hby : u.2.val / 2 = w.2.val / 2 := congrArg (fun p : BlockIdx r => p.2.val) hw_eq.symm
          unfold boxDist; omega
        have htri := boxDist_triangle u w x
        omega⟩ := by
      intro b hb
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hb
      have hu_conf : u ∈ confirmed (runHist choose xf M) := (Finset.mem_filter.mp hu).1
      have hu_gt : d_lo + D + 2 < boxDist u x := (Finset.mem_filter.mp hu).2
      have hnotP : blockOf u ∉ Past := by
        intro hbP
        obtain ⟨w, hw_mem, hw_eq⟩ := Finset.mem_image.mp hbP
        have hw_d : boxDist w x ≤ d_lo + D := (Finset.mem_filter.mp hw_mem).2
        have huw : boxDist u w ≤ 1 := by
          have hbx : u.1.val / 2 = w.1.val / 2 := congrArg (fun p : BlockIdx r => p.1.val) hw_eq.symm
          have hby : u.2.val / 2 = w.2.val / 2 := congrArg (fun p : BlockIdx r => p.2.val) hw_eq.symm
          unfold boxDist; omega
        have htri := boxDist_triangle u w x; omega
      obtain ⟨P, hPne, hPhd, hPlast, hPcond, hPch⟩ := (Finset.mem_filter.mp hu_conf).2
      have hu_in_P : u ∈ P := hPlast ▸ List.getLast_mem hPne
      have hu_ev : isEval (runHist choose xf M) u = true := (hPcond u hu_in_P).2.1
      have hmem_hist : (⟨blockOf u, hnotP⟩ : Fresh) ∈ (runHist choose xf M).map Prod.fst := by
        simp only [isEval, decide_eq_true_eq] at hu_ev
        exact hu_ev (blockOf u) (blockOf_mem_blocksTouching u D) hnotP
      obtain ⟨s, hs_lt, hs_ask⟩ := (mem_runHist_iff choose xf ⟨blockOf u, hnotP⟩ M).mp hmem_hist
      refine ⟨⟨s, hs_lt⟩, ?_, hs_ask⟩
      -- Show `⟨s, hs_lt⟩ ∈ q.pivots f xf`, i.e., `f xf = false` and `f (update xf ⟨blockOf u, hnotP⟩ 0) = true`!
      simp only [BlockSearch.Search.pivots, Finset.mem_filter, Finset.mem_univ, true_and,
        BlockSearch.Search.raises, q, mkSearch, hs_ask]
      have hf_false : f xf = false := by
        simp only [f, decide_eq_false_iff_not]; exact hbad.2
      have hf_true : f (Function.update xf ⟨blockOf u, hnotP⟩ 0) = true := by
        simp only [f, decide_eq_true_eq]
        have hupd_eq : combineBlocks Past xp (Function.update xf ⟨blockOf u, hnotP⟩ 0) =
            Function.update (combineBlocks Past xp xf) (blockOf u) 0 := by
          funext b'
          unfold combineBlocks
          by_cases hbP' : b' ∈ Past
          · have hne : b' ≠ blockOf u := fun heq => hnotP (heq ▸ hbP')
            simp [hbP', Function.update_of_ne hne]
          · by_cases hbe : b' = blockOf u
            · subst hbe; simp [hbP']
            · have hne' : (⟨b', hbP'⟩ : Fresh) ≠ ⟨blockOf u, hnotP⟩ :=
                fun heq => hbe (congrArg Subtype.val heq)
              simp [hbP', Function.update_of_ne hbe, Function.update_of_ne hne']
        rw [hupd_eq]
        refine ⟨u, ⟨P, hPne, hPhd, hPlast, fun w hw => ⟨(hPcond w hw).1, ?_⟩, hPch⟩, by simp⟩
        have hw_col : boxTraj ext ((stateToBlocks r col).symm (combineBlocks Past xp xf)) ω K_T w = col := by
          have h1 := (hPcond w hw).2.2
          rw [hfill_agree xf M w (hPcond w hw).2.1] at h1
          simpa [snapColor] using h1
        simpa [snapColor] using boxTraj_col_mono ext col ω K_T (combineBlocks Past xp xf) (blockOf u) w hw_col
      simp [hf_false, hf_true]
    -- Inject `extBlocks` into `q.pivots f xf`!
    have hinj_card : extBlocks.card ≤ (q.pivots f xf).card := by
      choose tf htf_mem htf_ask using fun (b : {b // b ∈ extBlocks}) => hbl_piv b.1 b.2
      let g : {b // b ∈ extBlocks} → Fin M := tf
      have hg_inj : Function.Injective g := by
        intro a b hab
        dsimp only [g] at hab
        have h1 := htf_ask a
        have h2 := htf_ask b
        rw [hab] at h1
        have h3 := Option.some.inj (h1.symm.trans h2)
        exact Subtype.ext (congrArg (Subtype.val : Fresh → BlockIdx r) h3)
      have hsub : Finset.univ.image g ⊆ q.pivots f xf := by
        intro t ht
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp ht
        exact htf_mem a
      calc extBlocks.card = Fintype.card {b // b ∈ extBlocks} := (Fintype.card_coe extBlocks).symm
        _ = (Finset.univ.image g).card := (Finset.card_image_of_injective _ hg_inj).symm
        _ ≤ (q.pivots f xf).card := Finset.card_le_card hsub
    exact hcard_bl.trans hinj_card
  exact q.stage_bound hf_inc A (k / 4) hmany

/-! ## 5. Iterating 40 concentric stages & proving `exists_H : HypH` -/

open scoped Classical in
/-- Set of block inputs satisfying `stageBad` on the first `j` concentric shells `i * step_d` (`1 ≤ i ≤ j`). -/
noncomputable def stageBadSet {r K₀ : ℕ} (ext col : Bool)
    (ω : Fin K₀ → Box (2 * r) → Bool) (K_T : ℕ) (x : Box (2 * r)) (step_d j : ℕ) :
    Finset (BlockSearch.Input (BlockIdx r)) :=
  (Finset.univ : Finset (BlockSearch.Input (BlockIdx r))).filter
    (fun X => ∀ i : ℕ, 1 ≤ i → i ≤ j → stageBad ext col ω K_T x (i * step_d) X)

open scoped Classical in
/-- Iterating `single_stage_bound` across `B` concentric shells `d_i = i * step_d` (`1 ≤ i ≤ B`):
if `D + 2 + k ≤ step_d` and `1 ≤ k / 4`, then the fraction of `X : Input (BlockIdx r)` in
`stageBadSet ... B` has `((|Bad| / |Input|)^2) ≤ (15 * M / (2 * (k / 4))^2)^B`! -/
lemma multi_stage_bound {r K₀ K_T D : ℕ} (ext col : Bool) (hKT : K_T ≤ K₀)
    (ω : Fin K₀ → Box (2 * r) → Bool)
    (hnoD : ∀ u : Box (2 * r), ¬ HasChronoFwd (boxGraph (2 * r)) K_T D
      (fun t w => ω ⟨t.rev.val, by omega⟩ w) u)
    (x : Box (2 * r)) (step_d k : ℕ)
    (hgap : D + 2 + k ≤ step_d) (hk4 : 0 < k / 4) (B : ℕ) :
    let M : ℕ := (4 * (D + 3) * (2 * (B * step_d) + 1) + 4 * k) * (2 * D + 1) ^ 2 + 1
    (((stageBadSet ext col ω K_T x step_d B).card : ℝ) /
      (Fintype.card (BlockSearch.Input (BlockIdx r)) : ℝ)) ^ 2 ≤
      ((15 * (M : ℝ)) / ((2 * ((k / 4 : ℕ) : ℝ)) ^ 2)) ^ B := by
  -- Prove a clean induction on `j ≤ B` with a FIXED budget `M_max = M(B)`!
  let M_max : ℕ := (4 * (D + 3) * (2 * (B * step_d) + 1) + 4 * k) * (2 * D + 1) ^ 2 + 1
  let ρ : ℝ := (15 * (M_max : ℝ)) / ((2 * ((k / 4 : ℕ) : ℝ)) ^ 2)
  have hρ_nonneg : 0 ≤ ρ := by positivity
  have hcard_pos : (0 : ℝ) < (Fintype.card (BlockSearch.Input (BlockIdx r)) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hind : ∀ j : ℕ, j ≤ B →
      (((stageBadSet ext col ω K_T x step_d j).card : ℝ) /
        (Fintype.card (BlockSearch.Input (BlockIdx r)) : ℝ)) ^ 2 ≤ ρ ^ j := by
    intro j
    induction j with
    | zero =>
      intro _
      simp only [pow_zero]
      have hle : ((stageBadSet ext col ω K_T x step_d 0).card : ℝ) ≤
          (Fintype.card (BlockSearch.Input (BlockIdx r)) : ℝ) := by
        exact_mod_cast Finset.card_le_univ _
      have hdiv : ((stageBadSet ext col ω K_T x step_d 0).card : ℝ) /
          (Fintype.card (BlockSearch.Input (BlockIdx r)) : ℝ) ≤ 1 :=
        (div_le_one hcard_pos).mpr hle
      nlinarith [div_nonneg (Nat.cast_nonneg (stageBadSet ext col ω K_T x step_d 0).card) hcard_pos.le]
    | succ j ih =>
      intro hjB
      let Past := blocksTouching x (j * step_d + D)
      let Fresh := {b : BlockIdx r // b ∉ Past}
      let eSplit : BlockSearch.Input (BlockIdx r) ≃
          BlockSearch.Input {b // b ∈ Past} × BlockSearch.Input Fresh :=
        { toFun := fun X => (fun b => X b.1, fun b => X b.1)
          invFun := fun p => combineBlocks Past p.1 p.2
          left_inv := fun X => by funext b; unfold combineBlocks; by_cases h : b ∈ Past <;> simp [h]
          right_inv := fun ⟨xp, xf⟩ => by ext ⟨b, hb⟩ <;> simp [combineBlocks, hb] }
      have hBad_j_past : ∀ (xp : BlockSearch.Input {b // b ∈ Past})
          (xf₁ xf₂ : BlockSearch.Input Fresh),
          (∀ i, 1 ≤ i → i ≤ j → stageBad ext col ω K_T x (i * step_d) (combineBlocks Past xp xf₁)) →
          (∀ i, 1 ≤ i → i ≤ j → stageBad ext col ω K_T x (i * step_d) (combineBlocks Past xp xf₂)) := by
        intro xp xf₁ xf₂ h1 i hi1 hi2
        have hsnap_eq : ∀ u : Box (2 * r), boxDist u x ≤ i * step_d →
            snapColor ext col ω K_T (combineBlocks Past xp xf₁) u =
            snapColor ext col ω K_T (combineBlocks Past xp xf₂) u := by
          intro u hu
          have hbox : boxTraj ext ((stateToBlocks r col).symm (combineBlocks Past xp xf₁)) ω K_T u =
              boxTraj ext ((stateToBlocks r col).symm (combineBlocks Past xp xf₂)) ω K_T u := by
            by_contra hne
            have hbit : ∀ w : Box (2 * r), boxDist w u ≤ D →
                (stateToBlocks r col).symm (combineBlocks Past xp xf₁) w =
                (stateToBlocks r col).symm (combineBlocks Past xp xf₂) w := by
              intro w hw
              dsimp only [stateToBlocks]
              have htri := boxDist_triangle w u x
              have hbm : blockOf w ∈ Past :=
                Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  by have : i * step_d ≤ j * step_d := Nat.mul_le_mul_right step_d hi2; omega⟩, rfl⟩
              simp [combineBlocks, hbm]
            obtain ⟨S, hS, dirs, _, hwalk⟩ :=
              disagree_init_implies_chrono_fwd ext hKT ω D K_T le_rfl _ _ u hbit hne
            exact hnoD u ⟨S, hS, dirs, hwalk⟩
          simp [snapColor, hbox]
        have hblock_eq : ∀ u : Box (2 * r), boxDist u x ≤ i * step_d →
            combineBlocks Past xp xf₁ (blockOf u) = combineBlocks Past xp xf₂ (blockOf u) := by
          intro u hu
          have hbm : blockOf u ∈ Past :=
            Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by have : i * step_d ≤ j * step_d := Nat.mul_le_mul_right step_d hi2; omega⟩, rfl⟩
          simp [combineBlocks, hbm]
        have hreach_iff : ∀ u,
            snapReach ext col ω K_T x (i * step_d) (combineBlocks Past xp xf₁) u ↔
            snapReach ext col ω K_T x (i * step_d) (combineBlocks Past xp xf₂) u := by
          intro u; unfold snapReach
          constructor
          · rintro ⟨P, hPne, h1', h2', h3', h4'⟩
            exact ⟨P, hPne, h1', h2', fun w hw => ⟨(h3' w hw).1,
              by rw [← hsnap_eq w (h3' w hw).1]; exact (h3' w hw).2⟩, h4'⟩
          · rintro ⟨P, hPne, h1', h2', h3', h4'⟩
            exact ⟨P, hPne, h1', h2', fun w hw => ⟨(h3' w hw).1,
              by rw [hsnap_eq w (h3' w hw).1]; exact (h3' w hw).2⟩, h4'⟩
        obtain ⟨⟨u, hu_r, hu_d⟩, hnohit⟩ := h1 i hi1 hi2
        refine ⟨⟨u, (hreach_iff u).mp hu_r, hu_d⟩, fun ⟨w, hw_r, hw_z⟩ => hnohit ?_⟩
        have hw_dist : boxDist w x ≤ i * step_d := by
          obtain ⟨P, hPne, _, hPlast, hPcond, _⟩ := hw_r
          exact (hPcond w (hPlast ▸ List.getLast_mem hPne)).1
        exact ⟨w, (hreach_iff w).mpr hw_r, by rw [hblock_eq w hw_dist]; exact hw_z⟩
      let PastGood : Finset (BlockSearch.Input {b // b ∈ Past}) :=
        Finset.univ.filter (fun xp =>
          ∀ xf : BlockSearch.Input Fresh,
            ∀ i, 1 ≤ i → i ≤ j → stageBad ext col ω K_T x (i * step_d) (combineBlocks Past xp xf))
      have hBad_j_card : ((stageBadSet ext col ω K_T x step_d j).card : ℝ) =
          (PastGood.card : ℝ) * (Fintype.card (BlockSearch.Input Fresh) : ℝ) := by
        have hbij : (stageBadSet ext col ω K_T x step_d j).card =
            (PastGood ×ˢ (Finset.univ : Finset (BlockSearch.Input Fresh))).card := by
          refine Finset.card_bij (fun X _ => eSplit X) ?_ (fun _ _ _ _ h => eSplit.injective h) ?_
          · intro X hX
            have hX' := (Finset.mem_filter.mp hX).2
            refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun xf => ?_⟩,
              Finset.mem_univ _⟩
            have hXeq : combineBlocks Past (eSplit X).1 (eSplit X).2 = X := eSplit.left_inv X
            exact hBad_j_past (eSplit X).1 (eSplit X).2 xf (by rwa [hXeq])
          · rintro ⟨xp, xf⟩ hmem
            have hxp := (Finset.mem_filter.mp (Finset.mem_product.mp hmem).1).2
            exact ⟨combineBlocks Past xp xf, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxp xf⟩,
              eSplit.right_inv (xp, xf)⟩
        rw [hbij, Finset.card_product, Finset.card_univ]; push_cast; rfl
      let A_of (xp : BlockSearch.Input {b // b ∈ Past}) : Finset (BlockSearch.Input Fresh) :=
        Finset.univ.filter (fun xf => stageBad ext col ω K_T x ((j + 1) * step_d) (combineBlocks Past xp xf))
      have hBad_succ_le : ((stageBadSet ext col ω K_T x step_d (j + 1)).card : ℝ) ≤
          ∑ xp ∈ PastGood, ((A_of xp).card : ℝ) := by
        have hnat : (stageBadSet ext col ω K_T x step_d (j + 1)).card ≤ (PastGood.sigma A_of).card := by
          refine Finset.card_le_card_of_injOn (fun X => ⟨(eSplit X).1, (eSplit X).2⟩) ?_ ?_
          · intro X hX
            have hX' := (Finset.mem_filter.mp hX).2
            have hXeq : combineBlocks Past (eSplit X).1 (eSplit X).2 = X := eSplit.left_inv X
            refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun xf =>
              hBad_j_past (eSplit X).1 (eSplit X).2 xf (by rw [hXeq]; exact fun i h1 h2 => hX' i h1 (by omega))⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hXeq]; exact hX' (j + 1) (by omega) le_rfl⟩⟩
          · intro X₁ _ X₂ _ heq
            have h1 : (eSplit X₁).1 = (eSplit X₂).1 := congrArg Sigma.fst heq
            have h2 : (eSplit X₁).2 = (eSplit X₂).2 := by
              simpa using eq_of_heq (Sigma.mk.inj_iff.mp heq).2
            exact eSplit.injective (Prod.ext h1 h2)
        rw [Finset.card_sigma] at hnat
        exact_mod_cast hnat
      have hA_bound : ∀ xp : BlockSearch.Input {b // b ∈ Past},
          ((A_of xp).card : ℝ) ≤ Real.sqrt ρ * (Fintype.card (BlockSearch.Input Fresh) : ℝ) := by
        intro xp
        have hsb := single_stage_bound ext col hKT ω hnoD x
          (d_lo := j * step_d) (d_hi := (j + 1) * step_d) (k := k)
          (by rw [Nat.succ_mul]; omega) xp
        have hM_nat : (4 * (D + 3) * (2 * ((j + 1) * step_d) + 1) + 4 * k) * (2 * D + 1) ^ 2 + 1 ≤
            M_max := by
          dsimp only [M_max]
          have h1 : (j + 1) * step_d ≤ B * step_d := Nat.mul_le_mul_right step_d hjB
          have h2 : 2 * ((j + 1) * step_d) + 1 ≤ 2 * (B * step_d) + 1 := by omega
          have h3 : 4 * (D + 3) * (2 * ((j + 1) * step_d) + 1) + 4 * k ≤
              4 * (D + 3) * (2 * (B * step_d) + 1) + 4 * k :=
            Nat.add_le_add_right (Nat.mul_le_mul_left _ h2) _
          exact Nat.add_le_add_right (Nat.mul_le_mul_right _ h3) 1
        have hM_le : (((4 * (D + 3) * (2 * ((j + 1) * step_d) + 1) + 4 * k) * (2 * D + 1) ^ 2 + 1 : ℕ) : ℝ) ≤
            (M_max : ℝ) := by exact_mod_cast hM_nat
        have hdenom_pos : (0 : ℝ) < (2 * ((k / 4 : ℕ) : ℝ)) ^ 2 := by
          have : (0 : ℝ) < ((k / 4 : ℕ) : ℝ) := Nat.cast_pos.mpr hk4
          positivity
        have hsq : ((A_of xp).card : ℝ) ^ 2 ≤ ρ * (Fintype.card (BlockSearch.Input Fresh) : ℝ) ^ 2 := by
          have h1 : (2 * ((k / 4 : ℕ) : ℝ)) ^ 2 * ((A_of xp).card : ℝ) ^ 2 ≤
              15 * (M_max : ℝ) * (Fintype.card (BlockSearch.Input Fresh) : ℝ) ^ 2 := by
            calc
              (2 * ((k / 4 : ℕ) : ℝ)) ^ 2 * ((A_of xp).card : ℝ) ^ 2
                  = (2 * ((k / 4 : ℕ) : ℝ) * ((A_of xp).card : ℝ)) ^ 2 := by ring
              _ ≤ 15 * (((4 * (D + 3) * (2 * ((j + 1) * step_d) + 1) + 4 * k) * (2 * D + 1) ^ 2 + 1 : ℕ) : ℝ) *
                    (Fintype.card (BlockSearch.Input Fresh) : ℝ) ^ 2 := hsb
              _ ≤ 15 * (M_max : ℝ) * (Fintype.card (BlockSearch.Input Fresh) : ℝ) ^ 2 := by
                    apply mul_le_mul_of_nonneg_right _ (by positivity)
                    exact mul_le_mul_of_nonneg_left hM_le (by norm_num)
          rw [show ρ * (Fintype.card (BlockSearch.Input Fresh) : ℝ) ^ 2 =
              (15 * (M_max : ℝ) * (Fintype.card (BlockSearch.Input Fresh) : ℝ) ^ 2) /
              (2 * ((k / 4 : ℕ) : ℝ)) ^ 2 by dsimp only [ρ]; ring]
          exact (le_div_iff₀' hdenom_pos).mpr h1
        have hsq2 : ((A_of xp).card : ℝ) ^ 2 ≤
            (Real.sqrt ρ * (Fintype.card (BlockSearch.Input Fresh) : ℝ)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hρ_nonneg]; exact hsq
        exact le_of_sq_le_sq hsq2 (by positivity)
      have hstep_le : ((stageBadSet ext col ω K_T x step_d (j + 1)).card : ℝ) ≤
          Real.sqrt ρ * ((stageBadSet ext col ω K_T x step_d j).card : ℝ) := by
        calc
          _ ≤ ∑ xp ∈ PastGood, ((A_of xp).card : ℝ) := hBad_succ_le
          _ ≤ ∑ _xp ∈ PastGood, (Real.sqrt ρ * (Fintype.card (BlockSearch.Input Fresh) : ℝ)) :=
                Finset.sum_le_sum (fun xp _ => hA_bound xp)
          _ = (PastGood.card : ℝ) * (Real.sqrt ρ * (Fintype.card (BlockSearch.Input Fresh) : ℝ)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ = Real.sqrt ρ * ((PastGood.card : ℝ) * (Fintype.card (BlockSearch.Input Fresh) : ℝ)) := by ring
          _ = Real.sqrt ρ * ((stageBadSet ext col ω K_T x step_d j).card : ℝ) := by rw [← hBad_j_card]
      have hdiv_le : ((stageBadSet ext col ω K_T x step_d (j + 1)).card : ℝ) /
            (Fintype.card (BlockSearch.Input (BlockIdx r)) : ℝ) ≤
          Real.sqrt ρ * (((stageBadSet ext col ω K_T x step_d j).card : ℝ) /
            (Fintype.card (BlockSearch.Input (BlockIdx r)) : ℝ)) := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right hstep_le hcard_pos.le
      have hih := ih (by omega)
      calc
        (((stageBadSet ext col ω K_T x step_d (j + 1)).card : ℝ) /
            (Fintype.card (BlockSearch.Input (BlockIdx r)) : ℝ)) ^ 2
            ≤ (Real.sqrt ρ * (((stageBadSet ext col ω K_T x step_d j).card : ℝ) /
                (Fintype.card (BlockSearch.Input (BlockIdx r)) : ℝ))) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hdiv_le 2
        _ = ρ * (((stageBadSet ext col ω K_T x step_d j).card : ℝ) /
              (Fintype.card (BlockSearch.Input (BlockIdx r)) : ℝ)) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt hρ_nonneg]
        _ ≤ ρ * ρ ^ j := mul_le_mul_of_nonneg_left hih hρ_nonneg
        _ = ρ ^ (j + 1) := by rw [pow_succ']
  exact hind B le_rfl

/-- Elementary generalized factorial bound: for `M ≥ 0`, `α > 0`, `D : ℕ`,
`M^D / D! ≤ α^(-D) * exp (α * M)`. -/
lemma pow_div_factorial_le_exp_scale {M α : ℝ} (hM : 0 ≤ M) (hα : 0 < α) (D : ℕ) :
    M ^ D / (Nat.factorial D : ℝ) ≤ (α⁻¹) ^ D * Real.exp (α * M) := by
  have h1 : (α * M) ^ D / (Nat.factorial D : ℝ) ≤ Real.exp (α * M) := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ α * M) (D + 1)
    exact (Finset.single_le_sum (f := fun i => (α * M) ^ i / (Nat.factorial i : ℝ))
      (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self D))).trans hsum
  have hpow : M ^ D = (α⁻¹) ^ D * (α * M) ^ D := by
    rw [← mul_pow, ← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul]
  rw [hpow, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

/-- `(1 - p)^K ≤ exp (-(K * p))` for `0 ≤ p ≤ 1`. -/
lemma one_sub_pow_le_exp' {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (K : ℕ) :
    (1 - p) ^ K ≤ Real.exp (-((K : ℝ) * p)) := by
  have h1 : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
  have h2 := pow_le_pow_left₀ (by linarith) h1 K
  rw [← Real.exp_nat_mul] at h2
  simpa [mul_neg] using h2

private def clkC1 {r K₀ : ℕ} (ω : Fin K₀ → Box (2 * r) → Bool) : Prop :=
  ¬ NoCollision ω

private def clkC2 {r K₀ : ℕ} (K_T : ℕ) (ω : Fin K₀ → Box (2 * r) → Bool) : Prop :=
  ∃ u : Box (2 * r), ∀ t : Fin K₀, t.val < K_T → ω t u = false

private def clkC3 {r K₀ : ℕ} (K_T K_H K_Δ : ℕ) (ω : Fin K₀ → Box (2 * r) → Bool) : Prop :=
  (∃ u : Box (2 * r), ∀ t : Fin K₀, K_H ≤ t.val → ω t u = false) ∨
  (∃ u : Box (2 * r), ∃ j : Fin ((K_H - K_T) / K_Δ + 1),
    ∀ t : Fin K₀, K_T + j.val * K_Δ ≤ t.val → t.val < K_T + (j.val + 1) * K_Δ → ω t u = false)

private def clkC4 {r K₀ : ℕ} (K_T D : ℕ) (hKT : K_T ≤ K₀) (ω : Fin K₀ → Box (2 * r) → Bool) : Prop :=
  ∃ u : Box (2 * r), HasChronoFwd (boxGraph (2 * r)) K_T D
    (fun t w => ω ⟨t.rev.val, by omega⟩ w) u

private def clkC5 {r K₀ : ℕ} (K_H : ℕ) (hKH : K_H ≤ K₀) (ω : Fin K₀ → Box (2 * r) → Bool) : Prop :=
  ∃ u : Box (2 * r), inCenter r u ∧ HasChronoFwd (boxGraph (2 * r)) K_H (r / 2)
    (fun t w => ω ⟨t.rev.val, by omega⟩ w) u

private def badClk {r K₀ : ℕ} (K_T K_H K_Δ D : ℕ) (hKT : K_T ≤ K₀) (hKH : K_H ≤ K₀)
    (ω : Fin K₀ → Box (2 * r) → Bool) : Prop :=
  clkC1 ω ∨ clkC2 K_T ω ∨ clkC3 K_T K_H K_Δ ω ∨ clkC4 K_T D hKT ω ∨ clkC5 K_H hKH ω

open scoped Classical in
private lemma exists_H_det_good {q m r L step_d D K₀ K_T K_H : ℕ} {H_real p : ℝ}
    (hm_eq : m = 40 * q) (hr_eq : r = 2 * m ^ 12) (hL_eq : L = m ^ 5)
    (hstep_eq : step_d = L / 40) (hHr_eq : H_real = (r : ℝ) / 100)
    (hm_ge : 4000 ≤ m) (hr_even : Even r) (hp0 : 0 < p)
    (hKTp_le : (K_T : ℝ) * p ≤ (m : ℝ)) (hKHp_ge : H_real - 1 ≤ (K_H : ℝ) * p)
    (hKT_le_KH : K_T ≤ K_H) (hKH_le_K₀ : K_H ≤ K₀) (hKΔ_pos : 0 < K_T)
    (s : Box (2 * r) → Bool) (ω : Fin K₀ → Box (2 * r) → Bool)
    (hgood_clk : ¬ badClk K_T K_H K_T D (hKT_le_KH.trans hKH_le_K₀) hKH_le_K₀ ω)
    (hnot_good : ¬ isGoodBox r K₀ s ω) :
    ∃ (ext col : Bool) (x : Box (2 * r)),
      ∀ i : ℕ, 1 ≤ i → i ≤ 40 →
        stageBad ext col ω K_T x (i * step_d) (stateToBlocks r col s) := by
    let K_Δ : ℕ := K_T
    let nGrid : ℕ := (K_H - K_T) / K_Δ + 1
    have hnc : NoCollision ω := by
      by_contra h; exact hgood_clk (Or.inl h)
    have hallT : ∀ u : Box (2 * r), ∃ (t₀ : ℕ) (_ht₀ : t₀ < K_T), ω ⟨t₀, by omega⟩ u = true := by
      intro u
      by_contra h; push Not at h
      exact hgood_clk (Or.inr (Or.inl ⟨u, fun t ht => Bool.eq_false_iff.mpr (h t.val ht)⟩))
    have hallH : ∀ u : Box (2 * r), ∃ t : ℕ, K_H ≤ t ∧ ∃ ht : t < K₀, ω ⟨t, ht⟩ u = true := by
      intro u
      by_contra h; push Not at h
      exact hgood_clk (Or.inr (Or.inr (Or.inl (Or.inl ⟨u, fun t ht => Bool.eq_false_iff.mpr (h t.val ht t.isLt)⟩))))
    have hgrid : ∀ u : Box (2 * r), ∀ t1 t2 : ℕ, K_T ≤ t1 → t1 + 2 * K_Δ ≤ t2 → (ht2 : t2 ≤ K_H) →
        ∃ t : ℕ, t1 ≤ t ∧ ∃ ht : t < t2, ω ⟨t, by omega⟩ u = true := by
      intro u t1 t2 h1 h2 h3
      -- Pick grid index `j = (t1 - K_T) / K_Δ + 1`: then `[K_T + j * K_Δ, K_T + (j+1) * K_Δ) ⊆ [t1, t2)`!
      let j := (t1 - K_T) / K_Δ + 1
      have hj_lt : j < nGrid := by
        dsimp only [j, nGrid, K_Δ]
        have hlt1 : (t1 - K_T) + K_T < K_H - K_T + K_T := by omega
        have hdiv : (t1 - K_T) / K_T < (K_H - K_T) / K_T := by
          have : t1 - K_T + K_T ≤ K_H - K_T := by omega
          have hq := Nat.div_le_div_right (c := K_T) this
          rw [Nat.add_div_right _ hKΔ_pos] at hq; omega
        omega
      have hlo : t1 ≤ K_T + j * K_Δ := by
        dsimp only [j, K_Δ]
        have hdm := Nat.div_add_mod (t1 - K_T) K_T
        rw [Nat.mul_comm] at hdm
        have hmod := Nat.mod_lt (t1 - K_T) hKΔ_pos
        rw [Nat.add_mul, one_mul]; omega
      have hhi : K_T + (j + 1) * K_Δ ≤ t2 := by
        dsimp only [j, K_Δ]
        have hdm := Nat.div_add_mod (t1 - K_T) K_T
        rw [Nat.mul_comm] at hdm
        rw [Nat.add_mul, Nat.add_mul, one_mul]; omega
      by_contra hno; push Not at hno
      apply hgood_clk; right; right; left; right
      refine ⟨u, ⟨j, hj_lt⟩, fun t ht1 ht2 => ?_⟩
      dsimp only [K_Δ] at ht1 ht2 hlo hhi
      exact Bool.eq_false_iff.mpr (hno t.val (by omega) (by omega))
    -- Center agrees at `K_H` because `¬ clkC5 ω`!
    have hcenter_KH : ∀ u : Box (2 * r), inCenter r u →
        boxTraj false s ω K_H u = boxTraj true s ω K_H u := by
      intro u hu
      by_contra hne
      have hx1 : r / 2 ≤ u.1.val := hu.1
      have hx2 : u.1.val + r / 2 < 2 * r := by obtain ⟨k', hk'⟩ := hr_even; have := hu.2.1; omega
      have hy1 : r / 2 ≤ u.2.val := hu.2.2.1
      have hy2 : u.2.val + r / 2 < 2 * r := by obtain ⟨k', hk'⟩ := hr_even; have := hu.2.2.2; omega
      obtain ⟨S, hS, dirs, _, hwalk⟩ :=
        center_ext_disagree_implies_chrono_fwd hKH_le_K₀ s ω (r / 2) K_H le_rfl u hx1 hx2 hy1 hy2 hne
      exact hgood_clk (Or.inr (Or.inr (Or.inr (Or.inr ⟨u, hu, S, hS, dirs, hwalk⟩))))
    -- Therefore some `ext ∈ Bool` MUST have a late flip at some `t₀ ∈ [K_H, K₀)`!
    have hex_late : ∃ (ext : Bool) (t₀ : ℕ) (v₀ : Box (2 * r)),
        K_H ≤ t₀ ∧ t₀ < K₀ ∧ boxTraj ext s ω (t₀ + 1) v₀ ≠ boxTraj ext s ω t₀ v₀ := by
      by_contra hno
      push Not at hno
      apply hnot_good
      have hf0 := frozen_of_no_late_flips false s ω hKH_le_K₀ hallH (fun t ht1 ht2 u => hno false t u ht1 ht2)
      have hf1 := frozen_of_no_late_flips true s ω hKH_le_K₀ hallH (fun t ht1 ht2 u => hno true t u ht1 ht2)
      have hconst : ∀ ext, boxTraj ext s ω K₀ = boxTraj ext s ω K_H := by
        intro ext
        have hstep : ∀ t, K_H ≤ t → t ≤ K₀ → boxTraj ext s ω t = boxTraj ext s ω K_H := by
          intro t ht1 ht2
          induction t, ht1 using Nat.le_induction with
          | base => rfl
          | succ t ht ih => funext u; rw [hno ext t u ht (by omega), ih (by omega)]
        exact hstep K₀ hKH_le_K₀ le_rfl
      have htr : ∀ ext, execFin (boxGraph (2 * r)) ext s ω = boxTraj ext s ω K₀ := fun ext => by
        unfold boxTraj execFin; rw [List.take_of_length_le (by simp)]
      refine ⟨by rw [htr false]; exact hf0, by rw [htr true]; exact hf1, fun u hu => ?_⟩
      rw [htr false, htr true, hconst false, hconst true]
      exact hcenter_KH u hu
    obtain ⟨ext, t₀, v₀, ht₀1, ht₀2, hflip₀⟩ := hex_late
    -- Verify `(2 * L + 1)^2 * (2 * K_Δ) ≤ K_H - K_T`!
    have hbig : (2 * L + 1) ^ 2 * (2 * K_Δ) ≤ K_H - K_T := by
      have hL_le : (2 * (L : ℝ) + 1) ^ 2 * (2 * (K_Δ : ℝ) * p) ≤ ((K_H : ℝ) - (K_T : ℝ)) * p := by
        have h1 : (2 * (L : ℝ) + 1) ^ 2 ≤ 5 * ((m : ℝ) ^ 10) := by
          rw [hL_eq]; push_cast
          have hm1 : (4000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
          have h5 : (4000 : ℝ) ≤ (m : ℝ) ^ 5 := le_trans hm1 (le_self_pow₀ (by linarith) (by norm_num))
          nlinarith
        have h2 : 2 * (K_Δ : ℝ) * p ≤ 2 * (m : ℝ) := by linarith [hKTp_le]
        have h3 : (2 * (L : ℝ) + 1) ^ 2 * (2 * (K_Δ : ℝ) * p) ≤ 10 * (m : ℝ) ^ 11 := by nlinarith
        have h4 : 10 * (m : ℝ) ^ 11 ≤ H_real - 1 - (m : ℝ) := by
          rw [hHr_eq, hr_eq]; push_cast
          have hm1 : (4000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
          have h11 : (m : ℝ) ≤ (m : ℝ) ^ 11 := le_self_pow₀ (by linarith) (by norm_num)
          have h12 : (m : ℝ) ^ 12 = (m : ℝ) * (m : ℝ) ^ 11 := by ring
          nlinarith
        linarith [hKHp_ge, hKTp_le]
      have hreal : (((2 * L + 1) ^ 2 * (2 * K_Δ) : ℕ) : ℝ) ≤ ((K_H - K_T : ℕ) : ℝ) := by
        rw [Nat.cast_sub hKT_le_KH]
        have hmul : (((2 * L + 1) ^ 2 * (2 * K_Δ) : ℕ) : ℝ) * p ≤ ((K_H : ℝ) - (K_T : ℝ)) * p := by
          have hcast : (((2 * L + 1) ^ 2 * (2 * K_Δ) : ℕ) : ℝ) * p =
              (2 * (L : ℝ) + 1) ^ 2 * (2 * (K_Δ : ℝ) * p) := by push_cast; ring
          rw [hcast]; exact hL_le
        exact le_of_mul_le_mul_right hmul hp0
      exact_mod_cast hreal
    obtain ⟨x, col, ⟨P_full, hPne, hPhd, hPlast_d, hPcond, hPch⟩, hno_anc⟩ :=
      late_flip_forces_unanchored_path ext s ω hnc hKT_le_KH hKH_le_K₀ hKΔ_pos
        (by rw [hL_eq]; positivity) hbig hallT hgrid ht₀1 ht₀2 hflip₀
    refine ⟨ext, col, x, fun i hi1 hi40 => ?_⟩
    have h40_eq : 40 * step_d = L := by
      rw [hstep_eq, hL_eq, hm_eq]
      have : 40 ∣ (40 * q) ^ 5 := dvd_pow (dvd_mul_right 40 q) (by norm_num)
      exact Nat.mul_div_cancel' this
    have hi_le_L : i * step_d ≤ L := by
      rw [← h40_eq]; exact Nat.mul_le_mul_right step_d hi40
    -- Take prefix of `P_full` hitting distance `i * step_d`, and show no anchor in `U(x, i * step_d)`!
    constructor
    · have hex_j : ∃ j : ℕ, ∃ hj : j < P_full.length, i * step_d ≤ boxDist (P_full[j]'hj) x := by
        refine ⟨P_full.length - 1, by have := List.length_pos_of_ne_nil hPne; omega, ?_⟩
        rw [← List.getLast_eq_getElem hPne, hPlast_d]; exact hi_le_L
      let j0 := Nat.find hex_j
      obtain ⟨hj0, hj0_ge⟩ := Nat.find_spec hex_j
      have hstep_pos : 0 < i * step_d := by
        have hsd : 0 < step_d := by
          rw [hstep_eq, hL_eq, hm_eq]; have : 40 ≤ (40 * q) ^ 5 := by
            have : 40 ≤ 40 * q := by omega
            exact le_trans this (le_self_pow₀ (by omega) (by norm_num))
          exact Nat.div_pos this (by norm_num)
        exact Nat.mul_pos (by omega) hsd
      have hj0_pos : 0 < j0 := by
        by_contra h0; have : j0 = 0 := by omega
        have h0eq : P_full[j0]'hj0 = x := by simp only [this]; rw [← List.head_eq_getElem_zero hPne, hPhd]
        rw [h0eq, boxDist_self] at hj0_ge; omega
      have hj0_eq : boxDist (P_full[j0]'hj0) x = i * step_d := by
        have hj0_ge' : i * step_d ≤ boxDist (P_full[j0]'hj0) x := hj0_ge
        have hprev_lt : boxDist (P_full[j0 - 1]'(by omega)) x < i * step_d := by
          by_contra hge; push Not at hge
          exact Nat.find_min hex_j (show j0 - 1 < j0 by omega) ⟨by omega, hge⟩
        obtain ⟨dir, hdir⟩ := hPch (j0 - 1) (by omega)
        have hstep1 : boxDist (P_full[j0]'hj0) (P_full[j0 - 1]'(by omega)) = 1 := by
          rw [boxDist_symm]; convert boxDist_nbr hdir using 2; congr 1; omega
        have htri := boxDist_triangle (P_full[j0]'hj0) (P_full[j0 - 1]'(by omega)) x
        omega
      let Q := P_full.take (j0 + 1)
      have hQlen : Q.length = j0 + 1 := by simp [Q]; omega
      have hQne : Q ≠ [] := by intro h; rw [h] at hQlen; simp at hQlen
      refine ⟨P_full[j0]'hj0, ⟨Q, hQne, ?_, ?_, ?_, ?_⟩, hj0_eq⟩
      · rw [List.head_eq_getElem_zero hQne, List.getElem_take, ← List.head_eq_getElem_zero hPne, hPhd]
      · rw [List.getLast_eq_getElem hQne]
        have : Q[Q.length - 1]'(by omega) = P_full[j0]'hj0 := by rw [List.getElem_take]; congr 1; omega
        exact this
      · intro w hw
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
        rw [List.getElem_take]
        refine ⟨?_, ?_⟩
        · by_cases hjeq : j = j0
          · subst hjeq; exact hj0_eq.le
          · by_contra hgt; push Not at hgt
            exact Nat.find_min hex_j (show j < j0 by omega) ⟨by omega, hgt.le⟩
        · simp only [snapColor, decide_eq_true_eq, Equiv.symm_apply_apply]
          exact (hPcond _ (List.getElem_mem _)).2
      · intro j hj
        rw [List.getElem_take, List.getElem_take]
        exact hPch j (by omega)
    · rintro ⟨u, ⟨Q, hQne, hQhd, hQlast, hQcond, hQch⟩, hanc_z⟩
      have hu_in : u ∈ Q := hQlast ▸ List.getLast_mem hQne
      have hQcond' : ∀ w ∈ Q, boxDist w x ≤ L ∧ boxTraj ext s ω K_T w = col := by
        intro w hw
        refine ⟨(hQcond w hw).1.trans hi_le_L, ?_⟩
        simpa [snapColor, Equiv.symm_apply_apply] using (hQcond w hw).2
      have hanc_s : isAnchor s col u := by
        have h1 := (isAnchor_iff_block_zero col (stateToBlocks r col s) u).mpr hanc_z
        rwa [Equiv.symm_apply_apply] at h1
      exact hno_anc Q hQne hQhd hQcond' hQch u hu_in hanc_s

open scoped Classical in
private lemma exists_H_inner {q m r L step_d k D K₀ K_T K_H : ℕ}
    (hm_eq : m = 40 * q) (hr_eq : r = 2 * m ^ 12) (hL_eq : L = m ^ 5)
    (hstep_eq : step_d = L / 40) (hk_eq : k = step_d / 4) (hD_eq : D = 40 * m)
    (hm_ge : 4000 ≤ m) (hKT_le_KH : K_T ≤ K_H) (hKH_le_K₀ : K_H ≤ K₀)
    (hq_poly : (16 * (2 * (m : ℝ) ^ 12) ^ 2) ^ 2 * (10 ^ 14 / (m : ℝ) ^ 2) ^ 40 < (1 / 100 : ℝ) ^ 2)
    (ω : Fin K₀ → Box (2 * r) → Bool)
    (hgood_clk : ¬ badClk K_T K_H K_T D (hKT_le_KH.trans hKH_le_K₀) hKH_le_K₀ ω)
    (hdet_good : ∀ (s : Box (2 * r) → Bool) (ω : Fin K₀ → Box (2 * r) → Bool),
      ¬ badClk K_T K_H K_T D (hKT_le_KH.trans hKH_le_K₀) hKH_le_K₀ ω → ¬ isGoodBox r K₀ s ω →
      ∃ (ext col : Bool) (x : Box (2 * r)),
        ∀ i : ℕ, 1 ≤ i → i ≤ 40 →
          stageBad ext col ω K_T x (i * step_d) (stateToBlocks r col s)) :
    (Fintype.card (Box (2 * r) → Bool) : ℝ)⁻¹ *
      (∑ s : Box (2 * r) → Bool, if ¬ isGoodBox r K₀ s ω then (1 : ℝ) else 0) ≤ 1 / 100 := by
    have hnoD : ∀ u : Box (2 * r), ¬ HasChronoFwd (boxGraph (2 * r)) K_T D
        (fun t w => ω ⟨t.rev.val, by omega⟩ w) u :=
      fun u hu => hgood_clk (Or.inr (Or.inr (Or.inr (Or.inl ⟨u, hu⟩))))
    -- Union bound over `(ext, col, x) : Bool × Bool × Box (2*r)`!
    have hunion : (∑ s : Box (2 * r) → Bool, if ¬ isGoodBox r K₀ s ω then (1 : ℝ) else 0) ≤
        ∑ ext : Bool, ∑ col : Bool, ∑ x : Box (2 * r),
          ∑ s : Box (2 * r) → Bool,
            if ∀ i, 1 ≤ i → i ≤ 40 → stageBad ext col ω K_T x (i * step_d) (stateToBlocks r col s)
            then (1 : ℝ) else 0 := by
      have hswap : ∀ s : Box (2 * r) → Bool,
          (if ¬ isGoodBox r K₀ s ω then (1 : ℝ) else 0) ≤
          ∑ ext : Bool, ∑ col : Bool, ∑ x : Box (2 * r),
            if ∀ i, 1 ≤ i → i ≤ 40 → stageBad ext col ω K_T x (i * step_d) (stateToBlocks r col s)
            then (1 : ℝ) else 0 := by
        intro s
        by_cases hng : ¬ isGoodBox r K₀ s ω
        · rw [if_pos hng]
          obtain ⟨ext, col, x, hst⟩ := hdet_good s ω hgood_clk hng
          let ind (e c : Bool) (y : Box (2 * r)) : ℝ :=
            if ∀ i, 1 ≤ i → i ≤ 40 → stageBad e c ω K_T y (i * step_d) (stateToBlocks r c s) then 1 else 0
          have hind_nn : ∀ e c y, 0 ≤ ind e c y := fun e c y => by dsimp only [ind]; split_ifs <;> norm_num
          have h1 : (1 : ℝ) ≤ ∑ x' : Box (2 * r), ind ext col x' := by
            calc (1 : ℝ) = ind ext col x := by dsimp only [ind]; rw [if_pos hst]
              _ ≤ _ := Finset.single_le_sum (f := fun x' => ind ext col x') (fun y _ => hind_nn ext col y) (Finset.mem_univ x)
          have h2 : (1 : ℝ) ≤ ∑ col' : Bool, ∑ x' : Box (2 * r), ind ext col' x' :=
            h1.trans (Finset.single_le_sum (f := fun col' => ∑ x' : Box (2 * r), ind ext col' x')
              (fun c _ => Finset.sum_nonneg (fun y _ => hind_nn ext c y)) (Finset.mem_univ col))
          exact h2.trans (Finset.single_le_sum
            (f := fun ext' => ∑ col' : Bool, ∑ x' : Box (2 * r), ind ext' col' x')
            (fun e _ => Finset.sum_nonneg (fun c _ => Finset.sum_nonneg (fun y _ => hind_nn e c y)))
            (Finset.mem_univ ext))
        · rw [if_neg hng]
          exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
            Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)))
      calc
        _ ≤ ∑ s : Box (2 * r) → Bool, ∑ ext : Bool, ∑ col : Bool, ∑ x : Box (2 * r),
              if ∀ i, 1 ≤ i → i ≤ 40 → stageBad ext col ω K_T x (i * step_d) (stateToBlocks r col s)
              then (1 : ℝ) else 0 := Finset.sum_le_sum (fun s _ => hswap s)
        _ = _ := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro ext _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro col _
          exact Finset.sum_comm
    -- For each `(ext, col, x)`, `multi_stage_bound` bounds the fraction by `sqrt ((10^14 / m^2)^40)`!
    have hgap : D + 2 + k ≤ step_d := by
      have hm1 : 4000 ≤ m := hm_ge
      have h40 : 40 * step_d = m ^ 5 := by
        rw [hstep_eq, hL_eq, hm_eq]; exact Nat.mul_div_cancel' (dvd_pow (dvd_mul_right 40 q) (by norm_num))
      have hk_le : 4 * k ≤ step_d := by rw [hk_eq]; exact Nat.mul_div_le step_d 4
      have hm5 : 4000 * m ≤ m ^ 5 := by
        have h4 : 4000 ≤ m ^ 4 := le_trans hm1 (le_self_pow₀ (by omega) (by norm_num))
        calc 4000 * m ≤ m ^ 4 * m := Nat.mul_le_mul_right m h4
          _ = m ^ 5 := by ring
      rw [hD_eq]; omega
    have hk4 : 0 < k / 4 := by
      have h40 : 40 * step_d = m ^ 5 := by
        rw [hstep_eq, hL_eq, hm_eq]; exact Nat.mul_div_cancel' (dvd_pow (dvd_mul_right 40 q) (by norm_num))
      have h160 : 640 ≤ m ^ 5 := by
        have : 4000 ≤ m ^ 5 := le_trans hm_ge (le_self_pow₀ (by omega) (by norm_num)); omega
      rw [hk_eq]; omega
    let perBound : ℝ := Real.sqrt (((10 ^ 14 : ℝ) / ((m : ℝ) ^ 2)) ^ 40)
    have hsingle : ∀ (ext col : Bool) (x : Box (2 * r)),
        (Fintype.card (Box (2 * r) → Bool) : ℝ)⁻¹ *
          (∑ s : Box (2 * r) → Bool,
            if ∀ i, 1 ≤ i → i ≤ 40 → stageBad ext col ω K_T x (i * step_d) (stateToBlocks r col s)
            then (1 : ℝ) else 0) ≤ perBound := by
      intro ext col x
      have hcard_eq : Fintype.card (Box (2 * r) → Bool) = Fintype.card (BlockSearch.Input (BlockIdx r)) :=
        Fintype.card_congr (stateToBlocks r col)
      have hsum_eq : (∑ s : Box (2 * r) → Bool,
            if ∀ i, 1 ≤ i → i ≤ 40 → stageBad ext col ω K_T x (i * step_d) (stateToBlocks r col s)
            then (1 : ℝ) else 0) =
          ((stageBadSet ext col ω K_T x step_d 40).card : ℝ) := by
        rw [← Equiv.sum_comp (stateToBlocks r col).symm]
        simp_rw [Equiv.apply_symm_apply]
        unfold stageBadSet
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
        apply Finset.sum_congr rfl; intro X _; split_ifs <;> simp
      rw [hcard_eq, hsum_eq, ← div_eq_inv_mul]
      have hms := multi_stage_bound ext col (hKT_le_KH.trans hKH_le_K₀) ω hnoD x step_d k hgap hk4 40
      -- Show `15 * M / (2 * (k / 4))^2 ≤ 10^14 / m^2`!
      have hratio_le :
          (15 * (((4 * (D + 3) * (2 * (40 * step_d) + 1) + 4 * k) * (2 * D + 1) ^ 2 + 1 : ℕ) : ℝ)) /
            ((2 * ((k / 4 : ℕ) : ℝ)) ^ 2) ≤ (10 ^ 14 : ℝ) / ((m : ℝ) ^ 2) := by
        have h40 : 40 * step_d = m ^ 5 := by
          rw [hstep_eq, hL_eq, hm_eq]; exact Nat.mul_div_cancel' (dvd_pow (dvd_mul_right 40 q) (by norm_num))
        have h640 : 640 * (k / 4) = m ^ 5 := by
          rw [hk_eq, hstep_eq, hL_eq, hm_eq]
          have hd : 640 ∣ (40 * q) ^ 5 := by
            have h1 : (40 * q) ^ 5 = 40 ^ 5 * q ^ 5 := mul_pow 40 q 5
            rw [h1]; exact dvd_mul_of_dvd_left (by norm_num) _
          have hdiv : (40 * q) ^ 5 / 40 / 4 / 4 = (40 * q) ^ 5 / 640 := by
            rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
          rw [hdiv]; exact Nat.mul_div_cancel' hd
        have hm1 : (4000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
        have hM_le : (((4 * (D + 3) * (2 * (40 * step_d) + 1) + 4 * k) * (2 * D + 1) ^ 2 + 1 : ℕ) : ℝ) ≤
            (10 ^ 7 : ℝ) * (m : ℝ) ^ 8 := by
          have hk_le : 4 * k ≤ m ^ 5 := by
            have := Nat.mul_div_le step_d 4; rw [hk_eq]; omega
          have hnat : (4 * (D + 3) * (2 * (40 * step_d) + 1) + 4 * k) * (2 * D + 1) ^ 2 + 1 ≤
              10 ^ 7 * m ^ 8 := by
            rw [h40, hD_eq]
            have hm5 : 1 ≤ m ^ 5 := Nat.one_le_pow 5 m (by omega)
            have h1 : 4 * (40 * m + 3) ≤ 161 * m := by omega
            have h2 : 2 * m ^ 5 + 1 ≤ 3 * m ^ 5 := by omega
            have h3 : 4 * (40 * m + 3) * (2 * m ^ 5 + 1) + 4 * k ≤ 484 * m ^ 6 := by
              have hmul := Nat.mul_le_mul h1 h2
              have : m ^ 5 ≤ m ^ 6 := by
                rw [show m ^ 6 = m * m ^ 5 by ring]; exact Nat.le_mul_of_pos_left _ (by omega)
              have : 161 * m * (3 * m ^ 5) = 483 * m ^ 6 := by ring
              omega
            have h4 : (2 * (40 * m) + 1) ^ 2 ≤ 6561 * m ^ 2 := by
              have h81 : 2 * (40 * m) + 1 ≤ 81 * m := by omega
              calc (2 * (40 * m) + 1) ^ 2 ≤ (81 * m) ^ 2 := Nat.pow_le_pow_left h81 2
                _ = 6561 * m ^ 2 := by ring
            have h5 : (4 * (40 * m + 3) * (2 * m ^ 5 + 1) + 4 * k) * (2 * (40 * m) + 1) ^ 2 ≤
                (484 * m ^ 6) * (6561 * m ^ 2) := Nat.mul_le_mul h3 h4
            have h6 : (484 * m ^ 6) * (6561 * m ^ 2) = 3175524 * m ^ 8 := by ring
            have h7 : 1 ≤ m ^ 8 := Nat.one_le_pow 8 m (by omega)
            omega
          exact_mod_cast hnat
        have hk4_r : ((k / 4 : ℕ) : ℝ) = (m : ℝ) ^ 5 / 640 := by
          have : (640 : ℝ) * ((k / 4 : ℕ) : ℝ) = (m : ℝ) ^ 5 := by exact_mod_cast h640
          linarith
        rw [hk4_r]
        have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hstep : 15 * (((4 * (D + 3) * (2 * (40 * step_d) + 1) + 4 * k) * (2 * D + 1) ^ 2 + 1 : ℕ) : ℝ) *
            (m : ℝ) ^ 2 ≤ 15 * ((10 ^ 7 : ℝ) * (m : ℝ) ^ 8) * (m : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM_le (by norm_num)) (by positivity)
        have hring : (10 ^ 14 : ℝ) * (2 * ((m : ℝ) ^ 5 / 640)) ^ 2 =
            (10 ^ 14 / 102400 : ℝ) * (m : ℝ) ^ 10 := by ring
        rw [hring]
        have hring2 : 15 * ((10 ^ 7 : ℝ) * (m : ℝ) ^ 8) * (m : ℝ) ^ 2 = (15 * 10 ^ 7 : ℝ) * (m : ℝ) ^ 10 := by ring
        rw [hring2] at hstep
        have hnum : (15 * 10 ^ 7 : ℝ) ≤ (10 ^ 14 / 102400 : ℝ) := by norm_num
        exact hstep.trans (mul_le_mul_of_nonneg_right hnum (pow_nonneg hmpos.le 10))
      have hsq : ((stageBadSet ext col ω K_T x step_d 40).card : ℝ) /
          (Fintype.card (BlockSearch.Input (BlockIdx r)) : ℝ) ≤ perBound := by
        have hle2 : (((stageBadSet ext col ω K_T x step_d 40).card : ℝ) /
            (Fintype.card (BlockSearch.Input (BlockIdx r)) : ℝ)) ^ 2 ≤ perBound ^ 2 := by
          rw [Real.sq_sqrt (by positivity)]
          exact hms.trans (pow_le_pow_left₀ (by positivity) hratio_le 40)
        exact le_of_sq_le_sq hle2 (Real.sqrt_nonneg _)
      exact hsq
    calc
      (Fintype.card (Box (2 * r) → Bool) : ℝ)⁻¹ *
          (∑ s : Box (2 * r) → Bool, if ¬ isGoodBox r K₀ s ω then (1 : ℝ) else 0)
          ≤ (Fintype.card (Box (2 * r) → Bool) : ℝ)⁻¹ *
              (∑ ext : Bool, ∑ col : Bool, ∑ x : Box (2 * r),
                ∑ s : Box (2 * r) → Bool,
                  if ∀ i, 1 ≤ i → i ≤ 40 → stageBad ext col ω K_T x (i * step_d) (stateToBlocks r col s)
                  then (1 : ℝ) else 0) :=
            mul_le_mul_of_nonneg_left hunion (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = ∑ ext : Bool, ∑ col : Bool, ∑ x : Box (2 * r),
            (Fintype.card (Box (2 * r) → Bool) : ℝ)⁻¹ *
              (∑ s : Box (2 * r) → Bool,
                if ∀ i, 1 ≤ i → i ≤ 40 → stageBad ext col ω K_T x (i * step_d) (stateToBlocks r col s)
                then (1 : ℝ) else 0) := by
            simp_rw [Finset.mul_sum]
      _ ≤ ∑ _ext : Bool, ∑ _col : Bool, ∑ _x : Box (2 * r), perBound :=
            Finset.sum_le_sum (fun ext _ => Finset.sum_le_sum (fun col _ =>
              Finset.sum_le_sum (fun x _ => hsingle ext col x)))
      _ = (4 * (2 * (r : ℝ)) ^ 2) * perBound := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, Fintype.card_prod,
              Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
      _ ≤ 1 / 100 := by
            have hsq : ((4 * (2 * (r : ℝ)) ^ 2) * perBound) ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by positivity)]
              have heq : (4 * (2 * (r : ℝ)) ^ 2) ^ 2 = (16 * (2 * (m : ℝ) ^ 12) ^ 2) ^ 2 := by
                rw [hr_eq]; push_cast; ring
              rw [heq]; exact hq_poly.le
            exact le_of_sq_le_sq hsq (by norm_num)

open scoped Classical in
private lemma exists_H_C123 {m r K₀ K_T K_H : ℕ} {H_real T₀ p₀ p : ℝ}
    (hr_eq : r = 2 * m ^ 12) (hHr_eq : H_real = (r : ℝ) / 100)
    (hp0_eq : p₀ = min (1 / 1000) (1 / (1000 * (T₀ + 1) * (16 * (r : ℝ) ^ 4 + 1))))
    (hm_ge : 4000 ≤ m) (hT₀ : 0 < T₀) (hp0 : 0 < p) (hp_le : p ≤ p₀) (hp1 : p ≤ 1)
    (hK₀p_le : (K₀ : ℝ) * p ≤ T₀ + 1) (hKTp_ge : (m : ℝ) - 1 ≤ (K_T : ℝ) * p)
    (hKHp_le : (K_H : ℝ) * p ≤ H_real)
    (hKT_le_KH : K_T ≤ K_H) (hKH_le_K₀ : K_H ≤ K₀) (hKΔ_pos : 0 < K_T)
    (hK₀_minus_KH : K_T ≤ K₀ - K_H)
    (hq_exp : (16 * (m : ℝ) ^ 36) * Real.exp (-(m : ℝ) / 2) < 1 / 1000) :
    (∑ ω : Fin K₀ → Box (2 * r) → Bool, clockWeight p K₀ ω * (if clkC1 ω then 1 else 0)) ≤ 1 / 100 ∧
    (∑ ω : Fin K₀ → Box (2 * r) → Bool, clockWeight p K₀ ω * (if clkC2 K_T ω then 1 else 0)) ≤ 1 / 100 ∧
    (∑ ω : Fin K₀ → Box (2 * r) → Bool, clockWeight p K₀ ω * (if clkC3 K_T K_H K_T ω then 1 else 0)) ≤ 1 / 100 := by
  let K_Δ : ℕ := K_T
  have hKT_eq_KΔ : K_T = K_Δ := rfl
  let nGrid : ℕ := (K_H - K_T) / K_Δ + 1
  -- C1: `NoCollision` failure ≤ `K₀ * (4r^2)^2 * p^2 ≤ 1 / 1000` by choice of `p₀`!
  have hC1 : (∑ ω : Fin K₀ → Box (2 * r) → Bool, clockWeight p K₀ ω * (if clkC1 ω then 1 else 0)) ≤ 1 / 100 := by
    have hrewC1 : (∑ ω : Fin K₀ → Box (2 * r) → Bool, clockWeight p K₀ ω * (if clkC1 ω then 1 else 0)) =
        ∑ ω ∈ Finset.univ.filter (fun ω : Fin K₀ → Box (2 * r) → Bool => ¬ NoCollision ω),
          clockWeight p K₀ ω := by
      rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro ω _
      by_cases h : NoCollision ω <;> simp [clkC1, h]
    rw [hrewC1]
    refine (prob_not_noCollision_le (V := Box (2 * r)) hp0.le hp1 K₀).trans ?_
    have hcard : (Fintype.card (Box (2 * r)) : ℝ) ^ 2 = 16 * (r : ℝ) ^ 4 := by
      simp [Fintype.card_prod, Fintype.card_fin]; ring
    rw [hcard]
    have hp_c1 : p ≤ 1 / (1000 * (T₀ + 1) * (16 * (r : ℝ) ^ 4 + 1)) :=
      hp_le.trans (by rw [hp0_eq]; exact min_le_right _ _)
    have hden : 0 < 1000 * (T₀ + 1) * (16 * (r : ℝ) ^ 4 + 1) := by positivity
    have hmul : (T₀ + 1) * (16 * (r : ℝ) ^ 4) * p ≤ 1 / 1000 := by
      have h1 := mul_le_mul_of_nonneg_left hp_c1 (by positivity : 0 ≤ (T₀ + 1) * (16 * (r : ℝ) ^ 4 + 1))
      have h2 : (T₀ + 1) * (16 * (r : ℝ) ^ 4 + 1) * (1 / (1000 * (T₀ + 1) * (16 * (r : ℝ) ^ 4 + 1))) = 1 / 1000 := by
        field_simp
      have h3 : (T₀ + 1) * (16 * (r : ℝ) ^ 4) * p ≤ (T₀ + 1) * (16 * (r : ℝ) ^ 4 + 1) * p :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hp0.le
      linarith
    calc
      (K₀ : ℝ) * (16 * (r : ℝ) ^ 4) * p ^ 2
          = ((K₀ : ℝ) * p) * (16 * (r : ℝ) ^ 4) * p := by ring
      _ ≤ (T₀ + 1) * (16 * (r : ℝ) ^ 4) * p := by
            apply mul_le_mul_of_nonneg_right _ hp0.le
            exact mul_le_mul_of_nonneg_right hK₀p_le (by positivity)
      _ ≤ 1 / 1000 := hmul
      _ ≤ 1 / 100 := by norm_num
  -- Helper for `exp (-m + 1) ≤ exp (-m / 2)` (since `m ≥ 4000`)!
  have hexp_m : Real.exp (-((m : ℝ) - 1)) ≤ Real.exp (-(m : ℝ) / 2) := by
    apply Real.exp_le_exp.mpr
    have hm1 : (4000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
    linarith
  -- C2: missing a ring in `[0, K_T)` ≤ `4 r^2 * (1 - p)^K_T ≤ 1 / 100`!
  have hC2 : (∑ ω : Fin K₀ → Box (2 * r) → Bool, clockWeight p K₀ ω * (if clkC2 K_T ω then 1 else 0)) ≤ 1 / 100 := by
    let S_T : Finset (Fin K₀) := Finset.univ.filter (fun t : Fin K₀ => t.val < K_T)
    have hST_card : S_T.card = K_T := by
      have hbij : S_T.card = (Finset.univ : Finset (Fin K_T)).card := by
        refine Finset.card_bij (fun t ht => ⟨t.val, (Finset.mem_filter.mp ht).2⟩)
          (fun _ _ => Finset.mem_univ _) (fun a _ b _ h => by ext; exact congrArg (Fin.val : Fin K_T → ℕ) h) ?_
        intro i _
        exact ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, by ext; rfl⟩
      simpa using hbij
    have hle : ∀ ω, (if clkC2 K_T ω then (1 : ℝ) else 0) ≤
        ∑ u : Box (2 * r), if ∀ t ∈ S_T, ω t u = false then (1 : ℝ) else 0 := by
      intro ω
      by_cases h : clkC2 K_T ω
      · rw [if_pos h]
        obtain ⟨u, hu⟩ := h
        have hu' : ∀ t ∈ S_T, ω t u = false := fun t ht => hu t (Finset.mem_filter.mp ht).2
        calc (1 : ℝ) = (if ∀ t ∈ S_T, ω t u = false then 1 else 0) := by rw [if_pos hu']
          _ ≤ _ := Finset.single_le_sum (f := fun u' : Box (2 * r) => if ∀ t ∈ S_T, ω t u' = false then (1 : ℝ) else 0)
            (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ u)
      · rw [if_neg h]; exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
    calc
      _ ≤ ∑ ω, clockWeight p K₀ ω * (∑ u : Box (2 * r), if ∀ t ∈ S_T, ω t u = false then (1 : ℝ) else 0) :=
            Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (hle ω) (clockWeight_nonneg hp0.le hp1 K₀ ω))
      _ = ∑ u : Box (2 * r), ∑ ω ∈ Finset.univ.filter (fun ω : Fin K₀ → Box (2 * r) → Bool => ∀ t ∈ S_T, ω t u = false),
            clockWeight p K₀ ω := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro u _
            rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro ω _; split_ifs <;> ring
      _ = ∑ _u : Box (2 * r), (1 - p) ^ S_T.card := by
            apply Finset.sum_congr rfl; intro u _; exact sum_clockWeight_no_ring_site p K₀ S_T u
      _ = (4 * (r : ℝ) ^ 2) * (1 - p) ^ K_T := by
            rw [hST_card, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            have : (Fintype.card (Box (2 * r)) : ℝ) = 4 * (r : ℝ) ^ 2 := by
              simp [Fintype.card_prod, Fintype.card_fin]; ring
            rw [this]
      _ ≤ (4 * (r : ℝ) ^ 2) * Real.exp (-((K_T : ℝ) * p)) :=
            mul_le_mul_of_nonneg_left (one_sub_pow_le_exp' hp0.le hp1 K_T) (by positivity)
      _ ≤ (4 * (r : ℝ) ^ 2) * Real.exp (-(m : ℝ) / 2) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact (Real.exp_le_exp.mpr (by linarith [hKTp_ge])).trans hexp_m
      _ ≤ (16 * (m : ℝ) ^ 36) * Real.exp (-(m : ℝ) / 2) := by
            apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
            rw [hr_eq]; push_cast
            have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
            have hpow : (m : ℝ) ^ 24 ≤ (m : ℝ) ^ 36 := pow_le_pow_right₀ hm1 (by norm_num)
            have hring : 4 * (2 * (m : ℝ) ^ 12) ^ 2 = 16 * (m : ℝ) ^ 24 := by ring
            rw [hring]; exact mul_le_mul_of_nonneg_left hpow (by norm_num)
      _ ≤ 1 / 100 := hq_exp.le.trans (by norm_num)
  -- C3: missing a ring in `[K_H, K₀)` or any `K_Δ` grid block of `[K_T, K_H]` ≤ `4 r^2 * (nGrid + 1) * exp(-m/2) ≤ 1/100`!
  have hC3 : (∑ ω : Fin K₀ → Box (2 * r) → Bool, clockWeight p K₀ ω * (if clkC3 K_T K_H K_Δ ω then 1 else 0)) ≤ 1 / 100 := by
    let S_end : Finset (Fin K₀) := Finset.univ.filter (fun t : Fin K₀ => K_H ≤ t.val)
    have hSend_card : K_T ≤ S_end.card := by
      have hinj : (Finset.univ : Finset (Fin K_T)).card ≤ S_end.card := by
        refine Finset.card_le_card_of_injOn (fun i : Fin K_T => (⟨K_H + i.val, by omega⟩ : Fin K₀))
          (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩)
          (fun a _ b _ h => by ext; have := congrArg (Fin.val : Fin K₀ → ℕ) h; dsimp at this; omega)
      simpa using hinj
    let S_grid (j : Fin nGrid) : Finset (Fin K₀) :=
      Finset.univ.filter (fun t : Fin K₀ => K_T + j.val * K_Δ ≤ t.val ∧ t.val < K_T + (j.val + 1) * K_Δ)
    have hSgrid_card : ∀ j : Fin nGrid, K_T ≤ (S_grid j).card := by
      intro j
      -- Note: `K_T + (j + 1) * K_Δ ≤ K_H + K_Δ ≤ K₀`!
      have hj_ub : K_T + (j.val + 1) * K_Δ ≤ K₀ := by
        have h1 : j.val ≤ (K_H - K_T) / K_Δ := by have := j.isLt; dsimp [nGrid] at this; omega
        have h2 : j.val * K_Δ ≤ K_H - K_T := (Nat.mul_le_mul_right K_Δ h1).trans (Nat.div_mul_le_self _ _)
        rw [Nat.add_mul, one_mul]; omega
      have hinj : (Finset.univ : Finset (Fin K_T)).card ≤ (S_grid j).card := by
        refine Finset.card_le_card_of_injOn
          (fun i : Fin K_T => (⟨K_T + j.val * K_Δ + i.val, by rw [Nat.add_mul, one_mul] at hj_ub; omega⟩ : Fin K₀))
          (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            dsimp only; constructor
            · omega
            · have hmul : (j.val + 1) * K_Δ = j.val * K_Δ + K_Δ := by rw [Nat.add_mul, one_mul]
              omega⟩)
          (fun a _ b _ h => by ext; have := congrArg (Fin.val : Fin K₀ → ℕ) h; dsimp at this; omega)
      simpa using hinj
    have hle : ∀ ω, (if clkC3 K_T K_H K_Δ ω then (1 : ℝ) else 0) ≤
        (∑ u : Box (2 * r), if ∀ t ∈ S_end, ω t u = false then (1 : ℝ) else 0) +
        (∑ u : Box (2 * r), ∑ j : Fin nGrid, if ∀ t ∈ S_grid j, ω t u = false then (1 : ℝ) else 0) := by
      intro ω
      by_cases h : clkC3 K_T K_H K_Δ ω
      · rw [if_pos h]
        rcases h with ⟨u, hu⟩ | ⟨u, j, huj⟩
        · have hu' : ∀ t ∈ S_end, ω t u = false := fun t ht => hu t (Finset.mem_filter.mp ht).2
          have h1 : (1 : ℝ) ≤ ∑ u' : Box (2 * r), if ∀ t ∈ S_end, ω t u' = false then (1 : ℝ) else 0 :=
            (by rw [if_pos hu'] : (1 : ℝ) = _).trans_le
              (Finset.single_le_sum (f := fun u' : Box (2 * r) => if ∀ t ∈ S_end, ω t u' = false then (1 : ℝ) else 0)
                (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ u))
          have h2 : 0 ≤ ∑ u' : Box (2 * r), ∑ j' : Fin nGrid,
              if ∀ t ∈ S_grid j', ω t u' = false then (1 : ℝ) else 0 :=
            Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))
          linarith
        · have huj' : ∀ t ∈ S_grid j, ω t u = false := fun t ht =>
            huj t (Finset.mem_filter.mp ht).2.1 (Finset.mem_filter.mp ht).2.2
          have h1 : (1 : ℝ) ≤ ∑ j' : Fin nGrid, if ∀ t ∈ S_grid j', ω t u = false then (1 : ℝ) else 0 :=
            (by rw [if_pos huj'] : (1 : ℝ) = _).trans_le
              (Finset.single_le_sum (f := fun j' : Fin nGrid => if ∀ t ∈ S_grid j', ω t u = false then (1 : ℝ) else 0)
                (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ j))
          have h2 := h1.trans (Finset.single_le_sum
            (f := fun u' : Box (2 * r) => ∑ j' : Fin nGrid, if ∀ t ∈ S_grid j', ω t u' = false then (1 : ℝ) else 0)
            (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)) (Finset.mem_univ u))
          have h3 : 0 ≤ ∑ u' : Box (2 * r), if ∀ t ∈ S_end, ω t u' = false then (1 : ℝ) else 0 :=
            Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
          linarith
      · rw [if_neg h]
        have h1 : 0 ≤ ∑ u : Box (2 * r), if ∀ t ∈ S_end, ω t u = false then (1 : ℝ) else 0 :=
          Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
        have h2 : 0 ≤ ∑ u : Box (2 * r), ∑ j : Fin nGrid,
            if ∀ t ∈ S_grid j, ω t u = false then (1 : ℝ) else 0 :=
          Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))
        linarith
    have hpow_le : ∀ (S : Finset (Fin K₀)), K_T ≤ S.card →
        (1 - p) ^ S.card ≤ Real.exp (-(m : ℝ) / 2) := by
      intro S hS
      have h1 : (1 - p) ^ S.card ≤ (1 - p) ^ K_T :=
        pow_le_pow_of_le_one (by linarith) (by linarith) hS
      exact h1.trans ((one_sub_pow_le_exp' hp0.le hp1 K_T).trans
        ((Real.exp_le_exp.mpr (by linarith [hKTp_ge])).trans hexp_m))
    have hnGrid_le : (nGrid : ℝ) + 1 ≤ (r : ℝ) := by
      -- `K_H / K_Δ ≤ H_real / (m - 1) = (r / 100) / (m - 1) ≤ r / 2`!
      have h1 : (nGrid : ℝ) ≤ (K_H : ℝ) / (K_Δ : ℝ) + 1 := by
        dsimp [nGrid]
        have hdiv : (((K_H - K_T) / K_Δ : ℕ) : ℝ) ≤ (K_H : ℝ) / (K_Δ : ℝ) := by
          have hnat : ((K_H - K_T) / K_Δ : ℕ) * K_Δ ≤ K_H :=
            (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
          have hpos : (0 : ℝ) < (K_Δ : ℝ) := Nat.cast_pos.mpr hKΔ_pos
          exact (le_div_iff₀ hpos).mpr (by exact_mod_cast hnat)
        push_cast; linarith
      have h2 : (K_H : ℝ) / (K_Δ : ℝ) ≤ H_real / ((m : ℝ) - 1) := by
        have hm1 : (4000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
        rw [div_le_div_iff₀ (Nat.cast_pos.mpr hKΔ_pos) (by linarith)]
        have hmul : (K_H : ℝ) * ((m : ℝ) - 1) * p ≤ H_real * (K_Δ : ℝ) * p := by
          have : ((K_H : ℝ) * p) * ((m : ℝ) - 1) ≤ H_real * ((K_T : ℝ) * p) := by
            have := mul_le_mul hKHp_le hKTp_ge (by linarith) (by rw [hHr_eq]; positivity)
            linarith
          rw [← hKT_eq_KΔ]; linarith
        exact le_of_mul_le_mul_right hmul hp0
      have h3 : H_real / ((m : ℝ) - 1) + 2 ≤ (r : ℝ) := by
        rw [hHr_eq]
        have hm1 : (4000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
        have hdiv : (r : ℝ) / 100 / ((m : ℝ) - 1) ≤ (r : ℝ) / 100 := by
          exact div_le_self (by positivity) (by linarith)
        have hr_big : (10 : ℝ) ≤ (r : ℝ) := by
          rw [hr_eq]; push_cast
          have : (4000 : ℝ) ≤ (m : ℝ) ^ 12 := le_trans hm1 (le_self_pow₀ (by linarith) (by norm_num))
          linarith
        linarith
      linarith
    calc
      _ ≤ (∑ ω, clockWeight p K₀ ω * (∑ u : Box (2 * r), if ∀ t ∈ S_end, ω t u = false then (1 : ℝ) else 0)) +
          (∑ ω, clockWeight p K₀ ω * (∑ u : Box (2 * r), ∑ j : Fin nGrid,
            if ∀ t ∈ S_grid j, ω t u = false then (1 : ℝ) else 0)) := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_le_sum; intro ω _
            rw [← mul_add]
            exact mul_le_mul_of_nonneg_left (hle ω) (clockWeight_nonneg hp0.le hp1 K₀ ω)
      _ = (∑ u : Box (2 * r), (1 - p) ^ S_end.card) +
          (∑ u : Box (2 * r), ∑ j : Fin nGrid, (1 - p) ^ (S_grid j).card) := by
            congr 1
            · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro u _
              have hrew : (∑ ω : Fin K₀ → Box (2 * r) → Bool,
                    clockWeight p K₀ ω * (if ∀ t ∈ S_end, ω t u = false then (1 : ℝ) else 0)) =
                  ∑ ω ∈ Finset.univ.filter (fun ω : Fin K₀ → Box (2 * r) → Bool => ∀ t ∈ S_end, ω t u = false),
                    clockWeight p K₀ ω := by
                rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro ω _; split_ifs <;> ring
              rw [hrew]; exact sum_clockWeight_no_ring_site p K₀ S_end u
            · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro u _
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro j _
              have hrew : (∑ ω : Fin K₀ → Box (2 * r) → Bool,
                    clockWeight p K₀ ω * (if ∀ t ∈ S_grid j, ω t u = false then (1 : ℝ) else 0)) =
                  ∑ ω ∈ Finset.univ.filter (fun ω : Fin K₀ → Box (2 * r) → Bool => ∀ t ∈ S_grid j, ω t u = false),
                    clockWeight p K₀ ω := by
                rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro ω _; split_ifs <;> ring
              rw [hrew]; exact sum_clockWeight_no_ring_site p K₀ (S_grid j) u
      _ ≤ (∑ _u : Box (2 * r), Real.exp (-(m : ℝ) / 2)) +
          (∑ _u : Box (2 * r), ∑ _j : Fin nGrid, Real.exp (-(m : ℝ) / 2)) :=
            add_le_add (Finset.sum_le_sum fun _ _ => hpow_le S_end hSend_card)
              (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun j _ => hpow_le (S_grid j) (hSgrid_card j))
      _ = (4 * (r : ℝ) ^ 2 * ((nGrid : ℝ) + 1)) * Real.exp (-(m : ℝ) / 2) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
      _ ≤ (4 * (r : ℝ) ^ 3) * Real.exp (-(m : ℝ) / 2) := by
            apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
            have : 4 * (r : ℝ) ^ 2 * ((nGrid : ℝ) + 1) ≤ 4 * (r : ℝ) ^ 2 * (r : ℝ) :=
              mul_le_mul_of_nonneg_left hnGrid_le (by positivity)
            linarith
      _ = 2 * ((16 * (m : ℝ) ^ 36) * Real.exp (-(m : ℝ) / 2)) := by
            rw [hr_eq]; push_cast; ring
      _ ≤ 1 / 100 := by
            have h1 : (16 * (m : ℝ) ^ 36) * Real.exp (-(m : ℝ) / 2) < 1 / 1000 := hq_exp
            linarith
  exact ⟨hC1, hC2, hC3⟩

open scoped Classical in
private lemma exists_H_C45 {m r D K₀ K_T K_H : ℕ} {H_real p : ℝ}
    (hr_eq : r = 2 * m ^ 12) (hD_eq : D = 40 * m) (hHr_eq : H_real = (r : ℝ) / 100)
    (hm_ge : 4000 ≤ m) (hr_even : Even r) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hKTp_le : (K_T : ℝ) * p ≤ (m : ℝ)) (hKHp_le : (K_H : ℝ) * p ≤ H_real)
    (hKT_le_KH : K_T ≤ K_H) (hKH_le_K₀ : K_H ≤ K₀)
    (hq_exp : (16 * (m : ℝ) ^ 36) * Real.exp (-(m : ℝ) / 2) < 1 / 1000) :
    (∑ ω : Fin K₀ → Box (2 * r) → Bool,
      clockWeight p K₀ ω * (if clkC4 K_T D (hKT_le_KH.trans hKH_le_K₀) ω then 1 else 0)) ≤ 1 / 100 ∧
    (∑ ω : Fin K₀ → Box (2 * r) → Bool,
      clockWeight p K₀ ω * (if clkC5 K_H hKH_le_K₀ ω then 1 else 0)) ≤ 1 / 100 := by
  -- C4: length-`D = 40*m` backward chrono path up to `K_T` (`4 * K_T * p ≤ 4 * m`)!
  have hC4 : (∑ ω : Fin K₀ → Box (2 * r) → Bool,
      clockWeight p K₀ ω * (if clkC4 K_T D (hKT_le_KH.trans hKH_le_K₀) ω then 1 else 0)) ≤ 1 / 100 := by
    have hpref : (∑ ω : Fin K₀ → Box (2 * r) → Bool,
        clockWeight p K₀ ω * (if clkC4 K_T D (hKT_le_KH.trans hKH_le_K₀) ω then 1 else 0)) =
        ∑ ω₀ : Fin K_T → Box (2 * r) → Bool, clockWeight p K_T ω₀ *
          (if ∃ u : Box (2 * r), HasChronoFwd (boxGraph (2 * r)) K_T D (fun t w => ω₀ t.rev w) u
           then (1 : ℝ) else 0) := by
      let g4 : (Fin K_T → Box (2 * r) → Bool) → ℝ := fun ω₀ =>
        if ∃ u : Box (2 * r), HasChronoFwd (boxGraph (2 * r)) K_T D (fun t w => ω₀ t.rev w) u then 1 else 0
      calc
        _ = ∑ ω : Fin K₀ → Box (2 * r) → Bool, clockWeight p K₀ ω * g4 (fun t => ω ⟨t.val, by omega⟩) := by
              apply Finset.sum_congr rfl; intro ω _
              congr 1
              by_cases h : clkC4 K_T D (hKT_le_KH.trans hKH_le_K₀) ω
              · have h' : ∃ u : Box (2 * r), HasChronoFwd (boxGraph (2 * r)) K_T D
                    (fun t w => ω ⟨t.rev.val, by omega⟩ w) u := h
                rw [if_pos h]; dsimp only [g4]; rw [if_pos h']
              · have h' : ¬ ∃ u : Box (2 * r), HasChronoFwd (boxGraph (2 * r)) K_T D
                    (fun t w => ω ⟨t.rev.val, by omega⟩ w) u := h
                rw [if_neg h]; dsimp only [g4]; rw [if_neg h']
        _ = ∑ ω₀ : Fin K_T → Box (2 * r) → Bool, clockWeight p K_T ω₀ * g4 ω₀ :=
              sum_clockWeight_prefix p (hKT_le_KH.trans hKH_le_K₀) g4
    rw [hpref]
    have hle : ∀ ω₀ : Fin K_T → Box (2 * r) → Bool,
        (if ∃ u : Box (2 * r), HasChronoFwd (boxGraph (2 * r)) K_T D (fun t w => ω₀ t.rev w) u then (1 : ℝ) else 0) ≤
        ∑ u : Box (2 * r), if HasChronoFwd (boxGraph (2 * r)) K_T D (fun t w => ω₀ t.rev w) u then (1 : ℝ) else 0 := by
      intro ω₀
      by_cases h : ∃ u : Box (2 * r), HasChronoFwd (boxGraph (2 * r)) K_T D (fun t w => ω₀ t.rev w) u
      · rw [if_pos h]; obtain ⟨u, hu⟩ := h
        exact (by rw [if_pos hu] : (1 : ℝ) = _).trans_le
          (Finset.single_le_sum
            (f := fun u' : Box (2 * r) => if HasChronoFwd (boxGraph (2 * r)) K_T D (fun t w => ω₀ t.rev w) u' then (1 : ℝ) else 0)
            (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ u))
      · rw [if_neg h]; exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
    have h10 : (10⁻¹ : ℝ) ^ D * Real.exp (10 * (4 * (m : ℝ))) ≤ Real.exp (-(m : ℝ) / 2) := by
      have hlog10 : (2 : ℝ) ≤ Real.log 10 := by
        rw [← Real.exp_le_exp, Real.exp_log (by norm_num : (0 : ℝ) < 10)]
        have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have hsq : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        nlinarith only [he, hsq, Real.exp_pos 1]
      have hpow : (10⁻¹ : ℝ) ^ D = Real.exp (-(D : ℝ) * Real.log 10) := by
        rw [show -(D : ℝ) * Real.log 10 = (D : ℝ) * (-Real.log 10) by ring,
            Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 10)]
      rw [hpow, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      rw [hD_eq]; push_cast; nlinarith only [hlog10, Nat.cast_nonneg (α := ℝ) m]
    calc
      _ ≤ ∑ u : Box (2 * r), ∑ ω₀ : Fin K_T → Box (2 * r) → Bool, clockWeight p K_T ω₀ *
            (if HasChronoFwd (boxGraph (2 * r)) K_T D (fun t w => ω₀ t.rev w) u then (1 : ℝ) else 0) := by
            calc _ ≤ ∑ ω₀, clockWeight p K_T ω₀ * (∑ u : Box (2 * r),
                      if HasChronoFwd (boxGraph (2 * r)) K_T D (fun t w => ω₀ t.rev w) u then (1 : ℝ) else 0) :=
                    Finset.sum_le_sum (fun ω₀ _ => mul_le_mul_of_nonneg_left (hle ω₀) (clockWeight_nonneg hp0.le hp1 K_T ω₀))
              _ = _ := by simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      _ ≤ ∑ _u : Box (2 * r), (4 * (K_T : ℝ) * p) ^ D / (Nat.factorial D : ℝ) := by
            apply Finset.sum_le_sum; intro u _
            let revE : (Fin K_T → Box (2 * r) → Bool) ≃ (Fin K_T → Box (2 * r) → Bool) :=
              Equiv.arrowCongr Fin.revPerm (Equiv.refl _)
            rw [← Equiv.sum_comp revE]
            have hrew : (∑ ω₀ : Fin K_T → Box (2 * r) → Bool, clockWeight p K_T (revE ω₀) *
                  (if HasChronoFwd (boxGraph (2 * r)) K_T D (fun t w => revE ω₀ t.rev w) u then (1 : ℝ) else 0)) =
                ∑ ω₀ ∈ Finset.univ.filter (fun ω₀ : Fin K_T → Box (2 * r) → Bool =>
                    HasChronoFwd (boxGraph (2 * r)) K_T D ω₀ u),
                  clockWeight p K_T ω₀ := by
              rw [Finset.sum_filter]
              apply Finset.sum_congr rfl; intro ω₀ _
              have hcw_eq : clockWeight p K_T (revE ω₀) = clockWeight p K_T ω₀ := by
                change clockWeight p K_T (fun t => ω₀ t.rev) = clockWeight p K_T ω₀
                exact clockWeight_rev p K_T ω₀
              have hfn_eq : (fun t w => revE ω₀ t.rev w) = ω₀ := by funext t w; simp [revE, Fin.revPerm]
              rw [hcw_eq, hfn_eq]; split_ifs <;> ring
            rw [hrew]
            exact prob_chrono_fwd_le (boxGraph (2 * r)) hp0.le hp1 K_T D u
      _ ≤ ∑ _u : Box (2 * r), (4 * (m : ℝ)) ^ D / (Nat.factorial D : ℝ) := by
            apply Finset.sum_le_sum; intro _ _
            apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
            exact pow_le_pow_left₀ (by positivity) (by linarith [hKTp_le]) D
      _ ≤ ∑ _u : Box (2 * r), Real.exp (-(m : ℝ) / 2) :=
            Finset.sum_le_sum (fun _ _ => (pow_div_factorial_le_exp_scale (by positivity) (by norm_num : (0 : ℝ) < 10) D).trans h10)
      _ = (4 * (r : ℝ) ^ 2) * Real.exp (-(m : ℝ) / 2) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            have : (Fintype.card (Box (2 * r)) : ℝ) = 4 * (r : ℝ) ^ 2 := by
              simp [Fintype.card_prod, Fintype.card_fin]; ring
            rw [this]
      _ ≤ (16 * (m : ℝ) ^ 36) * Real.exp (-(m : ℝ) / 2) := by
            apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
            rw [hr_eq]; push_cast
            have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
            have hpow : (m : ℝ) ^ 24 ≤ (m : ℝ) ^ 36 := pow_le_pow_right₀ hm1 (by norm_num)
            have hring : 4 * (2 * (m : ℝ) ^ 12) ^ 2 = 16 * (m : ℝ) ^ 24 := by ring
            rw [hring]; exact mul_le_mul_of_nonneg_left hpow (by norm_num)
      _ ≤ 1 / 100 := hq_exp.le.trans (by norm_num)
  -- C5: length-`r/2` backward chrono path up to `K_H` (`4 * K_H * p ≤ r / 25`)!
  have hC5 : (∑ ω : Fin K₀ → Box (2 * r) → Bool,
      clockWeight p K₀ ω * (if clkC5 K_H hKH_le_K₀ ω then 1 else 0)) ≤ 1 / 100 := by
    have hpref : (∑ ω : Fin K₀ → Box (2 * r) → Bool,
        clockWeight p K₀ ω * (if clkC5 K_H hKH_le_K₀ ω then 1 else 0)) =
        ∑ ω₀ : Fin K_H → Box (2 * r) → Bool, clockWeight p K_H ω₀ *
          (if ∃ u : Box (2 * r), inCenter r u ∧ HasChronoFwd (boxGraph (2 * r)) K_H (r / 2)
              (fun t w => ω₀ t.rev w) u then (1 : ℝ) else 0) := by
      let g5 : (Fin K_H → Box (2 * r) → Bool) → ℝ := fun ω₀ =>
        if ∃ u : Box (2 * r), inCenter r u ∧ HasChronoFwd (boxGraph (2 * r)) K_H (r / 2)
            (fun t w => ω₀ t.rev w) u then 1 else 0
      calc
        _ = ∑ ω : Fin K₀ → Box (2 * r) → Bool, clockWeight p K₀ ω * g5 (fun t => ω ⟨t.val, by omega⟩) := by
              apply Finset.sum_congr rfl; intro ω _
              congr 1
              by_cases h : clkC5 K_H hKH_le_K₀ ω
              · have h' : ∃ u : Box (2 * r), inCenter r u ∧
                    HasChronoFwd (boxGraph (2 * r)) K_H (r / 2) (fun t w => ω ⟨t.rev.val, by omega⟩ w) u := h
                rw [if_pos h]; dsimp only [g5]; rw [if_pos h']
              · have h' : ¬ ∃ u : Box (2 * r), inCenter r u ∧
                    HasChronoFwd (boxGraph (2 * r)) K_H (r / 2) (fun t w => ω ⟨t.rev.val, by omega⟩ w) u := h
                rw [if_neg h]; dsimp only [g5]; rw [if_neg h']
        _ = ∑ ω₀ : Fin K_H → Box (2 * r) → Bool, clockWeight p K_H ω₀ * g5 ω₀ :=
              sum_clockWeight_prefix p hKH_le_K₀ g5
    rw [hpref]
    have hle : ∀ ω₀ : Fin K_H → Box (2 * r) → Bool,
        (if ∃ u : Box (2 * r), inCenter r u ∧ HasChronoFwd (boxGraph (2 * r)) K_H (r / 2)
            (fun t w => ω₀ t.rev w) u then (1 : ℝ) else 0) ≤
        ∑ u : Box (2 * r), if HasChronoFwd (boxGraph (2 * r)) K_H (r / 2) (fun t w => ω₀ t.rev w) u then (1 : ℝ) else 0 := by
      intro ω₀
      by_cases h : ∃ u : Box (2 * r), inCenter r u ∧ HasChronoFwd (boxGraph (2 * r)) K_H (r / 2)
          (fun t w => ω₀ t.rev w) u
      · rw [if_pos h]; obtain ⟨u, _, hu⟩ := h
        exact (by rw [if_pos hu] : (1 : ℝ) = _).trans_le
          (Finset.single_le_sum
            (f := fun u' : Box (2 * r) => if HasChronoFwd (boxGraph (2 * r)) K_H (r / 2) (fun t w => ω₀ t.rev w) u' then (1 : ℝ) else 0)
            (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ u))
      · rw [if_neg h]; exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
    have h10 : (10⁻¹ : ℝ) ^ (r / 2) * Real.exp (10 * ((r : ℝ) / 25)) ≤ Real.exp (-(m : ℝ) / 2) := by
      have hlog10 : (2 : ℝ) ≤ Real.log 10 := by
        rw [← Real.exp_le_exp, Real.exp_log (by norm_num : (0 : ℝ) < 10)]
        have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have hsq : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        nlinarith only [he, hsq, Real.exp_pos 1]
      have hpow : (10⁻¹ : ℝ) ^ (r / 2) = Real.exp (-((r / 2 : ℕ) : ℝ) * Real.log 10) := by
        rw [show -((r / 2 : ℕ) : ℝ) * Real.log 10 = ((r / 2 : ℕ) : ℝ) * (-Real.log 10) by ring,
            Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 10)]
      rw [hpow, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hr2 : ((r / 2 : ℕ) : ℝ) = (r : ℝ) / 2 := by
        obtain ⟨k', hk'⟩ := hr_even; have : r / 2 = k' := by omega
        rw [this, hk']; push_cast; ring
      have hmr : (m : ℝ) ≤ (r : ℝ) := by
        rw [hr_eq]; push_cast
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
        have := le_self_pow₀ hm1 (by norm_num : 12 ≠ 0); linarith only [hm1, this]
      rw [hr2]; nlinarith only [hlog10, hmr, Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) m]
    calc
      _ ≤ ∑ u : Box (2 * r), ∑ ω₀ : Fin K_H → Box (2 * r) → Bool, clockWeight p K_H ω₀ *
            (if HasChronoFwd (boxGraph (2 * r)) K_H (r / 2) (fun t w => ω₀ t.rev w) u then (1 : ℝ) else 0) := by
            calc _ ≤ ∑ ω₀, clockWeight p K_H ω₀ * (∑ u : Box (2 * r),
                      if HasChronoFwd (boxGraph (2 * r)) K_H (r / 2) (fun t w => ω₀ t.rev w) u then (1 : ℝ) else 0) :=
                    Finset.sum_le_sum (fun ω₀ _ => mul_le_mul_of_nonneg_left (hle ω₀) (clockWeight_nonneg hp0.le hp1 K_H ω₀))
              _ = _ := by simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      _ ≤ ∑ _u : Box (2 * r), (4 * (K_H : ℝ) * p) ^ (r / 2) / (Nat.factorial (r / 2) : ℝ) := by
            apply Finset.sum_le_sum; intro u _
            let revE : (Fin K_H → Box (2 * r) → Bool) ≃ (Fin K_H → Box (2 * r) → Bool) :=
              Equiv.arrowCongr Fin.revPerm (Equiv.refl _)
            rw [← Equiv.sum_comp revE]
            have hrew : (∑ ω₀ : Fin K_H → Box (2 * r) → Bool, clockWeight p K_H (revE ω₀) *
                  (if HasChronoFwd (boxGraph (2 * r)) K_H (r / 2) (fun t w => revE ω₀ t.rev w) u then (1 : ℝ) else 0)) =
                ∑ ω₀ ∈ Finset.univ.filter (fun ω₀ : Fin K_H → Box (2 * r) → Bool =>
                    HasChronoFwd (boxGraph (2 * r)) K_H (r / 2) ω₀ u),
                  clockWeight p K_H ω₀ := by
              rw [Finset.sum_filter]
              apply Finset.sum_congr rfl; intro ω₀ _
              have hcw_eq : clockWeight p K_H (revE ω₀) = clockWeight p K_H ω₀ := by
                change clockWeight p K_H (fun t => ω₀ t.rev) = clockWeight p K_H ω₀
                exact clockWeight_rev p K_H ω₀
              have hfn_eq : (fun t w => revE ω₀ t.rev w) = ω₀ := by funext t w; simp [revE, Fin.revPerm]
              rw [hcw_eq, hfn_eq]; split_ifs <;> ring
            rw [hrew]
            exact prob_chrono_fwd_le (boxGraph (2 * r)) hp0.le hp1 K_H (r / 2) u
      _ ≤ ∑ _u : Box (2 * r), ((r : ℝ) / 25) ^ (r / 2) / (Nat.factorial (r / 2) : ℝ) := by
            apply Finset.sum_le_sum; intro _ _
            apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
            exact pow_le_pow_left₀ (by positivity) (by rw [hHr_eq] at hKHp_le; linarith) (r / 2)
      _ ≤ ∑ _u : Box (2 * r), Real.exp (-(m : ℝ) / 2) :=
            Finset.sum_le_sum (fun _ _ => (pow_div_factorial_le_exp_scale (by positivity) (by norm_num : (0 : ℝ) < 10) (r / 2)).trans h10)
      _ = (4 * (r : ℝ) ^ 2) * Real.exp (-(m : ℝ) / 2) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            have : (Fintype.card (Box (2 * r)) : ℝ) = 4 * (r : ℝ) ^ 2 := by
              simp [Fintype.card_prod, Fintype.card_fin]; ring
            rw [this]
      _ ≤ (16 * (m : ℝ) ^ 36) * Real.exp (-(m : ℝ) / 2) := by
            apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
            rw [hr_eq]; push_cast
            have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
            have hpow : (m : ℝ) ^ 24 ≤ (m : ℝ) ^ 36 := pow_le_pow_right₀ hm1 (by norm_num)
            have hring : 4 * (2 * (m : ℝ) ^ 12) ^ 2 = 16 * (m : ℝ) ^ 24 := by ring
            rw [hring]; exact mul_le_mul_of_nonneg_left hpow (by norm_num)
      _ ≤ 1 / 100 := hq_exp.le.trans (by norm_num)
  exact ⟨hC4, hC5⟩

open scoped Classical in
/-- Core assembly of `HypH` from `exists_H_det_good`, `exists_H_inner`, `exists_H_C123`, `exists_H_C45`. -/
private noncomputable def exists_H_core (q m r L step_d k D : ℕ) (T_real H_real T₀ p₀ : ℝ)
    (hq_ge : 100 ≤ q) (hm_eq : m = 40 * q) (hr_eq : r = 2 * m ^ 12) (hL_eq : L = m ^ 5)
    (hstep_eq : step_d = L / 40) (hk_eq : k = step_d / 4) (hD_eq : D = 40 * m)
    (hTr_eq : T_real = (m : ℝ)) (hHr_eq : H_real = (r : ℝ) / 100)
    (hT0_eq : T₀ = H_real + 2 * (m : ℝ))
    (hp0_eq : p₀ = min (1 / 1000) (1 / (1000 * (T₀ + 1) * (16 * (r : ℝ) ^ 4 + 1))))
    (hq_poly : (16 * (2 * (m : ℝ) ^ 12) ^ 2) ^ 2 * (10 ^ 14 / (m : ℝ) ^ 2) ^ 40 < (1 / 100 : ℝ) ^ 2)
    (hq_exp : (16 * (m : ℝ) ^ 36) * Real.exp (-(m : ℝ) / 2) < 1 / 1000) : HypH := by
  have hm_ge : 4000 ≤ m := by omega
  have hr_even : Even r := ⟨m ^ 12, by rw [hr_eq]; ring⟩
  have hr_ge : 2 ≤ r := by
    have : 1 ≤ m ^ 12 := Nat.one_le_pow 12 m (by omega)
    omega
  have hT₀ : 0 < T₀ := by rw [hT0_eq, hHr_eq]; positivity
  have hp₀ : 0 < p₀ := by rw [hp0_eq]; positivity
  have hp₀_le : p₀ ≤ 1 := by rw [hp0_eq]; exact (min_le_left _ _).trans (by norm_num)
  refine ⟨r, hr_even, hr_ge, T₀, hT₀, p₀, hp₀, hp₀_le, 1 / 10, by norm_num, by norm_num, ?_⟩
  intro p hp0 hp_le
  have hp1 : p ≤ 1 := hp_le.trans hp₀_le
  generalize hK₀_eq : Nat.ceil (T₀ / p) = K₀
  generalize hKT_eq : Nat.floor (T_real / p) = K_T
  generalize hKH_eq : Nat.floor (H_real / p) = K_H
  have hK₀p_le : (K₀ : ℝ) * p ≤ T₀ + 1 := by
    have hlt : (K₀ : ℝ) < T₀ / p + 1 := by rw [← hK₀_eq]; exact Nat.ceil_lt_add_one (by positivity)
    have hmul := mul_lt_mul_of_pos_right hlt hp0
    rw [add_mul, div_mul_cancel₀ _ hp0.ne', one_mul] at hmul; linarith
  have hKTp_le : (K_T : ℝ) * p ≤ (m : ℝ) := by
    have := Nat.floor_le (show 0 ≤ T_real / p by rw [hTr_eq]; positivity)
    rw [hKT_eq, hTr_eq] at this
    exact (le_div_iff₀ hp0).mp this
  have hKTp_ge : (m : ℝ) - 1 ≤ (K_T : ℝ) * p := by
    have hlt := Nat.lt_floor_add_one ((m : ℝ) / p)
    rw [← hTr_eq, hKT_eq] at hlt
    have hmul := mul_lt_mul_of_pos_right hlt hp0
    rw [add_mul, div_mul_cancel₀ _ hp0.ne', one_mul] at hmul; linarith
  have hKHp_le : (K_H : ℝ) * p ≤ H_real := by
    have := Nat.floor_le (show 0 ≤ H_real / p by rw [hHr_eq]; positivity)
    rw [hKH_eq] at this
    exact (le_div_iff₀ hp0).mp this
  have hKHp_ge : H_real - 1 ≤ (K_H : ℝ) * p := by
    have hlt := Nat.lt_floor_add_one (H_real / p)
    rw [hKH_eq] at hlt
    have hmul := mul_lt_mul_of_pos_right hlt hp0
    rw [add_mul, div_mul_cancel₀ _ hp0.ne', one_mul] at hmul; linarith
  have hKT_le_KH : K_T ≤ K_H := by
    rw [← hKT_eq, ← hKH_eq]
    apply Nat.floor_mono
    apply div_le_div_of_nonneg_right _ hp0.le
    rw [hTr_eq, hHr_eq, hr_eq]; push_cast
    have hm1 : (4000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
    have hpow : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 12 := by
      have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by linarith
      exact pow_le_pow_right₀ hm_ge1 (by norm_num)
    nlinarith
  have hKH_le_K₀ : K_H ≤ K₀ := by
    have h1 : (K_H : ℝ) ≤ T₀ / p := by
      rw [← hKH_eq]
      exact (Nat.floor_le (by rw [hHr_eq]; positivity)).trans
        (div_le_div_of_nonneg_right (by rw [hT0_eq]; linarith) hp0.le)
    have h2 : (K_H : ℝ) ≤ (K₀ : ℝ) := h1.trans (by rw [← hK₀_eq]; exact Nat.le_ceil (T₀ / p))
    exact_mod_cast h2
  have hKΔ_pos : 0 < K_T := by
    rw [← hKT_eq, hTr_eq]
    have h1 : (1 : ℝ) ≤ (m : ℝ) / p := (le_div_iff₀ hp0).mpr (by
      have hm1 : (4000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
      linarith)
    exact Nat.floor_pos.mpr h1
  have hK₀_minus_KH : K_T ≤ K₀ - K_H := by
    have hK₀_ge : T₀ ≤ (K₀ : ℝ) * p := (div_le_iff₀ hp0).mp (by rw [← hK₀_eq]; exact Nat.le_ceil _)
    have hsum : ((K_H + K_T : ℕ) : ℝ) * p ≤ (K₀ : ℝ) * p := by
      push_cast; rw [hT0_eq] at hK₀_ge; linarith
    have hnat : K_H + K_T ≤ K₀ := by
      exact_mod_cast le_of_mul_le_mul_right hsum hp0
    omega
  let BC := badClk (r := r) (K₀ := K₀) K_T K_H K_T D (hKT_le_KH.trans hKH_le_K₀) hKH_le_K₀
  have hdet_good := fun s ω h1 h2 =>
    exists_H_det_good (D := D) hm_eq hr_eq hL_eq hstep_eq hHr_eq hm_ge hr_even hp0
      hKTp_le hKHp_ge hKT_le_KH hKH_le_K₀ hKΔ_pos s ω h1 h2
  have hsplit : badBoxProb r p K₀ ≤
      (∑ ω : Fin K₀ → Box (2 * r) → Bool, clockWeight p K₀ ω * (if BC ω then 1 else 0)) +
      (∑ ω : Fin K₀ → Box (2 * r) → Bool, clockWeight p K₀ ω *
        (if ¬ BC ω then
          (Fintype.card (Box (2 * r) → Bool) : ℝ)⁻¹ *
            ∑ s : Box (2 * r) → Bool, if ¬ isGoodBox r K₀ s ω then (1 : ℝ) else 0
         else 0)) := by
    unfold badBoxProb prodWeight
    rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro ω _
    have hcw := clockWeight_nonneg hp0.le hp1 K₀ ω
    by_cases hbc : BC ω
    · simp only [hbc, ↓reduceIte, not_true_eq_false, mul_one, mul_zero, add_zero]
      calc
        ∑ s : Box (2 * r) → Bool,
            (Fintype.card (Box (2 * r) → Bool) : ℝ)⁻¹ * clockWeight p K₀ ω *
              (if isGoodBox r K₀ s ω then 0 else 1)
            ≤ ∑ _s : Box (2 * r) → Bool,
                (Fintype.card (Box (2 * r) → Bool) : ℝ)⁻¹ * clockWeight p K₀ ω := by
              apply Finset.sum_le_sum; intro s _
              by_cases hg : isGoodBox r K₀ s ω
              · simp only [hg, ↓reduceIte, mul_zero]
                exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) hcw
              · simp only [hg, ↓reduceIte, mul_one]; exact le_rfl
        _ = clockWeight p K₀ ω := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
              have hne : (Fintype.card (Box (2 * r) → Bool) : ℝ) ≠ 0 :=
                Nat.cast_ne_zero.mpr Fintype.card_ne_zero
              rw [mul_inv_cancel₀ hne, one_mul]
    · simp only [hbc, ↓reduceIte, not_false_eq_true, mul_zero, zero_add]
      rw [← mul_assoc, mul_comm (clockWeight p K₀ ω), mul_assoc, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_le_sum; intro s _
      by_cases hg : isGoodBox r K₀ s ω <;>
        simp only [hg, ↓reduceIte, not_true_eq_false, not_false_eq_true, mul_zero, mul_one, le_rfl]
  have hclk_split : (∑ ω : Fin K₀ → Box (2 * r) → Bool, clockWeight p K₀ ω * (if BC ω then 1 else 0)) ≤
      (∑ ω : Fin K₀ → Box (2 * r) → Bool, clockWeight p K₀ ω * (if clkC1 ω then 1 else 0)) +
      (∑ ω : Fin K₀ → Box (2 * r) → Bool, clockWeight p K₀ ω * (if clkC2 K_T ω then 1 else 0)) +
      (∑ ω : Fin K₀ → Box (2 * r) → Bool, clockWeight p K₀ ω * (if clkC3 K_T K_H K_T ω then 1 else 0)) +
      (∑ ω : Fin K₀ → Box (2 * r) → Bool, clockWeight p K₀ ω * (if clkC4 K_T D (hKT_le_KH.trans hKH_le_K₀) ω then 1 else 0)) +
      (∑ ω : Fin K₀ → Box (2 * r) → Bool, clockWeight p K₀ ω * (if clkC5 K_H hKH_le_K₀ ω then 1 else 0)) := by
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro ω _
    have hcw := clockWeight_nonneg hp0.le hp1 K₀ ω
    have hn1 : (0 : ℝ) ≤ if clkC1 ω then 1 else 0 := by split_ifs <;> norm_num
    have hn2 : (0 : ℝ) ≤ if clkC2 K_T ω then 1 else 0 := by split_ifs <;> norm_num
    have hn3 : (0 : ℝ) ≤ if clkC3 K_T K_H K_T ω then 1 else 0 := by split_ifs <;> norm_num
    have hn4 : (0 : ℝ) ≤ if clkC4 K_T D (hKT_le_KH.trans hKH_le_K₀) ω then 1 else 0 := by split_ifs <;> norm_num
    have hn5 : (0 : ℝ) ≤ if clkC5 K_H hKH_le_K₀ ω then 1 else 0 := by split_ifs <;> norm_num
    have hind : (if BC ω then (1 : ℝ) else 0) ≤
        (if clkC1 ω then 1 else 0) + (if clkC2 K_T ω then 1 else 0) +
        (if clkC3 K_T K_H K_T ω then 1 else 0) +
        (if clkC4 K_T D (hKT_le_KH.trans hKH_le_K₀) ω then 1 else 0) +
        (if clkC5 K_H hKH_le_K₀ ω then 1 else 0) := by
      by_cases h : BC ω
      · rw [if_pos h]
        rcases h with h1 | h2 | h3 | h4 | h5
        · rw [if_pos h1]; linarith only [hn2, hn3, hn4, hn5]
        · rw [if_pos h2]; linarith only [hn1, hn3, hn4, hn5]
        · rw [if_pos h3]; linarith only [hn1, hn2, hn4, hn5]
        · rw [if_pos h4]; linarith only [hn1, hn2, hn3, hn5]
        · rw [if_pos h5]; linarith only [hn1, hn2, hn3, hn4]
      · rw [if_neg h]; linarith only [hn1, hn2, hn3, hn4, hn5]
    have hmul := mul_le_mul_of_nonneg_left hind hcw
    linarith only [hmul]
  obtain ⟨hC1, hC2, hC3⟩ := exists_H_C123 hr_eq hHr_eq hp0_eq hm_ge hT₀ hp0 hp_le hp1
    hK₀p_le hKTp_ge hKHp_le hKT_le_KH hKH_le_K₀ hKΔ_pos hK₀_minus_KH hq_exp
  obtain ⟨hC4, hC5⟩ := exists_H_C45 hr_eq hD_eq hHr_eq hm_ge hr_even hp0 hp1
    hKTp_le hKHp_le hKT_le_KH hKH_le_K₀ hq_exp
  have hterm2 : (∑ ω : Fin K₀ → Box (2 * r) → Bool, clockWeight p K₀ ω *
      (if ¬ BC ω then
        (Fintype.card (Box (2 * r) → Bool) : ℝ)⁻¹ *
          ∑ s : Box (2 * r) → Bool, if ¬ isGoodBox r K₀ s ω then (1 : ℝ) else 0
       else 0)) ≤ 1 / 100 := by
    calc
      _ ≤ ∑ ω : Fin K₀ → Box (2 * r) → Bool, clockWeight p K₀ ω * (1 / 100 : ℝ) := by
            apply Finset.sum_le_sum; intro ω _
            have hcw := clockWeight_nonneg hp0.le hp1 K₀ ω
            by_cases hbc : BC ω
            · simp only [hbc, not_true_eq_false, ↓reduceIte, mul_zero]; positivity
            · simp only [hbc, not_false_eq_true, ↓reduceIte]
              exact mul_le_mul_of_nonneg_left
                (exists_H_inner hm_eq hr_eq hL_eq hstep_eq hk_eq hD_eq hm_ge hKT_le_KH hKH_le_K₀ hq_poly ω hbc hdet_good) hcw
      _ = (∑ ω : Fin K₀ → Box (2 * r) → Bool, clockWeight p K₀ ω) * (1 / 100 : ℝ) :=
            (Finset.sum_mul _ _ _).symm
      _ = 1 / 100 := by rw [sum_clockWeight_eq_one, one_mul]
  linarith only [hsplit, hclk_split, hC1, hC2, hC3, hC4, hC5, hterm2]

open scoped Classical in
/-- **Main Theorem of `ProofH.lean`**: Finite-test hypothesis (H) holds unconditionally! -/
noncomputable def exists_H : HypH := by
  have h_lim_poly : Filter.Tendsto (fun q : ℕ =>
      (16 * (2 * ((40 * q : ℕ) : ℝ) ^ 12) ^ 2) ^ 2 *
        (10 ^ 14 / ((40 * q : ℕ) : ℝ) ^ 2) ^ 40) Filter.atTop (nhds 0) := by
    have hrew : ∀ q : ℕ, q ≥ 1 →
        (16 * (2 * ((40 * q : ℕ) : ℝ) ^ 12) ^ 2) ^ 2 *
          (10 ^ 14 / ((40 * q : ℕ) : ℝ) ^ 2) ^ 40 =
        ((16 * 4 : ℝ) ^ 2 * (10 ^ 14 : ℝ) ^ 40 / (40 : ℝ) ^ 32) / ((q : ℝ) ^ 32) := by
      intro q hq
      have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp [hq0]
      ring
    refine Filter.Tendsto.congr' (by filter_upwards [Filter.eventually_ge_atTop 1] with q hq; exact (hrew q hq).symm) ?_
    have hpow : Filter.Tendsto (fun q : ℕ => (q : ℝ) ^ 32) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono (fun q => by
        have hnat : q ≤ q ^ 32 := Nat.le_self_pow (by norm_num : 32 ≠ 0) q
        exact_mod_cast hnat) tendsto_natCast_atTop_atTop
    exact (tendsto_const_nhds (x := ((16 * 4 : ℝ) ^ 2 * (10 ^ 14 : ℝ) ^ 40 / (40 : ℝ) ^ 32))).div_atTop hpow
  have h_lim_exp : Filter.Tendsto (fun q : ℕ =>
      (16 * ((40 * q : ℕ) : ℝ) ^ 36) * Real.exp (-((40 * q : ℕ) : ℝ) / 2)) Filter.atTop (nhds 0) := by
    have hrew : ∀ q : ℕ,
        (16 * ((40 * q : ℕ) : ℝ) ^ 36) * Real.exp (-((40 * q : ℕ) : ℝ) / 2) =
        (16 * (40 : ℝ) ^ 36) * (((q : ℝ) ^ 36) * (Real.exp (-20)) ^ q) := by
      intro q
      rw [← Real.exp_nat_mul]
      push_cast
      have h1 : (q : ℝ) * (-20 : ℝ) = -(40 * (q : ℝ)) / 2 := by ring
      rw [h1]; ring
    simp_rw [hrew]
    have hbase : Filter.Tendsto (fun q : ℕ => (q : ℝ) ^ 36 * (Real.exp (-20)) ^ q) Filter.atTop (nhds 0) := by
      have hlt : Real.exp (-20) < 1 := by
        rw [Real.exp_lt_one_iff]; norm_num
      have hpos : 0 ≤ Real.exp (-20) := (Real.exp_pos _).le
      simpa using tendsto_pow_const_mul_const_pow_of_lt_one 36 hpos hlt
    have hmul : Filter.Tendsto (fun q : ℕ => (16 * (40 : ℝ) ^ 36) * ((q : ℝ) ^ 36 * (Real.exp (-20)) ^ q))
        Filter.atTop (nhds ((16 * (40 : ℝ) ^ 36) * 0)) :=
      (tendsto_const_nhds (x := (16 * (40 : ℝ) ^ 36))).mul hbase
    rwa [mul_zero] at hmul
  have hev1 := h_lim_poly.eventually (gt_mem_nhds (show (0 : ℝ) < (1 / 100 : ℝ) ^ 2 by norm_num))
  have hev2 := h_lim_exp.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 1000 by norm_num))
  have hex_q : ∃ q : ℕ, 100 ≤ q ∧
      (16 * (2 * ((40 * q : ℕ) : ℝ) ^ 12) ^ 2) ^ 2 * (10 ^ 14 / ((40 * q : ℕ) : ℝ) ^ 2) ^ 40 < (1 / 100 : ℝ) ^ 2 ∧
      (16 * ((40 * q : ℕ) : ℝ) ^ 36) * Real.exp (-((40 * q : ℕ) : ℝ) / 2) < 1 / 1000 :=
    ((Filter.eventually_ge_atTop 100).and (hev1.and hev2)).exists
  let q : ℕ := Classical.choose hex_q
  have hq_spec := Classical.choose_spec hex_q
  let m : ℕ := 40 * q
  let r : ℕ := 2 * m ^ 12
  let L : ℕ := m ^ 5
  let step_d : ℕ := L / 40
  let k : ℕ := step_d / 4
  let D : ℕ := 40 * m
  let T_real : ℝ := (m : ℝ)
  let H_real : ℝ := (r : ℝ) / 100
  let T₀ : ℝ := H_real + 2 * (m : ℝ)
  let p₀ : ℝ := min (1 / 1000) (1 / (1000 * (T₀ + 1) * (16 * (r : ℝ) ^ 4 + 1)))
  exact exists_H_core q m r L step_d k D T_real H_real T₀ p₀
    hq_spec.1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hq_spec.2.1 hq_spec.2.2

end MO270761


/-!
# Master Exponential Locality Theorem (`Locality.lean`)

Combines `ProofH.exists_H` (Sections 1–5 of `@bug2k4`'s `Proof.md`) with
`TilePercolation.localApproxSpec_of_H` (`TorusLimits.md`) to deliver
`theorem localApproxSpec : LocalApproxSpec`!
-/

namespace MO270761

/-- Unconditional Master Exponential Locality Theorem for `mo-270761`! -/
noncomputable def localApproxSpec : LocalApproxSpec :=
  localApproxSpec_of_H exists_H

end MO270761


namespace MO270761

open OMA.S_mo_270761

lemma execList_eq_foldl {V : Type} (G : GridGraph V) (ext : Bool)
    (s : V → Bool) (rs : List (V → Bool)) :
    execList G ext s rs = rs.foldl (stepClocks G ext) s := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih => exact ih _

lemma execFin_torus_eq_foldl (n K : ℕ) (s : State n) (ω : Fin K → Site n → Bool) :
    execFin (torusGraph n) false s ω =
      (List.ofFn ω).foldl (fun st r w => if r w then vote st w else st w) s := by
  rw [execFin, execList_eq_foldl]
  have hstep : stepClocks (torusGraph n) false =
      fun st r w => if r w then vote st w else st w := by
    funext st r w
    simp only [stepClocks, voteG_torusGraph]
  rw [hstep]

lemma localFinal_eq_foldl (n L K : ℕ) (v : Site n) (s : State n)
    (ω : Fin K → Site n → Bool) :
    localFinal n L K v s ω =
      let m := n + 3
      let emb (u : Fin (2 * L + 1) × Fin (2 * L + 1)) : Site n :=
        (⟨(v.1.1 + u.1.1 + m - L % m) % m, Nat.mod_lt _ (by omega)⟩,
         ⟨(v.2.1 + u.2.1 + m - L % m) % m, Nat.mod_lt _ (by omega)⟩)
      let bv (st : Fin (2 * L + 1) × Fin (2 * L + 1) → Bool)
          (u : Fin (2 * L + 1) × Fin (2 * L + 1)) : Bool :=
        decide (3 ≤ (st u).toNat +
          (if h : u.1.1 + 1 < 2 * L + 1 then st (⟨u.1.1 + 1, h⟩, u.2) else false).toNat +
          (if h : 0 < u.1.1 then st (⟨u.1.1 - 1, by omega⟩, u.2) else false).toNat +
          (if h : u.2.1 + 1 < 2 * L + 1 then st (u.1, ⟨u.2.1 + 1, h⟩) else false).toNat +
          (if h : 0 < u.2.1 then st (u.1, ⟨u.2.1 - 1, by omega⟩) else false).toNat)
      (List.ofFn (fun t u => ω t (emb u))).foldl
        (fun st r u => if r u then bv st u else st u)
        (fun u => s (emb u)) (⟨L, by omega⟩, ⟨L, by omega⟩) := by
  dsimp only [localFinal, execFin, embedBox, boxCenter]
  rw [execList_eq_foldl]
  have hstep : stepClocks (boxGraph (2 * L + 1)) false =
      fun st r u => if r u then
        decide (3 ≤ (st u).toNat +
          (if h : u.1.1 + 1 < 2 * L + 1 then st (⟨u.1.1 + 1, h⟩, u.2) else false).toNat +
          (if h : 0 < u.1.1 then st (⟨u.1.1 - 1, by omega⟩, u.2) else false).toNat +
          (if h : u.2.1 + 1 < 2 * L + 1 then st (u.1, ⟨u.2.1 + 1, h⟩) else false).toNat +
          (if h : 0 < u.2.1 then st (u.1, ⟨u.2.1 - 1, by omega⟩) else false).toNat)
      else st u := by
    funext st r u
    simp only [stepClocks, voteG, maj5, readNbr, boxGraph]
    split_ifs <;> rfl
  rw [hstep]

end MO270761

theorem mo_270761_r2_h1_r1_h1 : OMA.R_mo_270761_R2_H1_R1.H1 := by
  refine ⟨MO270761.localApproxSpec.C, MO270761.localApproxSpec.c,
    MO270761.localApproxSpec.p₀, MO270761.localApproxSpec.T₀,
    MO270761.localApproxSpec.hC, MO270761.localApproxSpec.hc,
    MO270761.localApproxSpec.hp₀, MO270761.localApproxSpec.hp₀_le,
    MO270761.localApproxSpec.hT₀, ?_⟩
  intro n L hL v p hp0 hp1 K hK
  have h := MO270761.localApproxSpec.approx n L hL v hp0 hp1 K hK
  simpa only [MO270761.torusWeight, MO270761.clockWeight, MO270761.bernWeight,
    MO270761.execFin_torus_eq_foldl, MO270761.localFinal_eq_foldl] using h
end

-- ===== mo-270761.R2.H1.R1.H2.lean.renamed =====
section
-- Credit: @Qwert-ly

-- Proof of mo-270761.R2.H1.R1.H2 (Four-Block Characteristic-Function Comparison from Locality)
-- Credit: @Qwert-ly, @bug2k4
-- Source: https://mathoverflow.net/questions/270761/torus-graph-dynamics

/-!
# Module 1: Unified 4-neighbor majority dynamics, monotonicity, and energy termination

Part of the Lean formalization of `mo-270761` (Torus Graph Dynamics), following the
unconditional proof architecture by @bug2k4 (`github.com/bug2k4/lefttosolve-research/mo270761`).
-/

namespace MO270761

open OMA.S_mo_270761

/-- Weighted edge energy: internal disagreeing oriented edge has weight 1,
exterior disagreeing edge has weight 2. Total energy on a graph with `N` sites is `≤ 8 N`
(and on a torus with no exterior edges, `≤ 4 N`). Every strict single-site flip drops
energy by at least `4` (assuming no self-loops and distinct neighbors). -/
def siteEnergy {V : Type} (G : GridGraph V) (ext : Bool) (s : V → Bool) (v : V) : ℕ :=
  ∑ d : Fin 4,
    match G.nbr v d with
    | some u => if s v ≠ s u then 1 else 0
    | none => if s v ≠ ext then 2 else 0

def totalEnergy {V : Type} [Fintype V] (G : GridGraph V) (ext : Bool) (s : V → Bool) : ℕ :=
  ∑ v : V, siteEnergy G ext s v

/-- Torus has no self-loops and 4 distinct neighbors at every site (since `n + 3 ≥ 3`). -/
lemma torusGraph_no_self (n : ℕ) (v : Site n) (d : Fin 4) :
    (torusGraph n).nbr v d ≠ some v := by
  rcases v with ⟨i, j⟩
  fin_cases d <;> simp only [torusGraph, ne_eq, Option.some.injEq, Prod.mk.injEq, not_and] <;>
    intro h
  · have : (1 : Fin (n + 3)) = 0 := by simpa using congrArg (· - i) h
    have := congrArg Fin.val this
    simp at this
  · have : (1 : Fin (n + 3)) = 0 := by
      have h' := congrArg (fun x => i - x) h; simp at h'
    have := congrArg Fin.val this
    simp at this
  · intro hj
    have : (1 : Fin (n + 3)) = 0 := by simpa using congrArg (· - j) hj
    have := congrArg Fin.val this
    simp at this
  · intro hj
    have : (1 : Fin (n + 3)) = 0 := by
      have h' := congrArg (fun x => j - x) hj; simp at h'
    have := congrArg Fin.val this
    simp at this

lemma totalEnergy_torus_le (n : ℕ) (ext : Bool) (s : State n) :
    totalEnergy (torusGraph n) ext s ≤ 4 * (n + 3) ^ 2 := by
  unfold totalEnergy siteEnergy
  calc
    ∑ v : Site n, ∑ d : Fin 4, _
        ≤ ∑ _v : Site n, ∑ _d : Fin 4, (1 : ℕ) := by
          apply Finset.sum_le_sum; intro v _
          apply Finset.sum_le_sum; intro d _
          fin_cases d <;> dsimp [torusGraph] <;> split_ifs <;> omega
    _ = 4 * (n + 3) ^ 2 := by
          simp [Site, Fintype.card_prod, Fintype.card_fin]
          ring

/-- On any loopless `GridGraph`, flipping an unstable site `v` strictly decreases `totalEnergy`
by at least `4`! -/
lemma totalEnergy_flip_lt {V : Type} [Fintype V] [DecidableEq V]
    (G : GridGraph V) (hloop : ∀ v d, G.nbr v d ≠ some v)
    (ext : Bool) (s : V → Bool) (v : V) (hflip : voteG G ext s v ≠ s v) :
    totalEnergy G ext (Function.update s v (voteG G ext s v)) + 4 ≤ totalEnergy G ext s := by
  let s' := Function.update s v (voteG G ext s v)
  have hsv : s' v = !s v := by
    simp only [s', Function.update_self]
    cases hs : s v <;> cases hv : voteG G ext s v <;> simp_all
  have hne_s : ∀ u, u ≠ v → s' u = s u := fun u hu => Function.update_of_ne hu _ _
  -- Rewrite totalEnergy as a double sum over (u, d), then split into:
  -- (a) edges incident to v (either u = v, or G.nbr u d = some v), and (b) all other edges.
  let wt (st : V → Bool) (u : V) (d : Fin 4) : ℕ :=
    match G.nbr u d with
    | some w => if st u ≠ st w then 1 else 0
    | none => if st u ≠ ext then 2 else 0
  have hE : ∀ st, totalEnergy G ext st = ∑ u : V, ∑ d : Fin 4, wt st u d := fun _ => rfl
  -- For any u ≠ v and d, wt s' u d = wt s u d unless G.nbr u d = some v.
  -- Pairing (v, d) with (w, oppDir d) when G.nbr v d = some w:
  -- Each direction d from v contributes:
  --   if G.nbr v d = some w: wt at (v,d) + wt at (w, oppDir d) = 2 * (if st v ≠ st w then 1 else 0)
  --   if G.nbr v d = none: wt at (v,d) = 2 * (if st v ≠ ext then 1 else 0)
  -- In both cases, total contribution of direction d to totalEnergy is 2 * (if st v ≠ readNbr G ext st v d then 1 else 0)!
  -- First show that for all u ≠ v:
  have hdiff_u : ∀ u : V, u ≠ v →
      (∑ d : Fin 4, wt s' u d : ℤ) - (∑ d : Fin 4, wt s u d : ℤ) =
        ∑ d : Fin 4, if G.nbr u d = some v then
          (if s' v ≠ s u then (1 : ℤ) else 0) - (if s v ≠ s u then 1 else 0)
        else 0 := by
    intro u hu
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d _
    dsimp only [wt]
    cases hgd : G.nbr u d with
    | none => simp [hne_s u hu]
    | some w =>
      by_cases hwv : w = v
      · subst hwv
        simp only [↓reduceIte, hne_s u hu]
        split_ifs <;> simp_all [ne_comm]
      · simp [hwv, hne_s u hu, hne_s w hwv]
  -- Sum the incoming edge changes over u ≠ v by reindexing along d ↦ (w, oppDir d):
  have hsum_in :
      (∑ u ∈ Finset.univ.erase v, ∑ d : Fin 4,
        if G.nbr u d = some v then
          ((if s' v ≠ s u then (1 : ℤ) else 0) - (if s v ≠ s u then 1 else 0))
        else 0) =
      ∑ d : Fin 4, match G.nbr v d with
        | some w => (if s' v ≠ s w then (1 : ℤ) else 0) - (if s v ≠ s w then 1 else 0)
        | none => 0 := by
    rw [Finset.sum_comm]
    -- Reindex d ↦ oppDir d on LHS
    have hopp : ∀ f : Fin 4 → ℤ, ∑ d : Fin 4, f d = ∑ d : Fin 4, f (oppDir d) := fun f => by
      simp [Fin.sum_univ_four, oppDir]; ring
    rw [hopp]
    apply Finset.sum_congr rfl
    intro d _
    cases hgd : G.nbr v d with
    | none =>
      apply Finset.sum_eq_zero
      intro u _
      have hno : G.nbr u (oppDir d) ≠ some v := by
        intro h
        have h' := (G.symm v u d).mpr (by simpa [oppDir] using h)
        rw [hgd] at h'; cases h'
      simp [hno]
    | some w =>
      have hwv : w ≠ v := fun hw => hloop v d (by rw [hgd, hw])
      rw [Finset.sum_eq_single w]
      · have hback : G.nbr w (oppDir d) = some v := by
          have := (G.symm v w d).mp hgd
          simpa [oppDir] using this
        simp [hback]
      · intro u _ huw
        have hno : G.nbr u (oppDir d) ≠ some v := by
          intro h
          have h' := (G.symm v u d).mpr (by simpa [oppDir] using h)
          rw [hgd] at h'
          exact huw (Option.some.inj h').symm
        simp [hno]
      · intro hw_not
        exact absurd (Finset.mem_erase.mpr ⟨hwv, Finset.mem_univ w⟩) hw_not
  -- Now combine u = v and u ≠ v in ℤ!
  have htot_z : (totalEnergy G ext s' : ℤ) - (totalEnergy G ext s : ℤ) =
      2 * ∑ d : Fin 4,
        ((if s' v ≠ readNbr G ext s v d then (1 : ℤ) else 0) -
         (if s v ≠ readNbr G ext s v d then 1 else 0)) := by
    rw [hE s', hE s]
    push_cast
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
    have hrest :
        (∑ u ∈ Finset.univ.erase v, ∑ d : Fin 4, (wt s' u d : ℤ)) -
        (∑ u ∈ Finset.univ.erase v, ∑ d : Fin 4, (wt s u d : ℤ)) =
        ∑ d : Fin 4, match G.nbr v d with
          | some w => (if s' v ≠ s w then (1 : ℤ) else 0) - (if s v ≠ s w then 1 else 0)
          | none => 0 := by
      rw [← Finset.sum_sub_distrib, ← hsum_in]
      apply Finset.sum_congr rfl
      intro u hu
      exact hdiff_u u (Finset.mem_erase.mp hu).1
    have hv_diff :
        (∑ d : Fin 4, (wt s' v d : ℤ)) - (∑ d : Fin 4, (wt s v d : ℤ)) =
        ∑ d : Fin 4, match G.nbr v d with
          | some w => (if s' v ≠ s w then (1 : ℤ) else 0) - (if s v ≠ s w then 1 else 0)
          | none => 2 * ((if s' v ≠ ext then (1 : ℤ) else 0) - (if s v ≠ ext then 1 else 0)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro d _
      dsimp only [wt]
      cases hgd : G.nbr v d with
      | none => dsimp; split_ifs <;> norm_num
      | some w =>
        have hwv : w ≠ v := fun hw => hloop v d (by rw [hgd, hw])
        dsimp
        rw [hne_s w hwv]
        split_ifs <;> norm_num
    have hcomb :
        (∑ d : Fin 4, (wt s' v d : ℤ) + ∑ u ∈ Finset.univ.erase v, ∑ d : Fin 4, (wt s' u d : ℤ)) -
        (∑ d : Fin 4, (wt s v d : ℤ) + ∑ u ∈ Finset.univ.erase v, ∑ d : Fin 4, (wt s u d : ℤ)) =
        ((∑ d : Fin 4, (wt s' v d : ℤ)) - (∑ d : Fin 4, (wt s v d : ℤ))) +
        ((∑ u ∈ Finset.univ.erase v, ∑ d : Fin 4, (wt s' u d : ℤ)) -
         (∑ u ∈ Finset.univ.erase v, ∑ d : Fin 4, (wt s u d : ℤ))) := by ring
    rw [hcomb, hv_diff, hrest, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    unfold readNbr
    cases G.nbr v d <;> ring
  -- Finally, since voteG G ext s v ≠ s v, at least 3 of the 4 readNbrs disagree with s v!
  have hmaj : (∑ d : Fin 4,
      ((if (!s v) ≠ readNbr G ext s v d then (1 : ℤ) else 0) -
       (if s v ≠ readNbr G ext s v d then 1 else 0))) ≤ -2 := by
    rw [Fin.sum_univ_four]
    unfold voteG at hflip
    generalize s v = o at hflip ⊢
    generalize readNbr G ext s v 0 = a at hflip ⊢
    generalize readNbr G ext s v 1 = b at hflip ⊢
    generalize readNbr G ext s v 2 = c at hflip ⊢
    generalize readNbr G ext s v 3 = d at hflip ⊢
    cases o <;> cases a <;> cases b <;> cases c <;> cases d <;> simp [maj5] at hflip ⊢
  rw [hsv] at htot_z
  have hle : (totalEnergy G ext s' : ℤ) - (totalEnergy G ext s : ℤ) ≤ -4 := by linarith
  exact_mod_cast (show (totalEnergy G ext s' : ℤ) + 4 ≤ (totalEnergy G ext s : ℤ) by linarith)

end MO270761


/-!
# Module 2: Finite Bernoulli-clock product probability space, chronological path bound,
exact finite-sum integral formulas for `countLaw`/`ratioLaw`, and TV bridge to `OMA.S_mo_270761.run`.
-/

namespace MO270761

open MeasureTheory ProbabilityTheory Filter BigOperators
open OMA.S_mo_270761

lemma execFin_zero {V : Type} (G : GridGraph V) (ext : Bool)
    (s : V → Bool) (ω : Fin 0 → V → Bool) :
    execFin G ext s ω = s := rfl

lemma execFin_cons {V : Type} (G : GridGraph V) (ext : Bool)
    (s : V → Bool) {K : ℕ} (r : V → Bool) (ω' : Fin K → V → Bool) :
    execFin G ext s (Fin.cons r ω') = execFin G ext (stepClocks G ext s r) ω' := by
  simp [execFin, List.ofFn_succ, execList]

/-- Probability distribution of `execFin` over terminal states `t : State n`. -/
def execProb (n : ℕ) (p : ℝ) (K : ℕ) (s t : State n) : ℝ :=
  ∑ ω : Fin K → Site n → Bool,
    clockWeight p K ω * (if execFin (torusGraph n) false s ω = t then 1 else 0)

lemma execProb_nonneg (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (K : ℕ) (s t : State n) : 0 ≤ execProb n p K s t := by
  apply Finset.sum_nonneg
  intro ω _
  have := clockWeight_nonneg hp0 hp1 K ω
  split_ifs <;> linarith

lemma sum_execProb_eq_one (n : ℕ) (p : ℝ) (K : ℕ) (s : State n) :
    ∑ t : State n, execProb n p K s t = 1 := by
  unfold execProb
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_one]
  exact sum_clockWeight_eq_one p K

/-- If no active site of `s` rings in mask `r`, `stepClocks` leaves `s` unchanged! -/
lemma stepClocks_eq_self_of_no_active (n : ℕ) (s : State n) (r : Site n → Bool)
    (h : ∀ v, vote s v ≠ s v → r v = false) :
    stepClocks (torusGraph n) false s r = s := by
  ext v
  unfold stepClocks
  rw [voteG_torusGraph]
  by_cases hv : vote s v = s v
  · split_ifs <;> [exact hv; rfl]
  · rw [h v hv]; rfl

/-- If ONLY `v` among active sites of `s` rings in mask `r`, `stepClocks` equals `Function.update s v (vote s v)`! -/
lemma stepClocks_eq_update_of_only_active (n : ℕ) (s : State n) (r : Site n → Bool)
    (v : Site n) (h : ∀ u, vote s u ≠ s u → r u = decide (u = v)) :
    stepClocks (torusGraph n) false s r = Function.update s v (vote s v) := by
  ext u
  unfold stepClocks
  rw [voteG_torusGraph]
  by_cases huv : u = v
  · subst huv
    by_cases hv : vote s u = s u
    · simp [hv]
    · simp [h u hv]
  · simp only [Function.update_of_ne huv]
    by_cases hu : vote s u = s u
    · split_ifs <;> [exact hu; rfl]
    · simp [h u hu, huv]

/-- If `s` is already frozen (`∀ v, vote s v = s v`), `run k s = PMF.pure s` and `execProb n p K s t = if s = t then 1 else 0`. -/
lemma run_eq_pure_of_frozen (n : ℕ) (k : ℕ) (s : State n) (hf : ∀ v, vote s v = s v) :
    run k s = PMF.pure s := by
  induction k with
  | zero => rfl
  | succ k _ =>
    unfold run
    have hemp : (Finset.univ.filter (fun v : Site n => vote s v ≠ s v)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro v _ hne; exact hne (hf v)
    simp [hemp]

lemma execFin_eq_self_of_frozen (n : ℕ) (s : State n) (hf : ∀ v, vote s v = s v)
    {K : ℕ} (ω : Fin K → Site n → Bool) :
    execFin (torusGraph n) false s ω = s := by
  induction K with
  | zero => rfl
  | succ K ih =>
    have hcons : ω = Fin.cons (ω 0) (fun i => ω i.succ) := (Fin.cons_self_tail ω).symm
    rw [hcons, execFin_cons, stepClocks_eq_self_of_no_active n s (ω 0) (fun v hv => (hv (hf v)).elim)]
    exact ih _

/-- One-step decomposition of `execProb n p (K + 1) s t` when `s` has active set `A`! -/
lemma execProb_succ (n : ℕ) (p : ℝ) (K : ℕ) (s t : State n) :
    execProb n p (K + 1) s t =
      ∑ r : Site n → Bool, bernWeight p r * execProb n p K (stepClocks (torusGraph n) false s r) t := by
  unfold execProb
  rw [sum_clockWeight_succ]
  apply Finset.sum_congr rfl
  intro r _
  congr 1
  apply Finset.sum_congr rfl
  intro ω' _
  rw [execFin_cons]

/-- Total variation distance between two probability distributions on `State n`. -/
def tvDist (n : ℕ) (P Q : State n → ℝ) : ℝ :=
  ∑ t : State n, |P t - Q t|

lemma tvDist_le_two (n : ℕ) {P Q : State n → ℝ}
    (hP0 : ∀ t, 0 ≤ P t) (hP1 : ∑ t, P t = 1)
    (hQ0 : ∀ t, 0 ≤ Q t) (hQ1 : ∑ t, Q t = 1) :
    tvDist n P Q ≤ 2 := by
  calc
    ∑ t : State n, |P t - Q t|
        ≤ ∑ t : State n, (P t + Q t) := by
          apply Finset.sum_le_sum; intro t _
          have := hP0 t; have := hQ0 t
          rw [abs_le]; constructor <;> linarith
    _ = ∑ t, P t + ∑ t, Q t := Finset.sum_add_distrib
    _ = 2 := by rw [hP1, hQ1]; norm_num

private lemma tv_run_le {n : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (K k : ℕ) (s u : State n) :
    tvDist n (execProb n p K s) (fun t => (run k u t).toReal) ≤ 2 := by
  refine tvDist_le_two n (execProb_nonneg n hp hp' K s) (sum_execProb_eq_one n p K s)
    (fun _ => ENNReal.toReal_nonneg) ?_
  have h := (run k u).tsum_coe
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum (fun t _ => PMF.apply_ne_top _ t), h, ENNReal.toReal_one]

private lemma tv_frozen {n : ℕ} (s : State n) (h : ∀ v, vote s v = s v)
    (p : ℝ) (K k : ℕ) :
    tvDist n (execProb n p K s) (fun t => (run k s t).toReal) = 0 := by
  rw [run_eq_pure_of_frozen n k s h]
  apply Finset.sum_eq_zero
  intro t _
  simp only [execProb,execFin_eq_self_of_frozen n s h, ← Finset.sum_mul,
    sum_clockWeight_eq_one, PMF.pure_apply]
  by_cases he : s = t <;> simp [he, eq_comm]

-- When a single active site rings, center its continuation law by the
-- uniform average. Summing the correction over masks gives exactly zero.
private def active {n : ℕ} (s : State n) :=
  Finset.univ.filter fun v : Site n => vote s v ≠ s v

private noncomputable def correction {n : ℕ} (s : State n) (k : ℕ) (r : Site n → Bool) (t : State n) :=
  ∑ v ∈ active s, if ∀ u ∈ active s, r u = decide (u = v) then
    (run k (Function.update s v (vote s v)) t).toReal - (run (k+1) s t).toReal else 0

private lemma centered_mask {n : ℕ} (s : State n) (hA : (active s).Nonempty)
    (p : ℝ) (k : ℕ) (t : State n) :
    (∑ r, bernWeight p r * correction s k r t) = 0 := by
  let A := active s
  have avg : (run (k+1) s t).toReal =
      (A.card : ℝ)⁻¹ * ∑ v ∈ A, (run k (Function.update s v (vote s v)) t).toReal := by
    have hdef : run (k+1) s = (PMF.uniformOfFinset A hA).bind
        (fun v => run k (Function.update s v (vote s v))) := by
      rw [run]
      unfold active at hA
      simp only [A, active, hA, ↓reduceDIte]
    rw [hdef, PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum (fun v _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ v) (PMF.apply_ne_top _ t))]
    simp only [ENNReal.toReal_mul, PMF.uniformOfFinset_apply, apply_ite ENNReal.toReal,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_zero, ite_mul, zero_mul,
      ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.mul_sum]
  unfold correction
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have coeff (v) (hv : v ∈ active s) :
      ∑ r ∈ Finset.univ.filter (fun r : Site n → Bool => ∀ u ∈ active s, r u = decide (u = v)),
        bernWeight p r = p * (1-p)^((active s).card-1) :=
    sum_bernWeight_only_one_in p (active s) hv
  simp only [mul_ite, mul_zero, ← Finset.sum_filter, ← Finset.sum_mul]
  rw [Finset.sum_congr rfl (fun v hv => congrArg (· * _) (coeff v hv)), ← Finset.mul_sum,
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, avg, ← mul_assoc (A.card : ℝ),
    mul_inv_cancel₀ (by exact_mod_cast (Finset.card_pos.mpr hA).ne' : (A.card : ℝ) ≠ 0),
    one_mul, sub_self, mul_zero]

-- Use the exact continuation law after one ring. With no ring the error
-- persists, and with a collision we allow the full distance of two.
private lemma bridge_step {n k K : ℕ} {p B D : ℝ} (s : State n)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hA : (active s).Nonempty)
    (hB : 0 ≤ B) (hD : 0 ≤ D)
    (wait : tvDist n (execProb n p K s) (fun t => (run (k+1) s t).toReal) ≤ B + D)
    (advance : ∀ v ∈ active s,
      tvDist n (execProb n p K (Function.update s v (vote s v)))
        (fun t => (run k (Function.update s v (vote s v)) t).toReal) ≤ B) :
    tvDist n (execProb n p (K+1) s) (fun t => (run (k+1) s t).toReal) ≤
      B + (1-p)*D + (((n+3)^2 : ℕ) : ℝ)^2 * p^2 * 2 := by
  classical
  let P (r : Site n → Bool) := execProb n p K (stepClocks (torusGraph n) false s r)
  let Q (r : Site n → Bool) (t : State n) := (run (k+1) s t).toReal + correction s k r t
  let A := active s
  let idle (r : Site n → Bool) := ∀ v ∈ A, r v = false
  let many (r : Site n → Bool) := 2 ≤ (A.filter fun v => r v = true).card
  have key (r : Site n → Bool) : tvDist n (P r) (Q r) ≤
      B + (if idle r then D else 0) + (if many r then 2 else 0) := by
    have nn : 0 ≤ (if idle r then D else 0) := ite_nonneg hD le_rfl
    have nn' : (0 : ℝ) ≤ (if many r then 2 else 0) := by split <;> norm_num
    by_cases h : ∃ v ∈ A, ∀ u ∈ A, r u = decide (u = v)
    · obtain ⟨v,hv,hr⟩ := h
      have eqQ : Q r = fun t => (run k (Function.update s v (vote s v)) t).toReal := by
        funext t
        unfold Q correction
        rw [Finset.sum_eq_single_of_mem v hv, if_pos hr]
        · abel
        intro u _ hu
        apply if_neg
        intro he
        have := (hr v hv).symm.trans (he v hv)
        simp [Ne.symm hu] at this
      unfold P
      rw [eqQ, stepClocks_eq_update_of_only_active n s r v
        (fun u hu => hr u (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩))]
      exact (advance v hv).trans (by linarith)
    push Not at h
    have eqQ : Q r = fun t => (run (k+1) s t).toReal := by
      funext t
      unfold Q correction
      rw [Finset.sum_eq_zero, add_zero]
      intro v hv
      exact if_neg fun he => by
        obtain ⟨u,hu,hne⟩ := h v hv
        exact hne (he u hu)
    rw [eqQ]
    by_cases he : idle r
    · unfold P
      rw [stepClocks_eq_self_of_no_active n s r
        (fun v hv => he v (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩)), if_pos he]
      exact wait.trans (le_add_of_nonneg_right nn')
    have hm : many r := by
      have pos : (A.filter fun v => r v = true).Nonempty := by
        unfold idle at he
        push Not at he
        obtain ⟨u,hu,hr⟩ := he
        exact ⟨u,Finset.mem_filter.mpr ⟨hu,Bool.eq_true_of_not_eq_false hr⟩⟩
      have hp := Finset.card_pos.mpr pos
      unfold many
      by_contra hlt
      obtain ⟨v,hv⟩ := Finset.card_eq_one.mp (show (A.filter fun v => r v = true).card = 1 by omega)
      have mem : v ∈ A.filter fun v => r v = true := by simp [hv]
      obtain ⟨u,hu,hne⟩ := h v (Finset.mem_filter.mp mem).1
      have iff : r u = true ↔ u = v := by
        simpa [hu] using (show u ∈ (A.filter fun v => r v = true) ↔ u ∈ ({v} : Finset _) by rw [hv])
      exact hne (by simp [← iff])
    rw [if_pos hm]
    exact (tv_run_le hp hp' K (k+1) _ s).trans (by linarith)
  calc
    _ ≤ ∑ r, bernWeight p r * tvDist n (P r) (Q r) := by
      unfold tvDist
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      apply Finset.sum_le_sum
      intro t _
      have mean : (∑ r, bernWeight p r * Q r t) = (run (k+1) s t).toReal := by
        simp only [Q, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
          sum_bernWeight_eq_one, centered_mask s hA, one_mul, add_zero]
      rw [execProb_succ, ← mean, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      exact Finset.sum_le_sum fun r _ => by
        rw [← mul_sub, abs_mul, abs_of_nonneg (bernWeight_nonneg hp hp' r)]
    _ ≤ ∑ r : Site n → Bool, bernWeight p r *
        (B + (if idle r then D else 0) + (if many r then 2 else 0)) :=
      Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (key r) (bernWeight_nonneg hp hp' r)
    _ ≤ _ := by
      simp only [idle, many, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib,
        ← Finset.sum_filter, ← Finset.sum_mul, sum_bernWeight_eq_one, one_mul, sum_bernWeight_none_in]
      have hc : A.card ≤ (n+3)^2 := by
        simpa [Site, Fintype.card_prod, sq] using Finset.card_le_univ A
      refine add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ hD))
        (mul_le_mul_of_nonneg_right ((sum_bernWeight_multi_le hp hp' A).trans ?_) (by norm_num))
      · exact pow_le_of_le_one (sub_nonneg.mpr hp') (sub_le_self _ hp) (Finset.card_pos.mpr hA).ne'
      · gcongr


/-- **EXACT BRIDGE THEOREM**: For any fuel `k : ℕ`, any `s : State n` with `totalEnergy ≤ 4 * k`,
any `0 < p < 1`, any block length `L_blk : ℕ`, and any `K ≥ k * L_blk`:
`tvDist n (execProb n p K s) (fun t => (run k s t).toReal) ≤ 2 * K * N^2 * p^2 + 2 * k * (1 - p)^L_blk`,
where `N = (n + 3)^2`! -/
theorem bridge_tv (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (L_blk : ℕ) :
    ∀ (k : ℕ) (s : State n),
      totalEnergy (torusGraph n) false s ≤ 4 * k →
      ∀ K : ℕ, k * L_blk ≤ K →
        tvDist n (execProb n p K s) (fun t => (run k s t).toReal) ≤
          2 * (K : ℝ) * (((n + 3) ^ 2 : ℕ) : ℝ) ^ 2 * p ^ 2 +
          2 * (k : ℝ) * (1 - p) ^ L_blk := by
  let N := (n + 3)^2
  have hq : 0 ≤ 1-p := sub_nonneg.mpr hp1
  intro k
  induction k with
  | zero =>
    intro s hE K _
    have hf : ∀ v, vote s v = s v := by
      intro v
      by_contra hne
      have := totalEnergy_flip_lt (torusGraph n) (torusGraph_no_self n) false s v
        (by rw [voteG_torusGraph]; exact hne)
      omega
    rw [tv_frozen s hf]
    positivity
  | succ k ih =>
    intro s hE K hK
    by_cases hA : (active s).Nonempty
    · have runBlock (m M : ℕ) (hM : k * L_blk ≤ M) :
          tvDist n (execProb n p (M+m) s) (fun t => (run (k+1) s t).toReal) ≤
            2 * ((M+m : ℕ) : ℝ) * (N : ℝ)^2 * p^2 +
            2 * (k : ℝ) * (1-p)^L_blk + 2 * (1-p)^m := by
        induction m with
        | zero =>
          rw [pow_zero, mul_one]
          exact (tv_run_le hp0 hp1 _ _ _ _).trans (le_add_of_nonneg_left (by positivity))
        | succ m prev =>
          rw [← Nat.add_assoc]
          refine (bridge_step s hp0 hp1 hA (by positivity) (by positivity) prev ?_).trans_eq ?_
          · intro v hv
            apply ih _ _ _ (by omega)
            have hflip : voteG (torusGraph n) false s v ≠ s v := by
              rw [voteG_torusGraph]
              exact (Finset.mem_filter.mp hv).2
            have hdrop := totalEnergy_flip_lt (torusGraph n) (torusGraph_no_self n) false s v hflip
            rw [voteG_torusGraph] at hdrop
            omega
          · unfold N
            push_cast
            ring
      rw [Nat.succ_mul] at hK
      have ht := runBlock L_blk (K-L_blk) (by omega)
      rw [Nat.sub_add_cancel (by omega : L_blk ≤ K)] at ht
      refine ht.trans_eq ?_
      unfold N
      push_cast
      ring
    · have hf : ∀ v, vote s v = s v := fun v => by
        by_contra h
        exact hA ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v,h⟩⟩
      rw [tv_frozen s hf]
      positivity

/-! ## 5. Exact finite-sum integral identities for `countLaw` and `ratioLaw` -/

lemma pmf_map_toMeasure_eq_sum_dirac {α : Type*} [Fintype α]
    (q : PMF α) (g : α → ℝ) :
    (q.map g).toMeasure = ∑ x : α, q x • Measure.dirac (g x) := by
  classical
  ext S hS
  rw [PMF.toMeasure_apply (p := q.map g) (s := S) hS, Measure.finsetSum_apply]
  simp only [Measure.smul_apply, Measure.dirac_apply' _ hS, smul_eq_mul, Set.indicator, Pi.one_apply,
    mul_ite, mul_one, mul_zero]
  have hsupp : ∀ y ∉ (Finset.univ : Finset α).image g, (if y ∈ S then (q.map g) y else 0) = 0 := by
    intro y hy
    by_cases hys : y ∈ S
    · rw [if_pos hys, PMF.map_apply, tsum_fintype]
      apply Finset.sum_eq_zero
      intro x _
      split_ifs with hx
      · exfalso; exact hy (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, hx.symm⟩)
      · rfl
    · rw [if_neg hys]
  rw [tsum_eq_sum hsupp]
  have hfib :
      ∑ y ∈ (Finset.univ : Finset α).image g, (if y ∈ S then (q.map g) y else 0) =
      ∑ y ∈ (Finset.univ : Finset α).image g,
        ∑ x ∈ Finset.univ.filter (fun x : α => g x = y), (if g x ∈ S then q x else 0) := by
    apply Finset.sum_congr rfl
    intro y _
    by_cases hys : y ∈ S
    · rw [if_pos hys, PMF.map_apply, tsum_fintype]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hgx : g x = y
      · simp [hgx, hys]
      · simp [hgx, Ne.symm hgx]
    · rw [if_neg hys]
      symm
      apply Finset.sum_eq_zero
      intro x hx
      have hgx : g x = y := (Finset.mem_filter.mp hx).2
      simp [hgx, hys]
  rw [hfib, ← Finset.sum_fiberwise_of_maps_to (fun x _ => Finset.mem_image_of_mem g (Finset.mem_univ x))]

lemma pmf_map_toMeasure_integral {α : Type*} [Fintype α]
    (q : PMF α) (g : α → ℝ) (f : ℝ → ℝ) :
    ∫ y, f y ∂(q.map g).toMeasure = ∑ x : α, (q x).toReal * f (g x) := by
  rw [pmf_map_toMeasure_eq_sum_dirac]
  have hint : ∀ x : α, Integrable f (q x • Measure.dirac (g x)) := fun x =>
    (integrable_dirac (by norm_num)).smul_measure (PMF.apply_ne_top q x)
  rw [integral_finsetSum_measure (fun x _ => hint x)]
  apply Finset.sum_congr rfl
  intro x _
  rw [integral_smul_measure, integral_dirac, smul_eq_mul]

/-- Exact finite-sum integral identity for `countLaw n`! -/
lemma integral_countLaw (n : ℕ) (f : ℝ → ℝ) :
    ∫ y, f y ∂countLaw n =
      (Fintype.card (State n) : ℝ)⁻¹ *
        ∑ s : State n, ∑ t : State n,
          (run ((n + 3) ^ 2) s t).toReal * f (ones t : ℝ) := by
  unfold countLaw
  have hrew :
      ((PMF.uniformOfFintype (State n)).bind fun s =>
        (run ((n + 3) ^ 2) s).map (fun t => (ones t : ℝ))) =
      ((PMF.uniformOfFintype (State n)).bind fun s =>
        (run ((n + 3) ^ 2) s).map (fun t => (s, t))).map (fun p => (ones p.2 : ℝ)) := by
    ext y
    simp [PMF.map_bind, PMF.map_comp, Function.comp_def]
  rw [hrew, pmf_map_toMeasure_integral, Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  have hval :
      (((PMF.uniformOfFintype (State n)).bind fun s' =>
          (run ((n + 3) ^ 2) s').map (fun t' => (s', t'))) (s, t)).toReal =
      (Fintype.card (State n) : ℝ)⁻¹ * (run ((n + 3) ^ 2) s t).toReal := by
    rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single s]
    · rw [PMF.uniformOfFintype_apply, PMF.map_apply, tsum_fintype, Finset.sum_eq_single t]
      · simp [ENNReal.toReal_mul, ENNReal.toReal_inv]
      · intro t' _ ht'; simp [Ne.symm ht']
      · simp
    · intro s' _ hs'
      rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_zero]
      · simp
      · intro t' _; simp [Ne.symm hs']
    · simp
  rw [hval, mul_assoc]

/-- Exact finite-sum integral identity for `ratioLaw n`! -/
lemma integral_ratioLaw (n : ℕ) (f : ℝ → ℝ) :
    ∫ y, f y ∂ratioLaw n =
      ((nonemptyStarts n).card : ℝ)⁻¹ *
        ∑ s ∈ nonemptyStarts n, ∑ t : State n,
          (run ((n + 3) ^ 2) s t).toReal * f ((ones t : ℝ) / (ones s : ℝ)) := by
  unfold ratioLaw
  let hne : (nonemptyStarts n).Nonempty := ⟨fun _ => true, by
    simp [nonemptyStarts, ones, Finset.card_pos]⟩
  have hrew :
      ((PMF.uniformOfFinset (nonemptyStarts n) hne).bind fun s =>
        (run ((n + 3) ^ 2) s).map (fun t => (ones t : ℝ) / (ones s : ℝ))) =
      ((PMF.uniformOfFinset (nonemptyStarts n) hne).bind fun s =>
        (run ((n + 3) ^ 2) s).map (fun t => (s, t))).map (fun p => (ones p.2 : ℝ) / (ones p.1 : ℝ)) := by
    ext y
    simp [PMF.map_bind, PMF.map_comp, Function.comp_def]
  rw [hrew, pmf_map_toMeasure_integral, Fintype.sum_prod_type]
  have hterm : ∀ s : State n,
      ∑ t : State n,
        (((PMF.uniformOfFinset (nonemptyStarts n) hne).bind fun s' =>
            (run ((n + 3) ^ 2) s').map (fun t' => (s', t'))) (s, t)).toReal *
          f ((ones t : ℝ) / (ones s : ℝ)) =
      if s ∈ nonemptyStarts n then
        ((nonemptyStarts n).card : ℝ)⁻¹ *
          ∑ t : State n, (run ((n + 3) ^ 2) s t).toReal * f ((ones t : ℝ) / (ones s : ℝ))
      else 0 := by
    intro s
    by_cases hs : s ∈ nonemptyStarts n
    · rw [if_pos hs, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      have hval :
          (((PMF.uniformOfFinset (nonemptyStarts n) hne).bind fun s' =>
              (run ((n + 3) ^ 2) s').map (fun t' => (s', t'))) (s, t)).toReal =
          ((nonemptyStarts n).card : ℝ)⁻¹ * (run ((n + 3) ^ 2) s t).toReal := by
        rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single s]
        · rw [PMF.uniformOfFinset_apply, if_pos hs, PMF.map_apply, tsum_fintype,
              Finset.sum_eq_single t]
          · simp [ENNReal.toReal_mul, ENNReal.toReal_inv]
          · intro t' _ ht'; simp [Ne.symm ht']
          · simp
        · intro s' _ hs'
          rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_zero]
          · simp
          · intro t' _; simp [Ne.symm hs']
        · simp
      rw [hval, mul_assoc]
    · rw [if_neg hs]
      apply Finset.sum_eq_zero
      intro t _
      have hval :
          ((PMF.uniformOfFinset (nonemptyStarts n) hne).bind fun s' =>
              (run ((n + 3) ^ 2) s').map (fun t' => (s', t'))) (s, t) = 0 := by
        rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single s]
        · rw [PMF.uniformOfFinset_apply, if_neg hs, zero_mul]
        · intro s' _ hs'
          rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_zero]
          · simp
          · intro t' _; simp [Ne.symm hs']
        · simp
      simp [hval]
  simp_rw [hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    ← Finset.mul_sum]

end MO270761


/-!
# Shared Locality Interface for `mo-270761` (`R2.H1` & `R2.H2`)

Defines the finite-box local approximation `localFinal`, periodic Chebyshev distance
`torusDist`, product weight `torusWeight`, and the exact exponential locality contract
`LocalApproxSpec` proved by `Locality.lean` and consumed by both `Coupling.lean`/`RatioLaw.lean`
(`R2.H1`) and `MomentsH2.lean` (`R2.H2`).
-/

namespace MO270761

open OMA.S_mo_270761

end MO270761


/-!
# Module 4A: Unconditional Exact Means, Symmetries, Hoeffding Tail, and 6×6 Frozen-Ring Variance Lower Bound

Provides unconditional exact identities and bounds for `mo-270761` (`R2.H1` & `R2.H2`):
1. `torusExp` and `clockExp` expectations + `bridge_tv` limit transfer.
2. Exact bit-flip and translation invariance (`E[I] = E[F] = N / 2`, `E[D] = 0`).
3. Hoeffding / Chernoff exponential tail for initial count `I = ones s`.
4. Unconditional `6 × 6` frozen-ring pairing lower bounds:
   `Var(F) ≥ 2^(-42) * (n + 3)^2` and `Var(D) ≥ 2^(-45) * (n + 3)^2` for all `n ≥ 3`.
-/

namespace MO270761

open MeasureTheory ProbabilityTheory Filter BigOperators
open OMA.S_mo_270761

/-! ## 1. Torus expectation, clock expectation, and `bridge_tv` transfer -/

/-- Exact expectation of `g s t` under uniform `s : State n` and `t ~ run ((n+3)^2) s`. -/
noncomputable def torusExp (n : ℕ) (g : State n → State n → ℝ) : ℝ :=
  (Fintype.card (State n) : ℝ)⁻¹ *
    ∑ s : State n, ∑ t : State n, (run ((n + 3) ^ 2) s t).toReal * g s t

/-- Finite Bernoulli-clock expectation of `g s (execFin (torusGraph n) false s ω)`. -/
noncomputable def clockExp (n : ℕ) (p : ℝ) (K : ℕ) (g : State n → State n → ℝ) : ℝ :=
  (Fintype.card (State n) : ℝ)⁻¹ *
    ∑ s : State n, ∑ ω : Fin K → Site n → Bool,
      clockWeight p K ω * g s (execFin (torusGraph n) false s ω)

lemma clockExp_eq_execProb (n : ℕ) (p : ℝ) (K : ℕ) (g : State n → State n → ℝ) :
    clockExp n p K g =
      (Fintype.card (State n) : ℝ)⁻¹ *
        ∑ s : State n, ∑ t : State n, execProb n p K s t * g s t := by
  unfold clockExp execProb
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  have h1 : ∀ t : State n,
      clockWeight p K ω * (if execFin (torusGraph n) false s ω = t then (1 : ℝ) else 0) * g s t =
      if execFin (torusGraph n) false s ω = t then clockWeight p K ω * g s t else 0 := by
    intro t; split_ifs <;> ring
  simp_rw [h1]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

lemma abs_clockExp_sub_torusExp_le (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (L_blk K : ℕ) (hK : (n + 3) ^ 2 * L_blk ≤ K)
    (g : State n → State n → ℝ) {B : ℝ} (hB : 0 ≤ B) (hg : ∀ s t, |g s t| ≤ B) :
    |clockExp n p K g - torusExp n g| ≤
      B * (2 * (K : ℝ) * (((n + 3) ^ 2 : ℕ) : ℝ) ^ 2 * p ^ 2 +
           2 * (((n + 3) ^ 2 : ℕ) : ℝ) * (1 - p) ^ L_blk) := by
  rw [clockExp_eq_execProb, torusExp, ← mul_sub, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)), ← Finset.sum_sub_distrib]
  have hcard_pos : (0 : ℝ) < (Fintype.card (State n) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := State n)
  have hrow : ∀ s : State n,
      |∑ t : State n, execProb n p K s t * g s t -
       ∑ t : State n, (run ((n + 3) ^ 2) s t).toReal * g s t| ≤
      B * (2 * (K : ℝ) * (((n + 3) ^ 2 : ℕ) : ℝ) ^ 2 * p ^ 2 +
           2 * (((n + 3) ^ 2 : ℕ) : ℝ) * (1 - p) ^ L_blk) := by
    intro s
    rw [← Finset.sum_sub_distrib]
    calc
      |∑ t : State n, (execProb n p K s t * g s t - (run ((n + 3) ^ 2) s t).toReal * g s t)|
          ≤ ∑ t : State n, |execProb n p K s t * g s t - (run ((n + 3) ^ 2) s t).toReal * g s t| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ t : State n, |execProb n p K s t - (run ((n + 3) ^ 2) s t).toReal| * |g s t| := by
            apply Finset.sum_congr rfl; intro t _
            rw [← sub_mul, abs_mul]
      _ ≤ ∑ t : State n, |execProb n p K s t - (run ((n + 3) ^ 2) s t).toReal| * B := by
            apply Finset.sum_le_sum; intro t _
            exact mul_le_mul_of_nonneg_left (hg s t) (abs_nonneg _)
      _ = B * tvDist n (execProb n p K s) (fun t => (run ((n + 3) ^ 2) s t).toReal) := by
            rw [← Finset.sum_mul, mul_comm]; rfl
      _ ≤ B * (2 * (K : ℝ) * (((n + 3) ^ 2 : ℕ) : ℝ) ^ 2 * p ^ 2 +
               2 * (((n + 3) ^ 2 : ℕ) : ℝ) * (1 - p) ^ L_blk) := by
            apply mul_le_mul_of_nonneg_left _ hB
            exact bridge_tv n hp0 hp1 L_blk ((n + 3) ^ 2) s (totalEnergy_torus_le n false s) K hK
  calc
    (Fintype.card (State n) : ℝ)⁻¹ *
        |∑ s : State n, (∑ t : State n, execProb n p K s t * g s t -
          ∑ t : State n, (run ((n + 3) ^ 2) s t).toReal * g s t)|
        ≤ (Fintype.card (State n) : ℝ)⁻¹ *
          ∑ s : State n, |∑ t : State n, execProb n p K s t * g s t -
            ∑ t : State n, (run ((n + 3) ^ 2) s t).toReal * g s t| := by
          apply mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
            (inv_nonneg.mpr hcard_pos.le)
    _ ≤ (Fintype.card (State n) : ℝ)⁻¹ *
          ∑ _s : State n, B * (2 * (K : ℝ) * (((n + 3) ^ 2 : ℕ) : ℝ) ^ 2 * p ^ 2 +
            2 * (((n + 3) ^ 2 : ℕ) : ℝ) * (1 - p) ^ L_blk) := by
          apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun s _ => hrow s))
            (inv_nonneg.mpr hcard_pos.le)
    _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hcard_pos.ne']

lemma one_sub_pow_le_exp {p : ℝ} (_hp0 : 0 ≤ p) (hp1 : p ≤ 1) (L : ℕ) :
    (1 - p) ^ L ≤ Real.exp (-(L : ℝ) * p) := by
  calc
    (1 - p) ^ L ≤ (Real.exp (-p)) ^ L := by
      apply pow_le_pow_left₀ (by linarith)
      linarith [Real.add_one_le_exp (-p)]
    _ = Real.exp ((L : ℝ) * (-p)) := (Real.exp_nat_mul (-p) L).symm
    _ = Real.exp (-(L : ℝ) * p) := by ring_nf

/-- For any torus size `n`, thresholds `p₀ > 0, T₀ > 0`, and tolerance `δ > 0`,
there exist `(p, L_blk, K)` with `0 < p ≤ min p₀ 1`, `T₀ ≤ K * p`, `(n+3)^2 * L_blk ≤ K`,
bridge TV error `≤ δ`, and `(1 - p)^K ≤ δ`. -/
lemma exists_bridge_params (n : ℕ) {p₀ T₀ δ : ℝ}
    (hp₀ : 0 < p₀) (hT₀ : 0 < T₀) (hδ : 0 < δ) :
    ∃ (p : ℝ) (L_blk K : ℕ),
      0 < p ∧ p ≤ p₀ ∧ p ≤ 1 ∧ T₀ ≤ (K : ℝ) * p ∧ (n + 3) ^ 2 * L_blk ≤ K ∧
      2 * (K : ℝ) * (((n + 3) ^ 2 : ℕ) : ℝ) ^ 2 * p ^ 2 +
        2 * (((n + 3) ^ 2 : ℕ) : ℝ) * (1 - p) ^ L_blk ≤ δ ∧
      (1 - p) ^ K ≤ δ := by
  let N : ℕ := (n + 3) ^ 2
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  let T_blk : ℝ := max 1 (max (Real.log (4 * (N : ℝ) / δ)) (Real.log (1 / δ)))
  have hTblk_pos : 0 < T_blk := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let T_tot : ℝ := max T₀ ((N : ℝ) * T_blk)
  have hTtot_pos : 0 < T_tot := lt_of_lt_of_le hT₀ (le_max_left _ _)
  let p' : ℝ := min (min p₀ 1) (δ / (4 * (T_tot + (N : ℝ)) * (N : ℝ) ^ 2))
  have hp'_pos : 0 < p' := by apply lt_min (lt_min hp₀ zero_lt_one); positivity
  have hp'_le_p0 : p' ≤ p₀ := le_trans (min_le_left _ _) (min_le_left _ _)
  have hp'_le_1 : p' ≤ 1 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hp'_small : p' ≤ δ / (4 * (T_tot + (N : ℝ)) * (N : ℝ) ^ 2) := min_le_right _ _
  let L' : ℕ := Nat.ceil (T_blk / p')
  let K' : ℕ := max (N * L') (Nat.ceil (T_tot / p'))
  have hL'_ge : T_blk ≤ (L' : ℝ) * p' := (div_le_iff₀ hp'_pos).mp (Nat.le_ceil _)
  have hL'_le : (L' : ℝ) * p' ≤ T_blk + p' := by
    have hlt : (L' : ℝ) < T_blk / p' + 1 := Nat.ceil_lt_add_one (by positivity)
    have hm := mul_le_mul_of_nonneg_right hlt.le hp'_pos.le
    rw [add_mul, div_mul_cancel₀ _ hp'_pos.ne', one_mul] at hm
    exact hm
  have hK'_ge_NL : N * L' ≤ K' := le_max_left _ _
  have hK'_ge_T : T_tot ≤ (K' : ℝ) * p' := by
    have h1 : (Nat.ceil (T_tot / p') : ℝ) ≤ (K' : ℝ) := by exact_mod_cast le_max_right (N * L') _
    exact (div_le_iff₀ hp'_pos).mp (le_trans (Nat.le_ceil _) h1)
  have hK'_le : (K' : ℝ) * p' ≤ T_tot + (N : ℝ) := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
      have : 1 ≤ N := Nat.one_le_pow 2 (n + 3) (by omega)
      exact_mod_cast this
    have h1 : ((N * L' : ℕ) : ℝ) * p' ≤ T_tot + (N : ℝ) := by
      rw [Nat.cast_mul, mul_assoc]
      have hNT : (N : ℝ) * T_blk ≤ T_tot := le_max_right _ _
      nlinarith [hL'_le, hp'_le_1]
    have h2 : (Nat.ceil (T_tot / p') : ℝ) * p' ≤ T_tot + (N : ℝ) := by
      have hlt : (Nat.ceil (T_tot / p') : ℝ) < T_tot / p' + 1 := Nat.ceil_lt_add_one (by positivity)
      have hm := mul_le_mul_of_nonneg_right hlt.le hp'_pos.le
      rw [add_mul, div_mul_cancel₀ _ hp'_pos.ne', one_mul] at hm
      linarith [hp'_le_1, hN1]
    have hKmax : (K' : ℝ) = max ((N * L' : ℕ) : ℝ) (Nat.ceil (T_tot / p') : ℝ) := by
      simp [K', Nat.cast_max]
    rw [hKmax, max_mul_of_nonneg _ _ hp'_pos.le]
    exact max_le h1 h2
  have hterm1 : 2 * (K' : ℝ) * (N : ℝ) ^ 2 * p' ^ 2 ≤ δ / 2 := by
    have h1 : 2 * (K' : ℝ) * (N : ℝ) ^ 2 * p' ^ 2 = 2 * ((K' : ℝ) * p') * (N : ℝ) ^ 2 * p' := by ring
    rw [h1]
    calc
      2 * ((K' : ℝ) * p') * (N : ℝ) ^ 2 * p'
          ≤ 2 * (T_tot + (N : ℝ)) * (N : ℝ) ^ 2 * (δ / (4 * (T_tot + (N : ℝ)) * (N : ℝ) ^ 2)) := by
            have hnn1 : 0 ≤ 2 * (T_tot + (N : ℝ)) * (N : ℝ) ^ 2 := by positivity
            have hnn2 : 0 ≤ (K' : ℝ) * p' := by positivity
            gcongr
      _ = δ / 2 := by
            have hden : 4 * (T_tot + (N : ℝ)) * (N : ℝ) ^ 2 ≠ 0 := by positivity
            field_simp [hden]
            ring
  have hterm2 : 2 * (N : ℝ) * (1 - p') ^ L' ≤ δ / 2 := by
    have hexp : (1 - p') ^ L' ≤ Real.exp (-T_blk) := by
      refine (one_sub_pow_le_exp hp'_pos.le hp'_le_1 L').trans ?_
      exact Real.exp_le_exp.mpr (by linarith)
    have hlog : Real.log (4 * (N : ℝ) / δ) ≤ T_blk :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    have hexp2 : Real.exp (-T_blk) ≤ δ / (4 * (N : ℝ)) := by
      rw [Real.exp_neg]
      have hpos : 0 < 4 * (N : ℝ) / δ := by positivity
      have hle : 4 * (N : ℝ) / δ ≤ Real.exp T_blk := by
        rw [← Real.exp_log hpos]
        exact Real.exp_le_exp.mpr hlog
      have hinv := inv_anti₀ hpos hle
      simpa [inv_div] using hinv
    calc
      2 * (N : ℝ) * (1 - p') ^ L'
          ≤ 2 * (N : ℝ) * (δ / (4 * (N : ℝ))) := by
            exact mul_le_mul_of_nonneg_left (hexp.trans hexp2) (by positivity)
      _ = δ / 2 := by field_simp [hN_pos.ne']; ring
  have hterm3 : (1 - p') ^ K' ≤ δ := by
    have hKL : L' ≤ K' := le_trans (Nat.le_mul_of_pos_left L' (by dsimp [N]; positivity)) hK'_ge_NL
    have hexp : (1 - p') ^ K' ≤ Real.exp (-T_blk) := by
      refine (pow_le_pow_of_le_one (by linarith) (by linarith) hKL).trans ?_
      exact (one_sub_pow_le_exp hp'_pos.le hp'_le_1 L').trans (Real.exp_le_exp.mpr (by linarith))
    have hlog : Real.log (1 / δ) ≤ T_blk := le_trans (le_max_right _ _) (le_max_right _ _)
    have hle : 1 / δ ≤ Real.exp T_blk := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < 1 / δ)]
      exact Real.exp_le_exp.mpr hlog
    have hinv := inv_anti₀ (by positivity : (0 : ℝ) < 1 / δ) hle
    rw [Real.exp_neg] at hexp
    simpa [one_div, inv_inv] using hexp.trans hinv
  exact ⟨p', L', K', hp'_pos, hp'_le_p0, hp'_le_1, le_trans (le_max_left _ _) hK'_ge_T,
    hK'_ge_NL, by linarith, hterm3⟩

/-- Limit transfer helper: if `clockExp n p K g ≤ M + δ` holds for arbitrarily small `p` and large `K`,
then `torusExp n g ≤ M`. -/
lemma torusExp_le_of_clockExp (n : ℕ) (g : State n → State n → ℝ) (M : ℝ)
    (h : ∀ δ : ℝ, 0 < δ → ∃ (p : ℝ) (L_blk K : ℕ),
      0 ≤ p ∧ p ≤ 1 ∧ (n + 3) ^ 2 * L_blk ≤ K ∧
      2 * (K : ℝ) * (((n + 3) ^ 2 : ℕ) : ℝ) ^ 2 * p ^ 2 +
        2 * (((n + 3) ^ 2 : ℕ) : ℝ) * (1 - p) ^ L_blk ≤ δ ∧
      clockExp n p K g ≤ M + δ) :
    torusExp n g ≤ M := by
  -- Bound `|g s t| ≤ B` on the finite type `State n × State n`
  let B : ℝ := (∑ s : State n, ∑ t : State n, |g s t|) + 1
  have hB : 0 < B := by
    have : 0 ≤ ∑ s : State n, ∑ t : State n, |g s t| :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
    linarith
  have hg : ∀ s t, |g s t| ≤ B := fun s t => by
    have h1 : |g s t| ≤ ∑ t' : State n, |g s t'| :=
      Finset.single_le_sum (f := fun t' => |g s t'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ t)
    have h2 : ∑ t' : State n, |g s t'| ≤ ∑ s' : State n, ∑ t' : State n, |g s' t'| :=
      Finset.single_le_sum (f := fun s' => ∑ t' : State n, |g s' t'|)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Finset.mem_univ s)
    linarith
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ : ℝ := ε / (B + 1)
  have hδ : 0 < δ := by positivity
  obtain ⟨p, L_blk, K, hp0, hp1, hK, htv, hclk⟩ := h δ hδ
  have hdiff := abs_clockExp_sub_torusExp_le n hp0 hp1 L_blk K hK g hB.le hg
  have h1 : torusExp n g - clockExp n p K g ≤ B * δ := by
    have := (abs_le.mp hdiff).1
    have hmul := mul_le_mul_of_nonneg_left htv hB.le
    linarith
  have h2 : B * δ + δ = ε := by
    dsimp [δ]; field_simp [(by linarith : B + 1 ≠ 0)]
  linarith

/-! ## 2. Exact Bit-Flip and Translation Symmetries, and Exact Means -/

lemma voteG_torus_ext_indep (n : ℕ) (e₁ e₂ : Bool) (s : State n) (v : Site n) :
    voteG (torusGraph n) e₁ s v = voteG (torusGraph n) e₂ s v := by
  rw [voteG_torusGraph, voteG_torusGraph]

lemma stepClocks_torus_ext_indep (n : ℕ) (e₁ e₂ : Bool) (s r : State n) :
    stepClocks (torusGraph n) e₁ s r = stepClocks (torusGraph n) e₂ s r := by
  ext v; unfold stepClocks; rw [voteG_torus_ext_indep n e₁ e₂ s v]

lemma execList_torus_ext_indep (n : ℕ) (e₁ e₂ : Bool) (s : State n) (rs : List (State n)) :
    execList (torusGraph n) e₁ s rs = execList (torusGraph n) e₂ s rs := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih =>
    simp only [execList, stepClocks_torus_ext_indep n e₁ e₂ s r]
    exact ih _

lemma execFin_torus_not (n : ℕ) (s : State n) {K : ℕ} (ω : Fin K → Site n → Bool) :
    execFin (torusGraph n) false (fun v => !s v) ω =
      fun v => !execFin (torusGraph n) false s ω v := by
  ext v
  unfold execFin
  rw [execList_torus_ext_indep n false (!false) (fun v => !s v)]
  exact execList_not (torusGraph n) false s (List.ofFn ω) v

lemma clockExp_flip (n : ℕ) (p : ℝ) (K : ℕ) (g : State n → State n → ℝ) :
    clockExp n p K (fun s t => g (fun v => !s v) (fun v => !t v)) = clockExp n p K g := by
  unfold clockExp
  congr 1
  let e : State n ≃ State n :=
    { toFun := fun s v => !s v
      invFun := fun s v => !s v
      left_inv := fun s => by ext v; simp
      right_inv := fun s => by ext v; simp }
  rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro ω _
  dsimp [e]
  rw [execFin_torus_not]
  have hnn : (fun v => !(!s v)) = s := by ext v; simp
  have hnn2 : (fun v => !(!execFin (torusGraph n) false s ω v)) = execFin (torusGraph n) false s ω := by
    ext v; simp
  rw [hnn, hnn2]

lemma torusExp_flip (n : ℕ) (g : State n → State n → ℝ) :
    torusExp n (fun s t => g (fun v => !s v) (fun v => !t v)) = torusExp n g := by
  have hle : ∀ h : State n → State n → ℝ,
      torusExp n (fun s t => h (fun v => !s v) (fun v => !t v)) ≤ torusExp n h := by
    intro h
    apply torusExp_le_of_clockExp n _ (torusExp n h)
    intro δ hδ
    let B : ℝ := (∑ s : State n, ∑ t : State n, |h s t|) + 1
    have hB : 0 < B := by
      have : 0 ≤ ∑ s : State n, ∑ t : State n, |h s t| :=
        Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
      linarith
    have hh : ∀ s t, |h s t| ≤ B := fun s t => by
      have h1 : |h s t| ≤ ∑ t' : State n, |h s t'| :=
        Finset.single_le_sum (f := fun t' => |h s t'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ t)
      have h2 : ∑ t' : State n, |h s t'| ≤ ∑ s' : State n, ∑ t' : State n, |h s' t'| :=
        Finset.single_le_sum (f := fun s' => ∑ t' : State n, |h s' t'|)
          (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Finset.mem_univ s)
      linarith
    let δ' : ℝ := min δ (δ / B)
    have hδ' : 0 < δ' := lt_min hδ (by positivity)
    obtain ⟨p, L_blk, K, hp0, _, hp1, _, hK, htv, _⟩ :=
      exists_bridge_params n zero_lt_one zero_lt_one hδ'
    refine ⟨p, L_blk, K, hp0.le, hp1, hK, htv.trans (min_le_left _ _), ?_⟩
    rw [clockExp_flip]
    have hdiff := abs_clockExp_sub_torusExp_le n hp0.le hp1 L_blk K hK h hB.le hh
    have h2 : clockExp n p K h - torusExp n h ≤ B * δ' :=
      (abs_le.mp hdiff).2.trans (mul_le_mul_of_nonneg_left htv hB.le)
    have h3 : B * δ' ≤ δ := by
      calc B * δ' ≤ B * (δ / B) := mul_le_mul_of_nonneg_left (min_le_right _ _) hB.le
        _ = δ := mul_div_cancel₀ δ hB.ne'
    linarith
  apply le_antisymm (hle g)
  have h2 := hle (fun s t => g (fun v => !s v) (fun v => !t v))
  have hsimp : (fun s t : State n => g (fun v => !(!s v)) (fun v => !(!t v))) = g := by
    ext s t; simp
  rw [hsimp] at h2
  exact h2

/-- Shift a torus configuration by `a : Site n`. -/
def shiftState {n : ℕ} (a : Site n) (s : State n) : State n :=
  fun v => s (v.1 + a.1, v.2 + a.2)

lemma stepClocks_torus_shift (n : ℕ) (a : Site n) (s r : State n) :
    stepClocks (torusGraph n) false (shiftState a s) (shiftState a r) =
      shiftState a (stepClocks (torusGraph n) false s r) := by
  ext ⟨i, j⟩
  dsimp only [stepClocks, shiftState]
  rw [voteG_torusGraph, voteG_torusGraph]
  unfold vote
  simp only [shiftState, add_assoc, add_comm, add_left_comm, sub_eq_add_neg]

lemma execList_torus_shift (n : ℕ) (a : Site n) (s : State n) (rs : List (State n)) :
    execList (torusGraph n) false (shiftState a s) (rs.map (shiftState a)) =
      shiftState a (execList (torusGraph n) false s rs) := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, execList, stepClocks_torus_shift]
    exact ih _

lemma bernWeight_shift (n : ℕ) (a : Site n) (p : ℝ) (r : State n) :
    bernWeight p (shiftState a r) = bernWeight p r := by
  unfold bernWeight shiftState
  let e : Site n ≃ Site n :=
    { toFun := fun v => (v.1 + a.1, v.2 + a.2)
      invFun := fun v => (v.1 - a.1, v.2 - a.2)
      left_inv := fun ⟨i, j⟩ => by simp
      right_inv := fun ⟨i, j⟩ => by simp }
  exact Equiv.prod_comp e (fun v => if r v then p else 1 - p)

lemma clockExp_shift (n : ℕ) (a : Site n) (p : ℝ) (K : ℕ) (g : State n → State n → ℝ) :
    clockExp n p K (fun s t => g (shiftState a s) (shiftState a t)) = clockExp n p K g := by
  unfold clockExp
  congr 1
  let eS : State n ≃ State n :=
    { toFun := shiftState a
      invFun := shiftState (-a.1, -a.2)
      left_inv := fun s => by ext ⟨i, j⟩; simp [shiftState]
      right_inv := fun s => by ext ⟨i, j⟩; simp [shiftState] }
  let eW : (Fin K → Site n → Bool) ≃ (Fin K → Site n → Bool) :=
    { toFun := fun ω k => shiftState a (ω k)
      invFun := fun ω k => shiftState (-a.1, -a.2) (ω k)
      left_inv := fun ω => by ext k ⟨i, j⟩; simp [shiftState]
      right_inv := fun ω => by ext k ⟨i, j⟩; simp [shiftState] }
  rw [← Equiv.sum_comp eS.symm]
  apply Finset.sum_congr rfl
  intro s _
  rw [← Equiv.sum_comp eW.symm]
  apply Finset.sum_congr rfl
  intro ω _
  have hcw : clockWeight p K (eW.symm ω) = clockWeight p K ω := by
    unfold clockWeight
    apply Finset.prod_congr rfl
    intro k _
    exact bernWeight_shift n (-a.1, -a.2) p (ω k)
  have hex : execFin (torusGraph n) false (eS.symm s) (eW.symm ω) =
      eS.symm (execFin (torusGraph n) false s ω) := by
    unfold execFin
    have hlist : List.ofFn (eW.symm ω) = (List.ofFn ω).map (shiftState (-a.1, -a.2)) := by
      simp [eW, List.map_ofFn, Function.comp_def]
    rw [hlist]
    exact execList_torus_shift n (-a.1, -a.2) s (List.ofFn ω)
  dsimp only
  rw [hcw, hex]
  have hs1 : shiftState a (eS.symm s) = s := eS.apply_symm_apply s
  have hs2 : shiftState a (eS.symm (execFin (torusGraph n) false s ω)) =
      execFin (torusGraph n) false s ω := eS.apply_symm_apply _
  rw [hs1, hs2]

lemma torusExp_shift (n : ℕ) (a : Site n) (g : State n → State n → ℝ) :
    torusExp n (fun s t => g (shiftState a s) (shiftState a t)) = torusExp n g := by
  have hle : ∀ (a : Site n) (h : State n → State n → ℝ),
      torusExp n (fun s t => h (shiftState a s) (shiftState a t)) ≤ torusExp n h := by
    intro a h
    apply torusExp_le_of_clockExp n _ (torusExp n h)
    intro δ hδ
    let B : ℝ := (∑ s : State n, ∑ t : State n, |h s t|) + 1
    have hB : 0 < B := by
      have : 0 ≤ ∑ s : State n, ∑ t : State n, |h s t| :=
        Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
      linarith
    have hh : ∀ s t, |h s t| ≤ B := fun s t => by
      have h1 : |h s t| ≤ ∑ t' : State n, |h s t'| :=
        Finset.single_le_sum (f := fun t' => |h s t'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ t)
      have h2 : ∑ t' : State n, |h s t'| ≤ ∑ s' : State n, ∑ t' : State n, |h s' t'| :=
        Finset.single_le_sum (f := fun s' => ∑ t' : State n, |h s' t'|)
          (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Finset.mem_univ s)
      linarith
    let δ' : ℝ := min δ (δ / B)
    have hδ' : 0 < δ' := lt_min hδ (by positivity)
    obtain ⟨p, L_blk, K, hp0, _, hp1, _, hK, htv, _⟩ :=
      exists_bridge_params n zero_lt_one zero_lt_one hδ'
    refine ⟨p, L_blk, K, hp0.le, hp1, hK, htv.trans (min_le_left _ _), ?_⟩
    rw [clockExp_shift]
    have hdiff := abs_clockExp_sub_torusExp_le n hp0.le hp1 L_blk K hK h hB.le hh
    have h2 : clockExp n p K h - torusExp n h ≤ B * δ' :=
      (abs_le.mp hdiff).2.trans (mul_le_mul_of_nonneg_left htv hB.le)
    have h3 : B * δ' ≤ δ := by
      calc B * δ' ≤ B * (δ / B) := mul_le_mul_of_nonneg_left (min_le_right _ _) hB.le
        _ = δ := mul_div_cancel₀ δ hB.ne'
    linarith
  apply le_antisymm (hle a g)
  have h2 := hle (-a.1, -a.2) (fun s t => g (shiftState a s) (shiftState a t))
  have hsimp : (fun s t : State n =>
      g (shiftState a (shiftState (-a.1, -a.2) s)) (shiftState a (shiftState (-a.1, -a.2) t))) = g := by
    ext s t
    have hst : ∀ u : State n, shiftState a (shiftState (-a.1, -a.2) u) = u := fun u => by
      ext ⟨i, j⟩; simp [shiftState]
    rw [hst s, hst t]
  rw [hsimp] at h2
  exact h2

lemma torusExp_const (n : ℕ) (c : ℝ) : torusExp n (fun _ _ => c) = c := by
  unfold torusExp
  have hrun_sum : ∀ s : State n, ∑ t : State n, (run ((n + 3) ^ 2) s t).toReal = 1 := by
    intro s
    have hts := (run ((n + 3) ^ 2) s).tsum_coe
    rw [tsum_fintype] at hts
    rw [← ENNReal.toReal_sum (fun t _ => PMF.apply_ne_top _ t), hts, ENNReal.toReal_one]
  have hinner : ∀ s : State n, ∑ t : State n, (run ((n + 3) ^ 2) s t).toReal * c = c := fun s => by
    rw [← Finset.sum_mul, hrun_sum s, one_mul]
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card (State n) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := State n)
  exact inv_mul_cancel_left₀ hcard c

lemma torusExp_add (n : ℕ) (g₁ g₂ : State n → State n → ℝ) :
    torusExp n (fun s t => g₁ s t + g₂ s t) = torusExp n g₁ + torusExp n g₂ := by
  unfold torusExp
  simp_rw [mul_add, Finset.sum_add_distrib, mul_add]

lemma torusExp_sub (n : ℕ) (g₁ g₂ : State n → State n → ℝ) :
    torusExp n (fun s t => g₁ s t - g₂ s t) = torusExp n g₁ - torusExp n g₂ := by
  unfold torusExp
  simp_rw [mul_sub, Finset.sum_sub_distrib, mul_sub]

lemma torusExp_neg (n : ℕ) (g : State n → State n → ℝ) :
    torusExp n (fun s t => -g s t) = -torusExp n g := by
  unfold torusExp
  simp_rw [mul_neg, Finset.sum_neg_distrib, mul_neg]

lemma torusExp_antisym_eq_zero (n : ℕ) (g : State n → State n → ℝ)
    (hg : ∀ s t, g (fun v => !s v) (fun v => !t v) = -g s t) :
    torusExp n g = 0 := by
  have h := torusExp_flip n g
  simp_rw [hg] at h
  rw [torusExp_neg] at h
  linarith

lemma ones_not (n : ℕ) (s : State n) :
    ones (fun v => !s v) + ones s = (n + 3) ^ 2 := by
  unfold ones
  have h1 : Finset.univ.filter (fun v : Site n => (fun v => !s v) v = true) =
      Finset.univ.filter (fun v : Site n => ¬ (s v = true)) := by
    ext v; dsimp; cases s v <;> simp
  rw [h1, add_comm]
  have hdisj : Disjoint (Finset.univ.filter (fun v : Site n => s v = true))
      (Finset.univ.filter (fun v : Site n => ¬ (s v = true))) :=
    Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
  rw [← Finset.card_union_of_disjoint hdisj]
  have hunion : Finset.univ.filter (fun v : Site n => s v = true) ∪
      Finset.univ.filter (fun v : Site n => ¬ (s v = true)) = Finset.univ := by
    ext v; simp
  rw [hunion]
  simp [Site, Fintype.card_prod, Fintype.card_fin, sq]

lemma torusExp_ones_final (n : ℕ) :
    torusExp n (fun _ t => (ones t : ℝ)) = ((n + 3) ^ 2 : ℝ) / 2 := by
  have h := torusExp_antisym_eq_zero n (fun _ t => (ones t : ℝ) - ((n + 3) ^ 2 : ℝ) / 2) (by
    intro _ t
    have hnot : (ones (fun v => !t v) : ℝ) + (ones t : ℝ) = ((n + 3) ^ 2 : ℝ) := by
      exact_mod_cast ones_not n t
    linarith)
  rw [torusExp_sub, torusExp_const] at h
  linarith

lemma torusExp_ones_init (n : ℕ) :
    torusExp n (fun s _ => (ones s : ℝ)) = ((n + 3) ^ 2 : ℝ) / 2 := by
  have h := torusExp_antisym_eq_zero n (fun s _ => (ones s : ℝ) - ((n + 3) ^ 2 : ℝ) / 2) (by
    intro s _
    have hnot : (ones (fun v => !s v) : ℝ) + (ones s : ℝ) = ((n + 3) ^ 2 : ℝ) := by
      exact_mod_cast ones_not n s
    linarith)
  rw [torusExp_sub, torusExp_const] at h
  linarith

lemma torusExp_diff_eq_zero (n : ℕ) :
    torusExp n (fun s t => (ones t : ℝ) - (ones s : ℝ)) = 0 := by
  rw [torusExp_sub, torusExp_ones_final, torusExp_ones_init, sub_self]

lemma integral_countLaw_id (n : ℕ) :
    ∫ y : ℝ, y ∂countLaw n = ((n + 3) ^ 2 : ℝ) / 2 := by
  rw [integral_countLaw]
  exact torusExp_ones_final n

/-! ## 3. Hoeffding / Chernoff exponential tail for initial count `I = ones s` -/

lemma mgf_ones (n : ℕ) (lam : ℝ) :
    (Fintype.card (State n) : ℝ)⁻¹ *
      ∑ s : State n, Real.exp (lam * (2 * (ones s : ℝ) - ((n + 3) ^ 2 : ℝ))) =
    (Real.cosh lam) ^ ((n + 3) ^ 2) := by
  have hN : Fintype.card (Site n) = (n + 3) ^ 2 := by
    simp [Site, Fintype.card_prod, Fintype.card_fin, sq]
  have hcard : (Fintype.card (State n) : ℝ) = (2 : ℝ) ^ ((n + 3) ^ 2) := by
    rw [Fintype.card_fun, Fintype.card_bool, hN]; norm_cast
  have hexp_s : ∀ s : State n,
      Real.exp (lam * (2 * (ones s : ℝ) - ((n + 3) ^ 2 : ℝ))) =
      ∏ v : Site n, Real.exp (if s v = true then lam else -lam) := by
    intro s
    rw [← Real.exp_sum]
    congr 1
    have hsum : ∑ v : Site n, (if s v = true then lam else -lam) =
        lam * (2 * (ones s : ℝ) - (Fintype.card (Site n) : ℝ)) := by
      have hite : ∀ v : Site n, (if s v = true then lam else -lam) =
          lam * (2 * (if s v = true then (1 : ℝ) else 0) - 1) := by
        intro v; split_ifs <;> ring
      simp_rw [hite, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp [ones, Finset.sum_boole]
    rw [hsum, hN]
    norm_cast
  simp_rw [hexp_s]
  rw [← Fintype.prod_sum (fun (_ : Site n) (b : Bool) => Real.exp (if b = true then lam else -lam))]
  have hpair : ∑ b : Bool, Real.exp (if b = true then lam else -lam) = 2 * Real.cosh lam := by
    rw [Fintype.sum_bool, Real.cosh_eq]
    simp; ring
  simp_rw [hpair, Finset.prod_const, Finset.card_univ, hN, mul_pow, hcard]
  have h2 : (2 : ℝ) ^ ((n + 3) ^ 2) ≠ 0 := by positivity
  exact inv_mul_cancel_left₀ h2 _

/-- Two-sided Hoeffding inequality for `I = ones s` under uniform `s : State n`. -/
theorem hoeffding_ones (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (Fintype.card (State n) : ℝ)⁻¹ *
      ∑ s : State n, (if t ≤ |(ones s : ℝ) - ((n + 3) ^ 2 : ℝ) / 2| then (1 : ℝ) else 0) ≤
    2 * Real.exp (-2 * t ^ 2 / ((n + 3) ^ 2 : ℝ)) := by
  let N : ℝ := ((n + 3) ^ 2 : ℝ)
  have hN : 0 < N := by positivity
  let lam : ℝ := 2 * t / N
  have hlam : 0 ≤ lam := by positivity
  have hcard_nn : 0 ≤ (Fintype.card (State n) : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hupper : ∀ s : State n,
      (if t ≤ |(ones s : ℝ) - N / 2| then (1 : ℝ) else 0) ≤
      Real.exp (-(2 * lam * t)) *
        (Real.exp (lam * (2 * (ones s : ℝ) - N)) + Real.exp ((-lam) * (2 * (ones s : ℝ) - N))) := by
    intro s
    split_ifs with h
    · rw [le_abs] at h
      rcases h with h1 | h2
      · have hge : 1 ≤ Real.exp (-(2 * lam * t)) * Real.exp (lam * (2 * (ones s : ℝ) - N)) := by
          rw [← Real.exp_add]
          exact Real.one_le_exp (by nlinarith)
        have hpos : 0 ≤ Real.exp (-(2 * lam * t)) * Real.exp ((-lam) * (2 * (ones s : ℝ) - N)) := by
          positivity
        linarith
      · have hge : 1 ≤ Real.exp (-(2 * lam * t)) * Real.exp ((-lam) * (2 * (ones s : ℝ) - N)) := by
          rw [← Real.exp_add]
          exact Real.one_le_exp (by nlinarith)
        have hpos : 0 ≤ Real.exp (-(2 * lam * t)) * Real.exp (lam * (2 * (ones s : ℝ) - N)) := by
          positivity
        linarith
    · positivity
  calc
    (Fintype.card (State n) : ℝ)⁻¹ *
        ∑ s : State n, (if t ≤ |(ones s : ℝ) - N / 2| then (1 : ℝ) else 0)
        ≤ (Fintype.card (State n) : ℝ)⁻¹ *
          ∑ s : State n, Real.exp (-(2 * lam * t)) *
            (Real.exp (lam * (2 * (ones s : ℝ) - N)) + Real.exp ((-lam) * (2 * (ones s : ℝ) - N))) := by
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun s _ => hupper s)) hcard_nn
    _ = Real.exp (-(2 * lam * t)) *
          ((Fintype.card (State n) : ℝ)⁻¹ * ∑ s : State n, Real.exp (lam * (2 * (ones s : ℝ) - N)) +
           (Fintype.card (State n) : ℝ)⁻¹ * ∑ s : State n, Real.exp ((-lam) * (2 * (ones s : ℝ) - N))) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]; ring
    _ = Real.exp (-(2 * lam * t)) * ((Real.cosh lam) ^ ((n + 3) ^ 2) + (Real.cosh (-lam)) ^ ((n + 3) ^ 2)) := by
          rw [mgf_ones n lam, mgf_ones n (-lam)]
    _ = 2 * (Real.exp (-(2 * lam * t)) * (Real.cosh lam) ^ ((n + 3) ^ 2)) := by
          rw [Real.cosh_neg]; ring
    _ ≤ 2 * (Real.exp (-(2 * lam * t)) * (Real.exp (lam ^ 2 / 2)) ^ ((n + 3) ^ 2)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          exact pow_le_pow_left₀ (Real.cosh_pos lam).le (Real.cosh_le_exp_half_sq lam) _
    _ = 2 * Real.exp (-2 * t ^ 2 / N) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          congr 2
          have hNcast : (((n + 3) ^ 2 : ℕ) : ℝ) = N := by simp [N]
          rw [hNcast]
          dsimp [lam]
          field_simp [hN.ne']
          ring

/-- Specialization of `hoeffding_ones` at `t = m * √m` (`m = n + 3`): tail `≤ 2 * exp (-2 * m)`. -/
theorem hoeffding_ones_sqrt (n : ℕ) :
    (Fintype.card (State n) : ℝ)⁻¹ *
      ∑ s : State n,
        (if ((n + 3 : ℝ) * Real.sqrt (n + 3 : ℝ)) ≤ |(ones s : ℝ) - ((n + 3) ^ 2 : ℝ) / 2|
         then (1 : ℝ) else 0) ≤
    2 * Real.exp (-2 * (n + 3 : ℝ)) := by
  have hm : (0 : ℝ) ≤ (n + 3 : ℝ) := by positivity
  have hm_pos : (0 : ℝ) < (n + 3 : ℝ) := by positivity
  have h := hoeffding_ones n (t := (n + 3 : ℝ) * Real.sqrt (n + 3 : ℝ)) (by positivity)
  refine h.trans_eq ?_
  congr 2
  rw [mul_pow, Real.sq_sqrt hm]
  field_simp [hm_pos.ne']

/-- Specialization of `hoeffding_ones` at `t = N / 4` (for `I ≤ N / 4` in `H2`): tail `≤ 2 * exp (-N / 8)`. -/
theorem hoeffding_ones_quarter (n : ℕ) :
    (Fintype.card (State n) : ℝ)⁻¹ *
      ∑ s : State n, (if (ones s : ℝ) ≤ ((n + 3) ^ 2 : ℝ) / 4 then (1 : ℝ) else 0) ≤
    2 * Real.exp (-((n + 3) ^ 2 : ℝ) / 8) := by
  let N : ℝ := ((n + 3) ^ 2 : ℝ)
  have hN : 0 < N := by positivity
  have hsub : ∀ s : State n,
      (if (ones s : ℝ) ≤ N / 4 then (1 : ℝ) else 0) ≤
      (if N / 4 ≤ |(ones s : ℝ) - N / 2| then (1 : ℝ) else 0) := by
    intro s
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; apply h2
      rw [le_abs]; right; linarith
    · exact zero_le_one
    · exact le_rfl
  calc
    (Fintype.card (State n) : ℝ)⁻¹ *
        ∑ s : State n, (if (ones s : ℝ) ≤ N / 4 then (1 : ℝ) else 0)
        ≤ (Fintype.card (State n) : ℝ)⁻¹ *
          ∑ s : State n, (if N / 4 ≤ |(ones s : ℝ) - N / 2| then (1 : ℝ) else 0) := by
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun s _ => hsub s))
            (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ ≤ 2 * Real.exp (-2 * (N / 4) ^ 2 / N) := hoeffding_ones n (by positivity)
    _ = 2 * Real.exp (-N / 8) := by congr 2; field_simp [hN.ne']; ring

/-! ## 4. Unconditional 6×6 Frozen-Ring Pairing Variance Lower Bound -/

-- Condition on the first bit. The two continuations have centers c and
-- c + Δ 0, and the same remaining squared increments.
private lemma bit_moment (n : ℕ) (c : ℝ) (Δ : Fin n → ℝ) :
    (∑ ε : Fin n → Bool, (c + ∑ i, if ε i then Δ i else 0)^2) =
      (2:ℝ)^n * ((c + (∑ i, Δ i)/2)^2 + 1/4 * ∑ i, (Δ i)^2) := by
  induction n generalizing c with
  | zero => simp
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Bool)), Fintype.sum_prod_type,
      Fintype.sum_bool]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Bool.false_eq_true, ↓reduceIte, zero_add, ← add_assoc]
    rw [ih (c + Δ 0) (fun i => Δ i.succ), ih c (fun i => Δ i.succ), pow_succ]
    ring

lemma rademacher_sq_sum_ge {α : Type*} [DecidableEq α] (A : Finset α) (c : ℝ) (Δ : α → ℝ) :
    (2 : ℝ) ^ A.card * ((1 / 4 : ℝ) * ∑ b ∈ A, (Δ b) ^ 2) ≤
      ∑ ε : {b // b ∈ A} → Bool,
        (c + ∑ b : {b // b ∈ A}, if ε b then Δ b.1 else 0) ^ 2 := by
  let e : Fin A.card ≃ {b // b ∈ A} := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  let d (i) := Δ (e i).1
  have ht : ∑ b ∈ A, Δ b ^ 2 = ∑ i, (d i)^2 := by
    rw [← Finset.sum_coe_sort A, ← Equiv.sum_comp e]
  rw [ht]
  refine le_trans (b := ∑ ε : Fin A.card → Bool, (c + ∑ i, if ε i then d i else 0)^2) ?_ ?_
  · rw [bit_moment]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (by positivity)
  · apply le_of_eq
    refine Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl Bool)) _ _ fun ε => ?_
    congr 2
    exact Fintype.sum_equiv e _ _ fun i => by simp [Equiv.arrowCongr,d]


/-- Embed `6 × 6` block `b : Fin ((n+3)/6) × Fin ((n+3)/6)` and local offset `u : Fin 6 × Fin 6`
into `Site n`. -/
def sqSite (n : ℕ) (b : Fin ((n + 3) / 6) × Fin ((n + 3) / 6)) (u : Fin 6 × Fin 6) : Site n :=
  (⟨6 * b.1.val + u.1.val, by omega⟩, ⟨6 * b.2.val + u.2.val, by omega⟩)

lemma sqSite_injective (n : ℕ) :
    Function.Injective (fun p : (Fin ((n + 3) / 6) × Fin ((n + 3) / 6)) × (Fin 6 × Fin 6) =>
      sqSite n p.1 p.2) := by
  rintro ⟨⟨b1, b2⟩, ⟨u1, u2⟩⟩ ⟨⟨c1, c2⟩, ⟨v1, v2⟩⟩ h
  simp only [sqSite, Prod.mk.injEq, Fin.ext_iff] at h
  have hb1 : b1.val = c1.val := by omega
  have hu1 : u1.val = v1.val := by omega
  have hb2 : b2.val = c2.val := by omega
  have hu2 : u2.val = v2.val := by omega
  exact Prod.ext (Prod.ext (Fin.ext hb1) (Fin.ext hb2)) (Prod.ext (Fin.ext hu1) (Fin.ext hu2))

/-- Boundary ring of a `6 × 6` block (20 sites). -/
def isRing6 (u : Fin 6 × Fin 6) : Bool :=
  decide (u.1.val = 0 ∨ u.1.val = 5 ∨ u.2.val = 0 ∨ u.2.val = 5)

/-- Pattern 0: all 36 sites `false` (permanently frozen). -/
def pat0 : Fin 6 × Fin 6 → Bool := fun _ => false

/-- Pattern F: center `2 × 2` square `{2,3} × {2,3}` is `true`, rest `false` (permanently frozen). -/
def patF : Fin 6 × Fin 6 → Bool := fun u =>
  decide ((u.1.val = 2 ∨ u.1.val = 3) ∧ (u.2.val = 2 ∨ u.2.val = 3))

/-- Pattern D: single `true` at `(2, 2)`, rest `false` (flips to `pat0` on first ring of `(2,2)`). -/
def patD : Fin 6 × Fin 6 → Bool := fun u =>
  decide (u.1.val = 2 ∧ u.2.val = 2)

lemma patF_ne_pat0 : patF ≠ pat0 := by
  intro h
  have := congrFun h (⟨2, by omega⟩, ⟨2, by omega⟩)
  simp [patF, pat0] at this

lemma patD_ne_pat0 : patD ≠ pat0 := by
  intro h
  have := congrFun h (⟨2, by omega⟩, ⟨2, by omega⟩)
  simp [patD, pat0] at this

lemma fin_add_one_val {m : ℕ} [NeZero m] (a : Fin m) (h : a.val + 1 < m) :
    (a + (1 : Fin m)) = ⟨a.val + 1, h⟩ := by
  ext
  change (a.val + 1 % m) % m = a.val + 1
  have hm : 1 < m := by omega
  rw [Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt h]

lemma fin_sub_one_val {m : ℕ} [NeZero m] (a : Fin m) (h : 0 < a.val) :
    (a - (1 : Fin m)) = ⟨a.val - 1, by omega⟩ := by
  have ha := a.isLt
  have hadd : (⟨a.val - 1, by omega⟩ : Fin m) + 1 = a := by
    rw [fin_add_one_val ⟨a.val - 1, by omega⟩ (by dsimp; omega)]
    ext; dsimp; omega
  exact (eq_sub_of_add_eq hadd).symm

/-- Torus neighbor of an interior/non-edge site inside block `b` stays inside block `b` with no wraparound. -/
lemma sqSite_nbr_right (n : ℕ) (b : Fin ((n + 3) / 6) × Fin ((n + 3) / 6)) (u : Fin 6 × Fin 6)
    (hu : u.1.val + 1 < 6) :
    ((sqSite n b u).1 + 1, (sqSite n b u).2) = sqSite n b (⟨u.1.val + 1, hu⟩, u.2) := by
  simp only [sqSite, Prod.mk.injEq, and_true]
  rw [fin_add_one_val _ (by dsimp; omega)]
  ext; dsimp; omega

lemma sqSite_nbr_left (n : ℕ) (b : Fin ((n + 3) / 6) × Fin ((n + 3) / 6)) (u : Fin 6 × Fin 6)
    (hu : 0 < u.1.val) :
    ((sqSite n b u).1 - 1, (sqSite n b u).2) = sqSite n b (⟨u.1.val - 1, by omega⟩, u.2) := by
  simp only [sqSite, Prod.mk.injEq, and_true]
  rw [fin_sub_one_val _ (by dsimp; omega)]
  ext; dsimp; omega

lemma sqSite_nbr_up (n : ℕ) (b : Fin ((n + 3) / 6) × Fin ((n + 3) / 6)) (u : Fin 6 × Fin 6)
    (hu : u.2.val + 1 < 6) :
    ((sqSite n b u).1, (sqSite n b u).2 + 1) = sqSite n b (u.1, ⟨u.2.val + 1, hu⟩) := by
  simp only [sqSite, Prod.mk.injEq, true_and]
  rw [fin_add_one_val _ (by dsimp; omega)]
  ext; dsimp; omega

lemma sqSite_nbr_down (n : ℕ) (b : Fin ((n + 3) / 6) × Fin ((n + 3) / 6)) (u : Fin 6 × Fin 6)
    (hu : 0 < u.2.val) :
    ((sqSite n b u).1, (sqSite n b u).2 - 1) = sqSite n b (u.1, ⟨u.2.val - 1, by omega⟩) := by
  simp only [sqSite, Prod.mk.injEq, true_and]
  rw [fin_sub_one_val _ (by dsimp; omega)]
  ext; dsimp; omega

/-- Helper: if `s` is `false` on a site and on at least 2 of its 4 torus neighbors, its vote is `false`. -/
lemma maj5_false_of_two_false {a b c d : Bool}
    (h : (a = false ∧ b = false) ∨ (a = false ∧ c = false) ∨ (a = false ∧ d = false) ∨
         (b = false ∧ c = false) ∨ (b = false ∧ d = false) ∨ (c = false ∧ d = false)) :
    maj5 false a b c d = false := by
  revert h; cases a <;> cases b <;> cases c <;> cases d <;> decide

lemma maj5_true_of_two_true {a b c d : Bool}
    (h : (a = true ∧ b = true) ∨ (a = true ∧ c = true) ∨ (a = true ∧ d = true) ∨
         (b = true ∧ c = true) ∨ (b = true ∧ d = true) ∨ (c = true ∧ d = true)) :
    maj5 true a b c d = true := by
  revert h; cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Any ring site of a `6 × 6` block whose 20-site ring is all `false` votes `false`! -/
lemma vote_ring6_false (n : ℕ) (b : Fin ((n + 3) / 6) × Fin ((n + 3) / 6)) (s : State n)
    (hring : ∀ u : Fin 6 × Fin 6, isRing6 u = true → s (sqSite n b u) = false)
    (u : Fin 6 × Fin 6) (hu : isRing6 u = true) :
    voteG (torusGraph n) false s (sqSite n b u) = false := by
  unfold voteG readNbr torusGraph
  dsimp only
  rw [hring u hu]
  apply maj5_false_of_two_false
  rcases u with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  simp only [isRing6, decide_eq_true_eq] at hu
  interval_cases i <;> interval_cases j <;> simp at hu
  all_goals
    first
    | (right; right; right; right; right; constructor
       · rw [sqSite_nbr_up n b _ (by dsimp; omega)]; exact hring _ (by simp [isRing6])
       · rw [sqSite_nbr_down n b _ (by dsimp; omega)]; exact hring _ (by simp [isRing6]))
    | (left; constructor
       · rw [sqSite_nbr_right n b _ (by dsimp; omega)]; exact hring _ (by simp [isRing6])
       · rw [sqSite_nbr_left n b _ (by dsimp; omega)]; exact hring _ (by simp [isRing6]))
    | (right; left; constructor
       · rw [sqSite_nbr_right n b _ (by dsimp; omega)]; exact hring _ (by simp [isRing6])
       · rw [sqSite_nbr_up n b _ (by dsimp; omega)]; exact hring _ (by simp [isRing6]))
    | (right; right; left; constructor
       · rw [sqSite_nbr_right n b _ (by dsimp; omega)]; exact hring _ (by simp [isRing6])
       · rw [sqSite_nbr_down n b _ (by dsimp; omega)]; exact hring _ (by simp [isRing6]))
    | (right; right; right; left; constructor
       · rw [sqSite_nbr_left n b _ (by dsimp; omega)]; exact hring _ (by simp [isRing6])
       · rw [sqSite_nbr_up n b _ (by dsimp; omega)]; exact hring _ (by simp [isRing6]))
    | (right; right; right; right; left; constructor
       · rw [sqSite_nbr_left n b _ (by dsimp; omega)]; exact hring _ (by simp [isRing6])
       · rw [sqSite_nbr_down n b _ (by dsimp; omega)]; exact hring _ (by simp [isRing6]))

/-- Both `pat0` and `patF` are 100% permanently frozen on every site of block `b`! -/
lemma vote_pat0_eq (n : ℕ) (b : Fin ((n + 3) / 6) × Fin ((n + 3) / 6)) (s : State n)
    (hs : ∀ u : Fin 6 × Fin 6, s (sqSite n b u) = pat0 u) (u : Fin 6 × Fin 6) :
    voteG (torusGraph n) false s (sqSite n b u) = pat0 u := by
  by_cases hr : isRing6 u = true
  · exact vote_ring6_false n b s (fun w _ => hs w) u hr
  · have h1 : 0 < u.1.val ∧ u.1.val + 1 < 6 ∧ 0 < u.2.val ∧ u.2.val + 1 < 6 := by
      simp only [isRing6, decide_eq_true_eq] at hr; omega
    unfold voteG readNbr torusGraph
    dsimp only
    rw [hs u, sqSite_nbr_right n b u h1.2.1, sqSite_nbr_left n b u h1.1,
        sqSite_nbr_up n b u h1.2.2.2, sqSite_nbr_down n b u h1.2.2.1,
        hs, hs, hs, hs]
    rfl

lemma vote_patF_eq (n : ℕ) (b : Fin ((n + 3) / 6) × Fin ((n + 3) / 6)) (s : State n)
    (hs : ∀ u : Fin 6 × Fin 6, s (sqSite n b u) = patF u) (u : Fin 6 × Fin 6) :
    voteG (torusGraph n) false s (sqSite n b u) = patF u := by
  by_cases hr : isRing6 u = true
  · have hpf : patF u = false := by
      rcases u with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      simp only [isRing6, patF, decide_eq_true_eq, decide_eq_false_iff_not] at hr ⊢; omega
    rw [hpf]
    exact vote_ring6_false n b s (fun w hw => by
      rw [hs w]; rcases w with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      simp only [isRing6, patF, decide_eq_true_eq, decide_eq_false_iff_not] at hw ⊢; omega) u hr
  · have h1 : 0 < u.1.val ∧ u.1.val + 1 < 6 ∧ 0 < u.2.val ∧ u.2.val + 1 < 6 := by
      simp only [isRing6, decide_eq_true_eq] at hr; omega
    unfold voteG readNbr torusGraph
    dsimp only
    rw [hs u, sqSite_nbr_right n b u h1.2.1, sqSite_nbr_left n b u h1.1,
        sqSite_nbr_up n b u h1.2.2.2, sqSite_nbr_down n b u h1.2.2.1,
        hs, hs, hs, hs]
    rcases u with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    dsimp only at h1
    interval_cases i <;> interval_cases j <;> rfl

/-- For `patD` (single `true` at `(2, 2)`): every site ≠ `(2, 2)` votes `false`, and `(2, 2)` votes `false`! -/
lemma vote_patD_eq_false (n : ℕ) (b : Fin ((n + 3) / 6) × Fin ((n + 3) / 6)) (s : State n)
    (hs : ∀ u : Fin 6 × Fin 6, s (sqSite n b u) = patD u) (u : Fin 6 × Fin 6) :
    voteG (torusGraph n) false s (sqSite n b u) = false := by
  by_cases hr : isRing6 u = true
  · exact vote_ring6_false n b s (fun w hw => by
      rw [hs w]; rcases w with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      simp only [isRing6, patD, decide_eq_true_eq, decide_eq_false_iff_not] at hw ⊢; omega) u hr
  · have h1 : 0 < u.1.val ∧ u.1.val + 1 < 6 ∧ 0 < u.2.val ∧ u.2.val + 1 < 6 := by
      simp only [isRing6, decide_eq_true_eq] at hr; omega
    unfold voteG readNbr torusGraph
    dsimp only
    rw [hs u, sqSite_nbr_right n b u h1.2.1, sqSite_nbr_left n b u h1.1,
        sqSite_nbr_up n b u h1.2.2.2, sqSite_nbr_down n b u h1.2.2.1,
        hs, hs, hs, hs]
    rcases u with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    dsimp only at h1
    interval_cases i <;> interval_cases j <;> rfl

/-- A site outside block `b` never reads any interior site of block `b`! -/
lemma nbr_of_not_in_block (n : ℕ) (b : Fin ((n + 3) / 6) × Fin ((n + 3) / 6))
    (v : Site n) (hv : ∀ u : Fin 6 × Fin 6, sqSite n b u ≠ v)
    (d : Fin 4) (u : Fin 6 × Fin 6)
    (h : (torusGraph n).nbr v d = some (sqSite n b u)) :
    isRing6 u = true := by
  -- By symmetry, `v` is a neighbor of `sqSite n b u`. If `u` were not on the ring,
  -- all 4 neighbors of `sqSite n b u` lie inside block `b`, contradicting `hv`!
  by_contra hnot
  have h1 : 0 < u.1.val ∧ u.1.val + 1 < 6 ∧ 0 < u.2.val ∧ u.2.val + 1 < 6 := by
    simp only [isRing6, decide_eq_true_eq] at hnot; omega
  have hback : (torusGraph n).nbr (sqSite n b u) (oppDir d) = some v := by
    have := ((torusGraph n).symm v (sqSite n b u) d).mp h
    simpa [oppDir] using this
  fin_cases d <;> dsimp [oppDir, torusGraph] at hback <;> cases hback
  · exact hv _ (sqSite_nbr_left n b u h1.1).symm
  · exact hv _ (sqSite_nbr_right n b u h1.2.1).symm
  · exact hv _ (sqSite_nbr_down n b u h1.2.2.1).symm
  · exact hv _ (sqSite_nbr_up n b u h1.2.2.2).symm

/-- Predicate: state `s` matches `pat0` or `pat` on every block in `A`. -/
def MatchesOn {n : ℕ} (pat : Fin 6 × Fin 6 → Bool) (s : State n)
    (b : Fin ((n + 3) / 6) × Fin ((n + 3) / 6)) : Prop :=
  (∀ u, s (sqSite n b u) = pat0 u) ∨ (∀ u, s (sqSite n b u) = pat u)

instance {n : ℕ} (pat : Fin 6 × Fin 6 → Bool) (s : State n)
    (b : Fin ((n + 3) / 6) × Fin ((n + 3) / 6)) : Decidable (MatchesOn pat s b) := by
  unfold MatchesOn; infer_instance

/-- Active blocks of `s` for pattern `pat`: those matching `pat0` or `pat`. -/
def activeBlocks {n : ℕ} (pat : Fin 6 × Fin 6 → Bool) (s : State n) :
    Finset (Fin ((n + 3) / 6) × Fin ((n + 3) / 6)) :=
  Finset.univ.filter (fun b => MatchesOn pat s b)

/-- Replace every active block of `s` with `pat0` (canonical fiber representative). -/
def canonState {n : ℕ} (pat : Fin 6 × Fin 6 → Bool) (s : State n) : State n :=
  fun v =>
    if ∃ b ∈ activeBlocks pat s, ∃ u : Fin 6 × Fin 6, sqSite n b u = v then false
    else s v

/-- Given a base state `s₀`, an active set `A`, and choices `ε : {b // b ∈ A} → Bool`,
patch each block `b ∈ A` to `if ε b then pat else pat0`. -/
noncomputable def patchState {n : ℕ} (pat : Fin 6 × Fin 6 → Bool) (s₀ : State n)
    (A : Finset (Fin ((n + 3) / 6) × Fin ((n + 3) / 6)))
    (ε : {b // b ∈ A} → Bool) : State n :=
  fun v =>
    if h : ∃ p : {b // b ∈ A} × (Fin 6 × Fin 6), sqSite n p.1.1 p.2 = v then
      let p := Classical.choose h
      if ε p.1 then pat p.2 else pat0 p.2
    else s₀ v

lemma sqSite_eq_iff (n : ℕ) {b₁ b₂ : Fin ((n + 3) / 6) × Fin ((n + 3) / 6)} {u₁ u₂ : Fin 6 × Fin 6}
    (h : sqSite n b₁ u₁ = sqSite n b₂ u₂) : b₁ = b₂ ∧ u₁ = u₂ := by
  have hinj := sqSite_injective n (a₁ := (b₁, u₁)) (a₂ := (b₂, u₂)) h
  exact Prod.mk.inj hinj

lemma patchState_in_block {n : ℕ} (pat : Fin 6 × Fin 6 → Bool) (s₀ : State n)
    (A : Finset (Fin ((n + 3) / 6) × Fin ((n + 3) / 6)))
    (ε : {b // b ∈ A} → Bool) (b : {b // b ∈ A}) (u : Fin 6 × Fin 6) :
    patchState pat s₀ A ε (sqSite n b.1 u) = if ε b then pat u else pat0 u := by
  unfold patchState
  have hex : ∃ p : {b // b ∈ A} × (Fin 6 × Fin 6), sqSite n p.1.1 p.2 = sqSite n b.1 u :=
    ⟨(b, u), rfl⟩
  rw [dif_pos hex]
  have hspec := Classical.choose_spec hex
  have ⟨hb1, hu⟩ := sqSite_eq_iff n hspec
  have hp : Classical.choose hex = (b, u) := Prod.ext (Subtype.ext hb1) hu
  dsimp only
  rw [hp]

lemma patchState_out_block {n : ℕ} (pat : Fin 6 × Fin 6 → Bool) (s₀ : State n)
    (A : Finset (Fin ((n + 3) / 6) × Fin ((n + 3) / 6)))
    (ε : {b // b ∈ A} → Bool) (v : Site n)
    (hv : ∀ b ∈ A, ∀ u : Fin 6 × Fin 6, sqSite n b u ≠ v) :
    patchState pat s₀ A ε v = s₀ v := by
  unfold patchState
  rw [dif_neg]
  rintro ⟨⟨⟨b, hb⟩, u⟩, hbu⟩
  exact hv b hb u hbu

/-- Decoupling for `patF`: on any `s = patchState patF s₀ A ε` (with `s₀` having `pat0` on `A`),
`execList` equals `s` on every block `b ∈ A`, and outside `A` equals `execList` from `s₀`! -/
lemma execList_patchF (n : ℕ) (s₀ : State n)
    (A : Finset (Fin ((n + 3) / 6) × Fin ((n + 3) / 6)))
    (hs₀ : ∀ b ∈ A, ∀ u, s₀ (sqSite n b u) = pat0 u)
    (ε : {b // b ∈ A} → Bool) (rs : List (State n)) :
    (∀ b : {b // b ∈ A}, ∀ u,
      execList (torusGraph n) false (patchState patF s₀ A ε) rs (sqSite n b.1 u) =
        if ε b then patF u else pat0 u) ∧
    (∀ v, (∀ b ∈ A, ∀ u, sqSite n b u ≠ v) →
      execList (torusGraph n) false (patchState patF s₀ A ε) rs v =
        execList (torusGraph n) false s₀ rs v) := by
  -- Prove a stronger step-preserving invariant for any two states `s₁, s₂`
  suffices hgen : ∀ (s₁ s₂ : State n) (rs : List (State n)),
      (∀ b : {b // b ∈ A}, ∀ u, s₁ (sqSite n b.1 u) = if ε b then patF u else pat0 u) →
      (∀ b ∈ A, ∀ u, s₂ (sqSite n b u) = pat0 u) →
      (∀ v, (∀ b ∈ A, ∀ u, sqSite n b u ≠ v) → s₁ v = s₂ v) →
      (∀ b : {b // b ∈ A}, ∀ u,
        execList (torusGraph n) false s₁ rs (sqSite n b.1 u) = if ε b then patF u else pat0 u) ∧
      (∀ v, (∀ b ∈ A, ∀ u, sqSite n b u ≠ v) →
        execList (torusGraph n) false s₁ rs v = execList (torusGraph n) false s₂ rs v) by
    exact hgen (patchState patF s₀ A ε) s₀ rs
      (fun b u => patchState_in_block patF s₀ A ε b u) hs₀
      (fun v hv => patchState_out_block patF s₀ A ε v hv)
  intro s₁ s₂ rs
  induction rs generalizing s₁ s₂ with
  | nil =>
    intro h1 _ h3
    exact ⟨h1, h3⟩
  | cons r rs ih =>
    intro h1 h2 h3
    apply ih
    · intro b u
      unfold stepClocks
      by_cases hru : r (sqSite n b.1 u) = true
      · rw [if_pos hru]
        cases hε : ε b with
        | false =>
          have h0 : ∀ w, s₁ (sqSite n b.1 w) = pat0 w := fun w => by rw [h1 b w, hε]; rfl
          simpa [hε] using vote_pat0_eq n b.1 s₁ h0 u
        | true =>
          have hF : ∀ w, s₁ (sqSite n b.1 w) = patF w := fun w => by rw [h1 b w, hε]; rfl
          simpa [hε] using vote_patF_eq n b.1 s₁ hF u
      · rw [if_neg hru]
        exact h1 b u
    · intro b hb u
      unfold stepClocks
      by_cases hru : r (sqSite n b u) = true
      · rw [if_pos hru]
        exact vote_pat0_eq n b s₂ (h2 b hb) u
      · rw [if_neg hru]
        exact h2 b hb u
    · intro v hv
      unfold stepClocks
      by_cases hrv : r v = true
      · rw [if_pos hrv, if_pos hrv]
        unfold voteG
        have hnr : ∀ d : Fin 4,
            readNbr (torusGraph n) false s₁ v d = readNbr (torusGraph n) false s₂ v d := by
          intro d
          unfold readNbr
          cases hgd : (torusGraph n).nbr v d with
          | none => rfl
          | some w =>
            dsimp only
            by_cases hw : ∃ b ∈ A, ∃ u, sqSite n b u = w
            · obtain ⟨b, hb, u, hbu⟩ := hw
              subst hbu
              have hring : isRing6 u = true := nbr_of_not_in_block n b v (hv b hb) d u hgd
              rw [h1 ⟨b, hb⟩ u, h2 b hb u]
              have hpf : patF u = false := by
                rcases u with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
                simp only [isRing6, patF, decide_eq_true_eq, decide_eq_false_iff_not] at hring ⊢
                omega
              split_ifs <;> simp [pat0, hpf]
            · push Not at hw
              exact h3 w hw
        rw [h3 v hv, hnr 0, hnr 1, hnr 2, hnr 3]
      · rw [if_neg hrv, if_neg hrv]
        exact h3 v hv

/-- Decoupling for `patD`: on `s = patchState patD s₀ A ε`, each block `b ∈ A` stays `pat0` if
`ε b = false`, flips to `pat0` if `ε b = true` and `(2, 2)` rings in `rs`, and stays `patD` otherwise;
outside `A`, `execList` is identical to `execList` from `s₀`! -/
lemma execList_patchD (n : ℕ) (s₀ : State n)
    (A : Finset (Fin ((n + 3) / 6) × Fin ((n + 3) / 6)))
    (hs₀ : ∀ b ∈ A, ∀ u, s₀ (sqSite n b u) = pat0 u)
    (ε : {b // b ∈ A} → Bool) (rs : List (State n)) :
    (∀ b : {b // b ∈ A}, ∀ u,
      execList (torusGraph n) false (patchState patD s₀ A ε) rs (sqSite n b.1 u) =
        if ε b ∧ ∀ r ∈ rs, r (sqSite n b.1 (⟨2, by omega⟩, ⟨2, by omega⟩)) = false
        then patD u else pat0 u) ∧
    (∀ v, (∀ b ∈ A, ∀ u, sqSite n b u ≠ v) →
      execList (torusGraph n) false (patchState patD s₀ A ε) rs v =
        execList (torusGraph n) false s₀ rs v) := by
  let c22 : Fin 6 × Fin 6 := (⟨2, by omega⟩, ⟨2, by omega⟩)
  suffices hgen : ∀ (s₁ s₂ : State n) (e : {b // b ∈ A} → Bool) (rs : List (State n)),
      (∀ b : {b // b ∈ A}, ∀ u, s₁ (sqSite n b.1 u) = if e b then patD u else pat0 u) →
      (∀ b ∈ A, ∀ u, s₂ (sqSite n b u) = pat0 u) →
      (∀ v, (∀ b ∈ A, ∀ u, sqSite n b u ≠ v) → s₁ v = s₂ v) →
      (∀ b : {b // b ∈ A}, ∀ u,
        execList (torusGraph n) false s₁ rs (sqSite n b.1 u) =
          if e b ∧ ∀ r ∈ rs, r (sqSite n b.1 c22) = false then patD u else pat0 u) ∧
      (∀ v, (∀ b ∈ A, ∀ u, sqSite n b u ≠ v) →
        execList (torusGraph n) false s₁ rs v = execList (torusGraph n) false s₂ rs v) by
    exact hgen (patchState patD s₀ A ε) s₀ ε rs
      (fun b u => patchState_in_block patD s₀ A ε b u) hs₀
      (fun v hv => patchState_out_block patD s₀ A ε v hv)
  intro s₁ s₂ e rs
  induction rs generalizing s₁ s₂ e with
  | nil =>
    intro h1 _ h3
    refine ⟨fun b u => ?_, h3⟩
    simp only [execList]
    by_cases he : e b = true <;> simpa [he] using h1 b u
  | cons r rs ih =>
    intro h1 h2 h3
    let e' : {b // b ∈ A} → Bool := fun b => e b && !(r (sqSite n b.1 c22))
    have hstep := ih (stepClocks (torusGraph n) false s₁ r) (stepClocks (torusGraph n) false s₂ r) e'
      (by
        intro b u
        unfold stepClocks
        cases he : e b with
        | false =>
          have h0 : ∀ w, s₁ (sqSite n b.1 w) = pat0 w := fun w => by rw [h1 b w, he]; rfl
          simp only [e', he, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          by_cases hru : r (sqSite n b.1 u) = true
          · rw [if_pos hru]; exact vote_pat0_eq n b.1 s₁ h0 u
          · rw [if_neg hru]; exact h0 u
        | true =>
          have hD : ∀ w, s₁ (sqSite n b.1 w) = patD w := fun w => by rw [h1 b w, he]; rfl
          cases hr22 : r (sqSite n b.1 c22) with
          | true =>
            simp only [e', he, hr22, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            by_cases hru : r (sqSite n b.1 u) = true
            · rw [if_pos hru]; exact vote_patD_eq_false n b.1 s₁ hD u
            · rw [if_neg hru, hD u]
              have hne : u ≠ c22 := fun h => by rw [h, hr22] at hru; exact hru rfl
              simp only [patD, pat0, decide_eq_false_iff_not]
              rintro ⟨h1, h2⟩
              exact hne (Prod.ext (Fin.ext h1) (Fin.ext h2))
          | false =>
            simp only [e', he, hr22, Bool.not_false, Bool.and_true, ↓reduceIte]
            by_cases hru : r (sqSite n b.1 u) = true
            · rw [if_pos hru, vote_patD_eq_false n b.1 s₁ hD u]
              have hne : u ≠ c22 := fun h => by rw [h, hr22] at hru; cases hru
              symm
              simp only [patD, decide_eq_false_iff_not]
              rintro ⟨h1, h2⟩
              exact hne (Prod.ext (Fin.ext h1) (Fin.ext h2))
            · rw [if_neg hru]; exact hD u)
      (by
        intro b hb u
        unfold stepClocks
        by_cases hru : r (sqSite n b u) = true
        · rw [if_pos hru]; exact vote_pat0_eq n b s₂ (h2 b hb) u
        · rw [if_neg hru]; exact h2 b hb u)
      (by
        intro v hv
        unfold stepClocks
        by_cases hrv : r v = true
        · rw [if_pos hrv, if_pos hrv]
          unfold voteG
          have hnr : ∀ d : Fin 4,
              readNbr (torusGraph n) false s₁ v d = readNbr (torusGraph n) false s₂ v d := by
            intro d
            unfold readNbr
            cases hgd : (torusGraph n).nbr v d with
            | none => rfl
            | some w =>
              dsimp only
              by_cases hw : ∃ b ∈ A, ∃ u, sqSite n b u = w
              · obtain ⟨b, hb, u, hbu⟩ := hw
                subst hbu
                have hring : isRing6 u = true := nbr_of_not_in_block n b v (hv b hb) d u hgd
                rw [h1 ⟨b, hb⟩ u, h2 b hb u]
                have hpd : patD u = false := by
                  rcases u with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
                  simp only [isRing6, patD, decide_eq_true_eq, decide_eq_false_iff_not] at hring ⊢
                  omega
                split_ifs <;> simp [pat0, hpd]
              · push Not at hw
                exact h3 w hw
          rw [h3 v hv, hnr 0, hnr 1, hnr 2, hnr 3]
        · rw [if_neg hrv, if_neg hrv]; exact h3 v hv)
    refine ⟨fun b u => ?_, hstep.2⟩
    rw [execList, hstep.1 b u]
    congr 1
    simp only [e', Bool.and_eq_true, Bool.not_eq_true', List.mem_cons, forall_eq_or_imp, and_assoc]

/-- Exact sum decomposition of `ones (patchState ...)` over blocks `b ∈ A` and outside `A`. -/
lemma ones_block_decomp (n : ℕ) (A : Finset (Fin ((n + 3) / 6) × Fin ((n + 3) / 6)))
    (s : State n) :
    (ones s : ℝ) =
      (∑ v ∈ Finset.univ.filter (fun v : Site n => ∀ b ∈ A, ∀ u, sqSite n b u ≠ v),
        if s v = true then (1 : ℝ) else 0) +
      ∑ b ∈ A, ∑ u : Fin 6 × Fin 6, if s (sqSite n b u) = true then (1 : ℝ) else 0 := by
  let inA : Finset (Site n) := A.biUnion (fun b => Finset.univ.image (sqSite n b))
  have hones : (ones s : ℝ) = ∑ v : Site n, if s v = true then (1 : ℝ) else 0 := by
    simp [ones, Finset.sum_boole]
  rw [hones]
  have hcompl : Finset.univ.filter (fun v : Site n => ∀ b ∈ A, ∀ u, sqSite n b u ≠ v) =
      Finset.univ \ inA := by
    ext v
    simp [inA]
  rw [hcompl, ← Finset.sum_sdiff (Finset.subset_univ inA)]
  congr 1
  have hdisj : (A : Set _).PairwiseDisjoint (fun b => Finset.univ.image (sqSite n b)) := by
    intro b₁ _ b₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp hv1
    obtain ⟨u₂, _, heq⟩ := Finset.mem_image.mp hv2
    exact hne (sqSite_eq_iff n heq.symm).1
  rw [Finset.sum_biUnion hdisj]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_image]
  intro u₁ _ u₂ _ heq
  exact (sqSite_eq_iff n heq).2

lemma sum_pat0_ones : (∑ u : Fin 6 × Fin 6, if pat0 u = true then (1 : ℝ) else 0) = 0 := by
  simp [pat0]

lemma sum_patF_ones : (∑ u : Fin 6 × Fin 6, if patF u = true then (1 : ℝ) else 0) = 4 := by
  have h : (∑ u : Fin 6 × Fin 6, if patF u = true then (1 : ℕ) else 0) = 4 := by decide
  exact_mod_cast h

lemma sum_patD_ones : (∑ u : Fin 6 × Fin 6, if patD u = true then (1 : ℝ) else 0) = 1 := by
  have h : (∑ u : Fin 6 × Fin 6, if patD u = true then (1 : ℕ) else 0) = 1 := by decide
  exact_mod_cast h

/-- Canonical fiber decomposition of `State n` by `(canonState pat s, activeBlocks pat s)`! -/
lemma sum_state_fiber_pairing {n : ℕ} (pat : Fin 6 × Fin 6 → Bool) (hpat : pat ≠ pat0)
    (f : State n → ℝ) (Δ : Fin ((n + 3) / 6) × Fin ((n + 3) / 6) → ℝ)
    (hf : ∀ s : State n,
      let A := activeBlocks pat s
      let s₀ := canonState pat s
      ∃ c : ℝ, ∀ ε : {b // b ∈ A} → Bool,
        f (patchState pat s₀ A ε) = c + ∑ b : {b // b ∈ A}, if ε b then Δ b.1 else 0) :
    (1 / 4 : ℝ) * ∑ b : Fin ((n + 3) / 6) × Fin ((n + 3) / 6),
        (Δ b) ^ 2 * ((Finset.univ.filter (fun s : State n => MatchesOn pat s b)).card : ℝ) ≤
      ∑ s : State n, (f s) ^ 2 := by
  -- Group `s : State n` by `key s := (canonState pat s, activeBlocks pat s)`.
  let key (s : State n) : State n × Finset (Fin ((n + 3) / 6) × Fin ((n + 3) / 6)) :=
    (canonState pat s, activeBlocks pat s)
  -- For any `s`, show `canonState pat (patchState pat (canonState pat s) (activeBlocks pat s) ε) = canonState pat s`
  -- and `activeBlocks pat (patchState pat (canonState pat s) (activeBlocks pat s) ε) = activeBlocks pat s`,
  -- and `ε ↦ patchState pat (canonState pat s) (activeBlocks pat s) ε` is a bijection onto the fiber!
  have hfiber_biject : ∀ (F : State n → ℝ) (s : State n),
      ∑ s' ∈ Finset.univ.filter (fun s' : State n => key s' = key s), F s' =
      ∑ ε : {b // b ∈ activeBlocks pat s} → Bool,
        F (patchState pat (canonState pat s) (activeBlocks pat s) ε) := by
    intro F s
    let A := activeBlocks pat s
    let s₀ := canonState pat s
    symm
    apply Finset.sum_bij (fun ε _ => patchState pat s₀ A ε)
    · -- maps into fiber
      intro ε _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, key, Prod.mk.injEq]
      have hA_eq : activeBlocks pat (patchState pat s₀ A ε) = A := by
        ext b
        constructor
        · intro hbM
          have hM : MatchesOn pat (patchState pat s₀ A ε) b := (Finset.mem_filter.mp hbM).2
          by_contra hb
          have hout : ∀ u, patchState pat s₀ A ε (sqSite n b u) = s (sqSite n b u) := by
            intro u
            rw [patchState_out_block pat s₀ A ε (sqSite n b u) (fun b' hb' u' heq =>
              hb ((sqSite_eq_iff n heq).1 ▸ hb'))]
            unfold s₀ canonState
            rw [if_neg]
            rintro ⟨b', hb', u', heq⟩
            exact hb ((sqSite_eq_iff n heq).1 ▸ hb')
          have hMs : MatchesOn pat s b := by
            unfold MatchesOn at hM ⊢; simp_rw [← hout]; exact hM
          exact hb (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hMs⟩)
        · intro hb
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ b, ?_⟩
          unfold MatchesOn
          cases hε : ε ⟨b, hb⟩ with
          | false => left; intro u; rw [patchState_in_block pat s₀ A ε ⟨b, hb⟩ u, hε]; rfl
          | true => right; intro u; rw [patchState_in_block pat s₀ A ε ⟨b, hb⟩ u, hε]; rfl
      refine ⟨?_, hA_eq⟩
      ext v
      unfold canonState
      rw [hA_eq]
      by_cases hv : ∃ b ∈ A, ∃ u : Fin 6 × Fin 6, sqSite n b u = v
      · rw [if_pos hv, if_pos hv]
      · rw [if_neg hv, if_neg hv]
        have hv' : ∀ b ∈ A, ∀ u : Fin 6 × Fin 6, sqSite n b u ≠ v := by
          intro b hb u hbu; exact hv ⟨b, hb, u, hbu⟩
        rw [patchState_out_block pat s₀ A ε v hv']
        unfold s₀ canonState
        rw [if_neg hv]
    · -- injective
      intro ε₁ _ ε₂ _ heq
      ext ⟨b, hb⟩
      have h1 : ∀ u, (if ε₁ ⟨b, hb⟩ then pat u else pat0 u) =
                     (if ε₂ ⟨b, hb⟩ then pat u else pat0 u) := fun u => by
        rw [← patchState_in_block pat s₀ A ε₁ ⟨b, hb⟩ u,
            ← patchState_in_block pat s₀ A ε₂ ⟨b, hb⟩ u, heq]
      cases hε1 : ε₁ ⟨b, hb⟩ <;> cases hε2 : ε₂ ⟨b, hb⟩
      · rfl
      · exfalso; exact hpat (funext (fun u => by simpa [hε1, hε2] using (h1 u).symm))
      · exfalso; exact hpat (funext (fun u => by simpa [hε1, hε2] using h1 u))
      · rfl
    · -- surjective onto fiber
      intro s' hs'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, key, Prod.mk.injEq] at hs'
      obtain ⟨hs0', hA'⟩ := hs'
      let ε : {b // b ∈ A} → Bool := fun b => decide (∀ u, s' (sqSite n b.1 u) = pat u)
      refine ⟨ε, Finset.mem_univ ε, ?_⟩
      ext v
      by_cases hv : ∃ b ∈ A, ∃ u : Fin 6 × Fin 6, sqSite n b u = v
      · obtain ⟨b, hb, u, rfl⟩ := hv
        rw [patchState_in_block pat s₀ A ε ⟨b, hb⟩ u]
        have hb' : b ∈ activeBlocks pat s' := by rw [hA']; exact hb
        have hM : MatchesOn pat s' b := (Finset.mem_filter.mp hb').2
        dsimp [ε]
        by_cases hp : ∀ w, s' (sqSite n b w) = pat w
        · simp [hp]
        · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte]
          rcases hM with h0 | hp'
          · exact (h0 u).symm
          · exact absurd hp' hp
      · push Not at hv
        rw [patchState_out_block pat s₀ A ε v hv]
        have hv1 : ¬ ∃ b ∈ A, ∃ u : Fin 6 × Fin 6, sqSite n b u = v := by
          rintro ⟨b, hb, u, hbu⟩; exact hv b hb u hbu
        have hv2 : ¬ ∃ b ∈ activeBlocks pat s', ∃ u : Fin 6 × Fin 6, sqSite n b u = v := by
          rw [hA']; exact hv1
        have heq_v := congrFun hs0' v
        unfold canonState at heq_v
        rw [if_neg hv2, if_neg hv1] at heq_v
        unfold s₀ canonState
        rw [if_neg hv1]
        exact heq_v.symm
    · intro _ _; rfl
  -- Now sum over fibers using `Finset.sum_fiberwise_of_maps_to`!
  rw [← Finset.sum_fiberwise_of_maps_to (g := key)
      (t := (Finset.univ : Finset (State n)).image key)
      (fun s _ => Finset.mem_image_of_mem key (Finset.mem_univ s))]
  have hfiber_lb : ∀ k ∈ (Finset.univ : Finset (State n)).image key,
      ∑ s' ∈ Finset.univ.filter (fun s' : State n => key s' = k),
        ((1 / 4 : ℝ) * ∑ b ∈ k.2, (Δ b) ^ 2) ≤
      ∑ s' ∈ Finset.univ.filter (fun s' : State n => key s' = k), (f s') ^ 2 := by
    intro k hk
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hk
    rw [hfiber_biject (fun s' => (f s') ^ 2) s]
    obtain ⟨c, hc⟩ := hf s
    simp_rw [hc]
    have hcard_fib :
        ((Finset.univ.filter (fun s' : State n => key s' = key s)).card : ℝ) =
        (2 : ℝ) ^ (activeBlocks pat s).card := by
      have hconst := hfiber_biject (fun _ => (1 : ℝ)) s
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_coe] at hconst
      simpa using hconst
    rw [Finset.sum_const, nsmul_eq_mul, hcard_fib]
    exact rademacher_sq_sum_ge (activeBlocks pat s) c Δ
  refine le_trans ?_ (Finset.sum_le_sum hfiber_lb)
  -- Recombine the LHS sum over fibers back into `∑ s : State n`!
  have hrecomb :
      ∑ k ∈ (Finset.univ : Finset (State n)).image key,
        ∑ s' ∈ Finset.univ.filter (fun s' : State n => key s' = k),
          ((1 / 4 : ℝ) * ∑ b ∈ k.2, (Δ b) ^ 2) =
      ∑ s : State n, ((1 / 4 : ℝ) * ∑ b ∈ activeBlocks pat s, (Δ b) ^ 2) := by
    have hcongr : ∀ k ∈ (Finset.univ : Finset (State n)).image key,
        ∑ s' ∈ Finset.univ.filter (fun s' : State n => key s' = k),
          ((1 / 4 : ℝ) * ∑ b ∈ k.2, (Δ b) ^ 2) =
        ∑ s' ∈ Finset.univ.filter (fun s' : State n => key s' = k),
          ((1 / 4 : ℝ) * ∑ b ∈ activeBlocks pat s', (Δ b) ^ 2) := by
      intro k _
      apply Finset.sum_congr rfl
      intro s' hs'
      have hk : key s' = k := (Finset.mem_filter.mp hs').2
      rw [← hk]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_fiberwise_of_maps_to
      (fun s _ => Finset.mem_image_of_mem key (Finset.mem_univ s))]
  rw [hrecomb, ← Finset.mul_sum]
  apply le_of_eq
  congr 1
  simp_rw [activeBlocks, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Exact probability that a single `6 × 6` block `b` matches `pat0` or `pat` (`pat ≠ pat0`):
exactly `2 / 2^36 = 2^(-35)`. -/
lemma card_matchesOn (n : ℕ) (pat : Fin 6 × Fin 6 → Bool) (hpat : pat ≠ pat0)
    (b : Fin ((n + 3) / 6) × Fin ((n + 3) / 6)) :
    (Fintype.card (State n) : ℝ)⁻¹ *
      ((Finset.univ.filter (fun s : State n => MatchesOn pat s b)).card : ℝ) =
    (2 : ℝ) / (2 : ℝ) ^ 36 := by
  classical
  -- Restriction to this block and its complement is a product equivalence.
  let U := Fin 6 × Fin 6
  let V := ↥((Set.range (sqSite n b))ᶜ : Set (Site n))
  have hi : Function.Injective (sqSite n b) := fun _ _ h => (sqSite_eq_iff n h).2
  let sites : U ⊕ V ≃ Site n :=
    (Equiv.sumCongr (Equiv.ofInjective _ hi) (Equiv.refl V)).trans
      (Equiv.Set.sumCompl (Set.range (sqSite n b)))
  let e : State n ≃ (U → Bool) × (V → Bool) :=
    (Equiv.arrowCongr sites.symm (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  have hc : (Finset.univ.filter fun s : State n => MatchesOn pat s b).card =
      (({pat0,pat} : Finset (U → Bool)) ×ˢ (Finset.univ : Finset (V → Bool))).card := by
    apply Finset.card_equiv e
    intro s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_true,
      Finset.mem_insert, Finset.mem_singleton]
    change _ ↔ (fun u => s (sqSite n b u)) = pat0 ∨ (fun u => s (sqSite n b u)) = pat
    simp only [MatchesOn, funext_iff]
  have hU : Fintype.card (U → Bool) = 2^36 := by
    rw [Fintype.card_fun, Fintype.card_bool]
    rfl
  rw [hc, Finset.card_product, Finset.card_pair hpat.symm, Finset.card_univ,
    Fintype.card_congr e, Fintype.card_prod, hU]
  have hne : (Fintype.card (V → Bool) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  push_cast
  field_simp
  norm_num

/-- Helper: for `m ≥ 6`, `((m / 6 : ℕ) : ℝ)^2 ≥ m^2 / 144`. -/
lemma div_six_sq_ge {m : ℕ} (hm : 6 ≤ m) :
    ((m : ℝ) ^ 2) / 144 ≤ (((m / 6 : ℕ) : ℝ)) ^ 2 := by
  have hq : m ≤ 12 * (m / 6) := by omega
  have hqr : (m : ℝ) ≤ 12 * ((m / 6 : ℕ) : ℝ) := by exact_mod_cast hq
  nlinarith

private abbrev Tiles (n : ℕ) := Fin ((n+3)/6) × Fin ((n+3)/6)

private def outsideTile {n : ℕ} (A : Finset (Tiles n)) (s : State n) : ℝ :=
  ∑ v ∈ Finset.univ.filter (fun v : Site n => ∀ b ∈ A, ∀ u, sqSite n b u ≠ v),
    if s v then 1 else 0

private lemma patch_count {n : ℕ} (A : Finset (Tiles n)) (s z : State n)
    (pat : Fin 6 × Fin 6 → Bool) (ε : {b // b ∈ A} → Bool) {c : ℝ}
    (hpat : (∑ u, if pat u then (1:ℝ) else 0) = c)
    (hi : ∀ b : {b // b ∈ A}, ∀ u, s (sqSite n b.val u) = if ε b then pat u else pat0 u)
    (ho : ∀ v, (∀ b ∈ A, ∀ u, sqSite n b u ≠ v) → s v = z v) :
    (ones s : ℝ) = outsideTile A z + ∑ b, if ε b then c else 0 := by
  rw [ones_block_decomp n A, ← Finset.sum_coe_sort A]
  congr 1
  · exact Finset.sum_congr rfl fun v hv => by rw [ho v (Finset.mem_filter.mp hv).2]
  · apply Finset.sum_congr rfl
    intro b _
    simp_rw [hi b]
    cases ε b <;> simp [hpat, pat0]

-- The same averaging calculation works for the count and its increment.
-- A single block contributes its mean square jump divided by 2^37.
private lemma block_estimate {n K : ℕ} (hn : 3 ≤ n) {p C : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hc : 0 ≤ C)
    (pat : Fin 6 × Fin 6 → Bool) (hpat : pat ≠ pat0)
    (g : State n → State n → ℝ) (Δ : (Fin K → Site n → Bool) → Tiles n → ℝ)
    (hmean : ∀ b, 144*C*2^37 ≤ ∑ ω, clockWeight p K ω * Δ ω b ^ 2)
    (hω : ∀ ω : Fin K → Site n → Bool,
      1/4 * ∑ b : Tiles n, Δ ω b ^ 2 *
        ((Finset.univ.filter fun s : State n => MatchesOn pat s b).card : ℝ) ≤
        ∑ s : State n, g s (execFin (torusGraph n) false s ω)) :
    C * (n+3 : ℝ)^2 ≤ clockExp n p K g := by
  have div : ((n + 3 : ℝ) ^ 2) / 144 ≤ (((n + 3) / 6 : ℕ) : ℝ) ^ 2 := by
    simpa using div_six_sq_ge (m := n+3) (by omega)
  unfold clockExp
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _b : Tiles n, 144*C := by
      simp only [Tiles, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
      linarith only [mul_le_mul_of_nonneg_left div hc]
    _ ≤ ∑ b : Tiles n, ∑ ω, clockWeight p K ω * (Δ ω b ^ 2 / 2^37) := by
      refine Finset.sum_le_sum fun b _ => ?_
      simp only [← mul_div_assoc, ← Finset.sum_div]
      exact (le_div_iff₀ (by norm_num : (0:ℝ) < 2^37)).mpr (hmean b)
    _ ≤ _ := by
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro ω _
      rw [← Finset.mul_sum, ← Finset.mul_sum, mul_left_comm _ (clockWeight p K ω)]
      apply mul_le_mul_of_nonneg_left _ (clockWeight_nonneg hp0 hp1 K ω)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hω ω) (by positivity))
      rw [mul_left_comm, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro b _
      rw [mul_left_comm (Fintype.card (State n) : ℝ)⁻¹, card_matchesOn n pat hpat b]
      exact le_of_eq (by ring)

private lemma transfer_lower {n : ℕ} (g : State n → State n → ℝ) {C : ℝ}
    (hclk : ∀ p : ℝ, 0 ≤ p → p ≤ 1 → ∀ K : ℕ, (1-p)^K ≤ 1/2 → C ≤ clockExp n p K g) :
    C ≤ torusExp n g := by
  rw [← neg_le_neg_iff, ← torusExp_neg]
  apply torusExp_le_of_clockExp
  intro δ hδ
  obtain ⟨p, L, K, hp0, _, hp1, _, hK, htv, hring⟩ :=
    exists_bridge_params n zero_lt_one zero_lt_one (lt_min hδ (by norm_num : (0:ℝ) < 1/2))
  refine ⟨p, L, K, hp0.le, hp1, hK, htv.trans (min_le_left _ _), ?_⟩
  have hcg : clockExp n p K (fun s t => -g s t) = -clockExp n p K g := by
    unfold clockExp
    simp_rw [mul_neg, Finset.sum_neg_distrib, mul_neg]
  rw [hcg]
  linarith [hclk p hp0.le hp1 K (hring.trans (min_le_right _ _))]

theorem variance_count_lower_bound (n : ℕ) (hn : 3 ≤ n) :
    (1 / (2 : ℝ) ^ 41) * ((n + 3 : ℝ) ^ 2) ≤
      torusExp n (fun _ t => ((ones t : ℝ) - ((n + 3) ^ 2 : ℝ) / 2) ^ 2) := by
  apply transfer_lower
  intro p hp0 hp1 K _
  refine block_estimate hn hp0 hp1 (by positivity) patF patF_ne_pat0 _
    (fun _ _ => 4) (fun b => ?_) (fun ω => ?_)
  · rw [← Finset.sum_mul, sum_clockWeight_eq_one]
    norm_num
  refine sum_state_fiber_pairing (n := n) patF patF_ne_pat0
    (fun s => (ones (execFin (torusGraph n) false s ω) : ℝ) - (n+3 : ℝ)^2 / 2)
    (fun _ => 4) ?_
  intro s
  let A := activeBlocks patF s
  let z := canonState patF s
  have hz : ∀ b ∈ A, ∀ u, z (sqSite n b u) = pat0 u := by
    intro b hb u
    unfold z canonState
    rw [if_pos ⟨b,hb,u,rfl⟩]
    rfl
  refine ⟨outsideTile A (execFin (torusGraph n) false z ω) - (n+3 : ℝ)^2/2, fun ε => ?_⟩
  have h := execList_patchF n z A hz ε (List.ofFn ω)
  rw [patch_count A (execFin (torusGraph n) false (patchState patF z A ε) ω)
    (execFin (torusGraph n) false z ω) patF ε sum_patF_ones h.1 h.2]
  abel

theorem variance_diff_lower_bound (n : ℕ) (hn : 3 ≤ n) :
    (1 / (2 : ℝ) ^ 46) * ((n + 3 : ℝ) ^ 2) ≤
      torusExp n (fun s t => ((ones t : ℝ) - (ones s : ℝ)) ^ 2) := by
  apply transfer_lower
  intro p hp0 hp1 K hprob
  let center (b : Tiles n) := sqSite n b (⟨2,by omega⟩,⟨2,by omega⟩)
  let quiet (ω : Fin K → Site n → Bool) b := ∀ i, ω i (center b) = false
  let Δ (ω : Fin K → Site n → Bool) b : ℝ := if quiet ω b then 0 else -1
  refine block_estimate hn hp0 hp1 (by positivity) patD patD_ne_pat0 _ Δ ?_ ?_
  · intro b
    have hs (ω) : Δ ω b ^ 2 = 1 - if quiet ω b then (1:ℝ) else 0 := by
      unfold Δ
      split <;> norm_num
    simp only [hs, mul_sub, mul_one, Finset.sum_sub_distrib, sum_clockWeight_eq_one,
      mul_ite, mul_zero, ← Finset.sum_filter]
    have hq := sum_clockWeight_no_ring_site p K Finset.univ (center b)
    simp only [Finset.card_univ, Fintype.card_fin, Finset.mem_univ, forall_true_left] at hq
    unfold quiet
    rw [hq]
    linarith
  intro ω
  refine sum_state_fiber_pairing (n := n) patD patD_ne_pat0
    (fun s => (ones (execFin (torusGraph n) false s ω) : ℝ) - (ones s : ℝ)) (Δ ω) ?_
  intro s
  let A := activeBlocks patD s
  let z := canonState patD s
  have hz : ∀ b ∈ A, ∀ u, z (sqSite n b u) = pat0 u := by
    intro b hb u
    unfold z canonState
    rw [if_pos ⟨b,hb,u,rfl⟩]
    rfl
  refine ⟨outsideTile A (execFin (torusGraph n) false z ω) - outsideTile A z, fun ε => ?_⟩
  have h := execList_patchD n z A hz ε (List.ofFn ω)
  let e (b : {b // b ∈ A}) := decide (ε b = true ∧ quiet ω b.val)
  have hi (b : {b // b ∈ A}) (u) :
      execFin (torusGraph n) false (patchState patD z A ε) ω (sqSite n b.val u) =
        if e b then patD u else pat0 u := by
    simpa [e, quiet, center, List.mem_ofFn, execFin] using h.1 b u
  rw [patch_count A _ (execFin (torusGraph n) false z ω) patD e sum_patD_ones hi h.2,
    patch_count A _ z patD ε sum_patD_ones (patchState_in_block patD z A ε)
      (patchState_out_block patD z A ε), add_sub_add_comm, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hq : quiet ω b.val <;> cases he : ε b <;> simp [e, Δ, hq, he]


end MO270761


/-!
# Module 4B: Covariance Decay, Subset Variance, Covariance Limit, and 4-Block Coupling (`H1` for `countLaw` & `D`)

Parametric on `hloc : LocalApproxSpec` (proved in `Locality.lean`), this module establishes:
1. Box geometry (`card_torusDist_le`, `embedBox_injective`, `embedBox_disjoint`).
2. Marginalization (`torusWeight_restrict_inj`) and disjoint-support independence (`torusWeight_indep_disjoint`).
3. Exponential covariance decay (`cov_exp_decay`), subset variance bound `O(|A|)` (`subset_var_bound`),
   and Cauchy convergence `Var(S_n) / (n + 3)^2 → τ^2 > 0` (`var_limit_exists`).
4. 4-block `L^2` coupling (`four_block_charFun_tendsto`) and `H1` for `countLaw` (`H1_countLaw`).
-/

namespace MO270761

open MeasureTheory ProbabilityTheory Filter BigOperators Topology
open OMA.S_mo_270761

/-! ## 1. Torus distance & box embedding geometry -/

lemma finDist_le_half {m : ℕ} (a b : Fin m) : finDist a b ≤ m / 2 := by
  unfold finDist
  have ha := a.isLt; have hb := b.isLt
  have h1 : (a.val + m - b.val) % m + (b.val + m - a.val) % m = 0 ∨
      (a.val + m - b.val) % m + (b.val + m - a.val) % m = m := by
    by_cases h : a.val = b.val
    · left; rw [h]; simp
    · right
      rcases lt_or_gt_of_ne h with hlt | hgt
      · have e1 : (a.val + m - b.val) % m = a.val + m - b.val := Nat.mod_eq_of_lt (by omega)
        have e2 : (b.val + m - a.val) % m = b.val - a.val := by
          have : b.val + m - a.val = (b.val - a.val) + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      · have e1 : (a.val + m - b.val) % m = a.val - b.val := by
          have : a.val + m - b.val = (a.val - b.val) + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have e2 : (b.val + m - a.val) % m = b.val + m - a.val := Nat.mod_eq_of_lt (by omega)
        omega
  omega

lemma torusDist_le_half (n : ℕ) (u v : Site n) : torusDist n u v ≤ (n + 3) / 2 :=
  max_le (finDist_le_half u.1 v.1) (finDist_le_half u.2 v.2)

lemma card_finDist_le {m : ℕ} [NeZero m] (a : Fin m) (d : ℕ) :
    (Finset.univ.filter (fun x : Fin m => finDist a x ≤ d)).card ≤ 2 * d + 2 := by
  have hm : 0 < m := NeZero.pos m
  let f₁ : ℕ → Fin m := fun k => ⟨(a.val + k) % m, Nat.mod_lt _ hm⟩
  let f₂ : ℕ → Fin m := fun k => ⟨(a.val + m - k % m) % m, Nat.mod_lt _ hm⟩
  have hsub : Finset.univ.filter (fun x : Fin m => finDist a x ≤ d) ⊆
      (Finset.range (d + 1)).image f₁ ∪ (Finset.range (d + 1)).image f₂ := by
    intro x hx
    have hd : finDist a x ≤ d := (Finset.mem_filter.mp hx).2
    unfold finDist at hd
    rw [min_le_iff] at hd
    rw [Finset.mem_union]
    rcases hd with h1 | h2
    · right
      refine Finset.mem_image.mpr ⟨(a.val + m - x.val) % m,
        Finset.mem_range.mpr (by omega), ?_⟩
      ext; dsimp [f₂]
      have ha := a.isLt; have hx' := x.isLt
      have hmod : (a.val + m - x.val) % m % m = (a.val + m - x.val) % m := Nat.mod_mod _ _
      rw [hmod]
      by_cases hax : x.val ≤ a.val
      · have e1 : (a.val + m - x.val) % m = a.val - x.val := by
          have : a.val + m - x.val = (a.val - x.val) + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [e1]
        have : a.val + m - (a.val - x.val) = x.val + m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hx']
      · have e1 : (a.val + m - x.val) % m = a.val + m - x.val := Nat.mod_eq_of_lt (by omega)
        rw [e1]
        have : a.val + m - (a.val + m - x.val) = x.val := by omega
        rw [this, Nat.mod_eq_of_lt hx']
    · left
      refine Finset.mem_image.mpr ⟨(x.val + m - a.val) % m,
        Finset.mem_range.mpr (by omega), ?_⟩
      ext; dsimp [f₁]
      have ha := a.isLt; have hx' := x.isLt
      by_cases hax : a.val ≤ x.val
      · have e1 : (x.val + m - a.val) % m = x.val - a.val := by
          have : x.val + m - a.val = (x.val - a.val) + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [e1]
        have : a.val + (x.val - a.val) = x.val := by omega
        rw [this, Nat.mod_eq_of_lt hx']
      · have e1 : (x.val + m - a.val) % m = x.val + m - a.val := Nat.mod_eq_of_lt (by omega)
        rw [e1]
        have : a.val + (x.val + m - a.val) = x.val + m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hx']
  calc
    (Finset.univ.filter (fun x : Fin m => finDist a x ≤ d)).card
        ≤ ((Finset.range (d + 1)).image f₁ ∪ (Finset.range (d + 1)).image f₂).card :=
          Finset.card_le_card hsub
    _ ≤ ((Finset.range (d + 1)).image f₁).card + ((Finset.range (d + 1)).image f₂).card :=
          Finset.card_union_le _ _
    _ ≤ (Finset.range (d + 1)).card + (Finset.range (d + 1)).card :=
          add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * d + 2 := by simp; omega

lemma card_torusDist_le (n : ℕ) (u : Site n) (d : ℕ) :
    (Finset.univ.filter (fun v : Site n => torusDist n u v ≤ d)).card ≤ (2 * d + 2) ^ 2 := by
  have hsub : Finset.univ.filter (fun v : Site n => torusDist n u v ≤ d) ⊆
      (Finset.univ.filter (fun x : Fin (n + 3) => finDist u.1 x ≤ d)) ×ˢ
      (Finset.univ.filter (fun y : Fin (n + 3) => finDist u.2 y ≤ d)) := by
    intro ⟨x, y⟩ h
    simp only [torusDist, max_le_iff, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_product] at h ⊢
    exact h
  calc
    (Finset.univ.filter (fun v : Site n => torusDist n u v ≤ d)).card
        ≤ ((Finset.univ.filter (fun x : Fin (n + 3) => finDist u.1 x ≤ d)) ×ˢ
           (Finset.univ.filter (fun y : Fin (n + 3) => finDist u.2 y ≤ d))).card :=
          Finset.card_le_card hsub
    _ = (Finset.univ.filter (fun x : Fin (n + 3) => finDist u.1 x ≤ d)).card *
        (Finset.univ.filter (fun y : Fin (n + 3) => finDist u.2 y ≤ d)).card :=
          Finset.card_product _ _
    _ ≤ (2 * d + 2) * (2 * d + 2) :=
          Nat.mul_le_mul (card_finDist_le u.1 d) (card_finDist_le u.2 d)
    _ = (2 * d + 2) ^ 2 := (sq _).symm

lemma embedBox_injective_swap (n L : ℕ) (hL : 2 * L + 1 ≤ n + 3) (v : Site n) :
    Function.Injective (embedBox n L v) := by
  intro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ h
  simp only [embedBox, Prod.mk.injEq, Fin.ext_iff] at h
  have hLlt : L % (n + 3) = L := Nat.mod_eq_of_lt (by omega)
  rw [hLlt] at h
  have hcancel : ∀ (c x y : ℕ), c < n + 3 → x < n + 3 → y < n + 3 →
      (c + x + (n + 3) - L) % (n + 3) = (c + y + (n + 3) - L) % (n + 3) → x = y := by
    intro c x y hc hx hy heq
    have h1 : ((c + x + (n + 3) - L) + (n + 3 - c + L)) % (n + 3) =
              ((c + y + (n + 3) - L) + (n + 3 - c + L)) % (n + 3) := by
      rw [Nat.add_mod, heq, ← Nat.add_mod]
    have hl : (c + x + (n + 3) - L) + (n + 3 - c + L) = x + 2 * (n + 3) := by omega
    have hr : (c + y + (n + 3) - L) + (n + 3 - c + L) = y + 2 * (n + 3) := by omega
    rw [hl, hr, Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h1
    exact h1
  have h1 : a₁.val = b₁.val := hcancel v.1.val a₁.val b₁.val v.1.isLt (by omega) (by omega) h.1
  have h2 : a₂.val = b₂.val := hcancel v.2.val a₂.val b₂.val v.2.isLt (by omega) (by omega) h.2
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)

lemma finDist_le_of_embed_eq {m L : ℕ} (hL : 2 * L + 1 ≤ m) {u v : Fin m}
    {a b : Fin (2 * L + 1)}
    (h : (u.val + a.val + m - L % m) % m = (v.val + b.val + m - L % m) % m) :
    finDist u v ≤ 2 * L := by
  have hLm : L % m = L := Nat.mod_eq_of_lt (by omega)
  rw [hLm] at h
  have hu := u.isLt; have hv := v.isLt; have ha := a.isLt; have hb := b.isLt
  unfold finDist
  rw [min_le_iff]
  by_cases hab : a.val ≤ b.val
  · left
    -- `u + a ≡ v + b (mod m)` so `(u + m - v) ≡ b - a (mod m)`
    have hcongr : (u.val + m - v.val) % m = b.val - a.val := by
      have h1 : ((u.val + a.val + m - L) + (m - a.val + L)) % m =
                ((v.val + b.val + m - L) + (m - a.val + L)) % m := by
        rw [Nat.add_mod, h, ← Nat.add_mod]
      have hl : (u.val + a.val + m - L) + (m - a.val + L) = u.val + 2 * m := by omega
      have hr : (v.val + b.val + m - L) + (m - a.val + L) = v.val + (b.val - a.val) + 2 * m := by omega
      rw [hl, hr] at h1
      have h2 : u.val % m = (v.val + (b.val - a.val)) % m := by
        simpa [Nat.add_mul_mod_self_right] using h1
      have h3 : (u.val + m - v.val) % m = b.val - a.val := by
        have hv1 : u.val = (v.val + (b.val - a.val)) % m := by
          rw [Nat.mod_eq_of_lt hu] at h2; exact h2
        by_cases hlt : v.val + (b.val - a.val) < m
        · rw [Nat.mod_eq_of_lt hlt] at hv1
          have h4 : u.val + m - v.val = (b.val - a.val) + m := by omega
          rw [h4, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · have hsub : (v.val + (b.val - a.val)) % m = v.val + (b.val - a.val) - m := by
            have h4 : v.val + (b.val - a.val) = (v.val + (b.val - a.val) - m) + m := by omega
            conv_lhs => rw [h4]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hsub] at hv1
          have h4 : u.val + m - v.val = b.val - a.val := by omega
          rw [h4, Nat.mod_eq_of_lt (by omega)]
      exact h3
    omega
  · right
    have hba : b.val ≤ a.val := by omega
    have hcongr : (v.val + m - u.val) % m = a.val - b.val := by
      have h1 : ((v.val + b.val + m - L) + (m - b.val + L)) % m =
                ((u.val + a.val + m - L) + (m - b.val + L)) % m := by
        rw [Nat.add_mod, h.symm, ← Nat.add_mod]
      have hl : (v.val + b.val + m - L) + (m - b.val + L) = v.val + 2 * m := by omega
      have hr : (u.val + a.val + m - L) + (m - b.val + L) = u.val + (a.val - b.val) + 2 * m := by omega
      rw [hl, hr] at h1
      have h2 : v.val % m = (u.val + (a.val - b.val)) % m := by
        simpa [Nat.add_mul_mod_self_right] using h1
      have h3 : (v.val + m - u.val) % m = a.val - b.val := by
        have hv1 : v.val = (u.val + (a.val - b.val)) % m := by
          rw [Nat.mod_eq_of_lt hv] at h2; exact h2
        by_cases hlt : u.val + (a.val - b.val) < m
        · rw [Nat.mod_eq_of_lt hlt] at hv1
          have h4 : v.val + m - u.val = (a.val - b.val) + m := by omega
          rw [h4, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · have hsub : (u.val + (a.val - b.val)) % m = u.val + (a.val - b.val) - m := by
            have h4 : u.val + (a.val - b.val) = (u.val + (a.val - b.val) - m) + m := by omega
            conv_lhs => rw [h4]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hsub] at hv1
          have h4 : v.val + m - u.val = a.val - b.val := by omega
          rw [h4, Nat.mod_eq_of_lt (by omega)]
      exact h3
    omega

lemma embedBox_disjoint (n L : ℕ) (hL : 2 * L + 1 ≤ n + 3) (u v : Site n)
    (hd : 2 * L + 1 ≤ torusDist n u v) :
    Disjoint (Finset.univ.image (embedBox n L u)) (Finset.univ.image (embedBox n L v)) := by
  rw [Finset.disjoint_left]
  intro w hwu hwv
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hwu
  obtain ⟨b, _, hab⟩ := Finset.mem_image.mp hwv
  simp only [embedBox, Prod.mk.injEq, Fin.ext_iff] at hab
  have h1 := finDist_le_of_embed_eq hL hab.1.symm
  have h2 := finDist_le_of_embed_eq hL hab.2.symm
  have htd : torusDist n u v ≤ 2 * L := max_le h1 h2
  omega

/-! ## 2. Product-space marginalization & disjoint-support independence -/

/-- Splitting `clockWeight p K` across a subset `A : Finset V` and its complement. -/
lemma clockWeight_split {V : Type} [Fintype V] [DecidableEq V] (p : ℝ) (K : ℕ)
    (A : Finset V) (ω : Fin K → V → Bool) :
    clockWeight p K ω =
      clockWeight p K (fun t (v : {v // v ∈ A}) => ω t v.1) *
      clockWeight p K (fun t (v : {v // v ∉ A}) => ω t v.1) := by
  unfold clockWeight
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro t _
  unfold bernWeight
  convert (Fintype.prod_subtype_mul_prod_subtype (fun v => v ∈ A)
    (fun v => if ω t v then p else 1 - p)).symm

/-- Bijection splitting `Fin K → V → Bool` into `A` and `Aᶜ`. -/
def clockSplitEquiv {V : Type} [DecidableEq V] (K : ℕ) (A : Finset V) :
    (Fin K → V → Bool) ≃
      (Fin K → {v // v ∈ A} → Bool) × (Fin K → {v // v ∉ A} → Bool) where
  toFun ω := (fun t v => ω t v.1, fun t v => ω t v.1)
  invFun p t v := if hv : v ∈ A then p.1 t ⟨v, hv⟩ else p.2 t ⟨v, hv⟩
  left_inv ω := by ext t v; by_cases hv : v ∈ A <;> simp [hv]
  right_inv p := by
    ext t ⟨v, hv⟩
    · simp [hv]
    · simp [hv]

/-- Marginalization over sites outside an injective embedding `φ : α → Site n`. -/
lemma torusWeight_restrict_inj {α : Type} [Fintype α] [DecidableEq α]
    (n : ℕ) (p : ℝ) (K : ℕ) (φ : α → Site n) (hφ : Function.Injective φ)
    (f : (α → Bool) → (Fin K → α → Bool) → ℝ) :
    ∑ s : State n, ∑ ω : Fin K → Site n → Bool,
      torusWeight n p K s ω * f (fun a => s (φ a)) (fun t a => ω t (φ a)) =
    (Fintype.card (α → Bool) : ℝ)⁻¹ *
      ∑ s' : α → Bool, ∑ ω' : Fin K → α → Bool, clockWeight p K ω' * f s' ω' := by
  let A : Finset (Site n) := Finset.univ.image φ
  let eA : α ≃ {v // v ∈ A} :=
    Equiv.ofBijective (fun a => ⟨φ a, Finset.mem_image_of_mem φ (Finset.mem_univ a)⟩)
      ⟨fun a₁ a₂ h => hφ (congrArg Subtype.val h),
       fun ⟨v, hv⟩ => by
         obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hv
         exact ⟨a, rfl⟩⟩
  let eS : State n ≃ ({v // v ∈ A} → Bool) × ({v // v ∉ A} → Bool) :=
    Equiv.piEquivPiSubtypeProd (fun v => v ∈ A) (fun _ => Bool)
  let eW := clockSplitEquiv (V := Site n) K A
  have hcardS : (Fintype.card (State n) : ℝ) =
      (Fintype.card ({v // v ∈ A} → Bool) : ℝ) * (Fintype.card ({v // v ∉ A} → Bool) : ℝ) := by
    have h := Fintype.card_congr eS
    rw [Fintype.card_prod] at h
    exact_mod_cast h
  have hcardA : Fintype.card ({v // v ∈ A} → Bool) = Fintype.card (α → Bool) :=
    Fintype.card_congr (Equiv.arrowCongr eA.symm (Equiv.refl Bool))
  unfold torusWeight
  rw [← Equiv.sum_comp eS.symm, Fintype.sum_prod_type]
  simp_rw [← Equiv.sum_comp eW.symm, Fintype.sum_prod_type]
  have hinner : ∀ (s₁ : {v // v ∈ A} → Bool) (s₂ : {v // v ∉ A} → Bool)
      (ω₁ : Fin K → {v // v ∈ A} → Bool) (ω₂ : Fin K → {v // v ∉ A} → Bool),
      ((Fintype.card (State n) : ℝ)⁻¹ * clockWeight p K (eW.symm (ω₁, ω₂))) *
        f (fun a => eS.symm (s₁, s₂) (φ a)) (fun t a => eW.symm (ω₁, ω₂) t (φ a)) =
      ((Fintype.card ({v // v ∉ A} → Bool) : ℝ)⁻¹ * clockWeight p K ω₂) *
      (((Fintype.card (α → Bool) : ℝ)⁻¹ * clockWeight p K ω₁) *
        f (fun a => s₁ (eA a)) (fun t a => ω₁ t (eA a))) := by
    intro s₁ s₂ ω₁ ω₂
    have hcw : clockWeight p K (eW.symm (ω₁, ω₂)) = clockWeight p K ω₁ * clockWeight p K ω₂ := by
      rw [clockWeight_split p K A]
      congr 1
      · congr 1; ext t ⟨v, hv⟩; simp [eW, clockSplitEquiv, hv]
      · congr 1; ext t ⟨v, hv⟩; simp [eW, clockSplitEquiv, hv]
    have hs : (fun a => eS.symm (s₁, s₂) (φ a)) = fun a => s₁ (eA a) := by
      ext a
      have hm : φ a ∈ A := Finset.mem_image_of_mem φ (Finset.mem_univ a)
      simp only [eS, Equiv.piEquivPiSubtypeProd_symm_apply, dif_pos hm]; rfl
    have hω : (fun t a => eW.symm (ω₁, ω₂) t (φ a)) = fun t a => ω₁ t (eA a) := by
      ext t a
      have hm : φ a ∈ A := Finset.mem_image_of_mem φ (Finset.mem_univ a)
      simp only [eW, clockSplitEquiv, Equiv.coe_fn_symm_mk, dif_pos hm]; rfl
    rw [hcw, hs, hω, hcardS, hcardA, mul_inv_rev]
    ring
  simp_rw [hinner]
  -- Sum out `ω₂` (gives 1) and `s₂` (gives 1)!
  have hsum_ω₂ : ∀ (s₁ : {v // v ∈ A} → Bool) (ω₁ : Fin K → {v // v ∈ A} → Bool),
      ∑ ω₂ : Fin K → {v // v ∉ A} → Bool,
        ((Fintype.card ({v // v ∉ A} → Bool) : ℝ)⁻¹ * clockWeight p K ω₂) *
        (((Fintype.card (α → Bool) : ℝ)⁻¹ * clockWeight p K ω₁) *
          f (fun a => s₁ (eA a)) (fun t a => ω₁ t (eA a))) =
      (Fintype.card ({v // v ∉ A} → Bool) : ℝ)⁻¹ *
        (((Fintype.card (α → Bool) : ℝ)⁻¹ * clockWeight p K ω₁) *
          f (fun a => s₁ (eA a)) (fun t a => ω₁ t (eA a))) := by
    intro s₁ ω₁
    rw [← Finset.sum_mul, ← Finset.mul_sum, sum_clockWeight_eq_one, mul_one]
  simp_rw [hsum_ω₂]
  have hpull_ω₁ : ∀ s₁ : {v // v ∈ A} → Bool,
      ∑ ω₁ : Fin K → {v // v ∈ A} → Bool,
        (Fintype.card ({v // v ∉ A} → Bool) : ℝ)⁻¹ *
          (((Fintype.card (α → Bool) : ℝ)⁻¹ * clockWeight p K ω₁) *
            f (fun a => s₁ (eA a)) (fun t a => ω₁ t (eA a))) =
      (Fintype.card ({v // v ∉ A} → Bool) : ℝ)⁻¹ *
        ∑ ω₁ : Fin K → {v // v ∈ A} → Bool,
          ((Fintype.card (α → Bool) : ℝ)⁻¹ * clockWeight p K ω₁) *
            f (fun a => s₁ (eA a)) (fun t a => ω₁ t (eA a)) :=
    fun s₁ => (Finset.mul_sum _ _ _).symm
  simp_rw [hpull_ω₁]
  have hsum_s₂ : ∀ s₁ : {v // v ∈ A} → Bool,
      ∑ _s₂ : {v // v ∉ A} → Bool,
        (Fintype.card ({v // v ∉ A} → Bool) : ℝ)⁻¹ *
          ∑ ω₁ : Fin K → {v // v ∈ A} → Bool,
            ((Fintype.card (α → Bool) : ℝ)⁻¹ * clockWeight p K ω₁) *
              f (fun a => s₁ (eA a)) (fun t a => ω₁ t (eA a)) =
      ∑ ω₁ : Fin K → {v // v ∈ A} → Bool,
        ((Fintype.card (α → Bool) : ℝ)⁻¹ * clockWeight p K ω₁) *
          f (fun a => s₁ (eA a)) (fun t a => ω₁ t (eA a)) := by
    intro s₁
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
    have hne : (Fintype.card ({v // v ∉ A} → Bool) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [mul_inv_cancel₀ hne, one_mul]
  simp_rw [hsum_s₂]
  -- Finally reindex `s₁` and `ω₁` along `eA`!
  let eSA : (α → Bool) ≃ ({v // v ∈ A} → Bool) := Equiv.arrowCongr eA (Equiv.refl Bool)
  let eWA : (Fin K → α → Bool) ≃ (Fin K → {v // v ∈ A} → Bool) :=
    Equiv.arrowCongr (Equiv.refl (Fin K)) eSA
  rw [← Equiv.sum_comp eSA, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s' _
  rw [← Equiv.sum_comp eWA, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω' _
  have hcw : clockWeight p K (eWA ω') = clockWeight p K ω' := by
    unfold clockWeight
    apply Finset.prod_congr rfl
    intro t _
    unfold bernWeight
    exact Equiv.prod_comp eA.symm (fun a => if ω' t a then p else 1 - p)
  have hs' : (fun a => eSA s' (eA a)) = s' := by ext a; simp [eSA]
  have hω' : (fun t a => eWA ω' t (eA a)) = ω' := by ext t a; simp [eWA, eSA]
  rw [hcw, hs', hω', mul_assoc]

/-- Disjoint-support independence on `(State n, Fin K → Site n → Bool)`. -/
lemma torusWeight_indep_disjoint (n : ℕ) (p : ℝ) (K : ℕ)
    (A B : Finset (Site n)) (hAB : Disjoint A B)
    (f₁ f₂ : State n → (Fin K → Site n → Bool) → ℝ)
    (hf₁ : ∀ s₁ s₂ ω₁ ω₂, (∀ v ∈ A, s₁ v = s₂ v) → (∀ t, ∀ v ∈ A, ω₁ t v = ω₂ t v) →
      f₁ s₁ ω₁ = f₁ s₂ ω₂)
    (hf₂ : ∀ s₁ s₂ ω₁ ω₂, (∀ v ∈ B, s₁ v = s₂ v) → (∀ t, ∀ v ∈ B, ω₁ t v = ω₂ t v) →
      f₂ s₁ ω₁ = f₂ s₂ ω₂) :
    (∑ s : State n, ∑ ω : Fin K → Site n → Bool,
      torusWeight n p K s ω * (f₁ s ω * f₂ s ω)) =
    (∑ s : State n, ∑ ω : Fin K → Site n → Bool, torusWeight n p K s ω * f₁ s ω) *
    (∑ s : State n, ∑ ω : Fin K → Site n → Bool, torusWeight n p K s ω * f₂ s ω) := by
  let eS : State n ≃ ({v // v ∈ A} → Bool) × ({v // v ∉ A} → Bool) :=
    Equiv.piEquivPiSubtypeProd (fun v => v ∈ A) (fun _ => Bool)
  let eW := clockSplitEquiv (V := Site n) K A
  have hcardS : (Fintype.card (State n) : ℝ) =
      (Fintype.card ({v // v ∈ A} → Bool) : ℝ) * (Fintype.card ({v // v ∉ A} → Bool) : ℝ) := by
    have h := Fintype.card_congr eS; rw [Fintype.card_prod] at h; exact_mod_cast h
  let s0 : {v // v ∈ A} → Bool := fun _ => false
  let s0' : {v // v ∉ A} → Bool := fun _ => false
  let ω0 : Fin K → {v // v ∈ A} → Bool := fun _ _ => false
  let ω0' : Fin K → {v // v ∉ A} → Bool := fun _ _ => false
  let g₁ (s₁ : {v // v ∈ A} → Bool) (ω₁ : Fin K → {v // v ∈ A} → Bool) : ℝ :=
    f₁ (eS.symm (s₁, s0')) (eW.symm (ω₁, ω0'))
  let g₂ (s₂ : {v // v ∉ A} → Bool) (ω₂ : Fin K → {v // v ∉ A} → Bool) : ℝ :=
    f₂ (eS.symm (s0, s₂)) (eW.symm (ω0, ω₂))
  have hg₁ : ∀ s₁ s₂ ω₁ ω₂, f₁ (eS.symm (s₁, s₂)) (eW.symm (ω₁, ω₂)) = g₁ s₁ ω₁ := fun s₁ s₂ ω₁ ω₂ =>
    hf₁ _ _ _ _ (fun v hv => by simp [eS, hv]) (fun t v hv => by simp [eW, clockSplitEquiv, hv])
  have hg₂ : ∀ s₁ s₂ ω₁ ω₂, f₂ (eS.symm (s₁, s₂)) (eW.symm (ω₁, ω₂)) = g₂ s₂ ω₂ := fun s₁ s₂ ω₁ ω₂ => by
    apply hf₂
    · intro v hv
      have hna : v ∉ A := Finset.disjoint_right.mp hAB hv
      simp [eS, hna]
    · intro t v hv
      have hna : v ∉ A := Finset.disjoint_right.mp hAB hv
      simp [eW, clockSplitEquiv, hna]
  have hcw : ∀ ω₁ ω₂, clockWeight p K (eW.symm (ω₁, ω₂)) = clockWeight p K ω₁ * clockWeight p K ω₂ := by
    intro ω₁ ω₂
    rw [clockWeight_split p K A]
    congr 1
    · congr 1; ext t ⟨v, hv⟩; simp [eW, clockSplitEquiv, hv]
    · congr 1; ext t ⟨v, hv⟩; simp [eW, clockSplitEquiv, hv]
  let W₁ := ∑ s₁ : {v // v ∈ A} → Bool, ∑ ω₁ : Fin K → {v // v ∈ A} → Bool,
      ((Fintype.card ({v // v ∈ A} → Bool) : ℝ)⁻¹ * clockWeight p K ω₁) * g₁ s₁ ω₁
  let W₂ := ∑ s₂ : {v // v ∉ A} → Bool, ∑ ω₂ : Fin K → {v // v ∉ A} → Bool,
      ((Fintype.card ({v // v ∉ A} → Bool) : ℝ)⁻¹ * clockWeight p K ω₂) * g₂ s₂ ω₂
  have hsum1_A : ∑ s₁ : {v // v ∈ A} → Bool, ∑ ω₁ : Fin K → {v // v ∈ A} → Bool,
      ((Fintype.card ({v // v ∈ A} → Bool) : ℝ)⁻¹ * clockWeight p K ω₁) = 1 := by
    have hi : ∑ ω₁ : Fin K → {v // v ∈ A} → Bool,
        ((Fintype.card ({v // v ∈ A} → Bool) : ℝ)⁻¹ * clockWeight p K ω₁) =
        (Fintype.card ({v // v ∈ A} → Bool) : ℝ)⁻¹ := by
      rw [← Finset.mul_sum, sum_clockWeight_eq_one, mul_one]
    simp_rw [hi]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hne : (Fintype.card ({v // v ∈ A} → Bool) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    exact mul_inv_cancel₀ hne
  have hsum1_Ac : ∑ s₂ : {v // v ∉ A} → Bool, ∑ ω₂ : Fin K → {v // v ∉ A} → Bool,
      ((Fintype.card ({v // v ∉ A} → Bool) : ℝ)⁻¹ * clockWeight p K ω₂) = 1 := by
    have hi : ∑ ω₂ : Fin K → {v // v ∉ A} → Bool,
        ((Fintype.card ({v // v ∉ A} → Bool) : ℝ)⁻¹ * clockWeight p K ω₂) =
        (Fintype.card ({v // v ∉ A} → Bool) : ℝ)⁻¹ := by
      rw [← Finset.mul_sum, sum_clockWeight_eq_one, mul_one]
    simp_rw [hi]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hne : (Fintype.card ({v // v ∉ A} → Bool) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    exact mul_inv_cancel₀ hne
  have hprod_eval : ∀ (h₁ : ({v // v ∈ A} → Bool) → (Fin K → {v // v ∈ A} → Bool) → ℝ)
      (h₂ : ({v // v ∉ A} → Bool) → (Fin K → {v // v ∉ A} → Bool) → ℝ),
      ∑ s : State n, ∑ ω : Fin K → Site n → Bool,
        torusWeight n p K s ω * (h₁ (eS s).1 (eW ω).1 * h₂ (eS s).2 (eW ω).2) =
      (∑ s₁, ∑ ω₁, ((Fintype.card ({v // v ∈ A} → Bool) : ℝ)⁻¹ * clockWeight p K ω₁) * h₁ s₁ ω₁) *
      (∑ s₂, ∑ ω₂, ((Fintype.card ({v // v ∉ A} → Bool) : ℝ)⁻¹ * clockWeight p K ω₂) * h₂ s₂ ω₂) := by
    intro h₁ h₂
    unfold torusWeight
    rw [← Equiv.sum_comp eS.symm, Fintype.sum_prod_type]
    simp_rw [← Equiv.sum_comp eW.symm, Fintype.sum_prod_type, Equiv.apply_symm_apply,
      hcw, hcardS, mul_inv_rev]
    have hrearr : ∀ s₁ s₂ ω₁ ω₂,
        ((Fintype.card ({v // v ∉ A} → Bool) : ℝ)⁻¹ * (Fintype.card ({v // v ∈ A} → Bool) : ℝ)⁻¹ *
          (clockWeight p K ω₁ * clockWeight p K ω₂)) * (h₁ s₁ ω₁ * h₂ s₂ ω₂) =
        (((Fintype.card ({v // v ∈ A} → Bool) : ℝ)⁻¹ * clockWeight p K ω₁) * h₁ s₁ ω₁) *
        (((Fintype.card ({v // v ∉ A} → Bool) : ℝ)⁻¹ * clockWeight p K ω₂) * h₂ s₂ ω₂) := fun _ _ _ _ => by ring
    simp_rw [hrearr, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro s₁ _
    rw [← Finset.mul_sum]
  have hL : ∑ s : State n, ∑ ω : Fin K → Site n → Bool,
      torusWeight n p K s ω * (f₁ s ω * f₂ s ω) = W₁ * W₂ := by
    have hcongr : ∀ s ω, f₁ s ω * f₂ s ω = g₁ (eS s).1 (eW ω).1 * g₂ (eS s).2 (eW ω).2 := by
      intro s ω
      have hs := (eS.symm_apply_apply s).symm
      have hω := (eW.symm_apply_apply ω).symm
      conv_lhs => rw [hs, hω]
      rw [hg₁, hg₂]
    simp_rw [hcongr]
    exact hprod_eval g₁ g₂
  have hR1 : ∑ s : State n, ∑ ω : Fin K → Site n → Bool,
      torusWeight n p K s ω * f₁ s ω = W₁ := by
    have hcongr : ∀ s ω, f₁ s ω = g₁ (eS s).1 (eW ω).1 * (1 : ℝ) := by
      intro s ω; rw [mul_one]
      have hs := (eS.symm_apply_apply s).symm; have hω := (eW.symm_apply_apply ω).symm
      conv_lhs => rw [hs, hω]
      rw [hg₁]
    simp_rw [hcongr]
    rw [hprod_eval g₁ (fun _ _ => 1)]
    simp only [mul_one]
    rw [hsum1_Ac, mul_one]
  have hR2 : ∑ s : State n, ∑ ω : Fin K → Site n → Bool,
      torusWeight n p K s ω * f₂ s ω = W₂ := by
    have hcongr : ∀ s ω, f₂ s ω = (1 : ℝ) * g₂ (eS s).2 (eW ω).2 := by
      intro s ω; rw [one_mul]
      have hs := (eS.symm_apply_apply s).symm; have hω := (eW.symm_apply_apply ω).symm
      conv_lhs => rw [hs, hω]
      rw [hg₂]
    simp_rw [hcongr]
    rw [hprod_eval (fun _ _ => 1) g₂]
    simp only [mul_one]
    rw [hsum1_A, one_mul]
  rw [hL, hR1, hR2]

/-! ## 3. Single-site observables, exponential covariance decay, subset variance, and Cauchy limit -/

/-- Centered single-site observable for `countLaw` (`F - N/2`). -/
noncomputable def obsCount (_a b : Bool) : ℝ := if b then (1 / 2 : ℝ) else -(1 / 2 : ℝ)

/-- Centered single-site observable for `D = F - I`. -/
def obsDiff (a b : Bool) : ℝ := (if b then (1 : ℝ) else 0) - (if a then (1 : ℝ) else 0)

lemma obsCount_bd (a b : Bool) : |obsCount a b| ≤ 1 := by
  cases b <;> simp [obsCount] <;> norm_num

lemma obsCount_anti (a b : Bool) : obsCount (!a) (!b) = -obsCount a b := by
  cases b <;> simp [obsCount]

lemma obsDiff_bd (a b : Bool) : |obsDiff a b| ≤ 1 := by
  cases a <;> cases b <;> simp [obsDiff]

lemma obsDiff_anti (a b : Bool) : obsDiff (!a) (!b) = -obsDiff a b := by
  cases a <;> cases b <;> simp [obsDiff]

lemma sum_obsCount_eq (n : ℕ) (s t : State n) :
    ∑ v : Site n, obsCount (s v) (t v) = (ones t : ℝ) - ((n + 3) ^ 2 : ℝ) / 2 := by
  have h1 : ∀ v : Site n, obsCount (s v) (t v) = (if t v = true then (1 : ℝ) else 0) - 1 / 2 := by
    intro v; cases t v <;> (simp [obsCount]; try norm_num)
  simp_rw [h1, Finset.sum_sub_distrib]
  have hones : (∑ v : Site n, if t v = true then (1 : ℝ) else 0) = (ones t : ℝ) := by
    simp [ones, Finset.sum_boole]
  rw [hones, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp [Site, Fintype.card_prod, Fintype.card_fin, sq]
  ring

lemma sum_obsDiff_eq (n : ℕ) (s t : State n) :
    ∑ v : Site n, obsDiff (s v) (t v) = (ones t : ℝ) - (ones s : ℝ) := by
  simp_rw [obsDiff, Finset.sum_sub_distrib]
  simp [ones, Finset.sum_boole]

/-- Helper: `localFinal` depends only on sites in `Finset.univ.image (embedBox n L v)`. -/
lemma localFinal_depends_box (n L K : ℕ) (v : Site n)
    (s₁ s₂ : State n) (ω₁ ω₂ : Fin K → Site n → Bool)
    (hs : ∀ w ∈ Finset.univ.image (embedBox n L v), s₁ w = s₂ w)
    (hω : ∀ t, ∀ w ∈ Finset.univ.image (embedBox n L v), ω₁ t w = ω₂ t w) :
    localFinal n L K v s₁ ω₁ = localFinal n L K v s₂ ω₂ := by
  unfold localFinal
  have hs' : (fun u => s₁ (embedBox n L v u)) = (fun u => s₂ (embedBox n L v u)) :=
    funext (fun u => hs _ (Finset.mem_image_of_mem _ (Finset.mem_univ u)))
  have hω' : (fun t u => ω₁ t (embedBox n L v u)) = (fun t u => ω₂ t (embedBox n L v u)) :=
    funext (fun t => funext (fun u => hω t _ (Finset.mem_image_of_mem _ (Finset.mem_univ u))))
  rw [hs', hω']

/-- **EXPONENTIAL COVARIANCE DECAY** on `torusExp n` for any bounded antisymmetric observable `Y`. -/
theorem cov_exp_decay (hloc : LocalApproxSpec)
    (Y : Bool → Bool → ℝ) (hbd : ∀ a b, |Y a b| ≤ 1) (hanti : ∀ a b, Y (!a) (!b) = -Y a b) :
    ∃ C₁ c₁ : ℝ, 0 < C₁ ∧ 0 < c₁ ∧
      ∀ (n : ℕ) (u v : Site n),
        |torusExp n (fun s t => Y (s u) (t u) * Y (s v) (t v))| ≤
          C₁ * Real.exp (-c₁ * (torusDist n u v : ℝ)) := by
  let c₁ : ℝ := hloc.c / 3
  have hc₁ : 0 < c₁ := by have := hloc.hc; positivity
  let C₁ : ℝ := max (Real.exp (12 * c₁)) ((4 * hloc.C + 4 * hloc.C ^ 2) * Real.exp hloc.c)
  have hC₁ : 0 < C₁ := lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)
  refine ⟨C₁, c₁, hC₁, hc₁, fun n u v => ?_⟩
  let d := torusDist n u v
  by_cases hd : d < 12
  · -- Small distance: `|E[Y_u Y_v]| ≤ 1 ≤ exp(12 c₁) * exp(-c₁ d) ≤ C₁ * exp(-c₁ d)`
    have htriv : |torusExp n (fun s t => Y (s u) (t u) * Y (s v) (t v))| ≤ 1 := by
      unfold torusExp
      have hcard_pos : (0 : ℝ) < (Fintype.card (State n) : ℝ) := by
        exact_mod_cast Fintype.card_pos (α := State n)
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hcard_pos.le)]
      calc
        (Fintype.card (State n) : ℝ)⁻¹ *
            |∑ s : State n, ∑ t : State n, (run ((n + 3) ^ 2) s t).toReal * (Y (s u) (t u) * Y (s v) (t v))|
            ≤ (Fintype.card (State n) : ℝ)⁻¹ *
              ∑ s : State n, ∑ t : State n, (run ((n + 3) ^ 2) s t).toReal * 1 := by
              apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hcard_pos.le)
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun s _ => ?_))
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun t _ => ?_))
              rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, abs_mul]
              exact mul_le_mul_of_nonneg_left
                ((mul_le_mul (hbd _ _) (hbd _ _) (abs_nonneg _) zero_le_one).trans (by norm_num))
                ENNReal.toReal_nonneg
        _ = 1 := by
              have hrun_sum : ∀ s : State n, ∑ t : State n, (run ((n + 3) ^ 2) s t).toReal = 1 := by
                intro s
                have hts := (run ((n + 3) ^ 2) s).tsum_coe
                rw [tsum_fintype] at hts
                rw [← ENNReal.toReal_sum (fun t _ => PMF.apply_ne_top _ t), hts, ENNReal.toReal_one]
              simp_rw [mul_one, hrun_sum]
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
              exact inv_mul_cancel₀ hcard_pos.ne'
    have h1 : (1 : ℝ) ≤ Real.exp (12 * c₁) * Real.exp (-c₁ * (d : ℝ)) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by
        have hd' : (d : ℝ) ≤ 12 := by exact_mod_cast hd.le
        nlinarith)
    have h2 : Real.exp (12 * c₁) * Real.exp (-c₁ * (d : ℝ)) ≤ C₁ * Real.exp (-c₁ * (d : ℝ)) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    exact htriv.trans (h1.trans h2)
  · -- Large distance `d ≥ 12`: use radius `L = d / 3`!
    push Not at hd
    let L : ℕ := d / 3
    have hd_half : d ≤ (n + 3) / 2 := torusDist_le_half n u v
    have h4L : 4 * L + 4 ≤ n + 3 := by omega
    have h2L : 2 * L + 1 ≤ d := by omega
    have hdisj : Disjoint (Finset.univ.image (embedBox n L u))
        (Finset.univ.image (embedBox n L v)) :=
      embedBox_disjoint n L (by omega) u v h2L
    -- Bound `|clockExp n p K (Y_u * Y_v)| ≤ (4 * C + 4 * C^2) * exp(-c * L)` for any valid `p, K`!
    have hclk : ∀ {p : ℝ} (hp0 : 0 < p) (hp : p ≤ hloc.p₀) {K : ℕ} (hKT : hloc.T₀ ≤ (K : ℝ) * p),
        |clockExp n p K (fun s t => Y (s u) (t u) * Y (s v) (t v))| ≤
          (4 * hloc.C + 4 * hloc.C ^ 2) * Real.exp (-hloc.c * (L : ℝ)) := by
      intro p hp0 hp K hKT
      have hp1 : p ≤ 1 := hp.trans hloc.hp₀_le
      let Yu (s : State n) (ω : Fin K → Site n → Bool) : ℝ :=
        Y (s u) (execFin (torusGraph n) false s ω u)
      let Yv (s : State n) (ω : Fin K → Site n → Bool) : ℝ :=
        Y (s v) (execFin (torusGraph n) false s ω v)
      let Lu (s : State n) (ω : Fin K → Site n → Bool) : ℝ :=
        Y (s u) (localFinal n L K u s ω)
      let Lv (s : State n) (ω : Fin K → Site n → Bool) : ℝ :=
        Y (s v) (localFinal n L K v s ω)
      have hYu_zero : ∑ s : State n, ∑ ω : Fin K → Site n → Bool,
          torusWeight n p K s ω * Yu s ω = 0 := by
        have hce : ∑ s : State n, ∑ ω : Fin K → Site n → Bool,
            torusWeight n p K s ω * Yu s ω = clockExp n p K (fun s t => Y (s u) (t u)) := by
          unfold torusWeight clockExp; simp_rw [Finset.mul_sum, mul_assoc]; rfl
        rw [hce]
        have hfl := clockExp_flip n p K (fun s t => Y (s u) (t u))
        have hneg : clockExp n p K (fun s t => Y (!s u) (!t u)) =
            -clockExp n p K (fun s t => Y (s u) (t u)) := by
          unfold clockExp; simp_rw [hanti, mul_neg, Finset.sum_neg_distrib, mul_neg]
        linarith
      have hYv_zero : ∑ s : State n, ∑ ω : Fin K → Site n → Bool,
          torusWeight n p K s ω * Yv s ω = 0 := by
        have hce : ∑ s : State n, ∑ ω : Fin K → Site n → Bool,
            torusWeight n p K s ω * Yv s ω = clockExp n p K (fun s t => Y (s v) (t v)) := by
          unfold torusWeight clockExp; simp_rw [Finset.mul_sum, mul_assoc]; rfl
        rw [hce]
        have hfl := clockExp_flip n p K (fun s t => Y (s v) (t v))
        have hneg : clockExp n p K (fun s t => Y (!s v) (!t v)) =
            -clockExp n p K (fun s t => Y (s v) (t v)) := by
          unfold clockExp; simp_rw [hanti, mul_neg, Finset.sum_neg_distrib, mul_neg]
        linarith
      -- Bound `|E[Lu]| ≤ 2 * C * exp(-c L)` and `|E[Lv]| ≤ 2 * C * exp(-c L)`!
      have hLu_bd : |∑ s : State n, ∑ ω : Fin K → Site n → Bool,
          torusWeight n p K s ω * Lu s ω| ≤ 2 * hloc.C * Real.exp (-hloc.c * (L : ℝ)) := by
        have hsub : ∑ s, ∑ ω, torusWeight n p K s ω * Lu s ω =
            ∑ s, ∑ ω, torusWeight n p K s ω * (Lu s ω - Yu s ω) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, hYu_zero, sub_zero]
        rw [hsub]
        calc
          |∑ s, ∑ ω, torusWeight n p K s ω * (Lu s ω - Yu s ω)|
              ≤ ∑ s, ∑ ω, torusWeight n p K s ω *
                  (2 * if execFin (torusGraph n) false s ω u ≠ localFinal n L K u s ω then 1 else 0) := by
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun s _ => ?_))
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun ω _ => ?_))
                rw [abs_mul, abs_of_nonneg (torusWeight_nonneg n hp0.le hp1 K s ω)]
                apply mul_le_mul_of_nonneg_left _ (torusWeight_nonneg n hp0.le hp1 K s ω)
                by_cases heq : execFin (torusGraph n) false s ω u = localFinal n L K u s ω
                · simp [Lu, Yu, heq]
                · rw [if_pos heq, mul_one]
                  have := abs_sub (Lu s ω) (Yu s ω)
                  have := hbd (s u) (localFinal n L K u s ω)
                  have := hbd (s u) (execFin (torusGraph n) false s ω u)
                  linarith
          _ = 2 * ∑ s, ∑ ω, torusWeight n p K s ω *
                (if execFin (torusGraph n) false s ω u ≠ localFinal n L K u s ω then 1 else 0) := by
                rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _
                rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ω _; ring
          _ ≤ 2 * (hloc.C * Real.exp (-hloc.c * (L : ℝ))) :=
                mul_le_mul_of_nonneg_left (hloc.approx n L h4L u hp0 hp K hKT) (by norm_num)
          _ = 2 * hloc.C * Real.exp (-hloc.c * (L : ℝ)) := by ring
      have hLv_bd : |∑ s : State n, ∑ ω : Fin K → Site n → Bool,
          torusWeight n p K s ω * Lv s ω| ≤ 2 * hloc.C * Real.exp (-hloc.c * (L : ℝ)) := by
        have hsub : ∑ s, ∑ ω, torusWeight n p K s ω * Lv s ω =
            ∑ s, ∑ ω, torusWeight n p K s ω * (Lv s ω - Yv s ω) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, hYv_zero, sub_zero]
        rw [hsub]
        calc
          |∑ s, ∑ ω, torusWeight n p K s ω * (Lv s ω - Yv s ω)|
              ≤ ∑ s, ∑ ω, torusWeight n p K s ω *
                  (2 * if execFin (torusGraph n) false s ω v ≠ localFinal n L K v s ω then 1 else 0) := by
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun s _ => ?_))
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun ω _ => ?_))
                rw [abs_mul, abs_of_nonneg (torusWeight_nonneg n hp0.le hp1 K s ω)]
                apply mul_le_mul_of_nonneg_left _ (torusWeight_nonneg n hp0.le hp1 K s ω)
                by_cases heq : execFin (torusGraph n) false s ω v = localFinal n L K v s ω
                · simp [Lv, Yv, heq]
                · rw [if_pos heq, mul_one]
                  have := abs_sub (Lv s ω) (Yv s ω)
                  have := hbd (s v) (localFinal n L K v s ω)
                  have := hbd (s v) (execFin (torusGraph n) false s ω v)
                  linarith
          _ = 2 * ∑ s, ∑ ω, torusWeight n p K s ω *
                (if execFin (torusGraph n) false s ω v ≠ localFinal n L K v s ω then 1 else 0) := by
                rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _
                rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ω _; ring
          _ ≤ 2 * (hloc.C * Real.exp (-hloc.c * (L : ℝ))) :=
                mul_le_mul_of_nonneg_left (hloc.approx n L h4L v hp0 hp K hKT) (by norm_num)
          _ = 2 * hloc.C * Real.exp (-hloc.c * (L : ℝ)) := by ring
      -- Independence of `Lu` and `Lv`!
      have hindep :
          ∑ s, ∑ ω, torusWeight n p K s ω * (Lu s ω * Lv s ω) =
          (∑ s, ∑ ω, torusWeight n p K s ω * Lu s ω) *
          (∑ s, ∑ ω, torusWeight n p K s ω * Lv s ω) := by
        apply torusWeight_indep_disjoint n p K _ _ hdisj
        · intro s₁ s₂ ω₁ ω₂ hs hω
          have hu_mem : u ∈ Finset.univ.image (embedBox n L u) :=
            Finset.mem_image.mpr ⟨boxCenter L, Finset.mem_univ _, embedBox_center n L u⟩
          dsimp [Lu]
          rw [hs u hu_mem, localFinal_depends_box n L K u s₁ s₂ ω₁ ω₂ hs hω]
        · intro s₁ s₂ ω₁ ω₂ hs hω
          have hv_mem : v ∈ Finset.univ.image (embedBox n L v) :=
            Finset.mem_image.mpr ⟨boxCenter L, Finset.mem_univ _, embedBox_center n L v⟩
          dsimp [Lv]
          rw [hs v hv_mem, localFinal_depends_box n L K v s₁ s₂ ω₁ ω₂ hs hω]
      -- Difference `|E[Yu*Yv] - E[Lu*Lv]| ≤ 4 * C * exp(-c L)`
      have hdiff_prod :
          |∑ s, ∑ ω, torusWeight n p K s ω * (Yu s ω * Yv s ω) -
           ∑ s, ∑ ω, torusWeight n p K s ω * (Lu s ω * Lv s ω)| ≤
          4 * hloc.C * Real.exp (-hloc.c * (L : ℝ)) := by
        have hrew :
            ∑ s, ∑ ω, torusWeight n p K s ω * (Yu s ω * Yv s ω) -
            ∑ s, ∑ ω, torusWeight n p K s ω * (Lu s ω * Lv s ω) =
            ∑ s, ∑ ω, torusWeight n p K s ω * ((Yu s ω - Lu s ω) * Yv s ω + Lu s ω * (Yv s ω - Lv s ω)) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro s _
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro ω _; ring
        rw [hrew]
        calc
          |∑ s, ∑ ω, torusWeight n p K s ω * ((Yu s ω - Lu s ω) * Yv s ω + Lu s ω * (Yv s ω - Lv s ω))|
              ≤ ∑ s, ∑ ω, torusWeight n p K s ω *
                  (2 * (if execFin (torusGraph n) false s ω u ≠ localFinal n L K u s ω then 1 else 0) +
                   2 * (if execFin (torusGraph n) false s ω v ≠ localFinal n L K v s ω then 1 else 0)) := by
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun s _ => ?_))
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun ω _ => ?_))
                rw [abs_mul, abs_of_nonneg (torusWeight_nonneg n hp0.le hp1 K s ω)]
                apply mul_le_mul_of_nonneg_left _ (torusWeight_nonneg n hp0.le hp1 K s ω)
                refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
                · rw [abs_mul]
                  by_cases heq : execFin (torusGraph n) false s ω u = localFinal n L K u s ω
                  · simp [Yu, Lu, heq]
                  · rw [if_pos heq, mul_one]
                    have h1 : |Yu s ω - Lu s ω| ≤ 2 := by
                      have ha := abs_sub (Yu s ω) (Lu s ω)
                      have hb1 := hbd (s u) (execFin (torusGraph n) false s ω u)
                      have hb2 := hbd (s u) (localFinal n L K u s ω)
                      dsimp [Yu, Lu] at ha ⊢; linarith
                    have h2 : |Yv s ω| ≤ 1 := hbd _ _
                    nlinarith [abs_nonneg (Yu s ω - Lu s ω), abs_nonneg (Yv s ω)]
                · rw [abs_mul]
                  by_cases heq : execFin (torusGraph n) false s ω v = localFinal n L K v s ω
                  · simp [Yv, Lv, heq]
                  · rw [if_pos heq, mul_one]
                    have h1 : |Yv s ω - Lv s ω| ≤ 2 := by
                      have ha := abs_sub (Yv s ω) (Lv s ω)
                      have hb1 := hbd (s v) (execFin (torusGraph n) false s ω v)
                      have hb2 := hbd (s v) (localFinal n L K v s ω)
                      dsimp [Yv, Lv] at ha ⊢; linarith
                    have h2 : |Lu s ω| ≤ 1 := hbd _ _
                    nlinarith [abs_nonneg (Yv s ω - Lv s ω), abs_nonneg (Lu s ω)]
          _ = 2 * (∑ s, ∑ ω, torusWeight n p K s ω *
                (if execFin (torusGraph n) false s ω u ≠ localFinal n L K u s ω then 1 else 0)) +
              2 * (∑ s, ∑ ω, torusWeight n p K s ω *
                (if execFin (torusGraph n) false s ω v ≠ localFinal n L K v s ω then 1 else 0)) := by
                simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
                congr 1 <;> (apply Finset.sum_congr rfl; intro s _; apply Finset.sum_congr rfl; intro ω _; ring)
          _ ≤ 2 * (hloc.C * Real.exp (-hloc.c * (L : ℝ))) +
              2 * (hloc.C * Real.exp (-hloc.c * (L : ℝ))) :=
                add_le_add (mul_le_mul_of_nonneg_left (hloc.approx n L h4L u hp0 hp K hKT) (by norm_num))
                  (mul_le_mul_of_nonneg_left (hloc.approx n L h4L v hp0 hp K hKT) (by norm_num))
          _ = 4 * hloc.C * Real.exp (-hloc.c * (L : ℝ)) := by ring
      have hce : clockExp n p K (fun s t => Y (s u) (t u) * Y (s v) (t v)) =
          ∑ s, ∑ ω, torusWeight n p K s ω * (Yu s ω * Yv s ω) := by
        unfold clockExp torusWeight; simp_rw [Finset.mul_sum, mul_assoc]; rfl
      rw [hce]
      have htri := abs_sub_le (∑ s, ∑ ω, torusWeight n p K s ω * (Yu s ω * Yv s ω))
        (∑ s, ∑ ω, torusWeight n p K s ω * (Lu s ω * Lv s ω)) 0
      rw [sub_zero, sub_zero] at htri
      have hprod_bd : |∑ s, ∑ ω, torusWeight n p K s ω * (Lu s ω * Lv s ω)| ≤
          4 * hloc.C ^ 2 * Real.exp (-hloc.c * (L : ℝ)) := by
        rw [hindep, abs_mul]
        have hexp1 : Real.exp (-hloc.c * (L : ℝ)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by have := hloc.hc; nlinarith [Nat.cast_nonneg (α := ℝ) L])
        calc
          _ ≤ (2 * hloc.C * Real.exp (-hloc.c * (L : ℝ))) *
              (2 * hloc.C * Real.exp (-hloc.c * (L : ℝ))) :=
            mul_le_mul hLu_bd hLv_bd (abs_nonneg _) (by have := hloc.hC; positivity)
          _ = 4 * hloc.C ^ 2 * Real.exp (-hloc.c * (L : ℝ)) * Real.exp (-hloc.c * (L : ℝ)) := by ring
          _ ≤ 4 * hloc.C ^ 2 * Real.exp (-hloc.c * (L : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left hexp1 (by have := hloc.hC; positivity)
          _ = 4 * hloc.C ^ 2 * Real.exp (-hloc.c * (L : ℝ)) := mul_one _
      linarith
    -- Transfer `hclk` to `torusExp` via `abs_le` + `torusExp_le_of_clockExp`!
    have hexp_L : (4 * hloc.C + 4 * hloc.C ^ 2) * Real.exp (-hloc.c * (L : ℝ)) ≤
        C₁ * Real.exp (-c₁ * (d : ℝ)) := by
      have hL_ge : (d : ℝ) / 3 - 1 ≤ (L : ℝ) := by
        have hnat : d ≤ 3 * L + 2 := by dsimp [L]; omega
        have hr : (d : ℝ) ≤ 3 * (L : ℝ) + 2 := by exact_mod_cast hnat
        linarith
      have hexp_cmp : Real.exp (-hloc.c * (L : ℝ)) ≤ Real.exp hloc.c * Real.exp (-c₁ * (d : ℝ)) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        dsimp [c₁]
        have := hloc.hc
        nlinarith
      calc
        (4 * hloc.C + 4 * hloc.C ^ 2) * Real.exp (-hloc.c * (L : ℝ))
            ≤ (4 * hloc.C + 4 * hloc.C ^ 2) * (Real.exp hloc.c * Real.exp (-c₁ * (d : ℝ))) :=
              mul_le_mul_of_nonneg_left hexp_cmp (by have := hloc.hC; positivity)
        _ = ((4 * hloc.C + 4 * hloc.C ^ 2) * Real.exp hloc.c) * Real.exp (-c₁ * (d : ℝ)) := by ring
        _ ≤ C₁ * Real.exp (-c₁ * (d : ℝ)) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
    rw [abs_le]
    constructor
    · have hneg : torusExp n (fun s t => -(Y (s u) (t u) * Y (s v) (t v))) ≤
          C₁ * Real.exp (-c₁ * (d : ℝ)) := by
        apply torusExp_le_of_clockExp
        intro δ hδ
        obtain ⟨p, L_blk, K, hp0, hp, hp1, hKT, hK, htv, _⟩ :=
          exists_bridge_params n hloc.hp₀ hloc.hT₀ hδ
        refine ⟨p, L_blk, K, hp0.le, hp1, hK, htv, ?_⟩
        have hcg : clockExp n p K (fun s t => -(Y (s u) (t u) * Y (s v) (t v))) =
            -clockExp n p K (fun s t => Y (s u) (t u) * Y (s v) (t v)) := by
          unfold clockExp; simp_rw [mul_neg, Finset.sum_neg_distrib, mul_neg]
        rw [hcg]
        have := (abs_le.mp (hclk hp0 hp hKT)).1
        linarith
      rw [torusExp_neg] at hneg; linarith
    · apply torusExp_le_of_clockExp
      intro δ hδ
      obtain ⟨p, L_blk, K, hp0, hp, hp1, hKT, hK, htv, _⟩ :=
        exists_bridge_params n hloc.hp₀ hloc.hT₀ hδ
      refine ⟨p, L_blk, K, hp0.le, hp1, hK, htv, ?_⟩
      have := (abs_le.mp (hclk hp0 hp hKT)).2
      linarith

/-- Elementary summability of `(2*d + 2)^2 * exp(-c * d)` for any `c > 0`. -/
lemma summable_poly_exp {c : ℝ} (hc : 0 < c) :
    Summable (fun d : ℕ => ((2 * (d : ℝ) + 2) ^ 2) * Real.exp (-c * (d : ℝ))) := by
  have hdom : ∀ d : ℕ, ((2 * (d : ℝ) + 2) ^ 2) * Real.exp (-c * (d : ℝ)) ≤
      (128 / c ^ 2 + 8) * (Real.exp (-(c / 2))) ^ d := by
    intro d
    have h1 : (c / 4) * (d : ℝ) ≤ Real.exp ((c / 4) * (d : ℝ)) := by
      linarith [Real.add_one_le_exp ((c / 4) * (d : ℝ))]
    have hsq : ((c / 4) * (d : ℝ)) ^ 2 ≤ Real.exp ((c / 2) * (d : ℝ)) := by
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      rw [← Real.exp_nat_mul] at h2
      have heq : (2 : ℕ) * ((c / 4) * (d : ℝ)) = (c / 2) * (d : ℝ) := by push_cast; ring
      rwa [heq] at h2
    have hd2 : (d : ℝ) ^ 2 ≤ (16 / c ^ 2) * Real.exp ((c / 2) * (d : ℝ)) := by
      have hc2 : 0 < c ^ 2 := by positivity
      have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 16 / c ^ 2)
      refine le_trans ?_ hmul
      field_simp [hc2.ne']; ring_nf; rfl
    have h1e : (1 : ℝ) ≤ Real.exp ((c / 2) * (d : ℝ)) := Real.one_le_exp (by positivity)
    have hpoly : (2 * (d : ℝ) + 2) ^ 2 ≤ (128 / c ^ 2 + 8) * Real.exp ((c / 2) * (d : ℝ)) := by
      have h8 : (2 * (d : ℝ) + 2) ^ 2 ≤ 8 * (d : ℝ) ^ 2 + 8 := by nlinarith [sq_nonneg ((d : ℝ) - 1)]
      calc (2 * (d : ℝ) + 2) ^ 2 ≤ 8 * (d : ℝ) ^ 2 + 8 := h8
        _ ≤ 8 * ((16 / c ^ 2) * Real.exp ((c / 2) * (d : ℝ))) + 8 * Real.exp ((c / 2) * (d : ℝ)) := by linarith
        _ = (128 / c ^ 2 + 8) * Real.exp ((c / 2) * (d : ℝ)) := by ring
    have hmul := mul_le_mul_of_nonneg_right hpoly (Real.exp_pos (-c * (d : ℝ))).le
    refine hmul.trans_eq ?_
    rw [mul_assoc, ← Real.exp_add, ← Real.exp_nat_mul]
    congr 2; ring
  have hgeom : Summable (fun d : ℕ => (128 / c ^ 2 + 8) * (Real.exp (-(c / 2))) ^ d) := by
    apply Summable.mul_left
    exact summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
  exact Summable.of_nonneg_of_le (fun d => by positivity) hdom hgeom

/-- Sum of `C₁ * exp(-c₁ * torusDist n u v)` over `v : Site n` with `torusDist n u v ≥ R`
is bounded by the infinite tail `∑' d, if R ≤ d then (2d+2)^2 * C₁ * exp(-c₁ * d) else 0`. -/
lemma sum_exp_torusDist_tail_le {C₁ c₁ : ℝ} (hC₁ : 0 < C₁) (hc₁ : 0 < c₁)
    (n : ℕ) (u : Site n) (R : ℕ) :
    ∑ v ∈ Finset.univ.filter (fun v : Site n => R ≤ torusDist n u v),
      C₁ * Real.exp (-c₁ * (torusDist n u v : ℝ)) ≤
    ∑' d : ℕ, if R ≤ d then ((2 * (d : ℝ) + 2) ^ 2) * (C₁ * Real.exp (-c₁ * (d : ℝ))) else 0 := by
  let M : ℕ := (n + 3) / 2
  have hmaps : ∀ v ∈ Finset.univ.filter (fun v : Site n => R ≤ torusDist n u v),
      torusDist n u v ∈ Finset.range (M + 1) := fun v _ =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (torusDist_le_half n u v))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ d ∈ Finset.range (M + 1),
      ∑ v ∈ (Finset.univ.filter (fun v : Site n => R ≤ torusDist n u v)).filter
        (fun v => torusDist n u v = d), C₁ * Real.exp (-c₁ * (torusDist n u v : ℝ)) ≤
      if R ≤ d then ((2 * (d : ℝ) + 2) ^ 2) * (C₁ * Real.exp (-c₁ * (d : ℝ))) else 0 := by
    intro d _
    by_cases hRd : R ≤ d
    · rw [if_pos hRd]
      have hcongr : ∀ v ∈ (Finset.univ.filter (fun v : Site n => R ≤ torusDist n u v)).filter
          (fun v => torusDist n u v = d),
          C₁ * Real.exp (-c₁ * (torusDist n u v : ℝ)) = C₁ * Real.exp (-c₁ * (d : ℝ)) := by
        intro v hv; rw [(Finset.mem_filter.mp hv).2]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hsub : (Finset.univ.filter (fun v : Site n => R ≤ torusDist n u v)).filter
          (fun v => torusDist n u v = d) ⊆
          Finset.univ.filter (fun v : Site n => torusDist n u v ≤ d) := by
        intro v hv; exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, le_of_eq (Finset.mem_filter.mp hv).2⟩
      have hcard := (Finset.card_le_card hsub).trans (card_torusDist_le n u d)
      exact_mod_cast hcard
    · rw [if_neg hRd]
      have hemp : (Finset.univ.filter (fun v : Site n => R ≤ torusDist n u v)).filter
          (fun v => torusDist n u v = d) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro v hv hd_eq
        exact hRd (hd_eq ▸ (Finset.mem_filter.mp hv).2)
      rw [hemp, Finset.sum_empty]
  refine (Finset.sum_le_sum hfib).trans ?_
  have hsum_all : Summable (fun d : ℕ =>
      if R ≤ d then ((2 * (d : ℝ) + 2) ^ 2) * (C₁ * Real.exp (-c₁ * (d : ℝ))) else 0) := by
    have hs : Summable (fun d : ℕ => ((2 * (d : ℝ) + 2) ^ 2) * (C₁ * Real.exp (-c₁ * (d : ℝ)))) := by
      have h := (summable_poly_exp hc₁).mul_left C₁
      refine h.congr (fun d => by ring)
    exact Summable.of_nonneg_of_le (fun d => by split_ifs <;> positivity)
      (fun d => by split_ifs; exact le_rfl; positivity) hs
  exact Summable.sum_le_tsum (Finset.range (M + 1)) (fun d _ => by split_ifs <;> positivity) hsum_all

/-- **SUBSET VARIANCE BOUND `O(|A|)`** for any bounded antisymmetric single-site observable `Y`. -/
theorem subset_var_bound (hloc : LocalApproxSpec)
    (Y : Bool → Bool → ℝ) (hbd : ∀ a b, |Y a b| ≤ 1) (hanti : ∀ a b, Y (!a) (!b) = -Y a b) :
    ∃ M_var : ℝ, 0 < M_var ∧
      ∀ (n : ℕ) (A : Finset (Site n)),
        torusExp n (fun s t => (∑ v ∈ A, Y (s v) (t v)) ^ 2) ≤ M_var * (A.card : ℝ) := by
  obtain ⟨C₁, c₁, hC₁, hc₁, hcov⟩ := cov_exp_decay hloc Y hbd hanti
  let M_var : ℝ := (∑' d : ℕ, ((2 * (d : ℝ) + 2) ^ 2) * (C₁ * Real.exp (-c₁ * (d : ℝ)))) + 1
  have htsum_nn : 0 ≤ ∑' d : ℕ, ((2 * (d : ℝ) + 2) ^ 2) * (C₁ * Real.exp (-c₁ * (d : ℝ))) :=
    tsum_nonneg (fun d => by positivity)
  refine ⟨M_var, by linarith, fun n A => ?_⟩
  have hexp : torusExp n (fun s t => (∑ v ∈ A, Y (s v) (t v)) ^ 2) =
      ∑ u ∈ A, ∑ v ∈ A, torusExp n (fun s t => Y (s u) (t u) * Y (s v) (t v)) := by
    unfold torusExp
    have h1 : ∀ s t : State n,
        (run ((n + 3) ^ 2) s t).toReal * (∑ v ∈ A, Y (s v) (t v)) ^ 2 =
        ∑ u ∈ A, ∑ v ∈ A, (run ((n + 3) ^ 2) s t).toReal * (Y (s u) (t u) * Y (s v) (t v)) := by
      intro s t
      rw [pow_two (∑ v ∈ A, Y (s v) (t v)), Finset.sum_mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro u _
      rw [Finset.mul_sum]
    simp_rw [h1]
    have h2 : ∀ s : State n,
        ∑ t : State n, ∑ u ∈ A, ∑ v ∈ A, (run ((n + 3) ^ 2) s t).toReal * (Y (s u) (t u) * Y (s v) (t v)) =
        ∑ u ∈ A, ∑ v ∈ A, ∑ t : State n, (run ((n + 3) ^ 2) s t).toReal * (Y (s u) (t u) * Y (s v) (t v)) := by
      intro s
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro u _
      rw [Finset.sum_comm]
    simp_rw [h2]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; arg 2; ext u; rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro u _
    rw [Finset.mul_sum]
  rw [hexp]
  have hrow : ∀ u ∈ A,
      ∑ v ∈ A, torusExp n (fun s t => Y (s u) (t u) * Y (s v) (t v)) ≤ M_var := by
    intro u _
    calc
      ∑ v ∈ A, torusExp n (fun s t => Y (s u) (t u) * Y (s v) (t v))
          ≤ ∑ v ∈ A, C₁ * Real.exp (-c₁ * (torusDist n u v : ℝ)) := by
            apply Finset.sum_le_sum; intro v _
            exact (le_abs_self _).trans (hcov n u v)
      _ ≤ ∑ v ∈ Finset.univ.filter (fun v : Site n => 0 ≤ torusDist n u v),
            C₁ * Real.exp (-c₁ * (torusDist n u v : ℝ)) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (fun v _ => Finset.mem_filter.mpr ⟨Finset.mem_univ v, Nat.zero_le _⟩)
            intro v _ _; positivity
      _ ≤ ∑' d : ℕ, if 0 ≤ d then ((2 * (d : ℝ) + 2) ^ 2) * (C₁ * Real.exp (-c₁ * (d : ℝ))) else 0 :=
            sum_exp_torusDist_tail_le hC₁ hc₁ n u 0
      _ ≤ M_var := by
            simp only [Nat.zero_le, ↓reduceIte]; dsimp [M_var]; linarith
  calc
    ∑ u ∈ A, ∑ v ∈ A, torusExp n (fun s t => Y (s u) (t u) * Y (s v) (t v))
        ≤ ∑ _u ∈ A, M_var := Finset.sum_le_sum hrow
    _ = M_var * (A.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Helper: `embedBox n L (embedBox n R v u) w = embedBox n (L + R) v (u.1 + w.1, u.2 + w.2)`! -/
lemma embedBox_nest (n L R : ℕ) (hLR : 2 * (L + R) + 1 ≤ n + 3) (v : Site n)
    (u : Fin (2 * R + 1) × Fin (2 * R + 1)) (w : Fin (2 * L + 1) × Fin (2 * L + 1)) :
    embedBox n L (embedBox n R v u) w =
      embedBox n (L + R) v (⟨u.1.val + w.1.val, by omega⟩, ⟨u.2.val + w.2.val, by omega⟩) := by
  have hLm : L % (n + 3) = L := Nat.mod_eq_of_lt (by omega)
  have hRm : R % (n + 3) = R := Nat.mod_eq_of_lt (by omega)
  have hLRm : (L + R) % (n + 3) = L + R := Nat.mod_eq_of_lt (by omega)
  unfold embedBox
  ext <;> dsimp only <;> rw [hLm, hRm, hLRm]
  · have hu := u.1.isLt; have hw := w.1.isLt; have hv := v.1.isLt
    have h1 : ((v.1.val + u.1.val + (n + 3) - R) % (n + 3) + w.1.val + (n + 3) - L) % (n + 3) =
        ((v.1.val + u.1.val + (n + 3) - R) + w.1.val + (n + 3) - L) % (n + 3) := by
      have hle : L ≤ (v.1.val + u.1.val + (n + 3) - R) % (n + 3) + w.1.val + (n + 3) := by omega
      have hrew1 : (v.1.val + u.1.val + (n + 3) - R) % (n + 3) + w.1.val + (n + 3) - L =
          (v.1.val + u.1.val + (n + 3) - R) % (n + 3) + (w.1.val + (n + 3) - L) := by omega
      have hrew2 : (v.1.val + u.1.val + (n + 3) - R) + w.1.val + (n + 3) - L =
          (v.1.val + u.1.val + (n + 3) - R) + (w.1.val + (n + 3) - L) := by omega
      rw [hrew1, hrew2, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h1]
    have h2 : (v.1.val + u.1.val + (n + 3) - R) + w.1.val + (n + 3) - L =
        (v.1.val + (u.1.val + w.1.val) + (n + 3) - (L + R)) + (n + 3) := by omega
    rw [h2, Nat.add_mod_right]
  · have hu := u.2.isLt; have hw := w.2.isLt; have hv := v.2.isLt
    have h1 : ((v.2.val + u.2.val + (n + 3) - R) % (n + 3) + w.2.val + (n + 3) - L) % (n + 3) =
        ((v.2.val + u.2.val + (n + 3) - R) + w.2.val + (n + 3) - L) % (n + 3) := by
      have hrew1 : (v.2.val + u.2.val + (n + 3) - R) % (n + 3) + w.2.val + (n + 3) - L =
          (v.2.val + u.2.val + (n + 3) - R) % (n + 3) + (w.2.val + (n + 3) - L) := by omega
      have hrew2 : (v.2.val + u.2.val + (n + 3) - R) + w.2.val + (n + 3) - L =
          (v.2.val + u.2.val + (n + 3) - R) + (w.2.val + (n + 3) - L) := by omega
      rw [hrew1, hrew2, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h1]
    have h2 : (v.2.val + u.2.val + (n + 3) - R) + w.2.val + (n + 3) - L =
        (v.2.val + (u.2.val + w.2.val) + (n + 3) - (L + R)) + (n + 3) := by omega
    rw [h2, Nat.add_mod_right]

/-- `embedBox n R (0, 0)` maps `Fin (2*R+1) × Fin (2*R+1)` bijectively onto `{v | torusDist n (0,0) v ≤ R}`
whenever `2 * R + 1 ≤ n + 3`. -/
lemma image_embedBox_zero_eq_ball (n R : ℕ) (hR : 2 * R + 1 ≤ n + 3) :
    Finset.univ.image (embedBox n R ((0 : Fin (n + 3)), (0 : Fin (n + 3)))) =
      Finset.univ.filter (fun v : Site n => torusDist n ((0 : Fin (n + 3)), (0 : Fin (n + 3))) v ≤ R) := by
  have hRm : R % (n + 3) = R := Nat.mod_eq_of_lt (by omega)
  ext ⟨x, y⟩
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, torusDist, max_le_iff]
  constructor
  · rintro ⟨⟨a, b⟩, hab⟩
    simp only [embedBox, Fin.val_zero, zero_add, hRm, Prod.mk.injEq, Fin.ext_iff] at hab
    have ha := a.isLt; have hb := b.isLt
    constructor
    · unfold finDist; simp only [Fin.val_zero, zero_add, Nat.sub_zero, min_le_iff, ← hab.1]
      by_cases haR : R ≤ a.val
      · right
        have : (a.val + (n + 3) - R) % (n + 3) = a.val - R := by
          have h1 : a.val + (n + 3) - R = (a.val - R) + (n + 3) := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      · left
        have h1 : (a.val + (n + 3) - R) % (n + 3) = a.val + (n + 3) - R := Nat.mod_eq_of_lt (by omega)
        rw [h1]
        have h2 : n + 3 - (a.val + (n + 3) - R) = R - a.val := by omega
        rw [h2, Nat.mod_eq_of_lt (by omega)]; omega
    · unfold finDist; simp only [Fin.val_zero, zero_add, Nat.sub_zero, min_le_iff, ← hab.2]
      by_cases hbR : R ≤ b.val
      · right
        have : (b.val + (n + 3) - R) % (n + 3) = b.val - R := by
          have h1 : b.val + (n + 3) - R = (b.val - R) + (n + 3) := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      · left
        have h1 : (b.val + (n + 3) - R) % (n + 3) = b.val + (n + 3) - R := Nat.mod_eq_of_lt (by omega)
        rw [h1]
        have h2 : n + 3 - (b.val + (n + 3) - R) = R - b.val := by omega
        rw [h2, Nat.mod_eq_of_lt (by omega)]; omega
  · rintro ⟨hx, hy⟩
    have hex1 : ∃ a : Fin (2 * R + 1), (a.val + (n + 3) - R) % (n + 3) = x.val := by
      unfold finDist at hx; simp only [Fin.val_zero, zero_add, Nat.sub_zero, min_le_iff] at hx
      have hxlt := x.isLt
      rcases hx with h1 | h2
      · by_cases hx0 : x.val = 0
        · refine ⟨⟨R, by omega⟩, ?_⟩; simp [hx0]
        · have hlt : n + 3 - x.val < n + 3 := by omega
          rw [Nat.mod_eq_of_lt hlt] at h1
          refine ⟨⟨R - (n + 3 - x.val), by omega⟩, ?_⟩
          have heq : R - (n + 3 - x.val) + (n + 3) - R = x.val := by omega
          rw [heq, Nat.mod_eq_of_lt hxlt]
      · rw [Nat.add_mod_right, Nat.mod_eq_of_lt hxlt] at h2
        refine ⟨⟨R + x.val, by omega⟩, ?_⟩
        have heq : R + x.val + (n + 3) - R = x.val + (n + 3) := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hxlt]
    have hex2 : ∃ b : Fin (2 * R + 1), (b.val + (n + 3) - R) % (n + 3) = y.val := by
      unfold finDist at hy; simp only [Fin.val_zero, zero_add, Nat.sub_zero, min_le_iff] at hy
      have hylt := y.isLt
      rcases hy with h1 | h2
      · by_cases hy0 : y.val = 0
        · refine ⟨⟨R, by omega⟩, ?_⟩; simp [hy0]
        · have hlt : n + 3 - y.val < n + 3 := by omega
          rw [Nat.mod_eq_of_lt hlt] at h1
          refine ⟨⟨R - (n + 3 - y.val), by omega⟩, ?_⟩
          have heq : R - (n + 3 - y.val) + (n + 3) - R = y.val := by omega
          rw [heq, Nat.mod_eq_of_lt hylt]
      · rw [Nat.add_mod_right, Nat.mod_eq_of_lt hylt] at h2
        refine ⟨⟨R + y.val, by omega⟩, ?_⟩
        have heq : R + y.val + (n + 3) - R = y.val + (n + 3) := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hylt]
    obtain ⟨a, ha⟩ := hex1
    obtain ⟨b, hb⟩ := hex2
    refine ⟨(a, b), ?_⟩
    unfold embedBox; ext <;> dsimp only <;> simp [hRm, ha, hb]

/-- **CROSS-TORUS COVARIANCE CAUCHY ESTIMATE**:
For any fixed displacement `u : Fin (2*R+1) × Fin (2*R+1)` and any `n₁, n₂` with
`4 * (L + R) + 4 ≤ min (n₁ + 3) (n₂ + 3)`, the covariances at `u` differ by at most `8 * C * exp(-c L)`. -/
lemma cov_cross_torus_close (hloc : LocalApproxSpec)
    (Y : Bool → Bool → ℝ) (hbd : ∀ a b, |Y a b| ≤ 1)
    (R L n₁ n₂ : ℕ) (hn₁ : 4 * (L + R) + 4 ≤ n₁ + 3) (hn₂ : 4 * (L + R) + 4 ≤ n₂ + 3)
    (u : Fin (2 * R + 1) × Fin (2 * R + 1)) :
    let z₁ : Site n₁ := (0, 0)
    let z₂ : Site n₂ := (0, 0)
    |torusExp n₁ (fun s t => Y (s z₁) (t z₁) * Y (s (embedBox n₁ R z₁ u)) (t (embedBox n₁ R z₁ u))) -
     torusExp n₂ (fun s t => Y (s z₂) (t z₂) * Y (s (embedBox n₂ R z₂ u)) (t (embedBox n₂ R z₂ u)))| ≤
    8 * hloc.C * Real.exp (-hloc.c * (L : ℝ)) := by
  intro z₁ z₂
  -- Compare both `clockExp n₁ p K` and `clockExp n₂ p K` to the SAME local-box expectation
  -- on `Box (2*(L+R) + 1)`!
  let BoxLR := Fin (2 * (L + R) + 1) × Fin (2 * (L + R) + 1)
  let c0 (w : Fin (2 * L + 1) × Fin (2 * L + 1)) : BoxLR :=
    (⟨R + w.1.val, by omega⟩, ⟨R + w.2.val, by omega⟩)
  let cu (w : Fin (2 * L + 1) × Fin (2 * L + 1)) : BoxLR :=
    (⟨u.1.val + w.1.val, by omega⟩, ⟨u.2.val + w.2.val, by omega⟩)
  let localPair (K : ℕ) (sB : BoxLR → Bool) (ωB : Fin K → BoxLR → Bool) : ℝ :=
    Y (sB (c0 (boxCenter L)))
      (execFin (boxGraph (2 * L + 1)) false (fun w => sB (c0 w)) (fun t w => ωB t (c0 w)) (boxCenter L)) *
    Y (sB (cu (boxCenter L)))
      (execFin (boxGraph (2 * L + 1)) false (fun w => sB (cu w)) (fun t w => ωB t (cu w)) (boxCenter L))
  have hlocal_eq : ∀ (n : ℕ) (hn : 4 * (L + R) + 4 ≤ n + 3) (K : ℕ) (s : State n)
      (ω : Fin K → Site n → Bool),
      let z : Site n := (0, 0)
      Y (s z) (localFinal n L K z s ω) *
        Y (s (embedBox n R z u)) (localFinal n L K (embedBox n R z u) s ω) =
      localPair K (fun x => s (embedBox n (L + R) z x)) (fun t x => ω t (embedBox n (L + R) z x)) := by
    intro n hn K s ω z
    have hc0 : ∀ w, embedBox n L z w = embedBox n (L + R) z (c0 w) := fun w => by
      have h := embedBox_nest n L R (by omega) z (boxCenter R) w
      rw [embedBox_center] at h
      exact h
    have hcu : ∀ w, embedBox n L (embedBox n R z u) w = embedBox n (L + R) z (cu w) := fun w =>
      embedBox_nest n L R (by omega) z u w
    have hz0 : embedBox n (L + R) z (c0 (boxCenter L)) = z := by
      rw [← hc0 (boxCenter L), embedBox_center]
    have hzu : embedBox n (L + R) z (cu (boxCenter L)) = embedBox n R z u := by
      rw [← hcu (boxCenter L), embedBox_center]
    dsimp only [localPair, localFinal]
    simp_rw [hz0, hzu, ← hc0, ← hcu]
  have hone_side : ∀ (n : ℕ) (hn : 4 * (L + R) + 4 ≤ n + 3) {p : ℝ}
      (hp0 : 0 < p) (hp : p ≤ hloc.p₀) {K : ℕ} (hKT : hloc.T₀ ≤ (K : ℝ) * p),
      let z : Site n := (0, 0)
      |clockExp n p K (fun s t => Y (s z) (t z) * Y (s (embedBox n R z u)) (t (embedBox n R z u))) -
       (Fintype.card (BoxLR → Bool) : ℝ)⁻¹ *
         ∑ sB : BoxLR → Bool, ∑ ωB : Fin K → BoxLR → Bool, clockWeight p K ωB * localPair K sB ωB| ≤
      4 * hloc.C * Real.exp (-hloc.c * (L : ℝ)) := by
    intro n hn p hp0 hp K hKT z
    have hp1 : p ≤ 1 := hp.trans hloc.hp₀_le
    have hbox_eq := torusWeight_restrict_inj n p K (embedBox n (L + R) z)
      (embedBox_injective_swap n (L + R) (by omega) z) (localPair K)
    have hbox_eq2 :
        (Fintype.card (BoxLR → Bool) : ℝ)⁻¹ *
          ∑ sB : BoxLR → Bool, ∑ ωB : Fin K → BoxLR → Bool, clockWeight p K ωB * localPair K sB ωB =
        ∑ s : State n, ∑ ω : Fin K → Site n → Bool, torusWeight n p K s ω *
          (Y (s z) (localFinal n L K z s ω) *
           Y (s (embedBox n R z u)) (localFinal n L K (embedBox n R z u) s ω)) := by
      rw [← hbox_eq]
      apply Finset.sum_congr rfl; intro s _
      apply Finset.sum_congr rfl; intro ω _
      rw [hlocal_eq n hn K s ω]
    have hce : clockExp n p K (fun s t => Y (s z) (t z) * Y (s (embedBox n R z u)) (t (embedBox n R z u))) =
        ∑ s : State n, ∑ ω : Fin K → Site n → Bool, torusWeight n p K s ω *
          (Y (s z) (execFin (torusGraph n) false s ω z) *
           Y (s (embedBox n R z u)) (execFin (torusGraph n) false s ω (embedBox n R z u))) := by
      unfold clockExp torusWeight; simp_rw [Finset.mul_sum, mul_assoc]
    rw [hce, hbox_eq2, ← Finset.sum_sub_distrib]
    calc
      |∑ s : State n, (∑ ω, torusWeight n p K s ω * _ - ∑ ω, torusWeight n p K s ω * _)|
          ≤ ∑ s : State n, ∑ ω : Fin K → Site n → Bool, torusWeight n p K s ω *
              (2 * (if execFin (torusGraph n) false s ω z ≠ localFinal n L K z s ω then 1 else 0) +
               2 * (if execFin (torusGraph n) false s ω (embedBox n R z u) ≠
                       localFinal n L K (embedBox n R z u) s ω then 1 else 0)) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun s _ => ?_))
            rw [← Finset.sum_sub_distrib]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun ω _ => ?_))
            rw [← mul_sub, abs_mul, abs_of_nonneg (torusWeight_nonneg n hp0.le hp1 K s ω)]
            apply mul_le_mul_of_nonneg_left _ (torusWeight_nonneg n hp0.le hp1 K s ω)
            have hdecomp : ∀ a₁ a₂ b₁ b₂ : ℝ, a₁ * a₂ - b₁ * b₂ = (a₁ - b₁) * a₂ + b₁ * (a₂ - b₂) :=
              fun _ _ _ _ => by ring
            rw [hdecomp]
            refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul]
              by_cases heq : execFin (torusGraph n) false s ω z = localFinal n L K z s ω
              · simp [heq]
              · rw [if_pos heq, mul_one]
                have h1 : |Y (s z) (execFin (torusGraph n) false s ω z) - Y (s z) (localFinal n L K z s ω)| ≤ 2 := by
                  have := abs_sub (Y (s z) (execFin (torusGraph n) false s ω z)) (Y (s z) (localFinal n L K z s ω))
                  have := hbd (s z) (execFin (torusGraph n) false s ω z)
                  have := hbd (s z) (localFinal n L K z s ω); linarith
                have h2 := hbd (s (embedBox n R z u)) (execFin (torusGraph n) false s ω (embedBox n R z u))
                nlinarith [abs_nonneg (Y (s z) (execFin (torusGraph n) false s ω z) - Y (s z) (localFinal n L K z s ω)),
                  abs_nonneg (Y (s (embedBox n R z u)) (execFin (torusGraph n) false s ω (embedBox n R z u)))]
            · rw [abs_mul]
              by_cases heq : execFin (torusGraph n) false s ω (embedBox n R z u) =
                  localFinal n L K (embedBox n R z u) s ω
              · simp [heq]
              · rw [if_pos heq, mul_one]
                have h1 : |Y (s (embedBox n R z u)) (execFin (torusGraph n) false s ω (embedBox n R z u)) -
                           Y (s (embedBox n R z u)) (localFinal n L K (embedBox n R z u) s ω)| ≤ 2 := by
                  have := abs_sub (Y (s (embedBox n R z u)) (execFin (torusGraph n) false s ω (embedBox n R z u)))
                    (Y (s (embedBox n R z u)) (localFinal n L K (embedBox n R z u) s ω))
                  have := hbd (s (embedBox n R z u)) (execFin (torusGraph n) false s ω (embedBox n R z u))
                  have := hbd (s (embedBox n R z u)) (localFinal n L K (embedBox n R z u) s ω); linarith
                have h2 := hbd (s z) (localFinal n L K z s ω)
                nlinarith [abs_nonneg (Y (s (embedBox n R z u)) (execFin (torusGraph n) false s ω (embedBox n R z u)) -
                    Y (s (embedBox n R z u)) (localFinal n L K (embedBox n R z u) s ω)),
                  abs_nonneg (Y (s z) (localFinal n L K z s ω))]
      _ = 2 * (∑ s, ∑ ω, torusWeight n p K s ω *
            (if execFin (torusGraph n) false s ω z ≠ localFinal n L K z s ω then 1 else 0)) +
          2 * (∑ s, ∑ ω, torusWeight n p K s ω *
            (if execFin (torusGraph n) false s ω (embedBox n R z u) ≠
                localFinal n L K (embedBox n R z u) s ω then 1 else 0)) := by
            simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1 <;> (apply Finset.sum_congr rfl; intro s _; apply Finset.sum_congr rfl; intro ω _; ring)
      _ ≤ 2 * (hloc.C * Real.exp (-hloc.c * (L : ℝ))) +
          2 * (hloc.C * Real.exp (-hloc.c * (L : ℝ))) :=
            add_le_add (mul_le_mul_of_nonneg_left (hloc.approx n L (by omega) z hp0 hp K hKT) (by norm_num))
              (mul_le_mul_of_nonneg_left (hloc.approx n L (by omega) (embedBox n R z u) hp0 hp K hKT) (by norm_num))
      _ = 4 * hloc.C * Real.exp (-hloc.c * (L : ℝ)) := by ring
  -- Now choose common `(p, L_blk, K)` working for BOTH `n₁` and `n₂` via `exists_bridge_params (max n₁ n₂)`!
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨p, L_blk, K, hp0, hp, hp1, hKT, hK, htv, _⟩ :=
    exists_bridge_params (max n₁ n₂) hloc.hp₀ hloc.hT₀ (by positivity : 0 < ε / 2)
  have hK1 : (n₁ + 3) ^ 2 * L_blk ≤ K := le_trans (Nat.mul_le_mul_right L_blk
    (Nat.pow_le_pow_left (by omega) 2)) hK
  have hK2 : (n₂ + 3) ^ 2 * L_blk ≤ K := le_trans (Nat.mul_le_mul_right L_blk
    (Nat.pow_le_pow_left (by omega) 2)) hK
  have htv1 : 2 * (K : ℝ) * (((n₁ + 3) ^ 2 : ℕ) : ℝ) ^ 2 * p ^ 2 +
      2 * (((n₁ + 3) ^ 2 : ℕ) : ℝ) * (1 - p) ^ L_blk ≤ ε / 2 := by
    refine le_trans ?_ htv
    have hle : (((n₁ + 3) ^ 2 : ℕ) : ℝ) ≤ (((max n₁ n₂ + 3) ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_left (by omega) 2
    have h1p : 0 ≤ (1 - p) ^ L_blk := pow_nonneg (by linarith) _
    gcongr
  have htv2 : 2 * (K : ℝ) * (((n₂ + 3) ^ 2 : ℕ) : ℝ) ^ 2 * p ^ 2 +
      2 * (((n₂ + 3) ^ 2 : ℕ) : ℝ) * (1 - p) ^ L_blk ≤ ε / 2 := by
    refine le_trans ?_ htv
    have hle : (((n₂ + 3) ^ 2 : ℕ) : ℝ) ≤ (((max n₁ n₂ + 3) ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_left (by omega) 2
    have h1p : 0 ≤ (1 - p) ^ L_blk := pow_nonneg (by linarith) _
    gcongr
  have hbd_prod : ∀ {n : ℕ} (v : Site n) (s t : State n), |Y (s (0, 0)) (t (0, 0)) * Y (s v) (t v)| ≤ 1 := by
    intro n v s t; rw [abs_mul]
    exact (mul_le_mul (hbd _ _) (hbd _ _) (abs_nonneg _) zero_le_one).trans (by norm_num)
  have hb1 : |clockExp n₁ p K (fun s t => Y (s z₁) (t z₁) * Y (s (embedBox n₁ R z₁ u)) (t (embedBox n₁ R z₁ u))) -
      torusExp n₁ (fun s t => Y (s z₁) (t z₁) * Y (s (embedBox n₁ R z₁ u)) (t (embedBox n₁ R z₁ u)))| ≤ ε / 2 :=
    (abs_clockExp_sub_torusExp_le n₁ hp0.le hp1 L_blk K hK1 _ zero_le_one (hbd_prod _)).trans (by simpa using htv1)
  have hb2 : |clockExp n₂ p K (fun s t => Y (s z₂) (t z₂) * Y (s (embedBox n₂ R z₂ u)) (t (embedBox n₂ R z₂ u))) -
      torusExp n₂ (fun s t => Y (s z₂) (t z₂) * Y (s (embedBox n₂ R z₂ u)) (t (embedBox n₂ R z₂ u)))| ≤ ε / 2 :=
    (abs_clockExp_sub_torusExp_le n₂ hp0.le hp1 L_blk K hK2 _ zero_le_one (hbd_prod _)).trans (by simpa using htv2)
  have hs1 := hone_side n₁ hn₁ hp0 hp hKT
  have hs2 := hone_side n₂ hn₂ hp0 hp hKT
  have htri1 := abs_sub_le (torusExp n₁ (fun s t => Y (s z₁) (t z₁) * Y (s (embedBox n₁ R z₁ u)) (t (embedBox n₁ R z₁ u))))
    (clockExp n₁ p K (fun s t => Y (s z₁) (t z₁) * Y (s (embedBox n₁ R z₁ u)) (t (embedBox n₁ R z₁ u))))
    (torusExp n₂ (fun s t => Y (s z₂) (t z₂) * Y (s (embedBox n₂ R z₂ u)) (t (embedBox n₂ R z₂ u))))
  have htri2 := abs_sub_le (clockExp n₁ p K (fun s t => Y (s z₁) (t z₁) * Y (s (embedBox n₁ R z₁ u)) (t (embedBox n₁ R z₁ u))))
    (clockExp n₂ p K (fun s t => Y (s z₂) (t z₂) * Y (s (embedBox n₂ R z₂ u)) (t (embedBox n₂ R z₂ u))))
    (torusExp n₂ (fun s t => Y (s z₂) (t z₂) * Y (s (embedBox n₂ R z₂ u)) (t (embedBox n₂ R z₂ u))))
  have htri3 := abs_sub_le (clockExp n₁ p K (fun s t => Y (s z₁) (t z₁) * Y (s (embedBox n₁ R z₁ u)) (t (embedBox n₁ R z₁ u))))
    ((Fintype.card (BoxLR → Bool) : ℝ)⁻¹ * ∑ sB : BoxLR → Bool, ∑ ωB : Fin K → BoxLR → Bool,
      clockWeight p K ωB * localPair K sB ωB)
    (clockExp n₂ p K (fun s t => Y (s z₂) (t z₂) * Y (s (embedBox n₂ R z₂ u)) (t (embedBox n₂ R z₂ u))))
  dsimp only [z₁, z₂] at hb1 hb2 hs1 hs2 htri1 htri2 htri3 ⊢
  rw [abs_sub_comm] at hb1 hs2
  linarith

/-- **CAUCHY CONVERGENCE OF NORMALIZED VARIANCE `Var(S_n) / (n + 3)^2 → τ^2 > 0`**! -/
theorem var_limit_exists (hloc : LocalApproxSpec)
    (Y : Bool → Bool → ℝ) (hbd : ∀ a b, |Y a b| ≤ 1) (hanti : ∀ a b, Y (!a) (!b) = -Y a b)
    {c_lb : ℝ} (hc_lb : 0 < c_lb)
    (hlb : ∀ n : ℕ, 3 ≤ n →
      c_lb * ((n + 3 : ℝ) ^ 2) ≤ torusExp n (fun s t => (∑ v : Site n, Y (s v) (t v)) ^ 2)) :
    ∃ τ : ℝ, 0 < τ ∧
      Tendsto (fun n => torusExp n (fun s t => (∑ v : Site n, Y (s v) (t v)) ^ 2) / ((n + 3 : ℝ) ^ 2))
        atTop (𝓝 (τ ^ 2)) := by
  let a : ℕ → ℝ := fun n =>
    torusExp n (fun s t => (∑ v : Site n, Y (s v) (t v)) ^ 2) / ((n + 3 : ℝ) ^ 2)
  -- First rewrite `a n = ∑ v : Site n, torusExp n (Y_0 * Y_v)` by translation invariance!
  have ha_eq : ∀ n : ℕ, a n =
      ∑ v : Site n, torusExp n (fun s t => Y (s (0, 0)) (t (0, 0)) * Y (s v) (t v)) := by
    intro n
    have hsq : torusExp n (fun s t => (∑ v : Site n, Y (s v) (t v)) ^ 2) =
        ∑ u : Site n, ∑ v : Site n, torusExp n (fun s t => Y (s u) (t u) * Y (s v) (t v)) := by
      unfold torusExp
      have h1 : ∀ s t : State n,
          (run ((n + 3) ^ 2) s t).toReal * (∑ v : Site n, Y (s v) (t v)) ^ 2 =
          ∑ u : Site n, ∑ v : Site n, (run ((n + 3) ^ 2) s t).toReal * (Y (s u) (t u) * Y (s v) (t v)) := by
        intro s t
        rw [pow_two (∑ v : Site n, Y (s v) (t v)), Finset.sum_mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro u _; rw [Finset.mul_sum]
      simp_rw [h1]
      have h2 : ∀ s : State n,
          ∑ t : State n, ∑ u : Site n, ∑ v : Site n,
            (run ((n + 3) ^ 2) s t).toReal * (Y (s u) (t u) * Y (s v) (t v)) =
          ∑ u : Site n, ∑ v : Site n, ∑ t : State n,
            (run ((n + 3) ^ 2) s t).toReal * (Y (s u) (t u) * Y (s v) (t v)) := by
        intro s
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro u _; rw [Finset.sum_comm]
      simp_rw [h2]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; arg 2; ext u; rw [Finset.sum_comm]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro u _; rw [Finset.mul_sum]
    have hrow : ∀ u : Site n,
        ∑ v : Site n, torusExp n (fun s t => Y (s u) (t u) * Y (s v) (t v)) =
        ∑ v : Site n, torusExp n (fun s t => Y (s (0, 0)) (t (0, 0)) * Y (s v) (t v)) := by
      intro u
      let e : Site n ≃ Site n :=
        { toFun := fun v => (v.1 + u.1, v.2 + u.2)
          invFun := fun v => (v.1 - u.1, v.2 - u.2)
          left_inv := fun ⟨i, j⟩ => by simp
          right_inv := fun ⟨i, j⟩ => by simp }
      rw [← Equiv.sum_comp e]
      apply Finset.sum_congr rfl; intro v _
      have hsh := torusExp_shift n u (fun s t => Y (s (0, 0)) (t (0, 0)) * Y (s v) (t v))
      simpa [e, shiftState] using hsh
    dsimp [a]
    rw [hsq]
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : (Fintype.card (Site n) : ℝ) = ((n + 3 : ℝ) ^ 2) := by
      simp [Site, Fintype.card_prod, Fintype.card_fin, sq]
    rw [hcard, mul_div_cancel_left₀ _ (by positivity)]
  -- Prove `CauchySeq a`!
  obtain ⟨C₁, c₁, hC₁, hc₁, hcov⟩ := cov_exp_decay hloc Y hbd hanti
  have hcauchy : CauchySeq a := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    -- Pick `R` so tail `∑_{d ≥ R + 1} (2d+2)^2 C₁ exp(-c₁ d) < ε / 4`
    have hsumm : Summable (fun d : ℕ => ((2 * (d : ℝ) + 2) ^ 2) * (C₁ * Real.exp (-c₁ * (d : ℝ)))) :=
      ((summable_poly_exp hc₁).mul_left C₁).congr (fun d => by ring)
    have htail_lim : Tendsto (fun R : ℕ =>
        ∑' d : ℕ, if R + 1 ≤ d then ((2 * (d : ℝ) + 2) ^ 2) * (C₁ * Real.exp (-c₁ * (d : ℝ))) else 0)
        atTop (𝓝 0) := by
      -- Express as `tsum - ∑_{d ∈ range (R+1)}`
      have hrew : ∀ R : ℕ,
          (∑' d : ℕ, if R + 1 ≤ d then ((2 * (d : ℝ) + 2) ^ 2) * (C₁ * Real.exp (-c₁ * (d : ℝ))) else 0) =
          (∑' d : ℕ, ((2 * (d : ℝ) + 2) ^ 2) * (C₁ * Real.exp (-c₁ * (d : ℝ)))) -
          ∑ d ∈ Finset.range (R + 1), ((2 * (d : ℝ) + 2) ^ 2) * (C₁ * Real.exp (-c₁ * (d : ℝ))) := by
        intro R
        have h1 := hsumm.sum_add_tsum_nat_add (R + 1)
        have hshift :
            (∑' d : ℕ, if R + 1 ≤ d then ((2 * (d : ℝ) + 2) ^ 2) * (C₁ * Real.exp (-c₁ * (d : ℝ))) else 0) =
            ∑' k : ℕ, ((2 * ((k + (R + 1) : ℕ) : ℝ) + 2) ^ 2) * (C₁ * Real.exp (-c₁ * ((k + (R + 1) : ℕ) : ℝ))) := by
          have hhs : Summable (fun d : ℕ =>
              if R + 1 ≤ d then ((2 * (d : ℝ) + 2) ^ 2) * (C₁ * Real.exp (-c₁ * (d : ℝ))) else 0) :=
            Summable.of_nonneg_of_le (fun d => by split_ifs <;> positivity)
              (fun d => by split_ifs; exact le_rfl; positivity) hsumm
          rw [← hhs.sum_add_tsum_nat_add (R + 1)]
          have h0 : ∑ d ∈ Finset.range (R + 1),
              (if R + 1 ≤ d then ((2 * (d : ℝ) + 2) ^ 2) * (C₁ * Real.exp (-c₁ * (d : ℝ))) else 0) = 0 := by
            apply Finset.sum_eq_zero; intro d hd
            have hlt : d < R + 1 := Finset.mem_range.mp hd
            rw [if_neg (by omega)]
          rw [h0, zero_add]
          apply tsum_congr; intro k; rw [if_pos (by omega)]
        rw [hshift]; linarith
      simp_rw [hrew]
      have hconv : Tendsto (fun R : ℕ =>
          ∑ d ∈ Finset.range (R + 1), ((2 * (d : ℝ) + 2) ^ 2) * (C₁ * Real.exp (-c₁ * (d : ℝ))))
          atTop (𝓝 (∑' d : ℕ, ((2 * (d : ℝ) + 2) ^ 2) * (C₁ * Real.exp (-c₁ * (d : ℝ))))) :=
        (hsumm.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
      have hsub := (tendsto_const_nhds (x := ∑' d : ℕ, ((2 * (d : ℝ) + 2) ^ 2) * (C₁ * Real.exp (-c₁ * (d : ℝ))))).sub hconv
      rwa [sub_self] at hsub
    obtain ⟨R, hR⟩ := (htail_lim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 4))).exists
    -- Pick `L` so `(2*R+1)^2 * (8 * hloc.C * exp(-hloc.c * L)) < ε / 2`
    have hL_lim : Tendsto (fun L : ℕ =>
        ((2 * R + 1 : ℝ) ^ 2) * (8 * hloc.C * Real.exp (-hloc.c * (L : ℝ)))) atTop (𝓝 0) := by
      have hexp : Tendsto (fun L : ℕ => Real.exp (-hloc.c * (L : ℝ))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun L : ℕ => (Real.exp (-hloc.c)) ^ L) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith [hloc.hc]))
        refine h1.congr (fun L => by rw [← Real.exp_nat_mul]; congr 1; ring)
      simpa using (hexp.const_mul (8 * hloc.C)).const_mul ((2 * R + 1 : ℝ) ^ 2)
    obtain ⟨L, hL⟩ := (hL_lim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 2))).exists
    refine ⟨4 * (L + R) + 4, fun n₁ hn₁ n₂ hn₂ => ?_⟩
    rw [Real.dist_eq, ha_eq n₁, ha_eq n₂]
    -- Split both sums into `torusDist ≤ R` and `R + 1 ≤ torusDist`!
    have hsplit : ∀ n : ℕ, 4 * (L + R) + 4 ≤ n →
        ∑ v : Site n, torusExp n (fun s t => Y (s (0, 0)) (t (0, 0)) * Y (s v) (t v)) =
        (∑ u : Fin (2 * R + 1) × Fin (2 * R + 1),
          torusExp n (fun s t => Y (s (0, 0)) (t (0, 0)) *
            Y (s (embedBox n R (0, 0) u)) (t (embedBox n R (0, 0) u)))) +
        ∑ v ∈ Finset.univ.filter (fun v : Site n => R + 1 ≤ torusDist n (0, 0) v),
          torusExp n (fun s t => Y (s (0, 0)) (t (0, 0)) * Y (s v) (t v)) := by
      intro n hn
      have hball := image_embedBox_zero_eq_ball n R (by omega)
      have hcompl : Finset.univ.filter (fun v : Site n => R + 1 ≤ torusDist n (0, 0) v) =
          Finset.univ \ Finset.univ.image (embedBox n R (0, 0)) := by
        rw [hball]; ext v; simp
      have hsd := Finset.sum_sdiff (s₁ := Finset.univ.image (embedBox n R (0, 0))) (s₂ := (Finset.univ : Finset (Site n)))
        (f := fun v : Site n => torusExp n (fun s t => Y (s (0, 0)) (t (0, 0)) * Y (s v) (t v)))
        (Finset.subset_univ _)
      refine hsd.symm.trans ?_
      rw [hcompl, add_comm]
      congr 1
      exact Finset.sum_image (fun u₁ _ u₂ _ h => embedBox_injective_swap n R (by omega) (0, 0) h)
    rw [hsplit n₁ hn₁, hsplit n₂ hn₂]
    have hrew : ∀ x₁ y₁ x₂ y₂ : ℝ, (x₁ + y₁) - (x₂ + y₂) = (x₁ - x₂) + y₁ - y₂ := fun _ _ _ _ => by ring
    rw [hrew]
    have hcore :
        |(∑ u : Fin (2 * R + 1) × Fin (2 * R + 1),
            torusExp n₁ (fun s t => Y (s (0, 0)) (t (0, 0)) *
              Y (s (embedBox n₁ R (0, 0) u)) (t (embedBox n₁ R (0, 0) u)))) -
         (∑ u : Fin (2 * R + 1) × Fin (2 * R + 1),
            torusExp n₂ (fun s t => Y (s (0, 0)) (t (0, 0)) *
              Y (s (embedBox n₂ R (0, 0) u)) (t (embedBox n₂ R (0, 0) u))))| ≤
        ((2 * R + 1 : ℝ) ^ 2) * (8 * hloc.C * Real.exp (-hloc.c * (L : ℝ))) := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        ∑ u : Fin (2 * R + 1) × Fin (2 * R + 1), |_ - _|
            ≤ ∑ _u : Fin (2 * R + 1) × Fin (2 * R + 1), (8 * hloc.C * Real.exp (-hloc.c * (L : ℝ))) := by
              apply Finset.sum_le_sum; intro u _
              exact cov_cross_torus_close hloc Y hbd R L n₁ n₂ (by omega) (by omega) u
        _ = ((2 * R + 1 : ℝ) ^ 2) * (8 * hloc.C * Real.exp (-hloc.c * (L : ℝ))) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
              push_cast; ring
    have ht1 : |∑ v ∈ Finset.univ.filter (fun v : Site n₁ => R + 1 ≤ torusDist n₁ (0, 0) v),
        torusExp n₁ (fun s t => Y (s (0, 0)) (t (0, 0)) * Y (s v) (t v))| ≤
        ∑' d : ℕ, if R + 1 ≤ d then ((2 * (d : ℝ) + 2) ^ 2) * (C₁ * Real.exp (-c₁ * (d : ℝ))) else 0 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (fun v _ => hcov n₁ (0, 0) v)).trans ?_
      exact sum_exp_torusDist_tail_le hC₁ hc₁ n₁ (0, 0) (R + 1)
    have ht2 : |∑ v ∈ Finset.univ.filter (fun v : Site n₂ => R + 1 ≤ torusDist n₂ (0, 0) v),
        torusExp n₂ (fun s t => Y (s (0, 0)) (t (0, 0)) * Y (s v) (t v))| ≤
        ∑' d : ℕ, if R + 1 ≤ d then ((2 * (d : ℝ) + 2) ^ 2) * (C₁ * Real.exp (-c₁ * (d : ℝ))) else 0 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (fun v _ => hcov n₂ (0, 0) v)).trans ?_
      exact sum_exp_torusDist_tail_le hC₁ hc₁ n₂ (0, 0) (R + 1)
    set S₁ : ℝ := ∑ u : Fin (2 * R + 1) × Fin (2 * R + 1),
        torusExp n₁ (fun s t => Y (s (0, 0)) (t (0, 0)) *
          Y (s (embedBox n₁ R (0, 0) u)) (t (embedBox n₁ R (0, 0) u)))
    set S₂ : ℝ := ∑ u : Fin (2 * R + 1) × Fin (2 * R + 1),
        torusExp n₂ (fun s t => Y (s (0, 0)) (t (0, 0)) *
          Y (s (embedBox n₂ R (0, 0) u)) (t (embedBox n₂ R (0, 0) u)))
    set T₁ : ℝ := ∑ v ∈ Finset.univ.filter (fun v : Site n₁ => R + 1 ≤ torusDist n₁ (0, 0) v),
        torusExp n₁ (fun s t => Y (s (0, 0)) (t (0, 0)) * Y (s v) (t v))
    set T₂ : ℝ := ∑ v ∈ Finset.univ.filter (fun v : Site n₂ => R + 1 ≤ torusDist n₂ (0, 0) v),
        torusExp n₂ (fun s t => Y (s (0, 0)) (t (0, 0)) * Y (s v) (t v))
    have htri := abs_sub (S₁ - S₂ + T₁) T₂
    have htri' := abs_add_le (S₁ - S₂) T₁
    change (∑' d : ℕ, if R + 1 ≤ d then ((2 * (d : ℝ) + 2) ^ 2) * (C₁ * Real.exp (-c₁ * (d : ℝ))) else 0) < ε / 4 at hR
    change ((2 * R + 1 : ℝ) ^ 2) * (8 * hloc.C * Real.exp (-hloc.c * (L : ℝ))) < ε / 2 at hL
    linarith
  obtain ⟨v_lim, hv_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hv_ge : c_lb ≤ v_lim := by
    apply ge_of_tendsto hv_lim
    filter_upwards [eventually_ge_atTop 3] with n hn
    dsimp [a]
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < (n + 3 : ℝ) ^ 2)).mpr (hlb n hn)
  have hv_pos : 0 < v_lim := lt_of_lt_of_le hc_lb hv_ge
  refine ⟨Real.sqrt v_lim, Real.sqrt_pos.mpr hv_pos, ?_⟩
  rw [Real.sq_sqrt hv_pos.le]
  exact hv_lim

/-! ## 4. 4-Block Coupling and Characteristic Function Subdivision (`H1`) -/

/-- Complex characteristic function of `g s t` under `torusExp n`. -/
noncomputable def torusCharFun (n : ℕ) (g : State n → State n → ℝ) (t : ℝ) : ℂ :=
  (Fintype.card (State n) : ℂ)⁻¹ *
    ∑ s : State n, ∑ t' : State n,
      ((run ((n + 3) ^ 2) s t').toReal : ℂ) * Complex.exp (((t * g s t' : ℝ) : ℂ) * Complex.I)

/-- Complex characteristic function under `clockWeight p K`. -/
noncomputable def clockCharFun (n : ℕ) (p : ℝ) (K : ℕ) (g : State n → State n → ℝ) (t : ℝ) : ℂ :=
  ∑ s : State n, ∑ ω : Fin K → Site n → Bool,
    (torusWeight n p K s ω : ℂ) *
      Complex.exp (((t * g s (execFin (torusGraph n) false s ω) : ℝ) : ℂ) * Complex.I)

lemma norm_exp_I_sub_exp_I_le (x y : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I)‖ ≤ |x - y| := by
  have h1 : Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I) =
      Complex.exp ((y : ℂ) * Complex.I) * (Complex.exp (((x - y : ℝ) : ℂ) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  set u := x - y
  have hsq : ‖Complex.exp ((u : ℂ) * Complex.I) - 1‖ ^ 2 ≤ u ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.one_re,
      Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.one_im]
    have htrig : (Real.cos u - 1) * (Real.cos u - 1) + Real.sin u * Real.sin u =
        4 * (Real.sin (u / 2)) ^ 2 := by
      have hc : Real.cos u = 1 - 2 * (Real.sin (u / 2)) ^ 2 := by
        have h := Real.cos_two_mul (u / 2)
        have h2 : 2 * (u / 2) = u := by ring
        rw [h2] at h
        nlinarith [Real.sin_sq_add_cos_sq (u / 2)]
      have hsc := Real.sin_sq_add_cos_sq u
      nlinarith
    have hsin : (Real.sin (u / 2)) ^ 2 ≤ (u / 2) ^ 2 := by
      have hs := Real.abs_sin_le_abs (x := u / 2)
      have := sq_le_sq.mpr (by simpa [abs_abs] using hs)
      nlinarith [sq_abs (Real.sin (u / 2)), sq_abs (u / 2)]
    linarith
  have hnn : 0 ≤ ‖Complex.exp ((u : ℂ) * Complex.I) - 1‖ := norm_nonneg _
  rw [← Real.sqrt_sq hnn, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq

lemma norm_clockCharFun_sub_torusCharFun_le (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (L_blk K : ℕ) (hK : (n + 3) ^ 2 * L_blk ≤ K) (g : State n → State n → ℝ) (t : ℝ) :
    ‖clockCharFun n p K g t - torusCharFun n g t‖ ≤
      2 * (K : ℝ) * (((n + 3) ^ 2 : ℕ) : ℝ) ^ 2 * p ^ 2 +
      2 * (((n + 3) ^ 2 : ℕ) : ℝ) * (1 - p) ^ L_blk := by
  have hclk_eq : clockCharFun n p K g t =
      (Fintype.card (State n) : ℂ)⁻¹ *
        ∑ s : State n, ∑ t' : State n,
          (execProb n p K s t' : ℂ) * Complex.exp (((t * g s t' : ℝ) : ℂ) * Complex.I) := by
    unfold clockCharFun torusWeight execProb
    simp_rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, mul_assoc, ← Finset.mul_sum]
    congr 1; apply Finset.sum_congr rfl; intro s _
    simp_rw [Complex.ofReal_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro ω _
    rw [Finset.sum_eq_single (execFin (torusGraph n) false s ω)]
    · simp
    · intro t' _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hclk_eq, torusCharFun, ← mul_sub, norm_mul, norm_inv, Complex.norm_natCast,
      ← Finset.sum_sub_distrib]
  have hcard_pos : (0 : ℝ) < (Fintype.card (State n) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := State n)
  calc
    (Fintype.card (State n) : ℝ)⁻¹ * ‖∑ s : State n, _‖
        ≤ (Fintype.card (State n) : ℝ)⁻¹ * ∑ s : State n,
            tvDist n (execProb n p K s) (fun t' => (run ((n + 3) ^ 2) s t').toReal) := by
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hcard_pos.le)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun s _ => ?_))
          rw [← Finset.sum_sub_distrib]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun t' _ => ?_))
          rw [← sub_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, ← Complex.ofReal_sub,
              Complex.norm_real, Real.norm_eq_abs]
    _ ≤ (Fintype.card (State n) : ℝ)⁻¹ * ∑ _s : State n,
          (2 * (K : ℝ) * (((n + 3) ^ 2 : ℕ) : ℝ) ^ 2 * p ^ 2 +
           2 * (((n + 3) ^ 2 : ℕ) : ℝ) * (1 - p) ^ L_blk) := by
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hcard_pos.le)
          apply Finset.sum_le_sum; intro s _
          exact bridge_tv n hp0 hp1 L_blk ((n + 3) ^ 2) s (totalEnergy_torus_le n false s) K hK
    _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hcard_pos.ne']

lemma norm_torusCharFun_le_one (n : ℕ) (g : State n → State n → ℝ) (t : ℝ) :
    ‖torusCharFun n g t‖ ≤ 1 := by
  unfold torusCharFun
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have hcard_pos : (0 : ℝ) < (Fintype.card (State n) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := State n)
  have hrun_sum : ∀ s : State n, ∑ r : State n, (run ((n + 3) ^ 2) s r).toReal = 1 := by
    intro s
    have hts := (run ((n + 3) ^ 2) s).tsum_coe
    rw [tsum_fintype] at hts
    rw [← ENNReal.toReal_sum (fun r _ => PMF.apply_ne_top _ r), hts, ENNReal.toReal_one]
  calc
    (Fintype.card (State n) : ℝ)⁻¹ *
        ‖∑ s : State n, ∑ r : State n, ((run ((n + 3) ^ 2) s r).toReal : ℂ) *
          Complex.exp (((t * g s r : ℝ) : ℂ) * Complex.I)‖
        ≤ (Fintype.card (State n) : ℝ)⁻¹ *
            ∑ s : State n, ∑ r : State n, (run ((n + 3) ^ 2) s r).toReal := by
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hcard_pos.le)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun s _ => ?_))
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun r _ => ?_))
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg,
              Complex.norm_exp_ofReal_mul_I, mul_one]
    _ = 1 := by
          simp_rw [hrun_sum]
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hcard_pos.ne']

lemma norm_clockCharFun_le_one (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (K : ℕ)
    (g : State n → State n → ℝ) (t : ℝ) :
    ‖clockCharFun n p K g t‖ ≤ 1 := by
  unfold clockCharFun
  calc
    ‖∑ s : State n, ∑ ω : Fin K → Site n → Bool, (torusWeight n p K s ω : ℂ) *
        Complex.exp (((t * g s (execFin (torusGraph n) false s ω) : ℝ) : ℂ) * Complex.I)‖
        ≤ ∑ s : State n, ∑ ω : Fin K → Site n → Bool, torusWeight n p K s ω := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun s _ => ?_))
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun ω _ => ?_))
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (torusWeight_nonneg n hp0 hp1 K s ω),
              Complex.norm_exp_ofReal_mul_I, mul_one]
    _ = 1 := sum_torusWeight_eq_one n p K

lemma fourth_lipschitz_C (a b : ℂ) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖a ^ 4 - b ^ 4‖ ≤ 4 * ‖a - b‖ := by
  have hab : ‖a + b‖ ≤ 2 := (norm_add_le a b).trans (by linarith)
  have hsq : ‖a ^ 2 + b ^ 2‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_pow, norm_pow]
    nlinarith [norm_nonneg a, norm_nonneg b]
  rw [show a ^ 4 - b ^ 4 = (a ^ 2 + b ^ 2) * (a + b) * (a - b) by ring, norm_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul hsq hab (norm_nonneg _) (by norm_num)).trans (by norm_num)) (norm_nonneg _)

lemma norm_torusCharFun_sub_le_L2 (n : ℕ) (g₁ g₂ : State n → State n → ℝ) (t : ℝ) :
    ‖torusCharFun n g₁ t - torusCharFun n g₂ t‖ ≤
      |t| * Real.sqrt (torusExp n (fun s r => (g₁ s r - g₂ s r) ^ 2)) := by
  let w (p : State n × State n) : ℝ :=
    (Fintype.card (State n) : ℝ)⁻¹ * (run ((n + 3) ^ 2) p.1 p.2).toReal
  have hw_nn : ∀ p, 0 ≤ w p := fun p =>
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) ENNReal.toReal_nonneg
  have hsum_w : ∑ p : State n × State n, w p = 1 := by
    rw [Fintype.sum_prod_type]
    have h1 : ∑ s : State n, ∑ r : State n, w (s, r) = torusExp n (fun _ _ => 1) := by
      unfold torusExp w; simp_rw [← Finset.mul_sum, mul_one]
    rw [h1, torusExp_const]
  have hcs : (∑ p : State n × State n, w p * |g₁ p.1 p.2 - g₂ p.1 p.2|) ^ 2 ≤
      ∑ p : State n × State n, w p * (g₁ p.1 p.2 - g₂ p.1 p.2) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (State n × State n))
      (fun p => Real.sqrt (w p)) (fun p => Real.sqrt (w p) * |g₁ p.1 p.2 - g₂ p.1 p.2|)
    have hL : ∀ p, Real.sqrt (w p) * (Real.sqrt (w p) * |g₁ p.1 p.2 - g₂ p.1 p.2|) =
        w p * |g₁ p.1 p.2 - g₂ p.1 p.2| := fun p => by
      rw [← mul_assoc, Real.mul_self_sqrt (hw_nn p)]
    have hR1 : ∀ p, (Real.sqrt (w p)) ^ 2 = w p := fun p => Real.sq_sqrt (hw_nn p)
    have hR2 : ∀ p, (Real.sqrt (w p) * |g₁ p.1 p.2 - g₂ p.1 p.2|) ^ 2 =
        w p * (g₁ p.1 p.2 - g₂ p.1 p.2) ^ 2 := fun p => by
      rw [mul_pow, Real.sq_sqrt (hw_nn p), sq_abs]
    simp_rw [hL, hR1, hR2] at h
    rw [hsum_w, one_mul] at h
    exact h
  have hL1 : ∑ p : State n × State n, w p * |g₁ p.1 p.2 - g₂ p.1 p.2| ≤
      Real.sqrt (torusExp n (fun s r => (g₁ s r - g₂ s r) ^ 2)) := by
    have h2 : ∑ p : State n × State n, w p * (g₁ p.1 p.2 - g₂ p.1 p.2) ^ 2 =
        torusExp n (fun s r => (g₁ s r - g₂ s r) ^ 2) := by
      rw [Fintype.sum_prod_type]; unfold torusExp w; simp_rw [Finset.mul_sum, mul_assoc]
    rw [← h2]
    exact Real.le_sqrt_of_sq_le hcs
  have hcard_pos : (0 : ℝ) < (Fintype.card (State n) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := State n)
  calc
    ‖torusCharFun n g₁ t - torusCharFun n g₂ t‖
        = (Fintype.card (State n) : ℝ)⁻¹ *
            ‖∑ s : State n, ∑ r : State n, ((run ((n + 3) ^ 2) s r).toReal : ℂ) *
              (Complex.exp (((t * g₁ s r : ℝ) : ℂ) * Complex.I) -
               Complex.exp (((t * g₂ s r : ℝ) : ℂ) * Complex.I))‖ := by
          unfold torusCharFun
          rw [← mul_sub, norm_mul, norm_inv, Complex.norm_natCast]
          congr 2
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro s _
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro r _; ring
    _ ≤ (Fintype.card (State n) : ℝ)⁻¹ *
          ∑ s : State n, ∑ r : State n, (run ((n + 3) ^ 2) s r).toReal *
            (|t| * |g₁ s r - g₂ s r|) := by
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hcard_pos.le)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun s _ => ?_))
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun r _ => ?_))
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
          apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
          refine (norm_exp_I_sub_exp_I_le (t * g₁ s r) (t * g₂ s r)).trans_eq ?_
          rw [← mul_sub, abs_mul]
    _ = |t| * ∑ p : State n × State n, w p * |g₁ p.1 p.2 - g₂ p.1 p.2| := by
          rw [Fintype.sum_prod_type]
          unfold w
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro s _
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro r _; ring
    _ ≤ |t| * Real.sqrt (torusExp n (fun s r => (g₁ s r - g₂ s r) ^ 2)) :=
          mul_le_mul_of_nonneg_left hL1 (abs_nonneg t)

/-- Map `Fin 4 × (Fin ((n+3)/2) × Fin ((n+3)/2))` injectively into `Site n` as 4 disjoint packed squares. -/
def bigMap (n : ℕ) (j : Fin 4) (u : Fin ((n + 3) / 2) × Fin ((n + 3) / 2)) : Site n :=
  let d := (n + 3) / 2
  match j with
  | 0 => (⟨u.1.val, by omega⟩, ⟨u.2.val, by omega⟩)
  | 1 => (⟨u.1.val + d, by omega⟩, ⟨u.2.val, by omega⟩)
  | 2 => (⟨u.1.val, by omega⟩, ⟨u.2.val + d, by omega⟩)
  | 3 => (⟨u.1.val + d, by omega⟩, ⟨u.2.val + d, by omega⟩)

/-- Map `Fin ((n+3)/2) × Fin ((n+3)/2)` injectively into `Site (n / 2)`. -/
def smallMap (n : ℕ) (u : Fin ((n + 3) / 2) × Fin ((n + 3) / 2)) : Site (n / 2) :=
  (⟨u.1.val, by omega⟩, ⟨u.2.val, by omega⟩)

lemma bigMap_injective (n : ℕ) :
    Function.Injective (fun p : Fin 4 × (Fin ((n + 3) / 2) × Fin ((n + 3) / 2)) =>
      bigMap n p.1 p.2) := by
  rintro ⟨j₁, ⟨x₁, y₁⟩⟩ ⟨j₂, ⟨x₂, y₂⟩⟩ h
  dsimp only at h
  have hx₁ := x₁.isLt; have hy₁ := y₁.isLt; have hx₂ := x₂.isLt; have hy₂ := y₂.isLt
  fin_cases j₁ <;> fin_cases j₂ <;>
    simp only [bigMap, Prod.mk.injEq, Fin.ext_iff] at h ⊢ <;>
    first
    | (exfalso; omega)
    | exact ⟨trivial, by omega, by omega⟩

lemma smallMap_injective (n : ℕ) : Function.Injective (smallMap n) := by
  rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
  simp only [smallMap, Prod.mk.injEq, Fin.ext_iff] at h
  exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)

/-- Interior of the `d × d` square at margin `L`. -/
def intSquare (n L : ℕ) : Finset (Fin ((n + 3) / 2) × Fin ((n + 3) / 2)) :=
  Finset.univ.filter (fun u => L ≤ u.1.val ∧ u.1.val + L < (n + 3) / 2 ∧
    L ≤ u.2.val ∧ u.2.val + L < (n + 3) / 2)

lemma card_compl_intSquare_le (n L : ℕ) :
    ((Finset.univ : Finset (Fin ((n + 3) / 2) × Fin ((n + 3) / 2))) \ intSquare n L).card ≤
      4 * ((n + 3) / 2) * L := by
  let d := (n + 3) / 2
  let S1 := Finset.univ.filter (fun u : Fin d × Fin d => u.1.val < L)
  let S2 := Finset.univ.filter (fun u : Fin d × Fin d => d ≤ u.1.val + L)
  let S3 := Finset.univ.filter (fun u : Fin d × Fin d => u.2.val < L)
  let S4 := Finset.univ.filter (fun u : Fin d × Fin d => d ≤ u.2.val + L)
  have hsub : Finset.univ \ intSquare n L ⊆ (S1 ∪ S2) ∪ (S3 ∪ S4) := by
    intro u hu
    simp only [intSquare, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and,
      not_and_or, not_le, not_lt] at hu
    simp only [S1, S2, S3, S4, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have h1 : S1.card ≤ d * L := by
    have hs : S1 ⊆ (Finset.univ.filter (fun x : Fin d => x.val < L)) ×ˢ (Finset.univ : Finset (Fin d)) := by
      intro ⟨x, y⟩ h; simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at h ⊢; exact ⟨h, trivial⟩
    refine (Finset.card_le_card hs).trans ?_
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    have hflt : (Finset.univ.filter (fun x : Fin d => x.val < L)).card ≤ L := by
      have hi : (Finset.univ.filter (fun x : Fin d => x.val < L)).image Fin.val ⊆ Finset.range L := by
        intro k hk; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
      rw [← Finset.card_image_of_injective _ Fin.val_injective]
      exact (Finset.card_le_card hi).trans (by simp)
    nlinarith
  have h2 : S2.card ≤ d * L := by
    have hs : S2 ⊆ (Finset.univ.filter (fun x : Fin d => d ≤ x.val + L)) ×ˢ (Finset.univ : Finset (Fin d)) := by
      intro ⟨x, y⟩ h; simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at h ⊢; exact ⟨h, trivial⟩
    refine (Finset.card_le_card hs).trans ?_
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    have hflt : (Finset.univ.filter (fun x : Fin d => d ≤ x.val + L)).card ≤ L := by
      have hi : (Finset.univ.filter (fun x : Fin d => d ≤ x.val + L)).image (fun x : Fin d => d - 1 - x.val) ⊆
          Finset.range L := by
        intro k hk; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
        have hx1 := (Finset.mem_filter.mp hx).2; have hx2 := x.isLt
        exact Finset.mem_range.mpr (by omega)
      have hinj : Function.Injective (fun x : Fin d => d - 1 - x.val) := by
        intro x y h; dsimp only at h; ext; have := x.isLt; have := y.isLt; omega
      rw [← Finset.card_image_of_injective _ hinj]
      exact (Finset.card_le_card hi).trans (by simp)
    nlinarith
  have h3 : S3.card ≤ d * L := by
    have hs : S3 ⊆ (Finset.univ : Finset (Fin d)) ×ˢ (Finset.univ.filter (fun y : Fin d => y.val < L)) := by
      intro ⟨x, y⟩ h; simp only [S3, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at h ⊢; exact h
    refine (Finset.card_le_card hs).trans ?_
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    have hflt : (Finset.univ.filter (fun y : Fin d => y.val < L)).card ≤ L := by
      have hi : (Finset.univ.filter (fun y : Fin d => y.val < L)).image Fin.val ⊆ Finset.range L := by
        intro k hk; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hk
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hy).2
      rw [← Finset.card_image_of_injective _ Fin.val_injective]
      exact (Finset.card_le_card hi).trans (by simp)
    nlinarith
  have h4 : S4.card ≤ d * L := by
    have hs : S4 ⊆ (Finset.univ : Finset (Fin d)) ×ˢ (Finset.univ.filter (fun y : Fin d => d ≤ y.val + L)) := by
      intro ⟨x, y⟩ h; simp only [S4, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at h ⊢; exact h
    refine (Finset.card_le_card hs).trans ?_
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    have hflt : (Finset.univ.filter (fun y : Fin d => d ≤ y.val + L)).card ≤ L := by
      have hi : (Finset.univ.filter (fun y : Fin d => d ≤ y.val + L)).image (fun y : Fin d => d - 1 - y.val) ⊆
          Finset.range L := by
        intro k hk; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hk
        have hy1 := (Finset.mem_filter.mp hy).2; have hy2 := y.isLt
        exact Finset.mem_range.mpr (by omega)
      have hinj : Function.Injective (fun y : Fin d => d - 1 - y.val) := by
        intro x y h; dsimp only at h; ext; have := x.isLt; have := y.isLt; omega
      rw [← Finset.card_image_of_injective _ hinj]
      exact (Finset.card_le_card hi).trans (by simp)
    nlinarith
  have hu1 := Finset.card_union_le (S1 ∪ S2) (S3 ∪ S4)
  have hu2 := Finset.card_union_le S1 S2
  have hu3 := Finset.card_union_le S3 S4
  have hc := Finset.card_le_card hsub
  dsimp only [d] at h1 h2 h3 h4
  nlinarith

/-- On an interior coordinate `u ∈ intSquare n L`, `embedBox` around `bigMap n j u` and around
`smallMap n u` land at matching coordinates inside the `d × d` square (no wraparound!). -/
lemma embedBox_bigMap_int (n L : ℕ) (hL : 2 * L + 1 ≤ (n + 3) / 2)
    (j : Fin 4) (u : Fin ((n + 3) / 2) × Fin ((n + 3) / 2)) (hu : u ∈ intSquare n L)
    (w : Fin (2 * L + 1) × Fin (2 * L + 1)) :
    embedBox n L (bigMap n j u) w =
      bigMap n j (⟨u.1.val + w.1.val - L, by
        simp only [intSquare, Finset.mem_filter, Finset.mem_univ, true_and] at hu; omega⟩,
        ⟨u.2.val + w.2.val - L, by
        simp only [intSquare, Finset.mem_filter, Finset.mem_univ, true_and] at hu; omega⟩) := by
  simp only [intSquare, Finset.mem_filter, Finset.mem_univ, true_and] at hu
  have hLm : L % (n + 3) = L := Nat.mod_eq_of_lt (by omega)
  fin_cases j <;>
    (unfold embedBox bigMap; ext <;> dsimp only <;> rw [hLm] <;>
     · have hw1 := w.1.isLt; have hw2 := w.2.isLt
       have hrew : ∀ A B : ℕ, L ≤ A → A + B - L < n + 3 →
           (A + B + (n + 3) - L) % (n + 3) = A + B - L := fun A B h1 h2 => by
         have : A + B + (n + 3) - L = (A + B - L) + (n + 3) := by omega
         rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt h2]
       first
       | (have := hrew u.1.val w.1.val (by omega) (by omega); omega)
       | (have := hrew (u.1.val + (n + 3) / 2) w.1.val (by omega) (by omega); omega)
       | (have := hrew u.2.val w.2.val (by omega) (by omega); omega)
       | (have := hrew (u.2.val + (n + 3) / 2) w.2.val (by omega) (by omega); omega))

lemma embedBox_smallMap_int (n L : ℕ) (hL : 2 * L + 1 ≤ (n + 3) / 2)
    (u : Fin ((n + 3) / 2) × Fin ((n + 3) / 2)) (hu : u ∈ intSquare n L)
    (w : Fin (2 * L + 1) × Fin (2 * L + 1)) :
    embedBox (n / 2) L (smallMap n u) w =
      smallMap n (⟨u.1.val + w.1.val - L, by
        simp only [intSquare, Finset.mem_filter, Finset.mem_univ, true_and] at hu; omega⟩,
        ⟨u.2.val + w.2.val - L, by
        simp only [intSquare, Finset.mem_filter, Finset.mem_univ, true_and] at hu; omega⟩) := by
  simp only [intSquare, Finset.mem_filter, Finset.mem_univ, true_and] at hu
  have hLm : L % (n / 2 + 3) = L := Nat.mod_eq_of_lt (by omega)
  unfold embedBox smallMap
  ext <;> dsimp only <;> rw [hLm]
  · have hw1 := w.1.isLt
    have : u.1.val + w.1.val + (n / 2 + 3) - L = (u.1.val + w.1.val - L) + (n / 2 + 3) := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · have hw2 := w.2.isLt
    have : u.2.val + w.2.val + (n / 2 + 3) - L = (u.2.val + w.2.val - L) + (n / 2 + 3) := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma four_block_marginal (n : ℕ) (p : ℝ) (K : ℕ)
    (F : State n → (Fin K → Site n → Bool) → ℝ) :
    let Small := State (n / 2) × (Fin K → Site (n / 2) → Bool)
    let Big := State n × (Fin K → Site n → Bool)
    let wS (x : Small) : ℝ := torusWeight (n / 2) p K x.1 x.2
    let wB (y : Big) : ℝ := torusWeight n p K y.1 y.2
    let W (xy : (Fin 4 → Small) × Big) : ℝ := (∏ j : Fin 4, wS (xy.1 j)) * wB xy.2
    let sBig (xy : (Fin 4 → Small) × Big) : State n := fun v =>
      if h : ∃ q : Fin 4 × (Fin ((n + 3) / 2) × Fin ((n + 3) / 2)), bigMap n q.1 q.2 = v then
        let q := Classical.choose h
        (xy.1 q.1).1 (smallMap n q.2)
      else xy.2.1 v
    let ωBig (xy : (Fin 4 → Small) × Big) : Fin K → Site n → Bool := fun k v =>
      if h : ∃ q : Fin 4 × (Fin ((n + 3) / 2) × Fin ((n + 3) / 2)), bigMap n q.1 q.2 = v then
        let q := Classical.choose h
        (xy.1 q.1).2 k (smallMap n q.2)
      else xy.2.2 k v
    ∑ xy : (Fin 4 → Small) × Big, W xy * F (sBig xy) (ωBig xy) =
    ∑ s : State n, ∑ ω : Fin K → Site n → Bool, torusWeight n p K s ω * F s ω := by
  intro Small Big wS wB W sBig ωBig
  let d := (n + 3) / 2
  let BigSet : Finset (Site n) :=
    Finset.univ.image (fun p : Fin 4 × (Fin d × Fin d) => bigMap n p.1 p.2)
  have hsBig_in : ∀ xy j u, sBig xy (bigMap n j u) = (xy.1 j).1 (smallMap n u) := by
    intro xy j u
    dsimp [sBig]
    have hex : ∃ q : Fin 4 × (Fin ((n + 3) / 2) × Fin ((n + 3) / 2)), bigMap n q.1 q.2 = bigMap n j u :=
      ⟨(j, u), rfl⟩
    rw [dif_pos hex]
    have hq : Classical.choose hex = (j, u) := bigMap_injective n (Classical.choose_spec hex)
    rw [hq]
  have hωBig_in : ∀ xy k j u, ωBig xy k (bigMap n j u) = (xy.1 j).2 k (smallMap n u) := by
    intro xy k j u
    dsimp [ωBig]
    have hex : ∃ q : Fin 4 × (Fin ((n + 3) / 2) × Fin ((n + 3) / 2)), bigMap n q.1 q.2 = bigMap n j u :=
      ⟨(j, u), rfl⟩
    rw [dif_pos hex]
    have hq : Classical.choose hex = (j, u) := bigMap_injective n (Classical.choose_spec hex)
    rw [hq]
  let eS : State n ≃ ({v // v ∈ BigSet} → Bool) × ({v // v ∉ BigSet} → Bool) :=
    Equiv.piEquivPiSubtypeProd (fun v => v ∈ BigSet) (fun _ => Bool)
  let eW := clockSplitEquiv (V := Site n) K BigSet
  let eQ : (Fin 4 × (Fin d × Fin d)) ≃ {v // v ∈ BigSet} :=
    Equiv.ofBijective (fun q => ⟨bigMap n q.1 q.2, Finset.mem_image_of_mem _ (Finset.mem_univ q)⟩)
      ⟨fun q₁ q₂ h => bigMap_injective n (congrArg Subtype.val h),
       fun ⟨v, hv⟩ => by obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hv; exact ⟨q, rfl⟩⟩
  let mkS (sIn : Fin 4 → (Fin d × Fin d → Bool)) (sOut : {v // v ∉ BigSet} → Bool) : State n :=
    eS.symm (fun v => sIn (eQ.symm v).1 (eQ.symm v).2, sOut)
  let mkW (ωIn : Fin 4 → (Fin K → Fin d × Fin d → Bool))
      (ωOut : Fin K → {v // v ∉ BigSet} → Bool) : Fin K → Site n → Bool :=
    eW.symm (fun k v => ωIn (eQ.symm v).1 k (eQ.symm v).2, ωOut)
  have hmk_eq : ∀ xy : (Fin 4 → Small) × Big,
      sBig xy = mkS (fun j u => (xy.1 j).1 (smallMap n u)) (eS xy.2.1).2 ∧
      ωBig xy = mkW (fun j k u => (xy.1 j).2 k (smallMap n u)) (eW xy.2.2).2 := by
    intro xy
    constructor
    · ext v
      by_cases hv : v ∈ BigSet
      · obtain ⟨⟨j, u⟩, _, rfl⟩ := Finset.mem_image.mp hv
        rw [hsBig_in xy j u]
        have h1 : eQ.symm ⟨bigMap n j u, hv⟩ = (j, u) := by
          apply eQ.injective; rw [Equiv.apply_symm_apply]; rfl
        simp [mkS, eS, hv, h1]
      · have hnot : ¬ ∃ q : Fin 4 × (Fin d × Fin d), bigMap n q.1 q.2 = v := by
          rintro ⟨q, rfl⟩; exact hv (Finset.mem_image_of_mem _ (Finset.mem_univ q))
        dsimp [sBig, mkS, eS]
        rw [dif_neg hnot]
        simp [hv]
    · ext k v
      by_cases hv : v ∈ BigSet
      · obtain ⟨⟨j, u⟩, _, rfl⟩ := Finset.mem_image.mp hv
        rw [hωBig_in xy k j u]
        have h1 : eQ.symm ⟨bigMap n j u, hv⟩ = (j, u) := by
          apply eQ.injective; rw [Equiv.apply_symm_apply]; rfl
        simp [mkW, eW, clockSplitEquiv, hv, h1]
      · have hnot : ¬ ∃ q : Fin 4 × (Fin d × Fin d), bigMap n q.1 q.2 = v := by
          rintro ⟨q, rfl⟩; exact hv (Finset.mem_image_of_mem _ (Finset.mem_univ q))
        dsimp [ωBig, mkW, eW, clockSplitEquiv]
        rw [dif_neg hnot]
        simp [hv]
  have hcard_d : (Fintype.card (Fin d × Fin d → Bool) : ℝ) ^ 4 =
      (Fintype.card ({v // v ∈ BigSet} → Bool) : ℝ) := by
    have h1 : Fintype.card ({v // v ∈ BigSet} → Bool) =
        Fintype.card (Fin 4 → (Fin d × Fin d → Bool)) := by
      have hcur : (Fin 4 × (Fin d × Fin d) → Bool) ≃ (Fin 4 → (Fin d × Fin d → Bool)) :=
        Equiv.curry _ _ _
      exact Fintype.card_congr ((Equiv.arrowCongr eQ.symm (Equiv.refl Bool)).trans hcur)
    rw [h1]
    conv_rhs => rw [Fintype.card_fun, Fintype.card_fin]
    norm_cast
  have hLHS : ∑ xy : (Fin 4 → Small) × Big, W xy * F (sBig xy) (ωBig xy) =
      ∑ sIn : Fin 4 → (Fin d × Fin d → Bool),
      ∑ ωIn : Fin 4 → (Fin K → Fin d × Fin d → Bool),
      ∑ sOut : {v // v ∉ BigSet} → Bool,
      ∑ ωOut : Fin K → {v // v ∉ BigSet} → Bool,
        ((Fintype.card ({v // v ∈ BigSet} → Bool) : ℝ)⁻¹ * (∏ j : Fin 4, clockWeight p K (ωIn j))) *
        ((Fintype.card ({v // v ∉ BigSet} → Bool) : ℝ)⁻¹ * clockWeight p K ωOut) *
        F (mkS sIn sOut) (mkW ωIn ωOut) := by
    rw [Fintype.sum_prod_type]
    have hy_step : ∀ xs : Fin 4 → Small,
        ∑ y : Big, W (xs, y) * F (sBig (xs, y)) (ωBig (xs, y)) =
        (∏ j : Fin 4, wS (xs j)) *
          ((Fintype.card ({v // v ∉ BigSet} → Bool) : ℝ)⁻¹ *
            ∑ sOut : {v // v ∉ BigSet} → Bool, ∑ ωOut : Fin K → {v // v ∉ BigSet} → Bool,
              clockWeight p K ωOut *
                F (mkS (fun j u => (xs j).1 (smallMap n u)) sOut)
                  (mkW (fun j k u => (xs j).2 k (smallMap n u)) ωOut)) := by
      intro xs
      have hcongr : ∀ y : Big, W (xs, y) * F (sBig (xs, y)) (ωBig (xs, y)) =
          (∏ j : Fin 4, wS (xs j)) * (wB y *
            F (mkS (fun j u => (xs j).1 (smallMap n u)) (fun v => y.1 v.1))
              (mkW (fun j k u => (xs j).2 k (smallMap n u)) (fun k v => y.2 k v.1))) := by
        intro y
        have hm := hmk_eq (xs, y)
        rw [hm.1, hm.2]
        have hs2 : (eS y.1).2 = fun v => y.1 v.1 := by ext v; simp [eS]
        have hω2 : (eW y.2).2 = fun k v => y.2 k v.1 := rfl
        rw [hs2, hω2]
        dsimp [W]; ring
      simp_rw [hcongr, ← Finset.mul_sum]
      congr 1
      rw [Fintype.sum_prod_type]
      exact torusWeight_restrict_inj n p K (Subtype.val : {v // v ∉ BigSet} → Site n)
        Subtype.val_injective (fun sOut ωOut =>
          F (mkS (fun j u => (xs j).1 (smallMap n u)) sOut)
            (mkW (fun j k u => (xs j).2 k (smallMap n u)) ωOut))
    simp_rw [hy_step]
    have hcomm :
        ∑ xs : Fin 4 → Small,
          (∏ j : Fin 4, wS (xs j)) *
            ((Fintype.card ({v // v ∉ BigSet} → Bool) : ℝ)⁻¹ *
              ∑ sOut : {v // v ∉ BigSet} → Bool, ∑ ωOut : Fin K → {v // v ∉ BigSet} → Bool,
                clockWeight p K ωOut *
                  F (mkS (fun j u => (xs j).1 (smallMap n u)) sOut)
                    (mkW (fun j k u => (xs j).2 k (smallMap n u)) ωOut)) =
        ∑ sOut : {v // v ∉ BigSet} → Bool, ∑ ωOut : Fin K → {v // v ∉ BigSet} → Bool,
          ((Fintype.card ({v // v ∉ BigSet} → Bool) : ℝ)⁻¹ * clockWeight p K ωOut) *
            ∑ xs : Fin 4 → Small, (∏ j : Fin 4, wS (xs j)) *
              F (mkS (fun j u => (xs j).1 (smallMap n u)) sOut)
                (mkW (fun j k u => (xs j).2 k (smallMap n u)) ωOut) := by
      have hexp : ∀ xs : Fin 4 → Small,
          (∏ j : Fin 4, wS (xs j)) *
            ((Fintype.card ({v // v ∉ BigSet} → Bool) : ℝ)⁻¹ *
              ∑ sOut : {v // v ∉ BigSet} → Bool, ∑ ωOut : Fin K → {v // v ∉ BigSet} → Bool,
                clockWeight p K ωOut *
                  F (mkS (fun j u => (xs j).1 (smallMap n u)) sOut)
                    (mkW (fun j k u => (xs j).2 k (smallMap n u)) ωOut)) =
          ∑ sOut : {v // v ∉ BigSet} → Bool, ∑ ωOut : Fin K → {v // v ∉ BigSet} → Bool,
            ((Fintype.card ({v // v ∉ BigSet} → Bool) : ℝ)⁻¹ * clockWeight p K ωOut) *
              ((∏ j : Fin 4, wS (xs j)) *
                F (mkS (fun j u => (xs j).1 (smallMap n u)) sOut)
                  (mkW (fun j k u => (xs j).2 k (smallMap n u)) ωOut)) := by
        intro xs
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro sOut _
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro ωOut _; ring
      simp_rw [hexp]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro sOut _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro ωOut _
      rw [← Finset.mul_sum]
    rw [hcomm]
    have hfour : ∀ (G : (Fin 4 → (Fin d × Fin d → Bool)) →
          (Fin 4 → (Fin K → Fin d × Fin d → Bool)) → ℝ),
        ∑ xs : Fin 4 → Small, (∏ j : Fin 4, wS (xs j)) *
          G (fun j u => (xs j).1 (smallMap n u)) (fun j k u => (xs j).2 k (smallMap n u)) =
        (Fintype.card (Fin d × Fin d → Bool) : ℝ)⁻¹ ^ 4 *
          ∑ sIn : Fin 4 → (Fin d × Fin d → Bool),
          ∑ ωIn : Fin 4 → (Fin K → Fin d × Fin d → Bool),
            (∏ j : Fin 4, clockWeight p K (ωIn j)) * G sIn ωIn := by
      suffices hind : ∀ (r : ℕ) (G : (Fin r → (Fin d × Fin d → Bool)) →
          (Fin r → (Fin K → Fin d × Fin d → Bool)) → ℝ),
          ∑ xs : Fin r → Small, (∏ j : Fin r, wS (xs j)) *
            G (fun j u => (xs j).1 (smallMap n u)) (fun j k u => (xs j).2 k (smallMap n u)) =
          (Fintype.card (Fin d × Fin d → Bool) : ℝ)⁻¹ ^ r *
            ∑ sIn : Fin r → (Fin d × Fin d → Bool),
            ∑ ωIn : Fin r → (Fin K → Fin d × Fin d → Bool),
              (∏ j : Fin r, clockWeight p K (ωIn j)) * G sIn ωIn from hind 4
      intro r
      induction r with
      | zero =>
        intro G
        simp only [pow_zero, one_mul, Finset.univ_eq_empty, Finset.prod_empty, Fintype.sum_unique]
        congr 1 <;> (ext j; exact j.elim0)
      | succ r ihr =>
        intro G
        rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (r + 1) => Small)), Fintype.sum_prod_type]
        have hstep0 : ∀ x0 : Small,
            ∑ xs' : Fin r → Small,
              (∏ j : Fin (r + 1), wS (Fin.cons (α := fun _ => Small) x0 xs' j)) *
                G (fun j u => (Fin.cons (α := fun _ => Small) x0 xs' j).1 (smallMap n u))
                  (fun j k u => (Fin.cons (α := fun _ => Small) x0 xs' j).2 k (smallMap n u)) =
            wS x0 * ((Fintype.card (Fin d × Fin d → Bool) : ℝ)⁻¹ ^ r *
              ∑ sIn' : Fin r → (Fin d × Fin d → Bool),
              ∑ ωIn' : Fin r → (Fin K → Fin d × Fin d → Bool),
                (∏ j : Fin r, clockWeight p K (ωIn' j)) *
                  G (Fin.cons (fun u => x0.1 (smallMap n u)) sIn')
                    (Fin.cons (fun k u => x0.2 k (smallMap n u)) ωIn')) := by
          intro x0
          have h1 : ∀ xs' : Fin r → Small,
              (∏ j : Fin (r + 1), wS (Fin.cons (α := fun _ => Small) x0 xs' j)) *
                G (fun j u => (Fin.cons (α := fun _ => Small) x0 xs' j).1 (smallMap n u))
                  (fun j k u => (Fin.cons (α := fun _ => Small) x0 xs' j).2 k (smallMap n u)) =
              wS x0 * ((∏ j : Fin r, wS (xs' j)) *
                G (Fin.cons (fun u => x0.1 (smallMap n u)) (fun j u => (xs' j).1 (smallMap n u)))
                  (Fin.cons (fun k u => x0.2 k (smallMap n u)) (fun j k u => (xs' j).2 k (smallMap n u)))) := by
            intro xs'
            rw [Fin.prod_univ_succ, Fin.cons_zero]
            simp only [Fin.cons_succ]
            have hc1 : (fun j u => (Fin.cons (α := fun _ => Small) x0 xs' j).1 (smallMap n u)) =
                Fin.cons (fun u => x0.1 (smallMap n u)) (fun j u => (xs' j).1 (smallMap n u)) := by
              ext j u; refine Fin.cases ?_ ?_ j <;> simp
            have hc2 : (fun j k u => (Fin.cons (α := fun _ => Small) x0 xs' j).2 k (smallMap n u)) =
                Fin.cons (fun k u => x0.2 k (smallMap n u)) (fun j k u => (xs' j).2 k (smallMap n u)) := by
              ext j k u; refine Fin.cases ?_ ?_ j <;> simp
            rw [hc1, hc2]; ring
          simp_rw [h1, ← Finset.mul_sum]
          congr 1
          exact ihr (fun sIn' ωIn' =>
            G (Fin.cons (fun u => x0.1 (smallMap n u)) sIn')
              (Fin.cons (fun k u => x0.2 k (smallMap n u)) ωIn'))
        simp_rw [Fin.consEquiv_apply, hstep0]
        have hx0_rew :
            ∑ x0 : Small, wS x0 * ((Fintype.card (Fin d × Fin d → Bool) : ℝ)⁻¹ ^ r *
              ∑ sIn' : Fin r → (Fin d × Fin d → Bool),
              ∑ ωIn' : Fin r → (Fin K → Fin d × Fin d → Bool),
                (∏ j : Fin r, clockWeight p K (ωIn' j)) *
                  G (Fin.cons (fun u => x0.1 (smallMap n u)) sIn')
                    (Fin.cons (fun k u => x0.2 k (smallMap n u)) ωIn')) =
            (Fintype.card (Fin d × Fin d → Bool) : ℝ)⁻¹ *
              ∑ s0 : Fin d × Fin d → Bool, ∑ ω0 : Fin K → Fin d × Fin d → Bool,
                clockWeight p K ω0 * ((Fintype.card (Fin d × Fin d → Bool) : ℝ)⁻¹ ^ r *
                  ∑ sIn' : Fin r → (Fin d × Fin d → Bool),
                  ∑ ωIn' : Fin r → (Fin K → Fin d × Fin d → Bool),
                    (∏ j : Fin r, clockWeight p K (ωIn' j)) *
                      G (Fin.cons s0 sIn') (Fin.cons ω0 ωIn')) := by
          rw [Fintype.sum_prod_type]
          exact torusWeight_restrict_inj (n / 2) p K (smallMap n) (smallMap_injective n)
            (fun s0 ω0 => (Fintype.card (Fin d × Fin d → Bool) : ℝ)⁻¹ ^ r *
              ∑ sIn' : Fin r → (Fin d × Fin d → Bool),
              ∑ ωIn' : Fin r → (Fin K → Fin d × Fin d → Bool),
                (∏ j : Fin r, clockWeight p K (ωIn' j)) *
                  G (Fin.cons s0 sIn') (Fin.cons ω0 ωIn'))
        rw [hx0_rew]
        have hRHS_step :
            (∑ sIn : Fin (r + 1) → (Fin d × Fin d → Bool),
             ∑ ωIn : Fin (r + 1) → (Fin K → Fin d × Fin d → Bool),
               (∏ j : Fin (r + 1), clockWeight p K (ωIn j)) * G sIn ωIn) =
            ∑ s0 : Fin d × Fin d → Bool, ∑ sIn' : Fin r → (Fin d × Fin d → Bool),
            ∑ ω0 : Fin K → Fin d × Fin d → Bool, ∑ ωIn' : Fin r → (Fin K → Fin d × Fin d → Bool),
              (∏ j : Fin (r + 1), clockWeight p K (Fin.cons (α := fun _ => Fin K → Fin d × Fin d → Bool) ω0 ωIn' j)) *
                G (Fin.cons (α := fun _ => Fin d × Fin d → Bool) s0 sIn')
                  (Fin.cons (α := fun _ => Fin K → Fin d × Fin d → Bool) ω0 ωIn') := by
          rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (r + 1) => Fin d × Fin d → Bool)),
              Fintype.sum_prod_type]
          simp_rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (r + 1) => Fin K → Fin d × Fin d → Bool)),
              Fintype.sum_prod_type]
          rfl
        rw [hRHS_step, pow_succ', mul_assoc]
        congr 1
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro s0 _
        rw [Finset.mul_sum]
        have hswap :
            ∑ ω0 : Fin K → Fin d × Fin d → Bool,
              (Fintype.card (Fin d × Fin d → Bool) : ℝ)⁻¹ ^ r *
                (clockWeight p K ω0 *
                  ∑ sIn' : Fin r → (Fin d × Fin d → Bool),
                  ∑ ωIn' : Fin r → (Fin K → Fin d × Fin d → Bool),
                    (∏ j : Fin r, clockWeight p K (ωIn' j)) *
                      G (Fin.cons s0 sIn') (Fin.cons ω0 ωIn')) =
            ∑ sIn' : Fin r → (Fin d × Fin d → Bool),
              (Fintype.card (Fin d × Fin d → Bool) : ℝ)⁻¹ ^ r *
                ∑ ω0 : Fin K → Fin d × Fin d → Bool,
                ∑ ωIn' : Fin r → (Fin K → Fin d × Fin d → Bool),
                  (∏ j : Fin (r + 1), clockWeight p K (Fin.cons (α := fun _ => Fin K → Fin d × Fin d → Bool) ω0 ωIn' j)) *
                    G (Fin.cons s0 sIn') (Fin.cons ω0 ωIn') := by
          have h1 : ∀ ω0 : Fin K → Fin d × Fin d → Bool,
              (Fintype.card (Fin d × Fin d → Bool) : ℝ)⁻¹ ^ r *
                (clockWeight p K ω0 *
                  ∑ sIn' : Fin r → (Fin d × Fin d → Bool),
                  ∑ ωIn' : Fin r → (Fin K → Fin d × Fin d → Bool),
                    (∏ j : Fin r, clockWeight p K (ωIn' j)) *
                      G (Fin.cons s0 sIn') (Fin.cons ω0 ωIn')) =
              ∑ sIn' : Fin r → (Fin d × Fin d → Bool),
                (Fintype.card (Fin d × Fin d → Bool) : ℝ)⁻¹ ^ r *
                  ∑ ωIn' : Fin r → (Fin K → Fin d × Fin d → Bool),
                    (∏ j : Fin (r + 1), clockWeight p K (Fin.cons (α := fun _ => Fin K → Fin d × Fin d → Bool) ω0 ωIn' j)) *
                      G (Fin.cons s0 sIn') (Fin.cons ω0 ωIn') := by
            intro ω0
            rw [Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro sIn' _
            congr 1
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro ωIn' _
            rw [Fin.prod_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ]; ring
          simp_rw [h1]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro sIn' _
          rw [← Finset.mul_sum]
        rw [← hswap]
        apply Finset.sum_congr rfl; intro ω0 _; ring
    have hfour_inst : ∀ sOut ωOut,
        ∑ xs : Fin 4 → Small, (∏ j : Fin 4, wS (xs j)) *
          F (mkS (fun j u => (xs j).1 (smallMap n u)) sOut)
            (mkW (fun j k u => (xs j).2 k (smallMap n u)) ωOut) =
        (Fintype.card (Fin d × Fin d → Bool) : ℝ)⁻¹ ^ 4 *
          ∑ sIn, ∑ ωIn, (∏ j : Fin 4, clockWeight p K (ωIn j)) * F (mkS sIn sOut) (mkW ωIn ωOut) :=
      fun sOut ωOut => hfour (fun sIn ωIn => F (mkS sIn sOut) (mkW ωIn ωOut))
    simp_rw [hfour_inst]
    rw [← hcard_d, ← inv_pow]
    have hpull : ∀ sOut ωOut,
        ((Fintype.card ({v // v ∉ BigSet} → Bool) : ℝ)⁻¹ * clockWeight p K ωOut) *
          ((Fintype.card (Fin d × Fin d → Bool) : ℝ)⁻¹ ^ 4 *
            ∑ sIn, ∑ ωIn, (∏ j : Fin 4, clockWeight p K (ωIn j)) * F (mkS sIn sOut) (mkW ωIn ωOut)) =
        ∑ sIn, ∑ ωIn,
          ((Fintype.card (Fin d × Fin d → Bool) : ℝ)⁻¹ ^ 4 * (∏ j : Fin 4, clockWeight p K (ωIn j))) *
          ((Fintype.card ({v // v ∉ BigSet} → Bool) : ℝ)⁻¹ * clockWeight p K ωOut) *
          F (mkS sIn sOut) (mkW ωIn ωOut) := by
      intro sOut ωOut
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro sIn _
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro ωIn _; ring
    simp_rw [hpull]
    have hswap4 : ∀ (H : ({v // v ∉ BigSet} → Bool) → (Fin K → {v // v ∉ BigSet} → Bool) →
          (Fin 4 → (Fin d × Fin d → Bool)) → (Fin 4 → (Fin K → Fin d × Fin d → Bool)) → ℝ),
        (∑ sOut, ∑ ωOut, ∑ sIn, ∑ ωIn, H sOut ωOut sIn ωIn) =
        ∑ sIn, ∑ ωIn, ∑ sOut, ∑ ωOut, H sOut ωOut sIn ωIn := by
      intro H
      calc
        ∑ sOut, ∑ ωOut, ∑ sIn, ∑ ωIn, H sOut ωOut sIn ωIn
            = ∑ sOut, ∑ sIn, ∑ ωOut, ∑ ωIn, H sOut ωOut sIn ωIn := by
              apply Finset.sum_congr rfl; intro sOut _; exact Finset.sum_comm
        _ = ∑ sIn, ∑ sOut, ∑ ωOut, ∑ ωIn, H sOut ωOut sIn ωIn := Finset.sum_comm
        _ = ∑ sIn, ∑ sOut, ∑ ωIn, ∑ ωOut, H sOut ωOut sIn ωIn := by
              apply Finset.sum_congr rfl; intro sIn _
              apply Finset.sum_congr rfl; intro sOut _; exact Finset.sum_comm
        _ = ∑ sIn, ∑ ωIn, ∑ sOut, ∑ ωOut, H sOut ωOut sIn ωIn := by
              apply Finset.sum_congr rfl; intro sIn _; exact Finset.sum_comm
    exact hswap4 _
  have hRHS : ∑ s : State n, ∑ ω : Fin K → Site n → Bool, torusWeight n p K s ω * F s ω =
      ∑ sIn : Fin 4 → (Fin d × Fin d → Bool),
      ∑ ωIn : Fin 4 → (Fin K → Fin d × Fin d → Bool),
      ∑ sOut : {v // v ∉ BigSet} → Bool,
      ∑ ωOut : Fin K → {v // v ∉ BigSet} → Bool,
        ((Fintype.card ({v // v ∈ BigSet} → Bool) : ℝ)⁻¹ * (∏ j : Fin 4, clockWeight p K (ωIn j))) *
        ((Fintype.card ({v // v ∉ BigSet} → Bool) : ℝ)⁻¹ * clockWeight p K ωOut) *
        F (mkS sIn sOut) (mkW ωIn ωOut) := by
    let eSA : (Fin 4 → (Fin d × Fin d → Bool)) ≃ ({v // v ∈ BigSet} → Bool) :=
      (Equiv.curry _ _ _).symm.trans (Equiv.arrowCongr eQ (Equiv.refl Bool))
    let eWA : (Fin 4 → (Fin K → Fin d × Fin d → Bool)) ≃ (Fin K → {v // v ∈ BigSet} → Bool) :=
      { toFun := fun ωIn k v => ωIn (eQ.symm v).1 k (eQ.symm v).2
        invFun := fun ω₁ j k u => ω₁ k (eQ (j, u))
        left_inv := fun ωIn => by ext j k u; simp
        right_inv := fun ω₁ => by ext k v; simp }
    have hcardS : (Fintype.card (State n) : ℝ) =
        (Fintype.card ({v // v ∈ BigSet} → Bool) : ℝ) * (Fintype.card ({v // v ∉ BigSet} → Bool) : ℝ) := by
      have h := Fintype.card_congr eS; rw [Fintype.card_prod] at h; exact_mod_cast h
    unfold torusWeight
    rw [← Equiv.sum_comp eS.symm, Fintype.sum_prod_type]
    rw [← Equiv.sum_comp eSA]
    simp_rw [← Equiv.sum_comp eW.symm, Fintype.sum_prod_type]
    simp_rw [← Equiv.sum_comp eWA]
    conv_lhs => arg 2; ext sIn; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro sIn _
    apply Finset.sum_congr rfl; intro ωIn _
    apply Finset.sum_congr rfl; intro sOut _
    apply Finset.sum_congr rfl; intro ωOut _
    have hcw_tot : clockWeight p K (eW.symm (eWA ωIn, ωOut)) =
        (∏ j : Fin 4, clockWeight p K (ωIn j)) * clockWeight p K ωOut := by
      rw [clockWeight_split p K BigSet]
      have h1 : (fun t (v : {v // v ∈ BigSet}) => eW.symm (eWA ωIn, ωOut) t v.1) = eWA ωIn := by
        ext t ⟨v, hv⟩; simp [eW, clockSplitEquiv, hv]
      have h2 : (fun t (v : {v // v ∉ BigSet}) => eW.symm (eWA ωIn, ωOut) t v.1) = ωOut := by
        ext t ⟨v, hv⟩; simp [eW, clockSplitEquiv, hv]
      rw [h1, h2]
      congr 1
      unfold clockWeight
      rw [Finset.prod_comm]
      apply Finset.prod_congr rfl; intro k _
      unfold bernWeight
      rw [← Equiv.prod_comp eQ, Fintype.prod_prod_type]
      simp [eWA]
    have hs_eq : eS.symm (eSA sIn, sOut) = mkS sIn sOut := rfl
    have hω_eq : eW.symm (eWA ωIn, ωOut) = mkW ωIn ωOut := rfl
    rw [hcw_tot, hs_eq, hω_eq, hcardS, mul_inv_rev]
    ring
  rw [hLHS, hRHS]

private lemma four_block_marginal_j (n : ℕ) (p : ℝ) (K : ℕ)
    (j : Fin 4)
    (f : (State (n / 2) × (Fin K → Site (n / 2) → Bool)) → ℝ) :
    let Small := State (n / 2) × (Fin K → Site (n / 2) → Bool)
    let Big := State n × (Fin K → Site n → Bool)
    let wS (x : Small) : ℝ := torusWeight (n / 2) p K x.1 x.2
    let wB (y : Big) : ℝ := torusWeight n p K y.1 y.2
    let W (xy : (Fin 4 → Small) × Big) : ℝ := (∏ i : Fin 4, wS (xy.1 i)) * wB xy.2
    ∑ xy : (Fin 4 → Small) × Big, W xy * f (xy.1 j) = ∑ x : Small, wS x * f x := by
  intro Small Big wS wB W
  have hsum_wS : ∑ x : Small, wS x = 1 := by
    rw [Fintype.sum_prod_type]; exact sum_torusWeight_eq_one (n / 2) p K
  have hsum_wB : ∑ y : Big, wB y = 1 := by
    rw [Fintype.sum_prod_type]; exact sum_torusWeight_eq_one n p K
  rw [Fintype.sum_prod_type]
  have hy : ∀ xs : Fin 4 → Small,
      ∑ y : Big, W (xs, y) * f (xs j) = (∏ i : Fin 4, wS (xs i)) * f (xs j) := by
    intro xs; dsimp [W]
    have hr : ∀ y : Big, (∏ i : Fin 4, wS (xs i)) * wB y * f (xs j) =
        ((∏ i : Fin 4, wS (xs i)) * f (xs j)) * wB y := fun y => by ring
    simp_rw [hr, ← Finset.mul_sum, hsum_wB, mul_one]
  simp_rw [hy]
  let eJ : (Fin 4 → Small) ≃ Small × ({i : Fin 4 // i ≠ j} → Small) :=
    Equiv.piEquivPiSubtypeProd (fun i => i = j) (fun _ => Small) |>.trans
      (Equiv.prodCongr (Equiv.funUnique {i : Fin 4 // i = j} Small) (Equiv.refl _))
  rw [← Equiv.sum_comp eJ.symm, Fintype.sum_prod_type]
  have hterm_j : ∀ (x : Small) (rest : {i : Fin 4 // i ≠ j} → Small),
      (∏ i : Fin 4, wS (eJ.symm (x, rest) i)) * f (eJ.symm (x, rest) j) =
      (wS x * f x) * (∏ i : {i : Fin 4 // i ≠ j}, wS (rest i)) := by
    intro x rest
    have hj_eq : eJ.symm (x, rest) j = x := by simp [eJ]
    rw [hj_eq, ← Finset.mul_prod_erase Finset.univ (fun i => wS (eJ.symm (x, rest) i)) (Finset.mem_univ j), hj_eq]
    have hrest : ∏ i ∈ Finset.univ.erase j, wS (eJ.symm (x, rest) i) =
        ∏ i : {i : Fin 4 // i ≠ j}, wS (rest i) := by
      apply Finset.prod_bij (fun i hi => ⟨i, (Finset.mem_erase.mp hi).1⟩)
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ h; exact congrArg Subtype.val h
      · intro ⟨i, hi⟩ _; exact ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩, rfl⟩
      · intro i hi; simp [eJ, (Finset.mem_erase.mp hi).1]
    rw [hrest]; ring
  simp_rw [hterm_j, ← Finset.mul_sum]
  have hsum_rest : ∑ rest : {i : Fin 4 // i ≠ j} → Small,
      ∏ i : {i : Fin 4 // i ≠ j}, wS (rest i) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : {i : Fin 4 // i ≠ j}) (x : Small) => wS x)]
    simp [hsum_wS]
  simp_rw [hsum_rest, mul_one]

private lemma four_block_CF_cs (Y : Bool → Bool → ℝ) {τ : ℝ} (n : ℕ)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (K : ℕ) (t : ℝ) :
    let m : ℝ := (n + 3 : ℝ)
    let b : ℝ := ((n / 2 : ℕ) : ℝ) + 3
    let Sbig (s r : State n) : ℝ := ∑ v : Site n, Y (s v) (r v)
    let Ssmall (s r : State (n / 2)) : ℝ := ∑ v : Site (n / 2), Y (s v) (r v)
    let Small := State (n / 2) × (Fin K → Site (n / 2) → Bool)
    let Big := State n × (Fin K → Site n → Bool)
    let wS (x : Small) : ℝ := torusWeight (n / 2) p K x.1 x.2
    let wB (y : Big) : ℝ := torusWeight n p K y.1 y.2
    let W (xy : (Fin 4 → Small) × Big) : ℝ := (∏ j : Fin 4, wS (xy.1 j)) * wB xy.2
    let sBig (xy : (Fin 4 → Small) × Big) : State n := fun v =>
      if h : ∃ q : Fin 4 × (Fin ((n + 3) / 2) × Fin ((n + 3) / 2)), bigMap n q.1 q.2 = v then
        let q := Classical.choose h
        (xy.1 q.1).1 (smallMap n q.2)
      else xy.2.1 v
    let ωBig (xy : (Fin 4 → Small) × Big) : Fin K → Site n → Bool := fun k v =>
      if h : ∃ q : Fin 4 × (Fin ((n + 3) / 2) × Fin ((n + 3) / 2)), bigMap n q.1 q.2 = v then
        let q := Classical.choose h
        (xy.1 q.1).2 k (smallMap n q.2)
      else xy.2.2 k v
    let Ubig (xy : (Fin 4 → Small) × Big) : ℝ :=
      Sbig (sBig xy) (execFin (torusGraph n) false (sBig xy) (ωBig xy)) / (τ * m)
    let Usmall (j : Fin 4) (xy : (Fin 4 → Small) × Big) : ℝ :=
      Ssmall (xy.1 j).1 (execFin (torusGraph (n / 2)) false (xy.1 j).1 (xy.1 j).2) / (τ * b)
    let Uavg (xy : (Fin 4 → Small) × Big) : ℝ := (1 / 2 : ℝ) * ∑ j : Fin 4, Usmall j xy
    ‖clockCharFun n p K (fun s r => Sbig s r / (τ * m)) t -
     (clockCharFun (n / 2) p K (fun s r => Ssmall s r / (τ * b)) (t / 2)) ^ 4‖ ≤
    |t| * Real.sqrt (∑ xy : (Fin 4 → Small) × Big, W xy * (Ubig xy - Uavg xy) ^ 2) := by
  intro m b Sbig Ssmall Small Big wS wB W sBig ωBig Ubig Usmall Uavg
  have hW_nn : ∀ xy, 0 ≤ W xy := fun xy =>
    mul_nonneg (Finset.prod_nonneg (fun j _ => torusWeight_nonneg _ hp0 hp1 K _ _))
      (torusWeight_nonneg _ hp0 hp1 K _ _)
  have hsum_wS : ∑ x : Small, wS x = 1 := by
    rw [Fintype.sum_prod_type]; exact sum_torusWeight_eq_one (n / 2) p K
  have hsum_wB : ∑ y : Big, wB y = 1 := by
    rw [Fintype.sum_prod_type]; exact sum_torusWeight_eq_one n p K
  have hsum_W : ∑ xy : (Fin 4 → Small) × Big, W xy = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [W, ← Finset.mul_sum, hsum_wB, mul_one]
    rw [← Fintype.prod_sum (fun (_ : Fin 4) (x : Small) => wS x)]
    simp [hsum_wS]
  have hmarg_R : ∀ F : State n → (Fin K → Site n → Bool) → ℝ,
      ∑ xy : (Fin 4 → Small) × Big, W xy * F (sBig xy) (ωBig xy) =
      ∑ s : State n, ∑ ω : Fin K → Site n → Bool, torusWeight n p K s ω * F s ω :=
    four_block_marginal n p K
  have hmarg_C : ∀ F : State n → (Fin K → Site n → Bool) → ℂ,
      ∑ xy : (Fin 4 → Small) × Big, (W xy : ℂ) * F (sBig xy) (ωBig xy) =
      ∑ s : State n, ∑ ω : Fin K → Site n → Bool, (torusWeight n p K s ω : ℂ) * F s ω := by
    intro F
    apply Complex.ext
    · simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact hmarg_R (fun s ω => (F s ω).re)
    · simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      exact hmarg_R (fun s ω => (F s ω).im)
  have hCF_big : clockCharFun n p K (fun s r => Sbig s r / (τ * m)) t =
      ∑ xy : (Fin 4 → Small) × Big, (W xy : ℂ) * Complex.exp (((t * Ubig xy : ℝ) : ℂ) * Complex.I) :=
    (hmarg_C (fun s ω => Complex.exp (((t * (Sbig s (execFin (torusGraph n) false s ω) / (τ * m)) : ℝ) : ℂ) * Complex.I))).symm
  have hCF_small : (clockCharFun (n / 2) p K (fun s r => Ssmall s r / (τ * b)) (t / 2)) ^ 4 =
      ∑ xy : (Fin 4 → Small) × Big, (W xy : ℂ) * Complex.exp (((t * Uavg xy : ℝ) : ℂ) * Complex.I) := by
    rw [Fintype.sum_prod_type]
    have hpull_y : ∀ xs : Fin 4 → Small,
        ∑ y : Big, (W (xs, y) : ℂ) * Complex.exp (((t * Uavg (xs, y) : ℝ) : ℂ) * Complex.I) =
        (∏ j : Fin 4, (wS (xs j) : ℂ) *
          Complex.exp ((((t / 2) * (Ssmall (xs j).1 (execFin (torusGraph (n / 2)) false (xs j).1 (xs j).2) / (τ * b)) : ℝ) : ℂ) * Complex.I)) := by
      intro xs
      have hfactor : ∀ y : Big,
          (W (xs, y) : ℂ) * Complex.exp (((t * Uavg (xs, y) : ℝ) : ℂ) * Complex.I) =
          (wB y : ℂ) * (∏ j : Fin 4, (wS (xs j) : ℂ) *
            Complex.exp ((((t / 2) * (Ssmall (xs j).1 (execFin (torusGraph (n / 2)) false (xs j).1 (xs j).2) / (τ * b)) : ℝ) : ℂ) * Complex.I)) := by
        intro y
        rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
        dsimp [W, Uavg, Usmall]
        have hexp_eq :
            ((t * (1 / 2 * ∑ j : Fin 4, Ssmall (xs j).1 (execFin (torusGraph (n / 2)) false (xs j).1 (xs j).2) / (τ * b)) : ℝ) : ℂ) * Complex.I =
            ∑ j : Fin 4, (((t / 2) * (Ssmall (xs j).1 (execFin (torusGraph (n / 2)) false (xs j).1 (xs j).2) / (τ * b)) : ℝ) : ℂ) * Complex.I := by
          rw [← Finset.sum_mul, ← Complex.ofReal_sum, ← Finset.mul_sum]
          congr 2; ring
        rw [hexp_eq]
        push_cast; ring
      simp_rw [hfactor, ← Finset.sum_mul]
      have hwB_C : ∑ y : Big, (wB y : ℂ) = 1 := by
        rw [← Complex.ofReal_sum, hsum_wB, Complex.ofReal_one]
      rw [hwB_C, one_mul]
    simp_rw [hpull_y]
    rw [← Fintype.prod_sum (fun (_ : Fin 4) (x : Small) => (wS x : ℂ) *
      Complex.exp ((((t / 2) * (Ssmall x.1 (execFin (torusGraph (n / 2)) false x.1 x.2) / (τ * b)) : ℝ) : ℂ) * Complex.I))]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    unfold clockCharFun
    rw [Fintype.sum_prod_type]
  rw [hCF_big, hCF_small, ← Finset.sum_sub_distrib]
  have h1 : ‖∑ xy : (Fin 4 → Small) × Big,
      ((W xy : ℂ) * Complex.exp (((t * Ubig xy : ℝ) : ℂ) * Complex.I) -
       (W xy : ℂ) * Complex.exp (((t * Uavg xy : ℝ) : ℂ) * Complex.I))‖ ≤
      |t| * ∑ xy : (Fin 4 → Small) × Big, W xy * |Ubig xy - Uavg xy| := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro xy _
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hW_nn xy)]
    have hne := norm_exp_I_sub_exp_I_le (t * Ubig xy) (t * Uavg xy)
    rw [← mul_sub, abs_mul] at hne
    calc W xy * ‖_‖ ≤ W xy * (|t| * |Ubig xy - Uavg xy|) := mul_le_mul_of_nonneg_left hne (hW_nn xy)
      _ = |t| * (W xy * |Ubig xy - Uavg xy|) := by ring
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg t))
  have hsq : (∑ xy : (Fin 4 → Small) × Big, W xy * |Ubig xy - Uavg xy|) ^ 2 ≤
      ∑ xy : (Fin 4 → Small) × Big, W xy * (Ubig xy - Uavg xy) ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ((Fin 4 → Small) × Big))
      (fun xy => Real.sqrt (W xy)) (fun xy => Real.sqrt (W xy) * |Ubig xy - Uavg xy|)
    have hl : ∀ xy, Real.sqrt (W xy) * (Real.sqrt (W xy) * |Ubig xy - Uavg xy|) =
        W xy * |Ubig xy - Uavg xy| := fun xy => by
      rw [← mul_assoc, Real.mul_self_sqrt (hW_nn xy)]
    have hr1 : ∀ xy, (Real.sqrt (W xy)) ^ 2 = W xy := fun xy => Real.sq_sqrt (hW_nn xy)
    have hr2 : ∀ xy, (Real.sqrt (W xy) * |Ubig xy - Uavg xy|) ^ 2 = W xy * (Ubig xy - Uavg xy) ^ 2 :=
      fun xy => by rw [mul_pow, Real.sq_sqrt (hW_nn xy), sq_abs]
    simp_rw [hl, hr1, hr2, hsum_W, one_mul] at hcs
    exact hcs
  exact Real.le_sqrt_of_sq_le hsq

private lemma sq_sum_le_card_mul_sum_sq' {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f

private lemma four_block_E1_bound (hloc : LocalApproxSpec)
    (Y : Bool → Bool → ℝ) (hbd : ∀ a b, |Y a b| ≤ 1)
    {τ : ℝ} (hτ : 0 < τ) (n L : ℕ) (hL : 4 * L + 4 ≤ n / 2 + 3)
    {p : ℝ} (hp0 : 0 < p) (hp : p ≤ hloc.p₀) {K : ℕ} (hKT : hloc.T₀ ≤ (K : ℝ) * p) :
    let m : ℝ := (n + 3 : ℝ)
    let Small := State (n / 2) × (Fin K → Site (n / 2) → Bool)
    let Big := State n × (Fin K → Site n → Bool)
    let wS (x : Small) : ℝ := torusWeight (n / 2) p K x.1 x.2
    let wB (y : Big) : ℝ := torusWeight n p K y.1 y.2
    let W (xy : (Fin 4 → Small) × Big) : ℝ := (∏ j : Fin 4, wS (xy.1 j)) * wB xy.2
    let sBig (xy : (Fin 4 → Small) × Big) : State n := fun v =>
      if h : ∃ q : Fin 4 × (Fin ((n + 3) / 2) × Fin ((n + 3) / 2)), bigMap n q.1 q.2 = v then
        let q := Classical.choose h
        (xy.1 q.1).1 (smallMap n q.2)
      else xy.2.1 v
    let ωBig (xy : (Fin 4 → Small) × Big) : Fin K → Site n → Bool := fun k v =>
      if h : ∃ q : Fin 4 × (Fin ((n + 3) / 2) × Fin ((n + 3) / 2)), bigMap n q.1 q.2 = v then
        let q := Classical.choose h
        (xy.1 q.1).2 k (smallMap n q.2)
      else xy.2.2 k v
    let E1 (xy : (Fin 4 → Small) × Big) : ℝ :=
      (∑ j : Fin 4, ∑ u ∈ intSquare n L,
        (Y (sBig xy (bigMap n j u)) (execFin (torusGraph n) false (sBig xy) (ωBig xy) (bigMap n j u)) -
         Y ((xy.1 j).1 (smallMap n u)) (execFin (torusGraph (n / 2)) false (xy.1 j).1 (xy.1 j).2 (smallMap n u)))) /
      (τ * m)
    ∑ xy : (Fin 4 → Small) × Big, W xy * (E1 xy) ^ 2 ≤
      (8 * hloc.C / τ ^ 2) * m ^ 2 * Real.exp (-hloc.c * (L : ℝ)) := by
  intro m Small Big wS wB W sBig ωBig E1
  have hp1 : p ≤ 1 := hp.trans hloc.hp₀_le
  have hm_pos : 0 < m := by positivity
  have hL_d : 2 * L + 1 ≤ (n + 3) / 2 := by omega
  have h4L_n : 4 * L + 4 ≤ n + 3 := by omega
  have hW_nn : ∀ xy, 0 ≤ W xy := fun xy =>
    mul_nonneg (Finset.prod_nonneg (fun j _ => torusWeight_nonneg _ hp0.le hp1 K _ _))
      (torusWeight_nonneg _ hp0.le hp1 K _ _)
  have hsBig_in : ∀ xy j u, sBig xy (bigMap n j u) = (xy.1 j).1 (smallMap n u) := by
    intro xy j u
    dsimp [sBig]
    have hex : ∃ q : Fin 4 × (Fin ((n + 3) / 2) × Fin ((n + 3) / 2)), bigMap n q.1 q.2 = bigMap n j u :=
      ⟨(j, u), rfl⟩
    rw [dif_pos hex]
    have hq : Classical.choose hex = (j, u) := bigMap_injective n (Classical.choose_spec hex)
    rw [hq]
  have hωBig_in : ∀ xy k j u, ωBig xy k (bigMap n j u) = (xy.1 j).2 k (smallMap n u) := by
    intro xy k j u
    dsimp [ωBig]
    have hex : ∃ q : Fin 4 × (Fin ((n + 3) / 2) × Fin ((n + 3) / 2)), bigMap n q.1 q.2 = bigMap n j u :=
      ⟨(j, u), rfl⟩
    rw [dif_pos hex]
    have hq : Classical.choose hex = (j, u) := bigMap_injective n (Classical.choose_spec hex)
    rw [hq]
  have hloc_match : ∀ xy (j : Fin 4) (u : Fin ((n + 3) / 2) × Fin ((n + 3) / 2)),
      u ∈ intSquare n L →
      localFinal n L K (bigMap n j u) (sBig xy) (ωBig xy) =
      localFinal (n / 2) L K (smallMap n u) (xy.1 j).1 (xy.1 j).2 := by
    intro xy j u hu
    unfold localFinal
    congr 1
    · ext w
      rw [embedBox_bigMap_int n L hL_d j u hu w, embedBox_smallMap_int n L hL_d u hu w, hsBig_in]
    · ext k w
      rw [embedBox_bigMap_int n L hL_d j u hu w, embedBox_smallMap_int n L hL_d u hu w, hωBig_in]
  have hE1_pt : ∀ xy,
      (E1 xy) ^ 2 ≤
      (m ^ 2 / (τ * m) ^ 2) * ∑ j : Fin 4, ∑ u ∈ intSquare n L,
        (4 * (if execFin (torusGraph n) false (sBig xy) (ωBig xy) (bigMap n j u) ≠
                 localFinal n L K (bigMap n j u) (sBig xy) (ωBig xy) then (1 : ℝ) else 0) +
         4 * (if execFin (torusGraph (n / 2)) false (xy.1 j).1 (xy.1 j).2 (smallMap n u) ≠
                 localFinal (n / 2) L K (smallMap n u) (xy.1 j).1 (xy.1 j).2 then (1 : ℝ) else 0)) := by
    intro xy
    dsimp [E1]
    rw [div_pow]
    have hcs := sq_sum_le_card_mul_sum_sq' ((Finset.univ : Finset (Fin 4)) ×ˢ intSquare n L)
      (fun q : Fin 4 × (Fin ((n + 3) / 2) × Fin ((n + 3) / 2)) =>
        Y (sBig xy (bigMap n q.1 q.2)) (execFin (torusGraph n) false (sBig xy) (ωBig xy) (bigMap n q.1 q.2)) -
        Y ((xy.1 q.1).1 (smallMap n q.2)) (execFin (torusGraph (n / 2)) false (xy.1 q.1).1 (xy.1 q.1).2 (smallMap n q.2)))
    rw [Finset.sum_product, Finset.sum_product] at hcs
    have hcard_le : (((Finset.univ : Finset (Fin 4)) ×ˢ intSquare n L).card : ℝ) ≤ m ^ 2 := by
      have h1 : ((Finset.univ : Finset (Fin 4)) ×ˢ intSquare n L).card ≤ 4 * ((n + 3) / 2) ^ 2 := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
        have h2 : (intSquare n L).card ≤ ((n + 3) / 2) ^ 2 := by
          calc (intSquare n L).card ≤ (Finset.univ : Finset (Fin ((n + 3) / 2) × Fin ((n + 3) / 2))).card :=
                Finset.card_le_univ _
            _ = ((n + 3) / 2) ^ 2 := by simp [Fintype.card_prod, Fintype.card_fin, sq]
        omega
      have h2 : 4 * ((n + 3) / 2) ^ 2 ≤ (n + 3) ^ 2 := by
        have : 2 * ((n + 3) / 2) ≤ n + 3 := by omega
        nlinarith
      simpa [m] using (Nat.cast_le (α := ℝ)).mpr (h1.trans h2)
    have hterm : ∀ j : Fin 4, ∀ u ∈ intSquare n L,
        (Y (sBig xy (bigMap n j u)) (execFin (torusGraph n) false (sBig xy) (ωBig xy) (bigMap n j u)) -
         Y ((xy.1 j).1 (smallMap n u)) (execFin (torusGraph (n / 2)) false (xy.1 j).1 (xy.1 j).2 (smallMap n u))) ^ 2 ≤
        4 * (if execFin (torusGraph n) false (sBig xy) (ωBig xy) (bigMap n j u) ≠
                localFinal n L K (bigMap n j u) (sBig xy) (ωBig xy) then (1 : ℝ) else 0) +
        4 * (if execFin (torusGraph (n / 2)) false (xy.1 j).1 (xy.1 j).2 (smallMap n u) ≠
                localFinal (n / 2) L K (smallMap n u) (xy.1 j).1 (xy.1 j).2 then (1 : ℝ) else 0) := by
      intro j u hu
      rw [hsBig_in xy j u]
      set a := (xy.1 j).1 (smallMap n u)
      set b₁ := execFin (torusGraph n) false (sBig xy) (ωBig xy) (bigMap n j u)
      set b₂ := execFin (torusGraph (n / 2)) false (xy.1 j).1 (xy.1 j).2 (smallMap n u)
      have hsq4 : (Y a b₁ - Y a b₂) ^ 2 ≤ 4 := by
        have h1 := abs_le.mp (hbd a b₁)
        have h2 := abs_le.mp (hbd a b₂)
        nlinarith
      by_cases h1 : b₁ = localFinal n L K (bigMap n j u) (sBig xy) (ωBig xy)
      · by_cases h2 : b₂ = localFinal (n / 2) L K (smallMap n u) (xy.1 j).1 (xy.1 j).2
        · rw [h1, h2, hloc_match xy j u hu, sub_self, zero_pow (by norm_num)]
          positivity
        · rw [if_neg (not_not.mpr h1), if_pos h2, mul_zero, zero_add, mul_one]
          exact hsq4
      · rw [if_pos h1, mul_one]
        have hnn2 : 0 ≤ 4 * (if b₂ ≠ localFinal (n / 2) L K (smallMap n u) (xy.1 j).1 (xy.1 j).2 then (1 : ℝ) else 0) := by
          positivity
        linarith
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine hcs.trans ?_
    calc
      _ ≤ m ^ 2 * ∑ j : Fin 4, ∑ u ∈ intSquare n L, _ :=
            mul_le_mul_of_nonneg_right hcard_le (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
      _ ≤ m ^ 2 * ∑ j : Fin 4, ∑ u ∈ intSquare n L, _ :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (hterm j))) (by positivity)
  calc
    ∑ xy, W xy * (E1 xy) ^ 2
        ≤ ∑ xy, W xy * ((m ^ 2 / (τ * m) ^ 2) * ∑ j : Fin 4, ∑ u ∈ intSquare n L,
            (4 * (if execFin (torusGraph n) false (sBig xy) (ωBig xy) (bigMap n j u) ≠
                     localFinal n L K (bigMap n j u) (sBig xy) (ωBig xy) then (1 : ℝ) else 0) +
             4 * (if execFin (torusGraph (n / 2)) false (xy.1 j).1 (xy.1 j).2 (smallMap n u) ≠
                     localFinal (n / 2) L K (smallMap n u) (xy.1 j).1 (xy.1 j).2 then (1 : ℝ) else 0))) := by
          apply Finset.sum_le_sum; intro xy _
          exact mul_le_mul_of_nonneg_left (hE1_pt xy) (hW_nn xy)
    _ = (m ^ 2 / (τ * m) ^ 2) * ∑ j : Fin 4, ∑ u ∈ intSquare n L,
          (4 * (∑ xy, W xy * if execFin (torusGraph n) false (sBig xy) (ωBig xy) (bigMap n j u) ≠
                  localFinal n L K (bigMap n j u) (sBig xy) (ωBig xy) then (1 : ℝ) else 0) +
           4 * (∑ xy, W xy * if execFin (torusGraph (n / 2)) false (xy.1 j).1 (xy.1 j).2 (smallMap n u) ≠
                  localFinal (n / 2) L K (smallMap n u) (xy.1 j).1 (xy.1 j).2 then (1 : ℝ) else 0)) := by
          have hswap : ∀ (f : (Fin 4 → Small) × Big → Fin 4 → (Fin ((n + 3) / 2) × Fin ((n + 3) / 2)) → ℝ),
              ∑ xy, W xy * ((m ^ 2 / (τ * m) ^ 2) * ∑ j : Fin 4, ∑ u ∈ intSquare n L, f xy j u) =
              (m ^ 2 / (τ * m) ^ 2) * ∑ j : Fin 4, ∑ u ∈ intSquare n L, ∑ xy, W xy * f xy j u := by
            intro f
            simp_rw [mul_left_comm (W _) (m ^ 2 / (τ * m) ^ 2), ← Finset.mul_sum]
            congr 1
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro j _
            rw [Finset.sum_comm]
          refine (hswap _).trans ?_
          congr 1
          apply Finset.sum_congr rfl; intro j _
          apply Finset.sum_congr rfl; intro u _
          simp_rw [mul_add, Finset.sum_add_distrib, mul_left_comm (W _) 4, ← Finset.mul_sum]
    _ ≤ (m ^ 2 / (τ * m) ^ 2) * ∑ _j : Fin 4, ∑ _u ∈ intSquare n L,
          (4 * (hloc.C * Real.exp (-hloc.c * (L : ℝ))) +
           4 * (hloc.C * Real.exp (-hloc.c * (L : ℝ)))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Finset.sum_le_sum; intro j _
          apply Finset.sum_le_sum; intro u _
          apply add_le_add
          · apply mul_le_mul_of_nonneg_left _ (by norm_num)
            rw [four_block_marginal n p K (fun s ω => if execFin (torusGraph n) false s ω (bigMap n j u) ≠
                localFinal n L K (bigMap n j u) s ω then (1 : ℝ) else 0)]
            exact hloc.approx n L h4L_n (bigMap n j u) hp0 hp K hKT
          · apply mul_le_mul_of_nonneg_left _ (by norm_num)
            rw [four_block_marginal_j n p K j (fun x =>
                if execFin (torusGraph (n / 2)) false x.1 x.2 (smallMap n u) ≠
                  localFinal (n / 2) L K (smallMap n u) x.1 x.2 then (1 : ℝ) else 0)]
            rw [Fintype.sum_prod_type]
            exact hloc.approx (n / 2) L hL (smallMap n u) hp0 hp K hKT
    _ ≤ (8 * hloc.C / τ ^ 2) * m ^ 2 * Real.exp (-hloc.c * (L : ℝ)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hcard_int : ((intSquare n L).card : ℝ) ≤ m ^ 2 / 4 := by
            have h1 : 4 * (intSquare n L).card ≤ 4 * ((n + 3) / 2) ^ 2 := by
              have h2 : (intSquare n L).card ≤ ((n + 3) / 2) ^ 2 := by
                calc (intSquare n L).card ≤ (Finset.univ : Finset (Fin ((n + 3) / 2) × Fin ((n + 3) / 2))).card :=
                      Finset.card_le_univ _
                  _ = ((n + 3) / 2) ^ 2 := by simp [Fintype.card_prod, Fintype.card_fin, sq]
              omega
            have h2 : 4 * ((n + 3) / 2) ^ 2 ≤ (n + 3) ^ 2 := by
              have : 2 * ((n + 3) / 2) ≤ n + 3 := by omega
              nlinarith
            have h3 : (4 : ℝ) * ((intSquare n L).card : ℝ) ≤ m ^ 2 := by
              simpa [m] using (Nat.cast_le (α := ℝ)).mpr (h1.trans h2)
            linarith
          have h1 : m ^ 2 / (τ * m) ^ 2 = 1 / τ ^ 2 := by field_simp [hm_pos.ne', hτ.ne']
          rw [h1]
          have hpos : 0 ≤ hloc.C * Real.exp (-hloc.c * (L : ℝ)) := by have := hloc.hC; positivity
          calc
            (1 / τ ^ 2) * (4 * (((intSquare n L).card : ℝ) *
                (4 * (hloc.C * Real.exp (-hloc.c * (L : ℝ))) + 4 * (hloc.C * Real.exp (-hloc.c * (L : ℝ))))))
                ≤ (1 / τ ^ 2) * (4 * ((m ^ 2 / 4) *
                    (4 * (hloc.C * Real.exp (-hloc.c * (L : ℝ))) + 4 * (hloc.C * Real.exp (-hloc.c * (L : ℝ)))))) := by
                  gcongr
            _ = (8 * hloc.C / τ ^ 2) * m ^ 2 * Real.exp (-hloc.c * (L : ℝ)) := by ring

private lemma four_block_E3_bound
    (Y : Bool → Bool → ℝ) {M_var : ℝ} (hM_pos : 0 < M_var)
    {τ : ℝ} (hτ : 0 < τ) (n L : ℕ)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (K : ℕ)
    (hvar_half : ∀ A : Finset (Site (n / 2)),
      clockExp (n / 2) p K (fun s t => (∑ v ∈ A, Y (s v) (t v)) ^ 2) ≤ M_var * (A.card : ℝ) + 1) :
    let m : ℝ := (n + 3 : ℝ)
    let b : ℝ := ((n / 2 : ℕ) : ℝ) + 3
    let Small := State (n / 2) × (Fin K → Site (n / 2) → Bool)
    let Big := State n × (Fin K → Site n → Bool)
    let wS (x : Small) : ℝ := torusWeight (n / 2) p K x.1 x.2
    let wB (y : Big) : ℝ := torusWeight n p K y.1 y.2
    let W (xy : (Fin 4 → Small) × Big) : ℝ := (∏ j : Fin 4, wS (xy.1 j)) * wB xy.2
    let SmallBdry : Finset (Site (n / 2)) := Finset.univ \ (intSquare n L).image (smallMap n)
    let E3 (xy : (Fin 4 → Small) × Big) : ℝ :=
      -(∑ j : Fin 4, ∑ v ∈ SmallBdry,
        Y ((xy.1 j).1 v) (execFin (torusGraph (n / 2)) false (xy.1 j).1 (xy.1 j).2 v)) / (τ * m)
    ∑ xy : (Fin 4 → Small) × Big, W xy * (E3 xy) ^ 2 ≤
      16 * ((M_var * (4 * b * ((L : ℝ) + 1)) + 1) / (τ * m) ^ 2) := by
  intro m b Small Big wS wB W SmallBdry E3
  have hW_nn : ∀ xy, 0 ≤ W xy := fun xy =>
    mul_nonneg (Finset.prod_nonneg (fun j _ => torusWeight_nonneg _ hp0 hp1 K _ _))
      (torusWeight_nonneg _ hp0 hp1 K _ _)
  have hE3_pt : ∀ xy, (E3 xy) ^ 2 ≤
      (4 / (τ * m) ^ 2) * ∑ j : Fin 4,
        (∑ v ∈ SmallBdry, Y ((xy.1 j).1 v) (execFin (torusGraph (n / 2)) false (xy.1 j).1 (xy.1 j).2 v)) ^ 2 := by
    intro xy
    dsimp [E3]
    rw [div_pow, neg_sq, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hcs := sq_sum_le_card_mul_sum_sq' (Finset.univ : Finset (Fin 4))
      (fun j : Fin 4 => ∑ v ∈ SmallBdry, Y ((xy.1 j).1 v) (execFin (torusGraph (n / 2)) false (xy.1 j).1 (xy.1 j).2 v))
    simpa [Fintype.card_fin] using hcs
  have hcard_sb : (SmallBdry.card : ℝ) ≤ 4 * b * ((L : ℝ) + 1) := by
    let IntSetSmall : Finset (Site (n / 2)) := (intSquare n L).image (smallMap n)
    have hInt : IntSetSmall.card = (intSquare n L).card :=
      Finset.card_image_of_injective _ (smallMap_injective n)
    have hsub := card_compl_intSquare_le n L
    have hd_tot : (intSquare n L).card + (Finset.univ \ intSquare n L).card = ((n + 3) / 2) ^ 2 := by
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (intSquare n L))
      have h2 : (Finset.univ : Finset (Fin ((n + 3) / 2) × Fin ((n + 3) / 2))).card = ((n + 3) / 2) ^ 2 := by
        simp [Fintype.card_prod, Fintype.card_fin, sq]
      omega
    have hSm_tot : SmallBdry.card + IntSetSmall.card = (n / 2 + 3) ^ 2 := by
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ IntSetSmall)
      have h2 : (Finset.univ : Finset (Site (n / 2))).card = (n / 2 + 3) ^ 2 := by
        simp [Site, Fintype.card_prod, Fintype.card_fin, sq]
      exact h1.trans h2
    have hnat : SmallBdry.card ≤ 4 * (n / 2 + 3) * (L + 1) := by
      have hbd_d : (n + 3) / 2 + 1 ≤ n / 2 + 3 := by omega
      have hdiff_d : n / 2 + 3 ≤ (n + 3) / 2 + 2 := by omega
      have hsq_diff : (n / 2 + 3) ^ 2 ≤ ((n + 3) / 2) ^ 2 + 4 * (n / 2 + 3) := by
        calc (n / 2 + 3) ^ 2 ≤ ((n + 3) / 2 + 2) ^ 2 := Nat.pow_le_pow_left hdiff_d 2
          _ = ((n + 3) / 2) ^ 2 + 4 * ((n + 3) / 2) + 4 := by ring
          _ ≤ ((n + 3) / 2) ^ 2 + 4 * (n / 2 + 3) := by omega
      have hmul_L : 4 * ((n + 3) / 2) * L ≤ 4 * (n / 2 + 3) * L :=
        Nat.mul_le_mul_right L (by omega)
      nlinarith
    simpa [b] using (Nat.cast_le (α := ℝ)).mpr hnat
  calc
    ∑ xy, W xy * (E3 xy) ^ 2
        ≤ ∑ xy, W xy * ((4 / (τ * m) ^ 2) * ∑ j : Fin 4,
            (∑ v ∈ SmallBdry, Y ((xy.1 j).1 v) (execFin (torusGraph (n / 2)) false (xy.1 j).1 (xy.1 j).2 v)) ^ 2) := by
          apply Finset.sum_le_sum; intro xy _
          exact mul_le_mul_of_nonneg_left (hE3_pt xy) (hW_nn xy)
    _ = (4 / (τ * m) ^ 2) * ∑ j : Fin 4,
          ∑ xy, W xy * (∑ v ∈ SmallBdry, Y ((xy.1 j).1 v) (execFin (torusGraph (n / 2)) false (xy.1 j).1 (xy.1 j).2 v)) ^ 2 := by
          simp_rw [mul_left_comm (W _) (4 / (τ * m) ^ 2), ← Finset.mul_sum]
          congr 1; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    _ ≤ (4 / (τ * m) ^ 2) * ∑ _j : Fin 4, (M_var * (4 * b * ((L : ℝ) + 1)) + 1) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Finset.sum_le_sum; intro j _
          rw [four_block_marginal_j n p K j (fun x => (∑ v ∈ SmallBdry, Y (x.1 v) (execFin (torusGraph (n / 2)) false x.1 x.2 v)) ^ 2)]
          have hce : ∑ x : Small, wS x * (∑ v ∈ SmallBdry, Y (x.1 v) (execFin (torusGraph (n / 2)) false x.1 x.2 v)) ^ 2 =
              clockExp (n / 2) p K (fun s r => (∑ v ∈ SmallBdry, Y (s v) (r v)) ^ 2) := by
            rw [Fintype.sum_prod_type]
            unfold wS clockExp torusWeight; simp_rw [Finset.mul_sum, mul_assoc]
          rw [hce]
          refine (hvar_half SmallBdry).trans ?_
          nlinarith
    _ = 16 * ((M_var * (4 * b * ((L : ℝ) + 1)) + 1) / (τ * m) ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

/-- **CORE 4-BLOCK `L^2` COUPLING & CHARACTERISTIC FUNCTION BOUND AT FIXED SCALE `n`**.
Given `L` with `4 * L + 4 ≤ n / 2 + 3` and `(p, K)` meeting `hloc`, the coupled characteristic
functions at scale `τ * m` and `τ * b` satisfy an explicit error bound! -/
lemma four_block_clockCharFun_bound (hloc : LocalApproxSpec)
    (Y : Bool → Bool → ℝ) (hbd : ∀ a b, |Y a b| ≤ 1)
    {M_var : ℝ} (hM_pos : 0 < M_var)
    {τ : ℝ} (hτ : 0 < τ) (n L : ℕ) (hL : 4 * L + 4 ≤ n / 2 + 3)
    {p : ℝ} (hp0 : 0 < p) (hp : p ≤ hloc.p₀) {K : ℕ} (hKT : hloc.T₀ ≤ (K : ℝ) * p)
    (hvar_n : ∀ A : Finset (Site n),
      clockExp n p K (fun s t => (∑ v ∈ A, Y (s v) (t v)) ^ 2) ≤ M_var * (A.card : ℝ) + 1)
    (hvar_half : ∀ A : Finset (Site (n / 2)),
      clockExp (n / 2) p K (fun s t => (∑ v ∈ A, Y (s v) (t v)) ^ 2) ≤ M_var * (A.card : ℝ) + 1)
    (t : ℝ) :
    let m : ℝ := (n + 3 : ℝ)
    let b : ℝ := ((n / 2 : ℕ) : ℝ) + 3
    let Sbig (s r : State n) : ℝ := ∑ v : Site n, Y (s v) (r v)
    let Ssmall (s r : State (n / 2)) : ℝ := ∑ v : Site (n / 2), Y (s v) (r v)
    ‖clockCharFun n p K (fun s r => Sbig s r / (τ * m)) t -
     (clockCharFun (n / 2) p K (fun s r => Ssmall s r / (τ * b)) (t / 2)) ^ 4‖ ≤
    |t| * Real.sqrt (
      4 * ((8 * hloc.C / τ ^ 2) * m ^ 2 * Real.exp (-hloc.c * (L : ℝ)) +
           (M_var * (10 * m * ((L : ℝ) + 1)) + 1) / (τ * m) ^ 2 +
           16 * ((M_var * (4 * b * ((L : ℝ) + 1)) + 1) / (τ * m) ^ 2) +
           ((2 * b / m - 1) ^ 2) * (4 * (M_var * b ^ 2 + 1) / (τ * b) ^ 2))) := by
  intro m b Sbig Ssmall
  have hp1 : p ≤ 1 := hp.trans hloc.hp₀_le
  have hm_pos : 0 < m := by positivity
  have hb_pos : 0 < b := by positivity
  have hL_d : 2 * L + 1 ≤ (n + 3) / 2 := by omega
  have h4L_n : 4 * L + 4 ≤ n + 3 := by omega
  let Small := State (n / 2) × (Fin K → Site (n / 2) → Bool)
  let Big := State n × (Fin K → Site n → Bool)
  let wS (x : Small) : ℝ := torusWeight (n / 2) p K x.1 x.2
  let wB (y : Big) : ℝ := torusWeight n p K y.1 y.2
  let W (xy : (Fin 4 → Small) × Big) : ℝ := (∏ j : Fin 4, wS (xy.1 j)) * wB xy.2
  have hW_nn : ∀ xy, 0 ≤ W xy := fun xy =>
    mul_nonneg (Finset.prod_nonneg (fun j _ => torusWeight_nonneg _ hp0.le hp1 K _ _))
      (torusWeight_nonneg _ hp0.le hp1 K _ _)
  let sBig (xy : (Fin 4 → Small) × Big) : State n := fun v =>
    if h : ∃ q : Fin 4 × (Fin ((n + 3) / 2) × Fin ((n + 3) / 2)), bigMap n q.1 q.2 = v then
      let q := Classical.choose h
      (xy.1 q.1).1 (smallMap n q.2)
    else xy.2.1 v
  let ωBig (xy : (Fin 4 → Small) × Big) : Fin K → Site n → Bool := fun k v =>
    if h : ∃ q : Fin 4 × (Fin ((n + 3) / 2) × Fin ((n + 3) / 2)), bigMap n q.1 q.2 = v then
      let q := Classical.choose h
      (xy.1 q.1).2 k (smallMap n q.2)
    else xy.2.2 k v
  have hsBig_in : ∀ xy j u, sBig xy (bigMap n j u) = (xy.1 j).1 (smallMap n u) := by
    intro xy j u
    dsimp [sBig]
    have hex : ∃ q : Fin 4 × (Fin ((n + 3) / 2) × Fin ((n + 3) / 2)), bigMap n q.1 q.2 = bigMap n j u :=
      ⟨(j, u), rfl⟩
    rw [dif_pos hex]
    have hq : Classical.choose hex = (j, u) := bigMap_injective n (Classical.choose_spec hex)
    rw [hq]
  have hωBig_in : ∀ xy k j u, ωBig xy k (bigMap n j u) = (xy.1 j).2 k (smallMap n u) := by
    intro xy k j u
    dsimp [ωBig]
    have hex : ∃ q : Fin 4 × (Fin ((n + 3) / 2) × Fin ((n + 3) / 2)), bigMap n q.1 q.2 = bigMap n j u :=
      ⟨(j, u), rfl⟩
    rw [dif_pos hex]
    have hq : Classical.choose hex = (j, u) := bigMap_injective n (Classical.choose_spec hex)
    rw [hq]
  have hmarg_R : ∀ F : State n → (Fin K → Site n → Bool) → ℝ,
      ∑ xy : (Fin 4 → Small) × Big, W xy * F (sBig xy) (ωBig xy) =
      ∑ s : State n, ∑ ω : Fin K → Site n → Bool, torusWeight n p K s ω * F s ω :=
    four_block_marginal n p K
  let Ubig (xy : (Fin 4 → Small) × Big) : ℝ :=
    Sbig (sBig xy) (execFin (torusGraph n) false (sBig xy) (ωBig xy)) / (τ * m)
  let Usmall (j : Fin 4) (xy : (Fin 4 → Small) × Big) : ℝ :=
    Ssmall (xy.1 j).1 (execFin (torusGraph (n / 2)) false (xy.1 j).1 (xy.1 j).2) / (τ * b)
  let Uavg (xy : (Fin 4 → Small) × Big) : ℝ :=
    (1 / 2 : ℝ) * ∑ j : Fin 4, Usmall j xy
  have hCS : ‖clockCharFun n p K (fun s r => Sbig s r / (τ * m)) t -
      (clockCharFun (n / 2) p K (fun s r => Ssmall s r / (τ * b)) (t / 2)) ^ 4‖ ≤
      |t| * Real.sqrt (∑ xy : (Fin 4 → Small) × Big, W xy * (Ubig xy - Uavg xy) ^ 2) :=
    four_block_CF_cs Y (τ := τ) n hp0.le hp1 K t
  refine hCS.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (abs_nonneg t))
  -- Now bound `∑ xy, W xy * (Ubig xy - Uavg xy)^2` by splitting into 4 terms!
  let IntSetBig : Finset (Site n) :=
    (Finset.univ ×ˢ intSquare n L).image (fun q => bigMap n q.1 q.2)
  let BigBdry : Finset (Site n) := Finset.univ \ IntSetBig
  let IntSetSmall : Finset (Site (n / 2)) := (intSquare n L).image (smallMap n)
  let SmallBdry : Finset (Site (n / 2)) := Finset.univ \ IntSetSmall
  let E1 (xy : (Fin 4 → Small) × Big) : ℝ :=
    (∑ j : Fin 4, ∑ u ∈ intSquare n L,
      (Y (sBig xy (bigMap n j u)) (execFin (torusGraph n) false (sBig xy) (ωBig xy) (bigMap n j u)) -
       Y ((xy.1 j).1 (smallMap n u)) (execFin (torusGraph (n / 2)) false (xy.1 j).1 (xy.1 j).2 (smallMap n u)))) /
    (τ * m)
  let E2 (xy : (Fin 4 → Small) × Big) : ℝ :=
    (∑ v ∈ BigBdry, Y (sBig xy v) (execFin (torusGraph n) false (sBig xy) (ωBig xy) v)) / (τ * m)
  let E3 (xy : (Fin 4 → Small) × Big) : ℝ :=
    -(∑ j : Fin 4, ∑ v ∈ SmallBdry,
      Y ((xy.1 j).1 v) (execFin (torusGraph (n / 2)) false (xy.1 j).1 (xy.1 j).2 v)) / (τ * m)
  let E4 (xy : (Fin 4 → Small) × Big) : ℝ :=
    (2 * b / m - 1) * Uavg xy
  have hdecomp : ∀ xy, Ubig xy - Uavg xy = E1 xy + E2 xy + E3 xy + E4 xy := by
    intro xy
    -- Decompose `Sbig` into `IntSetBig + BigBdry`, and each `Ssmall` into `IntSetSmall + SmallBdry`!
    have hSb : Sbig (sBig xy) (execFin (torusGraph n) false (sBig xy) (ωBig xy)) =
        (∑ j : Fin 4, ∑ u ∈ intSquare n L,
          Y (sBig xy (bigMap n j u)) (execFin (torusGraph n) false (sBig xy) (ωBig xy) (bigMap n j u))) +
        ∑ v ∈ BigBdry, Y (sBig xy v) (execFin (torusGraph n) false (sBig xy) (ωBig xy) v) := by
      dsimp [Sbig, BigBdry]
      rw [← Finset.sum_sdiff (Finset.subset_univ IntSetBig), add_comm]
      congr 1
      rw [Finset.sum_image (fun q₁ _ q₂ _ h => bigMap_injective n h), Finset.sum_product]
    have hSs : ∀ j : Fin 4,
        Ssmall (xy.1 j).1 (execFin (torusGraph (n / 2)) false (xy.1 j).1 (xy.1 j).2) =
        (∑ u ∈ intSquare n L,
          Y ((xy.1 j).1 (smallMap n u)) (execFin (torusGraph (n / 2)) false (xy.1 j).1 (xy.1 j).2 (smallMap n u))) +
        ∑ v ∈ SmallBdry,
          Y ((xy.1 j).1 v) (execFin (torusGraph (n / 2)) false (xy.1 j).1 (xy.1 j).2 v) := by
      intro j
      dsimp [Ssmall, SmallBdry]
      rw [← Finset.sum_sdiff (Finset.subset_univ IntSetSmall), add_comm]
      congr 1
      rw [Finset.sum_image (fun u₁ _ u₂ _ h => smallMap_injective n h)]
    have hUavg_scale : Uavg xy + E4 xy =
        (∑ j : Fin 4, Ssmall (xy.1 j).1 (execFin (torusGraph (n / 2)) false (xy.1 j).1 (xy.1 j).2)) / (τ * m) := by
      dsimp [E4, Uavg, Usmall]
      rw [← Finset.sum_div]
      set X := ∑ j : Fin 4, Ssmall (xy.1 j).1 (execFin (torusGraph (n / 2)) false (xy.1 j).1 (xy.1 j).2)
      have hτm : τ * m ≠ 0 := mul_ne_zero hτ.ne' hm_pos.ne'
      have hτb : τ * b ≠ 0 := mul_ne_zero hτ.ne' hb_pos.ne'
      field_simp [hτm, hτb, hm_pos.ne', hb_pos.ne']
      ring
    have h1 : Ubig xy - (Uavg xy + E4 xy) = E1 xy + E2 xy + E3 xy := by
      rw [hUavg_scale]
      dsimp [Ubig, E1, E2, E3]
      rw [hSb]
      simp_rw [hSs, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      set A := ∑ j : Fin 4, ∑ u ∈ intSquare n L,
        Y (sBig xy (bigMap n j u)) (execFin (torusGraph n) false (sBig xy) (ωBig xy) (bigMap n j u))
      set B := ∑ v ∈ BigBdry, Y (sBig xy v) (execFin (torusGraph n) false (sBig xy) (ωBig xy) v)
      set C := ∑ j : Fin 4, ∑ u ∈ intSquare n L,
        Y ((xy.1 j).1 (smallMap n u)) (execFin (torusGraph (n / 2)) false (xy.1 j).1 (xy.1 j).2 (smallMap n u))
      set D := ∑ j : Fin 4, ∑ v ∈ SmallBdry,
        Y ((xy.1 j).1 v) (execFin (torusGraph (n / 2)) false (xy.1 j).1 (xy.1 j).2 v)
      ring
    linarith
  have hsq4 : ∀ a₁ a₂ a₃ a₄ : ℝ, (a₁ + a₂ + a₃ + a₄) ^ 2 ≤ 4 * (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + a₄ ^ 2) := by
    intro a₁ a₂ a₃ a₄
    nlinarith [sq_nonneg (a₁ - a₂), sq_nonneg (a₁ - a₃), sq_nonneg (a₁ - a₄),
      sq_nonneg (a₂ - a₃), sq_nonneg (a₂ - a₄), sq_nonneg (a₃ - a₄)]
  have hsplit_E :
      ∑ xy : (Fin 4 → Small) × Big, W xy * (Ubig xy - Uavg xy) ^ 2 ≤
      4 * ((∑ xy, W xy * (E1 xy) ^ 2) + (∑ xy, W xy * (E2 xy) ^ 2) +
           (∑ xy, W xy * (E3 xy) ^ 2) + (∑ xy, W xy * (E4 xy) ^ 2)) := by
    calc
      ∑ xy, W xy * (Ubig xy - Uavg xy) ^ 2
          ≤ ∑ xy, W xy * (4 * ((E1 xy) ^ 2 + (E2 xy) ^ 2 + (E3 xy) ^ 2 + (E4 xy) ^ 2)) := by
            apply Finset.sum_le_sum; intro xy _
            rw [hdecomp xy]; exact mul_le_mul_of_nonneg_left (hsq4 _ _ _ _) (hW_nn xy)
      _ = 4 * ((∑ xy, W xy * (E1 xy) ^ 2) + (∑ xy, W xy * (E2 xy) ^ 2) +
               (∑ xy, W xy * (E3 xy) ^ 2) + (∑ xy, W xy * (E4 xy) ^ 2)) := by
            have hterm : ∀ xy,
                W xy * (4 * ((E1 xy) ^ 2 + (E2 xy) ^ 2 + (E3 xy) ^ 2 + (E4 xy) ^ 2)) =
                4 * (W xy * (E1 xy) ^ 2) + 4 * (W xy * (E2 xy) ^ 2) +
                4 * (W xy * (E3 xy) ^ 2) + 4 * (W xy * (E4 xy) ^ 2) := fun xy => by ring
            simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  refine hsplit_E.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_) (by norm_num))
  · exact four_block_E1_bound hloc Y hbd hτ n L hL hp0 hp hKT
  · -- Term 2: Big boundary `E[E2^2] ≤ (M_var * 10 * m * (L + 1) + 1) / (τ * m)^2`!
    have hE2 : ∑ xy, W xy * (E2 xy) ^ 2 =
        clockExp n p K (fun s r => (∑ v ∈ BigBdry, Y (s v) (r v)) ^ 2) / (τ * m) ^ 2 := by
      have hrew : ∀ xy, W xy * (E2 xy) ^ 2 =
          (W xy * (∑ v ∈ BigBdry, Y (sBig xy v) (execFin (torusGraph n) false (sBig xy) (ωBig xy) v)) ^ 2) / (τ * m) ^ 2 := by
        intro xy; dsimp [E2]; rw [div_pow, mul_div_assoc]
      simp_rw [hrew, ← Finset.sum_div]
      rw [hmarg_R (fun s ω => (∑ v ∈ BigBdry, Y (s v) (execFin (torusGraph n) false s ω v)) ^ 2)]
      congr 1
      unfold clockExp torusWeight; simp_rw [Finset.mul_sum, mul_assoc]
    rw [hE2]
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine (hvar_n BigBdry).trans ?_
    have hcard_bdry : (BigBdry.card : ℝ) ≤ 10 * m * ((L : ℝ) + 1) := by
      have hInt : IntSetBig.card = 4 * (intSquare n L).card := by
        dsimp [IntSetBig]
        rw [Finset.card_image_of_injective _ (bigMap_injective n), Finset.card_product,
            Finset.card_univ, Fintype.card_fin]
      have hsub := card_compl_intSquare_le n L
      have hd_tot : (intSquare n L).card + (Finset.univ \ intSquare n L).card = ((n + 3) / 2) ^ 2 := by
        have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (intSquare n L))
        have h2 : (Finset.univ : Finset (Fin ((n + 3) / 2) × Fin ((n + 3) / 2))).card = ((n + 3) / 2) ^ 2 := by
          simp [Fintype.card_prod, Fintype.card_fin, sq]
        omega
      have hBig_tot : BigBdry.card + IntSetBig.card = (n + 3) ^ 2 := by
        have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ IntSetBig)
        have h2 : (Finset.univ : Finset (Site n)).card = (n + 3) ^ 2 := by
          simp [Site, Fintype.card_prod, Fintype.card_fin, sq]
        dsimp [BigBdry]; omega
      have hnat : BigBdry.card ≤ 10 * (n + 3) * (L + 1) := by
        have hrem : (n + 3) ^ 2 ≤ 4 * ((n + 3) / 2) ^ 2 + 2 * (n + 3) := by
          have : n + 3 ≤ 2 * ((n + 3) / 2) + 1 := by omega
          nlinarith
        have h2d : 2 * ((n + 3) / 2) ≤ n + 3 := by omega
        nlinarith
      simpa [m] using (Nat.cast_le (α := ℝ)).mpr hnat
    nlinarith
  · exact four_block_E3_bound Y hM_pos hτ n L hp0.le hp1 K hvar_half
  · -- Term 4: Scale term `E[E4^2] ≤ (2*b/m - 1)^2 * (4 * (M_var * b^2 + 1) / (τ * b)^2)`!
    have hE4_pt : ∀ xy, (E4 xy) ^ 2 ≤
        (2 * b / m - 1) ^ 2 * ∑ j : Fin 4, (Usmall j xy) ^ 2 := by
      intro xy
      dsimp [E4, Uavg]
      rw [mul_pow, mul_pow]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      have hcs := sq_sum_le_card_mul_sum_sq' (Finset.univ : Finset (Fin 4)) (fun j => Usmall j xy)
      simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] at hcs
      nlinarith
    calc
      ∑ xy, W xy * (E4 xy) ^ 2
          ≤ ∑ xy, W xy * ((2 * b / m - 1) ^ 2 * ∑ j : Fin 4, (Usmall j xy) ^ 2) := by
            apply Finset.sum_le_sum; intro xy _
            exact mul_le_mul_of_nonneg_left (hE4_pt xy) (hW_nn xy)
      _ = (2 * b / m - 1) ^ 2 * ∑ j : Fin 4, ∑ xy, W xy * (Usmall j xy) ^ 2 := by
            simp_rw [mul_left_comm (W _) ((2 * b / m - 1) ^ 2), ← Finset.mul_sum]
            congr 1; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      _ ≤ (2 * b / m - 1) ^ 2 * ∑ _j : Fin 4, ((M_var * b ^ 2 + 1) / (τ * b) ^ 2) := by
            apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
            apply Finset.sum_le_sum; intro j _
            rw [four_block_marginal_j n p K j (fun x => (Ssmall x.1 (execFin (torusGraph (n / 2)) false x.1 x.2) / (τ * b)) ^ 2)]
            have hce : ∑ x : Small, wS x * (Ssmall x.1 (execFin (torusGraph (n / 2)) false x.1 x.2) / (τ * b)) ^ 2 =
                clockExp (n / 2) p K (fun s r => (∑ v : Site (n / 2), Y (s v) (r v)) ^ 2) / (τ * b) ^ 2 := by
              rw [Fintype.sum_prod_type]
              unfold wS clockExp torusWeight Ssmall
              have h1 : ∀ s ω, ((Fintype.card (State (n / 2)) : ℝ)⁻¹ * clockWeight p K ω) *
                  ((∑ v : Site (n / 2), Y (s v) (execFin (torusGraph (n / 2)) false s ω v)) / (τ * b)) ^ 2 =
                  ((Fintype.card (State (n / 2)) : ℝ)⁻¹ * (clockWeight p K ω *
                    (∑ v : Site (n / 2), Y (s v) (execFin (torusGraph (n / 2)) false s ω v)) ^ 2)) / (τ * b) ^ 2 :=
                fun s ω => by ring
              simp_rw [h1, ← Finset.sum_div, ← Finset.mul_sum]
            rw [hce]
            apply div_le_div_of_nonneg_right _ (by positivity)
            have hcard_b : ((Finset.univ : Finset (Site (n / 2))).card : ℝ) = b ^ 2 := by
              simp [Site, b, Fintype.card_prod, Fintype.card_fin, sq]
            have hv := hvar_half Finset.univ
            rwa [hcard_b] at hv
      _ = (2 * b / m - 1) ^ 2 * (4 * (M_var * b ^ 2 + 1) / (τ * b) ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

/-- **4-BLOCK CHARACTERISTIC FUNCTION SUBDIVISION** for ANY bounded antisymmetric single-site
observable `Y` with linear variance lower bound! -/
theorem four_block_charFun_tendsto (hloc : LocalApproxSpec)
    (Y : Bool → Bool → ℝ) (hbd : ∀ a b, |Y a b| ≤ 1) (hanti : ∀ a b, Y (!a) (!b) = -Y a b)
    {c_lb : ℝ} (hc_lb : 0 < c_lb)
    (hlb : ∀ n : ℕ, 3 ≤ n →
      c_lb * ((n + 3 : ℝ) ^ 2) ≤ torusExp n (fun s t => (∑ v : Site n, Y (s v) (t v)) ^ 2)) :
    let S (n : ℕ) (s r : State n) : ℝ := ∑ v : Site n, Y (s v) (r v)
    let σ (n : ℕ) : ℝ := Real.sqrt (torusExp n (fun s r => (S n s r) ^ 2))
    ∃ τ : ℝ, 0 < τ ∧
      Tendsto (fun n => σ n / (n + 3 : ℝ)) atTop (𝓝 τ) ∧
      ∀ t : ℝ, Tendsto (fun n =>
        torusCharFun n (fun s r => S n s r / σ n) t -
        (torusCharFun (n / 2) (fun s r => S (n / 2) s r / σ (n / 2)) (t / 2)) ^ 4)
        atTop (𝓝 0) := by
  intro S σ
  obtain ⟨M_var, hM_pos, hvar⟩ := subset_var_bound hloc Y hbd hanti
  obtain ⟨τ, hτ, hvar_lim⟩ := var_limit_exists hloc Y hbd hanti hc_lb hlb
  have hσ_lim : Tendsto (fun n => σ n / (n + 3 : ℝ)) atTop (𝓝 τ) := by
    have h1 := (Real.continuous_sqrt.tendsto (τ ^ 2)).comp hvar_lim
    rw [Real.sqrt_sq hτ.le] at h1
    refine h1.congr (fun n => ?_)
    dsimp [σ, S]
    rw [Real.sqrt_div (by
      unfold torusExp
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
          mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))))),
      Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (n + 3 : ℝ))]
  refine ⟨τ, hτ, hσ_lim, fun t => ?_⟩
  -- Step 1: Show `torusCharFun n (S / (τ*m)) t - (torusCharFun (n/2) (S / (τ*b)) (t/2))^4 → 0`
  have hfixed_scale : Tendsto (fun n =>
      torusCharFun n (fun s r => S n s r / (τ * (n + 3 : ℝ))) t -
      (torusCharFun (n / 2) (fun s r => S (n / 2) s r / (τ * (((n / 2 : ℕ) : ℝ) + 3))) (t / 2)) ^ 4)
      atTop (𝓝 0) := by
    -- Pick `L(n) = Nat.ceil ((4 / hloc.c) * Real.log (n + 3 : ℝ))`
    let Ln : ℕ → ℕ := fun n => Nat.ceil ((4 / hloc.c) * Real.log (n + 3 : ℝ))
    have hLn_log : Tendsto (fun n : ℕ => ((Ln n : ℝ) + 1) / (n + 3 : ℝ)) atTop (𝓝 0) := by
      have hlog : Tendsto (fun n : ℕ => Real.log (n + 3 : ℝ) / (n + 3 : ℝ)) atTop (𝓝 0) := by
        have h0 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
          simpa [pow_one, one_mul, add_zero] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
        have hcomp : Tendsto (fun n : ℕ => (n + 3 : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        exact h0.comp hcomp
      have hinv : Tendsto (fun n : ℕ => (2 : ℝ) / (n + 3 : ℝ)) atTop (𝓝 0) := by
        have hcomp : Tendsto (fun n : ℕ => (n + 3 : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        simpa using tendsto_const_nhds.div_atTop hcomp
      refine squeeze_zero (fun n => by positivity) (fun n => ?_)
        (by simpa using (hlog.const_mul (4 / hloc.c)).add hinv)
      have hle : (Ln n : ℝ) ≤ (4 / hloc.c) * Real.log (n + 3 : ℝ) + 1 := by
        have hnn : 0 ≤ (4 / hloc.c) * Real.log (n + 3 : ℝ) := by
          have : (1 : ℝ) ≤ (n + 3 : ℝ) := by linarith
          exact mul_nonneg (by have := hloc.hc; positivity) (Real.log_nonneg this)
        exact (Nat.ceil_lt_add_one hnn).le
      have hdiv : ((Ln n : ℝ) + 1) / (n + 3 : ℝ) ≤
          ((4 / hloc.c) * Real.log (n + 3 : ℝ) + 2) / (n + 3 : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      refine hdiv.trans_eq ?_; ring
    have h4L_ev : ∀ᶠ n in atTop, 4 * Ln n + 4 ≤ n / 2 + 3 := by
      have hlt := hLn_log.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 16 by norm_num))
      filter_upwards [hlt, eventually_ge_atTop 100] with n hn h100
      have hm : (0 : ℝ) < (n + 3 : ℝ) := by positivity
      have h1 : ((Ln n : ℝ) + 1) < (n + 3 : ℝ) / 16 := by
        have := (div_lt_iff₀ hm).mp hn; linarith
      have h2 : (4 * Ln n + 4 : ℝ) < (n + 3 : ℝ) / 4 := by linarith
      have h3 : (4 * Ln n + 4 : ℕ) < n / 2 + 3 := by
        have hcast : ((4 * Ln n + 4 : ℕ) : ℝ) < ((n / 2 + 3 : ℕ) : ℝ) := by
          have hn2 : (n + 3 : ℝ) / 4 ≤ ((n / 2 + 3 : ℕ) : ℝ) := by
            have : n + 3 ≤ 4 * (n / 2 + 3) := by omega
            have hr : (n + 3 : ℝ) ≤ 4 * ((n / 2 + 3 : ℕ) : ℝ) := by exact_mod_cast this
            linarith
          have h4c : ((4 * Ln n + 4 : ℕ) : ℝ) = 4 * (Ln n : ℝ) + 4 := by push_cast; ring
          linarith
        exact_mod_cast hcast
      omega
    -- Bound on `torusCharFun` error for all large `n`:
    have hrad_lim : Tendsto (fun n : ℕ =>
        let m : ℝ := (n + 3 : ℝ)
        let b : ℝ := ((n / 2 : ℕ) : ℝ) + 3
        |t| * Real.sqrt (
          4 * ((8 * hloc.C / τ ^ 2) * m ^ 2 * Real.exp (-hloc.c * (Ln n : ℝ)) +
               (M_var * (10 * m * ((Ln n : ℝ) + 1)) + 1) / (τ * m) ^ 2 +
               16 * ((M_var * (4 * b * ((Ln n : ℝ) + 1)) + 1) / (τ * m) ^ 2) +
               ((2 * b / m - 1) ^ 2) * (4 * (M_var * b ^ 2 + 1) / (τ * b) ^ 2)))) atTop (𝓝 0) := by
      have hm_atTop : Tendsto (fun n : ℕ => (n + 3 : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have hinv_m : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 3 : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hm_atTop
      have hinv_m2 : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 3 : ℝ) ^ 2) atTop (𝓝 0) := by
        simpa [one_div, sq] using hinv_m.mul hinv_m
      -- Term A: `m^2 * exp(-c * Ln n) ≤ 1 / m^2 → 0`
      have hA : Tendsto (fun n : ℕ => (8 * hloc.C / τ ^ 2) * (n + 3 : ℝ) ^ 2 * Real.exp (-hloc.c * (Ln n : ℝ)))
          atTop (𝓝 0) := by
        refine squeeze_zero (fun n => by have := hloc.hC; positivity) (fun n => ?_)
          (by simpa [one_div] using hinv_m2.const_mul (8 * hloc.C / τ ^ 2))
        have hLn_ge : (4 / hloc.c) * Real.log (n + 3 : ℝ) ≤ (Ln n : ℝ) := Nat.le_ceil _
        have hexp : Real.exp (-hloc.c * (Ln n : ℝ)) ≤ ((n + 3 : ℝ) ^ 4)⁻¹ := by
          have hm : (0 : ℝ) < (n + 3 : ℝ) := by positivity
          calc Real.exp (-hloc.c * (Ln n : ℝ))
              ≤ Real.exp (-((4 : ℕ) * Real.log (n + 3 : ℝ))) := by
                apply Real.exp_le_exp.mpr
                have := hloc.hc
                have hmul := mul_le_mul_of_nonneg_left hLn_ge this.le
                have heq : hloc.c * (4 / hloc.c * Real.log (n + 3 : ℝ)) = 4 * Real.log (n + 3 : ℝ) := by
                  field_simp [this.ne']
                push_cast; linarith
            _ = ((Real.exp (Real.log (n + 3 : ℝ))) ^ 4)⁻¹ := by
                rw [Real.exp_neg, Real.exp_nat_mul]
            _ = ((n + 3 : ℝ) ^ 4)⁻¹ := by rw [Real.exp_log hm]
        have hm : (0 : ℝ) < (n + 3 : ℝ) := by positivity
        have hmul := mul_le_mul_of_nonneg_left hexp (by have := hloc.hC; positivity : 0 ≤ (8 * hloc.C / τ ^ 2) * (n + 3 : ℝ) ^ 2)
        refine hmul.trans_eq ?_
        field_simp [hm.ne']
      -- Term B: `(M_var * 10 * m * (Ln + 1) + 1) / (τ * m)^2 → 0`
      have hB : Tendsto (fun n : ℕ =>
          (M_var * (10 * (n + 3 : ℝ) * ((Ln n : ℝ) + 1)) + 1) / (τ * (n + 3 : ℝ)) ^ 2) atTop (𝓝 0) := by
        have hrew : ∀ n : ℕ,
            (M_var * (10 * (n + 3 : ℝ) * ((Ln n : ℝ) + 1)) + 1) / (τ * (n + 3 : ℝ)) ^ 2 =
            (10 * M_var / τ ^ 2) * (((Ln n : ℝ) + 1) / (n + 3 : ℝ)) +
            (1 / τ ^ 2) * (1 / (n + 3 : ℝ) ^ 2) := fun n => by
          have hm : (n + 3 : ℝ) ≠ 0 := by positivity
          field_simp [hm, hτ.ne']
        simp_rw [hrew]
        simpa only [add_zero, mul_zero] using (hLn_log.const_mul (10 * M_var / τ ^ 2)).add (hinv_m2.const_mul (1 / τ ^ 2))
      -- Term C: `16 * ((M_var * 4 * b * (Ln + 1) + 1) / (τ * m)^2) → 0` (use `b ≤ m`)
      have hC : Tendsto (fun n : ℕ =>
          16 * ((M_var * (4 * (((n / 2 : ℕ) : ℝ) + 3) * ((Ln n : ℝ) + 1)) + 1) / (τ * (n + 3 : ℝ)) ^ 2)) atTop (𝓝 0) := by
        have hupper : Tendsto (fun n : ℕ =>
            (64 * M_var / τ ^ 2) * (((Ln n : ℝ) + 1) / (n + 3 : ℝ)) +
            (16 / τ ^ 2) * (1 / (n + 3 : ℝ) ^ 2)) atTop (𝓝 0) := by
          simpa only [add_zero, mul_zero] using (hLn_log.const_mul (64 * M_var / τ ^ 2)).add (hinv_m2.const_mul (16 / τ ^ 2))
        refine squeeze_zero (fun n => by positivity) (fun n => ?_) hupper
        have hbm : (((n / 2 : ℕ) : ℝ) + 3) ≤ (n + 3 : ℝ) := by
          have : n / 2 + 3 ≤ n + 3 := by omega
          exact_mod_cast this
        have h1 : 16 * ((M_var * (4 * (((n / 2 : ℕ) : ℝ) + 3) * ((Ln n : ℝ) + 1)) + 1) / (τ * (n + 3 : ℝ)) ^ 2) ≤
            16 * ((M_var * (4 * (n + 3 : ℝ) * ((Ln n : ℝ) + 1)) + 1) / (τ * (n + 3 : ℝ)) ^ 2) := by
          gcongr
        refine h1.trans_eq ?_
        have hm : (n + 3 : ℝ) ≠ 0 := by positivity
        field_simp [hm, hτ.ne']; ring
      -- Term D: `(2*b/m - 1)^2 * (4 * (M_var * b^2 + 1) / (τ * b)^2) → 0` (`|2b - m| ≤ 4`)
      have hD : Tendsto (fun n : ℕ =>
          ((2 * (((n / 2 : ℕ) : ℝ) + 3) / (n + 3 : ℝ) - 1) ^ 2) *
            (4 * (M_var * (((n / 2 : ℕ) : ℝ) + 3) ^ 2 + 1) / (τ * (((n / 2 : ℕ) : ℝ) + 3)) ^ 2)) atTop (𝓝 0) := by
        refine squeeze_zero (fun n => by positivity) (fun n => ?_)
          (by simpa [one_div] using hinv_m2.const_mul (16 * (4 * (M_var + 1) / τ ^ 2)))
        have hbm : |2 * (((n / 2 : ℕ) : ℝ) + 3) - (n + 3 : ℝ)| ≤ 4 := by
          have h1 : 2 * (n / 2 + 3) ≤ n + 6 := by omega
          have h2 : n + 5 ≤ 2 * (n / 2 + 3) := by omega
          have hr1 : 2 * (((n / 2 : ℕ) : ℝ) + 3) ≤ (n + 3 : ℝ) + 3 := by
            have : ((2 * (n / 2 + 3) : ℕ) : ℝ) ≤ ((n + 6 : ℕ) : ℝ) := by exact_mod_cast h1
            push_cast at this; linarith
          have hr2 : (n + 3 : ℝ) + 2 ≤ 2 * (((n / 2 : ℕ) : ℝ) + 3) := by
            have : ((n + 5 : ℕ) : ℝ) ≤ ((2 * (n / 2 + 3) : ℕ) : ℝ) := by exact_mod_cast h2
            push_cast at this; linarith
          rw [abs_le]; constructor <;> linarith
        have hsq1 : (2 * (((n / 2 : ℕ) : ℝ) + 3) / (n + 3 : ℝ) - 1) ^ 2 ≤ 16 * ((n + 3 : ℝ) ^ 2)⁻¹ := by
          have hm : (n + 3 : ℝ) ≠ 0 := by positivity
          have heq : 2 * (((n / 2 : ℕ) : ℝ) + 3) / (n + 3 : ℝ) - 1 =
              (2 * (((n / 2 : ℕ) : ℝ) + 3) - (n + 3 : ℝ)) / (n + 3 : ℝ) := by field_simp [hm]
          rw [heq, div_pow]
          have hs : (2 * (((n / 2 : ℕ) : ℝ) + 3) - (n + 3 : ℝ)) ^ 2 ≤ 16 := by
            nlinarith [abs_le.mp hbm]
          have hdiv := div_le_div_of_nonneg_right hs (by positivity : (0 : ℝ) ≤ (n + 3 : ℝ) ^ 2)
          simpa [div_eq_mul_inv] using hdiv
        have hfac2 : 4 * (M_var * (((n / 2 : ℕ) : ℝ) + 3) ^ 2 + 1) / (τ * (((n / 2 : ℕ) : ℝ) + 3)) ^ 2 ≤
            4 * (M_var + 1) / τ ^ 2 := by
          have hb : (1 : ℝ) ≤ (((n / 2 : ℕ) : ℝ) + 3) := by linarith [Nat.cast_nonneg (α := ℝ) (n / 2)]
          have hb2 : (1 : ℝ) ≤ (((n / 2 : ℕ) : ℝ) + 3) ^ 2 := by nlinarith
          have hb_pos : (0 : ℝ) < (((n / 2 : ℕ) : ℝ) + 3) := by positivity
          calc
            4 * (M_var * (((n / 2 : ℕ) : ℝ) + 3) ^ 2 + 1) / (τ * (((n / 2 : ℕ) : ℝ) + 3)) ^ 2
                ≤ 4 * (M_var * (((n / 2 : ℕ) : ℝ) + 3) ^ 2 + (((n / 2 : ℕ) : ℝ) + 3) ^ 2) / (τ * (((n / 2 : ℕ) : ℝ) + 3)) ^ 2 := by
                  gcongr
            _ = 4 * (M_var + 1) / τ ^ 2 := by field_simp [hb_pos.ne', hτ.ne']
        calc
          _ ≤ (16 * ((n + 3 : ℝ) ^ 2)⁻¹) * (4 * (M_var + 1) / τ ^ 2) :=
                mul_le_mul hsq1 hfac2 (by positivity) (by positivity)
          _ = 16 * (4 * (M_var + 1) / τ ^ 2) * ((n + 3 : ℝ) ^ 2)⁻¹ := by ring
      have hsum4 := ((hA.add hB).add hC).add hD
      have h4 := (hsum4.const_mul 4)
      simp only [add_zero, mul_zero] at h4
      have hsq := (Real.continuous_sqrt.tendsto 0).comp h4
      rw [Real.sqrt_zero] at hsq
      simpa using hsq.const_mul |t|
    -- Combine `four_block_clockCharFun_bound` + `bridge_tv` (`δ → 0`)!
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [h4L_ev, hrad_lim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 2))] with n h4L hrad
    rw [dist_zero_right]
    -- Show the norm is `≤ |t| * √(...) + δ` for `δ = ε / 2`!
    -- Choose `(p, L_blk, K)` so bridge TV error on BOTH `n` and `n/2` is `≤ ε / 10` AND `clockExp (sum^2) ≤ M_var * |A| + 1`!
    -- Specifically, pick `δ' = min (ε / 10) (1 / ((n + 3)^4 + 1))`!
    let δ' : ℝ := min (ε / 10) (1 / (((n + 3 : ℝ) ^ 4) + 1))
    have hδ' : 0 < δ' := lt_min (by positivity) (by positivity)
    obtain ⟨p, L_blk, K, hp0, hp, hp1, hKT, hK, htv, _⟩ :=
      exists_bridge_params n hloc.hp₀ hloc.hT₀ hδ'
    have hK_half : (n / 2 + 3) ^ 2 * L_blk ≤ K :=
      le_trans (Nat.mul_le_mul_right L_blk (Nat.pow_le_pow_left (by omega) 2)) hK
    have htv_half : 2 * (K : ℝ) * (((n / 2 + 3) ^ 2 : ℕ) : ℝ) ^ 2 * p ^ 2 +
        2 * (((n / 2 + 3) ^ 2 : ℕ) : ℝ) * (1 - p) ^ L_blk ≤ δ' := by
      refine le_trans ?_ htv
      have hle : (((n / 2 + 3) ^ 2 : ℕ) : ℝ) ≤ (((n + 3) ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast Nat.pow_le_pow_left (by omega) 2
      have h1p : 0 ≤ (1 - p) ^ L_blk := pow_nonneg (by linarith) _
      gcongr
    -- Verify `hvar_big` for `n` and `n/2` at this `(p, K)`!
    have hvar_n : ∀ (k : ℕ), k ≤ n → ∀ (A : Finset (Site k)),
        clockExp k p K (fun s r => (∑ v ∈ A, Y (s v) (r v)) ^ 2) ≤ M_var * (A.card : ℝ) + 1 := by
      intro k hk A
      have hKk : (k + 3) ^ 2 * L_blk ≤ K :=
        le_trans (Nat.mul_le_mul_right L_blk (Nat.pow_le_pow_left (by omega) 2)) hK
      have htv_k : 2 * (K : ℝ) * (((k + 3) ^ 2 : ℕ) : ℝ) ^ 2 * p ^ 2 +
          2 * (((k + 3) ^ 2 : ℕ) : ℝ) * (1 - p) ^ L_blk ≤ δ' := by
        refine le_trans ?_ htv
        have hle : (((k + 3) ^ 2 : ℕ) : ℝ) ≤ (((n + 3) ^ 2 : ℕ) : ℝ) := by
          exact_mod_cast Nat.pow_le_pow_left (by omega) 2
        have h1p : 0 ≤ (1 - p) ^ L_blk := pow_nonneg (by linarith) _
        gcongr
      have hbd_sq : ∀ s r : State k, |(∑ v ∈ A, Y (s v) (r v)) ^ 2| ≤ ((n + 3 : ℝ) ^ 4) := by
        intro s r
        rw [abs_of_nonneg (sq_nonneg _)]
        have hsum_le : |∑ v ∈ A, Y (s v) (r v)| ≤ (n + 3 : ℝ) ^ 2 := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ v ∈ A, |Y (s v) (r v)| ≤ ∑ _v ∈ A, (1 : ℝ) := Finset.sum_le_sum (fun v _ => hbd _ _)
            _ = (A.card : ℝ) := by simp
            _ ≤ (Fintype.card (Site k) : ℝ) := by exact_mod_cast Finset.card_le_univ A
            _ = (k + 3 : ℝ) ^ 2 := by simp [Site, Fintype.card_prod, Fintype.card_fin, sq]
            _ ≤ (n + 3 : ℝ) ^ 2 := by
              have : (k + 3 : ℝ) ≤ (n + 3 : ℝ) := by exact_mod_cast (by omega : k + 3 ≤ n + 3)
              nlinarith
        nlinarith [abs_le.mp hsum_le]
      have hdiff := abs_clockExp_sub_torusExp_le k hp0.le hp1 L_blk K hKk
        (fun s r => (∑ v ∈ A, Y (s v) (r v)) ^ 2) (by positivity) hbd_sq
      have hmul : ((n + 3 : ℝ) ^ 4) * δ' ≤ 1 := by
        calc ((n + 3 : ℝ) ^ 4) * δ' ≤ ((n + 3 : ℝ) ^ 4) * (1 / (((n + 3 : ℝ) ^ 4) + 1)) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
          _ ≤ 1 := by
              rw [mul_one_div, div_le_one (by positivity)]; linarith
      have h1 := (abs_le.mp hdiff).2
      have h2 := mul_le_mul_of_nonneg_left htv_k (by positivity : (0 : ℝ) ≤ (n + 3 : ℝ) ^ 4)
      have h3 := hvar k A
      linarith
    have hbound := four_block_clockCharFun_bound hloc Y hbd hM_pos hτ n (Ln n) h4L hp0 hp hKT
      (hvar_n n le_rfl) (hvar_n (n / 2) (Nat.div_le_self n 2)) t
    have hdiff_n :
        ‖clockCharFun n p K (fun s r => S n s r / (τ * (n + 3 : ℝ))) t -
         torusCharFun n (fun s r => S n s r / (τ * (n + 3 : ℝ))) t‖ ≤ δ' :=
      (norm_clockCharFun_sub_torusCharFun_le n hp0.le hp1 L_blk K hK _ t).trans htv
    have hdiff_half :
        ‖clockCharFun (n / 2) p K (fun s r => S (n / 2) s r / (τ * (((n / 2 : ℕ) : ℝ) + 3))) (t / 2) -
         torusCharFun (n / 2) (fun s r => S (n / 2) s r / (τ * (((n / 2 : ℕ) : ℝ) + 3))) (t / 2)‖ ≤ δ' :=
      (norm_clockCharFun_sub_torusCharFun_le (n / 2) hp0.le hp1 L_blk K hK_half _ (t / 2)).trans htv_half
    have hdiff_half4 :
        ‖(clockCharFun (n / 2) p K (fun s r => S (n / 2) s r / (τ * (((n / 2 : ℕ) : ℝ) + 3))) (t / 2)) ^ 4 -
         (torusCharFun (n / 2) (fun s r => S (n / 2) s r / (τ * (((n / 2 : ℕ) : ℝ) + 3))) (t / 2)) ^ 4‖ ≤ 4 * δ' :=
      (fourth_lipschitz_C _ _ (norm_clockCharFun_le_one _ hp0.le hp1 K _ _)
        (norm_torusCharFun_le_one _ _ _)).trans (by linarith)
    have hδ'_le : δ' ≤ ε / 10 := min_le_left _ _
    let Tn := torusCharFun n (fun s r => S n s r / (τ * (n + 3 : ℝ))) t
    let Cn := clockCharFun n p K (fun s r => S n s r / (τ * (n + 3 : ℝ))) t
    let Th := torusCharFun (n / 2) (fun s r => S (n / 2) s r / (τ * (((n / 2 : ℕ) : ℝ) + 3))) (t / 2)
    let Ch := clockCharFun (n / 2) p K (fun s r => S (n / 2) s r / (τ * (((n / 2 : ℕ) : ℝ) + 3))) (t / 2)
    have hsplit : Tn - Th ^ 4 = (Tn - Cn) + (Cn - Ch ^ 4) + (Ch ^ 4 - Th ^ 4) :=
      (fun a b c d : ℂ => by ring : ∀ a b c d : ℂ, a - d = (a - b) + (b - c) + (c - d)) Tn Cn (Ch ^ 4) (Th ^ 4)
    calc
      ‖Tn - Th ^ 4‖
          ≤ ‖Tn - Cn‖ + ‖Cn - Ch ^ 4‖ + ‖Ch ^ 4 - Th ^ 4‖ := by
            rw [hsplit]
            linarith [norm_add_le (Tn - Cn) (Cn - Ch ^ 4),
              norm_add_le ((Tn - Cn) + (Cn - Ch ^ 4)) (Ch ^ 4 - Th ^ 4)]
      _ = ‖Cn - Tn‖ + ‖Cn - Ch ^ 4‖ + ‖Ch ^ 4 - Th ^ 4‖ := by rw [norm_sub_rev]
      _ ≤ δ' + (|t| * Real.sqrt (
            4 * ((8 * hloc.C / τ ^ 2) * (n + 3 : ℝ) ^ 2 * Real.exp (-hloc.c * (Ln n : ℝ)) +
                 (M_var * (10 * (n + 3 : ℝ) * ((Ln n : ℝ) + 1)) + 1) / (τ * (n + 3 : ℝ)) ^ 2 +
                 16 * ((M_var * (4 * (((n / 2 : ℕ) : ℝ) + 3) * ((Ln n : ℝ) + 1)) + 1) / (τ * (n + 3 : ℝ)) ^ 2) +
                 ((2 * (((n / 2 : ℕ) : ℝ) + 3) / (n + 3 : ℝ) - 1) ^ 2) *
                   (4 * (M_var * (((n / 2 : ℕ) : ℝ) + 3) ^ 2 + 1) / (τ * (((n / 2 : ℕ) : ℝ) + 3)) ^ 2)))) + 4 * δ' :=
            add_le_add (add_le_add hdiff_n hbound) hdiff_half4
      _ < ε := by linarith
  -- Step 2: Replace fixed scale `τ * (n + 3)` by actual standard deviation `σ n`!
  have hscale_diff : ∀ u : ℝ, Tendsto (fun n : ℕ =>
      torusCharFun n (fun s r => S n s r / σ n) u -
      torusCharFun n (fun s r => S n s r / (τ * (n + 3 : ℝ))) u) atTop (𝓝 0) := by
    intro u
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hratio : Tendsto (fun n : ℕ => |u| * |1 - σ n / (τ * (n + 3 : ℝ))|) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => σ n / (τ * (n + 3 : ℝ))) atTop (𝓝 1) := by
        have hdiv := hσ_lim.div_const τ
        rw [div_self hτ.ne'] at hdiv
        refine hdiv.congr (fun n => ?_)
        rw [div_div, mul_comm (n + 3 : ℝ) τ]
      have h2 := (tendsto_const_nhds (x := (1 : ℝ))).sub h1
      rw [sub_self] at h2
      have h3 := h2.abs
      rw [abs_zero] at h3
      simpa using h3.const_mul |u|
    refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hratio
    filter_upwards [eventually_ge_atTop 3] with n hn
    have hvar_pos : 0 < torusExp n (fun s r => (S n s r) ^ 2) :=
      lt_of_lt_of_le (by positivity) (hlb n hn)
    have hσ_pos : 0 < σ n := Real.sqrt_pos.mpr hvar_pos
    have hm_pos : (0 : ℝ) < (n + 3 : ℝ) := by positivity
    refine (norm_torusCharFun_sub_le_L2 n _ _ u).trans_eq ?_
    have hsq_eq : torusExp n (fun s r => (S n s r / σ n - S n s r / (τ * (n + 3 : ℝ))) ^ 2) =
        (1 - σ n / (τ * (n + 3 : ℝ))) ^ 2 := by
      have hpt : ∀ s r : State n,
          (S n s r / σ n - S n s r / (τ * (n + 3 : ℝ))) ^ 2 =
          ((1 - σ n / (τ * (n + 3 : ℝ))) ^ 2 / (σ n) ^ 2) * (S n s r) ^ 2 := by
        intro s r
        have hlin : S n s r / σ n - S n s r / (τ * (n + 3 : ℝ)) =
            ((1 - σ n / (τ * (n + 3 : ℝ))) / σ n) * S n s r := by
          field_simp [hσ_pos.ne', hτ.ne', hm_pos.ne']
        rw [hlin, mul_pow, div_pow]
      simp_rw [hpt]
      have hpull : torusExp n (fun s r => ((1 - σ n / (τ * (n + 3 : ℝ))) ^ 2 / (σ n) ^ 2) * (S n s r) ^ 2) =
          ((1 - σ n / (τ * (n + 3 : ℝ))) ^ 2 / (σ n) ^ 2) * torusExp n (fun s r => (S n s r) ^ 2) := by
        unfold torusExp
        have hi : ∀ s : State n,
            ∑ r : State n, (run ((n + 3) ^ 2) s r).toReal *
              (((1 - σ n / (τ * (n + 3 : ℝ))) ^ 2 / (σ n) ^ 2) * (S n s r) ^ 2) =
            ((1 - σ n / (τ * (n + 3 : ℝ))) ^ 2 / (σ n) ^ 2) *
              ∑ r : State n, (run ((n + 3) ^ 2) s r).toReal * (S n s r) ^ 2 := fun s => by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _; ring
        simp_rw [hi, ← Finset.mul_sum]; ring
      rw [hpull]
      have hσsq : (σ n) ^ 2 = torusExp n (fun s r => (S n s r) ^ 2) := Real.sq_sqrt hvar_pos.le
      rw [← hσsq, div_mul_cancel₀ _ (pow_ne_zero 2 hσ_pos.ne')]
    rw [hsq_eq, Real.sqrt_sq_eq_abs]
  have hdiv2 : Tendsto (fun n : ℕ => n / 2) atTop atTop :=
    Filter.tendsto_atTop.mpr (fun b => Filter.eventually_atTop.mpr ⟨2 * b, fun n hn => by omega⟩)
  have hscale_half4 : Tendsto (fun n : ℕ =>
      (torusCharFun (n / 2) (fun s r => S (n / 2) s r / (τ * (((n / 2 : ℕ) : ℝ) + 3))) (t / 2)) ^ 4 -
      (torusCharFun (n / 2) (fun s r => S (n / 2) s r / σ (n / 2)) (t / 2)) ^ 4) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 := ((tendsto_zero_iff_norm_tendsto_zero.mp ((hscale_diff (t / 2)).comp hdiv2)).const_mul 4)
    rw [mul_zero] at h1
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h1
    refine (fourth_lipschitz_C _ _ (norm_torusCharFun_le_one _ _ _) (norm_torusCharFun_le_one _ _ _)).trans_eq ?_
    dsimp [Function.comp]
    rw [norm_sub_rev]
  have hcomb := ((hscale_diff t).add hfixed_scale).add hscale_half4
  simp only [add_zero] at hcomb
  refine hcomb.congr (fun n => ?_)
  ring

/-! ## 5. Connection to `MeasureTheory.charFun` and `H1` for `countLaw` -/

lemma charFun_countLaw_map (n : ℕ) (g : ℝ → ℝ) (hg : Continuous g) (t : ℝ) :
    MeasureTheory.charFun ((countLaw n).map g) t =
      torusCharFun n (fun _ r => g (ones r : ℝ)) t := by
  have : IsProbabilityMeasure (countLaw n) := by
    unfold countLaw; infer_instance
  rw [MeasureTheory.charFun_apply_real,
      integral_map hg.aemeasurable
        (by fun_prop : AEStronglyMeasurable (fun x : ℝ => Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) _)]
  have hcos_intR : Integrable (fun y : ℝ => Real.cos (t * g y)) (countLaw n) := by
    refine Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall (fun y => ?_))
    rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _
  have hsin_intR : Integrable (fun y : ℝ => Real.sin (t * g y)) (countLaw n) := by
    refine Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall (fun y => ?_))
    rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _
  have hcos_int : Integrable (fun y : ℝ => (Real.cos (t * g y) : ℂ)) (countLaw n) := by
    refine Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall (fun y => ?_))
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  have hsin_int : Integrable (fun y : ℝ => (Real.sin (t * g y) : ℂ) * Complex.I) (countLaw n) := by
    refine Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall (fun y => ?_))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    exact Real.abs_sin_le_one _
  have hexp : ∀ y : ℝ, Complex.exp ((t : ℂ) * (g y : ℂ) * Complex.I) =
      (Real.cos (t * g y) : ℂ) + (Real.sin (t * g y) : ℂ) * Complex.I := fun y => by
    rw [← Complex.ofReal_mul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hexp' : ∀ y : ℝ, Complex.exp (((t * g y : ℝ) : ℂ) * Complex.I) =
      (Real.cos (t * g y) : ℂ) + (Real.sin (t * g y) : ℂ) * Complex.I := fun y => by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hcos_c : ∫ y : ℝ, (Real.cos (t * g y) : ℂ) ∂countLaw n =
      ((∫ y : ℝ, Real.cos (t * g y) ∂countLaw n : ℝ) : ℂ) := by
    simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hcos_intR
  have hsin_c : ∫ y : ℝ, (Real.sin (t * g y) : ℂ) ∂countLaw n =
      ((∫ y : ℝ, Real.sin (t * g y) ∂countLaw n : ℝ) : ℂ) := by
    simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hsin_intR
  simp_rw [hexp]
  rw [integral_add hcos_int hsin_int, integral_mul_const,
      hcos_c, hsin_c,
      integral_countLaw n (fun y => Real.cos (t * g y)),
      integral_countLaw n (fun y => Real.sin (t * g y))]
  unfold torusCharFun
  have hterm : ∀ s r : State n,
      ((run ((n + 3) ^ 2) s r).toReal : ℂ) * Complex.exp (((t * g (ones r : ℝ) : ℝ) : ℂ) * Complex.I) =
      (((run ((n + 3) ^ 2) s r).toReal * Real.cos (t * g (ones r : ℝ)) : ℝ) : ℂ) +
      (((run ((n + 3) ^ 2) s r).toReal * Real.sin (t * g (ones r : ℝ)) : ℝ) : ℂ) * Complex.I := by
    intro s r; rw [hexp']; push_cast; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
  push_cast
  ring

/-- **`H1` FOR `countLaw`**: 4-block characteristic function subdivision for standardized `countLaw n`! -/
theorem H1_countLaw (hloc : LocalApproxSpec) :
    let ν := fun n =>
      let μ := countLaw n
      let m := ∫ y : ℝ, y ∂μ
      let σ := Real.sqrt (∫ y : ℝ, (y - m) ^ 2 ∂μ)
      μ.map (fun y : ℝ => (y - m) / σ)
    ∀ t : ℝ, Tendsto (fun n =>
      MeasureTheory.charFun (ν n) t -
      (MeasureTheory.charFun (ν (n / 2)) (t / 2)) ^ 4) atTop (𝓝 0) := by
  intro ν t
  have hbd : ∀ a b, |obsCount a b| ≤ 1 := by
    intro a b; cases b <;> (simp [obsCount]; try norm_num)
  have hanti : ∀ a b, obsCount (!a) (!b) = -obsCount a b := by
    intro a b; cases b <;> simp [obsCount]
  have hlb : ∀ n : ℕ, 3 ≤ n →
      (1 / (2 : ℝ) ^ 41) * ((n + 3 : ℝ) ^ 2) ≤
        torusExp n (fun s r => (∑ v : Site n, obsCount (s v) (r v)) ^ 2) := by
    intro n hn
    have hrew : (fun s r : State n => (∑ v : Site n, obsCount (s v) (r v)) ^ 2) =
        (fun _ r : State n => ((ones r : ℝ) - ((n + 3) ^ 2 : ℝ) / 2) ^ 2) := by
      ext s r; rw [sum_obsCount_eq]
    rw [hrew]
    exact variance_count_lower_bound n hn
  obtain ⟨τ, _, _, hlim⟩ := four_block_charFun_tendsto hloc obsCount hbd hanti
    (by positivity : (0 : ℝ) < 1 / (2 : ℝ) ^ 41) hlb
  have hcf_eq : ∀ (n : ℕ) (u : ℝ),
      MeasureTheory.charFun (ν n) u =
        torusCharFun n (fun s r =>
          (∑ v : Site n, obsCount (s v) (r v)) /
            Real.sqrt (torusExp n (fun s r => (∑ v : Site n, obsCount (s v) (r v)) ^ 2))) u := by
    intro n u
    dsimp only [ν]
    have hm_eq : ∫ y : ℝ, y ∂countLaw n = ((n + 3) ^ 2 : ℝ) / 2 := integral_countLaw_id n
    have hvar_eq : ∫ y : ℝ, (y - ∫ z : ℝ, z ∂countLaw n) ^ 2 ∂countLaw n =
        torusExp n (fun s r => (∑ v : Site n, obsCount (s v) (r v)) ^ 2) := by
      rw [hm_eq, integral_countLaw]
      unfold torusExp
      congr 1; apply Finset.sum_congr rfl; intro s _
      apply Finset.sum_congr rfl; intro r _
      dsimp only
      rw [sum_obsCount_eq]
    rw [charFun_countLaw_map n _ (by fun_prop) u, hvar_eq, hm_eq]
    unfold torusCharFun
    congr 1; apply Finset.sum_congr rfl; intro s _
    apply Finset.sum_congr rfl; intro r _
    dsimp only
    rw [sum_obsCount_eq]
  simpa only [hcf_eq] using hlim t

end MO270761


/-!
# Module 4C: Ratio-Law Linearization & Full `H1` Theorem (`H1_ratioLaw` and `H1_both`)

Parametric on `hloc : LocalApproxSpec` (proved in `Locality.lean`), this module proves:
1. Conditional expectation `ratioExp` and characteristic function `ratioCharFun` on `nonemptyStarts n`,
   with `ratioExp n g ≤ 2 * torusExp n g` (for `g ≥ 0`) and `‖ratioCharFun - torusCharFun‖ ≤ 2 / 2^N`.
2. `L^2` linearization: `ratioExp n ((m * (R - 1) - 2 * D / m)^2) → 0` using `hoeffding_ones_sqrt`
   and `subset_var_bound` for `obsDiff`.
3. Asymptotic mean & variance of `ratioLaw`: `m * (μ_R - 1) → 0`, `m * σ_R → 2 * τ_D > 0`, and
   `ratioExp n (((R - μ_R) / σ_R - D / (τ_D * m))^2) → 0`.
4. `H1_ratioLaw` and the combined theorem `H1_both` matching `OMA.R_mo_270761_R2.H1`.
-/

namespace MO270761

open MeasureTheory ProbabilityTheory Filter BigOperators Topology
open OMA.S_mo_270761

/-! ## 1. Conditional expectation & characteristic function on `nonemptyStarts n` -/

lemma nonemptyStarts_eq_erase (n : ℕ) :
    nonemptyStarts n = Finset.univ.erase (fun _ : Site n => false) := by
  ext s
  simp only [nonemptyStarts, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_erase, and_true]
  constructor
  · intro h heq
    subst heq
    simp [ones] at h
  · intro hne
    have hex : ∃ v : Site n, s v = true := by
      by_contra hall
      push Not at hall
      apply hne
      ext v
      cases hv : s v
      · rfl
      · exact absurd hv (hall v)
    obtain ⟨v, hv⟩ := hex
    exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩

lemma card_nonemptyStarts_add_one (n : ℕ) :
    (nonemptyStarts n).card + 1 = Fintype.card (State n) := by
  rw [nonemptyStarts_eq_erase, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hpos : 0 < Fintype.card (State n) := Fintype.card_pos
  omega

lemma card_state_ge_512 (n : ℕ) : 512 ≤ Fintype.card (State n) := by
  have hcard : Fintype.card (State n) = 2 ^ ((n + 3) ^ 2) := by
    simp [State, Site, Fintype.card_bool, Fintype.card_prod, Fintype.card_fin, sq]
  rw [hcard]
  have h9 : 9 ≤ (n + 3) ^ 2 := by
    calc 9 = 3 ^ 2 := by norm_num
      _ ≤ (n + 3) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  calc 512 = 2 ^ 9 := by norm_num
    _ ≤ 2 ^ ((n + 3) ^ 2) := Nat.pow_le_pow_right (by norm_num) h9

lemma card_nonemptyStarts_pos (n : ℕ) : 0 < (nonemptyStarts n).card := by
  have h1 := card_nonemptyStarts_add_one n
  have h2 := card_state_ge_512 n
  omega

/-- Expectation over `(s, t)` with `s ~ Uniform(nonemptyStarts n)` and `t ~ run (n+3)^2 s`. -/
noncomputable def ratioExp (n : ℕ) (g : State n → State n → ℝ) : ℝ :=
  ((nonemptyStarts n).card : ℝ)⁻¹ *
    ∑ s ∈ nonemptyStarts n, ∑ t : State n, (run ((n + 3) ^ 2) s t).toReal * g s t

/-- Characteristic function over `(s, t)` with `s ~ Uniform(nonemptyStarts n)`. -/
noncomputable def ratioCharFun (n : ℕ) (g : State n → State n → ℝ) (t : ℝ) : ℂ :=
  ((nonemptyStarts n).card : ℂ)⁻¹ *
    ∑ s ∈ nonemptyStarts n, ∑ r : State n,
      ((run ((n + 3) ^ 2) s r).toReal : ℂ) * Complex.exp (((t * g s r : ℝ) : ℂ) * Complex.I)

lemma ratioExp_nonneg (n : ℕ) (g : State n → State n → ℝ) (hg : ∀ s t, 0 ≤ g s t) :
    0 ≤ ratioExp n g := by
  unfold ratioExp
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg (fun s _ => Finset.sum_nonneg (fun t _ =>
      mul_nonneg ENNReal.toReal_nonneg (hg s t))))

lemma ratioExp_const (n : ℕ) (c : ℝ) : ratioExp n (fun _ _ => c) = c := by
  unfold ratioExp
  have hrun_sum : ∀ s : State n, ∑ t : State n, (run ((n + 3) ^ 2) s t).toReal = 1 := by
    intro s
    have hts := (run ((n + 3) ^ 2) s).tsum_coe
    rw [tsum_fintype] at hts
    rw [← ENNReal.toReal_sum (fun t _ => PMF.apply_ne_top _ t), hts, ENNReal.toReal_one]
  have hinner : ∀ s : State n, ∑ t : State n, (run ((n + 3) ^ 2) s t).toReal * c = c := fun s => by
    rw [← Finset.sum_mul, hrun_sum s, one_mul]
  simp_rw [hinner, Finset.sum_const, nsmul_eq_mul]
  have hpos : (0 : ℝ) < ((nonemptyStarts n).card : ℝ) := by exact_mod_cast card_nonemptyStarts_pos n
  exact inv_mul_cancel_left₀ hpos.ne' c

lemma ratioExp_add (n : ℕ) (g₁ g₂ : State n → State n → ℝ) :
    ratioExp n (fun s t => g₁ s t + g₂ s t) = ratioExp n g₁ + ratioExp n g₂ := by
  unfold ratioExp
  simp_rw [mul_add, Finset.sum_add_distrib, mul_add]

lemma ratioExp_sub (n : ℕ) (g₁ g₂ : State n → State n → ℝ) :
    ratioExp n (fun s t => g₁ s t - g₂ s t) = ratioExp n g₁ - ratioExp n g₂ := by
  unfold ratioExp
  simp_rw [mul_sub, Finset.sum_sub_distrib, mul_sub]

lemma ratioExp_const_mul (n : ℕ) (c : ℝ) (g : State n → State n → ℝ) :
    ratioExp n (fun s t => c * g s t) = c * ratioExp n g := by
  unfold ratioExp
  have h1 : ∀ s : State n, ∑ t : State n, (run ((n + 3) ^ 2) s t).toReal * (c * g s t) =
      c * ∑ t : State n, (run ((n + 3) ^ 2) s t).toReal * g s t := fun s => by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _; ring
  simp_rw [h1, ← Finset.mul_sum]; ring

lemma ratioExp_mono (n : ℕ) {g₁ g₂ : State n → State n → ℝ}
    (h : ∀ s ∈ nonemptyStarts n, ∀ t : State n, g₁ s t ≤ g₂ s t) :
    ratioExp n g₁ ≤ ratioExp n g₂ := by
  unfold ratioExp
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  apply Finset.sum_le_sum; intro s hs
  apply Finset.sum_le_sum; intro t _
  exact mul_le_mul_of_nonneg_left (h s hs t) ENNReal.toReal_nonneg

lemma ratioExp_le_two_mul_torusExp (n : ℕ) (g : State n → State n → ℝ)
    (hg : ∀ s t, 0 ≤ g s t) :
    ratioExp n g ≤ 2 * torusExp n g := by
  unfold ratioExp torusExp
  have hM' : (0 : ℝ) < ((nonemptyStarts n).card : ℝ) := by
    exact_mod_cast card_nonemptyStarts_pos n
  have hM : (0 : ℝ) < (Fintype.card (State n) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := State n)
  have hinv : ((nonemptyStarts n).card : ℝ)⁻¹ ≤ 2 * (Fintype.card (State n) : ℝ)⁻¹ := by
    have hnat : Fintype.card (State n) ≤ 2 * (nonemptyStarts n).card := by
      have h1 := card_nonemptyStarts_add_one n
      have h2 := card_nonemptyStarts_pos n
      omega
    have hr : (Fintype.card (State n) : ℝ) ≤ 2 * ((nonemptyStarts n).card : ℝ) := by
      exact_mod_cast hnat
    rw [inv_le_comm₀ hM' (by positivity)]
    have : (2 * (Fintype.card (State n) : ℝ)⁻¹)⁻¹ = (Fintype.card (State n) : ℝ) / 2 := by
      rw [mul_inv, inv_inv]; ring
    rw [this]; linarith
  have hsum_le :
      ∑ s ∈ nonemptyStarts n, ∑ t : State n, (run ((n + 3) ^ 2) s t).toReal * g s t ≤
      ∑ s : State n, ∑ t : State n, (run ((n + 3) ^ 2) s t).toReal * g s t := by
    apply Finset.sum_le_univ_sum_of_nonneg
    intro s
    exact Finset.sum_nonneg (fun t _ => mul_nonneg ENNReal.toReal_nonneg (hg s t))
  have hsum_nn : 0 ≤ ∑ s ∈ nonemptyStarts n, ∑ t : State n, (run ((n + 3) ^ 2) s t).toReal * g s t :=
    Finset.sum_nonneg (fun s _ => Finset.sum_nonneg (fun t _ => mul_nonneg ENNReal.toReal_nonneg (hg s t)))
  calc
    ((nonemptyStarts n).card : ℝ)⁻¹ * ∑ s ∈ nonemptyStarts n, ∑ t : State n, (run ((n + 3) ^ 2) s t).toReal * g s t
        ≤ (2 * (Fintype.card (State n) : ℝ)⁻¹) *
            ∑ s : State n, ∑ t : State n, (run ((n + 3) ^ 2) s t).toReal * g s t :=
          mul_le_mul hinv hsum_le hsum_nn (by positivity)
    _ = 2 * ((Fintype.card (State n) : ℝ)⁻¹ *
          ∑ s : State n, ∑ t : State n, (run ((n + 3) ^ 2) s t).toReal * g s t) := by ring

lemma abs_ratioExp_sub_torusExp_le (n : ℕ) (g : State n → State n → ℝ)
    {B : ℝ} (_hB : 0 ≤ B) (hbd : ∀ s t, |g s t| ≤ B) :
    |ratioExp n g - torusExp n g| ≤ 2 * B / (Fintype.card (State n) : ℝ) := by
  let s₀ : State n := fun _ => false
  let M : ℝ := (Fintype.card (State n) : ℝ)
  let M' : ℝ := ((nonemptyStarts n).card : ℝ)
  have hM_pos : 0 < M := by dsimp [M]; exact_mod_cast Fintype.card_pos (α := State n)
  have hM'_pos : 0 < M' := by dsimp [M']; exact_mod_cast card_nonemptyStarts_pos n
  have hMM' : M' + 1 = M := by dsimp [M, M']; exact_mod_cast card_nonemptyStarts_add_one n
  let F (s : State n) : ℝ := ∑ t : State n, (run ((n + 3) ^ 2) s t).toReal * g s t
  have hF_bd : ∀ s : State n, |F s| ≤ B := by
    intro s
    have hrun_sum : ∑ t : State n, (run ((n + 3) ^ 2) s t).toReal = 1 := by
      have hts := (run ((n + 3) ^ 2) s).tsum_coe
      rw [tsum_fintype] at hts
      rw [← ENNReal.toReal_sum (fun t _ => PMF.apply_ne_top _ t), hts, ENNReal.toReal_one]
    calc
      |F s| ≤ ∑ t : State n, |(run ((n + 3) ^ 2) s t).toReal * g s t| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t : State n, (run ((n + 3) ^ 2) s t).toReal * B := by
            apply Finset.sum_le_sum; intro t _
            rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
            exact mul_le_mul_of_nonneg_left (hbd s t) ENNReal.toReal_nonneg
      _ = B := by rw [← Finset.sum_mul, hrun_sum, one_mul]
  let A : ℝ := ∑ s ∈ nonemptyStarts n, F s
  have hA_bd : |A| ≤ M' * B := by
    calc |A| ≤ ∑ s ∈ nonemptyStarts n, |F s| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _s ∈ nonemptyStarts n, B := Finset.sum_le_sum (fun s _ => hF_bd s)
      _ = M' * B := by simp [M']
  have hsum_all : ∑ s : State n, F s = A + F s₀ := by
    dsimp [A]
    rw [nonemptyStarts_eq_erase]
    have h := Finset.add_sum_erase (Finset.univ : Finset (State n)) F (Finset.mem_univ s₀)
    linarith
  have hdiff : ratioExp n g - torusExp n g = (M' * M)⁻¹ * A - M⁻¹ * F s₀ := by
    change M'⁻¹ * A - M⁻¹ * (∑ s : State n, F s) = (M' * M)⁻¹ * A - M⁻¹ * F s₀
    rw [hsum_all]
    have hsub : M'⁻¹ - M⁻¹ = (M' * M)⁻¹ := by
      field_simp [hM_pos.ne', hM'_pos.ne']; linarith
    calc M'⁻¹ * A - M⁻¹ * (A + F s₀) = (M'⁻¹ - M⁻¹) * A - M⁻¹ * F s₀ := by ring
      _ = (M' * M)⁻¹ * A - M⁻¹ * F s₀ := by rw [hsub]
  rw [hdiff]
  have hM1_nn : 0 ≤ (M' * M)⁻¹ := inv_nonneg.mpr (mul_nonneg hM'_pos.le hM_pos.le)
  have hM2_nn : 0 ≤ M⁻¹ := inv_nonneg.mpr hM_pos.le
  have hcal : ∀ x y z : ℝ, x ≠ 0 → y ≠ 0 → (x * y)⁻¹ * (x * z) + y⁻¹ * z = 2 * z / y :=
    fun x y z hx hy => by field_simp [hx, hy]; ring
  calc
    |(M' * M)⁻¹ * A - M⁻¹ * F s₀|
        ≤ |(M' * M)⁻¹ * A| + |M⁻¹ * F s₀| := abs_sub _ _
    _ = (M' * M)⁻¹ * |A| + M⁻¹ * |F s₀| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hM1_nn, abs_of_nonneg hM2_nn]
    _ ≤ (M' * M)⁻¹ * (M' * B) + M⁻¹ * B :=
          add_le_add (mul_le_mul_of_nonneg_left hA_bd hM1_nn)
            (mul_le_mul_of_nonneg_left (hF_bd s₀) hM2_nn)
    _ = 2 * B / M := hcal M' M B hM'_pos.ne' hM_pos.ne'

lemma norm_ratioCharFun_sub_torusCharFun_le (n : ℕ) (g : State n → State n → ℝ) (t : ℝ) :
    ‖ratioCharFun n g t - torusCharFun n g t‖ ≤ 2 / (Fintype.card (State n) : ℝ) := by
  let s₀ : State n := fun _ => false
  let M : ℝ := (Fintype.card (State n) : ℝ)
  let M' : ℝ := ((nonemptyStarts n).card : ℝ)
  have hM_pos : 0 < M := by dsimp [M]; exact_mod_cast Fintype.card_pos (α := State n)
  have hM'_pos : 0 < M' := by dsimp [M']; exact_mod_cast card_nonemptyStarts_pos n
  have hMM' : M' + 1 = M := by dsimp [M, M']; exact_mod_cast card_nonemptyStarts_add_one n
  let F (s : State n) : ℂ :=
    ∑ r : State n, ((run ((n + 3) ^ 2) s r).toReal : ℂ) *
      Complex.exp (((t * g s r : ℝ) : ℂ) * Complex.I)
  have hF_bd : ∀ s : State n, ‖F s‖ ≤ 1 := by
    intro s
    have hrun_sum : ∑ r : State n, (run ((n + 3) ^ 2) s r).toReal = 1 := by
      have hts := (run ((n + 3) ^ 2) s).tsum_coe
      rw [tsum_fintype] at hts
      rw [← ENNReal.toReal_sum (fun r _ => PMF.apply_ne_top _ r), hts, ENNReal.toReal_one]
    calc
      ‖F s‖ ≤ ∑ r : State n, (run ((n + 3) ^ 2) s r).toReal := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun r _ => ?_))
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg ENNReal.toReal_nonneg, Complex.norm_exp_ofReal_mul_I, mul_one]
      _ = 1 := hrun_sum
  let A : ℂ := ∑ s ∈ nonemptyStarts n, F s
  have hA_bd : ‖A‖ ≤ M' := by
    calc ‖A‖ ≤ ∑ s ∈ nonemptyStarts n, ‖F s‖ := norm_sum_le _ _
      _ ≤ ∑ _s ∈ nonemptyStarts n, (1 : ℝ) := Finset.sum_le_sum (fun s _ => hF_bd s)
      _ = M' := by simp [M']
  have hsum_all : ∑ s : State n, F s = A + F s₀ := by
    dsimp [A]
    rw [nonemptyStarts_eq_erase]
    have h := Finset.add_sum_erase (Finset.univ : Finset (State n)) F (Finset.mem_univ s₀)
    linear_combination h.symm
  have hdiff : ratioCharFun n g t - torusCharFun n g t =
      (((M' * M)⁻¹ : ℝ) : ℂ) * A - ((M⁻¹ : ℝ) : ℂ) * F s₀ := by
    have hrc : ratioCharFun n g t = ((M'⁻¹ : ℝ) : ℂ) * A := by
      unfold ratioCharFun; simp [M', A, F]
    have htc : torusCharFun n g t = ((M⁻¹ : ℝ) : ℂ) * (A + F s₀) := by
      unfold torusCharFun; rw [← hsum_all]; simp [M, F]
    rw [hrc, htc]
    have hsub : (M'⁻¹ - M⁻¹ : ℝ) = (M' * M)⁻¹ := by
      field_simp [hM_pos.ne', hM'_pos.ne']; linarith
    calc ((M'⁻¹ : ℝ) : ℂ) * A - ((M⁻¹ : ℝ) : ℂ) * (A + F s₀)
        = (((M'⁻¹ - M⁻¹ : ℝ) : ℂ)) * A - ((M⁻¹ : ℝ) : ℂ) * F s₀ := by push_cast; ring
      _ = (((M' * M)⁻¹ : ℝ) : ℂ) * A - ((M⁻¹ : ℝ) : ℂ) * F s₀ := by rw [hsub]
  rw [hdiff]
  have hM1_nn : 0 ≤ (M' * M)⁻¹ := inv_nonneg.mpr (mul_nonneg hM'_pos.le hM_pos.le)
  have hM2_nn : 0 ≤ M⁻¹ := inv_nonneg.mpr hM_pos.le
  have hcal : ∀ x y : ℝ, x ≠ 0 → y ≠ 0 → (x * y)⁻¹ * x + y⁻¹ * 1 = 2 / y :=
    fun x y hx hy => by field_simp [hx, hy]; ring
  calc
    ‖(((M' * M)⁻¹ : ℝ) : ℂ) * A - ((M⁻¹ : ℝ) : ℂ) * F s₀‖
        ≤ ‖(((M' * M)⁻¹ : ℝ) : ℂ) * A‖ + ‖((M⁻¹ : ℝ) : ℂ) * F s₀‖ := norm_sub_le _ _
    _ = (M' * M)⁻¹ * ‖A‖ + M⁻¹ * ‖F s₀‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
              Real.norm_eq_abs, abs_of_nonneg hM1_nn, abs_of_nonneg hM2_nn]
    _ ≤ (M' * M)⁻¹ * M' + M⁻¹ * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hA_bd hM1_nn)
            (mul_le_mul_of_nonneg_left (hF_bd s₀) hM2_nn)
    _ = 2 / M := hcal M' M hM'_pos.ne' hM_pos.ne'

lemma norm_ratioCharFun_le_one (n : ℕ) (g : State n → State n → ℝ) (t : ℝ) :
    ‖ratioCharFun n g t‖ ≤ 1 := by
  unfold ratioCharFun
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have hM'_pos : (0 : ℝ) < ((nonemptyStarts n).card : ℝ) := by
    exact_mod_cast card_nonemptyStarts_pos n
  have hrun_sum : ∀ s : State n, ∑ r : State n, (run ((n + 3) ^ 2) s r).toReal = 1 := by
    intro s
    have hts := (run ((n + 3) ^ 2) s).tsum_coe
    rw [tsum_fintype] at hts
    rw [← ENNReal.toReal_sum (fun r _ => PMF.apply_ne_top _ r), hts, ENNReal.toReal_one]
  calc
    ((nonemptyStarts n).card : ℝ)⁻¹ *
        ‖∑ s ∈ nonemptyStarts n, ∑ r : State n,
          ((run ((n + 3) ^ 2) s r).toReal : ℂ) * Complex.exp (((t * g s r : ℝ) : ℂ) * Complex.I)‖
        ≤ ((nonemptyStarts n).card : ℝ)⁻¹ *
            ∑ s ∈ nonemptyStarts n, ∑ r : State n, (run ((n + 3) ^ 2) s r).toReal := by
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hM'_pos.le)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun s _ => ?_))
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun r _ => ?_))
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg,
              Complex.norm_exp_ofReal_mul_I, mul_one]
    _ = 1 := by
          simp_rw [hrun_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
          exact inv_mul_cancel₀ hM'_pos.ne'

lemma ratioExp_cauchy_schwarz (n : ℕ) (g₁ g₂ : State n → State n → ℝ) :
    |ratioExp n (fun s r => g₁ s r * g₂ s r)| ≤
      Real.sqrt (ratioExp n (fun s r => (g₁ s r) ^ 2)) *
      Real.sqrt (ratioExp n (fun s r => (g₂ s r) ^ 2)) := by
  let S : Finset (State n × State n) := nonemptyStarts n ×ˢ Finset.univ
  let w (p : State n × State n) : ℝ :=
    ((nonemptyStarts n).card : ℝ)⁻¹ * (run ((n + 3) ^ 2) p.1 p.2).toReal
  have hw_nn : ∀ p, 0 ≤ w p := fun p =>
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) ENNReal.toReal_nonneg
  have hsum_eq : ∀ f : State n → State n → ℝ,
      ratioExp n f = ∑ p ∈ S, w p * f p.1 p.2 := fun f => by
    dsimp [S]
    rw [Finset.sum_product]
    unfold ratioExp w
    simp_rw [Finset.mul_sum, mul_assoc]
  rw [hsum_eq, hsum_eq, hsum_eq]
  have h1 : |∑ p ∈ S, w p * (g₁ p.1 p.2 * g₂ p.1 p.2)| ≤
      ∑ p ∈ S, w p * |g₁ p.1 p.2 * g₂ p.1 p.2| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun p _ => ?_))
    rw [abs_mul, abs_of_nonneg (hw_nn p)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
    (fun p => Real.sqrt (w p) * |g₁ p.1 p.2|)
    (fun p => Real.sqrt (w p) * |g₂ p.1 p.2|)
  have hL : ∀ p, (Real.sqrt (w p) * |g₁ p.1 p.2|) * (Real.sqrt (w p) * |g₂ p.1 p.2|) =
      w p * |g₁ p.1 p.2 * g₂ p.1 p.2| := fun p => by
    rw [abs_mul]
    calc (Real.sqrt (w p) * |g₁ p.1 p.2|) * (Real.sqrt (w p) * |g₂ p.1 p.2|)
        = (Real.sqrt (w p) * Real.sqrt (w p)) * (|g₁ p.1 p.2| * |g₂ p.1 p.2|) := by ring
      _ = w p * (|g₁ p.1 p.2| * |g₂ p.1 p.2|) := by rw [Real.mul_self_sqrt (hw_nn p)]
  have hR1 : ∀ p, (Real.sqrt (w p) * |g₁ p.1 p.2|) ^ 2 = w p * (g₁ p.1 p.2) ^ 2 := fun p => by
    rw [mul_pow, Real.sq_sqrt (hw_nn p), sq_abs]
  have hR2 : ∀ p, (Real.sqrt (w p) * |g₂ p.1 p.2|) ^ 2 = w p * (g₂ p.1 p.2) ^ 2 := fun p => by
    rw [mul_pow, Real.sq_sqrt (hw_nn p), sq_abs]
  simp_rw [hL, hR1, hR2] at hcs
  have hsq : ∑ p ∈ S, w p * |g₁ p.1 p.2 * g₂ p.1 p.2| ≤
      Real.sqrt ((∑ p ∈ S, w p * (g₁ p.1 p.2) ^ 2) * (∑ p ∈ S, w p * (g₂ p.1 p.2) ^ 2)) :=
    Real.le_sqrt_of_sq_le hcs
  rw [Real.sqrt_mul (Finset.sum_nonneg (fun p _ => mul_nonneg (hw_nn p) (sq_nonneg _)))] at hsq
  exact h1.trans hsq

lemma norm_ratioCharFun_sub_le_L2 (n : ℕ) (g₁ g₂ : State n → State n → ℝ) (t : ℝ) :
    ‖ratioCharFun n g₁ t - ratioCharFun n g₂ t‖ ≤
      |t| * Real.sqrt (ratioExp n (fun s r => (g₁ s r - g₂ s r) ^ 2)) := by
  have hM'_pos : (0 : ℝ) < ((nonemptyStarts n).card : ℝ) := by
    exact_mod_cast card_nonemptyStarts_pos n
  have hL1 : ratioExp n (fun s r => |g₁ s r - g₂ s r|) ≤
      Real.sqrt (ratioExp n (fun s r => (g₁ s r - g₂ s r) ^ 2)) := by
    have hcs := ratioExp_cauchy_schwarz n (fun _ _ => 1) (fun s r => |g₁ s r - g₂ s r|)
    simp only [one_mul, one_pow, sq_abs] at hcs
    rw [ratioExp_const, Real.sqrt_one, one_mul,
        abs_of_nonneg (ratioExp_nonneg n _ (fun _ _ => abs_nonneg _))] at hcs
    exact hcs
  calc
    ‖ratioCharFun n g₁ t - ratioCharFun n g₂ t‖
        = ((nonemptyStarts n).card : ℝ)⁻¹ *
            ‖∑ s ∈ nonemptyStarts n, ∑ r : State n, ((run ((n + 3) ^ 2) s r).toReal : ℂ) *
              (Complex.exp (((t * g₁ s r : ℝ) : ℂ) * Complex.I) -
               Complex.exp (((t * g₂ s r : ℝ) : ℂ) * Complex.I))‖ := by
          unfold ratioCharFun
          rw [← mul_sub, norm_mul, norm_inv, Complex.norm_natCast]
          congr 2
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro s _
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro r _; ring
    _ ≤ ((nonemptyStarts n).card : ℝ)⁻¹ *
          ∑ s ∈ nonemptyStarts n, ∑ r : State n, (run ((n + 3) ^ 2) s r).toReal *
            (|t| * |g₁ s r - g₂ s r|) := by
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hM'_pos.le)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun s _ => ?_))
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun r _ => ?_))
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
          apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
          refine (norm_exp_I_sub_exp_I_le (t * g₁ s r) (t * g₂ s r)).trans_eq ?_
          rw [← mul_sub, abs_mul]
    _ = |t| * ratioExp n (fun s r => |g₁ s r - g₂ s r|) := by
          rw [← ratioExp_const_mul]; rfl
    _ ≤ |t| * Real.sqrt (ratioExp n (fun s r => (g₁ s r - g₂ s r) ^ 2)) :=
          mul_le_mul_of_nonneg_left hL1 (abs_nonneg t)

lemma charFun_ratioLaw_map (n : ℕ) (g : ℝ → ℝ) (hg : Continuous g) (t : ℝ) :
    MeasureTheory.charFun ((ratioLaw n).map g) t =
      ratioCharFun n (fun s r => g ((ones r : ℝ) / (ones s : ℝ))) t := by
  have : IsProbabilityMeasure (ratioLaw n) := by
    unfold ratioLaw; infer_instance
  rw [MeasureTheory.charFun_apply_real,
      integral_map hg.aemeasurable
        (by fun_prop : AEStronglyMeasurable (fun x : ℝ => Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) _)]
  have hcos_intR : Integrable (fun y : ℝ => Real.cos (t * g y)) (ratioLaw n) := by
    refine Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall (fun y => ?_))
    rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _
  have hsin_intR : Integrable (fun y : ℝ => Real.sin (t * g y)) (ratioLaw n) := by
    refine Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall (fun y => ?_))
    rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _
  have hcos_int : Integrable (fun y : ℝ => (Real.cos (t * g y) : ℂ)) (ratioLaw n) := by
    refine Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall (fun y => ?_))
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  have hsin_int : Integrable (fun y : ℝ => (Real.sin (t * g y) : ℂ) * Complex.I) (ratioLaw n) := by
    refine Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall (fun y => ?_))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    exact Real.abs_sin_le_one _
  have hexp : ∀ y : ℝ, Complex.exp ((t : ℂ) * (g y : ℂ) * Complex.I) =
      (Real.cos (t * g y) : ℂ) + (Real.sin (t * g y) : ℂ) * Complex.I := fun y => by
    rw [← Complex.ofReal_mul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hexp' : ∀ y : ℝ, Complex.exp (((t * g y : ℝ) : ℂ) * Complex.I) =
      (Real.cos (t * g y) : ℂ) + (Real.sin (t * g y) : ℂ) * Complex.I := fun y => by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hcos_c : ∫ y : ℝ, (Real.cos (t * g y) : ℂ) ∂ratioLaw n =
      ((∫ y : ℝ, Real.cos (t * g y) ∂ratioLaw n : ℝ) : ℂ) := by
    simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hcos_intR
  have hsin_c : ∫ y : ℝ, (Real.sin (t * g y) : ℂ) ∂ratioLaw n =
      ((∫ y : ℝ, Real.sin (t * g y) ∂ratioLaw n : ℝ) : ℂ) := by
    simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hsin_intR
  simp_rw [hexp]
  rw [integral_add hcos_int hsin_int, integral_mul_const,
      hcos_c, hsin_c,
      integral_ratioLaw n (fun y => Real.cos (t * g y)),
      integral_ratioLaw n (fun y => Real.sin (t * g y))]
  unfold ratioCharFun
  have hterm : ∀ s r : State n,
      ((run ((n + 3) ^ 2) s r).toReal : ℂ) * Complex.exp (((t * g ((ones r : ℝ) / (ones s : ℝ)) : ℝ) : ℂ) * Complex.I) =
      (((run ((n + 3) ^ 2) s r).toReal * Real.cos (t * g ((ones r : ℝ) / (ones s : ℝ))) : ℝ) : ℂ) +
      (((run ((n + 3) ^ 2) s r).toReal * Real.sin (t * g ((ones r : ℝ) / (ones s : ℝ))) : ℝ) : ℂ) * Complex.I := by
    intro s r; rw [hexp']; push_cast; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
  push_cast
  ring

/-! ## 2. `L^2` linearization: `m * (R - 1)` vs `2 * D / m` -/

lemma ratio_L2_linearization (hloc : LocalApproxSpec) :
    Tendsto (fun n : ℕ =>
      ratioExp n (fun s r =>
        ((n + 3 : ℝ) * ((ones r : ℝ) / (ones s : ℝ) - 1) -
         2 * ((ones r : ℝ) - (ones s : ℝ)) / (n + 3 : ℝ)) ^ 2))
      atTop (𝓝 0) := by
  obtain ⟨M_var, hM_pos, hvar⟩ := subset_var_bound hloc obsDiff obsDiff_bd obsDiff_anti
  have hm_atTop : Tendsto (fun n : ℕ => (n + 3 : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hinv_m : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 3 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hm_atTop
  -- Bound `16 * m^6 * exp(-2*m) ≤ (16 * 7! / 128) / m → 0`
  have hexp_lim : Tendsto (fun n : ℕ => 16 * (n + 3 : ℝ) ^ 6 * Real.exp (-2 * (n + 3 : ℝ)))
      atTop (𝓝 0) := by
    refine squeeze_zero (fun n => by positivity) (fun n => ?_)
      (by simpa using hinv_m.const_mul (630 : ℝ))
    have hm : (0 : ℝ) < (n + 3 : ℝ) := by positivity
    have h7 : (2 * (n + 3 : ℝ)) ^ 7 / (Nat.factorial 7 : ℝ) ≤ Real.exp (2 * (n + 3 : ℝ)) := by
      have hsum := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (n + 3 : ℝ)) 8
      have hterm := Finset.single_le_sum (f := fun k => (2 * (n + 3 : ℝ)) ^ k / (Nat.factorial k : ℝ))
        (fun k _ => by positivity) (Finset.mem_range.mpr (by omega : 7 < 8))
      exact hterm.trans hsum
    have hexp_inv : Real.exp (-2 * (n + 3 : ℝ)) ≤ (Nat.factorial 7 : ℝ) / (2 * (n + 3 : ℝ)) ^ 7 := by
      rw [show -2 * (n + 3 : ℝ) = -(2 * (n + 3 : ℝ)) by ring,
          le_div_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left h7 (Real.exp_pos (-(2 * (n + 3 : ℝ)))).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
      have hfact : (0 : ℝ) < (Nat.factorial 7 : ℝ) := by positivity
      calc Real.exp (-(2 * (n + 3 : ℝ))) * (2 * (n + 3 : ℝ)) ^ 7
          = (Nat.factorial 7 : ℝ) * (Real.exp (-(2 * (n + 3 : ℝ))) * ((2 * (n + 3 : ℝ)) ^ 7 / (Nat.factorial 7 : ℝ))) := by
            field_simp [hfact.ne']
        _ ≤ (Nat.factorial 7 : ℝ) * 1 := mul_le_mul_of_nonneg_left hmul hfact.le
        _ = (Nat.factorial 7 : ℝ) := mul_one _
    have hmul := mul_le_mul_of_nonneg_left hexp_inv (by positivity : 0 ≤ 16 * (n + 3 : ℝ) ^ 6)
    refine hmul.trans_eq ?_
    have hf7 : (Nat.factorial 7 : ℝ) = 5040 := by norm_num [Nat.factorial]
    rw [hf7]
    field_simp [hm.ne']
    ring
  have hupper : Tendsto (fun n : ℕ =>
      (128 * M_var) * (1 / (n + 3 : ℝ)) + 16 * (n + 3 : ℝ) ^ 6 * Real.exp (-2 * (n + 3 : ℝ)))
      atTop (𝓝 0) := by
    simpa using (hinv_m.const_mul (128 * M_var)).add hexp_lim
  refine squeeze_zero' (Eventually.of_forall (fun n => ratioExp_nonneg n _ (fun _ _ => sq_nonneg _))) ?_ hupper
  filter_upwards [eventually_ge_atTop 13] with n hn
  let m : ℝ := (n + 3 : ℝ)
  let N : ℝ := ((n + 3) ^ 2 : ℝ)
  have hm_ge : 16 ≤ m := by dsimp [m]; exact_mod_cast (by omega : 16 ≤ n + 3)
  have hm_pos : 0 < m := by linarith
  have hN_eq : N = m ^ 2 := rfl
  have hsqrt_le : m * Real.sqrt m ≤ N / 4 := by
    have h4 : (4 : ℝ) ≤ Real.sqrt m := by
      rw [show (4 : ℝ) = Real.sqrt 16 by norm_num]
      exact Real.sqrt_le_sqrt hm_ge
    have hsq : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt hm_pos.le
    rw [hN_eq]; nlinarith
  -- Pointwise bound on `s ∈ nonemptyStarts n` splitting at `|ones s - N/2| < m * √m`!
  let err (s r : State n) : ℝ :=
    (m * ((ones r : ℝ) / (ones s : ℝ) - 1) - 2 * ((ones r : ℝ) - (ones s : ℝ)) / m) ^ 2
  let bound (s r : State n) : ℝ :=
    (64 / m ^ 3) * ((ones r : ℝ) - (ones s : ℝ)) ^ 2 +
    4 * m ^ 6 * (if m * Real.sqrt m ≤ |(ones s : ℝ) - N / 2| then (1 : ℝ) else 0)
  have hpt : ∀ s ∈ nonemptyStarts n, ∀ r : State n, err s r ≤ bound s r := by
    intro s hs r
    have hI_ge1 : (1 : ℝ) ≤ (ones s : ℝ) := by
      have h1 : 1 ≤ ones s := (Finset.mem_filter.mp hs).2
      exact_mod_cast h1
    have hI_pos : (0 : ℝ) < (ones s : ℝ) := by linarith
    have hI_le : (ones s : ℝ) ≤ N := by
      have : ones s ≤ Fintype.card (Site n) := Finset.card_le_univ _
      have hc : Fintype.card (Site n) = (n + 3) ^ 2 := by
        simp [Site, Fintype.card_prod, Fintype.card_fin, sq]
      rw [hc] at this; dsimp [N]; exact_mod_cast this
    have hF_le : (ones r : ℝ) ≤ N := by
      have : ones r ≤ Fintype.card (Site n) := Finset.card_le_univ _
      have hc : Fintype.card (Site n) = (n + 3) ^ 2 := by
        simp [Site, Fintype.card_prod, Fintype.card_fin, sq]
      rw [hc] at this; dsimp [N]; exact_mod_cast this
    by_cases hbad : m * Real.sqrt m ≤ |(ones s : ℝ) - N / 2|
    · -- Tail event: `err s r ≤ 4 * m^6`
      have hD_le : |(ones r : ℝ) - (ones s : ℝ)| ≤ N := by
        rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (ones r)]
      have habs : |m * ((ones r : ℝ) / (ones s : ℝ) - 1) - 2 * ((ones r : ℝ) - (ones s : ℝ)) / m| ≤ 2 * m ^ 3 := by
        have h1 : m * ((ones r : ℝ) / (ones s : ℝ) - 1) = m * (((ones r : ℝ) - (ones s : ℝ)) / (ones s : ℝ)) := by
          field_simp [hI_pos.ne']
        have h2 : |m * ((ones r : ℝ) / (ones s : ℝ) - 1)| ≤ m * N := by
          rw [h1, abs_mul, abs_of_pos hm_pos, abs_div, abs_of_pos hI_pos]
          have hdiv : |(ones r : ℝ) - (ones s : ℝ)| / (ones s : ℝ) ≤ N := by
            rw [div_le_iff₀ hI_pos]; nlinarith
          exact mul_le_mul_of_nonneg_left hdiv hm_pos.le
        have h3 : |2 * ((ones r : ℝ) - (ones s : ℝ)) / m| ≤ 2 * N / m := by
          rw [abs_div, abs_mul, abs_of_pos hm_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          exact div_le_div_of_nonneg_right (by linarith) hm_pos.le
        have htri := abs_sub (m * ((ones r : ℝ) / (ones s : ℝ) - 1)) (2 * ((ones r : ℝ) - (ones s : ℝ)) / m)
        have h2Nm : 2 * N / m = 2 * m := by rw [hN_eq]; field_simp [hm_pos.ne']
        rw [h2Nm] at h3
        have hmN : m * N = m ^ 3 := by rw [hN_eq]; ring
        rw [hmN] at h2
        nlinarith [sq_nonneg m]
      have herr_le : err s r ≤ 4 * m ^ 6 := by
        dsimp [err]
        nlinarith [abs_le.mp habs]
      dsimp [bound]
      rw [if_pos hbad, mul_one]
      have hterm1 : 0 ≤ (64 / m ^ 3) * ((ones r : ℝ) - (ones s : ℝ)) ^ 2 := by positivity
      linarith
    · -- Good event: `|I - N/2| < m * √m`, so `I ≥ N / 4 = m^2 / 4`!
      push Not at hbad
      have hI_ge : m ^ 2 / 4 ≤ (ones s : ℝ) := by
        have hlo := (abs_lt.mp hbad).1
        rw [hN_eq] at hlo hsqrt_le
        linarith
      have hident : m * ((ones r : ℝ) / (ones s : ℝ) - 1) - 2 * ((ones r : ℝ) - (ones s : ℝ)) / m =
          (-2 * ((ones r : ℝ) - (ones s : ℝ)) * ((ones s : ℝ) - N / 2)) / (m * (ones s : ℝ)) := by
        rw [hN_eq]; field_simp [hI_pos.ne', hm_pos.ne']; ring
      have habs : |m * ((ones r : ℝ) / (ones s : ℝ) - 1) - 2 * ((ones r : ℝ) - (ones s : ℝ)) / m| ≤
          (8 / (m * Real.sqrt m)) * |(ones r : ℝ) - (ones s : ℝ)| := by
        rw [hident, abs_div, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_pos (mul_pos hm_pos hI_pos)]
        have hdenom : m ^ 3 / 4 ≤ m * (ones s : ℝ) := by nlinarith
        have hnum : 2 * |(ones r : ℝ) - (ones s : ℝ)| * |(ones s : ℝ) - N / 2| ≤
            2 * |(ones r : ℝ) - (ones s : ℝ)| * (m * Real.sqrt m) :=
          mul_le_mul_of_nonneg_left hbad.le (by positivity)
        have hdiv : (2 * |(ones r : ℝ) - (ones s : ℝ)| * |(ones s : ℝ) - N / 2|) / (m * (ones s : ℝ)) ≤
            (2 * |(ones r : ℝ) - (ones s : ℝ)| * (m * Real.sqrt m)) / (m ^ 3 / 4) := by
          exact div_le_div₀ (by positivity) hnum (by positivity) hdenom
        refine hdiv.trans_eq ?_
        have hsq_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
        have hsq : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt hm_pos.le
        field_simp [hm_pos.ne', hsq_pos.ne']
        nlinarith
      have herr_le : err s r ≤ (64 / m ^ 3) * ((ones r : ℝ) - (ones s : ℝ)) ^ 2 := by
        dsimp [err]
        have hsq : (m * ((ones r : ℝ) / (ones s : ℝ) - 1) - 2 * ((ones r : ℝ) - (ones s : ℝ)) / m) ^ 2 ≤
            ((8 / (m * Real.sqrt m)) * |(ones r : ℝ) - (ones s : ℝ)|) ^ 2 := by
          nlinarith [abs_le.mp habs]
        have hsq_rhs : ((8 / (m * Real.sqrt m)) * |(ones r : ℝ) - (ones s : ℝ)|) ^ 2 =
            (64 / m ^ 3) * ((ones r : ℝ) - (ones s : ℝ)) ^ 2 := by
          rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hm_pos.le, sq_abs]
          field_simp [hm_pos.ne']; ring
        rw [hsq_rhs] at hsq
        exact hsq
      dsimp [bound]
      have hterm2 : 0 ≤ 4 * m ^ 6 * (if m * Real.sqrt m ≤ |(ones s : ℝ) - N / 2| then (1 : ℝ) else 0) := by
        split_ifs <;> positivity
      linarith
  -- Average over `ratioExp n`, bound by `2 * torusExp n bound`, and apply `hvar` + `hoeffding_ones_sqrt`!
  have h1 : ratioExp n err ≤ ratioExp n bound := ratioExp_mono n hpt
  have h2 : ratioExp n bound ≤ 2 * torusExp n bound :=
    ratioExp_le_two_mul_torusExp n bound (fun s r => by
      dsimp [bound]; split_ifs <;> positivity)
  have htor_bound : torusExp n bound ≤ (64 * M_var) * (1 / m) + 8 * m ^ 6 * Real.exp (-2 * m) := by
    dsimp [bound]
    rw [torusExp_add]
    have hpart1 : torusExp n (fun s r => (64 / m ^ 3) * ((ones r : ℝ) - (ones s : ℝ)) ^ 2) ≤
        (64 * M_var) * (1 / m) := by
      have hpull : torusExp n (fun s r => (64 / m ^ 3) * ((ones r : ℝ) - (ones s : ℝ)) ^ 2) =
          (64 / m ^ 3) * torusExp n (fun s r => ((ones r : ℝ) - (ones s : ℝ)) ^ 2) := by
        unfold torusExp
        have hinner : ∀ s : State n,
            ∑ r : State n, (run ((n + 3) ^ 2) s r).toReal * ((64 / m ^ 3) * ((ones r : ℝ) - (ones s : ℝ)) ^ 2) =
            (64 / m ^ 3) * ∑ r : State n, (run ((n + 3) ^ 2) s r).toReal * ((ones r : ℝ) - (ones s : ℝ)) ^ 2 :=
          fun s => by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _; ring
        simp_rw [hinner, ← Finset.mul_sum]; ring
      rw [hpull]
      have hD_var : torusExp n (fun s r => ((ones r : ℝ) - (ones s : ℝ)) ^ 2) ≤ M_var * m ^ 2 := by
        have hrew : (fun s r : State n => ((ones r : ℝ) - (ones s : ℝ)) ^ 2) =
            (fun s r : State n => (∑ v : Site n, obsDiff (s v) (r v)) ^ 2) := by
          ext s r; rw [sum_obsDiff_eq]
        rw [hrew]
        have hv := hvar n Finset.univ
        have hcard : ((Finset.univ : Finset (Site n)).card : ℝ) = m ^ 2 := by
          simp [Site, m, Fintype.card_prod, Fintype.card_fin, sq]
        rwa [hcard] at hv
      calc (64 / m ^ 3) * torusExp n (fun s r => ((ones r : ℝ) - (ones s : ℝ)) ^ 2)
          ≤ (64 / m ^ 3) * (M_var * m ^ 2) := mul_le_mul_of_nonneg_left hD_var (by positivity)
        _ = (64 * M_var) * (1 / m) := by field_simp [hm_pos.ne']
    have hpart2 : torusExp n (fun s _ =>
        4 * m ^ 6 * (if m * Real.sqrt m ≤ |(ones s : ℝ) - N / 2| then (1 : ℝ) else 0)) ≤
        8 * m ^ 6 * Real.exp (-2 * m) := by
      have hrun_sum : ∀ s : State n, ∑ r : State n, (run ((n + 3) ^ 2) s r).toReal = 1 := by
        intro s
        have hts := (run ((n + 3) ^ 2) s).tsum_coe
        rw [tsum_fintype] at hts
        rw [← ENNReal.toReal_sum (fun r _ => PMF.apply_ne_top _ r), hts, ENNReal.toReal_one]
      have hsimpl : torusExp n (fun s _ =>
          4 * m ^ 6 * (if m * Real.sqrt m ≤ |(ones s : ℝ) - N / 2| then (1 : ℝ) else 0)) =
          4 * m ^ 6 * ((Fintype.card (State n) : ℝ)⁻¹ *
            ∑ s : State n, (if m * Real.sqrt m ≤ |(ones s : ℝ) - N / 2| then (1 : ℝ) else 0)) := by
        unfold torusExp
        have hinner : ∀ s : State n,
            ∑ r : State n, (run ((n + 3) ^ 2) s r).toReal *
              (4 * m ^ 6 * (if m * Real.sqrt m ≤ |(ones s : ℝ) - N / 2| then (1 : ℝ) else 0)) =
            4 * m ^ 6 * (if m * Real.sqrt m ≤ |(ones s : ℝ) - N / 2| then (1 : ℝ) else 0) :=
          fun s => by rw [← Finset.sum_mul, hrun_sum s, one_mul]
        simp_rw [hinner, ← Finset.mul_sum]; ring
      rw [hsimpl]
      have hhoef := hoeffding_ones_sqrt n
      calc 4 * m ^ 6 * ((Fintype.card (State n) : ℝ)⁻¹ *
              ∑ s : State n, (if m * Real.sqrt m ≤ |(ones s : ℝ) - N / 2| then (1 : ℝ) else 0))
          ≤ 4 * m ^ 6 * (2 * Real.exp (-2 * m)) :=
            mul_le_mul_of_nonneg_left (by simpa [m, N] using hhoef) (by positivity)
        _ = 8 * m ^ 6 * Real.exp (-2 * m) := by ring
    linarith
  calc ratioExp n err ≤ 2 * torusExp n bound := h1.trans h2
    _ ≤ 2 * ((64 * M_var) * (1 / m) + 8 * m ^ 6 * Real.exp (-2 * m)) := by linarith
    _ = (128 * M_var) * (1 / m) + 16 * m ^ 6 * Real.exp (-2 * m) := by ring

/-! ## 3. Asymptotic mean, standard deviation, and standardized `L^2` transfer for `ratioLaw` -/

lemma card_state_inv_mul_pow_tendsto (k : ℕ) :
    Tendsto (fun n : ℕ => ((n + 3 : ℝ) ^ k) / (Fintype.card (State n) : ℝ)) atTop (𝓝 0) := by
  have hm_atTop : Tendsto (fun n : ℕ => (n + 3 : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hinv_m : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 3 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hm_atTop
  -- For `n` large, `(n + 3)^2 ≥ (k + 1) * (n + 3)`, and `2^r ≥ r`! Even simpler:
  -- `2^((n+3)^2) ≥ 2^(n+3) ≥ (n+3)^(k+1) / ...` — use `tendsto_pow_const_div_const_pow_of_one_lt`!
  have h2pow : Tendsto (fun n : ℕ => ((n + 3 : ℝ) ^ k) / (2 : ℝ) ^ (n + 3)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun m : ℕ => (m : ℝ) ^ k / (2 : ℝ) ^ m) atTop (𝓝 0) :=
      tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1 : ℝ) < 2)
    exact (h0.comp (tendsto_add_atTop_nat 3)).congr (fun n => by dsimp [Function.comp]; push_cast; rfl)
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) h2pow
  have hcard : (Fintype.card (State n) : ℝ) = (2 : ℝ) ^ ((n + 3) ^ 2) := by
    have h : Fintype.card (State n) = 2 ^ ((n + 3) ^ 2) := by
      simp [State, Site, Fintype.card_bool, Fintype.card_prod, Fintype.card_fin, sq]
    rw [h]; push_cast; rfl
  rw [hcard]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by nlinarith : n + 3 ≤ (n + 3) ^ 2)

lemma ratioExp_sqrt_abs_sub_le (n : ℕ) (X Z : State n → State n → ℝ) :
    |Real.sqrt (ratioExp n (fun s r => (X s r) ^ 2)) -
     Real.sqrt (ratioExp n (fun s r => (Z s r) ^ 2))| ≤
    Real.sqrt (ratioExp n (fun s r => (X s r - Z s r) ^ 2)) := by
  have htri : ∀ A B : State n → State n → ℝ,
      Real.sqrt (ratioExp n (fun s r => (A s r) ^ 2)) ≤
      Real.sqrt (ratioExp n (fun s r => (B s r) ^ 2)) +
      Real.sqrt (ratioExp n (fun s r => (A s r - B s r) ^ 2)) := by
    intro A B
    have hexp : ratioExp n (fun s r => (A s r) ^ 2) =
        ratioExp n (fun s r => (B s r) ^ 2) +
        2 * ratioExp n (fun s r => B s r * (A s r - B s r)) +
        ratioExp n (fun s r => (A s r - B s r) ^ 2) := by
      have hpt : (fun s r => (A s r) ^ 2) =
          (fun s r => (B s r) ^ 2 + 2 * (B s r * (A s r - B s r)) + (A s r - B s r) ^ 2) := by
        ext s r; ring
      rw [hpt, ratioExp_add, ratioExp_add, ratioExp_const_mul]
    have hcs := (abs_le.mp (ratioExp_cauchy_schwarz n B (fun s r => A s r - B s r))).2
    have hsq_le : ratioExp n (fun s r => (A s r) ^ 2) ≤
        (Real.sqrt (ratioExp n (fun s r => (B s r) ^ 2)) +
         Real.sqrt (ratioExp n (fun s r => (A s r - B s r) ^ 2))) ^ 2 := by
      have h1 := Real.sq_sqrt (ratioExp_nonneg n (fun s r => (B s r) ^ 2) (fun _ _ => sq_nonneg _))
      have h2 := Real.sq_sqrt (ratioExp_nonneg n (fun s r => (A s r - B s r) ^ 2) (fun _ _ => sq_nonneg _))
      rw [hexp]; nlinarith
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq_le⟩
  rw [abs_le]
  constructor
  · have h := htri Z X
    have hsym : (fun s r => (Z s r - X s r) ^ 2) = (fun s r => (X s r - Z s r) ^ 2) := by
      ext s r; ring
    rw [hsym] at h; linarith
  · linarith [htri X Z]

/-! ## 4. `H1` for `ratioLaw` and Combined `H1_both` -/

/-- **`H1` FOR `ratioLaw`**: 4-block characteristic function subdivision for standardized `ratioLaw n`! -/
theorem H1_ratioLaw (hloc : LocalApproxSpec) :
    let ν := fun n =>
      let μ := ratioLaw n
      let m := ∫ y : ℝ, y ∂μ
      let σ := Real.sqrt (∫ y : ℝ, (y - m) ^ 2 ∂μ)
      μ.map (fun y : ℝ => (y - m) / σ)
    ∀ t : ℝ, Tendsto (fun n =>
      MeasureTheory.charFun (ν n) t -
      (MeasureTheory.charFun (ν (n / 2)) (t / 2)) ^ 4) atTop (𝓝 0) := by
  intro ν t
  -- Apply `four_block_charFun_tendsto` to `obsDiff`!
  have hlb_D : ∀ n : ℕ, 3 ≤ n →
      (1 / (2 : ℝ) ^ 46) * ((n + 3 : ℝ) ^ 2) ≤
        torusExp n (fun s r => (∑ v : Site n, obsDiff (s v) (r v)) ^ 2) := by
    intro n hn
    have hrew : (fun s r : State n => (∑ v : Site n, obsDiff (s v) (r v)) ^ 2) =
        (fun s r : State n => ((ones r : ℝ) - (ones s : ℝ)) ^ 2) := by
      ext s r; rw [sum_obsDiff_eq]
    rw [hrew]
    exact variance_diff_lower_bound n hn
  obtain ⟨τ, hτ, hσD_lim, hD_four⟩ := four_block_charFun_tendsto hloc obsDiff obsDiff_bd obsDiff_anti
    (by positivity : (0 : ℝ) < 1 / (2 : ℝ) ^ 46) hlb_D
  let D (n : ℕ) (s r : State n) : ℝ := (ones r : ℝ) - (ones s : ℝ)
  let σD (n : ℕ) : ℝ := Real.sqrt (torusExp n (fun s r => (D n s r) ^ 2))
  have hD_eq : ∀ n s r, ∑ v : Site n, obsDiff (s v) (r v) = D n s r := sum_obsDiff_eq
  -- Set up `X n := m * (R - 1)` and `Z n := 2 * D / m`
  let X (n : ℕ) (s r : State n) : ℝ := (n + 3 : ℝ) * ((ones r : ℝ) / (ones s : ℝ) - 1)
  let Z (n : ℕ) (s r : State n) : ℝ := 2 * D n s r / (n + 3 : ℝ)
  have hXZ_L2 : Tendsto (fun n => ratioExp n (fun s r => (X n s r - Z n s r) ^ 2)) atTop (𝓝 0) :=
    ratio_L2_linearization hloc
  -- 1. `ratioExp n (Z n) → 0`
  have hEZ : Tendsto (fun n => ratioExp n (Z n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound : Tendsto (fun n : ℕ => 4 * ((n + 3 : ℝ) ^ 1 / (Fintype.card (State n) : ℝ)))
        atTop (𝓝 0) := by simpa using (card_state_inv_mul_pow_tendsto 1).const_mul 4
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hbound
    rw [Real.norm_eq_abs]
    have htor0 : torusExp n (Z n) = 0 := by
      have hpull : torusExp n (Z n) = (2 / (n + 3 : ℝ)) * torusExp n (fun s r => D n s r) := by
        unfold torusExp Z D
        have hinner : ∀ s : State n,
            ∑ r : State n, (run ((n + 3) ^ 2) s r).toReal * (2 * ((ones r : ℝ) - (ones s : ℝ)) / (n + 3 : ℝ)) =
            (2 / (n + 3 : ℝ)) * ∑ r : State n, (run ((n + 3) ^ 2) s r).toReal * ((ones r : ℝ) - (ones s : ℝ)) :=
          fun s => by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _; ring
        simp_rw [hinner, ← Finset.mul_sum]; ring
      rw [hpull, torusExp_diff_eq_zero, mul_zero]
    have hbd_Z : ∀ s r : State n, |Z n s r| ≤ 2 * (n + 3 : ℝ) := by
      intro s r
      have hN : (Fintype.card (Site n) : ℝ) = (n + 3 : ℝ) ^ 2 := by
        simp [Site, Fintype.card_prod, Fintype.card_fin, sq]
      have h1 : (ones s : ℝ) ≤ (n + 3 : ℝ) ^ 2 := by
        rw [← hN]; exact_mod_cast Finset.card_le_univ _
      have h2 : (ones r : ℝ) ≤ (n + 3 : ℝ) ^ 2 := by
        rw [← hN]; exact_mod_cast Finset.card_le_univ _
      have hD_le : |D n s r| ≤ (n + 3 : ℝ) ^ 2 := by
        dsimp [D]; rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (ones s), Nat.cast_nonneg (α := ℝ) (ones r)]
      dsimp [Z]
      have hm_pos : (0 : ℝ) < (n + 3 : ℝ) := by positivity
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hm_pos]
      calc 2 * |D n s r| / (n + 3 : ℝ) ≤ 2 * (n + 3 : ℝ) ^ 2 / (n + 3 : ℝ) := by gcongr
        _ = 2 * (n + 3 : ℝ) := by field_simp [hm_pos.ne']
    have hdiff := abs_ratioExp_sub_torusExp_le n (Z n) (by positivity) hbd_Z
    rw [htor0, sub_zero] at hdiff
    refine hdiff.trans_eq ?_; ring
  -- 2. `ratioExp n (X n) → 0`
  have hEX : Tendsto (fun n => ratioExp n (X n)) atTop (𝓝 0) := by
    have hdiff_lim : Tendsto (fun n => ratioExp n (fun s r => X n s r - Z n s r)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hsq := (Real.continuous_sqrt.tendsto 0).comp hXZ_L2
      rw [Real.sqrt_zero] at hsq
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hsq
      rw [Real.norm_eq_abs]
      have hcs := ratioExp_cauchy_schwarz n (fun _ _ => 1) (fun s r => X n s r - Z n s r)
      simp only [one_mul, one_pow] at hcs
      rw [ratioExp_const, Real.sqrt_one, one_mul] at hcs
      exact hcs
    have hsum := hEZ.add hdiff_lim
    rw [add_zero] at hsum
    refine hsum.congr (fun n => ?_)
    rw [← ratioExp_add]
    congr 1; ext s r; ring
  -- 3. `ratioExp n ((Z n)^2) → 4 * τ^2`
  have hEZ2 : Tendsto (fun n => ratioExp n (fun s r => (Z n s r) ^ 2)) atTop (𝓝 (4 * τ ^ 2)) := by
    have htor_Z2 : Tendsto (fun n => torusExp n (fun s r => (Z n s r) ^ 2)) atTop (𝓝 (4 * τ ^ 2)) := by
      have hsq : Tendsto (fun n => (σD n / (n + 3 : ℝ)) ^ 2) atTop (𝓝 (τ ^ 2)) := by
        have h1 : Tendsto (fun n => σD n / (n + 3 : ℝ)) atTop (𝓝 τ) := by
          refine hσD_lim.congr (fun n => ?_)
          dsimp only [σD]; simp_rw [hD_eq]
        simpa [sq] using h1.mul h1
      have h4 := hsq.const_mul 4
      refine h4.congr (fun n => ?_)
      have hm_pos : (0 : ℝ) < (n + 3 : ℝ) := by positivity
      have hnn : 0 ≤ torusExp n (fun s r => (D n s r) ^ 2) := by
        unfold torusExp
        exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
          (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
            mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))))
      rw [div_pow, Real.sq_sqrt hnn]
      unfold torusExp Z
      have hinner : ∀ s : State n,
          ∑ r : State n, (run ((n + 3) ^ 2) s r).toReal * (2 * D n s r / (n + 3 : ℝ)) ^ 2 =
          (4 / (n + 3 : ℝ) ^ 2) * ∑ r : State n, (run ((n + 3) ^ 2) s r).toReal * (D n s r) ^ 2 :=
        fun s => by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _
          field_simp [hm_pos.ne']; ring
      simp_rw [hinner, ← Finset.mul_sum]; ring
    have hdiff_Z2 : Tendsto (fun n =>
        ratioExp n (fun s r => (Z n s r) ^ 2) - torusExp n (fun s r => (Z n s r) ^ 2)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hbound : Tendsto (fun n : ℕ => 8 * ((n + 3 : ℝ) ^ 2 / (Fintype.card (State n) : ℝ)))
          atTop (𝓝 0) := by simpa using (card_state_inv_mul_pow_tendsto 2).const_mul 8
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hbound
      rw [Real.norm_eq_abs]
      have hbd_Z2 : ∀ s r : State n, |(Z n s r) ^ 2| ≤ 4 * (n + 3 : ℝ) ^ 2 := by
        intro s r
        rw [abs_of_nonneg (sq_nonneg _)]
        have hN : (Fintype.card (Site n) : ℝ) = (n + 3 : ℝ) ^ 2 := by
          simp [Site, Fintype.card_prod, Fintype.card_fin, sq]
        have h1 : (ones s : ℝ) ≤ (n + 3 : ℝ) ^ 2 := by rw [← hN]; exact_mod_cast Finset.card_le_univ _
        have h2 : (ones r : ℝ) ≤ (n + 3 : ℝ) ^ 2 := by rw [← hN]; exact_mod_cast Finset.card_le_univ _
        have hD_le : |D n s r| ≤ (n + 3 : ℝ) ^ 2 := by
          dsimp [D]; rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (ones s), Nat.cast_nonneg (α := ℝ) (ones r)]
        have hD2 : (D n s r) ^ 2 ≤ (n + 3 : ℝ) ^ 4 := by
          nlinarith [abs_le.mp hD_le]
        dsimp [Z]
        have hm_pos : (0 : ℝ) < (n + 3 : ℝ) := by positivity
        rw [div_pow, mul_pow]
        calc 2 ^ 2 * (D n s r) ^ 2 / (n + 3 : ℝ) ^ 2
            ≤ 4 * (n + 3 : ℝ) ^ 4 / (n + 3 : ℝ) ^ 2 := by gcongr; norm_num
          _ = 4 * (n + 3 : ℝ) ^ 2 := by field_simp [hm_pos.ne']
      refine (abs_ratioExp_sub_torusExp_le n _ (by positivity) hbd_Z2).trans_eq ?_; ring
    have hsum := htor_Z2.add hdiff_Z2
    rw [add_zero] at hsum
    exact hsum.congr (fun n => by ring)
  -- 4. `m * σ_R → 2 * τ > 0`
  let μR (n : ℕ) : ℝ := ∫ y : ℝ, y ∂ratioLaw n
  let σR (n : ℕ) : ℝ := Real.sqrt (∫ y : ℝ, (y - μR n) ^ 2 ∂ratioLaw n)
  have hEX_eq : ∀ n : ℕ, ratioExp n (X n) = (n + 3 : ℝ) * (μR n - 1) := by
    intro n
    have hμ : μR n = ratioExp n (fun s r => (ones r : ℝ) / (ones s : ℝ)) := by
      dsimp [μR]; rw [integral_ratioLaw]; rfl
    rw [hμ]
    dsimp [X]
    rw [ratioExp_const_mul, ratioExp_sub, ratioExp_const]
  have hVarR_eq : ∀ n : ℕ, ((n : ℝ) + 3) ^ 2 * (∫ y : ℝ, (y - μR n) ^ 2 ∂ratioLaw n) =
      ratioExp n (fun s r => (X n s r) ^ 2) - (ratioExp n (X n)) ^ 2 := by
    intro n
    have h1 : ((n : ℝ) + 3) ^ 2 * (∫ y : ℝ, (y - μR n) ^ 2 ∂ratioLaw n) =
        ratioExp n (fun s r => (X n s r - ratioExp n (X n)) ^ 2) := by
      rw [integral_ratioLaw]
      change ((n : ℝ) + 3) ^ 2 * ratioExp n (fun s r => ((ones r : ℝ) / (ones s : ℝ) - μR n) ^ 2) = _
      rw [← ratioExp_const_mul]
      congr 1; ext s r
      rw [hEX_eq n]; dsimp [X]; ring
    rw [h1]
    have hexp : (fun s r => (X n s r - ratioExp n (X n)) ^ 2) =
        (fun s r => (X n s r) ^ 2 - 2 * ratioExp n (X n) * X n s r + (ratioExp n (X n)) ^ 2) := by
      ext s r; ring
    rw [hexp, ratioExp_add, ratioExp_sub, ratioExp_const]
    have hmid : ratioExp n (fun s r => 2 * ratioExp n (X n) * X n s r) =
        (2 * ratioExp n (X n)) * ratioExp n (X n) := ratioExp_const_mul n _ _
    rw [hmid]; ring
  have hEX2_lim : Tendsto (fun n : ℕ => ratioExp n (fun s r => (X n s r) ^ 2)) atTop (𝓝 (4 * τ ^ 2)) := by
    have hsqrtZ : Tendsto (fun n : ℕ => Real.sqrt (ratioExp n (fun s r => (Z n s r) ^ 2)))
        atTop (𝓝 (2 * τ)) := by
      have h1 := (Real.continuous_sqrt.tendsto (4 * τ ^ 2)).comp hEZ2
      have h2 : Real.sqrt (4 * τ ^ 2) = 2 * τ := by
        rw [show 4 * τ ^ 2 = (2 * τ) ^ 2 by ring, Real.sqrt_sq (by positivity)]
      rwa [h2] at h1
    have hsqrtDiff : Tendsto (fun n : ℕ =>
        Real.sqrt (ratioExp n (fun s r => (X n s r) ^ 2)) -
        Real.sqrt (ratioExp n (fun s r => (Z n s r) ^ 2))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hsq := (Real.continuous_sqrt.tendsto 0).comp hXZ_L2
      rw [Real.sqrt_zero] at hsq
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hsq
      rw [Real.norm_eq_abs]
      exact ratioExp_sqrt_abs_sub_le n (X n) (Z n)
    have hsqrtX : Tendsto (fun n : ℕ => Real.sqrt (ratioExp n (fun s r => (X n s r) ^ 2)))
        atTop (𝓝 (2 * τ)) := by
      have hsum := hsqrtZ.add hsqrtDiff
      rw [add_zero] at hsum
      exact hsum.congr (fun n => by ring)
    have hsqX := hsqrtX.mul hsqrtX
    have h4τ : (2 * τ) * (2 * τ) = 4 * τ ^ 2 := by ring
    rw [h4τ] at hsqX
    refine hsqX.congr (fun n => ?_)
    exact Real.mul_self_sqrt (ratioExp_nonneg n _ (fun _ _ => sq_nonneg _))
  have hmσR_lim : Tendsto (fun n : ℕ => ((n : ℝ) + 3) * σR n) atTop (𝓝 (2 * τ)) := by
    have hvar_lim : Tendsto (fun n : ℕ =>
        ((n : ℝ) + 3) ^ 2 * (∫ y : ℝ, (y - μR n) ^ 2 ∂ratioLaw n)) atTop (𝓝 (4 * τ ^ 2)) := by
      have hsub := hEX2_lim.sub (by simpa using hEX.pow 2)
      rw [sub_zero] at hsub
      exact hsub.congr (fun n => (hVarR_eq n).symm)
    have h1 := (Real.continuous_sqrt.tendsto (4 * τ ^ 2)).comp hvar_lim
    have h2 : Real.sqrt (4 * τ ^ 2) = 2 * τ := by
      rw [show 4 * τ ^ 2 = (2 * τ) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    rw [h2] at h1
    refine h1.congr (fun n => ?_)
    dsimp [σR]
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 3))]
  -- 5. Standardized `L^2` distance `ratioExp n (((R - μR)/σR - D/(τ*m))^2) → 0`
  have hstd_L2 : Tendsto (fun n : ℕ =>
      ratioExp n (fun s r =>
        (((ones r : ℝ) / (ones s : ℝ) - μR n) / σR n - D n s r / (τ * ((n : ℝ) + 3))) ^ 2))
      atTop (𝓝 0) := by
    have hmσ_pos_ev : ∀ᶠ n : ℕ in atTop, 0 < ((n : ℝ) + 3) * σR n :=
      hmσR_lim.eventually (lt_mem_nhds (by positivity : (0 : ℝ) < 2 * τ))
    have hinv_mσ : Tendsto (fun n : ℕ => 1 / (((n : ℝ) + 3) * σR n)) atTop (𝓝 (1 / (2 * τ))) :=
      tendsto_const_nhds.div hmσR_lim (by positivity)
    have hT1 : Tendsto (fun n : ℕ =>
        (1 / (((n : ℝ) + 3) * σR n)) ^ 2 * ratioExp n (fun s r => (X n s r - Z n s r) ^ 2))
        atTop (𝓝 0) := by
      simpa using (hinv_mσ.pow 2).mul hXZ_L2
    have hT2 : Tendsto (fun n : ℕ =>
        (1 / (((n : ℝ) + 3) * σR n)) ^ 2 * (ratioExp n (X n)) ^ 2) atTop (𝓝 0) := by
      simpa using (hinv_mσ.pow 2).mul (hEX.pow 2)
    have hT3 : Tendsto (fun n : ℕ =>
        (1 / (((n : ℝ) + 3) * σR n) - 1 / (2 * τ)) ^ 2 *
          ratioExp n (fun s r => (Z n s r) ^ 2)) atTop (𝓝 0) := by
      have hdiff0 : Tendsto (fun n : ℕ => (1 / (((n : ℝ) + 3) * σR n) - 1 / (2 * τ)) ^ 2) atTop (𝓝 0) := by
        have h1 := hinv_mσ.sub (tendsto_const_nhds (x := 1 / (2 * τ)))
        rw [sub_self] at h1
        simpa using h1.pow 2
      simpa using hdiff0.mul hEZ2
    have hsum3 : Tendsto (fun n : ℕ =>
        3 * ((1 / (((n : ℝ) + 3) * σR n)) ^ 2 * ratioExp n (fun s r => (X n s r - Z n s r) ^ 2) +
             (1 / (((n : ℝ) + 3) * σR n)) ^ 2 * (ratioExp n (X n)) ^ 2 +
             (1 / (((n : ℝ) + 3) * σR n) - 1 / (2 * τ)) ^ 2 *
               ratioExp n (fun s r => (Z n s r) ^ 2))) atTop (𝓝 0) := by
      simpa using ((hT1.add hT2).add hT3).const_mul 3
    refine squeeze_zero'
      (Eventually.of_forall (fun n => ratioExp_nonneg n _ (fun _ _ => sq_nonneg _))) ?_ hsum3
    filter_upwards [hmσ_pos_ev] with n hmσ_pos
    have hm_pos : (0 : ℝ) < (n + 3 : ℝ) := by positivity
    have hσR_pos : 0 < σR n := by nlinarith
    have hpt : ∀ s ∈ nonemptyStarts n, ∀ r : State n,
        (((ones r : ℝ) / (ones s : ℝ) - μR n) / σR n - D n s r / (τ * (n + 3 : ℝ))) ^ 2 ≤
        3 * ((1 / ((n + 3 : ℝ) * σR n)) ^ 2 * (X n s r - Z n s r) ^ 2 +
             (1 / ((n + 3 : ℝ) * σR n)) ^ 2 * (ratioExp n (X n)) ^ 2 +
             (1 / ((n + 3 : ℝ) * σR n) - 1 / (2 * τ)) ^ 2 * (Z n s r) ^ 2) := by
      intro s _ r
      have hsplit : ((ones r : ℝ) / (ones s : ℝ) - μR n) / σR n - D n s r / (τ * (n + 3 : ℝ)) =
          (1 / ((n + 3 : ℝ) * σR n)) * (X n s r - Z n s r) +
          (-(1 / ((n + 3 : ℝ) * σR n)) * ratioExp n (X n)) +
          (1 / ((n + 3 : ℝ) * σR n) - 1 / (2 * τ)) * Z n s r := by
        rw [hEX_eq n]; dsimp [X, Z]
        field_simp [hm_pos.ne', hσR_pos.ne', hτ.ne']; ring
      rw [hsplit]
      set a := (1 / ((n + 3 : ℝ) * σR n)) * (X n s r - Z n s r)
      set b := -(1 / ((n + 3 : ℝ) * σR n)) * ratioExp n (X n)
      set c := (1 / ((n + 3 : ℝ) * σR n) - 1 / (2 * τ)) * Z n s r
      have h3 : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
        nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
      refine h3.trans_eq ?_
      dsimp [a, b, c]; ring
    refine (ratioExp_mono n hpt).trans_eq ?_
    simp only [ratioExp_const_mul, ratioExp_add, ratioExp_const]
  -- 6. Characteristic function transfer: `charFun (ν n) u - torusCharFun n (D / σD n) u → 0`
  have hcf_transfer : ∀ u : ℝ, Tendsto (fun n =>
      MeasureTheory.charFun (ν n) u -
      torusCharFun n (fun s r => D n s r / σD n) u) atTop (𝓝 0) := by
    intro u
    -- Part A: `ratioCharFun n ((R - μR)/σR) u - ratioCharFun n (D / (τ*m)) u → 0`
    have hA : Tendsto (fun n =>
        ratioCharFun n (fun s r => ((ones r : ℝ) / (ones s : ℝ) - μR n) / σR n) u -
        ratioCharFun n (fun s r => D n s r / (τ * (n + 3 : ℝ))) u) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hsq := ((Real.continuous_sqrt.tendsto 0).comp hstd_L2).const_mul |u|
      rw [Real.sqrt_zero, mul_zero] at hsq
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hsq
      exact norm_ratioCharFun_sub_le_L2 n _ _ u
    -- Part B: `ratioCharFun n (D / (τ*m)) u - torusCharFun n (D / (τ*m)) u → 0`
    have hB : Tendsto (fun n =>
        ratioCharFun n (fun s r => D n s r / (τ * (n + 3 : ℝ))) u -
        torusCharFun n (fun s r => D n s r / (τ * (n + 3 : ℝ))) u) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hbd : Tendsto (fun n : ℕ => 2 * ((n + 3 : ℝ) ^ 0 / (Fintype.card (State n) : ℝ)))
          atTop (𝓝 0) := by simpa using (card_state_inv_mul_pow_tendsto 0).const_mul 2
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hbd
      refine (norm_ratioCharFun_sub_torusCharFun_le n _ u).trans_eq ?_; ring
    -- Part C: `torusCharFun n (D / (τ*m)) u - torusCharFun n (D / σD n) u → 0`
    have hC : Tendsto (fun n =>
        torusCharFun n (fun s r => D n s r / (τ * (n + 3 : ℝ))) u -
        torusCharFun n (fun s r => D n s r / σD n) u) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hratio : Tendsto (fun n : ℕ => |u| * |σD n / (τ * (n + 3 : ℝ)) - 1|) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ => σD n / (τ * (n + 3 : ℝ))) atTop (𝓝 1) := by
          have hσ' : Tendsto (fun n => σD n / (n + 3 : ℝ)) atTop (𝓝 τ) :=
            hσD_lim.congr (fun n => by dsimp only [σD]; simp_rw [hD_eq])
          have hdiv := hσ'.div_const τ
          rw [div_self hτ.ne'] at hdiv
          exact hdiv.congr (fun n => by rw [div_div, mul_comm (n + 3 : ℝ) τ])
        have h2 := (h1.sub (tendsto_const_nhds (x := (1 : ℝ)))).abs
        rw [sub_self, abs_zero] at h2
        simpa using h2.const_mul |u|
      refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hratio
      filter_upwards [eventually_ge_atTop 3] with n hn
      have hvar_pos : 0 < torusExp n (fun s r => (D n s r) ^ 2) :=
        lt_of_lt_of_le (by positivity) (variance_diff_lower_bound n hn)
      have hσ_pos : 0 < σD n := Real.sqrt_pos.mpr hvar_pos
      have hm_pos : (0 : ℝ) < (n + 3 : ℝ) := by positivity
      refine (norm_torusCharFun_sub_le_L2 n _ _ u).trans_eq ?_
      have hsq_eq : torusExp n (fun s r => (D n s r / (τ * (n + 3 : ℝ)) - D n s r / σD n) ^ 2) =
          (σD n / (τ * (n + 3 : ℝ)) - 1) ^ 2 := by
        have hpt : ∀ s r : State n,
            (D n s r / (τ * (n + 3 : ℝ)) - D n s r / σD n) ^ 2 =
            ((σD n / (τ * (n + 3 : ℝ)) - 1) ^ 2 / (σD n) ^ 2) * (D n s r) ^ 2 := fun s r => by
          have hlin : D n s r / (τ * (n + 3 : ℝ)) - D n s r / σD n =
              ((σD n / (τ * (n + 3 : ℝ)) - 1) / σD n) * D n s r := by
            field_simp [hσ_pos.ne', hτ.ne', hm_pos.ne']
          rw [hlin, mul_pow, div_pow]
        simp_rw [hpt]
        have hpull : torusExp n (fun s r => ((σD n / (τ * (n + 3 : ℝ)) - 1) ^ 2 / (σD n) ^ 2) * (D n s r) ^ 2) =
            ((σD n / (τ * (n + 3 : ℝ)) - 1) ^ 2 / (σD n) ^ 2) * torusExp n (fun s r => (D n s r) ^ 2) := by
          unfold torusExp
          have hi : ∀ s : State n,
              ∑ r : State n, (run ((n + 3) ^ 2) s r).toReal *
                (((σD n / (τ * (n + 3 : ℝ)) - 1) ^ 2 / (σD n) ^ 2) * (D n s r) ^ 2) =
              ((σD n / (τ * (n + 3 : ℝ)) - 1) ^ 2 / (σD n) ^ 2) *
                ∑ r : State n, (run ((n + 3) ^ 2) s r).toReal * (D n s r) ^ 2 := fun s => by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _; ring
          simp_rw [hi, ← Finset.mul_sum]; ring
        rw [hpull, ← Real.sq_sqrt hvar_pos.le, div_mul_cancel₀ _ (pow_ne_zero 2 hσ_pos.ne')]
      rw [hsq_eq, Real.sqrt_sq_eq_abs]
    have hsum := (hA.add hB).add hC
    simp only [add_zero] at hsum
    refine hsum.congr (fun n => ?_)
    have hcf : MeasureTheory.charFun (ν n) u =
        ratioCharFun n (fun s r => ((ones r : ℝ) / (ones s : ℝ) - μR n) / σR n) u :=
      charFun_ratioLaw_map n _ (by fun_prop) u
    rw [hcf]; ring
  -- 7. Combine `hcf_transfer` at `n` and `n/2` with `hD_four`!
  have hdiv2 : Tendsto (fun n : ℕ => n / 2) atTop atTop :=
    Filter.tendsto_atTop.mpr (fun b => Filter.eventually_atTop.mpr ⟨2 * b, fun n hn => by omega⟩)
  have hhalf4 : Tendsto (fun n =>
      (torusCharFun (n / 2) (fun s r => D (n / 2) s r / σD (n / 2)) (t / 2)) ^ 4 -
      (MeasureTheory.charFun (ν (n / 2)) (t / 2)) ^ 4) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 := ((tendsto_zero_iff_norm_tendsto_zero.mp ((hcf_transfer (t / 2)).comp hdiv2)).const_mul 4)
    rw [mul_zero] at h1
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h1
    have hcf_bd : ‖MeasureTheory.charFun (ν (n / 2)) (t / 2)‖ ≤ 1 := by
      rw [charFun_ratioLaw_map (n / 2) _ (by fun_prop) (t / 2)]
      exact norm_ratioCharFun_le_one _ _ _
    refine (fourth_lipschitz_C _ _ (norm_torusCharFun_le_one _ _ _) hcf_bd).trans_eq ?_
    dsimp [Function.comp]
    rw [norm_sub_rev]
  have hD_four' : Tendsto (fun n =>
      torusCharFun n (fun s r => D n s r / σD n) t -
      (torusCharFun (n / 2) (fun s r => D (n / 2) s r / σD (n / 2)) (t / 2)) ^ 4) atTop (𝓝 0) := by
    refine (hD_four t).congr (fun n => ?_)
    dsimp only [σD]; simp_rw [hD_eq]
  have hcomb := ((hcf_transfer t).add hD_four').add hhalf4
  simp only [add_zero] at hcomb
  refine hcomb.congr (fun n => ?_)
  ring

/-- **FULL `H1` THEOREM (BOTH `countLaw` AND `ratioLaw`)** parametric on `LocalApproxSpec`! -/
theorem H1_both (hloc : LocalApproxSpec) :
    ∀ law : ℕ → Measure ℝ, law = countLaw ∨ law = ratioLaw →
      let ν := fun n =>
        let μ := law n
        let m := ∫ y : ℝ, y ∂μ
        let σ := Real.sqrt (∫ y : ℝ, (y - m) ^ 2 ∂μ)
        μ.map (fun y : ℝ => (y - m) / σ)
      ∀ t : ℝ, Tendsto (fun n =>
        MeasureTheory.charFun (ν n) t -
        (MeasureTheory.charFun (ν (n / 2)) (t / 2)) ^ 4)
        atTop (𝓝 0) := by
  rintro law (rfl | rfl)
  · exact H1_countLaw hloc
  · exact H1_ratioLaw hloc

end MO270761


namespace MO270761

open OMA.S_mo_270761

end MO270761

theorem mo_270761_r2_h1_r1_h2 : OMA.R_mo_270761_R2_H1_R1.H2 := by
  intro hloc
  rcases hloc with ⟨C, c, p₀, T₀, hC, hc, hp₀, hp₀_le, hT₀, happrox⟩
  have spec : MO270761.LocalApproxSpec :=
    { C := C, c := c, p₀ := p₀, T₀ := T₀,
      hC := hC, hc := hc, hp₀ := hp₀, hp₀_le := hp₀_le, hT₀ := hT₀,
      approx := fun n L hL v p hp0 hp1 K hK => by
        have h := happrox n L hL v hp0 hp1 K hK
        simpa only [MO270761.torusWeight, MO270761.clockWeight, MO270761.bernWeight,
          MO270761.execFin_torus_eq_foldl, MO270761.localFinal_eq_foldl] using h }
  exact MO270761.H1_both spec
end

-- ===== mo-270761.R2.H2.R1.H1.lean =====
section
-- Credit: @Qwert-ly

-- Proof of mo-270761.R2.H2.R1.H1 (Exponential Finite-Box Locality)
-- Credit: @Qwert-ly, @bug2k4
-- Source: https://mathoverflow.net/questions/270761/torus-graph-dynamics

/-!
# Module 1: Unified 4-neighbor majority dynamics, monotonicity, and energy termination

Part of the Lean formalization of `mo-270761` (Torus Graph Dynamics), following the
unconditional proof architecture by @bug2k4 (`github.com/bug2k4/lefttosolve-research/mo270761`).
-/

namespace MO270761

open OMA.S_mo_270761


end MO270761


/-!
# Module 2: Finite Bernoulli-clock product probability space, chronological path bound,
exact finite-sum integral formulas for `countLaw`/`ratioLaw`, and TV bridge to `OMA.S_mo_270761.run`.
-/

namespace MO270761

open MeasureTheory ProbabilityTheory Filter BigOperators
open OMA.S_mo_270761


end MO270761


/-!
# Shared Locality Interface for `mo-270761` (`R2.H1` & `R2.H2`)

Defines the finite-box local approximation `localFinal`, periodic Chebyshev distance
`torusDist`, product weight `torusWeight`, and the exact exponential locality contract
`LocalApproxSpec` proved by `Locality.lean` and consumed by both `Coupling.lean`/`RatioLaw.lean`
(`R2.H1`) and `MomentsH2.lean` (`R2.H2`).
-/

namespace MO270761

open OMA.S_mo_270761

end MO270761


/-!
Covariance for an adaptive search for frozen squares. Each disjoint 2 × 2
block is a uniform letter with sixteen possible values. Letter zero denotes
the all-favored block, with either color chosen as the favored one.
Prepared for bug2k4 using OpenAI Codex with GPT-6.3 Astra.
-/

namespace BlockSearch

variable {ι : Type} [DecidableEq ι] [Fintype ι]

namespace Search

variable {M : ℕ} (q : Search ι M)

variable {f : Input ι → Bool}


end Search



end BlockSearch


/-!
# Module 3A: Triggered-flip square lock, permanence after first ring, and unanchored chains

Formalizes Sections 1 and 2 of @bug2k4's `Proof.md` on `boxGraph m` with discrete
single-ring Bernoulli trajectories, reusing `SquareLock` (credit: @bug2k4, OpenAI Codex GPT-6.3 Astra).
-/

namespace MO270761

open BigOperators

/-! ## 1. SquareLock combinatorics (credit: @bug2k4) -/

namespace SquareLock

end SquareLock

-- An ordered pair of perpendicular axial unit vectors.

-- At a ring, all other sites retain their readings.

-- At a changed site we may order the four summands using any such frame.

-- A full square remains true regardless of the orientation of the two edges.

end MO270761


/-!
# Tile Percolation & Master Exponential Locality (`TilePercolation.lean`)

Proves `localApproxSpec_of_H : HypH → LocalApproxSpec`:
Given a single finite scale `r ≥ 2` (even) and horizon `T₀ > 0` where the coupled `2r × 2r`
test box fails to stabilize and agree on its central `r × r` tile with probability `≤ b < 1/9`,
we establish uniform exponential local approximation on every torus `Site n` (`4*L + 4 ≤ n + 3`).

Incorporates the exit-move and relaxed-walk count `12 * 9^{k-1}` from `@bug2k4`'s `Paths.lean`.
-/

namespace MO270761

open OMA.S_mo_270761

instance (r : ℕ) (u : Fin (2 * r) × Fin (2 * r)) : Decidable (inCenter r u) := by
  unfold inCenter; infer_instance

instance (r K₀ : ℕ) (s : Fin (2 * r) × Fin (2 * r) → Bool)
    (ω : Fin K₀ → Fin (2 * r) × Fin (2 * r) → Bool) : Decidable (isGoodBox r K₀ s ω) := by
  unfold isGoodBox; infer_instance

instance (x y : ℤ) : Decidable (outside x y) := by
  unfold outside; infer_instance

end MO270761


/-!
# Late Flips Force an Unanchored Monochromatic Path (`LateFlips.lean`)

Formalizes Section 2 of `@bug2k4`'s `Proof.md`:
Under the deterministic clock conditions (`NoCollision`, every site rings before `K_T`,
every site rings in every `K_Δ` grid interval of `[K_T, K_H]` and in `[K_H, K₀)`):
1. If no site flips in `[K_H, K₀)`, the state at `K₀` is completely frozen.
2. If some site flips in `[K_H, K₀)`, there exist a root site `x : Box (2*r)` and color
   `col : Bool` such that the `col`-component of `x` at tick `K_T` restricted to `U(x, L)`
   reaches Chebyshev distance `L` from `x` and contains no site of any initial `2×2` `col`-anchor.
-/

namespace MO270761

open scoped Classical

end MO270761


/-!
# Proof of Finite-Test Hypothesis (H) (`ProofH.lean`)

Formalizes Sections 3–5 of `@bug2k4`'s `Proof.md` using `BlockQueries.lean` (`BlockSearch.Search.stage_bound`),
`LateFlips.lean`, and `TilePercolation.lean`, proving `theorem exists_H : HypH`!
-/

namespace MO270761

/-! ## 1. Generic history-driven adaptive search builder (`mkSearch`) -/

section MkSearch

variable {ι : Type} [DecidableEq ι] [Fintype ι]

end MkSearch

end MO270761


/-!
# Master Exponential Locality Theorem (`Locality.lean`)

Combines `ProofH.exists_H` (Sections 1–5 of `@bug2k4`'s `Proof.md`) with
`TilePercolation.localApproxSpec_of_H` (`TorusLimits.md`) to deliver
`theorem localApproxSpec : LocalApproxSpec`!
-/

namespace MO270761

end MO270761


namespace MO270761

open OMA.S_mo_270761

end MO270761

theorem mo_270761_r2_h2_r1_h1 : OMA.R_mo_270761_R2_H2_R1.H1 := by
  refine ⟨MO270761.localApproxSpec.C, MO270761.localApproxSpec.c,
    MO270761.localApproxSpec.p₀, MO270761.localApproxSpec.T₀,
    MO270761.localApproxSpec.hC, MO270761.localApproxSpec.hc,
    MO270761.localApproxSpec.hp₀, MO270761.localApproxSpec.hp₀_le,
    MO270761.localApproxSpec.hT₀, ?_⟩
  intro n L hL v p hp0 hp1 K hK
  have h := MO270761.localApproxSpec.approx n L hL v hp0 hp1 K hK
  simpa only [MO270761.torusWeight, MO270761.clockWeight, MO270761.bernWeight,
    MO270761.execFin_torus_eq_foldl, MO270761.localFinal_eq_foldl] using h
end

-- ===== mo-270761.R2.H2.R1.H2.lean.renamed =====
section
-- Credit: @Qwert-ly

-- Proof of mo-270761.R2.H2.R1.H2 (Moment Control and Nondegeneracy from Locality)
-- Credit: @Qwert-ly, @bug2k4
-- Source: https://mathoverflow.net/questions/270761/torus-graph-dynamics

/-!
# Module 1: Unified 4-neighbor majority dynamics, monotonicity, and energy termination

Part of the Lean formalization of `mo-270761` (Torus Graph Dynamics), following the
unconditional proof architecture by @bug2k4 (`github.com/bug2k4/lefttosolve-research/mo270761`).
-/

namespace MO270761

open OMA.S_mo_270761

end MO270761


/-!
# Module 2: Finite Bernoulli-clock product probability space, chronological path bound,
exact finite-sum integral formulas for `countLaw`/`ratioLaw`, and TV bridge to `OMA.S_mo_270761.run`.
-/

namespace MO270761

open MeasureTheory ProbabilityTheory Filter BigOperators
open OMA.S_mo_270761

-- When a single active site rings, center its continuation law by the
-- uniform average. Summing the correction over masks gives exactly zero.

-- Use the exact continuation law after one ring. With no ring the error
-- persists, and with a collision we allow the full distance of two.

end MO270761


/-!
# Shared Locality Interface for `mo-270761` (`R2.H1` & `R2.H2`)

Defines the finite-box local approximation `localFinal`, periodic Chebyshev distance
`torusDist`, product weight `torusWeight`, and the exact exponential locality contract
`LocalApproxSpec` proved by `Locality.lean` and consumed by both `Coupling.lean`/`RatioLaw.lean`
(`R2.H1`) and `MomentsH2.lean` (`R2.H2`).
-/

namespace MO270761

open OMA.S_mo_270761

end MO270761


/-!
# Module 4A: Unconditional Exact Means, Symmetries, Hoeffding Tail, and 6×6 Frozen-Ring Variance Lower Bound

Provides unconditional exact identities and bounds for `mo-270761` (`R2.H1` & `R2.H2`):
1. `torusExp` and `clockExp` expectations + `bridge_tv` limit transfer.
2. Exact bit-flip and translation invariance (`E[I] = E[F] = N / 2`, `E[D] = 0`).
3. Hoeffding / Chernoff exponential tail for initial count `I = ones s`.
4. Unconditional `6 × 6` frozen-ring pairing lower bounds:
   `Var(F) ≥ 2^(-42) * (n + 3)^2` and `Var(D) ≥ 2^(-45) * (n + 3)^2` for all `n ≥ 3`.
-/

namespace MO270761

open MeasureTheory ProbabilityTheory Filter BigOperators
open OMA.S_mo_270761

/-! ## 4. Unconditional 6×6 Frozen-Ring Pairing Variance Lower Bound -/

-- Condition on the first bit. The two continuations have centers c and
-- c + Δ 0, and the same remaining squared increments.

instance {n : ℕ} (pat : Fin 6 × Fin 6 → Bool) (s : State n)
    (b : Fin ((n + 3) / 6) × Fin ((n + 3) / 6)) : Decidable (MatchesOn pat s b) := by
  unfold MatchesOn; infer_instance

-- The same averaging calculation works for the count and its increment.
-- A single block contributes its mean square jump divided by 2^37.


end MO270761


namespace MO270761

open BigOperators

noncomputable def prodWeightH2 (V : Type) [Fintype V] [DecidableEq V] (p : ℝ) (K : ℕ)
    (_s : V → Bool) (ω : Fin K → V → Bool) : ℝ :=
  (Fintype.card (V → Bool) : ℝ)⁻¹ * clockWeight p K ω

lemma sum_prodWeight_eq_oneH2 {V : Type} [Fintype V] [DecidableEq V] (p : ℝ) (K : ℕ) :
    ∑ s : V → Bool, ∑ ω : Fin K → V → Bool, prodWeightH2 V p K s ω = 1 := by
  unfold prodWeightH2
  simp_rw [← Finset.mul_sum, sum_clockWeight_eq_one]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hpos : (Fintype.card (V → Bool) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact inv_mul_cancel₀ hpos

lemma sum_prodWeight_splitH2 {V : Type} [Fintype V] [DecidableEq V]
    (S : Finset V) (p : ℝ) (K : ℕ)
    (f₁ : ({v // v ∈ S} → Bool) → (Fin K → {v // v ∈ S} → Bool) → ℝ)
    (f₂ : ({v // v ∉ S} → Bool) → (Fin K → {v // v ∉ S} → Bool) → ℝ) :
    (∑ s : V → Bool, ∑ ω : Fin K → V → Bool,
      prodWeightH2 V p K s ω *
        (f₁ (fun v => s v.1) (fun t v => ω t v.1) *
         f₂ (fun v => s v.1) (fun t v => ω t v.1))) =
    (∑ s₁ : {v // v ∈ S} → Bool, ∑ ω₁ : Fin K → {v // v ∈ S} → Bool,
      prodWeightH2 {v // v ∈ S} p K s₁ ω₁ * f₁ s₁ ω₁) *
    (∑ s₂ : {v // v ∉ S} → Bool, ∑ ω₂ : Fin K → {v // v ∉ S} → Bool,
      prodWeightH2 {v // v ∉ S} p K s₂ ω₂ * f₂ s₂ ω₂) := by
  let eS : (V → Bool) ≃ ({v // v ∈ S} → Bool) × ({v // v ∉ S} → Bool) :=
    { toFun := fun s => (fun v => s v.1, fun v => s v.1)
      invFun := fun p v => if h : v ∈ S then p.1 ⟨v, h⟩ else p.2 ⟨v, h⟩
      left_inv := fun s => by funext v; by_cases h : v ∈ S <;> simp [h]
      right_inv := fun ⟨s₁, s₂⟩ => by ext ⟨v, hv⟩ <;> simp [hv] }
  let eW : (Fin K → V → Bool) ≃
      (Fin K → {v // v ∈ S} → Bool) × (Fin K → {v // v ∉ S} → Bool) :=
    { toFun := fun ω => (fun t v => ω t v.1, fun t v => ω t v.1)
      invFun := fun p t v => if h : v ∈ S then p.1 t ⟨v, h⟩ else p.2 t ⟨v, h⟩
      left_inv := fun ω => by funext t v; by_cases h : v ∈ S <;> simp [h]
      right_inv := fun ⟨ω₁, ω₂⟩ => by ext t ⟨v, hv⟩ <;> simp [hv] }
  have hcard : (Fintype.card (V → Bool) : ℝ) =
      (Fintype.card ({v // v ∈ S} → Bool) : ℝ) * (Fintype.card ({v // v ∉ S} → Bool) : ℝ) := by
    exact_mod_cast (Fintype.card_congr eS).trans (Fintype.card_prod _ _)
  have hbern : ∀ (r₁ : {v // v ∈ S} → Bool) (r₂ : {v // v ∉ S} → Bool),
      bernWeight p (eS.symm (r₁, r₂)) = bernWeight p r₁ * bernWeight p r₂ := by
    intro r₁ r₂
    unfold bernWeight
    rw [← Finset.prod_mul_prod_compl S]
    congr 1
    · rw [← Finset.prod_attach S]
      refine Finset.prod_congr rfl fun v _ => ?_
      simp [eS, v.2]
    · rw [← Finset.prod_coe_sort Sᶜ]
      let ec : {v // v ∉ S} ≃ {v // v ∈ Sᶜ} :=
        ⟨fun x => ⟨x.1, Finset.mem_compl.mpr x.2⟩,
         fun x => ⟨x.1, Finset.mem_compl.mp x.2⟩,
         fun _ => rfl, fun _ => rfl⟩
      rw [← Equiv.prod_comp ec]
      refine Finset.prod_congr rfl fun v _ => ?_
      simp [eS, ec, v.2]
  have hcw : ∀ (ω₁ : Fin K → {v // v ∈ S} → Bool) (ω₂ : Fin K → {v // v ∉ S} → Bool),
      clockWeight p K (eW.symm (ω₁, ω₂)) = clockWeight p K ω₁ * clockWeight p K ω₂ := by
    intro ω₁ ω₂
    unfold clockWeight
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t _ => ?_
    exact hbern (ω₁ t) (ω₂ t)
  rw [← Equiv.sum_comp eS.symm, Fintype.sum_prod_type]
  simp_rw [← Equiv.sum_comp eW.symm, Fintype.sum_prod_type]
  have hsimp : ∀ (s₁ : {v // v ∈ S} → Bool) (s₂ : {v // v ∉ S} → Bool)
      (ω₁ : Fin K → {v // v ∈ S} → Bool) (ω₂ : Fin K → {v // v ∉ S} → Bool),
      prodWeightH2 V p K (eS.symm (s₁, s₂)) (eW.symm (ω₁, ω₂)) *
        (f₁ (fun v => eS.symm (s₁, s₂) v.1) (fun t v => eW.symm (ω₁, ω₂) t v.1) *
         f₂ (fun v => eS.symm (s₁, s₂) v.1) (fun t v => eW.symm (ω₁, ω₂) t v.1)) =
      (prodWeightH2 {v // v ∈ S} p K s₁ ω₁ * f₁ s₁ ω₁) *
      (prodWeightH2 {v // v ∉ S} p K s₂ ω₂ * f₂ s₂ ω₂) := by
    intro s₁ s₂ ω₁ ω₂
    have h1 : (fun v : {v // v ∈ S} => eS.symm (s₁, s₂) v.1) = s₁ := by
      funext v; simp [eS, v.2]
    have h2 : (fun v : {v // v ∉ S} => eS.symm (s₁, s₂) v.1) = s₂ := by
      funext v; simp [eS, v.2]
    have h3 : (fun t (v : {v // v ∈ S}) => eW.symm (ω₁, ω₂) t v.1) = ω₁ := by
      funext t v; simp [eW, v.2]
    have h4 : (fun t (v : {v // v ∉ S}) => eW.symm (ω₁, ω₂) t v.1) = ω₂ := by
      funext t v; simp [eW, v.2]
    rw [h1, h2, h3, h4]
    unfold prodWeightH2
    rw [hcard, mul_inv, hcw]
    ring
  simp_rw [hsimp]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro s₁ _
  rw [Finset.sum_mul]
  calc
    ∑ s₂, ∑ ω₁, ∑ ω₂, (prodWeightH2 {v // v ∈ S} p K s₁ ω₁ * f₁ s₁ ω₁) *
        (prodWeightH2 {v // v ∉ S} p K s₂ ω₂ * f₂ s₂ ω₂)
        = ∑ ω₁, ∑ s₂, ∑ ω₂, (prodWeightH2 {v // v ∈ S} p K s₁ ω₁ * f₁ s₁ ω₁) *
            (prodWeightH2 {v // v ∉ S} p K s₂ ω₂ * f₂ s₂ ω₂) := Finset.sum_comm
    _ = ∑ ω₁, (prodWeightH2 {v // v ∈ S} p K s₁ ω₁ * f₁ s₁ ω₁) *
          (∑ s₂, ∑ ω₂, prodWeightH2 {v // v ∉ S} p K s₂ ω₂ * f₂ s₂ ω₂) := by
          apply Finset.sum_congr rfl; intro ω₁ _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro s₂ _
          rw [Finset.mul_sum]

end MO270761

/-!
# Moment Control & Nondegeneracy (`MomentsH2.lean` → `mo-270761.R2.H2`)

Proves `OMA.R_mo_270761_R2.H2` from `Locality.localApproxSpec` and `VarianceLB`
following `FourBlocks.md` (H2 by isolating one index).
-/

namespace MO270761

open MeasureTheory ProbabilityTheory Filter Set Topology
open OMA.S_mo_270761

/-! ## 1. Torus geometry: `finDist` upper bound, `embedBox_disjoint`, and quadruple counting -/

lemma finDist_le_halfH2 {m : ℕ} (a b : Fin m) : finDist a b ≤ m / 2 := by
  unfold finDist
  have ha := a.isLt; have hb := b.isLt
  by_cases he : a.val = b.val
  · rw [he, show b.val + m - b.val = m by omega, Nat.mod_self]; simp
  · by_cases h : a.val ≤ b.val
    · have h1 : (a.val + m - b.val) % m = a.val + m - b.val := Nat.mod_eq_of_lt (by omega)
      have h2 : (b.val + m - a.val) % m = b.val - a.val := by
        rw [show b.val + m - a.val = (b.val - a.val) + m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1, h2]; omega
    · have h1 : (b.val + m - a.val) % m = b.val + m - a.val := Nat.mod_eq_of_lt (by omega)
      have h2 : (a.val + m - b.val) % m = a.val - b.val := by
        rw [show a.val + m - b.val = (a.val - b.val) + m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1, h2]; omega

lemma torusDist_le_halfH2 (n : ℕ) (u v : Site n) : torusDist n u v ≤ (n + 3) / 2 :=
  max_le (finDist_le_halfH2 u.1 v.1) (finDist_le_halfH2 u.2 v.2)

lemma embedBox_disjoint_wide (n L : ℕ) (h4L : 4 * L + 4 ≤ n + 3) {u v : Site n}
    (hdist : 2 * L + 1 ≤ torusDist n u v)
    (a b : Fin (2 * L + 1) × Fin (2 * L + 1)) :
    embedBox n L u a ≠ embedBox n L v b := by
  intro heq
  have hcoord : ∀ (x y : Fin (n + 3)) (p q : Fin (2 * L + 1)),
      (x.val + p.val + (n + 3) - L % (n + 3)) % (n + 3) =
      (y.val + q.val + (n + 3) - L % (n + 3)) % (n + 3) →
      finDist x y ≤ 2 * L := by
    intro x y p q hmod
    have hLmod : L % (n + 3) = L := Nat.mod_eq_of_lt (by omega)
    rw [hLmod] at hmod
    have hx := x.isLt; have hy := y.isLt; have hp := p.isLt; have hq := q.isLt
    have hsub1 : L ≤ x.val + p.val + (n + 3) := by omega
    have hsub2 : L ≤ y.val + q.val + (n + 3) := by omega
    have hmodZ : ((x.val : ℤ) + p.val + (n + 3) - L) % (n + 3 : ℤ) =
        ((y.val : ℤ) + q.val + (n + 3) - L) % (n + 3 : ℤ) := by
      have h1 : (((x.val + p.val + (n + 3) - L) % (n + 3) : ℕ) : ℤ) =
          (((y.val + q.val + (n + 3) - L) % (n + 3) : ℕ) : ℤ) := by exact_mod_cast hmod
      rw [Int.natCast_emod, Int.natCast_emod, Nat.cast_sub hsub1, Nat.cast_sub hsub2] at h1
      push_cast at h1; exact h1
    have hdvd : (n + 3 : ℤ) ∣ (((x.val : ℤ) + p.val + (n + 3) - L) - ((y.val : ℤ) + q.val + (n + 3) - L)) :=
      Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmodZ)
    obtain ⟨k, hk⟩ := hdvd
    have hk_bound : k = -1 ∨ k = 0 ∨ k = 1 := by
      have h1 : -(n + 3 : ℤ) - 2 * L ≤ (n + 3 : ℤ) * k := by omega
      have h2 : (n + 3 : ℤ) * k ≤ (n + 3 : ℤ) + 2 * L := by omega
      by_contra hno
      have hbig : 2 ≤ k ∨ k ≤ -2 := by omega
      rcases hbig with hk2 | hk2 <;> nlinarith
    unfold finDist
    rcases hk_bound with rfl | rfl | rfl
    · by_cases hqp : p.val ≤ q.val
      · have h1 : (x.val + (n + 3) - y.val) % (n + 3) = q.val - p.val := by
          rw [show x.val + (n + 3) - y.val = q.val - p.val by omega, Nat.mod_eq_of_lt (by omega)]
        exact (min_le_left _ _).trans (by omega)
      · omega
    · by_cases hqp : p.val ≤ q.val
      · have h1 : (x.val + (n + 3) - y.val) % (n + 3) = q.val - p.val := by
          rw [show x.val + (n + 3) - y.val = (q.val - p.val) + (n + 3) by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        exact (min_le_left _ _).trans (by omega)
      · have h2 : (y.val + (n + 3) - x.val) % (n + 3) = p.val - q.val := by
          rw [show y.val + (n + 3) - x.val = (p.val - q.val) + (n + 3) by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        exact (min_le_right _ _).trans (by omega)
    · by_cases hqp : q.val ≤ p.val
      · have h2 : (y.val + (n + 3) - x.val) % (n + 3) = p.val - q.val := by
          rw [show y.val + (n + 3) - x.val = p.val - q.val by omega, Nat.mod_eq_of_lt (by omega)]
        exact (min_le_right _ _).trans (by omega)
      · omega
  have hx := hcoord u.1 v.1 a.1 b.1 (congrArg (fun s : Site n => s.1.val) heq)
  have hy := hcoord u.2 v.2 a.2 b.2 (congrArg (fun s : Site n => s.2.val) heq)
  unfold torusDist at hdist
  omega

/-- Number of sites in `Site n` within periodic Chebyshev distance `k` of `u` is at most `(2*k + 1)^2`. -/
lemma card_torusBall_le (n : ℕ) (u : Site n) (k : ℕ) :
    (Finset.univ.filter (fun v : Site n => torusDist n u v ≤ k)).card ≤ (2 * k + 1) ^ 2 := by
  have h1d : ∀ (a : Fin (n + 3)),
      (Finset.univ.filter (fun b : Fin (n + 3) => finDist a b ≤ k)).card ≤ 2 * k + 1 := by
    intro a
    let f : Fin (2 * k + 1) → Fin (n + 3) := fun i =>
      ⟨(a.val + i.val + (n + 3) - (k % (n + 3))) % (n + 3), Nat.mod_lt _ (by omega)⟩
    have hsub : Finset.univ.filter (fun b : Fin (n + 3) => finDist a b ≤ k) ⊆ Finset.univ.image f := by
      intro b hb
      have hfd : finDist a b ≤ k := (Finset.mem_filter.mp hb).2
      unfold finDist at hfd
      have hdm := Nat.div_add_mod k (n + 3)
      have hkm : k % (n + 3) < n + 3 := Nat.mod_lt k (by omega)
      have ha := a.isLt; have hb_lt := b.isLt
      rcases min_le_iff.mp hfd with h1 | h2
      · let d := (a.val + (n + 3) - b.val) % (n + 3)
        have hd : d ≤ k := h1
        have hdm_ab := Nat.div_add_mod (a.val + (n + 3) - b.val) (n + 3)
        refine Finset.mem_image.mpr ⟨⟨k - d, by omega⟩, Finset.mem_univ _, ?_⟩
        ext; dsimp only [f]
        have hnat : a.val + (k - d) + (n + 3) - k % (n + 3) =
            b.val + (n + 3) * ((a.val + (n + 3) - b.val) / (n + 3) + k / (n + 3)) := by
          rw [Nat.mul_add]; dsimp only [d] at hdm_ab ⊢; omega
        rw [hnat, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb_lt]
      · let d := (b.val + (n + 3) - a.val) % (n + 3)
        have hd : d ≤ k := h2
        have hdm_ba := Nat.div_add_mod (b.val + (n + 3) - a.val) (n + 3)
        have hq_le : (b.val + (n + 3) - a.val) / (n + 3) ≤ 1 := by
          have : b.val + (n + 3) - a.val < 2 * (n + 3) := by omega
          have := Nat.div_lt_of_lt_mul (by omega : b.val + (n + 3) - a.val < (n + 3) * 2)
          omega
        refine Finset.mem_image.mpr ⟨⟨k + d, by omega⟩, Finset.mem_univ _, ?_⟩
        ext; dsimp only [f]
        have hnat : a.val + (k + d) + (n + 3) - k % (n + 3) =
            b.val + (n + 3) * (2 - (b.val + (n + 3) - a.val) / (n + 3) + k / (n + 3)) := by
          rw [Nat.mul_add, Nat.mul_sub]; dsimp only [d] at hdm_ba ⊢; omega
        rw [hnat, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb_lt]
    calc
      _ ≤ (Finset.univ.image f).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin (2 * k + 1))).card := Finset.card_image_le
      _ = 2 * k + 1 := by simp
  have hprod : Finset.univ.filter (fun v : Site n => torusDist n u v ≤ k) =
      (Finset.univ.filter (fun a : Fin (n + 3) => finDist u.1 a ≤ k)) ×ˢ
      (Finset.univ.filter (fun b : Fin (n + 3) => finDist u.2 b ≤ k)) := by
    ext ⟨a, b⟩; simp [torusDist]
  rw [hprod, Finset.card_product, sq]
  exact Nat.mul_le_mul (h1d u.1) (h1d u.2)

/-- Isolation radius of a 4-tuple of torus sites: `max_i min_{j ≠ i} d(v_i, v_j)`. -/
def quadIso (n : ℕ) (v : Fin 4 → Site n) : ℕ :=
  let d (i j : Fin 4) := torusDist n (v i) (v j)
  max (max (min (d 0 1) (min (d 0 2) (d 0 3)))
           (min (d 1 0) (min (d 1 2) (d 1 3))))
      (max (min (d 2 0) (min (d 2 1) (d 2 3)))
           (min (d 3 0) (min (d 3 1) (d 3 2))))

lemma quadIso_le_half (n : ℕ) (v : Fin 4 → Site n) : quadIso n v ≤ (n + 3) / 2 := by
  simp only [quadIso]
  exact max_le (max_le ((min_le_left _ _).trans (torusDist_le_halfH2 n _ _))
      ((min_le_left _ _).trans (torusDist_le_halfH2 n _ _)))
    (max_le ((min_le_left _ _).trans (torusDist_le_halfH2 n _ _))
      ((min_le_left _ _).trans (torusDist_le_halfH2 n _ _)))

/-- Number of 4-tuples `v : Fin 4 → Site n` with `quadIso n v ≤ k` is at most
`15 * (n + 3)^4 * (2*k + 1)^6`! -/
lemma card_quadIso_le (n k : ℕ) :
    (Finset.univ.filter (fun v : Fin 4 → Site n => quadIso n v ≤ k)).card ≤
    15 * (n + 3) ^ 4 * (2 * k + 1) ^ 6 := by
  let N := (n + 3) ^ 2
  have hN : Fintype.card (Site n) = N := by simp [Site, N, sq]
  have hNpos : 1 ≤ N := by dsimp [N]; exact Nat.one_le_pow 2 (n + 3) (by omega)
  have hB : 1 ≤ (2 * k + 1) ^ 2 := Nat.one_le_pow 2 (2 * k + 1) (by omega)
  -- Helper: given a pair `(a, b)` of distinct indices and remaining `(c, d)`, count tuples where
  -- `d(v a, v b) ≤ k` and EITHER `d(v c, v d) ≤ k` OR both `v c, v d` are within `k` of `{v a, v b}`.
  have hpair_count : ∀ (a b c d : Fin 4), a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      (Finset.univ.filter (fun v : Fin 4 → Site n =>
        torusDist n (v a) (v b) ≤ k ∧
        (torusDist n (v c) (v d) ≤ k ∨
          ((torusDist n (v c) (v a) ≤ k ∨ torusDist n (v c) (v b) ≤ k) ∧
           (torusDist n (v d) (v a) ≤ k ∨ torusDist n (v d) (v b) ≤ k))))).card ≤
      5 * N ^ 2 * (2 * k + 1) ^ 6 := by
    intro a b c d hab hac had hbc hbd hcd
    let e4 : (Fin 4 → Site n) ≃ (Site n × Site n) × (Site n × Site n) :=
      { toFun := fun v => ((v a, v b), (v c, v d))
        invFun := fun p i =>
          if i = a then p.1.1 else if i = b then p.1.2 else if i = c then p.2.1 else p.2.2
        left_inv := fun v => by
          funext i
          have hfin : i = a ∨ i = b ∨ i = c ∨ i = d := by
            fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
              first | contradiction | (fin_cases i <;> decide)
          rcases hfin with rfl | rfl | rfl | rfl
          · simp
          · simp [hab.symm]
          · simp [hac.symm, hbc.symm]
          · simp [had.symm, hbd.symm, hcd.symm]
        right_inv := fun ⟨⟨x, y⟩, ⟨z, w⟩⟩ => by
          simp [hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm] }
    let P1 := (Finset.univ : Finset (Site n)).sigma (fun x => Finset.univ.filter (fun y => torusDist n x y ≤ k))
    have hP1 : P1.card ≤ N * (2 * k + 1) ^ 2 := by
      rw [Finset.card_sigma]
      calc ∑ x : Site n, (Finset.univ.filter (fun y => torusDist n x y ≤ k)).card
            ≤ ∑ _x : Site n, (2 * k + 1) ^ 2 := Finset.sum_le_sum (fun x _ => card_torusBall_le n x k)
        _ = N * (2 * k + 1) ^ 2 := by rw [Finset.sum_const, Finset.card_univ, hN, smul_eq_mul]
    -- Case 1: `(x, y) ∈ P1` and `(z, w) ∈ P1` → at most `P1.card^2 ≤ N^2 * (2*k+1)^4 ≤ N^2 * (2*k+1)^6`
    let S1 : Finset (Fin 4 → Site n) := Finset.univ.filter (fun v => torusDist n (v a) (v b) ≤ k ∧ torusDist n (v c) (v d) ≤ k)
    have hS1 : S1.card ≤ N ^ 2 * (2 * k + 1) ^ 6 := by
      have hcard : S1.card ≤ (P1 ×ˢ P1).card := by
        refine Finset.card_le_card_of_injOn (fun v => (⟨v a, v b⟩, ⟨v c, v d⟩)) ?_ ?_
        · intro v hv
          have hv' := (Finset.mem_filter.mp hv).2
          exact Finset.mem_product.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv'.1⟩⟩,
            Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv'.2⟩⟩⟩
        · intro v₁ _ v₂ _ heq
          apply e4.injective
          have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
          exact Prod.ext (Prod.ext (congrArg Sigma.fst h1) (congrArg Sigma.snd h1))
            (Prod.ext (congrArg Sigma.fst h2) (congrArg Sigma.snd h2))
      rw [Finset.card_product] at hcard
      have h2 := Nat.mul_le_mul hP1 hP1
      have h3 : (N * (2 * k + 1) ^ 2) * (N * (2 * k + 1) ^ 2) = N ^ 2 * (2 * k + 1) ^ 4 := by ring
      have h4 : (2 * k + 1) ^ 4 ≤ (2 * k + 1) ^ 6 := by
        have : (2 * k + 1) ^ 6 = (2 * k + 1) ^ 4 * (2 * k + 1) ^ 2 := by ring
        rw [this]; exact Nat.le_mul_of_pos_right _ (by positivity)
      nlinarith
    -- Case 2: `(x, y) ∈ P1`, and each of `z, w` lies in `Ball(x, k) ∪ Ball(y, k)` (size `≤ 2 * (2*k+1)^2`)!
    let S2 : Finset (Fin 4 → Site n) := Finset.univ.filter (fun v =>
      torusDist n (v a) (v b) ≤ k ∧
      (torusDist n (v c) (v a) ≤ k ∨ torusDist n (v c) (v b) ≤ k) ∧
      (torusDist n (v d) (v a) ≤ k ∨ torusDist n (v d) (v b) ≤ k))
    have hS2 : S2.card ≤ 4 * N ^ 2 * (2 * k + 1) ^ 6 := by
      let Bxy (p : (x : Site n) × Site n) : Finset (Site n) :=
        Finset.univ.filter (fun z => torusDist n p.1 z ≤ k) ∪
        Finset.univ.filter (fun z => torusDist n p.2 z ≤ k)
      have hBxy : ∀ p, (Bxy p).card ≤ 2 * (2 * k + 1) ^ 2 := fun p =>
        (Finset.card_union_le _ _).trans (by
          have h1 := card_torusBall_le n p.1 k; have h2 := card_torusBall_le n p.2 k; omega)
      have hcard : S2.card ≤ (P1.sigma (fun p => Bxy p ×ˢ Bxy p)).card := by
        refine Finset.card_le_card_of_injOn (fun v => ⟨⟨v a, v b⟩, (v c, v d)⟩) ?_ ?_
        · intro v hv
          have hv' := (Finset.mem_filter.mp hv).2
          refine Finset.mem_sigma.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv'.1⟩⟩, ?_⟩
          refine Finset.mem_product.mpr ⟨?_, ?_⟩
          · rcases hv'.2.1 with h1 | h2
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [torusDist_symm]⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [torusDist_symm]⟩)
          · rcases hv'.2.2 with h1 | h2
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [torusDist_symm]⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [torusDist_symm]⟩)
        · intro v₁ _ v₂ _ heq
          apply e4.injective
          have h1 := congrArg Sigma.fst heq; have h2 := congrArg Sigma.snd heq
          exact Prod.ext (Prod.ext (congrArg Sigma.fst h1) (congrArg Sigma.snd h1)) h2
      rw [Finset.card_sigma] at hcard
      calc
        S2.card ≤ ∑ p ∈ P1, (Bxy p ×ˢ Bxy p).card := hcard
        _ ≤ ∑ _p ∈ P1, (2 * (2 * k + 1) ^ 2) * (2 * (2 * k + 1) ^ 2) := by
              apply Finset.sum_le_sum; intro p _
              rw [Finset.card_product]; exact Nat.mul_le_mul (hBxy p) (hBxy p)
        _ = P1.card * (4 * (2 * k + 1) ^ 4) := by rw [Finset.sum_const, smul_eq_mul]; ring
        _ ≤ (N * (2 * k + 1) ^ 2) * (4 * (2 * k + 1) ^ 4) := Nat.mul_le_mul_right _ hP1
        _ = 4 * N * (2 * k + 1) ^ 6 := by ring
        _ ≤ 4 * N ^ 2 * (2 * k + 1) ^ 6 := by
              have : N ≤ N ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right N (by omega)
              nlinarith
    have hsub : Finset.univ.filter (fun v : Fin 4 → Site n =>
        torusDist n (v a) (v b) ≤ k ∧
        (torusDist n (v c) (v d) ≤ k ∨
          ((torusDist n (v c) (v a) ≤ k ∨ torusDist n (v c) (v b) ≤ k) ∧
           (torusDist n (v d) (v a) ≤ k ∨ torusDist n (v d) (v b) ≤ k)))) ⊆ S1 ∪ S2 := by
      intro v hv
      have hv' := (Finset.mem_filter.mp hv).2
      rcases hv'.2 with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv'.1, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv'.1, h2⟩)
    calc
      _ ≤ (S1 ∪ S2).card := Finset.card_le_card hsub
      _ ≤ S1.card + S2.card := Finset.card_union_le S1 S2
      _ ≤ N ^ 2 * (2 * k + 1) ^ 6 + 4 * N ^ 2 * (2 * k + 1) ^ 6 := Nat.add_le_add hS1 hS2
      _ = 5 * N ^ 2 * (2 * k + 1) ^ 6 := by ring
  -- Partition `quadIso ≤ k` into the 3 choices of partner `b ∈ {1, 2, 3}` for index `0`!
  let T (b c d : Fin 4) := Finset.univ.filter (fun v : Fin 4 → Site n =>
    torusDist n (v 0) (v b) ≤ k ∧
    (torusDist n (v c) (v d) ≤ k ∨
      ((torusDist n (v c) (v 0) ≤ k ∨ torusDist n (v c) (v b) ≤ k) ∧
       (torusDist n (v d) (v 0) ≤ k ∨ torusDist n (v d) (v b) ≤ k))))
  have hsub3 : Finset.univ.filter (fun v : Fin 4 → Site n => quadIso n v ≤ k) ⊆
      T 1 2 3 ∪ (T 2 1 3 ∪ T 3 1 2) := by
    intro v hv
    have hq : quadIso n v ≤ k := (Finset.mem_filter.mp hv).2
    simp only [quadIso, max_le_iff, min_le_iff] at hq
    rcases hq with ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩
    rcases h0 with h01 | h02 | h03
    · apply Finset.mem_union_left
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h01, ?_⟩
      by_cases h23 : torusDist n (v 2) (v 3) ≤ k
      · exact Or.inl h23
      · right; constructor
        · rcases h2 with a | b | c; exact Or.inl a; exact Or.inr b; exact absurd c h23
        · rcases h3 with a | b | c
          · exact Or.inl a
          · exact Or.inr b
          · rw [torusDist_symm] at c; exact absurd c h23
    · apply Finset.mem_union_right; apply Finset.mem_union_left
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h02, ?_⟩
      by_cases h13 : torusDist n (v 1) (v 3) ≤ k
      · exact Or.inl h13
      · right; constructor
        · rcases h1 with a | b | c; exact Or.inl a; exact Or.inr b; exact absurd c h13
        · rcases h3 with a | b | c
          · exact Or.inl a
          · rw [torusDist_symm] at b; exact absurd b h13
          · exact Or.inr c
    · apply Finset.mem_union_right; apply Finset.mem_union_right
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h03, ?_⟩
      by_cases h12 : torusDist n (v 1) (v 2) ≤ k
      · exact Or.inl h12
      · right; constructor
        · rcases h1 with a | b | c; exact Or.inl a; exact absurd b h12; exact Or.inr c
        · rcases h2 with a | b | c
          · exact Or.inl a
          · rw [torusDist_symm] at b; exact absurd b h12
          · exact Or.inr c
  have c1 := hpair_count 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have c2 := hpair_count 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have c3 := hpair_count 0 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have htot := ((Finset.card_le_card hsub3).trans (Finset.card_union_le _ _)).trans
    (Nat.add_le_add_left (Finset.card_union_le _ _) _)
  have hN4 : N ^ 2 = (n + 3) ^ 4 := by dsimp [N]; ring
  rw [← hN4]
  calc
    _ ≤ (T 1 2 3).card + ((T 2 1 3).card + (T 3 1 2).card) := htot
    _ ≤ 5 * N ^ 2 * (2 * k + 1) ^ 6 + (5 * N ^ 2 * (2 * k + 1) ^ 6 + 5 * N ^ 2 * (2 * k + 1) ^ 6) :=
          Nat.add_le_add c1 (Nat.add_le_add c2 c3)
    _ = 15 * N ^ 2 * (2 * k + 1) ^ 6 := by ring

/-! ## 2. Four-point exponential decay & `O(m^4)` fourth moment for `F - N/2` and `D = F - I` -/

/-- Centered single-site observable: for `isDiff = false`, `1_{t v} - 1/2`; for `isDiff = true`, `1_{t v} - 1_{s v}`. -/
noncomputable def siteObs (isDiff : Bool) {n : ℕ} (s t : State n) (v : Site n) : ℝ :=
  (if t v = true then 1 else 0) - (if isDiff then (if s v = true then 1 else 0) else 1 / 2)

lemma abs_siteObs_le_one (isDiff : Bool) {n : ℕ} (s t : State n) (v : Site n) :
    |siteObs isDiff s t v| ≤ 1 := by
  unfold siteObs
  cases isDiff <;> cases t v <;> cases s v <;> norm_num

lemma siteObs_not (isDiff : Bool) {n : ℕ} (s t : State n) (v : Site n) :
    siteObs isDiff (fun u => !s u) (fun u => !t u) v = -siteObs isDiff s t v := by
  unfold siteObs
  cases isDiff <;> cases ht : t v <;> cases hs : s v <;> simp [ht, hs] <;> norm_num

lemma sum_siteObs_count {n : ℕ} (s t : State n) :
    ∑ v : Site n, siteObs false s t v = (ones t : ℝ) - ((n + 3) ^ 2 : ℝ) / 2 := by
  unfold siteObs ones
  simp only [Bool.false_eq_true, ↓reduceIte, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  have h1 : (∑ v : Site n, if t v = true then (1 : ℝ) else 0) =
      ((Finset.univ.filter (fun v : Site n => t v = true)).card : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard : (Fintype.card (Site n) : ℝ) = ((n + 3) ^ 2 : ℝ) := by
    simp [Site, Fintype.card_prod, Fintype.card_fin, sq]
  rw [h1, hcard]; ring

lemma sum_siteObs_diff {n : ℕ} (s t : State n) :
    ∑ v : Site n, siteObs true s t v = (ones t : ℝ) - (ones s : ℝ) := by
  unfold siteObs ones
  simp only [↓reduceIte, Finset.sum_sub_distrib]
  have h1 : ∀ u : State n, (∑ v : Site n, if u v = true then (1 : ℝ) else 0) =
      ((Finset.univ.filter (fun v : Site n => u v = true)).card : ℝ) := fun u => by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [h1 t, h1 s]

/-- **Four-point exponential decay**: for `n + 3 ≥ 20` and any `v : Fin 4 → Site n`,
`|clockExp n p K (∏ i, siteObs isDiff s t (v i))| ≤ C₄ * exp (-c₄ * quadIso n v)`. -/
lemma four_point_decay (hloc : LocalApproxSpec) (isDiff : Bool)
    {n : ℕ} (hn : 17 ≤ n) (v : Fin 4 → Site n)
    {p : ℝ} (hp0 : 0 < p) (hp_le : p ≤ hloc.p₀) {K : ℕ} (hKp : hloc.T₀ ≤ (K : ℝ) * p) :
    |clockExp n p K (fun s t => ∏ i : Fin 4, siteObs isDiff s t (v i))| ≤
      (64 * max 1 hloc.C * Real.exp hloc.c) * Real.exp (-(hloc.c / 5) * (quadIso n v : ℝ)) := by
  have hp1 : p ≤ 1 := hp_le.trans hloc.hp₀_le
  let h := quadIso n v
  let C4 := 64 * max 1 hloc.C * Real.exp hloc.c
  -- Case 1: `h < 5` → trivial bound `1 ≤ C4 * exp (-c/5 * h)`!
  by_cases hh : h < 5
  · have hle1 : |clockExp n p K (fun s t => ∏ i : Fin 4, siteObs isDiff s t (v i))| ≤ 1 := by
      unfold clockExp
      have htri : |∑ s : State n, ∑ ω : Fin K → Site n → Bool,
          torusWeight n p K s ω * ∏ i : Fin 4, siteObs isDiff s (execFin (torusGraph n) false s ω) (v i)| ≤
          ∑ s : State n, ∑ ω : Fin K → Site n → Bool, torusWeight n p K s ω := by
        calc
          _ ≤ ∑ s : State n, |∑ ω : Fin K → Site n → Bool,
                torusWeight n p K s ω * ∏ i : Fin 4, siteObs isDiff s (execFin (torusGraph n) false s ω) (v i)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ s : State n, ∑ ω : Fin K → Site n → Bool,
                |torusWeight n p K s ω * ∏ i : Fin 4, siteObs isDiff s (execFin (torusGraph n) false s ω) (v i)| :=
              Finset.sum_le_sum (fun s _ => Finset.abs_sum_le_sum_abs _ _)
          _ ≤ ∑ s : State n, ∑ ω : Fin K → Site n → Bool, torusWeight n p K s ω := by
              apply Finset.sum_le_sum; intro s _
              apply Finset.sum_le_sum; intro ω _
              rw [abs_mul, abs_of_nonneg (torusWeight_nonneg n hp0.le hp1 K s ω)]
              have hprod : |∏ i : Fin 4, siteObs isDiff s (execFin (torusGraph n) false s ω) (v i)| ≤ 1 := by
                rw [Finset.abs_prod]
                exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun i _ => abs_siteObs_le_one isDiff _ _ _)
              nlinarith [torusWeight_nonneg n hp0.le hp1 K s ω]
      have hrew : (Fintype.card (State n) : ℝ)⁻¹ * ∑ s : State n, ∑ ω : Fin K → Site n → Bool,
          clockWeight p K ω * ∏ i : Fin 4, siteObs isDiff s (execFin (torusGraph n) false s ω) (v i) =
          ∑ s : State n, ∑ ω : Fin K → Site n → Bool,
            torusWeight n p K s ω * ∏ i : Fin 4, siteObs isDiff s (execFin (torusGraph n) false s ω) (v i) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ω _
        unfold torusWeight; ring
      rw [hrew]
      exact htri.trans_eq (sum_torusWeight_eq_one n p K)
    have hge1 : 1 ≤ C4 * Real.exp (-(hloc.c / 5) * (h : ℝ)) := by
      dsimp only [C4]
      have h1 : 1 ≤ 64 * max 1 hloc.C := by have := le_max_left 1 hloc.C; linarith
      have h2 : 1 ≤ Real.exp hloc.c * Real.exp (-(hloc.c / 5) * (h : ℝ)) := by
        rw [← Real.exp_add, ← Real.exp_zero]
        apply Real.exp_le_exp.mpr
        have : (h : ℝ) ≤ 5 := by exact_mod_cast hh.le
        have := hloc.hc; nlinarith
      rw [mul_assoc]
      exact one_le_mul_of_one_le_of_one_le h1 h2
    exact hle1.trans hge1
  -- Case 2: `h ≥ 5` → set `L = h / 5 ≥ 1` (`4*L + 4 ≤ n + 3` and `2*L + 1 ≤ h`)!
  push Not at hh
  let L : ℕ := h / 5
  have h4L : 4 * L + 4 ≤ n + 3 := by
    have hhalf := quadIso_le_half n v
    dsimp [L, h]; omega
  have h2L : 2 * L + 1 ≤ h := by dsimp [L]; omega
  -- Pick the isolated index `i₀ : Fin 4` attaining `∀ j ≠ i₀, h ≤ torusDist n (v i₀) (v j)`!
  have hex_iso : ∃ i₀ : Fin 4, ∀ j : Fin 4, j ≠ i₀ → h ≤ torusDist n (v i₀) (v j) := by
    let m0 := min (torusDist n (v 0) (v 1)) (min (torusDist n (v 0) (v 2)) (torusDist n (v 0) (v 3)))
    let m1 := min (torusDist n (v 1) (v 0)) (min (torusDist n (v 1) (v 2)) (torusDist n (v 1) (v 3)))
    let m2 := min (torusDist n (v 2) (v 0)) (min (torusDist n (v 2) (v 1)) (torusDist n (v 2) (v 3)))
    let m3 := min (torusDist n (v 3) (v 0)) (min (torusDist n (v 3) (v 1)) (torusDist n (v 3) (v 2)))
    have hdef : h = max (max m0 m1) (max m2 m3) := rfl
    rcases le_total (max m0 m1) (max m2 m3) with h12 | h12
    · rw [max_eq_right h12] at hdef
      rcases le_total m2 m3 with h23 | h23
      · rw [max_eq_right h23] at hdef
        refine ⟨3, fun j hj => ?_⟩
        rw [hdef]; match j with
        | ⟨0, _⟩ => exact min_le_left _ _
        | ⟨1, _⟩ => exact (min_le_right _ _).trans (min_le_left _ _)
        | ⟨2, _⟩ => exact (min_le_right _ _).trans (min_le_right _ _)
        | ⟨3, _⟩ => exact absurd rfl hj
      · rw [max_eq_left h23] at hdef
        refine ⟨2, fun j hj => ?_⟩
        rw [hdef]; match j with
        | ⟨0, _⟩ => exact min_le_left _ _
        | ⟨1, _⟩ => exact (min_le_right _ _).trans (min_le_left _ _)
        | ⟨2, _⟩ => exact absurd rfl hj
        | ⟨3, _⟩ => exact (min_le_right _ _).trans (min_le_right _ _)
    · rw [max_eq_left h12] at hdef
      rcases le_total m0 m1 with h01 | h01
      · rw [max_eq_right h01] at hdef
        refine ⟨1, fun j hj => ?_⟩
        rw [hdef]; match j with
        | ⟨0, _⟩ => exact min_le_left _ _
        | ⟨1, _⟩ => exact absurd rfl hj
        | ⟨2, _⟩ => exact (min_le_right _ _).trans (min_le_left _ _)
        | ⟨3, _⟩ => exact (min_le_right _ _).trans (min_le_right _ _)
      · rw [max_eq_left h01] at hdef
        refine ⟨0, fun j hj => ?_⟩
        rw [hdef]; match j with
        | ⟨0, _⟩ => exact absurd rfl hj
        | ⟨1, _⟩ => exact min_le_left _ _
        | ⟨2, _⟩ => exact (min_le_right _ _).trans (min_le_left _ _)
        | ⟨3, _⟩ => exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨i₀, hi₀⟩ := hex_iso
  -- Define raw & centered local approximations for each `i : Fin 4`!
  let rawLoc (i : Fin 4) (s : State n) (ω : Fin K → Site n → Bool) : ℝ :=
    (if localFinal n L K (v i) s ω = true then 1 else 0) -
    (if isDiff then (if s (v i) = true then 1 else 0) else 1 / 2)
  let meanLoc (i : Fin 4) : ℝ :=
    ∑ s : State n, ∑ ω : Fin K → Site n → Bool, torusWeight n p K s ω * rawLoc i s ω
  let Yloc (i : Fin 4) (s : State n) (ω : Fin K → Site n → Bool) : ℝ :=
    rawLoc i s ω - meanLoc i
  let Ytrue (i : Fin 4) (s : State n) (ω : Fin K → Site n → Bool) : ℝ :=
    siteObs isDiff s (execFin (torusGraph n) false s ω) (v i)
  have hraw_le : ∀ i s ω, |rawLoc i s ω| ≤ 1 := by
    intro i s ω; unfold rawLoc; cases isDiff <;> cases localFinal n L K (v i) s ω <;> cases s (v i) <;> norm_num
  have hmean_le : ∀ i, |meanLoc i| ≤ 1 := by
    intro i
    calc
      |meanLoc i| ≤ ∑ s, ∑ ω, |torusWeight n p K s ω * rawLoc i s ω| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ s, ∑ ω, torusWeight n p K s ω := by
          apply Finset.sum_le_sum; intro s _
          apply Finset.sum_le_sum; intro ω _
          rw [abs_mul, abs_of_nonneg (torusWeight_nonneg n hp0.le hp1 K s ω)]
          nlinarith [hraw_le i s ω, torusWeight_nonneg n hp0.le hp1 K s ω]
      _ = 1 := sum_torusWeight_eq_one n p K
  have hYloc_le : ∀ i s ω, |Yloc i s ω| ≤ 2 := fun i s ω =>
    (abs_sub _ _).trans (by linarith [hraw_le i s ω, hmean_le i])
  -- Mean of `Ytrue i` is 0 by bit-flip symmetry (`clockExp_flip`)!
  have hYtrue_mean0 : ∀ i : Fin 4,
      ∑ s : State n, ∑ ω : Fin K → Site n → Bool, torusWeight n p K s ω * Ytrue i s ω = 0 := by
    intro i
    have hclk_eq : clockExp n p K (fun s t => siteObs isDiff s t (v i)) =
        ∑ s : State n, ∑ ω : Fin K → Site n → Bool, torusWeight n p K s ω * Ytrue i s ω := by
      unfold clockExp torusWeight Ytrue
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ω _; ring
    rw [← hclk_eq]
    have hf := clockExp_flip n p K (fun s t => siteObs isDiff s t (v i))
    have hneg : clockExp n p K (fun s t => siteObs isDiff (fun u => !s u) (fun u => !t u) (v i)) =
        -clockExp n p K (fun s t => siteObs isDiff s t (v i)) := by
      simp_rw [siteObs_not]
      unfold clockExp; simp_rw [mul_neg, Finset.sum_neg_distrib, mul_neg]
    linarith
  -- Error between `Ytrue i` and `Yloc i` in `L¹` is at most `2 * hloc.C * exp (-hloc.c * L)`!
  have hL1_err : ∀ i : Fin 4,
      ∑ s : State n, ∑ ω : Fin K → Site n → Bool, torusWeight n p K s ω * |Ytrue i s ω - Yloc i s ω| ≤
      2 * hloc.C * Real.exp (-hloc.c * (L : ℝ)) := by
    intro i
    have hraw_err : ∑ s : State n, ∑ ω : Fin K → Site n → Bool,
        torusWeight n p K s ω * |Ytrue i s ω - rawLoc i s ω| ≤
        hloc.C * Real.exp (-hloc.c * (L : ℝ)) := by
      refine (Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun ω _ => ?_).trans
        (hloc.approx n L h4L (v i) hp0 hp_le K hKp)
      apply mul_le_mul_of_nonneg_left _ (torusWeight_nonneg n hp0.le hp1 K s ω)
      unfold Ytrue rawLoc siteObs
      by_cases heq : execFin (torusGraph n) false s ω (v i) = localFinal n L K (v i) s ω
      · simp [heq]
      · simp only [heq, ne_eq, not_false_eq_true, ↓reduceIte, sub_sub_sub_cancel_right]
        cases execFin (torusGraph n) false s ω (v i) <;>
          cases localFinal n L K (v i) s ω <;> norm_num
    have hmean_err : |meanLoc i| ≤ hloc.C * Real.exp (-hloc.c * (L : ℝ)) := by
      have hsub : meanLoc i = -(∑ s, ∑ ω, torusWeight n p K s ω * (Ytrue i s ω - rawLoc i s ω)) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, hYtrue_mean0 i, zero_sub, neg_neg]
        rfl
      rw [hsub, abs_neg]
      calc
        _ ≤ ∑ s, ∑ ω, |torusWeight n p K s ω * (Ytrue i s ω - rawLoc i s ω)| :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => Finset.abs_sum_le_sum_abs _ _)
        _ = ∑ s, ∑ ω, torusWeight n p K s ω * |Ytrue i s ω - rawLoc i s ω| := by
            apply Finset.sum_congr rfl; intro s _
            apply Finset.sum_congr rfl; intro ω _
            rw [abs_mul, abs_of_nonneg (torusWeight_nonneg n hp0.le hp1 K s ω)]
        _ ≤ hloc.C * Real.exp (-hloc.c * (L : ℝ)) := hraw_err
    calc
      ∑ s, ∑ ω, torusWeight n p K s ω * |Ytrue i s ω - Yloc i s ω|
          ≤ ∑ s, ∑ ω, torusWeight n p K s ω * (|Ytrue i s ω - rawLoc i s ω| + |meanLoc i|) := by
            apply Finset.sum_le_sum; intro s _
            apply Finset.sum_le_sum; intro ω _
            apply mul_le_mul_of_nonneg_left _ (torusWeight_nonneg n hp0.le hp1 K s ω)
            have : Ytrue i s ω - Yloc i s ω = (Ytrue i s ω - rawLoc i s ω) + meanLoc i := by
              unfold Yloc; ring
            rw [this]; exact abs_add_le _ _
      _ = (∑ s, ∑ ω, torusWeight n p K s ω * |Ytrue i s ω - rawLoc i s ω|) +
          (∑ s, ∑ ω, torusWeight n p K s ω) * |meanLoc i| := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      _ ≤ hloc.C * Real.exp (-hloc.c * (L : ℝ)) + 1 * (hloc.C * Real.exp (-hloc.c * (L : ℝ))) := by
            rw [sum_torusWeight_eq_one]; linarith
      _ = 2 * hloc.C * Real.exp (-hloc.c * (L : ℝ)) := by ring
  -- Key independence: `E[∏ i, Yloc i] = 0` because `embedBox n L (v i₀)` is disjoint from `embedBox n L (v j)` (`j ≠ i₀`)!
  have hYloc_prod_zero :
      ∑ s : State n, ∑ ω : Fin K → Site n → Bool,
        torusWeight n p K s ω * (∏ i : Fin 4, Yloc i s ω) = 0 := by
    let S : Finset (Site n) := Finset.univ.image (embedBox n L (v i₀))
    have hmem_i0 : ∀ u : Fin (2 * L + 1) × Fin (2 * L + 1), embedBox n L (v i₀) u ∈ S :=
      fun u => Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩
    have hnotmem_other : ∀ j : Fin 4, j ≠ i₀ → ∀ u : Fin (2 * L + 1) × Fin (2 * L + 1),
        embedBox n L (v j) u ∉ S := by
      intro j hj u hmem
      obtain ⟨u0, _, hu0⟩ := Finset.mem_image.mp hmem
      exact embedBox_disjoint_wide n L h4L (h2L.trans (hi₀ j hj)) u0 u hu0
    have hmem_i0_v : v i₀ ∈ S := embedBox_center n L (v i₀) ▸ hmem_i0 (boxCenter L)
    have hnotmem_other_v : ∀ j : Fin 4, j ≠ i₀ → v j ∉ S :=
      fun j hj => embedBox_center n L (v j) ▸ hnotmem_other j hj (boxCenter L)
    -- Write `Yloc i₀` as a function of `(s|_S, ω|_S)` and `∏_{j ≠ i₀} Yloc j` as a function of `(s|_{Sᶜ}, ω|_{Sᶜ})`!
    let f1 : ({w // w ∈ S} → Bool) → (Fin K → {w // w ∈ S} → Bool) → ℝ := fun s₁ ω₁ =>
      ((if execFin (boxGraph (2 * L + 1)) false (fun u => s₁ ⟨embedBox n L (v i₀) u, hmem_i0 u⟩)
            (fun t u => ω₁ t ⟨embedBox n L (v i₀) u, hmem_i0 u⟩) (boxCenter L) = true then (1 : ℝ) else 0) -
       (if isDiff then (if s₁ ⟨v i₀, hmem_i0_v⟩ = true then 1 else 0) else 1 / 2)) -
      meanLoc i₀
    let f2 : ({w // w ∉ S} → Bool) → (Fin K → {w // w ∉ S} → Bool) → ℝ := fun s₂ ω₂ =>
      ∏ j ∈ Finset.univ.erase i₀,
        if hj : j ≠ i₀ then
          ((if execFin (boxGraph (2 * L + 1)) false
                (fun u => s₂ ⟨embedBox n L (v j) u, hnotmem_other j hj u⟩)
                (fun t u => ω₂ t ⟨embedBox n L (v j) u, hnotmem_other j hj u⟩) (boxCenter L) = true
            then (1 : ℝ) else 0) -
           (if isDiff then (if s₂ ⟨v j, hnotmem_other_v j hj⟩ = true then 1 else 0) else 1 / 2)) -
          meanLoc j
        else 1
    have hprod_eq : ∀ s ω,
        (∏ i : Fin 4, Yloc i s ω) =
        f1 (fun w => s w.1) (fun t w => ω t w.1) * f2 (fun w => s w.1) (fun t w => ω t w.1) := by
      intro s ω
      rw [← Finset.mul_prod_erase Finset.univ (fun i => Yloc i s ω) (Finset.mem_univ i₀)]
      congr 1
      apply Finset.prod_congr rfl; intro j hj
      have hne : j ≠ i₀ := Finset.ne_of_mem_erase hj
      dsimp only [f2]
      rw [dif_pos hne]
      rfl
    have htw : ∀ s ω, torusWeight n p K s ω = prodWeightH2 (Site n) p K s ω := fun _ _ => rfl
    simp_rw [hprod_eq, htw]
    rw [sum_prodWeight_splitH2 S p K f1 f2]
    -- Show the first factor equals `∑ s ω, torusWeight * Yloc i₀ = meanLoc i₀ - meanLoc i₀ = 0`!
    have hf1_zero : (∑ s₁ : {w // w ∈ S} → Bool, ∑ ω₁ : Fin K → {w // w ∈ S} → Bool,
        prodWeightH2 {w // w ∈ S} p K s₁ ω₁ * f1 s₁ ω₁) = 0 := by
      have h1 := sum_prodWeight_splitH2 S p K f1 (fun _ _ => (1 : ℝ))
      simp_rw [mul_one] at h1
      rw [sum_prodWeight_eq_oneH2, mul_one] at h1
      rw [← h1]
      have hrew : ∀ s ω, f1 (fun w => s w.1) (fun t w => ω t w.1) = Yloc i₀ s ω := fun _ _ => rfl
      simp_rw [hrew, ← htw, Yloc, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        sum_torusWeight_eq_one, one_mul]
      exact sub_self (meanLoc i₀)
    rw [hf1_zero, zero_mul]
  -- Telescoping bound: `|∏ a_i - ∏ b_i| ≤ 8 * ∑ |a_i - b_i|` when `|a_i| ≤ 1, |b_i| ≤ 2`!
  have hteles : ∀ (a b : Fin 4 → ℝ), (∀ i, |a i| ≤ 1) → (∀ i, |b i| ≤ 2) →
      |∏ i : Fin 4, a i - ∏ i : Fin 4, b i| ≤ 8 * ∑ i : Fin 4, |a i - b i| := by
    intro a b ha hb
    rw [Fin.prod_univ_four, Fin.prod_univ_four, Fin.sum_univ_four]
    have hdecomp : a 0 * a 1 * a 2 * a 3 - b 0 * b 1 * b 2 * b 3 =
        (a 0 - b 0) * (a 1 * a 2 * a 3) +
        b 0 * (a 1 - b 1) * (a 2 * a 3) +
        (b 0 * b 1) * (a 2 - b 2) * a 3 +
        (b 0 * b 1 * b 2) * (a 3 - b 3) := by ring
    rw [hdecomp]
    have h0 := ha 0; have h1 := ha 1; have h2 := ha 2; have h3 := ha 3
    have g0 := hb 0; have g1 := hb 1; have g2 := hb 2; have g3 := hb 3
    have ha12 : |a 1| * |a 2| ≤ 1 := by
      simpa using mul_le_mul h1 h2 (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    have ha123 : |a 1| * |a 2| * |a 3| ≤ 1 := by
      simpa using mul_le_mul ha12 h3 (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    have ha23 : |a 2| * |a 3| ≤ 1 := by
      simpa using mul_le_mul h2 h3 (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    have hb01 : |b 0| * |b 1| ≤ 4 := by
      calc |b 0| * |b 1| ≤ 2 * 2 := mul_le_mul g0 g1 (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
        _ = 4 := by norm_num
    have hb012 : |b 0| * |b 1| * |b 2| ≤ 8 := by
      calc |b 0| * |b 1| * |b 2| ≤ 4 * 2 := mul_le_mul hb01 g2 (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 4)
        _ = 8 := by norm_num
    have t1 : |(a 0 - b 0) * (a 1 * a 2 * a 3)| ≤ 1 * |a 0 - b 0| := by
      rw [abs_mul, abs_mul, abs_mul, mul_comm |a 0 - b 0|]
      exact mul_le_mul_of_nonneg_right ha123 (abs_nonneg _)
    have t2 : |b 0 * (a 1 - b 1) * (a 2 * a 3)| ≤ 2 * |a 1 - b 1| := by
      rw [abs_mul, abs_mul, abs_mul]
      have hprod : |b 0| * (|a 2| * |a 3|) ≤ 2 := by
        simpa using mul_le_mul g0 ha23 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num : (0 : ℝ) ≤ 2)
      calc |b 0| * |a 1 - b 1| * (|a 2| * |a 3|) = (|b 0| * (|a 2| * |a 3|)) * |a 1 - b 1| := by ring
        _ ≤ 2 * |a 1 - b 1| := mul_le_mul_of_nonneg_right hprod (abs_nonneg _)
    have t3 : |(b 0 * b 1) * (a 2 - b 2) * a 3| ≤ 4 * |a 2 - b 2| := by
      rw [abs_mul, abs_mul, abs_mul]
      have hprod : |b 0| * |b 1| * |a 3| ≤ 4 := by
        simpa using mul_le_mul hb01 h3 (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 4)
      calc |b 0| * |b 1| * |a 2 - b 2| * |a 3| = (|b 0| * |b 1| * |a 3|) * |a 2 - b 2| := by ring
        _ ≤ 4 * |a 2 - b 2| := mul_le_mul_of_nonneg_right hprod (abs_nonneg _)
    have t4 : |(b 0 * b 1 * b 2) * (a 3 - b 3)| ≤ 8 * |a 3 - b 3| := by
      rw [abs_mul, abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right hb012 (abs_nonneg _)
    have htri : |((a 0 - b 0) * (a 1 * a 2 * a 3) + b 0 * (a 1 - b 1) * (a 2 * a 3) +
        (b 0 * b 1) * (a 2 - b 2) * a 3) + (b 0 * b 1 * b 2) * (a 3 - b 3)| ≤
        |(a 0 - b 0) * (a 1 * a 2 * a 3)| + |b 0 * (a 1 - b 1) * (a 2 * a 3)| +
        |(b 0 * b 1) * (a 2 - b 2) * a 3| + |(b 0 * b 1 * b 2) * (a 3 - b 3)| := by
      have hA := abs_add_le ((a 0 - b 0) * (a 1 * a 2 * a 3) + b 0 * (a 1 - b 1) * (a 2 * a 3) +
        (b 0 * b 1) * (a 2 - b 2) * a 3) ((b 0 * b 1 * b 2) * (a 3 - b 3))
      have hB := abs_add_le ((a 0 - b 0) * (a 1 * a 2 * a 3) + b 0 * (a 1 - b 1) * (a 2 * a 3))
        ((b 0 * b 1) * (a 2 - b 2) * a 3)
      have hC := abs_add_le ((a 0 - b 0) * (a 1 * a 2 * a 3)) (b 0 * (a 1 - b 1) * (a 2 * a 3))
      linarith
    linarith [abs_nonneg (a 0 - b 0), abs_nonneg (a 1 - b 1), abs_nonneg (a 2 - b 2), abs_nonneg (a 3 - b 3)]
  -- Combine!
  have hrew_clk : clockExp n p K (fun s t => ∏ i : Fin 4, siteObs isDiff s t (v i)) =
      ∑ s : State n, ∑ ω : Fin K → Site n → Bool,
        torusWeight n p K s ω * (∏ i : Fin 4, Ytrue i s ω - ∏ i : Fin 4, Yloc i s ω) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, hYloc_prod_zero, sub_zero]
    unfold clockExp torusWeight Ytrue
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ω _; ring
  rw [hrew_clk]
  calc
    |∑ s, ∑ ω, torusWeight n p K s ω * (∏ i : Fin 4, Ytrue i s ω - ∏ i : Fin 4, Yloc i s ω)|
        ≤ ∑ s, ∑ ω, torusWeight n p K s ω * |∏ i : Fin 4, Ytrue i s ω - ∏ i : Fin 4, Yloc i s ω| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ω _ => ?_))
          rw [abs_mul, abs_of_nonneg (torusWeight_nonneg n hp0.le hp1 K s ω)]
    _ ≤ ∑ s, ∑ ω, torusWeight n p K s ω * (8 * ∑ i : Fin 4, |Ytrue i s ω - Yloc i s ω|) := by
          apply Finset.sum_le_sum; intro s _
          apply Finset.sum_le_sum; intro ω _
          exact mul_le_mul_of_nonneg_left
            (hteles _ _ (fun i => abs_siteObs_le_one isDiff _ _ _) (fun i => hYloc_le i s ω))
            (torusWeight_nonneg n hp0.le hp1 K s ω)
    _ = 8 * ∑ i : Fin 4, ∑ s, ∑ ω, torusWeight n p K s ω * |Ytrue i s ω - Yloc i s ω| := by
          have h1 : ∀ s ω, torusWeight n p K s ω * (8 * ∑ i : Fin 4, |Ytrue i s ω - Yloc i s ω|) =
              8 * ∑ i : Fin 4, torusWeight n p K s ω * |Ytrue i s ω - Yloc i s ω| := by
            intro s ω
            simp_rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro i _; ring
          simp_rw [h1]
          have h2 : ∑ s : State n, ∑ ω : Fin K → Site n → Bool,
                (8 * ∑ i : Fin 4, torusWeight n p K s ω * |Ytrue i s ω - Yloc i s ω|) =
              8 * ∑ s : State n, ∑ ω : Fin K → Site n → Bool,
                ∑ i : Fin 4, torusWeight n p K s ω * |Ytrue i s ω - Yloc i s ω| := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _; rw [Finset.mul_sum]
          rw [h2]
          congr 1
          trans (∑ s, ∑ i : Fin 4, ∑ ω, torusWeight n p K s ω * |Ytrue i s ω - Yloc i s ω|)
          · apply Finset.sum_congr rfl; intro s _; exact Finset.sum_comm
          · exact Finset.sum_comm
    _ ≤ 8 * ∑ _i : Fin 4, (2 * hloc.C * Real.exp (-hloc.c * (L : ℝ))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hL1_err i) (by norm_num)
    _ = 64 * hloc.C * Real.exp (-hloc.c * (L : ℝ)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
    _ ≤ C4 * Real.exp (-(hloc.c / 5) * (h : ℝ)) := by
          dsimp only [C4]
          rw [mul_assoc (64 * max 1 hloc.C), ← Real.exp_add]
          apply mul_le_mul (by linarith [le_max_right 1 hloc.C]) _ (Real.exp_pos _).le (by positivity)
          apply Real.exp_le_exp.mpr
          have hdiv : (h : ℝ) ≤ 5 * (L : ℝ) + 5 := by exact_mod_cast (show h ≤ 5 * (h / 5) + 5 by omega)
          have := hloc.hc; nlinarith

/-- Finite weighted polynomial-exponential sum bound: for any `α > 0`, there is `C_sum > 0`
independent of `M` such that `∑ k ∈ range M, (2*k + 1)^6 * exp (-α * k) ≤ C_sum`. -/
lemma sum_poly6_exp_le {α : ℝ} (hα : 0 < α) :
    ∃ C_sum : ℝ, 0 < C_sum ∧ ∀ M : ℕ,
      ∑ k ∈ Finset.range M, ((2 * (k : ℝ) + 1) ^ 6) * Real.exp (-α * (k : ℝ)) ≤ C_sum := by
  let β : ℝ := α / 12
  have hβ : 0 < β := by positivity
  -- `2*k + 1 ≤ (2 / β + 1) * exp (β * k)` by `1 + β*k ≤ exp (β*k)`!
  have hlin : ∀ k : ℕ, 2 * (k : ℝ) + 1 ≤ (2 / β + 1) * Real.exp (β * (k : ℝ)) := by
    intro k
    have h1 := Real.add_one_le_exp (β * (k : ℝ))
    have h2 : (2 / β + 1) * (β * (k : ℝ) + 1) = 2 * (k : ℝ) + β * (k : ℝ) + 2 / β + 1 := by
      field_simp [hβ.ne']; ring
    have h3 : 2 * (k : ℝ) + 1 ≤ (2 / β + 1) * (β * (k : ℝ) + 1) := by
      rw [h2]; linarith [mul_nonneg hβ.le (Nat.cast_nonneg k), div_pos (by norm_num : (0 : ℝ) < 2) hβ]
    exact h3.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
  let r : ℝ := Real.exp (-(α / 2))
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  refine ⟨(2 / β + 1) ^ 6 * (1 - r)⁻¹, by positivity, fun M => ?_⟩
  have hterm : ∀ k : ℕ, ((2 * (k : ℝ) + 1) ^ 6) * Real.exp (-α * (k : ℝ)) ≤
      (2 / β + 1) ^ 6 * r ^ k := by
    intro k
    have hpow := pow_le_pow_left₀ (by positivity) (hlin k) 6
    rw [mul_pow, ← Real.exp_nat_mul] at hpow
    have hmul := mul_le_mul_of_nonneg_right hpow (Real.exp_pos (-α * (k : ℝ))).le
    refine hmul.trans_eq ?_
    rw [mul_assoc, ← Real.exp_add]
    congr 1
    dsimp [r, β]
    rw [← Real.exp_nat_mul]
    congr 1; ring
  calc
    ∑ k ∈ Finset.range M, ((2 * (k : ℝ) + 1) ^ 6) * Real.exp (-α * (k : ℝ))
        ≤ ∑ k ∈ Finset.range M, (2 / β + 1) ^ 6 * r ^ k := Finset.sum_le_sum (fun k _ => hterm k)
    _ = (2 / β + 1) ^ 6 * ∑ k ∈ Finset.range M, r ^ k := (Finset.mul_sum _ _ _).symm
    _ ≤ (2 / β + 1) ^ 6 * (1 - r)⁻¹ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [geom_sum_eq hr1.ne, inv_eq_one_div,
              show (r ^ M - 1) / (r - 1) = (1 - r ^ M) / (1 - r) by rw [← neg_div_neg_eq]; congr 1 <;> ring]
          exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 M]) (by linarith)

private lemma clockExp_pow4_eq_sum (n : ℕ) (p : ℝ) (K : ℕ) (f : State n → State n → Site n → ℝ) :
    clockExp n p K (fun s t => (∑ v : Site n, f s t v) ^ 4) =
      ∑ v : Fin 4 → Site n, clockExp n p K (fun s t => ∏ i : Fin 4, f s t (v i)) := by
  unfold clockExp
  have hlhs : (Fintype.card (State n) : ℝ)⁻¹ * ∑ s : State n, ∑ ω : Fin K → Site n → Bool,
        clockWeight p K ω * (∑ v : Site n, f s (execFin (torusGraph n) false s ω) v) ^ 4 =
      ∑ s : State n, ∑ ω : Fin K → Site n → Bool, ∑ v : Fin 4 → Site n,
        (Fintype.card (State n) : ℝ)⁻¹ *
          (clockWeight p K ω * ∏ i : Fin 4, f s (execFin (torusGraph n) false s ω) (v i)) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ω _
    rw [Fintype.sum_pow, Finset.mul_sum, Finset.mul_sum]
  have hrhs : (∑ v : Fin 4 → Site n, (Fintype.card (State n) : ℝ)⁻¹ * ∑ s : State n, ∑ ω : Fin K → Site n → Bool,
        clockWeight p K ω * ∏ i : Fin 4, f s (execFin (torusGraph n) false s ω) (v i)) =
      ∑ v : Fin 4 → Site n, ∑ s : State n, ∑ ω : Fin K → Site n → Bool,
        (Fintype.card (State n) : ℝ)⁻¹ *
          (clockWeight p K ω * ∏ i : Fin 4, f s (execFin (torusGraph n) false s ω) (v i)) := by
    apply Finset.sum_congr rfl; intro v _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _
    rw [Finset.mul_sum]
  rw [hlhs, hrhs]
  trans (∑ s : State n, ∑ v : Fin 4 → Site n, ∑ ω : Fin K → Site n → Bool,
    (Fintype.card (State n) : ℝ)⁻¹ *
      (clockWeight p K ω * ∏ i : Fin 4, f s (execFin (torusGraph n) false s ω) (v i)))
  · apply Finset.sum_congr rfl; intro s _; exact Finset.sum_comm
  · exact Finset.sum_comm

private lemma sum_quadIso_bucket_le (n : ℕ) (f : (Fin 4 → Site n) → ℝ) (g : ℕ → ℝ)
    (hg_nonneg : ∀ k, 0 ≤ g k) (hfg : ∀ v, f v ≤ g (quadIso n v)) :
    ∑ v : Fin 4 → Site n, f v ≤
      ∑ k ∈ Finset.range (n + 3), ((15 * (n + 3) ^ 4 * (2 * k + 1) ^ 6 : ℕ) : ℝ) * g k := by
  have h1 : ∑ v : Fin 4 → Site n, f v ≤ ∑ v : Fin 4 → Site n, g (quadIso n v) :=
    Finset.sum_le_sum fun v _ => hfg v
  refine h1.trans ?_
  have hmap : ∀ v ∈ (Finset.univ : Finset (Fin 4 → Site n)), quadIso n v ∈ Finset.range (n + 3) :=
    fun v _ => Finset.mem_range.mpr (by have := quadIso_le_half n v; omega)
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  apply Finset.sum_le_sum; intro k _
  refine (Finset.sum_le_sum fun v hv => le_of_eq (congrArg g (Finset.mem_filter.mp hv).2)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hg_nonneg k)
  have hsub : ∀ {s : Finset (Fin 4 → Site n)}, (∀ v ∈ s, quadIso n v = k) →
      s.card ≤ (Finset.univ.filter (fun v : Fin 4 → Site n => quadIso n v ≤ k)).card := by
    intro s hs
    apply Finset.card_le_card_of_injOn id
    · intro v hv
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      exact le_of_eq (hs v hv)
    · intro _ _ _ _ h; exact h
  exact_mod_cast (hsub fun v hv => (Finset.mem_filter.mp hv).2).trans (card_quadIso_le n k)

private lemma clockExp_fourth_moment_le (hloc : LocalApproxSpec) (isDiff : Bool)
    {C_sum : ℝ} (hsum_le : ∀ M : ℕ,
      ∑ k ∈ Finset.range M, ((2 * (k : ℝ) + 1) ^ 6) * Real.exp (-(hloc.c / 5) * (k : ℝ)) ≤ C_sum)
    {n : ℕ} (hn : 17 ≤ n) {p : ℝ} {K : ℕ}
    (hp0 : 0 < p) (hp_le : p ≤ hloc.p₀) (hKp : hloc.T₀ ≤ (K : ℝ) * p) :
    clockExp n p K (fun s t => (∑ v : Site n, siteObs isDiff s t v) ^ 4) ≤
      15 * (64 * max 1 hloc.C * Real.exp hloc.c) * C_sum * ((n + 3 : ℝ) ^ 4) := by
  have hC4_nonneg : 0 ≤ 64 * max 1 hloc.C * Real.exp hloc.c := by
    have := hloc.hC; positivity
  rw [clockExp_pow4_eq_sum]
  refine (sum_quadIso_bucket_le n
    (fun v => clockExp n p K (fun s t => ∏ i : Fin 4, siteObs isDiff s t (v i)))
    (fun k => 64 * max 1 hloc.C * Real.exp hloc.c * Real.exp (-(hloc.c / 5) * (k : ℝ)))
    (fun k => mul_nonneg hC4_nonneg (Real.exp_pos _).le)
    (fun v => (le_abs_self _).trans (four_point_decay hloc isDiff hn v hp0 hp_le hKp))).trans ?_
  calc
    ∑ k ∈ Finset.range (n + 3),
        ((15 * (n + 3) ^ 4 * (2 * k + 1) ^ 6 : ℕ) : ℝ) *
          (64 * max 1 hloc.C * Real.exp hloc.c * Real.exp (-(hloc.c / 5) * (k : ℝ)))
        = (15 * (64 * max 1 hloc.C * Real.exp hloc.c) * ((n + 3 : ℝ) ^ 4)) *
            ∑ k ∈ Finset.range (n + 3), ((2 * (k : ℝ) + 1) ^ 6) * Real.exp (-(hloc.c / 5) * (k : ℝ)) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; push_cast; ring
    _ ≤ (15 * (64 * max 1 hloc.C * Real.exp hloc.c) * ((n + 3 : ℝ) ^ 4)) * C_sum :=
          mul_le_mul_of_nonneg_left (hsum_le (n + 3)) (by positivity)
    _ = 15 * (64 * max 1 hloc.C * Real.exp hloc.c) * C_sum * ((n + 3 : ℝ) ^ 4) := by ring

/-- **Fourth moment upper bound (`O(m^4)`)** for BOTH `F - N/2` (`isDiff = false`) and `D = F - I` (`isDiff = true`)! -/
theorem fourth_moment_upper_bound (hloc : LocalApproxSpec) (isDiff : Bool) :
    ∃ C_mom : ℝ, 0 < C_mom ∧ ∀ n : ℕ, 17 ≤ n →
      torusExp n (fun s t => (∑ v : Site n, siteObs isDiff s t v) ^ 4) ≤
        C_mom * ((n + 3 : ℝ) ^ 4) := by
  obtain ⟨C_sum, hC_sum, hsum_le⟩ := sum_poly6_exp_le (div_pos hloc.hc (by norm_num : (0 : ℝ) < 5))
  refine ⟨15 * (64 * max 1 hloc.C * Real.exp hloc.c) * C_sum, by positivity, fun n hn => ?_⟩
  apply torusExp_le_of_clockExp
  intro δ hδ
  obtain ⟨p, L_blk, K, hp0, hp_le, hp1, hKp, hK, htv, _⟩ :=
    exists_bridge_params n hloc.hp₀ hloc.hT₀ hδ
  exact ⟨p, L_blk, K, hp0.le, hp1, hK, htv,
    (clockExp_fourth_moment_le hloc isDiff hsum_le hn hp0 hp_le hKp).trans
      (le_add_of_nonneg_right hδ.le)⟩

/-! ## 3. Generic finite-support standardization + `H2` for `countLaw` and `ratioLaw` -/

/-- Generic standardization helper for any probability measure `μ` supported on `[0, B]` with `σ > 0`. -/
lemma std_properties {μ : Measure ℝ} [IsProbabilityMeasure μ] {B C : ℝ} (_hB : 0 ≤ B)
    (hsupp : ∀ᵐ y ∂μ, |y| ≤ B)
    (hσ : 0 < Real.sqrt (∫ y : ℝ, (y - ∫ z, z ∂μ) ^ 2 ∂μ))
    (h4 : (∫ y : ℝ, (y - ∫ z, z ∂μ) ^ 4 ∂μ) / (∫ y : ℝ, (y - ∫ z, z ∂μ) ^ 2 ∂μ) ^ 2 ≤ C) :
    let m := ∫ y : ℝ, y ∂μ
    let σ := Real.sqrt (∫ y : ℝ, (y - m) ^ 2 ∂μ)
    let ν := μ.map (fun y : ℝ => (y - m) / σ)
    0 < σ ∧ MemLp id 3 ν ∧ (∫ y : ℝ, y ∂ν) = 0 ∧
      (∫ y : ℝ, y ^ 2 ∂ν) = 1 ∧ (∫ y : ℝ, |y| ^ 3 ∂ν) ≤ 1 + C := by
  intro m σ ν
  have hvar_pos : 0 < ∫ y : ℝ, (y - m) ^ 2 ∂μ := by
    by_contra hle; push Not at hle
    have : σ = 0 := Real.sqrt_eq_zero_of_nonpos hle
    linarith
  have hσ_sq : σ ^ 2 = ∫ y : ℝ, (y - m) ^ 2 ∂μ := Real.sq_sqrt hvar_pos.le
  have hmeas : AEMeasurable (fun y : ℝ => (y - m) / σ) μ := by fun_prop
  have hbound_id : ∀ᵐ y ∂μ, ‖y‖ ≤ B := hsupp
  have hint_id : Integrable (fun y : ℝ => y) μ :=
    Integrable.of_bound (by fun_prop) B hbound_id
  have hbound_std : ∀ᵐ y ∂μ, ‖(y - m) / σ‖ ≤ (B + |m|) / σ := by
    filter_upwards [hsupp] with y hy
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hσ]
    exact div_le_div_of_nonneg_right ((abs_sub y m).trans (by linarith)) hσ.le
  have hmem3 : MemLp id 3 ν := by
    rw [memLp_map_measure_iff (by fun_prop) hmeas]
    exact MemLp.of_bound (by fun_prop) ((B + |m|) / σ) hbound_std
  refine ⟨hσ, hmem3, ?_, ?_, ?_⟩
  · -- Mean 0
    rw [integral_map hmeas (by fun_prop)]
    simp_rw [div_eq_mul_inv, integral_mul_const]
    rw [integral_sub hint_id (integrable_const m), integral_const, probReal_univ, one_smul]
    simp [m]
  · -- Variance 1
    rw [integral_map hmeas (by fun_prop)]
    simp_rw [div_pow, div_eq_mul_inv, integral_mul_const]
    rw [hσ_sq, mul_inv_cancel₀ hvar_pos.ne']
  · -- Third moment ≤ 1 + fourth moment ≤ 1 + C
    rw [integral_map hmeas (by fun_prop)]
    have hpt : ∀ y : ℝ, |(y - m) / σ| ^ 3 ≤ 1 + ((y - m) / σ) ^ 4 := by
      intro y
      have ha : 0 ≤ |(y - m) / σ| := abs_nonneg _
      have hsq : |(y - m) / σ| ^ 4 = ((y - m) / σ) ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
      rw [← hsq]
      by_cases hle1 : |(y - m) / σ| ≤ 1
      · nlinarith [pow_nonneg ha 2, pow_nonneg ha 3]
      · nlinarith [pow_nonneg ha 2, pow_nonneg ha 3]
    have hint3 : Integrable (fun y : ℝ => |(y - m) / σ| ^ 3) μ := by
      refine Integrable.of_bound (by fun_prop) (((B + |m|) / σ) ^ 3) ?_
      filter_upwards [hbound_std] with y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (abs_nonneg _) (Real.norm_eq_abs _ ▸ hy) 3
    have hint4 : Integrable (fun y : ℝ => ((y - m) / σ) ^ 4) μ := by
      refine Integrable.of_bound (by fun_prop) (((B + |m|) / σ) ^ 4) ?_
      filter_upwards [hbound_std] with y hy
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (Real.norm_eq_abs _ ▸ hy) 4
    calc
      ∫ y : ℝ, |(y - m) / σ| ^ 3 ∂μ
          ≤ ∫ y : ℝ, (1 + ((y - m) / σ) ^ 4) ∂μ :=
            integral_mono hint3 ((integrable_const 1).add hint4) hpt
      _ = 1 + (∫ y : ℝ, (y - m) ^ 4 ∂μ) / (∫ y : ℝ, (y - m) ^ 2 ∂μ) ^ 2 := by
            rw [integral_add (integrable_const 1) hint4, integral_const, probReal_univ, one_smul]
            congr 1
            simp_rw [div_pow, div_eq_mul_inv, integral_mul_const]
            rw [show σ ^ 4 = (σ ^ 2) ^ 2 by ring, hσ_sq]
      _ ≤ 1 + C := by linarith

/-- Support bound `|y| ≤ (n + 3)^2` a.e. for both `countLaw n` and `ratioLaw n`. -/
lemma ae_bound_countLaw (n : ℕ) : ∀ᵐ y ∂countLaw n, |y| ≤ ((n + 3) ^ 2 : ℝ) := by
  have hmeas : MeasurableSet {y : ℝ | ¬ |y| ≤ ((n + 3) ^ 2 : ℝ)} :=
    (isClosed_le continuous_abs continuous_const).measurableSet.compl
  have hzero : (countLaw n) {y : ℝ | ¬ |y| ≤ ((n + 3) ^ 2 : ℝ)} = 0 := by
    unfold countLaw
    rw [PMF.toMeasure_apply_eq_zero_iff _ hmeas, Set.disjoint_left]
    intro y hy_supp hy_set
    have hy' : ((n + 3) ^ 2 : ℝ) < |y| := not_le.mp hy_set
    apply hy_supp
    rw [PMF.bind_apply, ENNReal.tsum_eq_zero]
    intro s
    rw [mul_eq_zero]; right
    rw [PMF.map_apply, ENNReal.tsum_eq_zero]
    intro t
    split_ifs with heq
    · exfalso
      have hle : (ones t : ℝ) ≤ ((n + 3) ^ 2 : ℝ) := by
        have h1 : ones t ≤ Fintype.card (Site n) := Finset.card_le_univ _
        have h2 : Fintype.card (Site n) = (n + 3) ^ 2 := by simp [Site, sq]
        exact_mod_cast (h1.trans_eq h2)
      rw [heq, abs_of_nonneg (Nat.cast_nonneg _)] at hy'
      linarith
    · rfl
  exact mem_ae_iff.mpr hzero

lemma ae_bound_ratioLaw (n : ℕ) : ∀ᵐ y ∂ratioLaw n, |y| ≤ ((n + 3) ^ 2 : ℝ) := by
  have hmeas : MeasurableSet {y : ℝ | ¬ |y| ≤ ((n + 3) ^ 2 : ℝ)} :=
    (isClosed_le continuous_abs continuous_const).measurableSet.compl
  have hzero : (ratioLaw n) {y : ℝ | ¬ |y| ≤ ((n + 3) ^ 2 : ℝ)} = 0 := by
    unfold ratioLaw
    rw [PMF.toMeasure_apply_eq_zero_iff _ hmeas, Set.disjoint_left]
    intro y hy_supp hy_set
    have hy' : ((n + 3) ^ 2 : ℝ) < |y| := not_le.mp hy_set
    apply hy_supp
    rw [PMF.bind_apply, ENNReal.tsum_eq_zero]
    intro s
    by_cases hs : s ∈ nonemptyStarts n
    · rw [mul_eq_zero]; right
      rw [PMF.map_apply, ENNReal.tsum_eq_zero]
      intro t
      split_ifs with heq
      · exfalso
        have hs_pos : 1 ≤ ones s := (Finset.mem_filter.mp hs).2
        have hle : (ones t : ℝ) / (ones s : ℝ) ≤ ((n + 3) ^ 2 : ℝ) := by
          have h1 : (ones t : ℝ) ≤ ((n + 3) ^ 2 : ℝ) := by
            have : ones t ≤ Fintype.card (Site n) := Finset.card_le_univ _
            have h2 : Fintype.card (Site n) = (n + 3) ^ 2 := by simp [Site, sq]
            exact_mod_cast (this.trans_eq h2)
          have h2 : (1 : ℝ) ≤ (ones s : ℝ) := by exact_mod_cast hs_pos
          exact (div_le_self (Nat.cast_nonneg _) h2).trans h1
        rw [heq, abs_of_nonneg (by positivity)] at hy'
        linarith
      · rfl
    · rw [mul_eq_zero]; left
      exact PMF.uniformOfFinset_apply_of_notMem _ hs
  exact mem_ae_iff.mpr hzero

/-- **H2 for `countLaw`**! -/
theorem H2_countLaw (hloc : LocalApproxSpec) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      let μ := countLaw n
      let m := ∫ y : ℝ, y ∂μ
      let σ := Real.sqrt (∫ y : ℝ, (y - m) ^ 2 ∂μ)
      let ν := μ.map (fun y : ℝ => (y - m) / σ)
      0 < σ ∧ MemLp id 3 ν ∧ (∫ y : ℝ, y ∂ν) = 0 ∧
        (∫ y : ℝ, y ^ 2 ∂ν) = 1 ∧ (∫ y : ℝ, |y| ^ 3 ∂ν) ≤ C := by
  obtain ⟨C_mom, hC_mom, h4⟩ := fourth_moment_upper_bound hloc false
  let C_ratio : ℝ := C_mom * ((2 : ℝ) ^ 41) ^ 2
  refine ⟨1 + C_ratio, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 17] with n hn
  have hmean : ∫ y : ℝ, y ∂countLaw n = ((n + 3) ^ 2 : ℝ) / 2 := integral_countLaw_id n
  have hvar : ∫ y : ℝ, (y - ∫ z, z ∂countLaw n) ^ 2 ∂countLaw n =
      torusExp n (fun _ t => ((ones t : ℝ) - ((n + 3) ^ 2 : ℝ) / 2) ^ 2) := by
    rw [hmean, integral_countLaw]; rfl
  have hfour : ∫ y : ℝ, (y - ∫ z, z ∂countLaw n) ^ 4 ∂countLaw n =
      torusExp n (fun s t => (∑ v : Site n, siteObs false s t v) ^ 4) := by
    rw [hmean, integral_countLaw]
    unfold torusExp
    congr 1; apply Finset.sum_congr rfl; intro s _
    apply Finset.sum_congr rfl; intro t _
    dsimp only; rw [sum_siteObs_count]
  have hvar_lb : (1 / (2 : ℝ) ^ 41) * ((n + 3 : ℝ) ^ 2) ≤
      ∫ y : ℝ, (y - ∫ z, z ∂countLaw n) ^ 2 ∂countLaw n := by
    rw [hvar]; exact variance_count_lower_bound n (by omega)
  have hσ_pos : 0 < Real.sqrt (∫ y : ℝ, (y - ∫ z, z ∂countLaw n) ^ 2 ∂countLaw n) :=
    Real.sqrt_pos.mpr (lt_of_lt_of_le (by positivity) hvar_lb)
  have h4_le : (∫ y : ℝ, (y - ∫ z, z ∂countLaw n) ^ 4 ∂countLaw n) /
      (∫ y : ℝ, (y - ∫ z, z ∂countLaw n) ^ 2 ∂countLaw n) ^ 2 ≤ C_ratio := by
    rw [hfour]
    have hnum := h4 n hn
    have hden_pos : (0 : ℝ) < ((1 / (2 : ℝ) ^ 41) * ((n + 3 : ℝ) ^ 2)) ^ 2 := by positivity
    have hden_le : ((1 / (2 : ℝ) ^ 41) * ((n + 3 : ℝ) ^ 2)) ^ 2 ≤
        (∫ y : ℝ, (y - ∫ z, z ∂countLaw n) ^ 2 ∂countLaw n) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hvar_lb 2
    calc
      torusExp n (fun s t => (∑ v : Site n, siteObs false s t v) ^ 4) /
          (∫ y : ℝ, (y - ∫ z, z ∂countLaw n) ^ 2 ∂countLaw n) ^ 2
          ≤ (C_mom * ((n + 3 : ℝ) ^ 4)) / (((1 / (2 : ℝ) ^ 41) * ((n + 3 : ℝ) ^ 2)) ^ 2) :=
            div_le_div₀ (by positivity) hnum hden_pos hden_le
      _ = C_ratio := by
            dsimp [C_ratio]
            have hmpos : (n + 3 : ℝ) ≠ 0 := by positivity
            field_simp [hmpos]
  have : IsProbabilityMeasure (countLaw n) := PMF.toMeasure.isProbabilityMeasure _
  exact std_properties (by positivity) (ae_bound_countLaw n) hσ_pos h4_le

private lemma ratioLaw_card_inv_le (n : ℕ) :
    ((nonemptyStarts n).card : ℝ)⁻¹ ≤ 2 * (Fintype.card (State n) : ℝ)⁻¹ := by
  have hcard_state : (Fintype.card (State n) : ℝ) = (2 : ℝ) ^ ((n + 3) ^ 2) := by
    simp [State, Site, Fintype.card_bool, Fintype.card_prod, Fintype.card_fin, sq]
  have hcard_nonempty : ((nonemptyStarts n).card : ℝ) = (Fintype.card (State n) : ℝ) - 1 := by
    have hcomp : (nonemptyStarts n)ᶜ = {fun _ : Site n => false} := by
      ext s
      rw [Finset.mem_compl, Finset.mem_singleton]
      simp [nonemptyStarts, ones, Finset.filter_eq_empty_iff, funext_iff]
    have htot := Finset.card_add_card_compl (nonemptyStarts n)
    rw [hcomp, Finset.card_singleton] at htot
    have htot_r : ((nonemptyStarts n).card : ℝ) + 1 = (Fintype.card (State n) : ℝ) := by
      exact_mod_cast htot
    linarith
  have hcard_half : (Fintype.card (State n) : ℝ) / 2 ≤ ((nonemptyStarts n).card : ℝ) := by
    rw [hcard_nonempty, hcard_state]
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ ((n + 3) ^ 2) :=
      le_self_pow₀ (by norm_num) (by positivity)
    linarith
  have hpos1 : (0 : ℝ) < ((nonemptyStarts n).card : ℝ) := by
    have : (0 : ℝ) < (Fintype.card (State n) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    linarith
  have hpos2 : (0 : ℝ) < (Fintype.card (State n) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [inv_le_iff_one_le_mul₀ hpos1]
  have : 2 * (Fintype.card (State n) : ℝ)⁻¹ * ((nonemptyStarts n).card : ℝ) =
      ((nonemptyStarts n).card : ℝ) / ((Fintype.card (State n) : ℝ) / 2) := by
    field_simp [hpos2.ne']
  rw [this, one_le_div (by positivity)]; exact hcard_half

private lemma ratioLaw_le_2torus (n : ℕ) (f : ℝ → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∫ y : ℝ, f y ∂ratioLaw n ≤
    2 * torusExp n (fun s t => if s ∈ nonemptyStarts n then f ((ones t : ℝ) / (ones s : ℝ)) else 0) := by
  rw [integral_ratioLaw]
  unfold torusExp
  rw [← mul_assoc]
  have hsum_eq : ∑ s ∈ nonemptyStarts n, ∑ t : State n,
        (run ((n + 3) ^ 2) s t).toReal * f ((ones t : ℝ) / (ones s : ℝ)) =
      ∑ s : State n, ∑ t : State n,
        (run ((n + 3) ^ 2) s t).toReal *
          (if s ∈ nonemptyStarts n then f ((ones t : ℝ) / (ones s : ℝ)) else 0) := by
    trans (∑ s ∈ nonemptyStarts n, ∑ t : State n,
      (run ((n + 3) ^ 2) s t).toReal *
        (if s ∈ nonemptyStarts n then f ((ones t : ℝ) / (ones s : ℝ)) else 0))
    · apply Finset.sum_congr rfl; intro s hs
      apply Finset.sum_congr rfl; intro t _; simp [hs]
    · exact Finset.sum_subset (Finset.subset_univ _)
        (fun s _ hs => Finset.sum_eq_zero (fun t _ => by simp [hs]))
  rw [hsum_eq]
  refine mul_le_mul_of_nonneg_right (ratioLaw_card_inv_le n) ?_
  apply Finset.sum_nonneg; intro s _
  apply Finset.sum_nonneg; intro t _
  exact mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> [exact hf _; exact le_rfl])

private lemma ratioLaw_m4_bound {C_D : ℝ} (_hC_D : 0 < C_D) {n : ℕ} (hn : 17 ≤ n)
    (hsmall1 : ((n + 3 : ℝ) ^ 16) * Real.exp (-2 * (n + 3 : ℝ)) < 1 / (2 : ℝ) ^ 55)
    (hD4_n : torusExp n (fun s t => ((ones t : ℝ) - (ones s : ℝ)) ^ 4) ≤ C_D * ((n + 3 : ℝ) ^ 4)) :
    ∫ y : ℝ, ((n + 3 : ℝ) * (y - 1)) ^ 4 ∂ratioLaw n ≤ 2 * (256 * C_D + 1) := by
  let m : ℝ := (n + 3 : ℝ)
  let N : ℝ := m ^ 2
  have hm_pos : 0 < m := by positivity
  have hm_ge20 : 20 ≤ m := by dsimp [m]; exact_mod_cast (show 20 ≤ n + 3 by omega)
  have h4eq : ∀ x : ℝ, |x| ^ 4 = x ^ 4 := fun x => by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
  refine (ratioLaw_le_2torus n (fun y => (m * (y - 1)) ^ 4) (fun _ => by positivity)).trans ?_
  have hpt : ∀ s t : State n,
      (if s ∈ nonemptyStarts n then (m * ((ones t : ℝ) / (ones s : ℝ) - 1)) ^ 4 else 0) ≤
      256 * (((ones t : ℝ) - (ones s : ℝ)) ^ 4 / m ^ 4) +
      (if (ones s : ℝ) ≤ N / 4 then (2 * m ^ 3) ^ 4 else 0) := by
    intro s t
    by_cases hs : s ∈ nonemptyStarts n
    · simp only [hs, ↓reduceIte]
      have hs_pos : (1 : ℝ) ≤ (ones s : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hs).2
      by_cases hq : (ones s : ℝ) ≤ N / 4
      · rw [if_pos hq]
        have h1 : |m * ((ones t : ℝ) / (ones s : ℝ) - 1)| ≤ 2 * m ^ 3 := by
          have ht_le : (ones t : ℝ) ≤ N := by
            have hnat : ones t ≤ (n + 3) ^ 2 :=
              (Finset.card_le_univ _).trans_eq (by simp [Site, sq])
            dsimp [N, m]; exact_mod_cast hnat
          have hdiv : (ones t : ℝ) / (ones s : ℝ) ≤ N :=
            (div_le_self (Nat.cast_nonneg _) hs_pos).trans ht_le
          rw [abs_mul, abs_of_pos hm_pos]
          have hsub : |(ones t : ℝ) / (ones s : ℝ) - 1| ≤ N + 1 := by
            rw [abs_le]; constructor <;>
              linarith [div_nonneg (Nat.cast_nonneg (ones t)) (by linarith : 0 ≤ (ones s : ℝ))]
          have : m * (N + 1) ≤ 2 * m ^ 3 := by dsimp [N]; nlinarith
          exact (mul_le_mul_of_nonneg_left hsub hm_pos.le).trans this
        have h4' : (m * ((ones t : ℝ) / (ones s : ℝ) - 1)) ^ 4 ≤ (2 * m ^ 3) ^ 4 := by
          rw [← h4eq]; exact pow_le_pow_left₀ (abs_nonneg _) h1 4
        linarith [show 0 ≤ 256 * (((ones t : ℝ) - (ones s : ℝ)) ^ 4 / m ^ 4) by positivity]
      · rw [if_neg hq, add_zero]
        push Not at hq
        have heq : m * ((ones t : ℝ) / (ones s : ℝ) - 1) =
            m * ((ones t : ℝ) - (ones s : ℝ)) / (ones s : ℝ) := by
          field_simp [(by linarith : (ones s : ℝ) ≠ 0)]
        rw [heq]
        have habs : |m * ((ones t : ℝ) - (ones s : ℝ)) / (ones s : ℝ)| ≤
            4 * |(ones t : ℝ) - (ones s : ℝ)| / m := by
          rw [abs_div, abs_mul, abs_of_pos hm_pos, abs_of_pos (show (0 : ℝ) < (ones s : ℝ) by linarith)]
          rw [div_le_div_iff₀ (show (0 : ℝ) < (ones s : ℝ) by linarith) hm_pos]
          dsimp [N] at hq
          nlinarith [abs_nonneg ((ones t : ℝ) - (ones s : ℝ))]
        have hpow := pow_le_pow_left₀ (abs_nonneg _) habs 4
        rw [h4eq] at hpow
        have hrhs : (4 * |(ones t : ℝ) - (ones s : ℝ)| / m) ^ 4 =
            256 * (((ones t : ℝ) - (ones s : ℝ)) ^ 4 / m ^ 4) := by
          rw [div_pow, mul_pow, h4eq]; ring
        linarith
    · simp only [hs, ↓reduceIte]
      have h1 : 0 ≤ 256 * (((ones t : ℝ) - (ones s : ℝ)) ^ 4 / m ^ 4) := by positivity
      have h2 : 0 ≤ (if (ones s : ℝ) ≤ N / 4 then (2 * m ^ 3) ^ 4 else 0) := by split_ifs <;> positivity
      linarith
  have hle_exp : torusExp n (fun s t => if s ∈ nonemptyStarts n then (m * ((ones t : ℝ) / (ones s : ℝ) - 1)) ^ 4 else 0) ≤
      256 * (torusExp n (fun s t => ((ones t : ℝ) - (ones s : ℝ)) ^ 4) / m ^ 4) +
      (2 * m ^ 3) ^ 4 * ((Fintype.card (State n) : ℝ)⁻¹ *
        ∑ s : State n, if (ones s : ℝ) ≤ N / 4 then (1 : ℝ) else 0) := by
    have h1 : torusExp n (fun s t => if s ∈ nonemptyStarts n then (m * ((ones t : ℝ) / (ones s : ℝ) - 1)) ^ 4 else 0) ≤
        torusExp n (fun s t => 256 * (((ones t : ℝ) - (ones s : ℝ)) ^ 4 / m ^ 4) +
          (if (ones s : ℝ) ≤ N / 4 then (2 * m ^ 3) ^ 4 else 0)) := by
      unfold torusExp
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
      apply Finset.sum_le_sum; intro s _
      apply Finset.sum_le_sum; intro t _
      exact mul_le_mul_of_nonneg_left (hpt s t) ENNReal.toReal_nonneg
    rw [torusExp_add] at h1
    refine h1.trans_eq ?_
    congr 1
    · unfold torusExp
      have hinner : ∀ s : State n, ∑ t : State n,
            (run ((n + 3) ^ 2) s t).toReal * (256 * (((ones t : ℝ) - (ones s : ℝ)) ^ 4 / m ^ 4)) =
          (256 / m ^ 4) * ∑ t : State n, (run ((n + 3) ^ 2) s t).toReal * ((ones t : ℝ) - (ones s : ℝ)) ^ 4 := by
        intro s; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _; ring
      simp_rw [hinner, ← Finset.mul_sum]; ring
    · unfold torusExp
      have hrun1 : ∀ s : State n, ∑ t : State n, (run ((n + 3) ^ 2) s t).toReal = 1 := fun s => by
        have hts := (run ((n + 3) ^ 2) s).tsum_coe
        rw [tsum_fintype] at hts
        rw [← ENNReal.toReal_sum (fun t _ => PMF.apply_ne_top _ t), hts, ENNReal.toReal_one]
      have h2 : ∀ s : State n, ∑ t : State n, (run ((n + 3) ^ 2) s t).toReal *
          (if (ones s : ℝ) ≤ N / 4 then (2 * m ^ 3) ^ 4 else 0) =
          (2 * m ^ 3) ^ 4 * (if (ones s : ℝ) ≤ N / 4 then (1 : ℝ) else 0) := by
        intro s; rw [← Finset.sum_mul, hrun1 s, one_mul]; split_ifs <;> ring
      simp_rw [h2, ← Finset.mul_sum]; ring
  have htail_q : (2 * m ^ 3) ^ 4 * ((Fintype.card (State n) : ℝ)⁻¹ *
      ∑ s : State n, if (ones s : ℝ) ≤ N / 4 then (1 : ℝ) else 0) ≤ 1 := by
    have hq := hoeffding_ones_quarter n
    have h1 := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ (2 * m ^ 3) ^ 4)
    have hexp_le : Real.exp (-N / 8) ≤ Real.exp (-2 * m) := by
      apply Real.exp_le_exp.mpr; dsimp [N]; nlinarith
    have hpoly_le : (2 * m ^ 3) ^ 4 * 2 ≤ m ^ 16 := by
      have h12 : (2 * m ^ 3) ^ 4 * 2 = 32 * m ^ 12 := by ring
      have hm2 : 400 ≤ m ^ 2 := by nlinarith
      have hm4 : 32 ≤ m ^ 4 := by nlinarith
      nlinarith [pow_nonneg hm_pos.le 12]
    calc
      _ ≤ (2 * m ^ 3) ^ 4 * (2 * Real.exp (-N / 8)) := h1
      _ ≤ ((2 * m ^ 3) ^ 4 * 2) * Real.exp (-2 * m) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le (by norm_num)) (by positivity)
      _ ≤ m ^ 16 * Real.exp (-2 * m) := mul_le_mul_of_nonneg_right hpoly_le (Real.exp_pos _).le
      _ ≤ 1 := hsmall1.le.trans (by norm_num)
  have hD_term : torusExp n (fun s t => ((ones t : ℝ) - (ones s : ℝ)) ^ 4) / m ^ 4 ≤ C_D :=
    (div_le_iff₀ (by positivity : 0 < m ^ 4)).mpr hD4_n
  linarith

private lemma ratioLaw_L2_diff {C_D : ℝ} (hC_D : 0 < C_D) {n : ℕ} (hn : 17 ≤ n)
    (hsmall1 : ((n + 3 : ℝ) ^ 16) * Real.exp (-2 * (n + 3 : ℝ)) < 1 / (2 : ℝ) ^ 55)
    (hsmall2 : (256 * (C_D + 1)) / (n + 3 : ℝ) < 1 / (2 : ℝ) ^ 55)
    (hD2_n : torusExp n (fun s t => ((ones t : ℝ) - (ones s : ℝ)) ^ 2) ≤ (C_D + 1) * ((n + 3 : ℝ) ^ 2)) :
    torusExp n (fun s t =>
      if s ∈ nonemptyStarts n then
        ((n + 3 : ℝ) * ((ones t : ℝ) / (ones s : ℝ) - 1) - 2 * ((ones t : ℝ) - (ones s : ℝ)) / (n + 3 : ℝ)) ^ 2
      else 0) ≤ 1 / (2 : ℝ) ^ 53 := by
  let m : ℝ := (n + 3 : ℝ)
  let N : ℝ := m ^ 2
  have hm_pos : 0 < m := by positivity
  have hm_ge20 : 20 ≤ m := by dsimp [m]; exact_mod_cast (show 20 ≤ n + 3 by omega)
  have hpt : ∀ s t : State n,
      (if s ∈ nonemptyStarts n then
        (m * ((ones t : ℝ) / (ones s : ℝ) - 1) - 2 * ((ones t : ℝ) - (ones s : ℝ)) / m) ^ 2
       else 0) ≤
      (64 / m ^ 3) * ((ones t : ℝ) - (ones s : ℝ)) ^ 2 +
      (if m * Real.sqrt m ≤ |(ones s : ℝ) - N / 2| then (4 * m ^ 3) ^ 2 else 0) := by
    intro s t
    by_cases hs : s ∈ nonemptyStarts n
    · simp only [hs, ↓reduceIte]
      have hs_pos : (1 : ℝ) ≤ (ones s : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hs).2
      by_cases hdev : m * Real.sqrt m ≤ |(ones s : ℝ) - N / 2|
      · rw [if_pos hdev]
        have ht_le : (ones t : ℝ) ≤ N := by
          have hnat : ones t ≤ (n + 3) ^ 2 :=
            (Finset.card_le_univ _).trans_eq (by simp [Site, sq])
          dsimp [N, m]; exact_mod_cast hnat
        have hs_le : (ones s : ℝ) ≤ N := by
          have hnat : ones s ≤ (n + 3) ^ 2 :=
            (Finset.card_le_univ _).trans_eq (by simp [Site, sq])
          dsimp [N, m]; exact_mod_cast hnat
        have h1 : |m * ((ones t : ℝ) / (ones s : ℝ) - 1)| ≤ 2 * m ^ 3 := by
          have hdiv : (ones t : ℝ) / (ones s : ℝ) ≤ N :=
            (div_le_self (Nat.cast_nonneg _) hs_pos).trans ht_le
          rw [abs_mul, abs_of_pos hm_pos]
          have hsub : |(ones t : ℝ) / (ones s : ℝ) - 1| ≤ N + 1 := by
            rw [abs_le]; constructor <;>
              linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) (ones t)) (by linarith : 0 ≤ (ones s : ℝ))]
          have : m * (N + 1) ≤ 2 * m ^ 3 := by dsimp [N]; nlinarith
          exact (mul_le_mul_of_nonneg_left hsub hm_pos.le).trans this
        have h2 : |2 * ((ones t : ℝ) - (ones s : ℝ)) / m| ≤ 2 * m ^ 3 := by
          rw [abs_div, abs_mul, abs_of_pos hm_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have hsub : |(ones t : ℝ) - (ones s : ℝ)| ≤ N := by
            rw [abs_le]; constructor <;>
              linarith [Nat.cast_nonneg (α := ℝ) (ones t), Nat.cast_nonneg (α := ℝ) (ones s)]
          rw [div_le_iff₀ hm_pos]; dsimp [N] at hsub ⊢; nlinarith
        have habs : |m * ((ones t : ℝ) / (ones s : ℝ) - 1) - 2 * ((ones t : ℝ) - (ones s : ℝ)) / m| ≤ 4 * m ^ 3 :=
          (abs_sub _ _).trans (by linarith)
        have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
        rw [sq_abs] at hsq
        linarith [show 0 ≤ (64 / m ^ 3) * ((ones t : ℝ) - (ones s : ℝ)) ^ 2 by positivity]
      · rw [if_neg hdev, add_zero]
        push Not at hdev
        have hsqrt : Real.sqrt m ≤ m / 4 := by
          rw [Real.sqrt_le_iff]; constructor <;> [linarith; nlinarith]
        have hI_lb : N / 4 ≤ (ones s : ℝ) := by
          have h1 := (abs_lt.mp hdev).1
          dsimp [N] at h1 ⊢; nlinarith
        have halg : m * ((ones t : ℝ) / (ones s : ℝ) - 1) - 2 * ((ones t : ℝ) - (ones s : ℝ)) / m =
            ((ones t : ℝ) - (ones s : ℝ)) * (N - 2 * (ones s : ℝ)) / ((ones s : ℝ) * m) := by
          dsimp [N]; field_simp [(by linarith : (ones s : ℝ) ≠ 0), hm_pos.ne']
        rw [halg, div_pow, mul_pow]
        have hnum : (N - 2 * (ones s : ℝ)) ^ 2 ≤ 4 * m ^ 3 := by
          have h1 : |N - 2 * (ones s : ℝ)| = 2 * |(ones s : ℝ) - N / 2| := by
            rw [show N - 2 * (ones s : ℝ) = -2 * ((ones s : ℝ) - N / 2) by ring, abs_mul]; norm_num
          have h2 : |N - 2 * (ones s : ℝ)| ≤ 2 * (m * Real.sqrt m) := by linarith
          have hsq := pow_le_pow_left₀ (abs_nonneg _) h2 2
          rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt hm_pos.le] at hsq
          linarith
        have hden : (N / 4 * m) ^ 2 ≤ ((ones s : ℝ) * m) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hI_lb hm_pos.le) 2
        calc
          ((ones t : ℝ) - (ones s : ℝ)) ^ 2 * (N - 2 * (ones s : ℝ)) ^ 2 / ((ones s : ℝ) * m) ^ 2
              ≤ ((ones t : ℝ) - (ones s : ℝ)) ^ 2 * (4 * m ^ 3) / (N / 4 * m) ^ 2 :=
                div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum (sq_nonneg _))
                  (by positivity) hden
          _ = (64 / m ^ 3) * ((ones t : ℝ) - (ones s : ℝ)) ^ 2 := by
                dsimp [N]; field_simp [hm_pos.ne']; ring
    · simp only [hs, ↓reduceIte]
      have h1 : 0 ≤ (64 / m ^ 3) * ((ones t : ℝ) - (ones s : ℝ)) ^ 2 := by positivity
      have h2 : 0 ≤ (if m * Real.sqrt m ≤ |(ones s : ℝ) - N / 2| then (4 * m ^ 3) ^ 2 else 0) := by split_ifs <;> positivity
      linarith
  have hle_exp : torusExp n (fun s t => if s ∈ nonemptyStarts n then
        (m * ((ones t : ℝ) / (ones s : ℝ) - 1) - 2 * ((ones t : ℝ) - (ones s : ℝ)) / m) ^ 2 else 0) ≤
      (64 / m ^ 3) * torusExp n (fun s t => ((ones t : ℝ) - (ones s : ℝ)) ^ 2) +
      (4 * m ^ 3) ^ 2 * ((Fintype.card (State n) : ℝ)⁻¹ *
        ∑ s : State n, if m * Real.sqrt m ≤ |(ones s : ℝ) - N / 2| then (1 : ℝ) else 0) := by
    have h1 : torusExp n (fun s t => if s ∈ nonemptyStarts n then
          (m * ((ones t : ℝ) / (ones s : ℝ) - 1) - 2 * ((ones t : ℝ) - (ones s : ℝ)) / m) ^ 2 else 0) ≤
        torusExp n (fun s t => (64 / m ^ 3) * ((ones t : ℝ) - (ones s : ℝ)) ^ 2 +
          (if m * Real.sqrt m ≤ |(ones s : ℝ) - N / 2| then (4 * m ^ 3) ^ 2 else 0)) := by
      unfold torusExp
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
      apply Finset.sum_le_sum; intro s _
      apply Finset.sum_le_sum; intro t _
      exact mul_le_mul_of_nonneg_left (hpt s t) ENNReal.toReal_nonneg
    rw [torusExp_add] at h1
    refine h1.trans_eq ?_
    congr 1
    · unfold torusExp; simp_rw [← mul_assoc, mul_comm _ (64 / m ^ 3), mul_assoc, ← Finset.mul_sum]; ring
    · unfold torusExp
      have hrun1 : ∀ s : State n, ∑ t : State n, (run ((n + 3) ^ 2) s t).toReal = 1 := fun s => by
        have hts := (run ((n + 3) ^ 2) s).tsum_coe
        rw [tsum_fintype] at hts
        rw [← ENNReal.toReal_sum (fun t _ => PMF.apply_ne_top _ t), hts, ENNReal.toReal_one]
      have h2 : ∀ s : State n, ∑ t : State n, (run ((n + 3) ^ 2) s t).toReal *
          (if m * Real.sqrt m ≤ |(ones s : ℝ) - N / 2| then (4 * m ^ 3) ^ 2 else 0) =
          (4 * m ^ 3) ^ 2 * (if m * Real.sqrt m ≤ |(ones s : ℝ) - N / 2| then (1 : ℝ) else 0) := by
        intro s; rw [← Finset.sum_mul, hrun1 s, one_mul]; split_ifs <;> ring
      simp_rw [h2, ← Finset.mul_sum]; ring
  have ht1 : (64 / m ^ 3) * torusExp n (fun s t => ((ones t : ℝ) - (ones s : ℝ)) ^ 2) ≤ 1 / (2 : ℝ) ^ 55 := by
    calc
      _ ≤ (64 / m ^ 3) * ((C_D + 1) * m ^ 2) := mul_le_mul_of_nonneg_left hD2_n (by positivity)
      _ = (64 * (C_D + 1)) / m := by field_simp [hm_pos.ne']
      _ ≤ (256 * (C_D + 1)) / m := div_le_div_of_nonneg_right (by linarith) hm_pos.le
      _ ≤ 1 / (2 : ℝ) ^ 55 := hsmall2.le
  have ht2 : (4 * m ^ 3) ^ 2 * ((Fintype.card (State n) : ℝ)⁻¹ *
      ∑ s : State n, if m * Real.sqrt m ≤ |(ones s : ℝ) - N / 2| then (1 : ℝ) else 0) ≤ 1 / (2 : ℝ) ^ 55 := by
    have hsq := hoeffding_ones_sqrt n
    have hpoly : (4 * m ^ 3) ^ 2 * 2 ≤ m ^ 16 := by
      have h1 : (4 * m ^ 3) ^ 2 * 2 = 32 * m ^ 6 := by ring
      have hm2 : 400 ≤ m ^ 2 := by nlinarith
      have h2 : 32 ≤ m ^ 10 := by
        have hpow : m ^ 2 ≤ m ^ 10 := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ m) (by norm_num)
        linarith
      nlinarith [pow_nonneg hm_pos.le 6]
    calc
      _ ≤ (4 * m ^ 3) ^ 2 * (2 * Real.exp (-2 * m)) := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = ((4 * m ^ 3) ^ 2 * 2) * Real.exp (-2 * m) := by ring
      _ ≤ m ^ 16 * Real.exp (-2 * m) := mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
      _ ≤ 1 / (2 : ℝ) ^ 55 := hsmall1.le
  linarith [show (1 / (2 : ℝ) ^ 55) + (1 / (2 : ℝ) ^ 55) ≤ 1 / (2 : ℝ) ^ 53 by norm_num]

private lemma ratioLaw_var_lb {C_D : ℝ} (hC_D : 0 < C_D) {n : ℕ} (hn : 17 ≤ n)
    (hsmall1 : ((n + 3 : ℝ) ^ 16) * Real.exp (-2 * (n + 3 : ℝ)) < 1 / (2 : ℝ) ^ 55)
    (hsmall2 : (256 * (C_D + 1)) / (n + 3 : ℝ) < 1 / (2 : ℝ) ^ 55)
    (hD2_n : torusExp n (fun s t => ((ones t : ℝ) - (ones s : ℝ)) ^ 2) ≤ (C_D + 1) * ((n + 3 : ℝ) ^ 2)) :
    (1 / (2 : ℝ) ^ 48) ≤
      ∫ y : ℝ, ((n + 3 : ℝ) * (y - ∫ z, z ∂ratioLaw n)) ^ 2 ∂ratioLaw n := by
  have : IsProbabilityMeasure (ratioLaw n) := PMF.toMeasure.isProbabilityMeasure _
  let m : ℝ := (n + 3 : ℝ)
  have hm_pos : 0 < m := by positivity
  have hinv_le := ratioLaw_card_inv_le n
  have hcard_half : (Fintype.card (State n) : ℝ) / 2 ≤ ((nonemptyStarts n).card : ℝ) := by
    have hpos1 : (0 : ℝ) < (Fintype.card (State n) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hpos2 : (0 : ℝ) < ((nonemptyStarts n).card : ℝ) := by
      have hne : (nonemptyStarts n).Nonempty := ⟨fun _ => true, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        unfold ones; rw [Finset.filter_true_of_mem (fun _ _ => rfl), Finset.card_univ]; exact Fintype.card_pos⟩⟩
      exact Nat.cast_pos.mpr hne.card_pos
    have hmul := mul_le_mul_of_nonneg_left hinv_le hpos2.le
    rw [mul_inv_cancel₀ hpos2.ne'] at hmul
    have hmul2 := mul_le_mul_of_nonneg_right hmul hpos1.le
    have : ((nonemptyStarts n).card : ℝ) * (2 * (Fintype.card (State n) : ℝ)⁻¹) * (Fintype.card (State n) : ℝ) =
        2 * ((nonemptyStarts n).card : ℝ) := by field_simp [hpos1.ne']
    linarith
  have hL2_diff := ratioLaw_L2_diff hC_D hn hsmall1 hsmall2 hD2_n
  -- On `s ∉ nonemptyStarts n`, `s = all-false` which is frozen (`ones t = 0 = ones s`), so `D = 0`!
  have hD_allfalse : ∀ (s : State n), s ∉ nonemptyStarts n →
      ∀ t : State n, (run ((n + 3) ^ 2) s t).toReal * ((ones t : ℝ) - (ones s : ℝ)) = 0 := by
    intro s hs t
    have hsf : s = fun _ => false := by
      simp [nonemptyStarts, ones, Finset.filter_eq_empty_iff] at hs
      funext ⟨a, b⟩; exact hs a b
    have hfr : ∀ v : Site n, vote s v = s v := by
      intro v; rw [hsf]; simp [vote]
    rw [run_eq_pure_of_frozen n ((n + 3) ^ 2) s hfr]
    by_cases hst : t = s
    · rw [hst, sub_self, mul_zero]
    · simp [PMF.pure_apply, hst]
  -- So `E[2D/m | I > 0] = 0` AND `E[(2D/m)^2 | I > 0] ≥ E[(2D/m)^2] ≥ 4 * 2^(-46) = 2^(-44)`!
  have hD_cond_mean : ((nonemptyStarts n).card : ℝ)⁻¹ *
      ∑ s ∈ nonemptyStarts n, ∑ t : State n,
        (run ((n + 3) ^ 2) s t).toReal * (2 * ((ones t : ℝ) - (ones s : ℝ)) / m) = 0 := by
    have hfull : ∑ s : State n, ∑ t : State n,
        (run ((n + 3) ^ 2) s t).toReal * ((ones t : ℝ) - (ones s : ℝ)) = 0 := by
      have h0 := torusExp_diff_eq_zero n
      unfold torusExp at h0
      have hne : (Fintype.card (State n) : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      exact (mul_eq_zero.mp h0).resolve_left hne
    have hsub : ∑ s ∈ nonemptyStarts n, ∑ t : State n,
        (run ((n + 3) ^ 2) s t).toReal * ((ones t : ℝ) - (ones s : ℝ)) = 0 := by
      rw [← hfull]
      apply Finset.sum_subset (Finset.subset_univ _)
      intro s _ hs
      exact Finset.sum_eq_zero (fun t _ => hD_allfalse s hs t)
    have hfac : ∑ s ∈ nonemptyStarts n, ∑ t : State n,
        (run ((n + 3) ^ 2) s t).toReal * (2 * ((ones t : ℝ) - (ones s : ℝ)) / m) =
        (2 / m) * ∑ s ∈ nonemptyStarts n, ∑ t : State n,
          (run ((n + 3) ^ 2) s t).toReal * ((ones t : ℝ) - (ones s : ℝ)) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _; ring
    rw [hfac, hsub, mul_zero, mul_zero]
  have hD_cond_var : (1 / (2 : ℝ) ^ 44) ≤ ((nonemptyStarts n).card : ℝ)⁻¹ *
      ∑ s ∈ nonemptyStarts n, ∑ t : State n,
        (run ((n + 3) ^ 2) s t).toReal * (2 * ((ones t : ℝ) - (ones s : ℝ)) / m) ^ 2 := by
    have hlb := variance_diff_lower_bound n (by omega)
    have hsub : ∑ s ∈ nonemptyStarts n, ∑ t : State n,
        (run ((n + 3) ^ 2) s t).toReal * ((ones t : ℝ) - (ones s : ℝ)) ^ 2 =
        ∑ s : State n, ∑ t : State n,
        (run ((n + 3) ^ 2) s t).toReal * ((ones t : ℝ) - (ones s : ℝ)) ^ 2 := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro s _ hs
      apply Finset.sum_eq_zero; intro t _
      have h0 := hD_allfalse s hs t
      have : (run ((n + 3) ^ 2) s t).toReal * ((ones t : ℝ) - (ones s : ℝ)) ^ 2 =
          ((run ((n + 3) ^ 2) s t).toReal * ((ones t : ℝ) - (ones s : ℝ))) * ((ones t : ℝ) - (ones s : ℝ)) := by ring
      rw [this, h0, zero_mul]
    have hcard_le : (Fintype.card (State n) : ℝ)⁻¹ ≤ ((nonemptyStarts n).card : ℝ)⁻¹ := by
      have hpos : (0 : ℝ) < ((nonemptyStarts n).card : ℝ) := by
        have : (0 : ℝ) < (Fintype.card (State n) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
        linarith
      exact inv_anti₀ hpos (by exact_mod_cast Finset.card_le_univ (nonemptyStarts n))
    have hfac : ((nonemptyStarts n).card : ℝ)⁻¹ *
        ∑ s ∈ nonemptyStarts n, ∑ t : State n,
          (run ((n + 3) ^ 2) s t).toReal * (2 * ((ones t : ℝ) - (ones s : ℝ)) / m) ^ 2 =
        (4 / m ^ 2) * (((nonemptyStarts n).card : ℝ)⁻¹ *
          ∑ s ∈ nonemptyStarts n, ∑ t : State n,
            (run ((n + 3) ^ 2) s t).toReal * ((ones t : ℝ) - (ones s : ℝ)) ^ 2) := by
      have h1 : ∀ s t : State n, (run ((n + 3) ^ 2) s t).toReal * (2 * ((ones t : ℝ) - (ones s : ℝ)) / m) ^ 2 =
          (4 / m ^ 2) * ((run ((n + 3) ^ 2) s t).toReal * ((ones t : ℝ) - (ones s : ℝ)) ^ 2) := fun s t => by ring
      simp_rw [h1, ← Finset.mul_sum]; ring
    rw [hfac, hsub]
    have hge_torus : torusExp n (fun s t => ((ones t : ℝ) - (ones s : ℝ)) ^ 2) ≤
        ((nonemptyStarts n).card : ℝ)⁻¹ * ∑ s : State n, ∑ t : State n,
          (run ((n + 3) ^ 2) s t).toReal * ((ones t : ℝ) - (ones s : ℝ)) ^ 2 := by
      unfold torusExp
      exact mul_le_mul_of_nonneg_right hcard_le
        (Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun t _ => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
    calc
      (1 / (2 : ℝ) ^ 44) = (4 / m ^ 2) * ((1 / (2 : ℝ) ^ 46) * m ^ 2) := by field_simp [hm_pos.ne']; ring
      _ ≤ (4 / m ^ 2) * torusExp n (fun s t => ((ones t : ℝ) - (ones s : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left hlb (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hge_torus (by positivity)
  -- Conditional `L²` difference `E[(A - B)^2 | I > 0] ≤ 2 / 2^53 = 1 / 2^52`!
  have hcond_err : ((nonemptyStarts n).card : ℝ)⁻¹ *
      ∑ s ∈ nonemptyStarts n, ∑ t : State n,
        (run ((n + 3) ^ 2) s t).toReal *
          (m * ((ones t : ℝ) / (ones s : ℝ) - 1) - 2 * ((ones t : ℝ) - (ones s : ℝ)) / m) ^ 2 ≤
      1 / (2 : ℝ) ^ 52 := by
    have h1 : ((nonemptyStarts n).card : ℝ)⁻¹ *
        ∑ s ∈ nonemptyStarts n, ∑ t : State n,
          (run ((n + 3) ^ 2) s t).toReal *
            (m * ((ones t : ℝ) / (ones s : ℝ) - 1) - 2 * ((ones t : ℝ) - (ones s : ℝ)) / m) ^ 2 ≤
        2 * torusExp n (fun s t => if s ∈ nonemptyStarts n then
            (m * ((ones t : ℝ) / (ones s : ℝ) - 1) - 2 * ((ones t : ℝ) - (ones s : ℝ)) / m) ^ 2 else 0) := by
      unfold torusExp
      rw [← mul_assoc]
      have hsum_eq : ∑ s ∈ nonemptyStarts n, ∑ t : State n,
            (run ((n + 3) ^ 2) s t).toReal *
              (m * ((ones t : ℝ) / (ones s : ℝ) - 1) - 2 * ((ones t : ℝ) - (ones s : ℝ)) / m) ^ 2 =
          ∑ s : State n, ∑ t : State n,
            (run ((n + 3) ^ 2) s t).toReal *
              (if s ∈ nonemptyStarts n then
                (m * ((ones t : ℝ) / (ones s : ℝ) - 1) - 2 * ((ones t : ℝ) - (ones s : ℝ)) / m) ^ 2 else 0) := by
        trans (∑ s ∈ nonemptyStarts n, ∑ t : State n,
            (run ((n + 3) ^ 2) s t).toReal *
              (if s ∈ nonemptyStarts n then
                (m * ((ones t : ℝ) / (ones s : ℝ) - 1) - 2 * ((ones t : ℝ) - (ones s : ℝ)) / m) ^ 2 else 0))
        · apply Finset.sum_congr rfl; intro s hs; apply Finset.sum_congr rfl; intro t _; simp [hs]
        · exact Finset.sum_subset (Finset.subset_univ _)
            (fun s _ hs => Finset.sum_eq_zero (fun t _ => by simp [hs]))
      rw [hsum_eq]
      exact mul_le_mul_of_nonneg_right hinv_le
        (Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun t _ =>
          mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> positivity))
    exact h1.trans (by linarith)
  -- Elementary `L²` inequality: for `A = m*(R - 1)` and `B = 2*D/m` with `E[B] = 0`:
  -- `E[B^2] ≤ 2 * E[A^2] + 2 * E[(A - B)^2]`, and `(E[A])^2 = (E[A - B])^2 ≤ E[(A - B)^2]`,
  -- so `Var(A) = E[A^2] - (E[A])^2 ≥ E[B^2] / 2 - 2 * E[(A - B)^2] ≥ 1/2^45 - 2/2^52 ≥ 1/2^48`!!
  have hvar_mR : (1 / (2 : ℝ) ^ 48) ≤
      ∫ y : ℝ, (m * (y - ∫ z, z ∂ratioLaw n)) ^ 2 ∂ratioLaw n := by
    let μR := ∫ z : ℝ, z ∂ratioLaw n
    have hrun1 : ∀ s : State n, ∑ t : State n, (run ((n + 3) ^ 2) s t).toReal = 1 := fun s => by
      have hts := (run ((n + 3) ^ 2) s).tsum_coe
      rw [tsum_fintype] at hts
      rw [← ENNReal.toReal_sum (fun t _ => PMF.apply_ne_top _ t), hts, ENNReal.toReal_one]
    have hEA_sq : (m * (μR - 1)) ^ 2 ≤ 1 / (2 : ℝ) ^ 52 := by
      have hEA : m * (μR - 1) = ((nonemptyStarts n).card : ℝ)⁻¹ *
          ∑ s ∈ nonemptyStarts n, ∑ t : State n,
            (run ((n + 3) ^ 2) s t).toReal *
              (m * ((ones t : ℝ) / (ones s : ℝ) - 1) - 2 * ((ones t : ℝ) - (ones s : ℝ)) / m) := by
        have h1 : m * (μR - 1) = ∫ y : ℝ, m * (y - 1) ∂ratioLaw n := by
          dsimp [μR]
          have hint : Integrable (fun y : ℝ => y) (ratioLaw n) :=
            Integrable.of_bound (by fun_prop) ((n + 3) ^ 2 : ℝ) (ae_bound_ratioLaw n)
          rw [integral_const_mul, integral_sub hint (integrable_const 1), integral_const, probReal_univ, one_smul]
        rw [h1, integral_ratioLaw, ← sub_zero (_ * _), ← hD_cond_mean]
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1; apply Finset.sum_congr rfl; intro s _
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro t _; ring
      rw [hEA]
      -- Cauchy-Schwarz: `(∑ w_i * x_i)^2 ≤ (∑ w_i) * (∑ w_i * x_i^2)` with `∑ w_i = 1`!
      let w (p : {s // s ∈ nonemptyStarts n} × State n) : ℝ :=
        ((nonemptyStarts n).card : ℝ)⁻¹ * (run ((n + 3) ^ 2) p.1.1 p.2).toReal
      let x (p : {s // s ∈ nonemptyStarts n} × State n) : ℝ :=
        m * ((ones p.2 : ℝ) / (ones p.1.1 : ℝ) - 1) - 2 * ((ones p.2 : ℝ) - (ones p.1.1 : ℝ)) / m
      have hw_nonneg : ∀ p, 0 ≤ w p := fun p =>
        mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) ENNReal.toReal_nonneg
      have hw_sum : ∑ p : {s // s ∈ nonemptyStarts n} × State n, w p = 1 := by
        rw [Fintype.sum_prod_type]
        have hinner : ∀ s : {s // s ∈ nonemptyStarts n},
            ∑ t : State n, w (s, t) = ((nonemptyStarts n).card : ℝ)⁻¹ := fun s => by
          dsimp only [w]; rw [← Finset.mul_sum, hrun1 s.1, mul_one]
        simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
        have hpos : ((nonemptyStarts n).card : ℝ) ≠ 0 := by
          have : (0 : ℝ) < (Fintype.card (State n) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
          linarith
        exact mul_inv_cancel₀ hpos
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun p => Real.sqrt (w p)) (fun p => Real.sqrt (w p) * x p)
      have h1 : ∀ p, Real.sqrt (w p) * (Real.sqrt (w p) * x p) = w p * x p := fun p => by
        rw [← mul_assoc, Real.mul_self_sqrt (hw_nonneg p)]
      have h2 : ∀ p, (Real.sqrt (w p)) ^ 2 = w p := fun p => Real.sq_sqrt (hw_nonneg p)
      have h3 : ∀ p, (Real.sqrt (w p) * x p) ^ 2 = w p * x p ^ 2 := fun p => by
        rw [mul_pow, Real.sq_sqrt (hw_nonneg p)]
      simp_rw [h1, h2, h3, hw_sum, one_mul] at hcs
      have hrew1 : ((nonemptyStarts n).card : ℝ)⁻¹ *
          ∑ s ∈ nonemptyStarts n, ∑ t : State n,
            (run ((n + 3) ^ 2) s t).toReal *
              (m * ((ones t : ℝ) / (ones s : ℝ) - 1) - 2 * ((ones t : ℝ) - (ones s : ℝ)) / m) =
          ∑ p : {s // s ∈ nonemptyStarts n} × State n, w p * x p := by
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        have hstep : ∑ s ∈ nonemptyStarts n, ((nonemptyStarts n).card : ℝ)⁻¹ *
              ∑ t : State n, (run ((n + 3) ^ 2) s t).toReal *
                (m * ((ones t : ℝ) / (ones s : ℝ) - 1) - 2 * ((ones t : ℝ) - (ones s : ℝ)) / m) =
            ∑ s ∈ nonemptyStarts n, ∑ t : State n,
              ((nonemptyStarts n).card : ℝ)⁻¹ * (run ((n + 3) ^ 2) s t).toReal *
                (m * ((ones t : ℝ) / (ones s : ℝ) - 1) - 2 * ((ones t : ℝ) - (ones s : ℝ)) / m) := by
          apply Finset.sum_congr rfl; intro s _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _; ring
        rw [hstep]
        exact (Finset.sum_coe_sort (nonemptyStarts n) (fun s => ∑ t : State n,
          ((nonemptyStarts n).card : ℝ)⁻¹ * (run ((n + 3) ^ 2) s t).toReal *
            (m * ((ones t : ℝ) / (ones s : ℝ) - 1) - 2 * ((ones t : ℝ) - (ones s : ℝ)) / m))).symm
      have hrew2 : ∑ p : {s // s ∈ nonemptyStarts n} × State n, w p * x p ^ 2 =
          ((nonemptyStarts n).card : ℝ)⁻¹ *
            ∑ s ∈ nonemptyStarts n, ∑ t : State n,
              (run ((n + 3) ^ 2) s t).toReal *
                (m * ((ones t : ℝ) / (ones s : ℝ) - 1) - 2 * ((ones t : ℝ) - (ones s : ℝ)) / m) ^ 2 := by
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        have hstep : ∑ s ∈ nonemptyStarts n, ((nonemptyStarts n).card : ℝ)⁻¹ *
              ∑ t : State n, (run ((n + 3) ^ 2) s t).toReal *
                (m * ((ones t : ℝ) / (ones s : ℝ) - 1) - 2 * ((ones t : ℝ) - (ones s : ℝ)) / m) ^ 2 =
            ∑ s ∈ nonemptyStarts n, ∑ t : State n,
              ((nonemptyStarts n).card : ℝ)⁻¹ * (run ((n + 3) ^ 2) s t).toReal *
                (m * ((ones t : ℝ) / (ones s : ℝ) - 1) - 2 * ((ones t : ℝ) - (ones s : ℝ)) / m) ^ 2 := by
          apply Finset.sum_congr rfl; intro s _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _; ring
        rw [hstep]
        exact Finset.sum_coe_sort (nonemptyStarts n) (fun s => ∑ t : State n,
          ((nonemptyStarts n).card : ℝ)⁻¹ * (run ((n + 3) ^ 2) s t).toReal *
            (m * ((ones t : ℝ) / (ones s : ℝ) - 1) - 2 * ((ones t : ℝ) - (ones s : ℝ)) / m) ^ 2)
      rw [hrew1]; exact hcs.trans (hrew2.symm ▸ hcond_err)
    have hEA2_lb : 1 / (2 : ℝ) ^ 45 - 1 / (2 : ℝ) ^ 52 ≤ ∫ y : ℝ, (m * (y - 1)) ^ 2 ∂ratioLaw n := by
      rw [integral_ratioLaw]
      -- Pointwise: `B^2 ≤ 2 * A^2 + 2 * (A - B)^2`!
      have hpt : ∀ s t : State n,
          (2 * ((ones t : ℝ) - (ones s : ℝ)) / m) ^ 2 ≤
          2 * (m * ((ones t : ℝ) / (ones s : ℝ) - 1)) ^ 2 +
          2 * (m * ((ones t : ℝ) / (ones s : ℝ) - 1) - 2 * ((ones t : ℝ) - (ones s : ℝ)) / m) ^ 2 := fun s t => by
        nlinarith [sq_nonneg (2 * (m * ((ones t : ℝ) / (ones s : ℝ) - 1)) - (2 * ((ones t : ℝ) - (ones s : ℝ)) / m))]
      have hsum : ((nonemptyStarts n).card : ℝ)⁻¹ *
          ∑ s ∈ nonemptyStarts n, ∑ t : State n,
            (run ((n + 3) ^ 2) s t).toReal * (2 * ((ones t : ℝ) - (ones s : ℝ)) / m) ^ 2 ≤
          2 * (((nonemptyStarts n).card : ℝ)⁻¹ *
            ∑ s ∈ nonemptyStarts n, ∑ t : State n,
              (run ((n + 3) ^ 2) s t).toReal * (m * ((ones t : ℝ) / (ones s : ℝ) - 1)) ^ 2) +
          2 * (((nonemptyStarts n).card : ℝ)⁻¹ *
            ∑ s ∈ nonemptyStarts n, ∑ t : State n,
              (run ((n + 3) ^ 2) s t).toReal *
                (m * ((ones t : ℝ) / (ones s : ℝ) - 1) - 2 * ((ones t : ℝ) - (ones s : ℝ)) / m) ^ 2) := by
        have h2 : ∀ s t, (run ((n + 3) ^ 2) s t).toReal * (2 * ((ones t : ℝ) - (ones s : ℝ)) / m) ^ 2 ≤
            2 * ((run ((n + 3) ^ 2) s t).toReal * (m * ((ones t : ℝ) / (ones s : ℝ) - 1)) ^ 2) +
            2 * ((run ((n + 3) ^ 2) s t).toReal *
              (m * ((ones t : ℝ) / (ones s : ℝ) - 1) - 2 * ((ones t : ℝ) - (ones s : ℝ)) / m) ^ 2) := fun s t =>
          (mul_le_mul_of_nonneg_left (hpt s t) ENNReal.toReal_nonneg).trans_eq (by ring)
        have hs := Finset.sum_le_sum fun s (_ : s ∈ nonemptyStarts n) =>
          Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => h2 s t
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
        have hmul := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) (nonemptyStarts n).card))
        linarith
      linarith
    -- Variance identity: `∫ (m*(y - μR))^2 = ∫ (m*(y - 1))^2 - (m*(μR - 1))^2`!
    have hvar_id : ∫ y : ℝ, (m * (y - μR)) ^ 2 ∂ratioLaw n =
        (∫ y : ℝ, (m * (y - 1)) ^ 2 ∂ratioLaw n) - (m * (μR - 1)) ^ 2 := by
      have hint1 : Integrable (fun y : ℝ => y) (ratioLaw n) :=
        Integrable.of_bound (by fun_prop) ((n + 3) ^ 2 : ℝ) (ae_bound_ratioLaw n)
      have hint2 : Integrable (fun y : ℝ => y ^ 2) (ratioLaw n) := by
        refine Integrable.of_bound (by fun_prop) (((n + 3) ^ 2 : ℝ) ^ 2) ?_
        filter_upwards [ae_bound_ratioLaw n] with y hy
        rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
      have hrew : ∀ y : ℝ, (m * (y - μR)) ^ 2 =
          (m * (y - 1)) ^ 2 - (2 * m ^ 2 * (μR - 1)) * y + (m ^ 2 * (μR ^ 2 - 1)) := fun y => by ring
      simp_rw [hrew]
      have hintA : Integrable (fun y : ℝ => (m * (y - 1)) ^ 2) (ratioLaw n) := by
        have : (fun y : ℝ => (m * (y - 1)) ^ 2) = fun y => m ^ 2 * y ^ 2 - (2 * m ^ 2) * y + m ^ 2 := by
          funext y; ring
        rw [this]
        exact ((hint2.const_mul _).sub (hint1.const_mul _)).add (integrable_const _)
      have hsub_int : Integrable (fun y : ℝ => (m * (y - 1)) ^ 2 - (2 * m ^ 2 * (μR - 1)) * y) (ratioLaw n) :=
        hintA.sub (hint1.const_mul _)
      rw [integral_add hsub_int (integrable_const _),
          integral_sub hintA (hint1.const_mul _),
          integral_const_mul, integral_const, probReal_univ, one_smul]
      change (∫ y, (m * (y - 1)) ^ 2 ∂ratioLaw n) - 2 * m ^ 2 * (μR - 1) * μR + m ^ 2 * (μR ^ 2 - 1) = _
      ring
    rw [hvar_id]; linarith [show (1 / (2 : ℝ) ^ 48) ≤ (1 / (2 : ℝ) ^ 45) - 2 * (1 / (2 : ℝ) ^ 52) by norm_num]
  exact hvar_mR

/-- **H2 for `ratioLaw`**! -/
theorem H2_ratioLaw (hloc : LocalApproxSpec) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      let μ := ratioLaw n
      let m := ∫ y : ℝ, y ∂μ
      let σ := Real.sqrt (∫ y : ℝ, (y - m) ^ 2 ∂μ)
      let ν := μ.map (fun y : ℝ => (y - m) / σ)
      0 < σ ∧ MemLp id 3 ν ∧ (∫ y : ℝ, y ∂ν) = 0 ∧
        (∫ y : ℝ, y ^ 2 ∂ν) = 1 ∧ (∫ y : ℝ, |y| ^ 3 ∂ν) ≤ C := by
  obtain ⟨C_D, hC_D, hD4⟩ := fourth_moment_upper_bound hloc true
  have htail1 : Tendsto (fun n : ℕ => ((n + 3 : ℝ) ^ 16) * Real.exp (-2 * (n + 3 : ℝ))) atTop (𝓝 0) := by
    have hrew : ∀ n : ℕ, ((n + 3 : ℝ) ^ 16) * Real.exp (-2 * (n + 3 : ℝ)) =
        (((n + 3 : ℕ) : ℝ) ^ 16) * (Real.exp (-2)) ^ (n + 3) := by
      intro n; rw [← Real.exp_nat_mul]; push_cast; congr 1; congr 1; ring
    simp_rw [hrew]
    have h0 := tendsto_pow_const_mul_const_pow_of_lt_one 16 (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by norm_num : (-2 : ℝ) < 0))
    exact h0.comp (tendsto_add_atTop_nat 3)
  have htail2 : Tendsto (fun n : ℕ => (256 * (C_D + 1)) / (n + 3 : ℝ)) atTop (𝓝 0) :=
    ((tendsto_const_div_atTop_nhds_zero_nat (256 * (C_D + 1))).comp (tendsto_add_atTop_nat 3)).congr
      (fun n => by dsimp only [Function.comp_apply]; push_cast; rfl)
  have hev1 := htail1.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (2 : ℝ) ^ 55 by positivity))
  have hev2 := htail2.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (2 : ℝ) ^ 55 by positivity))
  let C_ratio : ℝ := (32 * (256 * C_D + 1)) / (1 / (2 : ℝ) ^ 48) ^ 2
  refine ⟨1 + C_ratio, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 17, hev1, hev2] with n hn hsmall1 hsmall2
  have : IsProbabilityMeasure (ratioLaw n) := PMF.toMeasure.isProbabilityMeasure _
  let m : ℝ := (n + 3 : ℝ)
  have hm_pos : 0 < m := by positivity
  have hD4_n : torusExp n (fun s t => ((ones t : ℝ) - (ones s : ℝ)) ^ 4) ≤ C_D * m ^ 4 := by
    have h1 := hD4 n hn
    refine le_trans ?_ h1
    apply le_of_eq; unfold torusExp
    congr 1; apply Finset.sum_congr rfl; intro s _
    apply Finset.sum_congr rfl; intro t _
    dsimp only; rw [sum_siteObs_diff]
  have hD2_n : torusExp n (fun s t => ((ones t : ℝ) - (ones s : ℝ)) ^ 2) ≤ (C_D + 1) * m ^ 2 := by
    have hpt : ∀ s t : State n,
        ((ones t : ℝ) - (ones s : ℝ)) ^ 2 ≤ m ^ 2 + ((ones t : ℝ) - (ones s : ℝ)) ^ 4 / m ^ 2 := by
      intro s t
      have hsq : 0 ≤ (((ones t : ℝ) - (ones s : ℝ)) ^ 2 - m ^ 2) ^ 2 := sq_nonneg _
      rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity : 0 < m ^ 2)]
      nlinarith
    have hle : torusExp n (fun s t => ((ones t : ℝ) - (ones s : ℝ)) ^ 2) ≤
        torusExp n (fun s t => m ^ 2 + ((ones t : ℝ) - (ones s : ℝ)) ^ 4 / m ^ 2) := by
      unfold torusExp
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
      apply Finset.sum_le_sum; intro s _
      apply Finset.sum_le_sum; intro t _
      exact mul_le_mul_of_nonneg_left (hpt s t) ENNReal.toReal_nonneg
    rw [torusExp_add, torusExp_const] at hle
    have hdiv : torusExp n (fun s t => ((ones t : ℝ) - (ones s : ℝ)) ^ 4 / m ^ 2) =
        torusExp n (fun s t => ((ones t : ℝ) - (ones s : ℝ)) ^ 4) / m ^ 2 := by
      unfold torusExp; simp_rw [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]; ring
    rw [hdiv] at hle
    have : torusExp n (fun s t => ((ones t : ℝ) - (ones s : ℝ)) ^ 4) / m ^ 2 ≤ C_D * m ^ 2 := by
      rw [div_le_iff₀ (by positivity : 0 < m ^ 2)]
      exact hD4_n.trans_eq (by ring)
    linarith
  have hR4_bound := ratioLaw_m4_bound hC_D hn hsmall1 hD4_n
  have hvar_mR := ratioLaw_var_lb hC_D hn hsmall1 hsmall2 hD2_n
  -- (C) Centering fourth moment via `(a - b)^4 ≤ 8 * (a^4 + b^4)` + Jensen `(E[a])^4 ≤ E[a^4]`!
  have h4_centered : ∫ y : ℝ, (m * (y - ∫ z, z ∂ratioLaw n)) ^ 4 ∂ratioLaw n ≤
      32 * (256 * C_D + 1) := by
    let μR := ∫ z : ℝ, z ∂ratioLaw n
    have hint1 : Integrable (fun y : ℝ => y) (ratioLaw n) :=
      Integrable.of_bound (by fun_prop) ((n + 3) ^ 2 : ℝ) (ae_bound_ratioLaw n)
    have hint4 : Integrable (fun y : ℝ => (m * (y - 1)) ^ 4) (ratioLaw n) := by
      refine Integrable.of_bound (by fun_prop) ((m * (((n + 3) ^ 2 : ℝ) + 1)) ^ 4) ?_
      filter_upwards [ae_bound_ratioLaw n] with y hy
      rw [Real.norm_eq_abs, abs_pow, abs_mul, abs_of_pos hm_pos]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left ((abs_sub y 1).trans (by rw [abs_one]; linarith)) hm_pos.le) 4
    have hint4c : Integrable (fun y : ℝ => (m * (y - μR)) ^ 4) (ratioLaw n) := by
      refine Integrable.of_bound (by fun_prop) ((m * (((n + 3) ^ 2 : ℝ) + |μR|)) ^ 4) ?_
      filter_upwards [ae_bound_ratioLaw n] with y hy
      rw [Real.norm_eq_abs, abs_pow, abs_mul, abs_of_pos hm_pos]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left ((abs_sub y μR).trans (by linarith)) hm_pos.le) 4
    have hpt : ∀ y : ℝ, (m * (y - μR)) ^ 4 ≤ 8 * (m * (y - 1)) ^ 4 + 8 * (m * (μR - 1)) ^ 4 := by
      intro y
      have : m * (y - μR) = m * (y - 1) - m * (μR - 1) := by ring
      rw [this]
      nlinarith [sq_nonneg ((m * (y - 1)) ^ 2 - (m * (μR - 1)) ^ 2),
        sq_nonneg (m * (y - 1) + m * (μR - 1))]
    have hJ1 : (m * (μR - 1)) ^ 2 ≤ ∫ y : ℝ, (m * (y - 1)) ^ 2 ∂ratioLaw n := by
      have hnn : 0 ≤ ∫ y : ℝ, (m * (y - μR)) ^ 2 ∂ratioLaw n :=
        integral_nonneg (fun _ => sq_nonneg _)
      have hint2 : Integrable (fun y : ℝ => y ^ 2) (ratioLaw n) := by
        refine Integrable.of_bound (by fun_prop) (((n + 3) ^ 2 : ℝ) ^ 2) ?_
        filter_upwards [ae_bound_ratioLaw n] with y hy
        rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
      have hrew : ∀ y : ℝ, (m * (y - μR)) ^ 2 =
          (m * (y - 1)) ^ 2 - (2 * m ^ 2 * (μR - 1)) * y + (m ^ 2 * (μR ^ 2 - 1)) := fun y => by ring
      simp_rw [hrew] at hnn
      have hintA : Integrable (fun y : ℝ => (m * (y - 1)) ^ 2) (ratioLaw n) := by
        have : (fun y : ℝ => (m * (y - 1)) ^ 2) = fun y => m ^ 2 * y ^ 2 - (2 * m ^ 2) * y + m ^ 2 := by
          funext y; ring
        rw [this]; exact ((hint2.const_mul _).sub (hint1.const_mul _)).add (integrable_const _)
      have hsub_int : Integrable (fun y : ℝ => (m * (y - 1)) ^ 2 - (2 * m ^ 2 * (μR - 1)) * y) (ratioLaw n) :=
        hintA.sub (hint1.const_mul _)
      rw [integral_add hsub_int (integrable_const _),
          integral_sub hintA (hint1.const_mul _),
          integral_const_mul, integral_const, probReal_univ, one_smul] at hnn
      change 0 ≤ (∫ y, (m * (y - 1)) ^ 2 ∂ratioLaw n) - 2 * m ^ 2 * (μR - 1) * μR + m ^ 2 * (μR ^ 2 - 1) at hnn
      linarith
    have hJ2 : (∫ y : ℝ, (m * (y - 1)) ^ 2 ∂ratioLaw n) ^ 2 ≤ ∫ y : ℝ, (m * (y - 1)) ^ 4 ∂ratioLaw n := by
      let c := ∫ y : ℝ, (m * (y - 1)) ^ 2 ∂ratioLaw n
      have hnn : 0 ≤ ∫ y : ℝ, ((m * (y - 1)) ^ 2 - c) ^ 2 ∂ratioLaw n :=
        integral_nonneg (fun _ => sq_nonneg _)
      have hint2 : Integrable (fun y : ℝ => (m * (y - 1)) ^ 2) (ratioLaw n) := by
        refine Integrable.of_bound (by fun_prop) ((m * (((n + 3) ^ 2 : ℝ) + 1)) ^ 2) ?_
        filter_upwards [ae_bound_ratioLaw n] with y hy
        rw [Real.norm_eq_abs, abs_pow, abs_mul, abs_of_pos hm_pos]
        exact pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_left ((abs_sub y 1).trans (by rw [abs_one]; linarith)) hm_pos.le) 2
      have hrew : ∀ y : ℝ, ((m * (y - 1)) ^ 2 - c) ^ 2 =
          (m * (y - 1)) ^ 4 - (2 * c) * (m * (y - 1)) ^ 2 + c ^ 2 := fun y => by ring
      simp_rw [hrew] at hnn
      have hsub_int : Integrable (fun y : ℝ => (m * (y - 1)) ^ 4 - (2 * c) * (m * (y - 1)) ^ 2) (ratioLaw n) :=
        hint4.sub (hint2.const_mul _)
      rw [integral_add hsub_int (integrable_const _),
          integral_sub hint4 (hint2.const_mul _),
          integral_const_mul, integral_const, probReal_univ, one_smul] at hnn
      dsimp only [c] at hnn ⊢
      linarith
    have hJ : (m * (μR - 1)) ^ 4 ≤ ∫ y : ℝ, (m * (y - 1)) ^ 4 ∂ratioLaw n := by
      have := pow_le_pow_left₀ (sq_nonneg _) hJ1 2
      rw [← pow_mul] at this
      exact this.trans hJ2
    have hrhs_int : Integrable (fun y : ℝ => 8 * (m * (y - 1)) ^ 4 + 8 * (m * (μR - 1)) ^ 4) (ratioLaw n) :=
      (hint4.const_mul 8).add (integrable_const _)
    calc
      ∫ y : ℝ, (m * (y - μR)) ^ 4 ∂ratioLaw n
          ≤ ∫ y : ℝ, (8 * (m * (y - 1)) ^ 4 + 8 * (m * (μR - 1)) ^ 4) ∂ratioLaw n :=
            integral_mono hint4c hrhs_int hpt
      _ = 8 * (∫ y : ℝ, (m * (y - 1)) ^ 4 ∂ratioLaw n) + 8 * (m * (μR - 1)) ^ 4 := by
            rw [integral_add (hint4.const_mul 8) (integrable_const _), integral_const_mul,
                integral_const, probReal_univ, one_smul]
      _ ≤ 16 * (∫ y : ℝ, (m * (y - 1)) ^ 4 ∂ratioLaw n) := by linarith only [hJ]
      _ ≤ 32 * (256 * C_D + 1) := by linarith only [hR4_bound]
  -- Conclude via `std_properties`!
  have hvar_eq : ∫ y : ℝ, (m * (y - ∫ z, z ∂ratioLaw n)) ^ 2 ∂ratioLaw n =
      m ^ 2 * ∫ y : ℝ, (y - ∫ z, z ∂ratioLaw n) ^ 2 ∂ratioLaw n := by
    simp_rw [mul_pow, integral_const_mul]
  have h4_eq : ∫ y : ℝ, (m * (y - ∫ z, z ∂ratioLaw n)) ^ 4 ∂ratioLaw n =
      m ^ 4 * ∫ y : ℝ, (y - ∫ z, z ∂ratioLaw n) ^ 4 ∂ratioLaw n := by
    simp_rw [mul_pow, integral_const_mul]
  have hvar_pos : 0 < ∫ y : ℝ, (y - ∫ z, z ∂ratioLaw n) ^ 2 ∂ratioLaw n := by
    have : (1 / (2 : ℝ) ^ 48) ≤ m ^ 2 * ∫ y : ℝ, (y - ∫ z, z ∂ratioLaw n) ^ 2 ∂ratioLaw n :=
      hvar_eq ▸ hvar_mR
    nlinarith [sq_pos_of_pos hm_pos]
  have hσ_pos : 0 < Real.sqrt (∫ y : ℝ, (y - ∫ z, z ∂ratioLaw n) ^ 2 ∂ratioLaw n) :=
    Real.sqrt_pos.mpr hvar_pos
  have h4_ratio : (∫ y : ℝ, (y - ∫ z, z ∂ratioLaw n) ^ 4 ∂ratioLaw n) /
      (∫ y : ℝ, (y - ∫ z, z ∂ratioLaw n) ^ 2 ∂ratioLaw n) ^ 2 ≤ C_ratio := by
    have hscale : (∫ y : ℝ, (y - ∫ z, z ∂ratioLaw n) ^ 4 ∂ratioLaw n) /
        (∫ y : ℝ, (y - ∫ z, z ∂ratioLaw n) ^ 2 ∂ratioLaw n) ^ 2 =
        (∫ y : ℝ, (m * (y - ∫ z, z ∂ratioLaw n)) ^ 4 ∂ratioLaw n) /
        (∫ y : ℝ, (m * (y - ∫ z, z ∂ratioLaw n)) ^ 2 ∂ratioLaw n) ^ 2 := by
      rw [h4_eq, hvar_eq, mul_pow]
      field_simp [hm_pos.ne', hvar_pos.ne']
    rw [hscale]
    exact div_le_div₀ (by positivity) h4_centered (by positivity)
      (pow_le_pow_left₀ (by positivity) hvar_mR 2)
  exact std_properties (by positivity) (ae_bound_ratioLaw n) hσ_pos h4_ratio

end MO270761


namespace MO270761

open OMA.S_mo_270761

end MO270761

theorem mo_270761_r2_h2_r1_h2 : OMA.R_mo_270761_R2_H2_R1.H2 := by
  intro hloc
  rcases hloc with ⟨C, c, p₀, T₀, hC, hc, hp₀, hp₀_le, hT₀, happrox⟩
  have spec : MO270761.LocalApproxSpec :=
    { C := C, c := c, p₀ := p₀, T₀ := T₀,
      hC := hC, hc := hc, hp₀ := hp₀, hp₀_le := hp₀_le, hT₀ := hT₀,
      approx := fun n L hL v p hp0 hp1 K hK => by
        have h := happrox n L hL v hp0 hp1 K hK
        simpa only [MO270761.torusWeight, MO270761.clockWeight, MO270761.bernWeight,
          MO270761.execFin_torus_eq_foldl, MO270761.localFinal_eq_foldl] using h }
  intro law hl
  rcases hl with rfl | rfl
  · exact MO270761.H2_countLaw spec
  · exact MO270761.H2_ratioLaw spec
end

-- ===== root theorem =====
theorem OMA.solution : type_of% @OMA.S_mo_270761.main :=
  OMA.R_mo_270761_R2.main
    (OMA.R_mo_270761_R2_H1_R1.main mo_270761_r2_h1_r1_h1 mo_270761_r2_h1_r1_h2)
    (OMA.R_mo_270761_R2_H2_R1.main mo_270761_r2_h2_r1_h1 mo_270761_r2_h2_r1_h2)

