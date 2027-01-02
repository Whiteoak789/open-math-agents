import OMAStatements.S_arxiv_2312_17577_c3

/-!
Proof of the corrected exact controllability theorem for discrete-time linear stochastic
systems with multiplicative noise (arXiv:2312.17577).

The subspace recursion `Null` is taken from `arxiv-2312.17577-c2`. The proof establishes:
1. Fixed-horizon and variable-horizon exact null controllability for general independent
   square-integrable zero-mean unit-variance noise via L2 independence splitting and
   linear feedback selectors.
2. Exact controllability on multilinear terminal targets (fixed and variable horizon) by
   orthogonal projection onto multilinear monomials and reduction to deterministic binary
   tree dynamics.
3. The full L2 exact controllability criterion for arbitrary independent zero-mean
   unit-variance noise: necessity via shifted non-affine indicator trajectories and the
   exact-null-controllability characterization, and sufficiency via two-valued filtration
   splitting and linear right-inverses of the deterministic tree dynamics.
4. Under the full-row-rank and invertibility hypotheses of Xu and Zhang (Theorem 3),
   inclusion of all multilinear targets in the BSDE-solvable terminal set `InTerminalSet`,
   and equivalence with the Gramian matrix criterion (eq. (17)) and the Rank criterion
   (eq. (26)).
-/

namespace OMA.P_arxiv_2312_17577_c3

open Filter MeasureTheory ProbabilityTheory OMA.S_arxiv_2312_17577_c3
open scoped Matrix

section FiltrationAndL2

variable {Ω : Type}

lemma filtration_mono {w : ℕ → Ω → ℝ} : Monotone (filtration w) := by
  intro a b hab
  exact iSup₂_le fun i hi => le_iSup₂_of_le i (lt_of_lt_of_le hi hab) le_rfl

lemma measurable_w_filtration {w : ℕ → Ω → ℝ} {i k : ℕ} (h : i < k) :
    @Measurable Ω ℝ (filtration w k) inferInstance (w i) := by
  refine Measurable.mono (f := w i) ?_ (le_iSup₂_of_le i h le_rfl) le_rfl
  exact comap_measurable (w i)

lemma stronglyMeasurable_w_filtration {w : ℕ → Ω → ℝ} {i k : ℕ} (h : i < k) :
    StronglyMeasurable[filtration w k] (w i) :=
  (measurable_w_filtration h).stronglyMeasurable

lemma indep_filtration_w [MeasurableSpace Ω] {μ : Measure Ω} {w : ℕ → Ω → ℝ}
    (hw : ∀ k, Measurable (w k)) (hind : iIndepFun w μ) (k : ℕ) :
    Indep (filtration w k) (MeasurableSpace.comap (w k) inferInstance) μ := by
  have hdisj : Disjoint ({i : ℕ | i < k} : Set ℕ) {k} := by
    rw [Set.disjoint_singleton_right]
    simp
  have h := ProbabilityTheory.indep_iSup_of_disjoint
    (fun i => (hw i).comap_le) hind.iIndep hdisj
  simpa [filtration] using h

lemma indepFun_of_filtration [MeasurableSpace Ω] {μ : Measure Ω} {w : ℕ → Ω → ℝ}
    {E : Type*} [MeasurableSpace E]
    (hw : ∀ k, Measurable (w k)) (hind : iIndepFun w μ) {k : ℕ}
    {f : Ω → E} (hf : @Measurable Ω E (filtration w k) inferInstance f) :
    IndepFun f (w k) μ := by
  rw [IndepFun_iff_Indep]
  exact indep_of_indep_of_le_left (indep_filtration_w hw hind k) hf.comap_le

lemma indepFun_of_stronglyMeasurable_filtration [MeasurableSpace Ω] {μ : Measure Ω}
    {w : ℕ → Ω → ℝ} {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    (hw : ∀ k, Measurable (w k)) (hind : iIndepFun w μ) {k : ℕ}
    {f : Ω → E} (hf : StronglyMeasurable[filtration w k] f) :
    IndepFun f (w k) μ :=
  indepFun_of_filtration hw hind hf.measurable

lemma memLp_smul_of_indepFun [MeasurableSpace Ω] {μ : Measure Ω}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    {f : Ω → E} {g : Ω → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hind : IndepFun f g μ) :
    MemLp (fun ω => g ω • f ω) 2 μ := by
  have haesm : AEStronglyMeasurable (fun ω => g ω • f ω) μ :=
    hg.aestronglyMeasurable.smul hf.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm haesm]
  have hnorm : (fun ω => ‖g ω • f ω‖ ^ 2) = fun ω => (g ω) ^ 2 * ‖f ω‖ ^ 2 := by
    ext ω
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [hnorm]
  have hind2 : IndepFun (fun ω => (g ω) ^ 2) (fun ω => ‖f ω‖ ^ 2) μ :=
    hind.symm.comp (measurable_id.pow_const 2) (continuous_norm.measurable.pow_const 2)
  exact hind2.integrable_mul hg.integrable_sq
    ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf)

lemma memLp_linearMap [MeasurableSpace Ω] {μ : Measure Ω} {d₁ d₂ : ℕ}
    (L : (Fin d₁ → ℝ) →ₗ[ℝ] (Fin d₂ → ℝ))
    {f : Ω → Fin d₁ → ℝ} (hf : MemLp f 2 μ) :
    MemLp (fun ω => L (f ω)) 2 μ :=
  L.toContinuousLinearMap.comp_memLp' hf

lemma memLp_linearMap_real [MeasurableSpace Ω] {μ : Measure Ω} {d : ℕ}
    (L : (Fin d → ℝ) →ₗ[ℝ] ℝ)
    {f : Ω → Fin d → ℝ} (hf : MemLp f 2 μ) :
    MemLp (fun ω => L (f ω)) 2 μ :=
  L.toContinuousLinearMap.comp_memLp' hf

lemma stronglyMeasurable_linearMap {d₁ d₂ : ℕ} {m : MeasurableSpace Ω}
    (L : (Fin d₁ → ℝ) →ₗ[ℝ] (Fin d₂ → ℝ))
    {f : Ω → Fin d₁ → ℝ} (hf : StronglyMeasurable[m] f) :
    StronglyMeasurable[m] (fun ω => L (f ω)) :=
  L.toContinuousLinearMap.continuous.comp_stronglyMeasurable hf

lemma memLp_coord [MeasurableSpace Ω] {μ : Measure Ω} {d : ℕ}
    {f : Ω → Fin d → ℝ} (hf : MemLp f 2 μ) (c : Fin d) :
    MemLp (fun ω => f ω c) 2 μ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) c).comp_memLp' hf

lemma integral_coord [MeasurableSpace Ω] {μ : Measure Ω} {d : ℕ}
    {f : Ω → Fin d → ℝ} (hf : Integrable f μ) (c : Fin d) :
    (∫ ω, f ω ∂μ) c = ∫ ω, f ω c ∂μ :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) c).integral_comp_comm hf).symm

lemma integrable_smul_of_memLp [MeasurableSpace Ω] {μ : Measure Ω} {d : ℕ}
    {g : Ω → ℝ} {f : Ω → Fin d → ℝ}
    (hg : MemLp g 2 μ) (hf : MemLp f 2 μ) :
    Integrable (fun ω => g ω • f ω) μ := by
  rw [integrable_pi_iff]
  intro c
  have hfc : MemLp (fun ω => f ω c) 2 μ := memLp_coord hf c
  have hmul : Integrable (g * fun ω => f ω c) μ := hg.integrable_mul hfc
  exact hmul

lemma scalar_split [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {w : ℕ → Ω → ℝ}
    (hw : ∀ k, Measurable (w k)) (hind : iIndepFun w μ)
    (hlp : ∀ k, MemLp (w k) 2 μ)
    (hmean : ∀ k, ∫ ω, w k ω ∂μ = 0)
    (hvar : ∀ k, ∫ ω, (w k ω) ^ 2 ∂μ = 1)
    {k : ℕ} {a b : Ω → ℝ}
    (ha_m : StronglyMeasurable[filtration w k] a) (ha_l : MemLp a 2 μ)
    (hb_m : StronglyMeasurable[filtration w k] b) (hb_l : MemLp b 2 μ)
    (h0 : ∀ᵐ ω ∂μ, a ω + w k ω * b ω = 0) :
    (∀ᵐ ω ∂μ, a ω = 0) ∧ (∀ᵐ ω ∂μ, b ω = 0) := by
  have hint_a2 : Integrable (fun ω => (a ω) ^ 2) μ := ha_l.integrable_sq
  have hint_b2 : Integrable (fun ω => (b ω) ^ 2) μ := hb_l.integrable_sq
  have hind_ab : IndepFun (fun ω => a ω * b ω) (w k) μ :=
    indepFun_of_stronglyMeasurable_filtration hw hind (ha_m.mul hb_m)
  have hind_b2 : IndepFun (fun ω => (b ω) ^ 2) (fun ω => (w k ω) ^ 2) μ :=
    (indepFun_of_stronglyMeasurable_filtration hw hind (hb_m.pow 2)).comp
      measurable_id (measurable_id.pow_const 2)
  have hint_ab : Integrable (fun ω => a ω * b ω) μ := ha_l.integrable_mul hb_l
  have hint_w : Integrable (w k) μ := (hlp k).integrable one_le_two
  have hint_w2 : Integrable (fun ω => (w k ω) ^ 2) μ := (hlp k).integrable_sq
  have hint_cross : Integrable (fun ω => 2 * (a ω * b ω * w k ω)) μ :=
    (hind_ab.integrable_mul hint_ab hint_w).const_mul 2
  have hint_bw : Integrable (fun ω => (b ω) ^ 2 * (w k ω) ^ 2) μ :=
    hind_b2.integrable_mul hint_b2 hint_w2
  have hint12 : Integrable (fun ω => (a ω) ^ 2 + 2 * (a ω * b ω * w k ω)) μ :=
    hint_a2.add hint_cross
  have hsq0 : ∫ ω, (a ω + w k ω * b ω) ^ 2 ∂μ = 0 := by
    have hze : (fun ω => (a ω + w k ω * b ω) ^ 2) =ᵐ[μ] fun _ => (0 : ℝ) := by
      filter_upwards [h0] with ω hω
      simp [hω]
    rw [integral_congr_ae hze, integral_zero]
  have hexp : (fun ω => (a ω + w k ω * b ω) ^ 2) =
      fun ω => ((a ω) ^ 2 + 2 * (a ω * b ω * w k ω)) + (b ω) ^ 2 * (w k ω) ^ 2 := by
    ext ω; ring
  rw [hexp, integral_add hint12 hint_bw, integral_add hint_a2 hint_cross, integral_const_mul] at hsq0
  have hcross0 : ∫ ω, a ω * b ω * w k ω ∂μ = 0 := by
    rw [hind_ab.integral_fun_mul_eq_mul_integral hint_ab.aestronglyMeasurable
      hint_w.aestronglyMeasurable, hmean k, mul_zero]
  have hbw : ∫ ω, (b ω) ^ 2 * (w k ω) ^ 2 ∂μ = ∫ ω, (b ω) ^ 2 ∂μ := by
    rw [hind_b2.integral_fun_mul_eq_mul_integral hint_b2.aestronglyMeasurable
      hint_w2.aestronglyMeasurable, hvar k, mul_one]
  rw [hcross0, mul_zero, add_zero, hbw] at hsq0
  have ha_nn : 0 ≤ ∫ ω, (a ω) ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
  have hb_nn : 0 ≤ ∫ ω, (b ω) ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
  have ha_eq : ∫ ω, (a ω) ^ 2 ∂μ = 0 := by linarith
  have hb_eq : ∫ ω, (b ω) ^ 2 ∂μ = 0 := by linarith
  have ha_ae : (fun ω => (a ω) ^ 2) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun ω => sq_nonneg _) hint_a2).1 ha_eq
  have hb_ae : (fun ω => (b ω) ^ 2) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun ω => sq_nonneg _) hint_b2).1 hb_eq
  constructor
  · filter_upwards [ha_ae] with ω hω
    exact sq_eq_zero_iff.mp hω
  · filter_upwards [hb_ae] with ω hω
    exact sq_eq_zero_iff.mp hω

lemma submodule_split [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {w : ℕ → Ω → ℝ} {n : ℕ}
    (hw : ∀ k, Measurable (w k)) (hind : iIndepFun w μ)
    (hlp : ∀ k, MemLp (w k) 2 μ)
    (hmean : ∀ k, ∫ ω, w k ω ∂μ = 0)
    (hvar : ∀ k, ∫ ω, (w k ω) ^ 2 ∂μ = 1)
    {k : ℕ} {a b : Ω → Fin n → ℝ}
    (ha_m : StronglyMeasurable[filtration w k] a) (ha_l : MemLp a 2 μ)
    (hb_m : StronglyMeasurable[filtration w k] b) (hb_l : MemLp b 2 μ)
    (S : Submodule ℝ (Fin n → ℝ))
    (hS : ∀ᵐ ω ∂μ, a ω + w k ω • b ω ∈ S) :
    (∀ᵐ ω ∂μ, a ω ∈ S) ∧ (∀ᵐ ω ∂μ, b ω ∈ S) := by
  obtain ⟨T, hT⟩ := Submodule.exists_isCompl S
  let P : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := T.subtype.comp (Submodule.projectionOnto T S hT.symm)
  have hker : ∀ x, P x = 0 ↔ x ∈ S := by
    intro x
    change (Submodule.projectionOnto T S hT.symm x : Fin n → ℝ) = 0 ↔ x ∈ S
    rw [ZeroMemClass.coe_eq_zero, ← LinearMap.mem_ker, Submodule.ker_projectionOnto]
  have hPa_m : StronglyMeasurable[filtration w k] (fun ω => P (a ω)) :=
    stronglyMeasurable_linearMap P ha_m
  have hPb_m : StronglyMeasurable[filtration w k] (fun ω => P (b ω)) :=
    stronglyMeasurable_linearMap P hb_m
  have hPa_l : MemLp (fun ω => P (a ω)) 2 μ := memLp_linearMap P ha_l
  have hPb_l : MemLp (fun ω => P (b ω)) 2 μ := memLp_linearMap P hb_l
  have hcoord : ∀ i : Fin n,
      (∀ᵐ ω ∂μ, P (a ω) i = 0) ∧ (∀ᵐ ω ∂μ, P (b ω) i = 0) := by
    intro i
    have haL_m : StronglyMeasurable[filtration w k] (fun ω => P (a ω) i) :=
      (ContinuousLinearMap.proj (R := ℝ) i).continuous.comp_stronglyMeasurable hPa_m
    have hbL_m : StronglyMeasurable[filtration w k] (fun ω => P (b ω) i) :=
      (ContinuousLinearMap.proj (R := ℝ) i).continuous.comp_stronglyMeasurable hPb_m
    have haL_l : MemLp (fun ω => P (a ω) i) 2 μ := memLp_coord hPa_l i
    have hbL_l : MemLp (fun ω => P (b ω) i) 2 μ := memLp_coord hPb_l i
    have h0 : ∀ᵐ ω ∂μ, P (a ω) i + w k ω * P (b ω) i = 0 := by
      filter_upwards [hS] with ω hω
      have hP0 : P (a ω + w k ω • b ω) = 0 := (hker _).2 hω
      have hi := congrFun hP0 i
      simpa [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hi
    exact scalar_split hw hind hlp hmean hvar haL_m haL_l hbL_m hbL_l h0
  constructor
  · have hall : ∀ᵐ ω ∂μ, ∀ i : Fin n, P (a ω) i = 0 :=
      ae_all_iff.2 fun i => (hcoord i).1
    filter_upwards [hall] with ω hω
    exact (hker _).1 (funext hω)
  · have hall : ∀ᵐ ω ∂μ, ∀ i : Fin n, P (b ω) i = 0 :=
      ae_all_iff.2 fun i => (hcoord i).2
    filter_upwards [hall] with ω hω
    exact (hker _).1 (funext hω)

end FiltrationAndL2

section NullSubspaces

variable {n m : ℕ}
variable (A A' : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
variable (B B' : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ))

lemma mem_Null_succ {j : ℕ} {x : Fin n → ℝ} :
    x ∈ Null A A' B B' (j + 1) ↔
      ∃ u : Fin m → ℝ, A x + B u ∈ Null A A' B B' j ∧ A' x + B' u ∈ Null A A' B B' j := by
  simp only [Null, Submodule.mem_map, Submodule.mem_inf, Submodule.mem_comap,
    LinearMap.coprod_apply, LinearMap.fst_apply, Prod.exists]
  constructor
  · rintro ⟨a, u, ⟨h1, h2⟩, rfl⟩
    exact ⟨u, h1, h2⟩
  · rintro ⟨u, h1, h2⟩
    exact ⟨x, u, ⟨h1, h2⟩, rfl⟩

lemma Null_step_mono {S T : Submodule ℝ (Fin n → ℝ)} (h : S ≤ T) :
    ((S.comap (A.coprod B) ⊓ S.comap (A'.coprod B')).map
      (LinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ))) ≤
    ((T.comap (A.coprod B) ⊓ T.comap (A'.coprod B')).map
      (LinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ))) :=
  Submodule.map_mono (inf_le_inf (Submodule.comap_mono h) (Submodule.comap_mono h))

lemma Null_mono : Monotone (Null A A' B B') := by
  refine monotone_nat_of_le_succ fun j => ?_
  induction j with
  | zero => exact bot_le
  | succ j ih => exact Null_step_mono A A' B B' ih

lemma Null_eq_of_eq_succ {j : ℕ} (h : Null A A' B B' j = Null A A' B B' (j + 1)) :
    ∀ k, Null A A' B B' (j + k) = Null A A' B B' j
  | 0 => rfl
  | k + 1 => by
      have ih := Null_eq_of_eq_succ h k
      change ((Null A A' B B' (j + k)).comap (A.coprod B) ⊓
        (Null A A' B B' (j + k)).comap (A'.coprod B')).map
        (LinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ)) = Null A A' B B' j
      rw [ih]
      exact h.symm

lemma Null_le_Null_n (k : ℕ) : Null A A' B B' k ≤ Null A A' B B' n := by
  by_cases hk : k ≤ n
  · exact Null_mono A A' B B' hk
  · have hstab : ∃ j ≤ n, Null A A' B B' j = Null A A' B B' (j + 1) := by
      by_contra hall
      push_neg at hall
      have hlt : ∀ j ≤ n, Module.finrank ℝ (Null A A' B B' j) <
          Module.finrank ℝ (Null A A' B B' (j + 1)) := fun j hj =>
        Submodule.finrank_lt_finrank_of_lt
          (lt_of_le_of_ne (Null_mono A A' B B' (Nat.le_succ j)) (hall j hj))
      have hge : ∀ j ≤ n + 1, j ≤ Module.finrank ℝ (Null A A' B B' j) := by
        intro j
        induction j with
        | zero => intro _; exact Nat.zero_le _
        | succ j ih =>
            intro hj
            have h1 := ih (Nat.le_of_succ_le hj)
            have h2 := hlt j (Nat.le_of_succ_le_succ hj)
            omega
      have hbig := hge (n + 1) le_rfl
      have hle : Module.finrank ℝ (Null A A' B B' (n + 1)) ≤ n := by
        calc Module.finrank ℝ (Null A A' B B' (n + 1))
            ≤ Module.finrank ℝ (Fin n → ℝ) := Submodule.finrank_le _
          _ = n := by simp
      omega
    obtain ⟨j, hjn, hj⟩ := hstab
    have hjk : j ≤ k := by omega
    have h1 : Null A A' B B' k = Null A A' B B' j := by
      simpa [Nat.add_sub_of_le hjk] using Null_eq_of_eq_succ A A' B B' hj (k - j)
    have h2 : Null A A' B B' n = Null A A' B B' j := by
      simpa [Nat.add_sub_of_le hjn] using Null_eq_of_eq_succ A A' B B' hj (n - j)
    rw [h1, h2]

lemma exists_null_selector (j : ℕ) :
    ∃ K : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ),
      ∀ x ∈ Null A A' B B' (j + 1),
        A x + B (K x) ∈ Null A A' B B' j ∧ A' x + B' (K x) ∈ Null A A' B B' j := by
  let E : Submodule ℝ ((Fin n → ℝ) × (Fin m → ℝ)) :=
    (Null A A' B B' j).comap (A.coprod B) ⊓ (Null A A' B B' j).comap (A'.coprod B')
  let p : E →ₗ[ℝ] Null A A' B B' (j + 1) :=
    LinearMap.codRestrict (Null A A' B B' (j + 1))
      ((LinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ)).comp E.subtype)
      (fun e => Submodule.mem_map_of_mem e.2)
  have hp : Function.Surjective p := by
    rintro ⟨x, hx⟩
    rcases hx with ⟨⟨a, u⟩, he, rfl⟩
    exact ⟨⟨(a, u), he⟩, rfl⟩
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective p (LinearMap.range_eq_top.mpr hp)
  obtain ⟨T, hT⟩ := Submodule.exists_isCompl (Null A A' B B' (j + 1))
  let proj : (Fin n → ℝ) →ₗ[ℝ] Null A A' B B' (j + 1) :=
    Submodule.projectionOnto (Null A A' B B' (j + 1)) T hT
  let K : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    (LinearMap.snd ℝ (Fin n → ℝ) (Fin m → ℝ)).comp (E.subtype.comp (s.comp proj))
  refine ⟨K, fun x hx => ?_⟩
  have hproj : proj x = ⟨x, hx⟩ := Submodule.projectionOnto_apply_left hT ⟨x, hx⟩
  have hps : p (s ⟨x, hx⟩) = ⟨x, hx⟩ := by
    have := LinearMap.congr_fun hs ⟨x, hx⟩
    simpa using this
  have hfst : (s ⟨x, hx⟩).1.1 = x := congrArg Subtype.val hps
  have hsnd : K x = (s ⟨x, hx⟩).1.2 := by
    simp [K, hproj]
  obtain ⟨he1, he2⟩ := (s ⟨x, hx⟩).2
  change A (s ⟨x, hx⟩).1.1 + B (s ⟨x, hx⟩).1.2 ∈ Null A A' B B' j at he1
  change A' (s ⟨x, hx⟩).1.1 + B' (s ⟨x, hx⟩).1.2 ∈ Null A A' B B' j at he2
  rw [hfst, ← hsnd] at he1 he2
  exact ⟨he1, he2⟩

end NullSubspaces

section ExactNullControllability

variable {n m : ℕ} {Ω : Type}
variable (A A' : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
variable (B B' : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ))
variable (w : ℕ → Ω → ℝ)

def trajFrom (k : ℕ) (x : Ω → Fin n → ℝ) (u : ℕ → Ω → Fin m → ℝ) :
    ℕ → Ω → Fin n → ℝ
  | 0, ω => x ω
  | j + 1, ω => step A A' B B' (trajFrom k x u j ω) (u j ω) (w (k + j) ω)

lemma trajFrom_zero_eq_traj (x₀ : Fin n → ℝ) (u : ℕ → Ω → Fin m → ℝ) (j : ℕ) :
    trajFrom A A' B B' w 0 (fun _ => x₀) u j = traj A A' B B' w x₀ u j := by
  induction j with
  | zero => rfl
  | succ j ih =>
      ext ω i
      simp [trajFrom, traj, ih]

lemma trajFrom_succ_shift (k : ℕ) (x : Ω → Fin n → ℝ) (u : ℕ → Ω → Fin m → ℝ) (j : ℕ) :
    trajFrom A A' B B' w k x u (j + 1) =
      trajFrom A A' B B' w (k + 1) (fun ω => step A A' B B' (x ω) (u 0 ω) (w k ω))
        (fun t => u (t + 1)) j := by
  induction j with
  | zero =>
      ext ω i
      simp [trajFrom]
  | succ j ih =>
      ext ω i
      have hadd : k + (j + 1) = k + 1 + j := by omega
      change step A A' B B' (trajFrom A A' B B' w k x u (j + 1) ω) (u (j + 1) ω)
        (w (k + (j + 1)) ω) i =
        step A A' B B' (trajFrom A A' B B' w (k + 1) (fun ω => step A A' B B' (x ω) (u 0 ω) (w k ω))
          (fun t => u (t + 1)) j ω) (u (j + 1) ω) (w (k + 1 + j) ω) i
      rw [ih, hadd]

lemma step_adaptedL2 [MeasurableSpace Ω] {μ : Measure Ω}
    (hw : ∀ k, Measurable (w k)) (hind : iIndepFun w μ) (hlp : ∀ k, MemLp (w k) 2 μ)
    {k : ℕ} {x : Ω → Fin n → ℝ} {v : Ω → Fin m → ℝ}
    (hx_m : StronglyMeasurable[filtration w k] x) (hx_l : MemLp x 2 μ)
    (hv_m : StronglyMeasurable[filtration w k] v) (hv_l : MemLp v 2 μ) :
    StronglyMeasurable[filtration w (k + 1)] (fun ω => step A A' B B' (x ω) (v ω) (w k ω)) ∧
    MemLp (fun ω => step A A' B B' (x ω) (v ω) (w k ω)) 2 μ := by
  have ha_m : StronglyMeasurable[filtration w k] (fun ω => A (x ω) + B (v ω)) :=
    (stronglyMeasurable_linearMap A hx_m).add (stronglyMeasurable_linearMap B hv_m)
  have hb_m : StronglyMeasurable[filtration w k] (fun ω => A' (x ω) + B' (v ω)) :=
    (stronglyMeasurable_linearMap A' hx_m).add (stronglyMeasurable_linearMap B' hv_m)
  have ha_l : MemLp (fun ω => A (x ω) + B (v ω)) 2 μ :=
    (memLp_linearMap A hx_l).add (memLp_linearMap B hv_l)
  have hb_l : MemLp (fun ω => A' (x ω) + B' (v ω)) 2 μ :=
    (memLp_linearMap A' hx_l).add (memLp_linearMap B' hv_l)
  have hmono : filtration w k ≤ filtration w (k + 1) := filtration_mono (Nat.le_succ k)
  constructor
  · exact (ha_m.mono hmono).add
      ((stronglyMeasurable_w_filtration (Nat.lt_succ_self k)).smul (hb_m.mono hmono))
  · exact ha_l.add (memLp_smul_of_indepFun hb_l (hlp k)
      (indepFun_of_stronglyMeasurable_filtration hw hind hb_m))

lemma traj_adaptedL2 [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hw : ∀ k, Measurable (w k)) (hind : iIndepFun w μ) (hlp : ∀ k, MemLp (w k) 2 μ)
    {N : ℕ} {x₀ : Fin n → ℝ} {u : ℕ → Ω → Fin m → ℝ}
    (hu : AdaptedL2 w μ N u) :
    ∀ k ≤ N,
      StronglyMeasurable[filtration w k] (traj A A' B B' w x₀ u k) ∧
      MemLp (traj A A' B B' w x₀ u k) 2 μ := by
  intro k
  induction k with
  | zero =>
      intro _
      exact ⟨stronglyMeasurable_const, memLp_const x₀⟩
  | succ k ih =>
      intro hk
      obtain ⟨hx_m, hx_l⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨hv_m, hv_l⟩ := hu k hk
      exact step_adaptedL2 A A' B B' w hw hind hlp hx_m hx_l hv_m hv_l

lemma steers_null_from_iff [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hw : ∀ k, Measurable (w k)) (hind : iIndepFun w μ) (hlp : ∀ k, MemLp (w k) 2 μ)
    (hmean : ∀ k, ∫ ω, w k ω ∂μ = 0) (hvar : ∀ k, ∫ ω, (w k ω) ^ 2 ∂μ = 1)
    (j : ℕ) :
    ∀ (k : ℕ) (x : Ω → Fin n → ℝ),
      StronglyMeasurable[filtration w k] x → MemLp x 2 μ →
      ((∃ u : ℕ → Ω → Fin m → ℝ,
          (∀ t < j, StronglyMeasurable[filtration w (k + t)] (u t) ∧ MemLp (u t) 2 μ) ∧
          (∀ᵐ ω ∂μ, trajFrom A A' B B' w k x u j ω = 0)) ↔
        ∀ᵐ ω ∂μ, x ω ∈ Null A A' B B' j) := by
  induction j with
  | zero =>
      intro k x _ _
      constructor
      · rintro ⟨_, _, h0⟩
        filter_upwards [h0] with ω hω
        simpa [trajFrom, Null] using hω
      · intro h0
        refine ⟨fun _ _ => 0, fun t ht => (Nat.not_lt_zero t ht).elim, ?_⟩
        filter_upwards [h0] with ω hω
        simpa [trajFrom, Null] using hω
  | succ j ih =>
      intro k x hx_m hx_l
      constructor
      · rintro ⟨u, hu, h0⟩
        have hu0 : StronglyMeasurable[filtration w k] (u 0) ∧ MemLp (u 0) 2 μ := by
          have := hu 0 (Nat.zero_lt_succ j)
          rwa [Nat.add_zero] at this
        let x1 : Ω → Fin n → ℝ := fun ω => step A A' B B' (x ω) (u 0 ω) (w k ω)
        obtain ⟨hx1_m, hx1_l⟩ := step_adaptedL2 A A' B B' w hw hind hlp hx_m hx_l hu0.1 hu0.2
        have hstep_steer : ∃ u' : ℕ → Ω → Fin m → ℝ,
            (∀ t < j, StronglyMeasurable[filtration w (k + 1 + t)] (u' t) ∧ MemLp (u' t) 2 μ) ∧
            (∀ᵐ ω ∂μ, trajFrom A A' B B' w (k + 1) x1 u' j ω = 0) := by
          refine ⟨fun t => u (t + 1), fun t ht => ?_, ?_⟩
          · have h1 := hu (t + 1) (Nat.succ_lt_succ ht)
            have hadd : k + (t + 1) = k + 1 + t := by omega
            rwa [hadd] at h1
          · simpa [trajFrom_succ_shift, x1] using h0
        have hx1_null : ∀ᵐ ω ∂μ, x1 ω ∈ Null A A' B B' j :=
          (ih (k + 1) x1 hx1_m hx1_l).1 hstep_steer
        have ha_m : StronglyMeasurable[filtration w k] (fun ω => A (x ω) + B (u 0 ω)) :=
          (stronglyMeasurable_linearMap A hx_m).add (stronglyMeasurable_linearMap B hu0.1)
        have hb_m : StronglyMeasurable[filtration w k] (fun ω => A' (x ω) + B' (u 0 ω)) :=
          (stronglyMeasurable_linearMap A' hx_m).add (stronglyMeasurable_linearMap B' hu0.1)
        have ha_l : MemLp (fun ω => A (x ω) + B (u 0 ω)) 2 μ :=
          (memLp_linearMap A hx_l).add (memLp_linearMap B hu0.2)
        have hb_l : MemLp (fun ω => A' (x ω) + B' (u 0 ω)) 2 μ :=
          (memLp_linearMap A' hx_l).add (memLp_linearMap B' hu0.2)
        obtain ⟨ha_null, hb_null⟩ := submodule_split hw hind hlp hmean hvar
          ha_m ha_l hb_m hb_l (Null A A' B B' j) hx1_null
        filter_upwards [ha_null, hb_null] with ω h1 h2
        exact (mem_Null_succ A A' B B').2 ⟨u 0 ω, h1, h2⟩
      · intro hx_null
        obtain ⟨K, hK⟩ := exists_null_selector A A' B B' j
        let v : Ω → Fin m → ℝ := fun ω => K (x ω)
        have hv_m : StronglyMeasurable[filtration w k] v := stronglyMeasurable_linearMap K hx_m
        have hv_l : MemLp v 2 μ := memLp_linearMap K hx_l
        let x1 : Ω → Fin n → ℝ := fun ω => step A A' B B' (x ω) (v ω) (w k ω)
        obtain ⟨hx1_m, hx1_l⟩ := step_adaptedL2 A A' B B' w hw hind hlp hx_m hx_l hv_m hv_l
        have hx1_null : ∀ᵐ ω ∂μ, x1 ω ∈ Null A A' B B' j := by
          filter_upwards [hx_null] with ω hω
          obtain ⟨h1, h2⟩ := hK (x ω) hω
          exact Submodule.add_mem _ h1 (Submodule.smul_mem _ _ h2)
        obtain ⟨u', hu', h0'⟩ := (ih (k + 1) x1 hx1_m hx1_l).2 hx1_null
        refine ⟨fun t => match t with | 0 => v | t + 1 => u' t, ?_, ?_⟩
        · intro t ht
          cases t with
          | zero =>
              rw [Nat.add_zero]
              exact ⟨hv_m, hv_l⟩
          | succ t =>
              have h1 := hu' t (Nat.lt_of_succ_lt_succ ht)
              have hadd : k + (t + 1) = k + 1 + t := by omega
              rw [hadd]
              exact h1
        · simpa [trajFrom_succ_shift, x1] using h0'

lemma steers_null_iff [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hw : ∀ k, Measurable (w k)) (hind : iIndepFun w μ) (hlp : ∀ k, MemLp (w k) 2 μ)
    (hmean : ∀ k, ∫ ω, w k ω ∂μ = 0) (hvar : ∀ k, ∫ ω, (w k ω) ^ 2 ∂μ = 1)
    (N : ℕ) (x₀ : Fin n → ℝ) :
    Steers A A' B B' w μ N x₀ (fun _ => 0) ↔ x₀ ∈ Null A A' B B' N := by
  have h := steers_null_from_iff A A' B B' w hw hind hlp hmean hvar N 0
    (fun _ => x₀) stronglyMeasurable_const (memLp_const x₀)
  have hiff1 : Steers A A' B B' w μ N x₀ (fun _ => 0) ↔
      ∃ u : ℕ → Ω → Fin m → ℝ,
        (∀ t < N, StronglyMeasurable[filtration w (0 + t)] (u t) ∧ MemLp (u t) 2 μ) ∧
        (∀ᵐ ω ∂μ, trajFrom A A' B B' w 0 (fun _ => x₀) u N ω = 0) := by
    constructor
    · rintro ⟨u, hu, h0⟩
      refine ⟨u, fun t ht => ?_, by simpa [trajFrom_zero_eq_traj] using h0⟩
      rw [Nat.zero_add]; exact hu t ht
    · rintro ⟨u, hu, h0⟩
      refine ⟨u, fun t ht => ?_, by simpa [trajFrom_zero_eq_traj] using h0⟩
      have := hu t ht; rwa [Nat.zero_add] at this
  rw [hiff1, h]
  constructor
  · intro hae
    have hne : (μ Set.univ) ≠ 0 := by simp
    have hnonempty : ∃ ω : Ω, x₀ ∈ Null A A' B B' N := by
      by_contra hnone
      push_neg at hnone
      have hzero : μ Set.univ = 0 := by
        rw [← ae_iff.mp hae]
        congr 1
        ext ω
        simp [hnone ω]
      exact hne hzero
    exact hnonempty.choose_spec
  · intro hx
    exact Eventually.of_forall fun _ => hx

lemma variable_horizon_null_iff [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hw : ∀ k, Measurable (w k)) (hind : iIndepFun w μ) (hlp : ∀ k, MemLp (w k) 2 μ)
    (hmean : ∀ k, ∫ ω, w k ω ∂μ = 0) (hvar : ∀ k, ∫ ω, (w k ω) ^ 2 ∂μ = 1) :
    (∀ x₀, ∃ N > 0, Steers A A' B B' w μ N x₀ (fun _ => 0)) ↔ Null A A' B B' n = ⊤ := by
  constructor
  · intro h
    rw [Submodule.eq_top_iff']
    intro x₀
    obtain ⟨N, _, hN⟩ := h x₀
    exact Null_le_Null_n A A' B B' N ((steers_null_iff A A' B B' w hw hind hlp hmean hvar N x₀).1 hN)
  · intro htop x₀
    refine ⟨max n 1, by omega, ?_⟩
    rw [steers_null_iff A A' B B' w hw hind hlp hmean hvar]
    have hle : Null A A' B B' n ≤ Null A A' B B' (max n 1) := Null_mono A A' B B' (le_max_left n 1)
    rw [htop] at hle
    exact hle trivial

end ExactNullControllability

section FinsetHelpers

def liftFinset {k : ℕ} (J : Finset (Fin k)) : Finset (Fin (k + 1)) :=
  J.map Fin.castSuccEmb

noncomputable def unliftFinset {k : ℕ} (I : Finset (Fin (k + 1))) : Finset (Fin k) :=
  I.preimage Fin.castSucc (fun _ _ _ _ h => Fin.castSucc_injective k h)

lemma mem_liftFinset {k : ℕ} {J : Finset (Fin k)} {x : Fin (k + 1)} :
    x ∈ liftFinset J ↔ ∃ j ∈ J, j.castSucc = x := by
  simp [liftFinset]

lemma mem_unliftFinset {k : ℕ} {I : Finset (Fin (k + 1))} {j : Fin k} :
    j ∈ unliftFinset I ↔ j.castSucc ∈ I :=
  Finset.mem_preimage

lemma last_not_mem_liftFinset {k : ℕ} (J : Finset (Fin k)) :
    Fin.last k ∉ liftFinset J := by
  rw [mem_liftFinset]
  rintro ⟨j, _, hj⟩
  exact Fin.castSucc_ne_last j hj

lemma unliftFinset_liftFinset {k : ℕ} (J : Finset (Fin k)) :
    unliftFinset (liftFinset J) = J := by
  ext j
  rw [mem_unliftFinset, mem_liftFinset]
  constructor
  · rintro ⟨a, ha, heq⟩
    exact (Fin.castSucc_injective k heq) ▸ ha
  · intro hj
    exact ⟨j, hj, rfl⟩

lemma unliftFinset_erase_insert_last {k : ℕ} (J : Finset (Fin k)) :
    unliftFinset ((insert (Fin.last k) (liftFinset J)).erase (Fin.last k)) = J := by
  rw [Finset.erase_insert (last_not_mem_liftFinset J)]
  exact unliftFinset_liftFinset J

lemma liftFinset_unliftFinset {k : ℕ} {I : Finset (Fin (k + 1))} (h : Fin.last k ∉ I) :
    liftFinset (unliftFinset I) = I := by
  ext x
  rw [mem_liftFinset]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact mem_unliftFinset.1 hj
  · intro hx
    have hne : x ≠ Fin.last k := fun heq => h (heq ▸ hx)
    refine ⟨x.castPred hne, ?_, Fin.castSucc_castPred x hne⟩
    rw [mem_unliftFinset, Fin.castSucc_castPred x hne]
    exact hx

lemma insert_last_liftFinset_unliftFinset {k : ℕ} {I : Finset (Fin (k + 1))} (h : Fin.last k ∈ I) :
    insert (Fin.last k) (liftFinset (unliftFinset (I.erase (Fin.last k)))) = I := by
  rw [liftFinset_unliftFinset (Finset.notMem_erase _ _), Finset.insert_erase h]

def shiftFinset {k : ℕ} (J : Finset (Fin k)) : Finset (Fin (k + 1)) :=
  J.map (Fin.succEmb k)

noncomputable def unshiftFinset {k : ℕ} (I : Finset (Fin (k + 1))) : Finset (Fin k) :=
  I.preimage Fin.succ (fun _ _ _ _ h => Fin.succ_injective k h)

lemma mem_shiftFinset {k : ℕ} {J : Finset (Fin k)} {x : Fin (k + 1)} :
    x ∈ shiftFinset J ↔ ∃ j ∈ J, j.succ = x := by
  simp [shiftFinset, Fin.succEmb]

lemma mem_unshiftFinset {k : ℕ} {I : Finset (Fin (k + 1))} {j : Fin k} :
    j ∈ unshiftFinset I ↔ j.succ ∈ I :=
  Finset.mem_preimage

lemma zero_not_mem_shiftFinset {k : ℕ} (J : Finset (Fin k)) :
    (0 : Fin (k + 1)) ∉ shiftFinset J := by
  rw [mem_shiftFinset]
  rintro ⟨j, _, hj⟩
  exact Fin.succ_ne_zero j hj

lemma unshiftFinset_shiftFinset {k : ℕ} (J : Finset (Fin k)) :
    unshiftFinset (shiftFinset J) = J := by
  ext j
  rw [mem_unshiftFinset, mem_shiftFinset]
  constructor
  · rintro ⟨a, ha, heq⟩
    exact (Fin.succ_injective k heq) ▸ ha
  · intro hj
    exact ⟨j, hj, rfl⟩

lemma unshiftFinset_erase_insert_zero {k : ℕ} (J : Finset (Fin k)) :
    unshiftFinset ((insert 0 (shiftFinset J)).erase 0) = J := by
  rw [Finset.erase_insert (zero_not_mem_shiftFinset J)]
  exact unshiftFinset_shiftFinset J

lemma shiftFinset_unshiftFinset {k : ℕ} {I : Finset (Fin (k + 1))} (h : (0 : Fin (k + 1)) ∉ I) :
    shiftFinset (unshiftFinset I) = I := by
  ext x
  rw [mem_shiftFinset]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact mem_unshiftFinset.1 hj
  · intro hx
    refine Fin.cases (fun hx0 => (h hx0).elim) (fun j hj => ?_) x hx
    exact ⟨j, mem_unshiftFinset.2 hj, rfl⟩

lemma insert_zero_shiftFinset_unshiftFinset {k : ℕ} {I : Finset (Fin (k + 1))}
    (h : (0 : Fin (k + 1)) ∈ I) :
    insert 0 (shiftFinset (unshiftFinset (I.erase 0))) = I := by
  rw [shiftFinset_unshiftFinset (Finset.notMem_erase _ _), Finset.insert_erase h]

lemma last_mem_shiftFinset_iff {k : ℕ} (I : Finset (Fin (k + 1))) :
    Fin.last (k + 1) ∈ shiftFinset I ↔ Fin.last k ∈ I := by
  rw [mem_shiftFinset]
  constructor
  · rintro ⟨j, hj, hjl⟩
    have : j = Fin.last k := Fin.succ_injective (k + 1) (by simpa [Fin.succ_last] using hjl)
    exact this ▸ hj
  · intro h
    exact ⟨Fin.last k, h, Fin.succ_last k⟩

lemma last_mem_insert_zero_shiftFinset_iff {k : ℕ} (I : Finset (Fin (k + 1))) :
    Fin.last (k + 1) ∈ insert 0 (shiftFinset I) ↔ Fin.last k ∈ I := by
  rw [Finset.mem_insert, last_mem_shiftFinset_iff]
  have hne : Fin.last (k + 1) ≠ 0 := by
    intro h; have := congrArg Fin.val h; simp at this
  exact or_iff_right hne

lemma unlift_shift {k : ℕ} (I : Finset (Fin (k + 1))) :
    unliftFinset (shiftFinset I) = shiftFinset (unliftFinset I) := by
  ext x
  rw [mem_unliftFinset, mem_shiftFinset, mem_shiftFinset]
  constructor
  · rintro ⟨j, hj, hje⟩
    refine Fin.cases (fun h => (Fin.succ_ne_zero j (by
      apply Fin.ext; have := congrArg Fin.val h; simpa using this)).elim) (fun y hy => ?_) x hje
    have hEq : j = y.castSucc := by
      apply Fin.ext; have := congrArg Fin.val hy; simpa using this
    exact ⟨y, mem_unliftFinset.2 (hEq ▸ hj), rfl⟩
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y.castSucc, mem_unliftFinset.1 hy, ?_⟩
    apply Fin.ext; simp

lemma unlift_erase_last_shift {k : ℕ} (I : Finset (Fin (k + 1))) :
    unliftFinset ((shiftFinset I).erase (Fin.last (k + 1))) =
      shiftFinset (unliftFinset (I.erase (Fin.last k))) := by
  ext x
  rw [mem_unliftFinset, Finset.mem_erase, mem_shiftFinset, mem_shiftFinset]
  constructor
  · rintro ⟨hne, j, hj, hje⟩
    refine Fin.cases (fun h => (Fin.succ_ne_zero j (by
      apply Fin.ext; have := congrArg Fin.val h; simpa using this)).elim) (fun y hy => ?_) x hje
    have hEq : j = y.castSucc := by
      apply Fin.ext; have := congrArg Fin.val hy; simpa using this
    refine ⟨y, ?_, rfl⟩
    rw [mem_unliftFinset, Finset.mem_erase]
    refine ⟨?_, hEq ▸ hj⟩
    intro hyl
    apply hne
    apply Fin.ext
    have h1 := congrArg Fin.val hyl
    simp only [Fin.val_castSucc, Fin.val_last] at h1 ⊢
    omega
  · rintro ⟨y, hy, rfl⟩
    rw [mem_unliftFinset, Finset.mem_erase] at hy
    refine ⟨?_, y.castSucc, hy.2, by apply Fin.ext; simp⟩
    intro hyl
    apply hy.1
    apply Fin.ext
    have h1 := congrArg Fin.val hyl
    simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_last] at h1 ⊢
    omega

lemma unlift_insert_zero_shift {k : ℕ} (I : Finset (Fin (k + 1))) :
    unliftFinset (insert 0 (shiftFinset I)) = insert 0 (shiftFinset (unliftFinset I)) := by
  ext x
  rw [mem_unliftFinset, Finset.mem_insert, mem_shiftFinset, Finset.mem_insert, mem_shiftFinset]
  constructor
  · rintro (h0 | ⟨j, hj, hje⟩)
    · left; apply Fin.ext; have := congrArg Fin.val h0; simpa using this
    · right
      refine Fin.cases (fun h => (Fin.succ_ne_zero j (by
        apply Fin.ext; have := congrArg Fin.val h; simpa using this)).elim) (fun y hy => ?_) x hje
      have hEq : j = y.castSucc := by
        apply Fin.ext; have := congrArg Fin.val hy; simpa using this
      exact ⟨y, mem_unliftFinset.2 (hEq ▸ hj), rfl⟩
  · rintro (rfl | ⟨y, hy, rfl⟩)
    · left; apply Fin.ext; simp
    · right; exact ⟨y.castSucc, mem_unliftFinset.1 hy, by apply Fin.ext; simp⟩

lemma unlift_erase_last_insert_zero_shift {k : ℕ} (I : Finset (Fin (k + 1))) :
    unliftFinset ((insert 0 (shiftFinset I)).erase (Fin.last (k + 1))) =
      insert 0 (shiftFinset (unliftFinset (I.erase (Fin.last k)))) := by
  ext x
  rw [mem_unliftFinset, Finset.mem_erase, Finset.mem_insert, mem_shiftFinset,
    Finset.mem_insert, mem_shiftFinset]
  constructor
  · rintro ⟨hne, h0 | ⟨j, hj, hje⟩⟩
    · left; apply Fin.ext; have := congrArg Fin.val h0; simpa using this
    · right
      refine Fin.cases (fun h => (Fin.succ_ne_zero j (by
        apply Fin.ext; have := congrArg Fin.val h; simpa using this)).elim) (fun y hy => ?_) x hje
      have hEq : j = y.castSucc := by
        apply Fin.ext; have := congrArg Fin.val hy; simpa using this
      refine ⟨y, ?_, rfl⟩
      rw [mem_unliftFinset, Finset.mem_erase]
      refine ⟨?_, hEq ▸ hj⟩
      intro hyl; apply hne; apply Fin.ext
      have h1 := congrArg Fin.val hyl
      simp only [Fin.val_castSucc, Fin.val_last] at h1 ⊢
      omega
  · rintro (rfl | ⟨y, hy, rfl⟩)
    · refine ⟨?_, Or.inl (by apply Fin.ext; simp)⟩
      intro h; have := congrArg Fin.val h; simp at this
    · rw [mem_unliftFinset, Finset.mem_erase] at hy
      refine ⟨?_, Or.inr ⟨y.castSucc, hy.2, by apply Fin.ext; simp⟩⟩
      intro hyl; apply hy.1; apply Fin.ext
      have h1 := congrArg Fin.val hyl
      simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_last] at h1 ⊢
      omega

end FinsetHelpers

section MultilinearAndTree

variable {Ω : Type}

def mon (w : ℕ → Ω → ℝ) {k : ℕ} (I : Finset (Fin k)) (ω : Ω) : ℝ :=
  ∏ i ∈ I, w i ω

def evalML {d : ℕ} (w : ℕ → Ω → ℝ) (k : ℕ) (c : Finset (Fin k) → Fin d → ℝ) (ω : Ω) : Fin d → ℝ :=
  ∑ I : Finset (Fin k), mon w I ω • c I

noncomputable def projML {d : ℕ} [MeasurableSpace Ω] (w : ℕ → Ω → ℝ) (μ : Measure Ω) (k : ℕ)
    (f : Ω → Fin d → ℝ) (I : Finset (Fin k)) : Fin d → ℝ :=
  ∫ ω, mon w I ω • f ω ∂μ

lemma mon_liftFinset (w : ℕ → Ω → ℝ) {k : ℕ} (J : Finset (Fin k)) (ω : Ω) :
    mon w (liftFinset J) ω = mon w J ω := by
  simp [mon, liftFinset]

lemma mon_insert_last (w : ℕ → Ω → ℝ) {k : ℕ} (J : Finset (Fin k)) (ω : Ω) :
    mon w (insert (Fin.last k) (liftFinset J)) ω = w k ω * mon w J ω := by
  simp [mon, Finset.prod_insert (last_not_mem_liftFinset J), liftFinset]

lemma stronglyMeasurable_mon (w : ℕ → Ω → ℝ) {k : ℕ} (I : Finset (Fin k)) :
    StronglyMeasurable[filtration w k] (mon w I) := by
  unfold mon
  refine (Finset.measurable_prod I fun i _ => ?_).stronglyMeasurable
  exact measurable_w_filtration i.isLt

lemma memLp_mon [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {w : ℕ → Ω → ℝ}
    (hw : ∀ k, Measurable (w k)) (hind : iIndepFun w μ) (hlp : ∀ k, MemLp (w k) 2 μ)
    {k : ℕ} (I : Finset (Fin k)) :
    MemLp (mon w I) 2 μ := by
  induction I using Finset.induction_on with
  | empty =>
      have h1 : mon w (∅ : Finset (Fin k)) = fun _ => (1 : ℝ) := by ext ω; simp [mon]
      rw [h1]
      exact memLp_const (1 : ℝ)
  | @insert a s ha ih =>
      have hprod : mon w (insert a s) = fun ω => w a ω * mon w s ω := by
        ext ω
        simp [mon, Finset.prod_insert ha]
      rw [hprod]
      have hs_ind : IndepFun (mon w s) (w a) μ := by
        let sNat : Finset ℕ := s.map ⟨Fin.val, Fin.val_injective⟩
        have ha_not : (a : ℕ) ∉ sNat := by
          simp only [sNat, Finset.mem_map, Function.Embedding.coeFn_mk]
          rintro ⟨b, hb, hba⟩
          exact ha (Fin.ext hba ▸ hb)
        have h1 := hind.indepFun_finsetProd_of_notMem hw ha_not
        have heq : (∏ j ∈ sNat, w j) = mon w s := by
          ext ω
          simp [sNat, mon, Finset.prod_apply]
        rwa [heq] at h1
      simpa [smul_eq_mul] using memLp_smul_of_indepFun ih (hlp a) hs_ind

lemma integral_mon_mul_mon [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {w : ℕ → Ω → ℝ}
    (hw : ∀ k, Measurable (w k)) (hind : iIndepFun w μ)
    (hmean : ∀ k, ∫ ω, w k ω ∂μ = 0) (hvar : ∀ k, ∫ ω, (w k ω) ^ 2 ∂μ = 1)
    {k : ℕ} (I J : Finset (Fin k)) :
    ∫ ω, mon w I ω * mon w J ω ∂μ = if I = J then 1 else 0 := by
  let f : Fin k → ℝ → ℝ := fun i t =>
    if i ∈ I ∧ i ∈ J then t ^ 2
    else if i ∈ I ∨ i ∈ J then t
    else 1
  have hprod : (fun ω => mon w I ω * mon w J ω) =
      fun ω => ∏ i : Fin k, f i (w i ω) := by
    ext ω
    unfold mon
    have hI : (∏ i ∈ I, w i ω) = ∏ i : Fin k, (if i ∈ I then w i ω else 1) := by
      rw [← Finset.prod_filter]
      congr 1; ext i; simp
    have hJ : (∏ i ∈ J, w i ω) = ∏ i : Fin k, (if i ∈ J then w i ω else 1) := by
      rw [← Finset.prod_filter]
      congr 1; ext i; simp
    rw [hI, hJ, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ I <;> by_cases hj : i ∈ J <;> simp [f, hi, hj, sq]
  rw [hprod]
  have hind_k : iIndepFun (fun i : Fin k => w i) μ :=
    hind.precomp Fin.val_injective
  have hf_meas : ∀ i : Fin k, Measurable (f i) := by
    intro i
    dsimp [f]
    split_ifs
    · exact measurable_id.pow_const 2
    · exact measurable_id
    · exact measurable_const
  have hind_f : iIndepFun (fun i : Fin k => fun ω => f i (w i ω)) μ :=
    hind_k.comp f hf_meas
  rw [hind_f.integral_fun_prod_eq_prod_integral
    (fun i => ((hf_meas i).comp (hw i)).aestronglyMeasurable)]
  by_cases hIJ : I = J
  · subst hIJ
    simp only [↓reduceIte]
    refine Finset.prod_eq_one fun i _ => ?_
    by_cases hi : i ∈ I
    · simpa [f, hi] using hvar i
    · simp [f, hi]
  · simp only [hIJ, ↓reduceIte]
    have hne : ∃ i : Fin k, (i ∈ I ∧ i ∉ J) ∨ (i ∉ I ∧ i ∈ J) := by
      by_contra hall
      push_neg at hall
      apply hIJ
      ext i
      have := hall i
      tauto
    obtain ⟨i₀, hi₀⟩ := hne
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    rcases hi₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simpa [f, h1, h2] using hmean i₀
    · simpa [f, h1, h2] using hmean i₀

lemma evalML_adaptedL2 [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : ℕ} {w : ℕ → Ω → ℝ}
    (hw : ∀ k, Measurable (w k)) (hind : iIndepFun w μ) (hlp : ∀ k, MemLp (w k) 2 μ)
    (k : ℕ) (c : Finset (Fin k) → Fin d → ℝ) :
    StronglyMeasurable[filtration w k] (evalML w k c) ∧ MemLp (evalML w k c) 2 μ := by
  constructor
  · unfold evalML
    refine (Finset.measurable_sum Finset.univ fun I _ => ?_).stronglyMeasurable
    exact (stronglyMeasurable_mon w I).measurable.smul measurable_const
  · refine memLp_finsetSum Finset.univ fun I _ => ?_
    have h1 : MemLp (mon w I) 2 μ := memLp_mon hw hind hlp I
    exact ((ContinuousLinearMap.id ℝ ℝ).smulRight (c I)).comp_memLp' h1

lemma projML_evalML [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : ℕ} {w : ℕ → Ω → ℝ}
    (hw : ∀ k, Measurable (w k)) (hind : iIndepFun w μ) (hlp : ∀ k, MemLp (w k) 2 μ)
    (hmean : ∀ k, ∫ ω, w k ω ∂μ = 0) (hvar : ∀ k, ∫ ω, (w k ω) ^ 2 ∂μ = 1)
    (k : ℕ) (c : Finset (Fin k) → Fin d → ℝ) :
    projML w μ k (evalML w k c) = c := by
  ext I a
  unfold projML
  rw [integral_coord (integrable_smul_of_memLp (memLp_mon hw hind hlp I)
    (evalML_adaptedL2 hw hind hlp k c).2) a]
  unfold evalML
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
  rw [integral_finset_sum]
  · simp_rw [← mul_assoc, integral_mul_const, integral_mon_mul_mon hw hind hmean hvar]
    simp
  · intro J _
    have hIJ : Integrable (fun ω => mon w I ω * mon w J ω) μ :=
      (memLp_mon hw hind hlp I).integrable_mul (memLp_mon hw hind hlp J)
    have hIJc : Integrable (fun ω => (mon w I ω * mon w J ω) * c J a) μ :=
      hIJ.mul_const (c J a)
    simpa [mul_assoc] using hIJc

lemma projML_congr_ae [MeasurableSpace Ω] {μ : Measure Ω}
    {d : ℕ} {w : ℕ → Ω → ℝ} {k : ℕ} {f g : Ω → Fin d → ℝ}
    (hfg : f =ᵐ[μ] g) : projML w μ k f = projML w μ k g := by
  ext I a
  unfold projML
  have h : (fun ω => mon w I ω • f ω) =ᵐ[μ] fun ω => mon w I ω • g ω := by
    filter_upwards [hfg] with ω hω
    rw [hω]
  rw [integral_congr_ae h]

lemma projML_add [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : ℕ} {w : ℕ → Ω → ℝ}
    (hw : ∀ k, Measurable (w k)) (hind : iIndepFun w μ) (hlp : ∀ k, MemLp (w k) 2 μ)
    {k : ℕ} {f g : Ω → Fin d → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (I : Finset (Fin k)) :
    projML w μ k (fun ω => f ω + g ω) I = projML w μ k f I + projML w μ k g I := by
  unfold projML
  simp_rw [smul_add]
  exact integral_add (integrable_smul_of_memLp (memLp_mon hw hind hlp I) hf)
    (integrable_smul_of_memLp (memLp_mon hw hind hlp I) hg)

lemma projML_linearMap [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d₁ d₂ : ℕ} {w : ℕ → Ω → ℝ}
    (hw : ∀ k, Measurable (w k)) (hind : iIndepFun w μ) (hlp : ∀ k, MemLp (w k) 2 μ)
    (L : (Fin d₁ → ℝ) →ₗ[ℝ] (Fin d₂ → ℝ)) {k : ℕ} {f : Ω → Fin d₁ → ℝ}
    (hf : MemLp f 2 μ) (I : Finset (Fin k)) :
    projML w μ k (fun ω => L (f ω)) I = L (projML w μ k f I) := by
  unfold projML
  have h : (fun ω => mon w I ω • L (f ω)) = fun ω => L.toContinuousLinearMap (mon w I ω • f ω) := by
    ext ω; simp
  rw [h]
  exact L.toContinuousLinearMap.integral_comp_comm
    (integrable_smul_of_memLp (memLp_mon hw hind hlp I) hf)

lemma projML_step_left [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : ℕ} {w : ℕ → Ω → ℝ}
    (hw : ∀ k, Measurable (w k)) (hind : iIndepFun w μ) (hlp : ∀ k, MemLp (w k) 2 μ)
    (hmean : ∀ k, ∫ ω, w k ω ∂μ = 0)
    {k : ℕ} {a b : Ω → Fin d → ℝ}
    (ha_l : MemLp a 2 μ)
    (hb_m : StronglyMeasurable[filtration w k] b) (hb_l : MemLp b 2 μ)
    (J : Finset (Fin k)) :
    projML w μ (k + 1) (fun ω => a ω + w k ω • b ω) (liftFinset J) = projML w μ k a J := by
  ext c
  unfold projML
  have hint_a : Integrable (fun ω => mon w J ω • a ω) μ :=
    integrable_smul_of_memLp (memLp_mon hw hind hlp J) ha_l
  have hwb_l : MemLp (fun ω => w k ω • b ω) 2 μ :=
    memLp_smul_of_indepFun hb_l (hlp k) (indepFun_of_stronglyMeasurable_filtration hw hind hb_m)
  have hint_wb : Integrable (fun ω => mon w J ω • (w k ω • b ω)) μ :=
    integrable_smul_of_memLp (memLp_mon hw hind hlp J) hwb_l
  have h1 : (fun ω => mon w (liftFinset J) ω • (a ω + w k ω • b ω)) =
      fun ω => mon w J ω • a ω + mon w J ω • (w k ω • b ω) := by
    ext ω; rw [mon_liftFinset, smul_add]
  rw [h1, integral_add hint_a hint_wb, Pi.add_apply]
  have h0 : (∫ ω, mon w J ω • (w k ω • b ω) ∂μ) c = 0 := by
    rw [integral_coord hint_wb c]
    have hmul : (fun ω => (mon w J ω • (w k ω • b ω)) c) =
        fun ω => (mon w J ω * b ω c) * w k ω := by
      ext ω; simp [smul_eq_mul]; ring
    rw [hmul]
    have hbm_c : StronglyMeasurable[filtration w k] (fun ω => mon w J ω * b ω c) :=
      (stronglyMeasurable_mon w J).mul
        ((ContinuousLinearMap.proj (R := ℝ) c).continuous.comp_stronglyMeasurable hb_m)
    have hind_c : IndepFun (fun ω => mon w J ω * b ω c) (w k) μ :=
      indepFun_of_stronglyMeasurable_filtration hw hind hbm_c
    have hbl_c : MemLp (fun ω => b ω c) 2 μ := memLp_coord hb_l c
    rw [hind_c.integral_fun_mul_eq_mul_integral
      ((memLp_mon hw hind hlp J).integrable_mul hbl_c).aestronglyMeasurable
      ((hlp k).integrable one_le_two).aestronglyMeasurable, hmean k, mul_zero]
  rw [h0, add_zero]

lemma projML_step_right [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : ℕ} {w : ℕ → Ω → ℝ}
    (hw : ∀ k, Measurable (w k)) (hind : iIndepFun w μ) (hlp : ∀ k, MemLp (w k) 2 μ)
    (hmean : ∀ k, ∫ ω, w k ω ∂μ = 0) (hvar : ∀ k, ∫ ω, (w k ω) ^ 2 ∂μ = 1)
    {k : ℕ} {a b : Ω → Fin d → ℝ}
    (ha_m : StronglyMeasurable[filtration w k] a) (ha_l : MemLp a 2 μ)
    (hb_m : StronglyMeasurable[filtration w k] b) (hb_l : MemLp b 2 μ)
    (J : Finset (Fin k)) :
    projML w μ (k + 1) (fun ω => a ω + w k ω • b ω)
      (insert (Fin.last k) (liftFinset J)) = projML w μ k b J := by
  ext c
  unfold projML
  have h1 : (fun ω => mon w (insert (Fin.last k) (liftFinset J)) ω • (a ω + w k ω • b ω)) =
      fun ω => (w k ω * mon w J ω) • a ω + (w k ω * mon w J ω) • (w k ω • b ω) := by
    ext ω; rw [mon_insert_last, smul_add]
  have hmon_lp : MemLp (fun ω => w k ω * mon w J ω) 2 μ := by
    have heq : (fun ω => w k ω * mon w J ω) = mon w (insert (Fin.last k) (liftFinset J)) := by
      ext ω; rw [mon_insert_last]
    rw [heq]
    exact memLp_mon hw hind hlp (insert (Fin.last k) (liftFinset J))
  have hwb_l : MemLp (fun ω => w k ω • b ω) 2 μ :=
    memLp_smul_of_indepFun hb_l (hlp k) (indepFun_of_stronglyMeasurable_filtration hw hind hb_m)
  have hint_a : Integrable (fun ω => (w k ω * mon w J ω) • a ω) μ :=
    integrable_smul_of_memLp hmon_lp ha_l
  have hint_b : Integrable (fun ω => (w k ω * mon w J ω) • (w k ω • b ω)) μ :=
    integrable_smul_of_memLp hmon_lp hwb_l
  rw [h1, integral_add hint_a hint_b, Pi.add_apply, integral_coord hint_a c, integral_coord hint_b c,
    integral_coord (integrable_smul_of_memLp (memLp_mon hw hind hlp J) hb_l) c]
  have h0 : ∫ ω, ((w k ω * mon w J ω) • a ω) c ∂μ = 0 := by
    have hmul : (fun ω => ((w k ω * mon w J ω) • a ω) c) =
        fun ω => (mon w J ω * a ω c) * w k ω := by
      ext ω; simp [smul_eq_mul]; ring
    rw [hmul]
    have ham_c : StronglyMeasurable[filtration w k] (fun ω => mon w J ω * a ω c) :=
      (stronglyMeasurable_mon w J).mul
        ((ContinuousLinearMap.proj (R := ℝ) c).continuous.comp_stronglyMeasurable ha_m)
    have hind_c : IndepFun (fun ω => mon w J ω * a ω c) (w k) μ :=
      indepFun_of_stronglyMeasurable_filtration hw hind ham_c
    have hal_c : MemLp (fun ω => a ω c) 2 μ := memLp_coord ha_l c
    rw [hind_c.integral_fun_mul_eq_mul_integral
      ((memLp_mon hw hind hlp J).integrable_mul hal_c).aestronglyMeasurable
      ((hlp k).integrable one_le_two).aestronglyMeasurable, hmean k, mul_zero]
  have h2 : ∫ ω, ((w k ω * mon w J ω) • (w k ω • b ω)) c ∂μ =
      ∫ ω, (mon w J ω • b ω) c ∂μ := by
    have hmul : (fun ω => ((w k ω * mon w J ω) • (w k ω • b ω)) c) =
        fun ω => (mon w J ω * b ω c) * (w k ω) ^ 2 := by
      ext ω; simp [smul_eq_mul]; ring
    rw [hmul]
    have hbm_c : StronglyMeasurable[filtration w k] (fun ω => mon w J ω * b ω c) :=
      (stronglyMeasurable_mon w J).mul
        ((ContinuousLinearMap.proj (R := ℝ) c).continuous.comp_stronglyMeasurable hb_m)
    have hind_c : IndepFun (fun ω => mon w J ω * b ω c) (fun ω => (w k ω) ^ 2) μ :=
      (indepFun_of_stronglyMeasurable_filtration hw hind hbm_c).comp
        measurable_id (measurable_id.pow_const 2)
    have hbl_c : MemLp (fun ω => b ω c) 2 μ := memLp_coord hb_l c
    rw [hind_c.integral_fun_mul_eq_mul_integral
      ((memLp_mon hw hind hlp J).integrable_mul hbl_c).aestronglyMeasurable
      (hlp k).integrable_sq.aestronglyMeasurable, hvar k, mul_one]
    rfl
  rw [h0, zero_add, h2]

lemma evalML_step {d : ℕ} (w : ℕ → Ω → ℝ) {k : ℕ}
    (a b : Finset (Fin k) → Fin d → ℝ) :
    evalML w (k + 1) (fun I =>
      if Fin.last k ∈ I then
        b (unliftFinset (I.erase (Fin.last k)))
      else
        a (unliftFinset I)) =
    fun ω => evalML w k a ω + w k ω • evalML w k b ω := by
  ext ω c
  unfold evalML
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun I : Finset (Fin (k + 1)) => Fin.last k ∈ I)]
  have hL : ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin (k + 1)) => Fin.last k ∉ I),
      mon w I ω • (if Fin.last k ∈ I then
        b (unliftFinset (I.erase (Fin.last k)))
      else
        a (unliftFinset I)) =
      ∑ J : Finset (Fin k), mon w J ω • a J := by
    refine Finset.sum_nbij' unliftFinset liftFinset ?_ ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro J _
      simp [last_not_mem_liftFinset]
    · intro I hI
      exact liftFinset_unliftFinset (Finset.mem_filter.1 hI).2
    · intro J _; exact unliftFinset_liftFinset J
    · intro I hI
      have hnot := (Finset.mem_filter.1 hI).2
      rw [if_neg hnot, ← mon_liftFinset w (unliftFinset I), liftFinset_unliftFinset hnot]
  have hR : ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin (k + 1)) => Fin.last k ∈ I),
      mon w I ω • (if Fin.last k ∈ I then
        b (unliftFinset (I.erase (Fin.last k)))
      else
        a (unliftFinset I)) =
      w k ω • ∑ J : Finset (Fin k), mon w J ω • b J := by
    rw [Finset.smul_sum]
    refine Finset.sum_nbij' (fun I => unliftFinset (I.erase (Fin.last k)))
      (fun J => insert (Fin.last k) (liftFinset J)) ?_ ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro J _; simp
    · intro I hI
      exact insert_last_liftFinset_unliftFinset (Finset.mem_filter.1 hI).2
    · intro J _; exact unliftFinset_erase_insert_last J
    · intro I hI
      have hmem := (Finset.mem_filter.1 hI).2
      rw [if_pos hmem, ← smul_assoc, smul_eq_mul, ← mon_insert_last w,
        insert_last_liftFinset_unliftFinset hmem]
  rw [hR, hL, add_comm]

noncomputable def treeStep {n m : ℕ}
    (A A' : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (B B' : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    {k : ℕ} (x : Finset (Fin k) → Fin n → ℝ) (u : Finset (Fin k) → Fin m → ℝ) :
    Finset (Fin (k + 1)) → Fin n → ℝ :=
  fun I =>
    if Fin.last k ∈ I then
      let J := unliftFinset (I.erase (Fin.last k))
      A' (x J) + B' (u J)
    else
      let J := unliftFinset I
      A (x J) + B (u J)

noncomputable def treeTraj {n m : ℕ}
    (A A' : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (B B' : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (x₀ : Fin n → ℝ) (u : (k : ℕ) → Finset (Fin k) → Fin m → ℝ) :
    (k : ℕ) → Finset (Fin k) → Fin n → ℝ
  | 0 => fun _ => x₀
  | k + 1 => treeStep A A' B B' (treeTraj A A' B B' x₀ u k) (u k)

def TreeSteers {n m : ℕ}
    (A A' : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (B B' : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (N : ℕ) (x₀ : Fin n → ℝ) (c : Finset (Fin N) → Fin n → ℝ) : Prop :=
  ∃ u : (k : ℕ) → Finset (Fin k) → Fin m → ℝ, treeTraj A A' B B' x₀ u N = c

lemma evalML_treeTraj {n m : ℕ}
    (A A' : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (B B' : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (w : ℕ → Ω → ℝ) (x₀ : Fin n → ℝ) (u : (k : ℕ) → Finset (Fin k) → Fin m → ℝ) :
    ∀ k, evalML w k (treeTraj A A' B B' x₀ u k) =
      traj A A' B B' w x₀ (fun k => evalML w k (u k)) k
  | 0 => by
      ext ω i
      have hdef : (default : Finset (Fin 0)) = ∅ := rfl
      simp [evalML, treeTraj, traj, mon, hdef]
  | k + 1 => by
      have ih := evalML_treeTraj A A' B B' w x₀ u k
      let a : Finset (Fin k) → Fin n → ℝ := fun J => A (treeTraj A A' B B' x₀ u k J) + B (u k J)
      let b : Finset (Fin k) → Fin n → ℝ := fun J => A' (treeTraj A A' B B' x₀ u k J) + B' (u k J)
      have hstep : treeTraj A A' B B' x₀ u (k + 1) =
          fun I => if Fin.last k ∈ I then
            b (unliftFinset (I.erase (Fin.last k)))
          else
            a (unliftFinset I) := rfl
      rw [hstep, evalML_step w a b]
      ext ω i
      change (evalML w k a ω + w k ω • evalML w k b ω) i =
        step A A' B B' (traj A A' B B' w x₀ (fun k => evalML w k (u k)) k ω)
          (evalML w k (u k) ω) (w k ω) i
      rw [← ih]
      simp only [a, b, step, evalML, map_sum, map_smul, Finset.sum_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_add,
        Finset.sum_add_distrib]

lemma projML_traj_eq_treeTraj [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n m : ℕ}
    (A A' : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (B B' : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    {w : ℕ → Ω → ℝ}
    (hw : ∀ k, Measurable (w k)) (hind : iIndepFun w μ) (hlp : ∀ k, MemLp (w k) 2 μ)
    (hmean : ∀ k, ∫ ω, w k ω ∂μ = 0) (hvar : ∀ k, ∫ ω, (w k ω) ^ 2 ∂μ = 1)
    {N : ℕ} (x₀ : Fin n → ℝ) {u : ℕ → Ω → Fin m → ℝ} (hu : AdaptedL2 w μ N u) :
    ∀ k ≤ N,
      projML w μ k (traj A A' B B' w x₀ u k) =
        treeTraj A A' B B' x₀ (fun j => projML w μ j (u j)) k := by
  intro k
  induction k with
  | zero =>
      intro _
      ext I c
      rw [Subsingleton.elim I ∅]
      simp [projML, treeTraj, traj, mon, Measure.real]
  | succ k ih =>
      intro hk
      have ihk := ih (Nat.le_of_succ_le hk)
      obtain ⟨hx_m, hx_l⟩ := traj_adaptedL2 A A' B B' w hw hind hlp hu k (Nat.le_of_succ_le hk)
      obtain ⟨hu_m, hu_l⟩ := hu k hk
      have ha_m : StronglyMeasurable[filtration w k]
          (fun ω => A (traj A A' B B' w x₀ u k ω) + B (u k ω)) :=
        (stronglyMeasurable_linearMap A hx_m).add (stronglyMeasurable_linearMap B hu_m)
      have hb_m : StronglyMeasurable[filtration w k]
          (fun ω => A' (traj A A' B B' w x₀ u k ω) + B' (u k ω)) :=
        (stronglyMeasurable_linearMap A' hx_m).add (stronglyMeasurable_linearMap B' hu_m)
      have ha_l : MemLp (fun ω => A (traj A A' B B' w x₀ u k ω) + B (u k ω)) 2 μ :=
        (memLp_linearMap A hx_l).add (memLp_linearMap B hu_l)
      have hb_l : MemLp (fun ω => A' (traj A A' B B' w x₀ u k ω) + B' (u k ω)) 2 μ :=
        (memLp_linearMap A' hx_l).add (memLp_linearMap B' hu_l)
      funext I
      simp only [treeTraj, treeStep]
      by_cases hlast : Fin.last k ∈ I
      · rw [if_pos hlast]
        let J := unliftFinset (I.erase (Fin.last k))
        have hI : I = insert (Fin.last k) (liftFinset J) :=
          (insert_last_liftFinset_unliftFinset hlast).symm
        conv_lhs => rw [hI]
        change projML w μ (k + 1)
          (fun ω => (A (traj A A' B B' w x₀ u k ω) + B (u k ω)) +
            w k ω • (A' (traj A A' B B' w x₀ u k ω) + B' (u k ω)))
          (insert (Fin.last k) (liftFinset J)) = _
        rw [projML_step_right hw hind hlp hmean hvar ha_m ha_l hb_m hb_l J,
          projML_add hw hind hlp (memLp_linearMap A' hx_l) (memLp_linearMap B' hu_l) J,
          projML_linearMap hw hind hlp A' hx_l J,
          projML_linearMap hw hind hlp B' hu_l J, ihk]
      · rw [if_neg hlast]
        let J := unliftFinset I
        have hI : I = liftFinset J := (liftFinset_unliftFinset hlast).symm
        conv_lhs => rw [hI]
        change projML w μ (k + 1)
          (fun ω => (A (traj A A' B B' w x₀ u k ω) + B (u k ω)) +
            w k ω • (A' (traj A A' B B' w x₀ u k ω) + B' (u k ω)))
          (liftFinset J) = _
        rw [projML_step_left hw hind hlp hmean ha_l hb_m hb_l J,
          projML_add hw hind hlp (memLp_linearMap A hx_l) (memLp_linearMap B hu_l) J,
          projML_linearMap hw hind hlp A hx_l J,
          projML_linearMap hw hind hlp B hu_l J, ihk]

lemma steers_evalML_iff_treeSteers [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n m : ℕ}
    (A A' : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (B B' : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    {w : ℕ → Ω → ℝ}
    (hw : ∀ k, Measurable (w k)) (hind : iIndepFun w μ) (hlp : ∀ k, MemLp (w k) 2 μ)
    (hmean : ∀ k, ∫ ω, w k ω ∂μ = 0) (hvar : ∀ k, ∫ ω, (w k ω) ^ 2 ∂μ = 1)
    (N : ℕ) (x₀ : Fin n → ℝ) (c : Finset (Fin N) → Fin n → ℝ) :
    Steers A A' B B' w μ N x₀ (evalML w N c) ↔ TreeSteers A A' B B' N x₀ c := by
  constructor
  · rintro ⟨u, hu, hae⟩
    refine ⟨fun j => projML w μ j (u j), ?_⟩
    rw [← projML_traj_eq_treeTraj A A' B B' hw hind hlp hmean hvar x₀ hu N le_rfl,
      projML_congr_ae hae, projML_evalML hw hind hlp hmean hvar N c]
  · rintro ⟨u, hu⟩
    refine ⟨fun k => evalML w k (u k), fun k _ => evalML_adaptedL2 hw hind hlp k (u k), ?_⟩
    refine Eventually.of_forall fun ω => ?_
    rw [← evalML_treeTraj A A' B B' w x₀ u N, hu]

def splitL {d k : ℕ} (c : Finset (Fin (k + 1)) → Fin d → ℝ) : Finset (Fin k) → Fin d → ℝ :=
  fun J => c (shiftFinset J)

def splitR {d k : ℕ} (c : Finset (Fin (k + 1)) → Fin d → ℝ) : Finset (Fin k) → Fin d → ℝ :=
  fun J => c (insert 0 (shiftFinset J))

noncomputable def mergeLR {d k : ℕ} (cL cR : Finset (Fin k) → Fin d → ℝ) :
    Finset (Fin (k + 1)) → Fin d → ℝ :=
  fun I =>
    if (0 : Fin (k + 1)) ∈ I then
      cR (unshiftFinset (I.erase 0))
    else
      cL (unshiftFinset I)

lemma mergeLR_split {d k : ℕ} (c : Finset (Fin (k + 1)) → Fin d → ℝ) :
    mergeLR (splitL c) (splitR c) = c := by
  funext I
  unfold mergeLR splitL splitR
  by_cases h0 : (0 : Fin (k + 1)) ∈ I
  · rw [if_pos h0, insert_zero_shiftFinset_unshiftFinset h0]
  · rw [if_neg h0, shiftFinset_unshiftFinset h0]

lemma splitL_mergeLR {d k : ℕ} (cL cR : Finset (Fin k) → Fin d → ℝ) :
    splitL (mergeLR cL cR) = cL := by
  funext J
  unfold splitL mergeLR
  rw [if_neg (zero_not_mem_shiftFinset J), unshiftFinset_shiftFinset]

lemma splitR_mergeLR {d k : ℕ} (cL cR : Finset (Fin k) → Fin d → ℝ) :
    splitR (mergeLR cL cR) = cR := by
  funext J
  unfold splitR mergeLR
  rw [if_pos (Finset.mem_insert_self 0 _), unshiftFinset_erase_insert_zero]

lemma treeTraj_shift {n m : ℕ}
    (A A' : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (B B' : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (x₀ : Fin n → ℝ) (u : (k : ℕ) → Finset (Fin k) → Fin m → ℝ) :
    ∀ k,
      splitL (treeTraj A A' B B' x₀ u (k + 1)) =
        treeTraj A A' B B' (A x₀ + B (u 0 ∅)) (fun j => splitL (u (j + 1))) k ∧
      splitR (treeTraj A A' B B' x₀ u (k + 1)) =
        treeTraj A A' B B' (A' x₀ + B' (u 0 ∅)) (fun j => splitR (u (j + 1))) k
  | 0 => by
      constructor
      · funext J
        rw [Subsingleton.elim J ∅]
        have hnot : Fin.last 0 ∉ shiftFinset (∅ : Finset (Fin 0)) := by
          simp [shiftFinset]
        dsimp only [splitL, treeTraj, treeStep]
        rw [if_neg hnot]
        rw [Subsingleton.elim (unliftFinset (shiftFinset (∅ : Finset (Fin 0)))) ∅]
      · funext J
        rw [Subsingleton.elim J ∅]
        have hmem : Fin.last 0 ∈ insert (0 : Fin 1) (shiftFinset (∅ : Finset (Fin 0))) := by
          simp
        dsimp only [splitR, treeTraj, treeStep]
        rw [if_pos hmem]
        rw [Subsingleton.elim (unliftFinset ((insert (0 : Fin 1) (shiftFinset (∅ : Finset (Fin 0)))).erase (Fin.last 0))) ∅]
  | k + 1 => by
      obtain ⟨ihL, ihR⟩ := treeTraj_shift A A' B B' x₀ u k
      constructor
      · funext I
        change treeStep A A' B B' (treeTraj A A' B B' x₀ u (k + 1)) (u (k + 1)) (shiftFinset I) =
          treeStep A A' B B' (treeTraj A A' B B' (A x₀ + B (u 0 ∅)) (fun j => splitL (u (j + 1))) k)
            (splitL (u (k + 1))) I
        unfold treeStep
        by_cases hlast : Fin.last k ∈ I
        · rw [if_pos ((last_mem_shiftFinset_iff I).2 hlast), if_pos hlast,
            unlift_erase_last_shift]
          change A' (splitL (treeTraj A A' B B' x₀ u (k + 1)) _) +
            B' (splitL (u (k + 1)) _) = _
          rw [ihL]
        · rw [if_neg (mt (last_mem_shiftFinset_iff I).1 hlast), if_neg hlast,
            unlift_shift]
          change A (splitL (treeTraj A A' B B' x₀ u (k + 1)) _) +
            B (splitL (u (k + 1)) _) = _
          rw [ihL]
      · funext I
        change treeStep A A' B B' (treeTraj A A' B B' x₀ u (k + 1)) (u (k + 1))
            (insert 0 (shiftFinset I)) =
          treeStep A A' B B' (treeTraj A A' B B' (A' x₀ + B' (u 0 ∅)) (fun j => splitR (u (j + 1))) k)
            (splitR (u (k + 1))) I
        unfold treeStep
        by_cases hlast : Fin.last k ∈ I
        · rw [if_pos ((last_mem_insert_zero_shiftFinset_iff I).2 hlast),
            if_pos hlast, unlift_erase_last_insert_zero_shift]
          change A' (splitR (treeTraj A A' B B' x₀ u (k + 1)) _) +
            B' (splitR (u (k + 1)) _) = _
          rw [ihR]
        · rw [if_neg (mt (last_mem_insert_zero_shiftFinset_iff I).1 hlast),
            if_neg hlast, unlift_insert_zero_shift]
          change A (splitR (treeTraj A A' B B' x₀ u (k + 1)) _) +
            B (splitR (u (k + 1)) _) = _
          rw [ihR]

lemma treeSteers_succ_iff {n m : ℕ}
    (A A' : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (B B' : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (k : ℕ) (x₀ : Fin n → ℝ) (c : Finset (Fin (k + 1)) → Fin n → ℝ) :
    TreeSteers A A' B B' (k + 1) x₀ c ↔
      ∃ v : Fin m → ℝ,
        TreeSteers A A' B B' k (A x₀ + B v) (splitL c) ∧
        TreeSteers A A' B B' k (A' x₀ + B' v) (splitR c) := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨hL, hR⟩ := treeTraj_shift A A' B B' x₀ u k
    refine ⟨u 0 ∅, ⟨fun j => splitL (u (j + 1)), ?_⟩, ⟨fun j => splitR (u (j + 1)), ?_⟩⟩
    · rw [← hL, hu]
    · rw [← hR, hu]
  · rintro ⟨v, ⟨uL, huL⟩, ⟨uR, huR⟩⟩
    let u : (j : ℕ) → Finset (Fin j) → Fin m → ℝ := fun j =>
      match j with
      | 0 => fun _ => v
      | j + 1 => mergeLR (uL j) (uR j)
    refine ⟨u, ?_⟩
    obtain ⟨hL, hR⟩ := treeTraj_shift A A' B B' x₀ u k
    have hL' : splitL (treeTraj A A' B B' x₀ u (k + 1)) = splitL c := by
      rw [hL]
      have : (fun j => splitL (u (j + 1))) = uL := by funext j; exact splitL_mergeLR _ _
      rw [this, huL]
    have hR' : splitR (treeTraj A A' B B' x₀ u (k + 1)) = splitR c := by
      rw [hR]
      have : (fun j => splitR (u (j + 1))) = uR := by funext j; exact splitR_mergeLR _ _
      rw [this, huR]
    rw [← mergeLR_split (treeTraj A A' B B' x₀ u (k + 1)), hL', hR', mergeLR_split]

lemma treeTraj_add {n m : ℕ}
    (A A' : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (B B' : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (x₁ x₂ : Fin n → ℝ) (u₁ u₂ : (k : ℕ) → Finset (Fin k) → Fin m → ℝ) :
    ∀ k, treeTraj A A' B B' (x₁ + x₂) (fun j I => u₁ j I + u₂ j I) k =
      treeTraj A A' B B' x₁ u₁ k + treeTraj A A' B B' x₂ u₂ k
  | 0 => by funext I; rfl
  | k + 1 => by
      have ih := treeTraj_add A A' B B' x₁ x₂ u₁ u₂ k
      funext I
      simp only [treeTraj, treeStep, ih, Pi.add_apply]
      split_ifs <;> simp only [map_add] <;> abel

lemma treeTraj_sub {n m : ℕ}
    (A A' : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (B B' : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (x₁ x₂ : Fin n → ℝ) (u₁ u₂ : (k : ℕ) → Finset (Fin k) → Fin m → ℝ) :
    ∀ k, treeTraj A A' B B' (x₁ - x₂) (fun j I => u₁ j I - u₂ j I) k =
      treeTraj A A' B B' x₁ u₁ k - treeTraj A A' B B' x₂ u₂ k
  | 0 => by funext I; rfl
  | k + 1 => by
      have ih := treeTraj_sub A A' B B' x₁ x₂ u₁ u₂ k
      funext I
      simp only [treeTraj, treeStep, ih, Pi.sub_apply]
      split_ifs <;> simp only [map_sub] <;> abel

lemma treeSteers_zero_iff {n m : ℕ}
    (A A' : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (B B' : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)) :
    ∀ (N : ℕ) (x₀ : Fin n → ℝ), TreeSteers A A' B B' N x₀ 0 ↔ x₀ ∈ Null A A' B B' N
  | 0, x₀ => by
      simp [TreeSteers, treeTraj, Null, funext_iff]
  | k + 1, x₀ => by
      rw [treeSteers_succ_iff, mem_Null_succ]
      have hL : splitL (0 : Finset (Fin (k + 1)) → Fin n → ℝ) = 0 := rfl
      have hR : splitR (0 : Finset (Fin (k + 1)) → Fin n → ℝ) = 0 := rfl
      simp only [hL, hR, treeSteers_zero_iff A A' B B' k]

lemma exists_initial_treeSteers {n m : ℕ}
    (A A' : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (B B' : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (hsurj : LinearMap.range ((A.coprod B).prod (A'.coprod B')) = ⊤) :
    ∀ (k : ℕ) (c : Finset (Fin k) → Fin n → ℝ), ∃ x₀, TreeSteers A A' B B' k x₀ c
  | 0, c => ⟨c ∅, fun _ _ => 0, by funext I; rw [Subsingleton.elim I ∅]; rfl⟩
  | k + 1, c => by
      obtain ⟨yL, hyL⟩ := exists_initial_treeSteers A A' B B' hsurj k (splitL c)
      obtain ⟨yR, hyR⟩ := exists_initial_treeSteers A A' B B' hsurj k (splitR c)
      have hmem : (yL, yR) ∈ LinearMap.range ((A.coprod B).prod (A'.coprod B')) := by
        rw [hsurj]; trivial
      rcases hmem with ⟨⟨x₀, v⟩, hxv⟩
      have h1 : A x₀ + B v = yL := congrArg Prod.fst hxv
      have h2 : A' x₀ + B' v = yR := congrArg Prod.snd hxv
      exact ⟨x₀, (treeSteers_succ_iff A A' B B' k x₀ c).2 ⟨v, h1 ▸ hyL, h2 ▸ hyR⟩⟩

lemma treeSteers_all_iff {n m : ℕ}
    (A A' : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (B B' : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (N : ℕ) :
    (∀ x₀ c, TreeSteers A A' B B' (N + 1) x₀ c) ↔
      LinearMap.range (B.prod B') ⊔ (Null A A' B B' N).prod (Null A A' B B' N) = ⊤ ∧
      (N = 0 ∨ LinearMap.range ((A.coprod B).prod (A'.coprod B')) = ⊤) := by
  constructor
  · intro hall
    constructor
    · rw [Submodule.eq_top_iff']
      rintro ⟨yL, yR⟩
      let cL := treeTraj A A' B B' yL (fun _ _ => 0) N
      let cR := treeTraj A A' B B' yR (fun _ _ => 0) N
      obtain ⟨v, ⟨uL, huL⟩, ⟨uR, huR⟩⟩ :=
        (treeSteers_succ_iff A A' B B' N 0 (mergeLR cL cR)).1 (hall 0 (mergeLR cL cR))
      rw [splitL_mergeLR, map_zero, zero_add] at huL
      rw [splitR_mergeLR, map_zero, zero_add] at huR
      have hzL : B v - yL ∈ Null A A' B B' N := by
        rw [← treeSteers_zero_iff A A' B B' N]
        refine ⟨uL, ?_⟩
        have := treeTraj_sub A A' B B' (B v) yL uL (fun _ _ => 0) N
        simpa [huL, cL] using this
      have hzR : B' v - yR ∈ Null A A' B B' N := by
        rw [← treeSteers_zero_iff A A' B B' N]
        refine ⟨uR, ?_⟩
        have := treeTraj_sub A A' B B' (B' v) yR uR (fun _ _ => 0) N
        simpa [huR, cR] using this
      have hdecomp : (yL, yR) = (B v, B' v) + (-(B v - yL), -(B' v - yR)) := by
        ext <;> simp
      rw [hdecomp]
      exact Submodule.add_mem_sup ⟨v, rfl⟩
        ⟨Submodule.neg_mem _ hzL, Submodule.neg_mem _ hzR⟩
    · cases N with
      | zero => exact Or.inl rfl
      | succ k =>
          right
          rw [Submodule.eq_top_iff']
          rintro ⟨p, q⟩
          let c : Finset (Fin (k + 2)) → Fin n → ℝ := fun I =>
            if Fin.last (k + 1) ∈ I then q else p
          obtain ⟨u, hu⟩ := hall 0 c
          have h1 : treeTraj A A' B B' 0 u (k + 2) ∅ = p := by
            rw [hu]; simp [c]
          have h2 : treeTraj A A' B B' 0 u (k + 2) {Fin.last (k + 1)} = q := by
            rw [hu]; simp [c]
          refine ⟨(treeTraj A A' B B' 0 u (k + 1) ∅, u (k + 1) ∅), ?_⟩
          have hempty : unliftFinset (∅ : Finset (Fin (k + 2))) = ∅ := by
            ext j; simp [mem_unliftFinset]
          have herase : unliftFinset (({Fin.last (k + 1)} : Finset (Fin (k + 2))).erase (Fin.last (k + 1))) = ∅ := by
            ext j; simp [mem_unliftFinset]
          ext i
          · change (A (treeTraj A A' B B' 0 u (k + 1) ∅) + B (u (k + 1) ∅)) i = p i
            have h1' : (A (treeTraj A A' B B' 0 u (k + 1) (unliftFinset (∅ : Finset (Fin (k + 2))))) +
                B (u (k + 1) (unliftFinset (∅ : Finset (Fin (k + 2)))))) i = p i := by
              simpa [treeTraj.eq_2, treeStep] using congrFun h1 i
            rwa [hempty] at h1'
          · change (A' (treeTraj A A' B B' 0 u (k + 1) ∅) + B' (u (k + 1) ∅)) i = q i
            have h2' : (A' (treeTraj A A' B B' 0 u (k + 1)
                  (unliftFinset (({Fin.last (k + 1)} : Finset (Fin (k + 2))).erase (Fin.last (k + 1))))) +
                B' (u (k + 1)
                  (unliftFinset (({Fin.last (k + 1)} : Finset (Fin (k + 2))).erase (Fin.last (k + 1)))))) i = q i := by
              simpa [treeTraj.eq_2, treeStep] using congrFun h2 i
            rwa [herase] at h2'
  · rintro ⟨hsup, hN⟩ x₀ c
    let c' := c - treeTraj A A' B B' x₀ (fun _ _ => 0) (N + 1)
    suffices h0 : TreeSteers A A' B B' (N + 1) 0 c' by
      rcases h0 with ⟨u, hu⟩
      refine ⟨u, ?_⟩
      have hadd := treeTraj_add A A' B B' x₀ 0 (fun _ _ => 0) u (N + 1)
      simp only [add_zero, zero_add] at hadd
      rw [hadd, hu]
      simp [c']
    have hex : ∀ c0 : Finset (Fin N) → Fin n → ℝ, ∃ y, TreeSteers A A' B B' N y c0 := by
      rcases hN with rfl | hsurj
      · intro c0
        exact ⟨c0 ∅, fun _ _ => 0, by funext I; rw [Subsingleton.elim I ∅]; rfl⟩
      · exact exists_initial_treeSteers A A' B B' hsurj N
    obtain ⟨yL, uL, huL⟩ := hex (splitL c')
    obtain ⟨yR, uR, huR⟩ := hex (splitR c')
    have hmem : (yL, yR) ∈ LinearMap.range (B.prod B') ⊔ (Null A A' B B' N).prod (Null A A' B B' N) := by
      rw [hsup]; trivial
    rcases Submodule.mem_sup.1 hmem with ⟨_, ⟨v, rfl⟩, ⟨zL, zR⟩, ⟨hzL, hzR⟩, hsum⟩
    have hyL : B v + zL = yL := congrArg Prod.fst hsum
    have hyR : B' v + zR = yR := congrArg Prod.snd hsum
    obtain ⟨wL, hwL⟩ := (treeSteers_zero_iff A A' B B' N zL).2 hzL
    obtain ⟨wR, hwR⟩ := (treeSteers_zero_iff A A' B B' N zR).2 hzR
    rw [treeSteers_succ_iff]
    refine ⟨v, ?_, ?_⟩
    · simp only [map_zero, zero_add]
      refine ⟨fun j I => uL j I - wL j I, ?_⟩
      have hsub := treeTraj_sub A A' B B' yL zL uL wL N
      have hBv : yL - zL = B v := by rw [← hyL]; abel
      rw [hBv, huL, hwL, sub_zero] at hsub
      exact hsub
    · simp only [map_zero, zero_add]
      refine ⟨fun j I => uR j I - wR j I, ?_⟩
      have hsub := treeTraj_sub A A' B B' yR zR uR wR N
      have hBv : yR - zR = B' v := by rw [← hyR]; abel
      rw [hBv, huR, hwR, sub_zero] at hsub
      exact hsub

lemma multilinear_fixed_iff [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n m : ℕ}
    (A A' : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (B B' : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    {w : ℕ → Ω → ℝ}
    (hw : ∀ k, Measurable (w k)) (hind : iIndepFun w μ) (hlp : ∀ k, MemLp (w k) 2 μ)
    (hmean : ∀ k, ∫ ω, w k ω ∂μ = 0) (hvar : ∀ k, ∫ ω, (w k ω) ^ 2 ∂μ = 1)
    (N : ℕ) :
    (∀ x₀ ξ, IsMultilinear w μ (N + 1) ξ → Steers A A' B B' w μ (N + 1) x₀ ξ) ↔
      LinearMap.range (B.prod B') ⊔ (Null A A' B B' N).prod (Null A A' B B' N) = ⊤ ∧
      (N = 0 ∨ LinearMap.range ((A.coprod B).prod (A'.coprod B')) = ⊤) := by
  rw [← treeSteers_all_iff A A' B B' N]
  constructor
  · intro h x₀ c
    rw [← steers_evalML_iff_treeSteers A A' B B' hw hind hlp hmean hvar (N + 1) x₀ c]
    exact h x₀ (evalML w (N + 1) c) ⟨c, Eventually.of_forall fun _ => rfl⟩
  · intro h x₀ ξ ⟨c, hc⟩
    have h1 := (steers_evalML_iff_treeSteers A A' B B' hw hind hlp hmean hvar (N + 1) x₀ c).2 (h x₀ c)
    rcases h1 with ⟨u, hu, hae⟩
    refine ⟨u, hu, ?_⟩
    filter_upwards [hae, hc] with ω hω1 hω2
    exact hω1.trans hω2.symm

lemma multilinear_var_iff [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n m : ℕ}
    (A A' : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (B B' : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    {w : ℕ → Ω → ℝ}
    (hw : ∀ k, Measurable (w k)) (hind : iIndepFun w μ) (hlp : ∀ k, MemLp (w k) 2 μ)
    (hmean : ∀ k, ∫ ω, w k ω ∂μ = 0) (hvar : ∀ k, ∫ ω, (w k ω) ^ 2 ∂μ = 1) :
    (∃ N, ∀ x₀ ξ, IsMultilinear w μ (N + 1) ξ → Steers A A' B B' w μ (N + 1) x₀ ξ) ↔
      Null A A' B B' n = ⊤ ∧ LinearMap.range ((A.coprod B).prod (A'.coprod B')) = ⊤ := by
  simp_rw [multilinear_fixed_iff A A' B B' hw hind hlp hmean hvar]
  constructor
  · rintro ⟨N, hsup, hN⟩
    have hNull : Null A A' B B' n = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro x
      have hmem : (-A x, -A' x) ∈
          LinearMap.range (B.prod B') ⊔ (Null A A' B B' N).prod (Null A A' B B' N) := by
        rw [hsup]; trivial
      rcases Submodule.mem_sup.1 hmem with ⟨_, ⟨v, rfl⟩, ⟨z1, z2⟩, ⟨hz1, hz2⟩, hsum⟩
      have hx1 : A x + B v = -z1 := by
        have h1 : B v + z1 = -A x := congrArg Prod.fst hsum
        ext i; have := congrFun h1 i; simp only [Pi.add_apply, Pi.neg_apply] at this ⊢; linarith
      have hx2 : A' x + B' v = -z2 := by
        have h2 : B' v + z2 = -A' x := congrArg Prod.snd hsum
        ext i; have := congrFun h2 i; simp only [Pi.add_apply, Pi.neg_apply] at this ⊢; linarith
      have hxN1 : x ∈ Null A A' B B' (N + 1) :=
        (mem_Null_succ A A' B B').2 ⟨v, hx1 ▸ Submodule.neg_mem _ hz1, hx2 ▸ Submodule.neg_mem _ hz2⟩
      exact Null_le_Null_n A A' B B' (N + 1) hxN1
    refine ⟨hNull, ?_⟩
    rcases hN with rfl | hsurj
    · rw [Submodule.eq_top_iff']
      rintro ⟨p, q⟩
      have hmem : (p, q) ∈ LinearMap.range (B.prod B') := by
        simpa [Null] using (by rw [hsup]; trivial : (p, q) ∈ LinearMap.range (B.prod B') ⊔
          (Null A A' B B' 0).prod (Null A A' B B' 0))
      rcases hmem with ⟨v, hv⟩
      exact ⟨(0, v), by simpa using hv⟩
    · exact hsurj
  · rintro ⟨hNull, hsurj⟩
    refine ⟨n, ?_, Or.inr hsurj⟩
    rw [hNull, Submodule.prod_top, sup_top_eq]

end MultilinearAndTree

section BinaryDichotomy

variable {Ω : Type}

lemma eq_of_stronglyMeasurable_filtration {n : ℕ} {w : ℕ → Ω → ℝ} {k : ℕ}
    {ξ : Ω → Fin n → ℝ} (hξ : StronglyMeasurable[filtration w k] ξ)
    {ω₁ ω₂ : Ω} (h : ∀ i < k, w i ω₁ = w i ω₂) :
    ξ ω₁ = ξ ω₂ := by
  let mEq : MeasurableSpace Ω :=
    { MeasurableSet' := fun s => ω₁ ∈ s ↔ ω₂ ∈ s
      measurableSet_empty := by simp
      measurableSet_compl := fun s hs => not_congr hs
      measurableSet_iUnion := fun f hf => by simp [hf] }
  have hle : filtration w k ≤ mEq := by
    refine iSup₂_le fun i hi => ?_
    rintro s ⟨t, _, rfl⟩
    change ω₁ ∈ w i ⁻¹' t ↔ ω₂ ∈ w i ⁻¹' t
    simp [h i hi]
  have hmeas : @Measurable Ω (Fin n → ℝ) mEq inferInstance ξ :=
    hξ.measurable.mono hle le_rfl
  have hpre : mEq.MeasurableSet' (ξ ⁻¹' {ξ ω₁}) := hmeas (measurableSet_singleton (ξ ω₁))
  exact (hpre.1 rfl).symm

lemma twoValued_ne [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {w : Ω → ℝ} (hmean : ∫ ω, w ω ∂μ = 0) (hvar : ∫ ω, (w ω) ^ 2 ∂μ = 1)
    {a b : ℝ} (hab : ∀ᵐ ω ∂μ, w ω = a ∨ w ω = b) : a ≠ b := by
  intro heq
  subst heq
  have hae : w =ᵐ[μ] fun _ => a := by
    filter_upwards [hab] with ω hω
    exact hω.elim id id
  have hm : a = 0 := by
    have := integral_congr_ae hae
    rw [hmean, integral_const, smul_eq_mul] at this
    simpa [Measure.real] using this.symm
  have hv : a ^ 2 = 1 := by
    have hae2 : (fun ω => (w ω) ^ 2) =ᵐ[μ] fun _ => a ^ 2 := by
      filter_upwards [hae] with ω hω; rw [hω]
    have := integral_congr_ae hae2
    rw [hvar, integral_const, smul_eq_mul] at this
    simpa [Measure.real] using this.symm
  rw [hm] at hv
  norm_num at hv

lemma isMultilinear_of_twoValued [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {w : ℕ → Ω → ℝ}
    (hmean : ∀ k, ∫ ω, w k ω ∂μ = 0) (hvar : ∀ k, ∫ ω, (w k ω) ^ 2 ∂μ = 1)
    {k : ℕ} (htwo : ∀ i < k, IsTwoValued μ (w i))
    {ξ : Ω → Fin n → ℝ} (hξ : StronglyMeasurable[filtration w k] ξ) :
    IsMultilinear w μ k ξ := by
  classical
  choose a b hab using fun i : Fin k => htwo i i.isLt
  have hne : ∀ i : Fin k, a i ≠ b i := fun i => twoValued_ne (hmean i) (hvar i) (hab i)
  let r : Fin k → Bool → ℝ := fun i e => if e then a i else b i
  let val : (Fin k → Bool) → Fin n → ℝ := fun e =>
    if h : ∃ ω : Ω, ∀ i : Fin k, w i ω = r i (e i) then ξ h.choose else 0
  let α : (Fin k → Bool) → Fin k → ℝ := fun e i =>
    -(r i (!e i)) / (r i (e i) - r i (!e i))
  let β : (Fin k → Bool) → Fin k → ℝ := fun e i =>
    1 / (r i (e i) - r i (!e i))
  let c : Finset (Fin k) → Fin n → ℝ := fun I =>
    ∑ e : Fin k → Bool,
      ((∏ i ∈ I, β e i) * (∏ i ∈ Iᶜ, α e i)) • val e
  refine ⟨c, ?_⟩
  have hae_all : ∀ᵐ ω ∂μ, ∀ i : Fin k, w i ω = a i ∨ w i ω = b i :=
    ae_all_iff.2 hab
  filter_upwards [hae_all] with ω hω
  have hlin : ∀ (e : Fin k → Bool) (i : Fin k),
      α e i + β e i * w i ω = (w i ω - r i (!e i)) / (r i (e i) - r i (!e i)) := by
    intro e i; dsimp [α, β]; ring
  have hprod_expand : ∀ e : Fin k → Bool,
      ∏ i : Fin k, (α e i + β e i * w i ω) =
        ∑ I : Finset (Fin k), (∏ i ∈ I, w i ω) * ((∏ i ∈ I, β e i) * (∏ i ∈ Iᶜ, α e i)) := by
    intro e
    have hcomm : (∏ i : Fin k, (α e i + β e i * w i ω)) =
        ∏ i : Fin k, (β e i * w i ω + α e i) :=
      Finset.prod_congr rfl fun i _ => add_comm _ _
    rw [hcomm, Finset.prod_add]
    refine Finset.sum_congr rfl fun I _ => ?_
    have hdiff : Finset.univ \ I = Iᶜ := rfl
    rw [hdiff, Finset.prod_mul_distrib]
    ring
  have hswap : ∑ I : Finset (Fin k), (∏ i ∈ I, w i ω) • c I =
      ∑ e : Fin k → Bool, (∏ i : Fin k, (α e i + β e i * w i ω)) • val e := by
    simp only [c, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hprod_expand e, Finset.sum_smul]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [smul_smul]
  rw [hswap]
  let eω : Fin k → Bool := fun i => decide (w i ω = a i)
  have heω : ∀ i : Fin k, w i ω = r i (eω i) := by
    intro i
    rcases hω i with h1 | h2
    · simp [eω, r, h1]
    · by_cases h1 : w i ω = a i
      · simp [eω, r, h1]
      · simp [eω, r, h1, h2]
  have hval : val eω = ξ ω := by
    have hex : ∃ ω' : Ω, ∀ i : Fin k, w i ω' = r i (eω i) := ⟨ω, heω⟩
    simp only [val, dif_pos hex]
    exact eq_of_stronglyMeasurable_filtration hξ fun i hi => by
      have h1 := hex.choose_spec ⟨i, hi⟩
      have h2 := heω ⟨i, hi⟩
      exact h1.trans h2.symm
  rw [Finset.sum_eq_single eω]
  · have h1 : ∏ i : Fin k, (α eω i + β eω i * w i ω) = 1 := by
      refine Finset.prod_eq_one fun i _ => ?_
      rw [hlin, heω i]
      have hden : r i (eω i) - r i (!eω i) ≠ 0 := by
        cases eω i <;> simp [r, hne i, (hne i).symm, sub_ne_zero]
      exact div_self hden
    rw [h1, one_smul, hval]
  · intro e _ hne_e
    have hdiff : ∃ i : Fin k, e i ≠ eω i := by
      by_contra hall; push_neg at hall; exact hne_e (funext hall)
    obtain ⟨i₀, hi₀⟩ := hdiff
    have h0 : ∏ i : Fin k, (α e i + β e i * w i ω) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      rw [hlin, heω i₀]
      have hnot : eω i₀ = !e i₀ := by
        cases he1 : e i₀ <;> cases he2 : eω i₀ <;> simp_all
      rw [hnot, sub_self, zero_div]
    rw [h0, zero_smul]
  · intro h; exact (h (Finset.mem_univ eω)).elim

lemma exists_atom_of_no_split (ν : Measure ℝ) [IsFiniteMeasure ν] (hν : ν ≠ 0)
    (hno : ∀ s : Set ℝ, MeasurableSet s → ν s = 0 ∨ ν sᶜ = 0) :
    ∃ c : ℝ, ν ({c}ᶜ) = 0 := by
  have huniv : ν Set.univ ≠ 0 := by
    intro h; exact hν (Measure.measure_univ_eq_zero.mp h)
  have h01 : ∀ s : Set ℝ, MeasurableSet s → ν s = 0 ∨ ν s = ν Set.univ := by
    intro s hs
    rcases hno s hs with h | h
    · exact Or.inl h
    · right
      have hadd := measure_add_measure_compl (μ := ν) hs
      rw [h, add_zero] at hadd
      exact hadd
  let S : Set ℝ := {t : ℝ | ν (Set.Iic t) = ν Set.univ}
  have hS_nonempty : S.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hzero : ∀ n : ℕ, ν (Set.Iic (n : ℝ)) = 0 := by
      intro n
      rcases h01 (Set.Iic (n : ℝ)) measurableSet_Iic with h | h
      · exact h
      · exfalso
        have : (n : ℝ) ∈ S := h
        rw [hempty] at this
        exact this
    have hu : (⋃ n : ℕ, Set.Iic (n : ℝ)) = Set.univ := by
      ext x; simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_univ, iff_true]
      exact exists_nat_ge x
    have hmeas : ν Set.univ = 0 := by
      rw [← hu]
      exact measure_iUnion_null hzero
    exact huniv hmeas
  have hS_bdd : BddBelow S := by
    by_contra hunb
    have hall : ∀ n : ℕ, ν (Set.Iic (-(n : ℝ))) = ν Set.univ := by
      intro n
      have hnotlb : ¬ (-(n : ℝ) ∈ lowerBounds S) := fun h => hunb ⟨-(n : ℝ), h⟩
      simp only [lowerBounds, Set.mem_setOf_eq, not_forall, not_le] at hnotlb
      obtain ⟨t, ht, htn⟩ := hnotlb
      rcases h01 (Set.Iic (-(n : ℝ))) measurableSet_Iic with h | h
      · exfalso
        have hle : ν (Set.Iic t) ≤ ν (Set.Iic (-(n : ℝ))) :=
          measure_mono (Set.Iic_subset_Iic.mpr htn.le)
        rw [ht, h] at hle
        exact huniv (le_antisymm hle bot_le)
      · exact h
    have hi : (⋂ n : ℕ, Set.Iic (-(n : ℝ))) = ∅ := by
      ext x; simp only [Set.mem_iInter, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_forall,
        not_le]
      obtain ⟨n, hn⟩ := exists_nat_gt (-x)
      exact ⟨n, by linarith⟩
    have hanti : Antitone (fun n : ℕ => Set.Iic (-(n : ℝ))) := fun a b hab =>
      Set.Iic_subset_Iic.mpr (neg_le_neg (Nat.cast_le.mpr hab))
    have htend : Filter.Tendsto (fun n : ℕ => ν (Set.Iic (-(n : ℝ)))) Filter.atTop
        (nhds (ν (⋂ n : ℕ, Set.Iic (-(n : ℝ))))) :=
      tendsto_measure_iInter_atTop (fun n => measurableSet_Iic.nullMeasurableSet)
        hanti ⟨0, measure_ne_top ν _⟩
    rw [hi, measure_empty] at htend
    have hconst : (fun n : ℕ => ν (Set.Iic (-(n : ℝ)))) = fun _ => ν Set.univ := funext hall
    rw [hconst] at htend
    exact huniv (tendsto_nhds_unique htend tendsto_const_nhds).symm
  let c : ℝ := sInf S
  refine ⟨c, ?_⟩
  have hIio : ν (Set.Iio c) = 0 := by
    have hu : Set.Iio c = ⋃ n : ℕ, Set.Iic (c - 1 / ((n : ℝ) + 1)) := by
      ext x
      simp only [Set.mem_Iio, Set.mem_iUnion, Set.mem_Iic]
      constructor
      · intro hx
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
        exact ⟨n, by linarith⟩
      · rintro ⟨n, hn⟩
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    rw [hu]
    refine measure_iUnion_null fun n => ?_
    rcases h01 (Set.Iic (c - 1 / ((n : ℝ) + 1))) measurableSet_Iic with h | h
    · exact h
    · exfalso
      have hle : c ≤ c - 1 / ((n : ℝ) + 1) := csInf_le hS_bdd h
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  have hIoi : ν (Set.Ioi c) = 0 := by
    have hu : Set.Ioi c = ⋃ n : ℕ, (Set.Iic (c + 1 / ((n : ℝ) + 1)))ᶜ := by
      ext x
      simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_compl_iff, Set.mem_Iic, not_le]
      constructor
      · intro hx
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
        exact ⟨n, by linarith⟩
      · rintro ⟨n, hn⟩
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    rw [hu]
    refine measure_iUnion_null fun n => ?_
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨t, ht, htc⟩ := exists_lt_of_csInf_lt hS_nonempty (by linarith : c < c + 1 / ((n : ℝ) + 1))
    have hcompl : ν (Set.Iic t)ᶜ = 0 := by
      rcases hno (Set.Iic t) measurableSet_Iic with h | h
      · exfalso; exact huniv (ht.symm.trans h)
      · exact h
    exact measure_mono_null (Set.compl_subset_compl.mpr (Set.Iic_subset_Iic.mpr htc.le)) hcompl
  have hcompl : ({c} : Set ℝ)ᶜ = Set.Iio c ∪ Set.Ioi c := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_union, Set.mem_Iio, Set.mem_Ioi]
    exact ne_iff_lt_or_gt
  rw [hcompl]
  exact measure_union_null hIio hIoi

lemma exists_three_disjoint_of_not_twoValued [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Measurable X)
    (hnot : ¬ IsTwoValued μ X) :
    ∃ S₁ S₂ S₃ : Set ℝ,
      MeasurableSet S₁ ∧ MeasurableSet S₂ ∧ MeasurableSet S₃ ∧
      Disjoint S₁ S₂ ∧ Disjoint S₁ S₃ ∧ Disjoint S₂ S₃ ∧
      μ (X ⁻¹' S₁) ≠ 0 ∧ μ (X ⁻¹' S₂) ≠ 0 ∧ μ (X ⁻¹' S₃) ≠ 0 := by
  let ν : Measure ℝ := μ.map X
  haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hX.aemeasurable
  have hν_map : ∀ s : Set ℝ, MeasurableSet s → ν s = μ (X ⁻¹' s) :=
    fun s hs => Measure.map_apply hX hs
  have hsplit1 : ∃ s : Set ℝ, MeasurableSet s ∧ ν s ≠ 0 ∧ ν sᶜ ≠ 0 := by
    by_contra hall
    push_neg at hall
    have hno : ∀ s : Set ℝ, MeasurableSet s → ν s = 0 ∨ ν sᶜ = 0 := by
      intro s hs
      by_cases h : ν s = 0
      · exact Or.inl h
      · exact Or.inr (hall s hs h)
    obtain ⟨c, hc⟩ := exists_atom_of_no_split ν (NeZero.ne ν) hno
    apply hnot
    refine ⟨c, c, ?_⟩
    rw [ae_iff]
    have hsub : {ω | ¬ (X ω = c ∨ X ω = c)} = X ⁻¹' ({c}ᶜ) := by ext ω; simp
    rw [hsub, ← hν_map ({c}ᶜ) (measurableSet_singleton c).compl, hc]
  obtain ⟨s, hs, hs1, hs2⟩ := hsplit1
  by_cases hA : ∃ t : Set ℝ, MeasurableSet t ∧ ν (t ∩ s) ≠ 0 ∧ ν (tᶜ ∩ s) ≠ 0
  · obtain ⟨t, ht, ht1, ht2⟩ := hA
    refine ⟨t ∩ s, tᶜ ∩ s, sᶜ, ht.inter hs, ht.compl.inter hs, hs.compl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact Disjoint.mono Set.inter_subset_left Set.inter_subset_left disjoint_compl_right
    · exact Disjoint.mono Set.inter_subset_right le_rfl disjoint_compl_right
    · exact Disjoint.mono Set.inter_subset_right le_rfl disjoint_compl_right
    · rwa [← hν_map _ (ht.inter hs)]
    · rwa [← hν_map _ (ht.compl.inter hs)]
    · rwa [← hν_map _ hs.compl]
  · by_cases hB : ∃ t : Set ℝ, MeasurableSet t ∧ ν (t ∩ sᶜ) ≠ 0 ∧ ν (tᶜ ∩ sᶜ) ≠ 0
    · obtain ⟨t, ht, ht1, ht2⟩ := hB
      refine ⟨s, t ∩ sᶜ, tᶜ ∩ sᶜ, hs, ht.inter hs.compl, ht.compl.inter hs.compl, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact Disjoint.mono le_rfl Set.inter_subset_right disjoint_compl_right
      · exact Disjoint.mono le_rfl Set.inter_subset_right disjoint_compl_right
      · exact Disjoint.mono Set.inter_subset_left Set.inter_subset_left disjoint_compl_right
      · rwa [← hν_map _ hs]
      · rwa [← hν_map _ (ht.inter hs.compl)]
      · rwa [← hν_map _ (ht.compl.inter hs.compl)]
    · exfalso
      push_neg at hA hB
      have hνA_ne : ν.restrict s ≠ 0 := by
        intro h; apply hs1
        have := congrArg (fun m : Measure ℝ => m Set.univ) h
        simpa [Measure.restrict_apply_univ] using this
      have hνB_ne : ν.restrict sᶜ ≠ 0 := by
        intro h; apply hs2
        have := congrArg (fun m : Measure ℝ => m Set.univ) h
        simpa [Measure.restrict_apply_univ] using this
      obtain ⟨a, ha⟩ := exists_atom_of_no_split (ν.restrict s) hνA_ne fun t ht => by
        rw [Measure.restrict_apply ht, Measure.restrict_apply ht.compl]
        by_cases h : ν (t ∩ s) = 0
        · exact Or.inl h
        · exact Or.inr (hA t ht h)
      obtain ⟨b, hb⟩ := exists_atom_of_no_split (ν.restrict sᶜ) hνB_ne fun t ht => by
        rw [Measure.restrict_apply ht, Measure.restrict_apply ht.compl]
        by_cases h : ν (t ∩ sᶜ) = 0
        · exact Or.inl h
        · exact Or.inr (hB t ht h)
      rw [Measure.restrict_apply (measurableSet_singleton a).compl] at ha
      rw [Measure.restrict_apply (measurableSet_singleton b).compl] at hb
      apply hnot
      refine ⟨a, b, ?_⟩
      rw [ae_iff]
      have hsub : {ω | ¬ (X ω = a ∨ X ω = b)} ⊆ X ⁻¹' (({a}ᶜ ∩ s) ∪ ({b}ᶜ ∩ sᶜ)) := by
        intro ω hω
        simp only [Set.mem_setOf_eq, not_or] at hω
        by_cases hmem : X ω ∈ s
        · exact Or.inl ⟨hω.1, hmem⟩
        · exact Or.inr ⟨hω.2, hmem⟩
      refine measure_mono_null hsub ?_
      rw [Set.preimage_union]
      refine measure_union_null ?_ ?_
      · rw [← hν_map _ ((measurableSet_singleton a).compl.inter hs)]; exact ha
      · rw [← hν_map _ ((measurableSet_singleton b).compl.inter hs.compl)]; exact hb

lemma exists_non_affine_indicator [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : Measurable X) (hnot : ¬ IsTwoValued μ X) :
    ∃ S : Set ℝ, MeasurableSet S ∧
      ∀ c₀ c₁ : ℝ, ¬ (∀ᵐ ω ∂μ, S.indicator (fun _ => (1 : ℝ)) (X ω) = c₀ + c₁ * X ω) := by
  obtain ⟨S₁, S₂, S₃, hS₁, hS₂, hS₃, h12, h13, h23, hm₁, hm₂, hm₃⟩ :=
    exists_three_disjoint_of_not_twoValued hX hnot
  by_contra hall
  push_neg at hall
  obtain ⟨a₁, b₁, h₁⟩ := hall S₁ hS₁
  obtain ⟨a₂, b₂, h₂⟩ := hall S₂ hS₂
  obtain ⟨a₃, b₃, h₃⟩ := hall S₃ hS₃
  let f : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun v j => if j = 0 then v 0 * a₁ + v 1 * a₂ + v 2 * a₃
        else v 0 * b₁ + v 1 * b₂ + v 2 * b₃
      map_add' := fun x y => by
        ext j; simp only [Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun r x => by
        ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
  have hker_ne : LinearMap.ker f ≠ ⊥ := by
    intro hbot
    have hinj := LinearMap.ker_eq_bot.1 hbot
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp at hle
  obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have ha0 : v 0 * a₁ + v 1 * a₂ + v 2 * a₃ = 0 := by
    have := congrFun (LinearMap.mem_ker.1 hv_ker) 0
    simpa [f] using this
  have hb0 : v 0 * b₁ + v 1 * b₂ + v 2 * b₃ = 0 := by
    have := congrFun (LinearMap.mem_ker.1 hv_ker) 1
    simpa [f] using this
  have hcomb : ∀ᵐ ω ∂μ,
      v 0 * S₁.indicator (fun _ => (1 : ℝ)) (X ω) +
      v 1 * S₂.indicator (fun _ => (1 : ℝ)) (X ω) +
      v 2 * S₃.indicator (fun _ => (1 : ℝ)) (X ω) = 0 := by
    filter_upwards [h₁, h₂, h₃] with ω hω1 hω2 hω3
    rw [hω1, hω2, hω3]
    calc v 0 * (a₁ + b₁ * X ω) + v 1 * (a₂ + b₂ * X ω) + v 2 * (a₃ + b₃ * X ω)
        = (v 0 * a₁ + v 1 * a₂ + v 2 * a₃) + (v 0 * b₁ + v 1 * b₂ + v 2 * b₃) * X ω := by ring
      _ = 0 := by rw [ha0, hb0]; ring
  have hv0 : v 0 = 0 := by
    by_contra hne
    have hsub : X ⁻¹' S₁ ⊆ {ω | ¬ (v 0 * S₁.indicator (fun _ => (1 : ℝ)) (X ω) +
        v 1 * S₂.indicator (fun _ => (1 : ℝ)) (X ω) +
        v 2 * S₃.indicator (fun _ => (1 : ℝ)) (X ω) = 0)} := by
      intro ω hω
      have hω1 : X ω ∈ S₁ := hω
      have hn2 : X ω ∉ S₂ := Set.disjoint_left.1 h12 hω1
      have hn3 : X ω ∉ S₃ := Set.disjoint_left.1 h13 hω1
      change ¬ (v 0 * S₁.indicator (fun _ => (1 : ℝ)) (X ω) +
        v 1 * S₂.indicator (fun _ => (1 : ℝ)) (X ω) +
        v 2 * S₃.indicator (fun _ => (1 : ℝ)) (X ω) = 0)
      rw [Set.indicator_of_mem hω1, Set.indicator_of_notMem hn2, Set.indicator_of_notMem hn3]
      simpa using hne
    exact hm₁ (measure_mono_null hsub (ae_iff.mp hcomb))
  have hv1 : v 1 = 0 := by
    by_contra hne
    have hsub : X ⁻¹' S₂ ⊆ {ω | ¬ (v 0 * S₁.indicator (fun _ => (1 : ℝ)) (X ω) +
        v 1 * S₂.indicator (fun _ => (1 : ℝ)) (X ω) +
        v 2 * S₃.indicator (fun _ => (1 : ℝ)) (X ω) = 0)} := by
      intro ω hω
      have hω2 : X ω ∈ S₂ := hω
      have hn1 : X ω ∉ S₁ := Set.disjoint_right.1 h12 hω2
      have hn3 : X ω ∉ S₃ := Set.disjoint_left.1 h23 hω2
      change ¬ (v 0 * S₁.indicator (fun _ => (1 : ℝ)) (X ω) +
        v 1 * S₂.indicator (fun _ => (1 : ℝ)) (X ω) +
        v 2 * S₃.indicator (fun _ => (1 : ℝ)) (X ω) = 0)
      rw [Set.indicator_of_notMem hn1, Set.indicator_of_mem hω2, Set.indicator_of_notMem hn3]
      simpa using hne
    exact hm₂ (measure_mono_null hsub (ae_iff.mp hcomb))
  have hv2 : v 2 = 0 := by
    by_contra hne
    have hsub : X ⁻¹' S₃ ⊆ {ω | ¬ (v 0 * S₁.indicator (fun _ => (1 : ℝ)) (X ω) +
        v 1 * S₂.indicator (fun _ => (1 : ℝ)) (X ω) +
        v 2 * S₃.indicator (fun _ => (1 : ℝ)) (X ω) = 0)} := by
      intro ω hω
      have hω3 : X ω ∈ S₃ := hω
      have hn1 : X ω ∉ S₁ := Set.disjoint_right.1 h13 hω3
      have hn2 : X ω ∉ S₂ := Set.disjoint_right.1 h23 hω3
      change ¬ (v 0 * S₁.indicator (fun _ => (1 : ℝ)) (X ω) +
        v 1 * S₂.indicator (fun _ => (1 : ℝ)) (X ω) +
        v 2 * S₃.indicator (fun _ => (1 : ℝ)) (X ω) = 0)
      rw [Set.indicator_of_notMem hn1, Set.indicator_of_notMem hn2, Set.indicator_of_mem hω3]
      simpa using hne
    exact hm₃ (measure_mono_null hsub (ae_iff.mp hcomb))
  apply hv_ne
  ext i
  fin_cases i <;> assumption

lemma filtration_le {w : ℕ → Ω → ℝ} [MeasurableSpace Ω]
    (hw : ∀ k, Measurable (w k)) (k : ℕ) :
    filtration w k ≤ ‹MeasurableSpace Ω› :=
  iSup₂_le fun i _ => (hw i).comap_le

lemma trajFrom_adaptedL2 [MeasurableSpace Ω] {μ : Measure Ω}
    {n m : ℕ}
    (A A' : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (B B' : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    {w : ℕ → Ω → ℝ}
    (hw : ∀ k, Measurable (w k)) (hind : iIndepFun w μ) (hlp : ∀ k, MemLp (w k) 2 μ)
    {k r : ℕ} {x : Ω → Fin n → ℝ} {u : ℕ → Ω → Fin m → ℝ}
    (hx_m : StronglyMeasurable[filtration w k] x) (hx_l : MemLp x 2 μ)
    (hu : ∀ t < r, StronglyMeasurable[filtration w (k + t)] (u t) ∧ MemLp (u t) 2 μ) :
    ∀ j ≤ r,
      StronglyMeasurable[filtration w (k + j)] (trajFrom A A' B B' w k x u j) ∧
      MemLp (trajFrom A A' B B' w k x u j) 2 μ := by
  intro j
  induction j with
  | zero =>
      intro _
      simpa [trajFrom] using And.intro hx_m hx_l
  | succ j ih =>
      intro hj
      obtain ⟨hxm, hxl⟩ := ih (Nat.le_of_succ_le hj)
      obtain ⟨hum, hul⟩ := hu j (Nat.lt_of_succ_le hj)
      have hst := step_adaptedL2 A A' B B' w hw hind hlp hxm hxl hum hul
      have hadd : k + j + 1 = k + (j + 1) := by omega
      rwa [hadd] at hst

lemma trajFrom_sub {n m : ℕ}
    (A A' : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (B B' : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (w : ℕ → Ω → ℝ) (k : ℕ)
    (x₁ x₂ : Ω → Fin n → ℝ) (u₁ u₂ : ℕ → Ω → Fin m → ℝ) :
    ∀ r ω,
      trajFrom A A' B B' w k (fun ω => x₁ ω - x₂ ω) (fun t ω => u₁ t ω - u₂ t ω) r ω =
        trajFrom A A' B B' w k x₁ u₁ r ω - trajFrom A A' B B' w k x₂ u₂ r ω
  | 0, _ => rfl
  | r + 1, ω => by
      have ih := trajFrom_sub A A' B B' w k x₁ x₂ u₁ u₂ r ω
      simp only [trajFrom, step, ih, map_sub, smul_add, smul_sub]
      abel

lemma trajFrom_zero_smul {n m : ℕ}
    (A A' : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (B B' : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (w : ℕ → Ω → ℝ) (k : ℕ) (s : Ω → ℝ) (y : Fin n → ℝ) :
    ∀ r ω,
      trajFrom A A' B B' w k (fun ω => s ω • y) (fun _ _ => 0) r ω =
        s ω • trajFrom A A' B B' w k (fun _ => y) (fun _ _ => 0) r ω
  | 0, _ => rfl
  | r + 1, ω => by
      have ih := trajFrom_zero_smul A A' B B' w k s y r ω
      simp only [trajFrom, step, ih, map_zero, add_zero, map_smul, smul_add]
      rw [smul_comm (w (k + r) ω) (s ω)]

lemma traj_add_eq_trajFrom {n m : ℕ}
    (A A' : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (B B' : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (w : ℕ → Ω → ℝ) (x₀ : Fin n → ℝ) (u : ℕ → Ω → Fin m → ℝ) (k : ℕ) :
    ∀ r ω,
      traj A A' B B' w x₀ u (k + r) ω =
        trajFrom A A' B B' w k (traj A A' B B' w x₀ u k) (fun t => u (k + t)) r ω
  | 0, _ => rfl
  | r + 1, ω => by
      have ih := traj_add_eq_trajFrom A A' B B' w x₀ u k r ω
      change step A A' B B' (traj A A' B B' w x₀ u (k + r) ω) (u (k + r) ω) (w (k + r) ω) =
        step A A' B B'
          (trajFrom A A' B B' w k (traj A A' B B' w x₀ u k) (fun t => u (k + t)) r ω)
          (u (k + r) ω) (w (k + r) ω)
      rw [ih]

lemma not_ae_eq_affine_of_non_affine_indicator [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {w : ℕ → Ω → ℝ}
    (hw : ∀ k, Measurable (w k)) (hind : iIndepFun w μ) (hlp : ∀ k, MemLp (w k) 2 μ)
    {k : ℕ} {S : Set ℝ} (hS : MeasurableSet S)
    (hS_nonaff : ∀ c₀ c₁ : ℝ,
      ¬ (∀ᵐ ω ∂μ, S.indicator (fun _ => (1 : ℝ)) (w k ω) = c₀ + c₁ * w k ω))
    {a b : Ω → ℝ}
    (ha_m : StronglyMeasurable[filtration w k] a) (ha_l : MemLp a 2 μ)
    (hb_m : StronglyMeasurable[filtration w k] b) (hb_l : MemLp b 2 μ)
    (hae : ∀ᵐ ω ∂μ, a ω + w k ω * b ω = S.indicator (fun _ => (1 : ℝ)) (w k ω)) :
    False := by
  let g : ℝ → ℝ := S.indicator (fun _ => (1 : ℝ))
  have hg_meas : Measurable g := measurable_const.indicator hS
  let c₀ : ℝ := ∫ ω, a ω ∂μ
  let c₁ : ℝ := ∫ ω, b ω ∂μ
  let h : Ω → ℝ := fun ω => g (w k ω) - c₀ - c₁ * w k ω
  have hh_ae : ∀ᵐ ω ∂μ, h ω = (a ω - c₀) + w k ω * (b ω - c₁) := by
    filter_upwards [hae] with ω hω
    change g (w k ω) - c₀ - c₁ * w k ω = (a ω - c₀) + w k ω * (b ω - c₁)
    linarith
  have hg_lp : MemLp (fun ω => g (w k ω)) 2 μ := by
    refine MemLp.of_bound (hg_meas.comp (hw k)).aestronglyMeasurable 1
      (Eventually.of_forall fun ω => ?_)
    by_cases hmem : w k ω ∈ S <;> simp [g, hmem]
  have hh_lp : MemLp h 2 μ := (hg_lp.sub (memLp_const c₀)).sub ((hlp k).const_mul c₁)
  have hh_meas : Measurable (fun t : ℝ => g t - c₀ - c₁ * t) :=
    (hg_meas.sub measurable_const).sub (measurable_const.mul measurable_id)
  have hind_a : IndepFun (fun ω => a ω - c₀) h μ :=
    (indepFun_of_stronglyMeasurable_filtration hw hind ha_m).comp
      (measurable_id.sub measurable_const) hh_meas
  have hind_b : IndepFun (fun ω => b ω - c₁) (fun ω => h ω * w k ω) μ :=
    (indepFun_of_stronglyMeasurable_filtration hw hind hb_m).comp
      (measurable_id.sub measurable_const) (hh_meas.mul measurable_id)
  have hint_a0 : Integrable (fun ω => a ω - c₀) μ :=
    (ha_l.integrable one_le_two).sub (integrable_const c₀)
  have hint_b0 : Integrable (fun ω => b ω - c₁) μ :=
    (hb_l.integrable one_le_two).sub (integrable_const c₁)
  have hint_h : Integrable h μ := hh_lp.integrable one_le_two
  have hint_hw : Integrable (fun ω => h ω * w k ω) μ := hh_lp.integrable_mul (hlp k)
  have hint_ah : Integrable (fun ω => (a ω - c₀) * h ω) μ :=
    hind_a.integrable_mul hint_a0 hint_h
  have hint_bhw : Integrable (fun ω => (b ω - c₁) * (h ω * w k ω)) μ :=
    hind_b.integrable_mul hint_b0 hint_hw
  have hsq0 : ∫ ω, (h ω) ^ 2 ∂μ = 0 := by
    have heq : (fun ω => (h ω) ^ 2) =ᵐ[μ]
        fun ω => (a ω - c₀) * h ω + (b ω - c₁) * (h ω * w k ω) := by
      filter_upwards [hh_ae] with ω hω
      calc (h ω) ^ 2 = h ω * h ω := sq (h ω)
        _ = ((a ω - c₀) + w k ω * (b ω - c₁)) * h ω := by rw [← hω]
        _ = (a ω - c₀) * h ω + (b ω - c₁) * (h ω * w k ω) := by ring
    rw [integral_congr_ae heq, integral_add hint_ah hint_bhw]
    have h1 : ∫ ω, (a ω - c₀) * h ω ∂μ = 0 := by
      rw [hind_a.integral_fun_mul_eq_mul_integral hint_a0.aestronglyMeasurable
        hint_h.aestronglyMeasurable]
      have : ∫ ω, (a ω - c₀) ∂μ = 0 := by
        rw [integral_sub (ha_l.integrable one_le_two) (integrable_const c₀),
          integral_const, smul_eq_mul]
        simp [c₀, Measure.real]
      rw [this, zero_mul]
    have h2 : ∫ ω, (b ω - c₁) * (h ω * w k ω) ∂μ = 0 := by
      rw [hind_b.integral_fun_mul_eq_mul_integral hint_b0.aestronglyMeasurable
        hint_hw.aestronglyMeasurable]
      have : ∫ ω, (b ω - c₁) ∂μ = 0 := by
        rw [integral_sub (hb_l.integrable one_le_two) (integrable_const c₁),
          integral_const, smul_eq_mul]
        simp [c₁, Measure.real]
      rw [this, zero_mul]
    rw [h1, h2, add_zero]
  have hh_zero : (fun ω => (h ω) ^ 2) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun ω => sq_nonneg _)
      hh_lp.integrable_sq).1 hsq0
  apply hS_nonaff c₀ c₁
  filter_upwards [hh_zero] with ω hω
  have h0 : h ω = 0 := sq_eq_zero_iff.mp hω
  dsimp [h] at h0
  linarith

lemma null_eq_top_of_fullL2_of_not_twoValued [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n m : ℕ}
    (A A' : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (B B' : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    {w : ℕ → Ω → ℝ}
    (hw : ∀ k, Measurable (w k)) (hind : iIndepFun w μ) (hlp : ∀ k, MemLp (w k) 2 μ)
    (hmean : ∀ k, ∫ ω, w k ω ∂μ = 0) (hvar : ∀ k, ∫ ω, (w k ω) ^ 2 ∂μ = 1)
    {N k : ℕ} (hkN : k ≤ N)
    (hfull : ∀ x₀ ξ, StronglyMeasurable[filtration w (N + 1)] ξ → MemLp ξ 2 μ →
      Steers A A' B B' w μ (N + 1) x₀ ξ)
    (hnot : ¬ IsTwoValued μ (w k)) :
    Null A A' B B' (N - k) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro y
  by_contra hy
  obtain ⟨T, hT⟩ := Submodule.exists_isCompl (Null A A' B B' (N - k))
  let P : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    T.subtype.comp (Submodule.projectionOnto T (Null A A' B B' (N - k)) hT.symm)
  have hker : ∀ x, P x = 0 ↔ x ∈ Null A A' B B' (N - k) := by
    intro x
    change (Submodule.projectionOnto T (Null A A' B B' (N - k)) hT.symm x : Fin n → ℝ) = 0 ↔
      x ∈ Null A A' B B' (N - k)
    rw [ZeroMemClass.coe_eq_zero, ← LinearMap.mem_ker, Submodule.ker_projectionOnto]
  have hPy_ne : P y ≠ 0 := fun h0 => hy ((hker y).1 h0)
  have hex_i : ∃ i : Fin n, P y i ≠ 0 := by
    by_contra hall
    push_neg at hall
    exact hPy_ne (funext hall)
  obtain ⟨i0, hi0⟩ := hex_i
  let φ : (Fin n → ℝ) →ₗ[ℝ] ℝ := (P y i0)⁻¹ • ((LinearMap.proj (R := ℝ) i0).comp P)
  have hφ_null : ∀ x ∈ Null A A' B B' (N - k), φ x = 0 := by
    intro x hx
    simp [φ, (hker x).2 hx]
  have hφ_y : φ y = 1 := by
    simp [φ, inv_mul_cancel₀ hi0]
  obtain ⟨S, hS, hS_nonaff⟩ := exists_non_affine_indicator (hw k) hnot
  let g : ℝ → ℝ := S.indicator (fun _ => (1 : ℝ))
  have hg_meas : Measurable g := measurable_const.indicator hS
  have hadd : k + 1 + (N - k) = N + 1 := by omega
  let z : Ω → Fin n → ℝ := trajFrom A A' B B' w (k + 1) (fun _ => y) (fun _ _ => 0) (N - k)
  obtain ⟨hz_m0, hz_l⟩ := trajFrom_adaptedL2 A A' B B' hw hind hlp
    (k := k + 1) (r := N - k) stronglyMeasurable_const (memLp_const y)
    (fun t _ => ⟨stronglyMeasurable_const, memLp_const 0⟩) (N - k) le_rfl
  have hz_m : StronglyMeasurable[filtration w (N + 1)] z := by
    rw [hadd] at hz_m0
    exact hz_m0
  have hgw_m : StronglyMeasurable[filtration w (k + 1)] (fun ω => g (w k ω)) :=
    (hg_meas.comp (measurable_w_filtration (Nat.lt_succ_self k))).stronglyMeasurable
  let ξ : Ω → Fin n → ℝ := fun ω => g (w k ω) • z ω
  have hξ_m : StronglyMeasurable[filtration w (N + 1)] ξ :=
    (hgw_m.mono (filtration_mono (by omega))).smul hz_m
  have hξ_l : MemLp ξ 2 μ := by
    refine MemLp.mono hz_l (hξ_m.mono (filtration_le hw (N + 1))).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    have hle1 : |g (w k ω)| ≤ 1 := by
      by_cases hmem : w k ω ∈ S <;> simp [g, hmem]
    calc |g (w k ω)| * ‖z ω‖ ≤ 1 * ‖z ω‖ := mul_le_mul_of_nonneg_right hle1 (norm_nonneg _)
      _ = ‖z ω‖ := one_mul _
  obtain ⟨u, hu, hae⟩ := hfull 0 ξ hξ_m hξ_l
  obtain ⟨hxk_m, hxk_l⟩ := traj_adaptedL2 A A' B B' w hw hind hlp hu k (by omega)
  obtain ⟨hxk1_m, hxk1_l⟩ := traj_adaptedL2 A A' B B' w hw hind hlp hu (k + 1) (by omega)
  obtain ⟨huk_m, huk_l⟩ := hu k (by omega)
  let xk1 : Ω → Fin n → ℝ := traj A A' B B' w 0 u (k + 1)
  have hgy_m : StronglyMeasurable[filtration w (k + 1)] (fun ω => g (w k ω) • y) :=
    hgw_m.smul stronglyMeasurable_const
  have hgy_l : MemLp (fun ω => g (w k ω) • y) 2 μ := by
    refine MemLp.mono (memLp_const y) (hgy_m.mono (filtration_le hw (k + 1))).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    have hle1 : |g (w k ω)| ≤ 1 := by
      by_cases hmem : w k ω ∈ S <;> simp [g, hmem]
    calc |g (w k ω)| * ‖y‖ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right hle1 (norm_nonneg _)
      _ = ‖y‖ := one_mul _
  have hnull_steer : ∃ u' : ℕ → Ω → Fin m → ℝ,
      (∀ t < N - k, StronglyMeasurable[filtration w (k + 1 + t)] (u' t) ∧ MemLp (u' t) 2 μ) ∧
      (∀ᵐ ω ∂μ, trajFrom A A' B B' w (k + 1) (fun ω => xk1 ω - g (w k ω) • y) u' (N - k) ω = 0) := by
    refine ⟨fun t => u (k + 1 + t), fun t ht => hu (k + 1 + t) (by omega), ?_⟩
    filter_upwards [hae] with ω hω
    have hsub := trajFrom_sub A A' B B' w (k + 1) xk1 (fun ω => g (w k ω) • y)
      (fun t => u (k + 1 + t)) (fun _ _ => 0) (N - k) ω
    have h1 : trajFrom A A' B B' w (k + 1) xk1 (fun t => u (k + 1 + t)) (N - k) ω =
        traj A A' B B' w 0 u (N + 1) ω := by
      have := (traj_add_eq_trajFrom A A' B B' w 0 u (k + 1) (N - k) ω).symm
      simpa [hadd, xk1] using this
    have h2 : trajFrom A A' B B' w (k + 1) (fun ω => g (w k ω) • y) (fun _ _ => 0) (N - k) ω = ξ ω :=
      trajFrom_zero_smul A A' B B' w (k + 1) (fun ω => g (w k ω)) y (N - k) ω
    have hsub0 : (fun t ω => u (k + 1 + t) ω - (0 : Fin m → ℝ)) = fun t => u (k + 1 + t) := by
      ext t ω j; simp
    rw [hsub0] at hsub
    rw [hsub, h1, h2, hω, sub_self]
  have hmem_null : ∀ᵐ ω ∂μ, xk1 ω - g (w k ω) • y ∈ Null A A' B B' (N - k) :=
    (steers_null_from_iff A A' B B' w hw hind hlp hmean hvar (N - k) (k + 1)
      (fun ω => xk1 ω - g (w k ω) • y) (hxk1_m.sub hgy_m) (hxk1_l.sub hgy_l)).1 hnull_steer
  let a : Ω → ℝ := fun ω => φ (A (traj A A' B B' w 0 u k ω) + B (u k ω))
  let b : Ω → ℝ := fun ω => φ (A' (traj A A' B B' w 0 u k ω) + B' (u k ω))
  have ha_m : StronglyMeasurable[filtration w k] a :=
    φ.toContinuousLinearMap.continuous.comp_stronglyMeasurable
      ((stronglyMeasurable_linearMap A hxk_m).add (stronglyMeasurable_linearMap B huk_m))
  have hb_m : StronglyMeasurable[filtration w k] b :=
    φ.toContinuousLinearMap.continuous.comp_stronglyMeasurable
      ((stronglyMeasurable_linearMap A' hxk_m).add (stronglyMeasurable_linearMap B' huk_m))
  have ha_l : MemLp a 2 μ :=
    memLp_linearMap_real φ ((memLp_linearMap A hxk_l).add (memLp_linearMap B huk_l))
  have hb_l : MemLp b 2 μ :=
    memLp_linearMap_real φ ((memLp_linearMap A' hxk_l).add (memLp_linearMap B' huk_l))
  have haff : ∀ᵐ ω ∂μ, a ω + w k ω * b ω = g (w k ω) := by
    filter_upwards [hmem_null] with ω hω
    have h0 := hφ_null _ hω
    simp only [xk1, traj, step, map_sub, map_add, map_smul, smul_eq_mul, hφ_y, mul_one] at h0
    dsimp only [a, b]
    simp only [map_add]
    linarith
  exact not_ae_eq_affine_of_non_affine_indicator hw hind hlp hS hS_nonaff ha_m ha_l hb_m hb_l haff

lemma exists_filtration_eq_on_eq {w : ℕ → Ω → ℝ} (k : ℕ) (a : ℝ)
    {h : Ω → ℝ} (hh : @Measurable Ω ℝ (filtration w (k + 1)) inferInstance h) :
    ∃ h_a : Ω → ℝ,
      @Measurable Ω ℝ (filtration w k) inferInstance h_a ∧
      ∀ ω, w k ω = a → h_a ω = h ω := by
  classical
  let A_set : Set Ω := {ω | w k ω = a}
  let m : MeasurableSpace Ω :=
    { MeasurableSet' := fun s =>
        ∃ t : Set Ω, MeasurableSet[filtration w k] t ∧ s ∩ A_set = t ∩ A_set
      measurableSet_empty := ⟨∅, @MeasurableSet.empty Ω (filtration w k), by simp⟩
      measurableSet_compl := fun s ⟨t, ht, hst⟩ =>
        ⟨tᶜ, ht.compl, by
          ext ω
          simp only [Set.mem_inter_iff, Set.mem_compl_iff]
          constructor
          · rintro ⟨hs, hA⟩
            refine ⟨fun ht' => hs ?_, hA⟩
            exact (hst.symm ▸ ⟨ht', hA⟩ : ω ∈ s ∩ A_set).1
          · rintro ⟨ht', hA⟩
            refine ⟨fun hs => ht' ?_, hA⟩
            exact (hst ▸ ⟨hs, hA⟩ : ω ∈ t ∩ A_set).1⟩
      measurableSet_iUnion := fun f hf => by
        choose t ht hst using hf
        refine ⟨⋃ i, t i, @MeasurableSet.iUnion Ω ℕ (filtration w k) _ t ht, ?_⟩
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_iUnion]
        constructor
        · rintro ⟨⟨i, hi⟩, hA⟩
          exact ⟨⟨i, (hst i ▸ ⟨hi, hA⟩ : ω ∈ t i ∩ A_set).1⟩, hA⟩
        · rintro ⟨⟨i, hi⟩, hA⟩
          exact ⟨⟨i, ((hst i).symm ▸ ⟨hi, hA⟩ : ω ∈ f i ∩ A_set).1⟩, hA⟩ }
  have hle : filtration w (k + 1) ≤ m := by
    refine iSup₂_le fun i hi => ?_
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | hi_eq
    · intro s hs
      have hsub : MeasurableSpace.comap (w i) inferInstance ≤ filtration w k :=
        le_iSup₂_of_le i hlt le_rfl
      exact ⟨s, hsub s hs, rfl⟩
    · rw [hi_eq]
      rintro s ⟨U, _, rfl⟩
      by_cases ha : a ∈ U
      · refine ⟨Set.univ, @MeasurableSet.univ Ω (filtration w k), ?_⟩
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_univ, true_and, A_set,
          Set.mem_setOf_eq]
        constructor
        · exact fun h => h.2
        · intro hω; exact ⟨hω.symm ▸ ha, hω⟩
      · refine ⟨∅, @MeasurableSet.empty Ω (filtration w k), ?_⟩
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_empty_iff_false, false_and,
          iff_false, not_and, A_set, Set.mem_setOf_eq]
        intro hU hω
        exact ha (hω ▸ hU)
  have hq_ex : ∀ q : ℚ, ∃ S : Set Ω,
      MeasurableSet[filtration w k] S ∧ {ω | h ω ≤ (q : ℝ)} ∩ A_set = S ∩ A_set := by
    intro q
    exact hle _ (hh (measurableSet_Iic (a := (q : ℝ))))
  choose S hS_m hS_eq using hq_ex
  let H : Ω → EReal := fun ω => ⨅ q : ℚ, if ω ∈ S q then ((q : ℝ) : EReal) else ⊤
  have hH_m : @Measurable Ω EReal (filtration w k) inferInstance H :=
    Measurable.iInf fun q => Measurable.ite (hS_m q) measurable_const measurable_const
  refine ⟨fun ω => (H ω).toReal, measurable_ereal_toReal.comp hH_m, fun ω hω => ?_⟩
  have hH_eq : H ω = (h ω : EReal) := by
    apply le_antisymm
    · by_contra hgt
      rw [not_le] at hgt
      obtain ⟨q, hq1, hq2⟩ := EReal.lt_iff_exists_rat_btwn.1 hgt
      have hle_q : h ω ≤ (q : ℝ) := (EReal.coe_lt_coe_iff.1 hq1).le
      have hmem : ω ∈ S q := ((Set.ext_iff.1 (hS_eq q) ω).1 ⟨hle_q, hω⟩).1
      have hle' : H ω ≤ ((q : ℝ) : EReal) := iInf_le_of_le q (by simp [hmem])
      exact not_lt_of_ge hle' hq2
    · refine le_iInf fun q => ?_
      by_cases hmem : ω ∈ S q
      · simp only [hmem, ↓reduceIte]
        have hle_q : h ω ≤ (q : ℝ) := ((Set.ext_iff.1 (hS_eq q) ω).2 ⟨hmem, hω⟩).1
        exact EReal.coe_le_coe_iff.2 hle_q
      · simp [hmem]
  dsimp only
  rw [hH_eq, EReal.toReal_coe]

lemma measure_eq_ne_zero_of_twoValued [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hmean : ∫ ω, X ω ∂μ = 0) (hvar : ∫ ω, (X ω) ^ 2 ∂μ = 1)
    {a b : ℝ} (hab : ∀ᵐ ω ∂μ, X ω = a ∨ X ω = b) :
    μ {ω | X ω = a} ≠ 0 ∧ μ {ω | X ω = b} ≠ 0 := by
  have haux : ∀ c d : ℝ, (∀ᵐ ω ∂μ, X ω = c ∨ X ω = d) → μ {ω | X ω = c} ≠ 0 := by
    intro c d hcd h0
    have hne : ∀ᵐ ω ∂μ, X ω ≠ c := by
      rw [ae_iff]
      simpa using h0
    have hae : X =ᵐ[μ] fun _ => d := by
      filter_upwards [hcd, hne] with ω h1 h2
      exact h1.elim (fun hc => (h2 hc).elim) id
    have hm : d = 0 := by
      have := integral_congr_ae hae
      rw [hmean, integral_const, smul_eq_mul] at this
      simpa [Measure.real] using this.symm
    have hv : d ^ 2 = 1 := by
      have hae2 : (fun ω => (X ω) ^ 2) =ᵐ[μ] fun _ => d ^ 2 := by
        filter_upwards [hae] with ω hω; rw [hω]
      have := integral_congr_ae hae2
      rw [hvar, integral_const, smul_eq_mul] at this
      simpa [Measure.real] using this.symm
    rw [hm] at hv
    norm_num at hv
  exact ⟨haux a b hab, haux b a (by filter_upwards [hab] with ω hω; exact hω.symm)⟩

lemma memLp_of_eq_on_w_eq [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {w : ℕ → Ω → ℝ}
    (hw : ∀ k, Measurable (w k)) (hind : iIndepFun w μ)
    {k : ℕ} {a : ℝ} (hμa : μ {ω | w k ω = a} ≠ 0)
    {ξ η : Ω → Fin n → ℝ}
    (hξ_l : MemLp ξ 2 μ)
    (hη_m : StronglyMeasurable[filtration w k] η)
    (heq : ∀ ω, w k ω = a → η ω = ξ ω) :
    MemLp η 2 μ := by
  have hη_meas : Measurable η := hη_m.measurable.mono (filtration_le hw k) le_rfl
  rw [memLp_two_iff_integrable_sq_norm hη_meas.aestronglyMeasurable]
  have hsq_meas : Measurable (fun ω => ‖η ω‖ ^ 2) := (continuous_norm.pow 2).measurable.comp hη_meas
  refine ⟨hsq_meas.aestronglyMeasurable, ?_⟩
  change ∫⁻ ω, ‖‖η ω‖ ^ 2‖ₑ ∂μ < ⊤
  let F : Ω → ENNReal := fun ω => ‖‖η ω‖ ^ 2‖ₑ
  let G : Ω → ENNReal := ({ω | w k ω = a}).indicator (fun _ => (1 : ENNReal))
  have hF_fk : @Measurable Ω ENNReal (filtration w k) inferInstance F :=
    (continuous_enorm.comp (continuous_norm.pow 2)).measurable.comp hη_m.measurable
  have hF_m : Measurable F := hF_fk.mono (filtration_le hw k) le_rfl
  have hA_m : MeasurableSet ({ω | w k ω = a} : Set Ω) := (hw k) (measurableSet_singleton a)
  have hG_m : Measurable G := measurable_const.indicator hA_m
  have hFG_ind : IndepFun F G μ := by
    have hG_eq : G = (({a} : Set ℝ).indicator (fun _ => (1 : ENNReal))) ∘ w k := by
      ext ω
      by_cases hω : w k ω = a <;> simp [G, hω]
    rw [hG_eq]
    exact (indepFun_of_filtration hw hind hF_fk).comp measurable_id
      (measurable_const.indicator (measurableSet_singleton a))
  have hmul : ∫⁻ ω, F ω * G ω ∂μ = (∫⁻ ω, F ω ∂μ) * (∫⁻ ω, G ω ∂μ) :=
    ProbabilityTheory.lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun hF_m hG_m hFG_ind
  have hG_int : ∫⁻ ω, G ω ∂μ = μ {ω | w k ω = a} := lintegral_indicator_one hA_m
  have hle : ∫⁻ ω, F ω * G ω ∂μ ≤ ∫⁻ ω, ‖‖ξ ω‖ ^ 2‖ₑ ∂μ := by
    refine lintegral_mono fun ω => ?_
    by_cases hω : w k ω = a
    · simp [F, G, hω, heq ω hω]
    · simp [G, hω]
  have hξ_fin : ∫⁻ ω, ‖‖ξ ω‖ ^ 2‖ₑ ∂μ < ⊤ :=
    ((memLp_two_iff_integrable_sq_norm hξ_l.aestronglyMeasurable).1 hξ_l).2
  have hprod_lt : (∫⁻ ω, F ω ∂μ) * μ {ω | w k ω = a} < ⊤ := by
    rw [← hG_int, ← hmul]
    exact lt_of_le_of_lt hle hξ_fin
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  rw [htop, ENNReal.top_mul hμa] at hprod_lt
  exact lt_irrefl ⊤ hprod_lt

lemma split_one_step_twoValued [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {w : ℕ → Ω → ℝ}
    (hw : ∀ k, Measurable (w k)) (hind : iIndepFun w μ)
    (hmean : ∀ k, ∫ ω, w k ω ∂μ = 0) (hvar : ∀ k, ∫ ω, (w k ω) ^ 2 ∂μ = 1)
    {k : ℕ} (htwo : IsTwoValued μ (w k))
    {ξ : Ω → Fin n → ℝ}
    (hξ_m : StronglyMeasurable[filtration w (k + 1)] ξ) (hξ_l : MemLp ξ 2 μ) :
    ∃ f g : Ω → Fin n → ℝ,
      StronglyMeasurable[filtration w k] f ∧ MemLp f 2 μ ∧
      StronglyMeasurable[filtration w k] g ∧ MemLp g 2 μ ∧
      ∀ᵐ ω ∂μ, ξ ω = f ω + w k ω • g ω := by
  rcases htwo with ⟨a, b, hab⟩
  have hne : a ≠ b := twoValued_ne (hmean k) (hvar k) hab
  obtain ⟨hμa, hμb⟩ := measure_eq_ne_zero_of_twoValued (hmean k) (hvar k) hab
  have ha_ex : ∀ i : Fin n, ∃ h_a : Ω → ℝ,
      @Measurable Ω ℝ (filtration w k) inferInstance h_a ∧
      ∀ ω, w k ω = a → h_a ω = ξ ω i := fun i =>
    exists_filtration_eq_on_eq k a
      (((ContinuousLinearMap.proj (R := ℝ) i).continuous.comp_stronglyMeasurable hξ_m).measurable)
  have hb_ex : ∀ i : Fin n, ∃ h_b : Ω → ℝ,
      @Measurable Ω ℝ (filtration w k) inferInstance h_b ∧
      ∀ ω, w k ω = b → h_b ω = ξ ω i := fun i =>
    exists_filtration_eq_on_eq k b
      (((ContinuousLinearMap.proj (R := ℝ) i).continuous.comp_stronglyMeasurable hξ_m).measurable)
  choose ξa_c hξa_cm hξa_eq using ha_ex
  choose ξb_c hξb_cm hξb_eq using hb_ex
  let ξa : Ω → Fin n → ℝ := fun ω i => ξa_c i ω
  let ξb : Ω → Fin n → ℝ := fun ω i => ξb_c i ω
  have hξa_m : StronglyMeasurable[filtration w k] ξa :=
    (@measurable_pi_lambda Ω (Fin n) (fun _ => ℝ) (filtration w k) _ ξa hξa_cm).stronglyMeasurable
  have hξb_m : StronglyMeasurable[filtration w k] ξb :=
    (@measurable_pi_lambda Ω (Fin n) (fun _ => ℝ) (filtration w k) _ ξb hξb_cm).stronglyMeasurable
  have hξa_l : MemLp ξa 2 μ :=
    memLp_of_eq_on_w_eq hw hind hμa hξ_l hξa_m fun ω hω => funext fun i => hξa_eq i ω hω
  have hξb_l : MemLp ξb 2 μ :=
    memLp_of_eq_on_w_eq hw hind hμb hξ_l hξb_m fun ω hω => funext fun i => hξb_eq i ω hω
  let f : Ω → Fin n → ℝ := fun ω => (a / (a - b)) • ξb ω - (b / (a - b)) • ξa ω
  let g : Ω → Fin n → ℝ := fun ω => (1 / (a - b)) • ξa ω - (1 / (a - b)) • ξb ω
  have hf_m : StronglyMeasurable[filtration w k] f :=
    (stronglyMeasurable_linearMap ((a / (a - b)) • LinearMap.id) hξb_m).sub
      (stronglyMeasurable_linearMap ((b / (a - b)) • LinearMap.id) hξa_m)
  have hg_m : StronglyMeasurable[filtration w k] g :=
    (stronglyMeasurable_linearMap ((1 / (a - b)) • LinearMap.id) hξa_m).sub
      (stronglyMeasurable_linearMap ((1 / (a - b)) • LinearMap.id) hξb_m)
  have hf_l : MemLp f 2 μ := (hξb_l.const_smul (a / (a - b))).sub (hξa_l.const_smul (b / (a - b)))
  have hg_l : MemLp g 2 μ := (hξa_l.const_smul (1 / (a - b))).sub (hξb_l.const_smul (1 / (a - b)))
  refine ⟨f, g, hf_m, hf_l, hg_m, hg_l, ?_⟩
  have hsub : a - b ≠ 0 := sub_ne_zero.2 hne
  filter_upwards [hab] with ω hω
  rcases hω with ha | hb
  · ext i
    simp only [f, g, ξa, ha, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hξa_eq i ω ha]
    field_simp [hsub]
    ring
  · ext i
    simp only [f, g, ξb, hb, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hξb_eq i ω hb]
    field_simp [hsub]
    ring

lemma repr_from_twoValued [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {w : ℕ → Ω → ℝ}
    (hw : ∀ k, Measurable (w k)) (hind : iIndepFun w μ)
    (hmean : ∀ k, ∫ ω, w k ω ∂μ = 0) (hvar : ∀ k, ∫ ω, (w k ω) ^ 2 ∂μ = 1)
    (k : ℕ) :
    ∀ (r : ℕ), (∀ j < r, IsTwoValued μ (w (k + j))) →
      ∀ {ξ : Ω → Fin n → ℝ},
        StronglyMeasurable[filtration w (k + r)] ξ → MemLp ξ 2 μ →
        ∃ c : Finset (Fin r) → Ω → Fin n → ℝ,
          (∀ I, StronglyMeasurable[filtration w k] (c I) ∧ MemLp (c I) 2 μ) ∧
          (∀ᵐ ω ∂μ, ξ ω = ∑ I : Finset (Fin r), (∏ j ∈ I, w (k + j) ω) • c I ω)
  | 0, _, ξ, hξ_m, hξ_l => by
      refine ⟨fun _ => ξ, fun _ => ⟨by simpa using hξ_m, hξ_l⟩, ?_⟩
      refine Eventually.of_forall fun ω => ?_
      have hdef : (default : Finset (Fin 0)) = ∅ := rfl
      simp [hdef]
  | r + 1, htwo, ξ, hξ_m, hξ_l => by
      have hadd : k + (r + 1) = k + r + 1 := by omega
      have hξ_m' : StronglyMeasurable[filtration w (k + r + 1)] ξ := by rwa [hadd] at hξ_m
      obtain ⟨f, g, hf_m, hf_l, hg_m, hg_l, hfg⟩ :=
        split_one_step_twoValued hw hind hmean hvar (htwo r (Nat.lt_succ_self r)) hξ_m' hξ_l
      have htwo' : ∀ j < r, IsTwoValued μ (w (k + j)) := fun j hj => htwo j (Nat.lt_succ_of_lt hj)
      obtain ⟨cL, hcL_reg, hcL_ae⟩ := repr_from_twoValued hw hind hmean hvar k r htwo' hf_m hf_l
      obtain ⟨cR, hcR_reg, hcR_ae⟩ := repr_from_twoValued hw hind hmean hvar k r htwo' hg_m hg_l
      let c : Finset (Fin (r + 1)) → Ω → Fin n → ℝ := fun I =>
        if Fin.last r ∈ I then
          cR (unliftFinset (I.erase (Fin.last r)))
        else
          cL (unliftFinset I)
      refine ⟨c, fun I => ?_, ?_⟩
      · dsimp only [c]
        split_ifs
        · exact hcR_reg _
        · exact hcL_reg _
      · filter_upwards [hfg, hcL_ae, hcR_ae] with ω hω hL hR
        rw [hω, hL, hR]
        have hstep := congrFun (evalML_step (fun j => w (k + j)) (fun J => cL J ω) (fun J => cR J ω)) ω
        have hceq : (fun I : Finset (Fin (r + 1)) =>
          if Fin.last r ∈ I then cR (unliftFinset (I.erase (Fin.last r))) ω
          else cL (unliftFinset I) ω) = fun I => c I ω := by
          funext I
          dsimp only [c]
          split_ifs <;> rfl
        rw [hceq] at hstep
        simpa [evalML, mon] using hstep.symm

lemma Null_succ_eq_top_imp_sup_eq_top {n m : ℕ}
    (A A' : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (B B' : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    {j : ℕ}
    (hNull : Null A A' B B' (j + 1) = ⊤)
    (hsurj : LinearMap.range ((A.coprod B).prod (A'.coprod B')) = ⊤) :
    LinearMap.range (B.prod B') ⊔ (Null A A' B B' j).prod (Null A A' B B' j) = ⊤ := by
  rw [Submodule.eq_top_iff']
  rintro ⟨p, q⟩
  have hmem : (p, q) ∈ LinearMap.range ((A.coprod B).prod (A'.coprod B')) := by
    rw [hsurj]; trivial
  rcases hmem with ⟨⟨x, v⟩, hxv⟩
  have h1 : A x + B v = p := congrArg Prod.fst hxv
  have h2 : A' x + B' v = q := congrArg Prod.snd hxv
  have hx : x ∈ Null A A' B B' (j + 1) := by rw [hNull]; trivial
  obtain ⟨u, hu1, hu2⟩ := (mem_Null_succ A A' B B').1 hx
  have hdecomp : (p, q) = (B (v - u), B' (v - u)) + (A x + B u, A' x + B' u) := by
    ext i
    · have hi := congrFun h1 i
      simp only [Prod.fst_add, Pi.add_apply, map_sub, Pi.sub_apply] at hi ⊢
      linarith
    · have hi := congrFun h2 i
      simp only [Prod.snd_add, Pi.add_apply, map_sub, Pi.sub_apply] at hi ⊢
      linarith
  rw [hdecomp]
  exact Submodule.add_mem_sup ⟨v - u, rfl⟩ ⟨hu1, hu2⟩

lemma treeTraj_smul {n m : ℕ}
    (A A' : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (B B' : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (r : ℝ) (x : Fin n → ℝ) (u : (k : ℕ) → Finset (Fin k) → Fin m → ℝ) :
    ∀ k, treeTraj A A' B B' (r • x) (fun j I => r • u j I) k =
      r • treeTraj A A' B B' x u k
  | 0 => by funext I; rfl
  | k + 1 => by
      have ih := treeTraj_smul A A' B B' r x u k
      funext I
      simp only [treeTraj, treeStep, ih, Pi.smul_apply]
      split_ifs <;> simp only [map_smul, smul_add]

lemma treeTraj_congr {n m : ℕ}
    (A A' : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (B B' : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (x : Fin n → ℝ) {u₁ u₂ : (k : ℕ) → Finset (Fin k) → Fin m → ℝ} :
    ∀ k, (∀ t < k, u₁ t = u₂ t) →
      treeTraj A A' B B' x u₁ k = treeTraj A A' B B' x u₂ k
  | 0, _ => rfl
  | k + 1, h => by
      have ih := treeTraj_congr A A' B B' x k fun t ht => h t (Nat.lt_succ_of_lt ht)
      simp only [treeTraj, ih, h k (Nat.lt_succ_self k)]

def extTreeCtrl {m r : ℕ} (u : (t : Fin r) → Finset (Fin t) → Fin m → ℝ) :
    (t : ℕ) → Finset (Fin t) → Fin m → ℝ :=
  fun t => if h : t < r then u ⟨t, h⟩ else fun _ => 0

lemma exists_linear_treeControl {n m : ℕ}
    (A A' : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (B B' : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (r : ℕ) (hall : ∀ x₀ c, TreeSteers A A' B B' r x₀ c) :
    ∃ K : (t : Fin r) → Finset (Fin t) →
        ((Fin n → ℝ) × (Finset (Fin r) → Fin n → ℝ)) →ₗ[ℝ] (Fin m → ℝ),
      ∀ x₀ c,
        treeTraj A A' B B' x₀
          (extTreeCtrl fun t J => K t J (x₀, c)) r = c := by
  let Ctrl := (t : Fin r) → Finset (Fin t) → Fin m → ℝ
  let T : ((Fin n → ℝ) × Ctrl) →ₗ[ℝ] ((Fin n → ℝ) × (Finset (Fin r) → Fin n → ℝ)) :=
    { toFun := fun p => (p.1, treeTraj A A' B B' p.1 (extTreeCtrl p.2) r)
      map_add' := fun p q => by
        ext1
        · rfl
        · dsimp only [Prod.fst_add, Prod.snd_add]
          have heq : extTreeCtrl (p.2 + q.2) = fun j I => extTreeCtrl p.2 j I + extTreeCtrl q.2 j I := by
            funext j I
            dsimp only [extTreeCtrl]
            split_ifs
            · rfl
            · simp
          rw [heq]
          exact treeTraj_add A A' B B' p.1 q.1 (extTreeCtrl p.2) (extTreeCtrl q.2) r
      map_smul' := fun a p => by
        ext1
        · rfl
        · dsimp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]
          have heq : extTreeCtrl (a • p.2) = fun j I => a • extTreeCtrl p.2 j I := by
            funext j I
            dsimp only [extTreeCtrl]
            split_ifs
            · rfl
            · simp
          rw [heq]
          exact treeTraj_smul A A' B B' a p.1 (extTreeCtrl p.2) r }
  have hT_surj : Function.Surjective T := by
    rintro ⟨x₀, c⟩
    obtain ⟨u, hu⟩ := hall x₀ c
    refine ⟨(x₀, fun t => u t), ?_⟩
    ext1
    · rfl
    · change treeTraj A A' B B' x₀ (extTreeCtrl fun t : Fin r => u t) r = c
      rw [treeTraj_congr A A' B B' x₀ r (u₂ := u) (fun t ht => by simp [extTreeCtrl, ht]), hu]
  obtain ⟨S, hS⟩ := LinearMap.exists_rightInverse_of_surjective T (LinearMap.range_eq_top.mpr hT_surj)
  refine ⟨fun t J =>
    (LinearMap.proj (R := ℝ) J).comp ((LinearMap.proj (R := ℝ) t).comp
      ((LinearMap.snd ℝ (Fin n → ℝ) Ctrl).comp S)), fun x₀ c => ?_⟩
  have hTS : T (S (x₀, c)) = (x₀, c) := LinearMap.congr_fun hS (x₀, c)
  have h1 : (S (x₀, c)).1 = x₀ := congrArg Prod.fst hTS
  have h2 : treeTraj A A' B B' (S (x₀, c)).1 (extTreeCtrl (S (x₀, c)).2) r = c :=
    congrArg Prod.snd hTS
  simpa [h1] using h2

lemma indepFun_filtration_mon_shift [MeasurableSpace Ω] {μ : Measure Ω}
    {w : ℕ → Ω → ℝ} {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    (hw : ∀ k, Measurable (w k)) (hind : iIndepFun w μ) {k t : ℕ}
    {f : Ω → E} (hf : StronglyMeasurable[filtration w k] f)
    (J : Finset (Fin t)) :
    IndepFun f (mon (fun j => w (k + j)) J) μ := by
  have hdisj : Disjoint ({i : ℕ | i < k} : Set ℕ) {i : ℕ | k ≤ i} := by
    rw [Set.disjoint_left]
    intro i hi1 hi2
    simp only [Set.mem_setOf_eq] at hi1 hi2
    omega
  have hind_sp : Indep (filtration w k)
      (⨆ (i : ℕ) (_ : k ≤ i), MeasurableSpace.comap (w i) inferInstance) μ := by
    have h := ProbabilityTheory.indep_iSup_of_disjoint
      (fun i => (hw i).comap_le) hind.iIndep hdisj
    simpa [filtration] using h
  have hmon_m : @Measurable Ω ℝ
      (⨆ (i : ℕ) (_ : k ≤ i), MeasurableSpace.comap (w i) inferInstance)
      inferInstance (mon (fun j => w (k + j)) J) := by
    unfold mon
    refine Finset.measurable_prod J fun j _ => ?_
    refine Measurable.mono (f := w (k + j)) (comap_measurable (w (k + j))) ?_ le_rfl
    exact le_iSup₂_of_le (k + j) (Nat.le_add_right k j) le_rfl
  rw [IndepFun_iff_Indep]
  exact indep_of_indep_of_le_right (indep_of_indep_of_le_left hind_sp hf.measurable.comap_le)
    hmon_m.comap_le

lemma trajFrom_eq_traj_shift {n m : ℕ}
    (A A' : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (B B' : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (w : ℕ → Ω → ℝ) (k : ℕ) (x : Ω → Fin n → ℝ) (u : ℕ → Ω → Fin m → ℝ) :
    ∀ r ω,
      trajFrom A A' B B' w k x u r ω =
        traj A A' B B' (fun j => w (k + j)) (x ω) u r ω
  | 0, _ => rfl
  | r + 1, ω => by
      have ih := trajFrom_eq_traj_shift A A' B B' w k x u r ω
      simp only [trajFrom, traj, ih]

lemma steers_from_of_twoValued_suffix [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n m : ℕ}
    (A A' : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (B B' : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    {w : ℕ → Ω → ℝ}
    (hw : ∀ k, Measurable (w k)) (hind : iIndepFun w μ) (hlp : ∀ k, MemLp (w k) 2 μ)
    (hmean : ∀ k, ∫ ω, w k ω ∂μ = 0) (hvar : ∀ k, ∫ ω, (w k ω) ^ 2 ∂μ = 1)
    {k r : ℕ}
    (hfull_tree : ∀ x₀ c, TreeSteers A A' B B' r x₀ c)
    (htwo : ∀ j < r, IsTwoValued μ (w (k + j)))
    {x_k ξ : Ω → Fin n → ℝ}
    (hx_m : StronglyMeasurable[filtration w k] x_k) (hx_l : MemLp x_k 2 μ)
    (hξ_m : StronglyMeasurable[filtration w (k + r)] ξ) (hξ_l : MemLp ξ 2 μ) :
    ∃ u' : ℕ → Ω → Fin m → ℝ,
      (∀ t < r, StronglyMeasurable[filtration w (k + t)] (u' t) ∧ MemLp (u' t) 2 μ) ∧
      (∀ᵐ ω ∂μ, trajFrom A A' B B' w k x_k u' r ω = ξ ω) := by
  obtain ⟨c, hc_reg, hc_ae⟩ := repr_from_twoValued hw hind hmean hvar k r htwo hξ_m hξ_l
  obtain ⟨K, hK⟩ := exists_linear_treeControl A A' B B' r hfull_tree
  let wShift : ℕ → Ω → ℝ := fun j => w (k + j)
  have hwS : ∀ j, Measurable (wShift j) := fun j => hw (k + j)
  have hindS : iIndepFun wShift μ := hind.precomp (add_right_injective k)
  have hlpS : ∀ j, MemLp (wShift j) 2 μ := fun j => hlp (k + j)
  let coef : (t : Fin r) → Finset (Fin t) → Ω → Fin m → ℝ :=
    fun t J ω => K t J (x_k ω, fun I => c I ω)
  have hcoef_reg : ∀ (t : Fin r) (J : Finset (Fin t)),
      StronglyMeasurable[filtration w k] (coef t J) ∧ MemLp (coef t J) 2 μ := by
    intro t J
    let Kx : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
      (K t J).comp (LinearMap.inl ℝ (Fin n → ℝ) (Finset (Fin r) → Fin n → ℝ))
    let Kc : Finset (Fin r) → (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ) := fun I =>
      (K t J).comp ((LinearMap.inr ℝ (Fin n → ℝ) (Finset (Fin r) → Fin n → ℝ)).comp
        (LinearMap.single ℝ (fun _ : Finset (Fin r) => Fin n → ℝ) I))
    have hdecomp : coef t J = fun ω => Kx (x_k ω) + ∑ I : Finset (Fin r), Kc I (c I ω) := by
      funext ω
      have hpair : (x_k ω, fun I : Finset (Fin r) => c I ω) =
          LinearMap.inl ℝ (Fin n → ℝ) (Finset (Fin r) → Fin n → ℝ) (x_k ω) +
          ∑ I : Finset (Fin r),
            LinearMap.inr ℝ (Fin n → ℝ) (Finset (Fin r) → Fin n → ℝ)
              (LinearMap.single ℝ (fun _ : Finset (Fin r) => Fin n → ℝ) I (c I ω)) := by
        ext1
        · simp [Prod.fst_sum]
        · simp only [Prod.snd_add, LinearMap.inl_apply, zero_add]
          rw [← map_sum]
          change (fun I => c I ω) = ∑ I : Finset (Fin r), Pi.single I (c I ω)
          exact (Finset.univ_sum_single fun I => c I ω).symm
      change K t J (x_k ω, fun I => c I ω) = _
      rw [hpair, map_add, map_sum]
      rfl
    rw [hdecomp]
    constructor
    · refine (stronglyMeasurable_linearMap Kx hx_m).add ?_
      refine (Finset.measurable_sum Finset.univ fun I _ => ?_).stronglyMeasurable
      exact (stronglyMeasurable_linearMap (Kc I) (hc_reg I).1).measurable
    · refine (memLp_linearMap Kx hx_l).add ?_
      exact memLp_finsetSum Finset.univ fun I _ => memLp_linearMap (Kc I) (hc_reg I).2
  let u' : ℕ → Ω → Fin m → ℝ := fun t ω =>
    if h : t < r then
      ∑ J : Finset (Fin t), mon wShift J ω • coef ⟨t, h⟩ J ω
    else
      0
  refine ⟨u', ?_, ?_⟩
  · intro t ht
    have hu_eq : u' t = fun ω => ∑ J : Finset (Fin t), mon wShift J ω • coef ⟨t, ht⟩ J ω := by
      ext ω i; simp [u', ht]
    rw [hu_eq]
    constructor
    · refine (Finset.measurable_sum Finset.univ fun J _ => ?_).stronglyMeasurable
      have hmon_m : @Measurable Ω ℝ (filtration w (k + t)) inferInstance (mon wShift J) := by
        unfold mon wShift
        exact Finset.measurable_prod J fun j _ => measurable_w_filtration (by omega)
      exact hmon_m.smul ((hcoef_reg ⟨t, ht⟩ J).1.mono (filtration_mono (Nat.le_add_right k t))).measurable
    · refine memLp_finsetSum Finset.univ fun J _ => ?_
      exact memLp_smul_of_indepFun (hcoef_reg ⟨t, ht⟩ J).2
        (memLp_mon hwS hindS hlpS J)
        (indepFun_filtration_mon_shift hw hind (hcoef_reg ⟨t, ht⟩ J).1 J)
  · filter_upwards [hc_ae] with ω hω
    rw [trajFrom_eq_traj_shift]
    let u_tree : (t : ℕ) → Finset (Fin t) → Fin m → ℝ :=
      extTreeCtrl fun t J => K t J (x_k ω, fun I => c I ω)
    have hu_eval : ∀ t, evalML wShift t (u_tree t) ω = u' t ω := by
      intro t
      dsimp only [evalML, u_tree, extTreeCtrl, u']
      split_ifs with ht
      · rfl
      · simp
    have htraj_eq : ∀ j, traj A A' B B' wShift (x_k ω) (fun t => evalML wShift t (u_tree t)) j ω =
        traj A A' B B' wShift (x_k ω) u' j ω := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih => simp only [traj, ih, hu_eval]
    have h1 := congrFun (evalML_treeTraj A A' B B' wShift (x_k ω) u_tree r) ω
    rw [htraj_eq r] at h1
    rw [← h1, hK (x_k ω) (fun I => c I ω), hω]
    rfl

lemma fullL2_iff [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n m : ℕ}
    (A A' : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (B B' : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    {w : ℕ → Ω → ℝ}
    (hw : ∀ k, Measurable (w k)) (hind : iIndepFun w μ) (hlp : ∀ k, MemLp (w k) 2 μ)
    (hmean : ∀ k, ∫ ω, w k ω ∂μ = 0) (hvar : ∀ k, ∫ ω, (w k ω) ^ 2 ∂μ = 1)
    (N : ℕ) :
    (∀ x₀ ξ, StronglyMeasurable[filtration w (N + 1)] ξ → MemLp ξ 2 μ →
        Steers A A' B B' w μ (N + 1) x₀ ξ) ↔
      LinearMap.range (B.prod B') ⊔ (Null A A' B B' N).prod (Null A A' B B' N) = ⊤ ∧
      (N = 0 ∨ LinearMap.range ((A.coprod B).prod (A'.coprod B')) = ⊤) ∧
      (∀ k ≤ N, IsTwoValued μ (w k) ∨ Null A A' B B' (N - k) = ⊤) := by
  classical
  constructor
  · intro hfull
    have hml : ∀ x₀ ξ, IsMultilinear w μ (N + 1) ξ → Steers A A' B B' w μ (N + 1) x₀ ξ := by
      intro x₀ ξ ⟨c, hc⟩
      obtain ⟨u, hu, hae⟩ := hfull x₀ (evalML w (N + 1) c)
        (evalML_adaptedL2 hw hind hlp (N + 1) c).1
        (evalML_adaptedL2 hw hind hlp (N + 1) c).2
      refine ⟨u, hu, ?_⟩
      filter_upwards [hae, hc] with ω h1 h2
      exact h1.trans h2.symm
    obtain ⟨hsup, hsurj⟩ := (multilinear_fixed_iff A A' B B' hw hind hlp hmean hvar N).1 hml
    refine ⟨hsup, hsurj, fun k hk => ?_⟩
    by_cases htwo : IsTwoValued μ (w k)
    · exact Or.inl htwo
    · exact Or.inr (null_eq_top_of_fullL2_of_not_twoValued A A' B B' hw hind hlp hmean hvar hk hfull htwo)
  · rintro ⟨hsup, hN, hcond⟩ x₀ ξ hξ_m hξ_l
    by_cases hall_two : ∀ k ≤ N, IsTwoValued μ (w k)
    · have hml := (multilinear_fixed_iff A A' B B' hw hind hlp hmean hvar N).2 ⟨hsup, hN⟩
      exact hml x₀ ξ (isMultilinear_of_twoValued hmean hvar
        (fun i hi => hall_two i (Nat.lt_succ_iff.1 hi)) hξ_m)
    · push_neg at hall_two
      let S : Finset ℕ := (Finset.range (N + 1)).filter (fun k => ¬ IsTwoValued μ (w k))
      have hS_ne : S.Nonempty := by
        obtain ⟨k, hkN, hknot⟩ := hall_two
        exact ⟨k, Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hkN), hknot⟩⟩
      let k₀ : ℕ := S.max' hS_ne
      have hk₀_mem : k₀ ∈ S := Finset.max'_mem S hS_ne
      have hk₀_le : k₀ ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_filter.1 hk₀_mem).1)
      have hk₀_not : ¬ IsTwoValued μ (w k₀) := (Finset.mem_filter.1 hk₀_mem).2
      have hNull_rem : Null A A' B B' (N - k₀) = ⊤ :=
        (hcond k₀ hk₀_le).resolve_left hk₀_not
      by_cases hr0 : N - k₀ = 0
      · rw [hr0, Null] at hNull_rem
        have htriv : ∀ v : Fin n → ℝ, v = 0 := fun v =>
          (Submodule.mem_bot ℝ).1 (hNull_rem.symm ▸ (trivial : v ∈ (⊤ : Submodule ℝ (Fin n → ℝ))))
        refine ⟨fun _ _ => 0, fun _ _ => ⟨stronglyMeasurable_const, memLp_const 0⟩,
          Eventually.of_forall fun ω => ?_⟩
        rw [htriv (traj A A' B B' w x₀ (fun _ _ => 0) (N + 1) ω), htriv (ξ ω)]
      · have hk₀_lt : k₀ < N := by omega
        have hN_pos : N ≠ 0 := by omega
        have hsurj : LinearMap.range ((A.coprod B).prod (A'.coprod B')) = ⊤ :=
          hN.resolve_left hN_pos
        let r : ℕ := N - k₀
        have hr_pos : 0 < r := by omega
        have hNull_r : Null A A' B B' ((r - 1) + 1) = ⊤ := by
          have : (r - 1) + 1 = N - k₀ := by omega
          rwa [this]
        have hsup_r : LinearMap.range (B.prod B') ⊔
            (Null A A' B B' (r - 1)).prod (Null A A' B B' (r - 1)) = ⊤ :=
          Null_succ_eq_top_imp_sup_eq_top A A' B B' hNull_r hsurj
        have hfull_tree : ∀ y c, TreeSteers A A' B B' r y c := by
          have h := (treeSteers_all_iff A A' B B' (r - 1)).2 ⟨hsup_r, Or.inr hsurj⟩
          have hr_eq : (r - 1) + 1 = r := by omega
          rwa [hr_eq] at h
        have htwo_suf : ∀ j < r, IsTwoValued μ (w (k₀ + 1 + j)) := by
          intro j hj
          by_contra hnotj
          have hmemj : k₀ + 1 + j ∈ S :=
            Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hnotj⟩
          have hlej : k₀ + 1 + j ≤ k₀ := Finset.le_max' S _ hmemj
          omega
        let x_k : Ω → Fin n → ℝ := traj A A' B B' w x₀ (fun _ _ => 0) (k₀ + 1)
        obtain ⟨hxk_m, hxk_l⟩ := traj_adaptedL2 A A' B B' w hw hind hlp
          (N := k₀ + 1) (x₀ := x₀) (u := fun _ _ => 0)
          (fun _ _ => ⟨stronglyMeasurable_const, memLp_const 0⟩) (k₀ + 1) le_rfl
        have hadd : k₀ + 1 + r = N + 1 := by omega
        have hξ_m' : StronglyMeasurable[filtration w (k₀ + 1 + r)] ξ := by rwa [hadd]
        obtain ⟨u', hu', htraj'⟩ := steers_from_of_twoValued_suffix A A' B B'
          hw hind hlp hmean hvar hfull_tree htwo_suf hxk_m hxk_l hξ_m' hξ_l
        let u : ℕ → Ω → Fin m → ℝ := fun t =>
          if t < k₀ + 1 then fun _ => 0 else u' (t - (k₀ + 1))
        refine ⟨u, ?_, ?_⟩
        · intro t ht
          by_cases hlt : t < k₀ + 1
          · simp only [u, hlt, ↓reduceIte]
            exact ⟨stronglyMeasurable_const, memLp_const 0⟩
          · simp only [u, hlt, ↓reduceIte]
            have hsub_lt : t - (k₀ + 1) < r := by omega
            have h1 := hu' (t - (k₀ + 1)) hsub_lt
            have heq : k₀ + 1 + (t - (k₀ + 1)) = t := by omega
            rwa [heq] at h1
        · have hprefix : ∀ j ≤ k₀ + 1, traj A A' B B' w x₀ u j =
              traj A A' B B' w x₀ (fun _ _ => 0) j := by
            intro j
            induction j with
            | zero => intro _; rfl
            | succ j ih =>
                intro hj
                ext ω i
                have hjlt : j < k₀ + 1 := Nat.lt_of_succ_le hj
                simp only [traj, ih (Nat.le_of_succ_le hj), u, hjlt, ↓reduceIte]
          have hu_shift : ∀ t, u (k₀ + 1 + t) = u' t := by
            intro t
            have hnot : ¬ (k₀ + 1 + t < k₀ + 1) := by omega
            simp only [u, if_neg hnot, Nat.add_sub_cancel_left]
          filter_upwards [htraj'] with ω hω
          have hsplit := traj_add_eq_trajFrom A A' B B' w x₀ u (k₀ + 1) r ω
          rw [hadd] at hsplit
          rw [hsplit, hprefix (k₀ + 1) le_rfl]
          have hufun : (fun t => u (k₀ + 1 + t)) = u' := funext hu_shift
          rw [hufun]
          exact hω

end BinaryDichotomy

section XuZhangTheorem3

variable {n m r : ℕ} {Ω : Type}
variable (A A' : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
variable (B B' : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ))
variable (M : ((Fin n → ℝ) × (Fin r → ℝ)) ≃ₗ[ℝ] (Fin m → ℝ))
variable (C : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ))

lemma isMultilinear_inTerminalSet [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {w : ℕ → Ω → ℝ}
    (hw : ∀ k, Measurable (w k)) (hind : iIndepFun w μ) (hlp : ∀ k, MemLp (w k) 2 μ)
    (C' : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (N : ℕ) (ξ : Ω → Fin n → ℝ) (hξ : IsMultilinear w μ (N + 1) ξ) :
    InTerminalSet C.toLinearMap C' w μ N ξ := by
  rcases hξ with ⟨c, hc⟩
  have hgen : ∀ (K : ℕ) (cK : Finset (Fin (K + 1)) → Fin n → ℝ),
      ∃ x z : ℕ → Ω → Fin n → ℝ,
        (∀ k ≤ K,
          StronglyMeasurable[filtration w k] (x k) ∧ MemLp (x k) 2 μ ∧
          StronglyMeasurable[filtration w k] (z k) ∧ MemLp (z k) 2 μ) ∧
        (x (K + 1) = evalML w (K + 1) cK) ∧
        (∀ k ≤ K, ∀ ω, x k ω = C (x (k + 1) ω) + C' (z k ω) - w k ω • C (z k ω)) := by
    intro K
    induction K with
    | zero =>
        intro c0
        let a0 : Fin n → ℝ := c0 ∅
        let b0 : Fin n → ℝ := c0 {Fin.last 0}
        let x0 : Fin n → ℝ := C a0 + C' b0
        refine ⟨fun k => if k = 0 then (fun _ => x0) else evalML w 1 c0,
          fun _ _ => b0, ?_, ?_, ?_⟩
        · intro k hk
          have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
          subst hk0
          simp only [↓reduceIte]
          exact ⟨stronglyMeasurable_const, memLp_const x0, stronglyMeasurable_const, memLp_const b0⟩
        · simp
        · intro k hk ω
          have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
          subst hk0
          simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
          have heval : evalML w 1 c0 ω = a0 + w 0 ω • b0 := by
            have hcoef : (fun I : Finset (Fin 1) =>
              if Fin.last 0 ∈ I then b0 else a0) = c0 := by
              funext I
              by_cases hI : Fin.last 0 ∈ I
              · rw [if_pos hI]
                have hEq : I = {Fin.last 0} := by
                  ext j
                  have hj : j = Fin.last 0 := Subsingleton.elim j (Fin.last 0)
                  rw [hj]
                  simpa using hI
                rw [hEq]
              · rw [if_neg hI]
                have hEq : I = ∅ := by
                  ext j
                  have hj : j = Fin.last 0 := Subsingleton.elim j (Fin.last 0)
                  rw [hj]
                  simpa using hI
                rw [hEq]
            have h1 := congrFun (evalML_step w (fun _ : Finset (Fin 0) => a0)
              (fun _ : Finset (Fin 0) => b0)) ω
            have h1' : evalML w 1 c0 ω =
                evalML w 0 (fun _ => a0) ω + w 0 ω • evalML w 0 (fun _ => b0) ω := by
              rw [← hcoef]
              exact h1
            have hdef : (default : Finset (Fin 0)) = ∅ := rfl
            rw [h1']
            simp [evalML, mon, hdef]
          rw [heval, map_add, map_smul]
          dsimp [x0]
          abel
    | succ K ih =>
        intro cK
        let aK : Finset (Fin (K + 1)) → Fin n → ℝ := fun J => cK (liftFinset J)
        let bK : Finset (Fin (K + 1)) → Fin n → ℝ := fun J => cK (insert (Fin.last (K + 1)) (liftFinset J))
        let xK_coef : Finset (Fin (K + 1)) → Fin n → ℝ := fun J => C (aK J) + C' (bK J)
        obtain ⟨x, z, hxz, hx_end, hbsde⟩ := ih xK_coef
        let x' : ℕ → Ω → Fin n → ℝ := fun k =>
          if k ≤ K + 1 then x k else evalML w (K + 2) cK
        let z' : ℕ → Ω → Fin n → ℝ := fun k =>
          if k ≤ K then z k else evalML w (K + 1) bK
        refine ⟨x', z', ?_, ?_, ?_⟩
        · intro k hk
          by_cases hkK : k ≤ K
          · simp only [x', z', show k ≤ K + 1 by omega, hkK, ↓reduceIte]
            exact hxz k hkK
          · have hk_eq : k = K + 1 := by omega
            subst hk_eq
            have hnot : ¬ (K + 1 ≤ K) := by omega
            simp only [x', z', le_refl, hnot, ↓reduceIte, hx_end]
            exact ⟨(evalML_adaptedL2 hw hind hlp (K + 1) xK_coef).1,
              (evalML_adaptedL2 hw hind hlp (K + 1) xK_coef).2,
              (evalML_adaptedL2 hw hind hlp (K + 1) bK).1,
              (evalML_adaptedL2 hw hind hlp (K + 1) bK).2⟩
        · simp [x']
        · intro k hk ω
          by_cases hkK : k ≤ K
          · simp only [x', z', show k ≤ K + 1 by omega, show k + 1 ≤ K + 1 by omega, hkK, ↓reduceIte]
            exact hbsde k hkK ω
          · have hk_eq : k = K + 1 := by omega
            subst hk_eq
            have hnot1 : ¬ (K + 1 ≤ K) := by omega
            have hnot2 : ¬ (K + 2 ≤ K + 1) := by omega
            simp only [x', z', le_refl, hnot1, hnot2, ↓reduceIte, hx_end]
            have heval : evalML w (K + 2) cK ω =
                evalML w (K + 1) aK ω + w (K + 1) ω • evalML w (K + 1) bK ω := by
              have h1 := congrFun (evalML_step w aK bK) ω
              have hcoef : (fun I : Finset (Fin (K + 2)) =>
                if Fin.last (K + 1) ∈ I then
                  bK (unliftFinset (I.erase (Fin.last (K + 1))))
                else
                  aK (unliftFinset I)) = cK := by
                funext I
                by_cases hI : Fin.last (K + 1) ∈ I
                · rw [if_pos hI]
                  dsimp [bK]
                  rw [insert_last_liftFinset_unliftFinset hI]
                · rw [if_neg hI]
                  dsimp [aK]
                  rw [liftFinset_unliftFinset hI]
              rw [← hcoef]
              exact h1
            have hlin : evalML w (K + 1) xK_coef ω =
                C (evalML w (K + 1) aK ω) + C' (evalML w (K + 1) bK ω) := by
              simp [evalML, xK_coef, map_sum, map_smul, Finset.sum_add_distrib, smul_add]
            rw [heval, hlin, map_add, map_smul]
            abel
  obtain ⟨x, z, hxz, hx_end, hbsde⟩ := hgen N c
  refine ⟨x, z, hxz, ?_, fun k hk => Eventually.of_forall (hbsde k hk)⟩
  rw [hx_end]
  filter_upwards [hc] with ω hω
  exact hω.symm

lemma zero_inTerminalSet [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {w : ℕ → Ω → ℝ} (C' : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (N : ℕ) :
    InTerminalSet C.toLinearMap C' w μ N (fun _ => 0) :=
  ⟨fun _ _ => 0, fun _ _ => 0,
    fun _ _ => ⟨stronglyMeasurable_const, memLp_const 0, stronglyMeasurable_const, memLp_const 0⟩,
    Eventually.of_forall fun _ => rfl,
    fun _ _ => Eventually.of_forall fun _ => by simp⟩

lemma steers_of_inTerminalSet [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hM : ∀ q v, B' (M (q, v)) = q)
    (hC : ∀ x, C.symm x = A x - B (M (A' x, 0)))
    {w : ℕ → Ω → ℝ}
    (N : ℕ) (ξ : Ω → Fin n → ℝ)
    (hξ : InTerminalSet C.toLinearMap
      (-C.toLinearMap.comp (B.comp (M.toLinearMap.comp (LinearMap.inl ℝ (Fin n → ℝ) (Fin r → ℝ)))))
      w μ N ξ) :
    ∃ x₁ : Fin n → ℝ, Steers A A' B B' w μ (N + 1) x₁ ξ := by
  rcases hξ with ⟨x, z, hxz, hx_end, hbsde⟩
  have hnonempty : Nonempty Ω := by
    by_contra h
    haveI : IsEmpty Ω := not_nonempty_iff.mp h
    have h0 : μ Set.univ = 0 := by
      rw [Set.univ_eq_empty_iff.mpr inferInstance, measure_empty]
    simp at h0
  let ω₀ : Ω := Classical.arbitrary Ω
  let x₁ : Fin n → ℝ := x 0 ω₀
  have hx0_const : ∀ ω, x 0 ω = x₁ := fun ω =>
    eq_of_stronglyMeasurable_filtration (hxz 0 (Nat.zero_le N)).1 fun i hi => (Nat.not_lt_zero i hi).elim
  let u : ℕ → Ω → Fin m → ℝ := fun k ω => M (z k ω - A' (x k ω), 0)
  have hu : AdaptedL2 w μ (N + 1) u := by
    intro k hk
    have hkN : k ≤ N := Nat.lt_succ_iff.1 hk
    obtain ⟨hx_m, hx_l, hz_m, hz_l⟩ := hxz k hkN
    let L : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
      M.toLinearMap.comp (LinearMap.inl ℝ (Fin n → ℝ) (Fin r → ℝ))
    have hu_eq : u k = fun ω => L (z k ω - A' (x k ω)) := by
      ext ω i; rfl
    rw [hu_eq]
    exact ⟨stronglyMeasurable_linearMap L (hz_m.sub (stronglyMeasurable_linearMap A' hx_m)),
      memLp_linearMap L (hz_l.sub (memLp_linearMap A' hx_l))⟩
  have htraj : ∀ k ≤ N + 1, ∀ᵐ ω ∂μ, traj A A' B B' w x₁ u k ω = x k ω := by
    intro k
    induction k with
    | zero =>
        intro _
        exact Eventually.of_forall fun ω => (hx0_const ω).symm
    | succ k ih =>
        intro hk
        have hkN : k ≤ N := Nat.lt_succ_iff.1 hk
        have ihk := ih (Nat.le_of_succ_le hk)
        filter_upwards [ihk, hbsde k hkN] with ω hxk hstep
        rw [traj, hxk]
        have happly := congrArg C.symm hstep
        simp only [LinearEquiv.symm_apply_apply, map_sub, map_add, map_smul,
          LinearMap.neg_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
          LinearMap.inl_apply, map_neg] at happly
        rw [hC] at happly
        have hB'u : A' (x k ω) + B' (u k ω) = z k ω := by
          simp [u, hM]
        have hBu : B (u k ω) = B (M (z k ω, 0)) - B (M (A' (x k ω), 0)) := by
          have : (z k ω - A' (x k ω), (0 : Fin r → ℝ)) = (z k ω, 0) - (A' (x k ω), 0) := by
            ext <;> simp
          dsimp only [u]
          rw [this, map_sub, map_sub]
        unfold step
        rw [hB'u, hBu]
        have h1 : A (x k ω) - B (M (A' (x k ω), 0)) =
            x (k + 1) ω - B (M (z k ω, 0)) - w k ω • z k ω := by
          simpa [sub_eq_add_neg, add_assoc] using happly
        ext i
        have hi := congrFun h1 i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
        linarith
  refine ⟨x₁, u, hu, ?_⟩
  filter_upwards [htraj (N + 1) le_rfl, hx_end] with ω h1 h2
  exact h1.trans h2

lemma steers_add [MeasurableSpace Ω] {μ : Measure Ω}
    {w : ℕ → Ω → ℝ} {N : ℕ}
    {x₁ x₂ : Fin n → ℝ} {ξ₁ ξ₂ : Ω → Fin n → ℝ}
    (h1 : Steers A A' B B' w μ N x₁ ξ₁) (h2 : Steers A A' B B' w μ N x₂ ξ₂) :
    Steers A A' B B' w μ N (x₁ + x₂) (fun ω => ξ₁ ω + ξ₂ ω) := by
  rcases h1 with ⟨u₁, hu₁, hξ₁⟩
  rcases h2 with ⟨u₂, hu₂, hξ₂⟩
  refine ⟨fun k ω => u₁ k ω + u₂ k ω,
    fun k hk => ⟨(hu₁ k hk).1.add (hu₂ k hk).1, (hu₁ k hk).2.add (hu₂ k hk).2⟩, ?_⟩
  have htraj : ∀ k ω, traj A A' B B' w (x₁ + x₂) (fun k ω => u₁ k ω + u₂ k ω) k ω =
      traj A A' B B' w x₁ u₁ k ω + traj A A' B B' w x₂ u₂ k ω := by
    intro k
    induction k with
    | zero => intro ω; rfl
    | succ k ih =>
        intro ω
        simp only [traj, step, ih ω, map_add, smul_add]
        abel
  filter_upwards [hξ₁, hξ₂] with ω hω1 hω2
  rw [htraj N ω, hω1, hω2]

lemma Null_succ_eq_CC'D
    (hM : ∀ q v, B' (M (q, v)) = q)
    (hC : ∀ x, C.symm x = A x - B (M (A' x, 0))) (j : ℕ) :
    let C' : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
      -C.toLinearMap.comp (B.comp (M.toLinearMap.comp (LinearMap.inl ℝ (Fin n → ℝ) (Fin r → ℝ))))
    let D : (Fin r → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
      -C.toLinearMap.comp (B.comp (M.toLinearMap.comp (LinearMap.inr ℝ (Fin n → ℝ) (Fin r → ℝ))))
    Null A A' B B' (j + 1) =
      (Null A A' B B' j).map C.toLinearMap ⊔ (Null A A' B B' j).map C' ⊔ LinearMap.range D := by
  intro C' D
  ext x
  simp only [mem_Null_succ, Submodule.mem_sup]
  constructor
  · rintro ⟨u, h1, h2⟩
    obtain ⟨⟨q, v⟩, rfl⟩ := M.surjective u
    have hq : A' x + q ∈ Null A A' B B' j := by simpa [hM] using h2
    let z := A' x + q
    have hsplit : M (q, v) = M (z, 0) - M (A' x, 0) + M (0, v) := by
      have : (q, v) = (z, 0) - (A' x, 0) + (0, v) := by ext <;> simp [z]
      rw [this, map_add, map_sub]
    have hy : C.symm x + B (M (z, 0)) + B (M (0, v)) ∈ Null A A' B B' j := by
      have heq : A x + B (M (q, v)) = C.symm x + B (M (z, 0)) + B (M (0, v)) := by
        rw [hsplit, map_add, map_sub, hC x]; abel
      rwa [← heq]
    let y := C.symm x + B (M (z, 0)) + B (M (0, v))
    have hx : x = C y + C' z + D v := by
      have hCy : C y = x + C (B (M (z, 0))) + C (B (M (0, v))) := by
        simp [y, map_add]
      simp only [C', D, LinearMap.neg_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearMap.inl_apply, LinearMap.inr_apply]
      rw [hCy]; abel
    refine ⟨C y + C' z, ⟨C y, ⟨y, hy, rfl⟩, C' z, ⟨z, hq, rfl⟩, rfl⟩, D v, ⟨v, rfl⟩, hx.symm⟩
  · rintro ⟨_, ⟨_, ⟨y, hy, rfl⟩, _, ⟨z, hz, rfl⟩, rfl⟩, _, ⟨v, rfl⟩, rfl⟩
    let q := z - A' (C y + C' z + D v)
    refine ⟨M (q, v), ?_, ?_⟩
    · have hsplit : M (q, v) = M (z, 0) - M (A' (C y + C' z + D v), 0) + M (0, v) := by
        have : (q, v) = (z, 0) - (A' (C y + C' z + D v), 0) + (0, v) := by ext <;> simp [q]
        rw [this, map_add, map_sub]
      have heq : A (C y + C' z + D v) + B (M (q, v)) = y := by
        rw [hsplit, map_add B, map_sub B]
        have h1 : A (C y + C' z + D v) - B (M (A' (C y + C' z + D v), 0)) =
            C.symm (C y + C' z + D v) := (hC _).symm
        have h2 : C.symm (C y + C' z + D v) = y - B (M (z, 0)) - B (M (0, v)) := by
          simp only [C', D, map_add, map_neg, LinearEquiv.symm_apply_apply,
            LinearMap.neg_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
            LinearMap.inl_apply, LinearMap.inr_apply]
          abel
        ext i
        have hi1 := congrFun h1 i
        have hi2 := congrFun h2 i
        simp only [Pi.add_apply, Pi.sub_apply] at hi1 hi2 ⊢
        linarith
      change A (C y + C' z + D v) + B (M (q, v)) ∈ Null A A' B B' j
      rwa [heq]
    · simpa [hM, q] using hz

lemma Null_eq_iSup_wordMap
    (hM : ∀ q v, B' (M (q, v)) = q)
    (hC : ∀ x, C.symm x = A x - B (M (A' x, 0))) :
    let C' : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
      -C.toLinearMap.comp (B.comp (M.toLinearMap.comp (LinearMap.inl ℝ (Fin n → ℝ) (Fin r → ℝ))))
    let D : (Fin r → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
      -C.toLinearMap.comp (B.comp (M.toLinearMap.comp (LinearMap.inr ℝ (Fin n → ℝ) (Fin r → ℝ))))
    ∀ k, Null A A' B B' k =
      ⨆ (s : List Bool) (_ : s.length < k), LinearMap.range ((wordMap C.toLinearMap C' s).comp D) := by
  intro C' D k
  induction k with
  | zero =>
      simp [Null]
  | succ k ih =>
      rw [Null_succ_eq_CC'D A A' B B' M C hM hC k, ih]
      apply le_antisymm
      · refine sup_le (sup_le ?_ ?_) ?_
        · rw [Submodule.map_iSup]
          refine iSup_le fun s => ?_
          rw [Submodule.map_iSup]
          refine iSup_le fun hs => ?_
          rw [← LinearMap.range_comp]
          have hcomp : C.toLinearMap.comp ((wordMap C.toLinearMap C' s).comp D) =
              (wordMap C.toLinearMap C' (false :: s)).comp D := by
            simp [wordMap, LinearMap.comp_assoc]
          rw [hcomp]
          exact le_iSup₂_of_le (false :: s) (Nat.succ_lt_succ hs) le_rfl
        · rw [Submodule.map_iSup]
          refine iSup_le fun s => ?_
          rw [Submodule.map_iSup]
          refine iSup_le fun hs => ?_
          rw [← LinearMap.range_comp]
          have hcomp : C'.comp ((wordMap C.toLinearMap C' s).comp D) =
              (wordMap C.toLinearMap C' (true :: s)).comp D := by
            simp [wordMap, LinearMap.comp_assoc]
          rw [hcomp]
          exact le_iSup₂_of_le (true :: s) (Nat.succ_lt_succ hs) le_rfl
        · have hnil : D = (wordMap C.toLinearMap C' []).comp D := by simp [wordMap]
          rw [hnil]
          exact le_iSup₂_of_le ([] : List Bool) (Nat.zero_lt_succ k) le_rfl
      · refine iSup₂_le fun s hs => ?_
        cases s with
        | nil =>
            have hnil : (wordMap C.toLinearMap C' []).comp D = D := by simp [wordMap]
            rw [hnil]
            exact le_sup_right
        | cons b s =>
            cases b
            · have hlt : s.length < k := Nat.lt_of_succ_lt_succ hs
              have hle : LinearMap.range ((wordMap C.toLinearMap C' s).comp D) ≤
                  ⨆ (t : List Bool) (_ : t.length < k), LinearMap.range ((wordMap C.toLinearMap C' t).comp D) :=
                le_iSup₂_of_le s hlt le_rfl
              have hmap := Submodule.map_mono (f := C.toLinearMap) hle
              rw [← LinearMap.range_comp] at hmap
              have hcomp : (wordMap C.toLinearMap C' (false :: s)).comp D =
                  C.toLinearMap.comp ((wordMap C.toLinearMap C' s).comp D) := by
                simp [wordMap, LinearMap.comp_assoc]
              rw [hcomp]
              exact hmap.trans (le_sup_left.trans le_sup_left)
            · have hlt : s.length < k := Nat.lt_of_succ_lt_succ hs
              have hle : LinearMap.range ((wordMap C.toLinearMap C' s).comp D) ≤
                  ⨆ (t : List Bool) (_ : t.length < k), LinearMap.range ((wordMap C.toLinearMap C' t).comp D) :=
                le_iSup₂_of_le s hlt le_rfl
              have hmap := Submodule.map_mono (f := C') hle
              rw [← LinearMap.range_comp] at hmap
              have hcomp : (wordMap C.toLinearMap C' (true :: s)).comp D =
                  C'.comp ((wordMap C.toLinearMap C' s).comp D) := by
                simp [wordMap, LinearMap.comp_assoc]
              rw [hcomp]
              exact hmap.trans (le_sup_right.trans le_sup_left)

lemma reachSubspace_eq_Null_n
    (hM : ∀ q v, B' (M (q, v)) = q)
    (hC : ∀ x, C.symm x = A x - B (M (A' x, 0))) :
    let C' : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
      -C.toLinearMap.comp (B.comp (M.toLinearMap.comp (LinearMap.inl ℝ (Fin n → ℝ) (Fin r → ℝ))))
    let D : (Fin r → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
      -C.toLinearMap.comp (B.comp (M.toLinearMap.comp (LinearMap.inr ℝ (Fin n → ℝ) (Fin r → ℝ))))
    reachSubspace C.toLinearMap C' D = Null A A' B B' n := by
  intro C' D
  apply le_antisymm
  · refine iSup_le fun s => ?_
    have h1 : LinearMap.range ((wordMap C.toLinearMap C' s).comp D) ≤ Null A A' B B' (s.length + 1) := by
      rw [Null_eq_iSup_wordMap A A' B B' M C hM hC (s.length + 1)]
      exact le_iSup₂_of_le s (Nat.lt_succ_self _) le_rfl
    exact h1.trans (Null_le_Null_n A A' B B' (s.length + 1))
  · rw [Null_eq_iSup_wordMap A A' B B' M C hM hC n]
    exact iSup₂_le fun s _ => le_iSup_of_le s le_rfl

noncomputable def matWord (MC MC' : Matrix (Fin n) (Fin n) ℝ) :
    (i : ℕ) → Finset (Fin i) → Matrix (Fin n) (Fin n) ℝ
  | 0, _ => 1
  | i + 1, I =>
      if Fin.last i ∈ I then
        matWord MC MC' i (unliftFinset (I.erase (Fin.last i))) * MC'
      else
        matWord MC MC' i (unliftFinset I) * MC

lemma randProd_expand (MC MC' : Matrix (Fin n) (Fin n) ℝ) (w : ℕ → Ω → ℝ) :
    ∀ i ω, randProd MC MC' w i ω =
      ∑ I : Finset (Fin i), mon w I ω • matWord MC MC' i I
  | 0, ω => by
      have hdef : (default : Finset (Fin 0)) = ∅ := rfl
      simp [randProd, matWord, mon, hdef]
  | i + 1, ω => by
      rw [randProd, randProd_expand MC MC' w i ω, mul_add, mul_smul_comm,
        Finset.sum_mul, Finset.sum_mul, Finset.smul_sum]
      conv_rhs =>
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun I : Finset (Fin (i + 1)) => Fin.last i ∈ I), add_comm]
      congr 1
      · refine (Finset.sum_nbij' unliftFinset liftFinset ?_ ?_ ?_ ?_ ?_).symm
        · intro _ _; exact Finset.mem_univ _
        · intro J _; simp [last_not_mem_liftFinset]
        · intro I hI; exact liftFinset_unliftFinset (Finset.mem_filter.1 hI).2
        · intro J _; exact unliftFinset_liftFinset J
        · intro I hI
          have hnot := (Finset.mem_filter.1 hI).2
          rw [matWord, if_neg hnot, smul_mul_assoc, ← mon_liftFinset w (unliftFinset I),
            liftFinset_unliftFinset hnot]
      · refine (Finset.sum_nbij' (fun I => unliftFinset (I.erase (Fin.last i)))
          (fun J => insert (Fin.last i) (liftFinset J)) ?_ ?_ ?_ ?_ ?_).symm
        · intro _ _; exact Finset.mem_univ _
        · intro J _; simp
        · intro I hI; exact insert_last_liftFinset_unliftFinset (Finset.mem_filter.1 hI).2
        · intro J _; exact unliftFinset_erase_insert_last J
        · intro I hI
          have hmem := (Finset.mem_filter.1 hI).2
          rw [matWord, if_pos hmem, smul_mul_assoc, smul_smul,
            ← mon_insert_last w (unliftFinset (I.erase (Fin.last i))),
            insert_last_liftFinset_unliftFinset hmem]

lemma gramian_eq_det [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (C₁ C₂ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (D : (Fin r → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    {w : ℕ → Ω → ℝ}
    (hw : ∀ k, Measurable (w k)) (hind : iIndepFun w μ) (hlp : ∀ k, MemLp (w k) 2 μ)
    (hmean : ∀ k, ∫ ω, w k ω ∂μ = 0) (hvar : ∀ k, ∫ ω, (w k ω) ^ 2 ∂μ = 1)
    (N : ℕ) :
    let MC := LinearMap.toMatrix' C₁
    let MC' := LinearMap.toMatrix' C₂
    let MD := LinearMap.toMatrix' D
    Gramian C₁ C₂ D w μ N =
      ∑ i ∈ Finset.range (N + 1),
        ∑ I : Finset (Fin i),
          (matWord MC MC' i I * MD) * (matWord MC MC' i I * MD).transpose := by
  intro MC MC' MD
  ext a b
  simp only [Gramian, Matrix.of_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hexp : ∀ ω, (randProd MC MC' w i ω * MD * MD.transpose *
      (randProd MC MC' w i ω).transpose) a b =
      ∑ I : Finset (Fin i), ∑ J : Finset (Fin i),
        (mon w I ω * mon w J ω) *
          ((matWord MC MC' i I * MD) * (matWord MC MC' i J * MD).transpose) a b := by
    intro ω
    rw [randProd_expand MC MC' w i ω]
    have hmul : (∑ I : Finset (Fin i), mon w I ω • matWord MC MC' i I) * MD * MD.transpose *
        (∑ J : Finset (Fin i), mon w J ω • matWord MC MC' i J).transpose =
        ∑ I : Finset (Fin i), ∑ J : Finset (Fin i),
          (mon w I ω * mon w J ω) •
            ((matWord MC MC' i I * MD) * (matWord MC MC' i J * MD).transpose) := by
      simp only [Matrix.transpose_sum, Matrix.transpose_smul, Finset.sum_mul, Finset.mul_sum,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.transpose_mul, Matrix.mul_assoc, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
      rw [mul_comm (mon w J ω) (mon w I ω)]
    have hmul_ab := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M a b) hmul
    rw [hmul_ab]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hexp_fn : (fun ω => (randProd MC MC' w i ω * MD * MD.transpose *
      (randProd MC MC' w i ω).transpose) a b) =
      fun ω => ∑ I : Finset (Fin i), ∑ J : Finset (Fin i),
        (mon w I ω * mon w J ω) *
          ((matWord MC MC' i I * MD) * (matWord MC MC' i J * MD).transpose) a b :=
    funext hexp
  change ∫ ω, (randProd MC MC' w i ω * MD * MD.transpose *
      (randProd MC MC' w i ω).transpose) a b ∂μ = _
  rw [hexp_fn]
  rw [integral_finset_sum]
  · refine Finset.sum_congr rfl fun I _ => ?_
    rw [integral_finset_sum]
    · simp_rw [integral_mul_const, integral_mon_mul_mon hw hind hmean hvar]
      simp
    · intro J _
      exact ((memLp_mon hw hind hlp I).integrable_mul (memLp_mon hw hind hlp J)).mul_const _
  · intro I _
    exact integrable_finset_sum _ fun J _ =>
      ((memLp_mon hw hind hlp I).integrable_mul (memLp_mon hw hind hlp J)).mul_const _

noncomputable def finsetToList : (i : ℕ) → Finset (Fin i) → List Bool
  | 0, _ => []
  | i + 1, I =>
      if Fin.last i ∈ I then
        true :: finsetToList i (unliftFinset (I.erase (Fin.last i)))
      else
        false :: finsetToList i (unliftFinset I)

lemma matWord_eq_toMatrix_wordMap_rev (C₁ C₂ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) :
    ∀ (i : ℕ) (I : Finset (Fin i)),
      matWord (LinearMap.toMatrix' C₁) (LinearMap.toMatrix' C₂) i I =
        LinearMap.toMatrix' (wordMap C₁ C₂ (finsetToList i I).reverse) := by
  intro i
  induction i with
  | zero =>
      intro I
      simp [matWord, finsetToList, wordMap]
  | succ i ih =>
      intro I
      have hcomp : ∀ (s : List Bool) (b : Bool),
          wordMap C₁ C₂ (s ++ [b]) = (wordMap C₁ C₂ s).comp (if b then C₂ else C₁) := by
        intro s b
        induction s with
        | nil => cases b <;> simp [wordMap]
        | cons a s ihs =>
            cases a <;> simp [wordMap, ihs, LinearMap.comp_assoc]
      by_cases hlast : Fin.last i ∈ I
      · simp only [matWord, finsetToList, hlast, ↓reduceIte, List.reverse_cons]
        rw [hcomp, if_pos rfl, LinearMap.toMatrix'_comp, ih]
      · simp only [matWord, finsetToList, hlast, ↓reduceIte, List.reverse_cons]
        rw [hcomp, if_neg Bool.false_ne_true, LinearMap.toMatrix'_comp, ih]

lemma finsetToList_length : ∀ (i : ℕ) (I : Finset (Fin i)), (finsetToList i I).length = i
  | 0, _ => rfl
  | i + 1, I => by
      simp only [finsetToList]
      split_ifs <;> simp [finsetToList_length i]

lemma exists_finset_finsetToList :
    ∀ s : List Bool, ∃ I : Finset (Fin s.length), finsetToList s.length I = s := by
  intro s
  induction s with
  | nil => exact ⟨∅, rfl⟩
  | cons b s ih =>
      obtain ⟨I, hI⟩ := ih
      cases b
      · refine ⟨liftFinset I, ?_⟩
        simp [finsetToList, last_not_mem_liftFinset, unliftFinset_liftFinset, hI]
      · refine ⟨insert (Fin.last s.length) (liftFinset I), ?_⟩
        change (if Fin.last s.length ∈ insert (Fin.last s.length) (liftFinset I) then
          true :: finsetToList s.length (unliftFinset ((insert (Fin.last s.length) (liftFinset I)).erase (Fin.last s.length)))
          else _) = true :: s
        rw [if_pos (Finset.mem_insert_self _ _), unliftFinset_erase_insert_last, hI]

lemma gramian_isUnit_iff_Null [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hM : ∀ q v, B' (M (q, v)) = q)
    (hC : ∀ x, C.symm x = A x - B (M (A' x, 0)))
    {w : ℕ → Ω → ℝ}
    (hw : ∀ k, Measurable (w k)) (hind : iIndepFun w μ) (hlp : ∀ k, MemLp (w k) 2 μ)
    (hmean : ∀ k, ∫ ω, w k ω ∂μ = 0) (hvar : ∀ k, ∫ ω, (w k ω) ^ 2 ∂μ = 1)
    (N : ℕ) :
    let C' : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
      -C.toLinearMap.comp (B.comp (M.toLinearMap.comp (LinearMap.inl ℝ (Fin n → ℝ) (Fin r → ℝ))))
    let D : (Fin r → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
      -C.toLinearMap.comp (B.comp (M.toLinearMap.comp (LinearMap.inr ℝ (Fin n → ℝ) (Fin r → ℝ))))
    IsUnit (Gramian C.toLinearMap C' D w μ N) ↔ Null A A' B B' (N + 1) = ⊤ := by
  intro C' D
  let G := Gramian C.toLinearMap C' D w μ N
  have hG := gramian_eq_det C.toLinearMap C' D hw hind hlp hmean hvar N
  let MC := LinearMap.toMatrix' C.toLinearMap
  let MC' := LinearMap.toMatrix' C'
  let MD := LinearMap.toMatrix' D
  have hquad : ∀ η : Fin n → ℝ,
      dotProduct η (G *ᵥ η) =
        ∑ i ∈ Finset.range (N + 1), ∑ I : Finset (Fin i),
          ∑ j : Fin r, ((matWord MC MC' i I * MD).transpose *ᵥ η) j ^ 2 := by
    intro η
    rw [show G = _ from hG]
    simp only [Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun I _ => ?_
    let Q := matWord MC MC' i I * MD
    have h1 : dotProduct η ((Q * Q.transpose) *ᵥ η) =
        dotProduct (Q.transpose *ᵥ η) (Q.transpose *ᵥ η) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [h1]
    simp only [dotProduct, sq, Q]
  have hker : ∀ η : Fin n → ℝ,
      G *ᵥ η = 0 ↔ ∀ y ∈ Null A A' B B' (N + 1), dotProduct η y = 0 := by
    intro η
    rw [Null_eq_iSup_wordMap A A' B B' M C hM hC (N + 1)]
    constructor
    · intro hG0 y hy
      have hq0 : dotProduct η (G *ᵥ η) = 0 := by rw [hG0, dotProduct_zero]
      rw [hquad η] at hq0
      have hall0 : ∀ i ∈ Finset.range (N + 1), ∀ I : Finset (Fin i), ∀ j : Fin r,
          ((matWord MC MC' i I * MD).transpose *ᵥ η) j = 0 := by
        intro i hi I j
        have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
          Finset.sum_nonneg fun I _ => Finset.sum_nonneg fun j _ => sq_nonneg _).1 hq0 i hi
        have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun I _ =>
          Finset.sum_nonneg fun j _ => sq_nonneg _).1 h1 I (Finset.mem_univ I)
        have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).1 h2 j (Finset.mem_univ j)
        exact sq_eq_zero_iff.mp h3
      let φ : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
        { toFun := fun y => dotProduct η y
          map_add' := fun a b => dotProduct_add η a b
          map_smul' := fun r a => by simp [dotProduct_smul] }
      have hle : (⨆ (s : List Bool) (_ : s.length < N + 1),
          LinearMap.range ((wordMap C.toLinearMap C' s).comp D)) ≤ LinearMap.ker φ := by
        refine iSup₂_le fun s hs => ?_
        rintro _ ⟨v, rfl⟩
        rw [LinearMap.mem_ker]
        obtain ⟨I, hI⟩ := exists_finset_finsetToList s.reverse
        have hrev : (finsetToList s.reverse.length I).reverse = s := by
          rw [hI, List.reverse_reverse]
        have hlen : s.reverse.length ∈ Finset.range (N + 1) := by
          simp [hs]
        have hmat : matWord MC MC' s.reverse.length I * MD =
            LinearMap.toMatrix' ((wordMap C.toLinearMap C' s).comp D) := by
          rw [matWord_eq_toMatrix_wordMap_rev, hrev, LinearMap.toMatrix'_comp]
        change dotProduct η (((wordMap C.toLinearMap C' s).comp D) v) = 0
        rw [← LinearMap.toMatrix'_mulVec, ← hmat, Matrix.dotProduct_mulVec,
          ← Matrix.mulVec_transpose]
        have hv0 : (matWord MC MC' s.reverse.length I * MD).transpose *ᵥ η = 0 :=
          funext fun j => hall0 s.reverse.length hlen I j
        rw [hv0, zero_dotProduct]
      exact hle hy
    · intro horth
      have hq0 : dotProduct η (G *ᵥ η) = 0 := by
        rw [hquad η]
        refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun I _ =>
          Finset.sum_eq_zero fun j _ => ?_
        have hi' : i < N + 1 := Finset.mem_range.1 hi
        let s := (finsetToList i I).reverse
        have hs : s.length < N + 1 := by simp [s, finsetToList_length, hi']
        have hmat : matWord MC MC' i I * MD =
            LinearMap.toMatrix' ((wordMap C.toLinearMap C' s).comp D) := by
          rw [matWord_eq_toMatrix_wordMap_rev, LinearMap.toMatrix'_comp]
        have hval : ((matWord MC MC' i I * MD).transpose *ᵥ η) j =
            dotProduct η (((wordMap C.toLinearMap C' s).comp D) (Pi.single j 1)) := by
          rw [← LinearMap.toMatrix'_mulVec, ← hmat, Matrix.dotProduct_mulVec,
            ← Matrix.mulVec_transpose, dotProduct_single, mul_one]
        rw [hval, horth _ (Submodule.mem_iSup_of_mem s (Submodule.mem_iSup_of_mem hs ⟨Pi.single j 1, rfl⟩)),
          zero_pow two_ne_zero]
      rw [hquad η] at hq0
      have hall0 : ∀ i ∈ Finset.range (N + 1), ∀ I : Finset (Fin i),
          (matWord MC MC' i I * MD).transpose *ᵥ η = 0 := by
        intro i hi I
        ext j
        have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
          Finset.sum_nonneg fun I _ => Finset.sum_nonneg fun j _ => sq_nonneg _).1 hq0 i hi
        have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun I _ =>
          Finset.sum_nonneg fun j _ => sq_nonneg _).1 h1 I (Finset.mem_univ I)
        have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).1 h2 j (Finset.mem_univ j)
        exact sq_eq_zero_iff.mp h3
      rw [show G = _ from hG]
      simp only [Matrix.sum_mulVec]
      refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun I _ => ?_
      rw [← Matrix.mulVec_mulVec, hall0 i hi I, Matrix.mulVec_zero]
  rw [← Matrix.mulVec_injective_iff_isUnit]
  constructor
  · intro hinj
    by_contra hntop
    have hlt : Module.finrank ℝ (Null A A' B B' (N + 1)) < n := by
      have hle : Module.finrank ℝ (Null A A' B B' (N + 1)) ≤ n := by
        calc Module.finrank ℝ (Null A A' B B' (N + 1))
            ≤ Module.finrank ℝ (Fin n → ℝ) := Submodule.finrank_le _
          _ = n := by simp
      refine lt_of_le_of_ne hle fun heq => hntop ?_
      exact Submodule.eq_top_of_finrank_eq (by simpa using heq)
    let ev : (Fin n → ℝ) →ₗ[ℝ] (Null A A' B B' (N + 1) →ₗ[ℝ] ℝ) :=
      { toFun := fun η =>
          { toFun := fun y => dotProduct η y.1
            map_add' := fun a b => dotProduct_add η a.1 b.1
            map_smul' := fun r a => by simp [dotProduct_smul] }
        map_add' := fun a b => by ext y; exact add_dotProduct a b y.1
        map_smul' := fun r a => by ext y; simp [smul_dotProduct] }
    have hker_ne : LinearMap.ker ev ≠ ⊥ := by
      intro hbot
      have hle := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.1 hbot)
      have hfr : Module.finrank ℝ (Null A A' B B' (N + 1) →ₗ[ℝ] ℝ) =
          Module.finrank ℝ (Null A A' B B' (N + 1)) := by
        simp [Module.finrank_linearMap]
      rw [hfr, Module.finrank_fin_fun] at hle
      omega
    obtain ⟨η, hη_ker, hη_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    have hGη : G *ᵥ η = 0 := (hker η).2 fun y hy => by
      have := LinearMap.congr_fun (LinearMap.mem_ker.1 hη_ker) ⟨y, hy⟩
      simpa [ev] using this
    exact hη_ne (hinj (hGη.trans (Matrix.mulVec_zero G).symm))
  · intro htop η₁ η₂ heq
    have hsub : G *ᵥ (η₁ - η₂) = 0 := by rw [Matrix.mulVec_sub, heq, sub_self]
    have horth := (hker (η₁ - η₂)).1 hsub
    have h0 : dotProduct (η₁ - η₂) (η₁ - η₂) = 0 := horth (η₁ - η₂) (by rw [htop]; trivial)
    have hsq : ∑ i : Fin n, (η₁ - η₂) i ^ 2 = 0 := by simpa [dotProduct, sq] using h0
    have hzero : η₁ - η₂ = 0 := funext fun i =>
      sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).1 hsq i (Finset.mem_univ i))
    exact sub_eq_zero.mp hzero

end XuZhangTheorem3

theorem main_proof :
    ∀ (n m : ℕ)
      (A A' : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
      (B B' : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ))
      (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ]
      (w : ℕ → Ω → ℝ),
      (∀ k, Measurable (w k)) →
      ProbabilityTheory.iIndepFun w μ →
      (∀ k, MemLp (w k) 2 μ) →
      (∀ k, ∫ ω, w k ω ∂μ = 0) →
      (∀ k, ∫ ω, (w k ω) ^ 2 ∂μ = 1) →
      (∀ N x₀, Steers A A' B B' w μ N x₀ (fun _ => 0) ↔ x₀ ∈ Null A A' B B' N) ∧
      ((∀ x₀, ∃ N > 0, Steers A A' B B' w μ N x₀ (fun _ => 0)) ↔ Null A A' B B' n = ⊤) ∧
      (∀ N, (∀ x₀ ξ, IsMultilinear w μ (N + 1) ξ → Steers A A' B B' w μ (N + 1) x₀ ξ) ↔
        LinearMap.range (B.prod B') ⊔ (Null A A' B B' N).prod (Null A A' B B' N) = ⊤ ∧
        (N = 0 ∨ LinearMap.range ((A.coprod B).prod (A'.coprod B')) = ⊤)) ∧
      ((∃ N, ∀ x₀ ξ, IsMultilinear w μ (N + 1) ξ → Steers A A' B B' w μ (N + 1) x₀ ξ) ↔
        Null A A' B B' n = ⊤ ∧ LinearMap.range ((A.coprod B).prod (A'.coprod B')) = ⊤) ∧
      (∀ N, (∀ x₀ ξ, StronglyMeasurable[filtration w (N + 1)] ξ →
          MemLp ξ 2 μ → Steers A A' B B' w μ (N + 1) x₀ ξ) ↔
        LinearMap.range (B.prod B') ⊔ (Null A A' B B' N).prod (Null A A' B B' N) = ⊤ ∧
        (N = 0 ∨ LinearMap.range ((A.coprod B).prod (A'.coprod B')) = ⊤) ∧
        (∀ k ≤ N, IsTwoValued μ (w k) ∨ Null A A' B B' (N - k) = ⊤)) ∧
      (∀ (r : ℕ)
        (M : ((Fin n → ℝ) × (Fin r → ℝ)) ≃ₗ[ℝ] (Fin m → ℝ))
        (hM : ∀ q v, B' (M (q, v)) = q)
        (C : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ))
        (hC : ∀ x, C.symm x = A x - B (M (A' x, 0))),
        let C' : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
          -C.toLinearMap.comp (B.comp (M.toLinearMap.comp (LinearMap.inl ℝ (Fin n → ℝ) (Fin r → ℝ))))
        let D : (Fin r → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
          -C.toLinearMap.comp (B.comp (M.toLinearMap.comp (LinearMap.inr ℝ (Fin n → ℝ) (Fin r → ℝ))))
        (∀ N ξ, IsMultilinear w μ (N + 1) ξ → InTerminalSet C.toLinearMap C' w μ N ξ) ∧
        ((∀ x₀, ∃ N > 0, Steers A A' B B' w μ N x₀ (fun _ => 0)) ↔
          ∀ N, n ≤ N + 1 → ∀ x₀ ξ, InTerminalSet C.toLinearMap C' w μ N ξ →
            Steers A A' B B' w μ (N + 1) x₀ ξ) ∧
        ((∀ x₀, ∃ N > 0, Steers A A' B B' w μ N x₀ (fun _ => 0)) ↔
          ∃ N, ∀ x₀ ξ, InTerminalSet C.toLinearMap C' w μ N ξ →
            Steers A A' B B' w μ (N + 1) x₀ ξ) ∧
        ((∀ x₀, ∃ N > 0, Steers A A' B B' w μ N x₀ (fun _ => 0)) ↔
          ∃ N, IsUnit (Gramian C.toLinearMap C' D w μ N)) ∧
        ((∀ x₀, ∃ N > 0, Steers A A' B B' w μ N x₀ (fun _ => 0)) ↔
          Module.finrank ℝ (reachSubspace C.toLinearMap C' D) = n)) := by
  intro n m A A' B B' Ω _ μ _ w hw hind hlp hmean hvar
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact steers_null_iff A A' B B' w hw hind hlp hmean hvar
  · exact variable_horizon_null_iff A A' B B' w hw hind hlp hmean hvar
  · exact multilinear_fixed_iff A A' B B' hw hind hlp hmean hvar
  · exact multilinear_var_iff A A' B B' hw hind hlp hmean hvar
  · exact fullL2_iff A A' B B' hw hind hlp hmean hvar
  · intro r M hM C hC
    dsimp only
    let C' : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
      -C.toLinearMap.comp (B.comp (M.toLinearMap.comp (LinearMap.inl ℝ (Fin n → ℝ) (Fin r → ℝ))))
    let D : (Fin r → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
      -C.toLinearMap.comp (B.comp (M.toLinearMap.comp (LinearMap.inr ℝ (Fin n → ℝ) (Fin r → ℝ))))
    have hnull_var := variable_horizon_null_iff A A' B B' w hw hind hlp hmean hvar
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact isMultilinear_inTerminalSet C hw hind hlp C'
    · rw [hnull_var]
      constructor
      · intro htop N hN x₀ ξ hξ
        obtain ⟨x₁, hsteer1⟩ := steers_of_inTerminalSet A A' B B' M C hM hC N ξ hξ
        have hNullN1 : Null A A' B B' (N + 1) = ⊤ := by
          have hle := Null_mono A A' B B' hN
          rw [htop] at hle
          exact top_unique hle
        have hsteer0 : Steers A A' B B' w μ (N + 1) (x₀ - x₁) (fun _ => 0) := by
          rw [steers_null_iff A A' B B' w hw hind hlp hmean hvar, hNullN1]
          trivial
        have hsum := steers_add A A' B B' hsteer0 hsteer1
        simpa [sub_add_cancel, zero_add] using hsum
      · intro hall
        have h0 := hall n (Nat.le_succ n)
        rw [Submodule.eq_top_iff']
        intro x₀
        have hst := h0 x₀ (fun _ => 0) (zero_inTerminalSet C C' n)
        have hx := (steers_null_iff A A' B B' w hw hind hlp hmean hvar (n + 1) x₀).1 hst
        exact Null_le_Null_n A A' B B' (n + 1) hx
    · rw [hnull_var]
      constructor
      · intro htop
        refine ⟨n, fun x₀ ξ hξ => ?_⟩
        obtain ⟨x₁, hsteer1⟩ := steers_of_inTerminalSet A A' B B' M C hM hC n ξ hξ
        have hNullN1 : Null A A' B B' (n + 1) = ⊤ := by
          have hle := Null_mono A A' B B' (Nat.le_succ n)
          rw [htop] at hle
          exact top_unique hle
        have hsteer0 : Steers A A' B B' w μ (n + 1) (x₀ - x₁) (fun _ => 0) := by
          rw [steers_null_iff A A' B B' w hw hind hlp hmean hvar, hNullN1]
          trivial
        have hsum := steers_add A A' B B' hsteer0 hsteer1
        simpa [sub_add_cancel, zero_add] using hsum
      · rintro ⟨N, hN⟩
        rw [Submodule.eq_top_iff']
        intro x₀
        have hst := hN x₀ (fun _ => 0) (zero_inTerminalSet C C' N)
        have hx := (steers_null_iff A A' B B' w hw hind hlp hmean hvar (N + 1) x₀).1 hst
        exact Null_le_Null_n A A' B B' (N + 1) hx
    · rw [hnull_var]
      simp_rw [gramian_isUnit_iff_Null A A' B B' M C hM hC hw hind hlp hmean hvar]
      constructor
      · intro htop
        refine ⟨n, ?_⟩
        have hle := Null_mono A A' B B' (Nat.le_succ n)
        rw [htop] at hle
        exact top_unique hle
      · rintro ⟨N, hN⟩
        have hle := Null_le_Null_n A A' B B' (N + 1)
        rw [hN] at hle
        exact top_unique hle
    · rw [hnull_var, reachSubspace_eq_Null_n A A' B B' M C hM hC]
      constructor
      · intro htop
        rw [htop]
        simp
      · intro hfr
        exact Submodule.eq_top_of_finrank_eq (by simpa using hfr)

end OMA.P_arxiv_2312_17577_c3

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_17577_c3.main :=
  OMA.P_arxiv_2312_17577_c3.main_proof
