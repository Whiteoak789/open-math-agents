import OMAStatements.S_arxiv_2201_09002_c2
-- Problem: arxiv-2201.09002-c2
-- Upstream: open-math-agents statements/arxiv-2201.09002-c2.lean (declaration OMA.S_arxiv_2201_09002_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Write mat a b = !![a, e b; b, a]; det = a^2 - e b^2 is nonzero for (a,b) != 0 as e is a nonsquare, so these matrices are units, and mat a b * mat c d = mat (ac + e bd) (ad + bc) (commutative), giving closure; the map (a,b) -> mat a b is injective, so ncard = l^2 - 1. Cyclicity: the matrices mat a b form a commutative subring T in which every nonzero element is invertible, so T is a finite integral domain and its unit group is cyclic (Mathlib instance); a generator gives g. Normalizer: conjugating M0 = mat 0 1 gives mat a b with the same trace (so a = 0, l odd) and determinant (b = +-1); comparing entries of X N = N M0 shows N = mat p r or N = J mat p (-r). Conversely Cns elements commute and J mat a b conjugates mat c d to mat c (-d). Closure of CnsPlus uses (MN)^-1 = N^-1 M^-1; the count uses disjointness of Cns and J Cns and injectivity of left multiplication by J.
-/
namespace OMA.S_arxiv_2201_09002_c2

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- `!![a, ε b; b, a]` -/
def mat (ε a b : ZMod ℓ) : Matrix (Fin 2) (Fin 2) (ZMod ℓ) := !![a, ε * b; b, a]

/-- `diag(1, -1)` -/
def J : Matrix (Fin 2) (Fin 2) (ZMod ℓ) := !![(1 : ZMod ℓ), 0; 0, -1]

theorem mat_mul (ε a b c d : ZMod ℓ) :
    mat ε a b * mat ε c d = mat ε (a * c + ε * b * d) (a * d + b * c) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem mat_comm (ε a b c d : ZMod ℓ) : mat ε a b * mat ε c d = mat ε c d * mat ε a b := by
  rw [mat_mul, mat_mul]; congr 1 <;> ring

theorem mat_det (ε a b : ZMod ℓ) : (mat ε a b).det = a * a - ε * b * b := by
  simp [mat, Matrix.det_fin_two_of]

theorem mat_inj {ε a b c d : ZMod ℓ} (h : mat ε a b = mat ε c d) : a = c ∧ b = d := by
  have h1 := congrFun (congrFun h 0) 0
  have h2 := congrFun (congrFun h 1) 0
  simp [mat] at h1 h2
  exact ⟨h1, h2⟩

theorem mat_J (ε c d : ZMod ℓ) : mat ε c (-d) * J = J * mat ε c d := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat, J, Matrix.mul_apply, Fin.sum_univ_two]

theorem J_mul_J : (J : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) * J = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two]

theorem isUnit_J : IsUnit (J : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) := by
  rw [Matrix.isUnit_iff_isUnit_det]; simp [J, Matrix.det_fin_two_of]

theorem eps_ne {ε : ZMod ℓ} (hε : ¬ IsSquare ε) : ε ≠ 0 := fun h => hε ⟨0, by simp [h]⟩

theorem two_ne {ε : ZMod ℓ} (hε : ¬ IsSquare ε) : (2 : ZMod ℓ) ≠ 0 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod ℓ) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h2
  have hl : ℓ = 2 := (Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).mp h2
  subst hl
  exact hε ⟨ε, by fin_cases ε <;> rfl⟩

theorem det_ne {ε a b : ZMod ℓ} (hε : ¬ IsSquare ε) (hab : (a, b) ≠ (0, 0)) :
    a * a - ε * b * b ≠ 0 := by
  intro h
  by_cases hb : b = 0
  · subst hb
    apply hab
    have : a * a = 0 := by simpa using h
    simp [mul_self_eq_zero.mp this]
  · apply hε
    refine ⟨a / b, ?_⟩
    rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hb hb)]
    linear_combination -h

theorem pair_ne_of_det {ε a b : ZMod ℓ} (h : a * a - ε * b * b ≠ 0) : (a, b) ≠ (0, 0) := by
  intro h'
  simp only [Prod.mk.injEq] at h'
  obtain ⟨rfl, rfl⟩ := h'
  simp at h

theorem isUnit_mat {ε a b : ZMod ℓ} (hε : ¬ IsSquare ε) (hab : (a, b) ≠ (0, 0)) :
    IsUnit (mat ε a b) := by
  rw [Matrix.isUnit_iff_isUnit_det, mat_det]
  exact isUnit_iff_ne_zero.mpr (det_ne hε hab)

theorem conj_eq {N M X : Matrix (Fin 2) (Fin 2) (ZMod ℓ)} (hN : IsUnit N) (h : N * M = X * N) :
    N * M * N⁻¹ = X := by
  have hd : IsUnit N.det := (Matrix.isUnit_iff_isUnit_det N).mp hN
  rw [h, mul_assoc, Matrix.mul_nonsing_inv _ hd, mul_one]

theorem cnsPlus_eq {ε : ZMod ℓ} (hε : ¬ IsSquare ε) :
    CnsPlus ℓ ε = Cns ℓ ε ∪ (fun M => !![(1 : ZMod ℓ), 0; 0, -1] * M) '' Cns ℓ ε := by
  ext N
  constructor
  · rintro ⟨hN, hconj⟩
    have hd : IsUnit N.det := (Matrix.isUnit_iff_isUnit_det N).mp hN
    have hN0 : N.det ≠ 0 := hd.ne_zero
    have hM0 : mat ε 0 1 ∈ Cns ℓ ε := ⟨0, 1, by simp, rfl⟩
    obtain ⟨a, b, hab, hX⟩ := hconj _ hM0
    change _ = mat ε a b at hX
    have hXN : mat ε a b * N = N * mat ε 0 1 := by
      rw [← hX, mul_assoc, Matrix.nonsing_inv_mul _ hd, mul_one]
    have htr : (mat ε a b).trace = (mat ε 0 1).trace := by
      rw [← hX, Matrix.trace_mul_comm, ← mul_assoc, Matrix.nonsing_inv_mul _ hd, one_mul]
    simp only [mat, Matrix.trace_fin_two_of] at htr
    have ha : a = 0 := by
      have : (2 : ZMod ℓ) * a = 0 := by linear_combination htr
      exact (mul_eq_zero.mp this).resolve_left (two_ne hε)
    subst ha
    have hdet := congrArg Matrix.det hXN
    rw [Matrix.det_mul, Matrix.det_mul, mul_comm] at hdet
    have hdet' := mul_left_cancel₀ hN0 hdet
    rw [mat_det, mat_det] at hdet'
    have hb : b * b = 1 := by
      have : ε * (b * b - 1) = 0 := by linear_combination -hdet'
      have := (mul_eq_zero.mp this).resolve_left (eps_ne hε)
      linear_combination this
    have e := fun i j => congrFun (congrFun hXN i) j
    have e00 := e 0 0
    have e01 := e 0 1
    have e10 := e 1 0
    have e11 := e 1 1
    simp [mat, Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e10 e11
    have hdN := Matrix.det_fin_two N
    rcases mul_self_eq_one_iff.mp hb with rfl | rfl
    · left
      refine ⟨N 0 0, N 1 0, ?_, ?_⟩
      · intro h0
        simp only [Prod.mk.injEq] at h0
        apply hN0
        rw [hdN, ← e00, ← e10, h0.1, h0.2]; ring
      · ext i j; fin_cases i <;> fin_cases j <;> simp <;> first | linear_combination e00 | linear_combination -e00 | linear_combination e10 | linear_combination -e10
    · right
      refine ⟨mat ε (N 0 0) (-(N 1 0)), ⟨N 0 0, -(N 1 0), ?_, rfl⟩, ?_⟩
      · intro h0
        simp only [Prod.mk.injEq, neg_eq_zero] at h0
        apply hN0
        rw [hdN, ← e00, ← e10, h0.1, h0.2]; ring
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [mat, Matrix.mul_apply, Fin.sum_univ_two] <;> first | linear_combination e00 | linear_combination -e00 | linear_combination e10 | linear_combination -e10
  · rintro (⟨a, b, hab, rfl⟩ | ⟨_, ⟨a, b, hab, rfl⟩, rfl⟩)
    · refine ⟨isUnit_mat hε hab, ?_⟩
      rintro _ ⟨c, d, hcd, rfl⟩
      refine ⟨c, d, hcd, ?_⟩
      exact conj_eq (isUnit_mat hε hab) (mat_comm ε a b c d)
    · have hU : IsUnit (J * mat ε a b) := isUnit_J.mul (isUnit_mat hε hab)
      refine ⟨hU, ?_⟩
      rintro _ ⟨c, d, hcd, rfl⟩
      refine ⟨c, -d, ?_, ?_⟩
      · simpa only [ne_eq, Prod.mk.injEq, neg_eq_zero] using hcd
      · apply conj_eq hU
        change J * mat ε a b * mat ε c d = mat ε c (-d) * (J * mat ε a b)
        rw [← mul_assoc, mat_J, mul_assoc, mul_assoc, mat_comm]

/-- The subring of matrices `!![a, ε b; b, a]`. -/
def T (ε : ZMod ℓ) : Subring (Matrix (Fin 2) (Fin 2) (ZMod ℓ)) where
  carrier := {M | ∃ a b, M = mat ε a b}
  mul_mem' := by rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩; exact ⟨_, _, mat_mul ε a b c d⟩
  one_mem' := ⟨1, 0, by ext i j; fin_cases i <;> fin_cases j <;> simp [mat]⟩
  add_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    exact ⟨a + c, b + d, by ext i j; fin_cases i <;> fin_cases j <;> simp [mat] <;> ring⟩
  zero_mem' := ⟨0, 0, by ext i j; fin_cases i <;> fin_cases j <;> simp [mat]⟩
  neg_mem' := by
    rintro _ ⟨a, b, rfl⟩
    exact ⟨-a, -b, by ext i j; fin_cases i <;> fin_cases j <;> simp [mat]⟩

theorem cyclic_part {ε : ZMod ℓ} (hε : ¬ IsSquare ε) :
    ∃ g ∈ Cns ℓ ε, ∀ M ∈ Cns ℓ ε, ∃ k : ℕ, M = g ^ k := by
  let _ : CommRing (T ε) :=
    { (T ε).toRing with
      mul_comm := by
        rintro ⟨x, a, b, rfl⟩ ⟨y, c, d, rfl⟩
        exact Subtype.ext (mat_comm ε a b c d) }
  have hval0 : ∀ x : T ε, (x : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) = 0 → x = 0 :=
    fun x h => Subtype.ext h
  have hunitval : ∀ x : T ε, x ≠ 0 → IsUnit (x : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) := by
    rintro ⟨x, a, b, rfl⟩ hx
    apply isUnit_mat hε
    intro h0
    simp only [Prod.mk.injEq] at h0
    obtain ⟨rfl, rfl⟩ := h0
    apply hx
    apply Subtype.ext
    ext i j; fin_cases i <;> fin_cases j <;> simp [mat]
  haveI : NoZeroDivisors (T ε) := by
    constructor
    intro x y hxy
    by_contra h
    push_neg at h
    apply h.2
    apply hval0
    have : (x : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) * y = 0 := congrArg Subtype.val hxy
    exact (hunitval x h.1).mul_right_eq_zero.mp this
  haveI : Nontrivial (T ε) := ⟨⟨0, 1, fun h => by
    have := congrArg Subtype.val h
    exact zero_ne_one this⟩⟩
  haveI : IsDomain (T ε) := NoZeroDivisors.to_isDomain _
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (T ε)ˣ)
  have hpow : ∀ (x : T ε) (k : ℕ),
      ((x ^ k : T ε) : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) = (x : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) ^ k := by
    intro x k
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, pow_succ, ← ih]; rfl
  refine ⟨((g : T ε) : Matrix (Fin 2) (Fin 2) (ZMod ℓ)), ?_, ?_⟩
  · obtain ⟨a, b, hab⟩ := (g : T ε).2
    refine ⟨a, b, ?_, hab⟩
    intro h0
    simp only [Prod.mk.injEq] at h0
    obtain ⟨rfl, rfl⟩ := h0
    apply g.ne_zero
    apply hval0
    rw [hab]
    ext i j; fin_cases i <;> fin_cases j <;> simp [mat]
  · rintro M ⟨a, b, hab, rfl⟩
    have hδ := det_ne hε hab
    let m : T ε := ⟨mat ε a b, a, b, rfl⟩
    let m' : T ε := ⟨mat ε (a * (a * a - ε * b * b)⁻¹) (-b * (a * a - ε * b * b)⁻¹), _, _, rfl⟩
    have hmm : m * m' = 1 := by
      apply Subtype.ext
      show mat ε a b * mat ε (a * (a * a - ε * b * b)⁻¹) (-b * (a * a - ε * b * b)⁻¹) = 1
      have e1 : a * (a * (a * a - ε * b * b)⁻¹) + ε * b * (-b * (a * a - ε * b * b)⁻¹) = 1 := by
        rw [← mul_inv_cancel₀ hδ]; ring
      have e2 : a * (-b * (a * a - ε * b * b)⁻¹) + b * (a * (a * a - ε * b * b)⁻¹) = 0 := by ring
      rw [mat_mul, e1, e2]
      ext i j; fin_cases i <;> fin_cases j <;> simp [mat]
    obtain ⟨u, hu⟩ := IsUnit.of_mul_eq_one m' hmm
    obtain ⟨k, hk⟩ := (mem_powers_iff_mem_zpowers.mpr (hg u))
    refine ⟨k, ?_⟩
    have h1 : ((g ^ k : (T ε)ˣ) : T ε) = m := by rw [← hu]; exact congrArg Units.val hk
    rw [Units.val_pow_eq_pow_val] at h1
    have h2 := congrArg Subtype.val h1
    rw [hpow] at h2
    exact h2.symm

theorem sol_aux : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ε : ZMod ℓ), ¬ IsSquare ε →
    (∀ M ∈ Cns ℓ ε, IsUnit M) ∧
    (∀ M ∈ Cns ℓ ε, ∀ N ∈ Cns ℓ ε, M * N ∈ Cns ℓ ε) ∧
    (Cns ℓ ε).ncard = ℓ ^ 2 - 1 ∧
    (∃ g ∈ Cns ℓ ε, ∀ M ∈ Cns ℓ ε, ∃ k : ℕ, M = g ^ k) ∧
    (CnsPlus ℓ ε = Cns ℓ ε ∪ (fun M => !![(1 : ZMod ℓ), 0; 0, -1] * M) '' Cns ℓ ε) ∧
    (∀ M ∈ CnsPlus ℓ ε, ∀ N ∈ CnsPlus ℓ ε, M * N ∈ CnsPlus ℓ ε) ∧
    (CnsPlus ℓ ε).ncard = 2 * (ℓ ^ 2 - 1) := by
  intro ℓ _ ε hε
  have hunit : ∀ M ∈ Cns ℓ ε, IsUnit M := by
    rintro _ ⟨a, b, hab, rfl⟩; exact isUnit_mat hε hab
  have hcard : (Cns ℓ ε).ncard = ℓ ^ 2 - 1 := by
    have hset : Cns ℓ ε = (fun p : ZMod ℓ × ZMod ℓ => mat ε p.1 p.2) '' (Set.univ \ {(0, 0)}) := by
      ext M
      constructor
      · rintro ⟨a, b, h, rfl⟩; exact ⟨(a, b), ⟨Set.mem_univ _, h⟩, rfl⟩
      · rintro ⟨⟨a, b⟩, ⟨_, h⟩, rfl⟩; exact ⟨a, b, h, rfl⟩
    have hinj : Function.Injective (fun p : ZMod ℓ × ZMod ℓ => mat ε p.1 p.2) := by
      intro p q h
      obtain ⟨h1, h2⟩ := mat_inj h
      exact Prod.ext h1 h2
    rw [hset, Set.ncard_image_of_injective _ hinj, Set.ncard_sdiff_singleton_of_mem (Set.mem_univ _),
      Set.ncard_univ, Nat.card_prod, Nat.card_zmod, sq]
  have hJinj : Function.Injective (fun M : Matrix (Fin 2) (Fin 2) (ZMod ℓ) =>
      !![(1 : ZMod ℓ), 0; 0, -1] * M) := by
    have hJJ : (!![(1 : ZMod ℓ), 0; 0, -1] : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) *
        !![(1 : ZMod ℓ), 0; 0, -1] = 1 := J_mul_J
    intro A B h
    try simp only at h
    have := congrArg (fun X => !![(1 : ZMod ℓ), 0; 0, -1] * X) h
    try simp only at this
    rwa [← mul_assoc, ← mul_assoc, hJJ, one_mul, one_mul] at this
  have hdisj : Disjoint (Cns ℓ ε) ((fun M => !![(1 : ZMod ℓ), 0; 0, -1] * M) '' Cns ℓ ε) := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, b, hab, rfl⟩ ⟨_, ⟨c, d, hcd, rfl⟩, h⟩
    have e := fun i j => congrFun (congrFun h i) j
    have e00 := e 0 0
    have e01 := e 0 1
    have e10 := e 1 0
    have e11 := e 1 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e10 e11
    apply hab
    have h2 := two_ne hε
    have hc : (2 : ZMod ℓ) * a = 0 := by linear_combination -e00 - e11
    rcases e01 with e01 | e01
    swap
    · exact absurd e01 (eps_ne hε)
    have hd : (2 : ZMod ℓ) * b = 0 := by linear_combination -e01 - e10
    have ha0 := (mul_eq_zero.mp hc).resolve_left h2
    have hb0 := (mul_eq_zero.mp hd).resolve_left h2
    rw [ha0, hb0]
  refine ⟨hunit, ?_, hcard, cyclic_part hε, cnsPlus_eq hε, ?_, ?_⟩
  · rintro _ ⟨a, b, hab, rfl⟩ _ ⟨c, d, hcd, rfl⟩
    refine ⟨_, _, ?_, mat_mul ε a b c d⟩
    apply pair_ne_of_det
    rw [← mat_det, ← mat_mul, Matrix.det_mul, mat_det, mat_det]
    exact mul_ne_zero (det_ne hε hab) (det_ne hε hcd)
  · rintro M ⟨hM, hMc⟩ N ⟨hN, hNc⟩
    refine ⟨hM.mul hN, fun X hX => ?_⟩
    have := hMc _ (hNc X hX)
    simpa only [Matrix.mul_inv_rev, Matrix.mul_assoc] using this
  · rw [cnsPlus_eq hε, Set.ncard_union_eq hdisj, Set.ncard_image_of_injective _ hJinj, hcard]
    ring

end OMA.S_arxiv_2201_09002_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2201_09002_c2.main := OMA.S_arxiv_2201_09002_c2.sol_aux
