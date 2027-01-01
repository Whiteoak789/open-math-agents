import OMAStatements.S_arxiv_2609_31907_c2
import Mathlib

namespace DualRefl

open OMA.S_arxiv_2609_31907_c2

variable {K : Type} [Field K] {q : Matrix (Fin 2) (Fin 2) K}

variable (q) in
noncomputable def gen (i : Fin 2) : Alg q := RingQuot.mkAlgHom K (Rel q) (FreeAlgebra.ι K i)

lemma gen_rel : ∑ i, ∑ j, q i j • (gen q i * gen q j) = 0 := by
  have h := RingQuot.mkAlgHom_rel K (Rel.rel (q := q))
  simpa [gen] using h

/-- universal property -/
lemma exists_lift {R : Type} [Ring R] [Algebra K R] (f : Fin 2 → R)
    (h : ∑ i, ∑ j, q i j • (f i * f j) = 0) : ∃ F : Alg q →ₐ[K] R, ∀ i, F (gen q i) = f i := by
  refine ⟨RingQuot.liftAlgHom K ⟨FreeAlgebra.lift K f, ?_⟩, fun i => ?_⟩
  · rintro _ _ ⟨⟩; simpa using h
  · simp [gen]

lemma word_eq (l : List (Fin 2)) : word q l = (l.map (gen q)).prod := rfl

/-- span of words of a given length -/
def S (q : Matrix (Fin 2) (Fin 2) K) (n : ℕ) : Submodule K (Alg q) :=
  Submodule.span K {a | ∃ l : List (Fin 2), l.length = n ∧ a = word q l}

lemma S_mul {m n : ℕ} {a b : Alg q} (ha : a ∈ S q m) (hb : b ∈ S q n) : a * b ∈ S q (m + n) := by
  have h := Submodule.mul_mem_mul ha hb
  rw [S, S, Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨l, hl, rfl⟩, _, ⟨l', hl', rfl⟩, rfl⟩
  exact ⟨l ++ l', by simp [hl, hl'], by simp [word_eq]⟩

lemma S_pow {a : Alg q} (ha : a ∈ S q 1) (n : ℕ) : a ^ n ∈ S q n := by
  induction n with
  | zero => exact Submodule.subset_span ⟨[], rfl, by simp [word_eq]⟩
  | succ n ih => rw [pow_succ]; exact S_mul ih ha

/-- degree map -/
lemma exists_deg : ∃ F : Alg q →ₐ[K] Polynomial (Alg q), ∀ l : List (Fin 2),
    F (word q l) = Polynomial.C (word q l) * Polynomial.X ^ l.length := by
  obtain ⟨F, hF⟩ := exists_lift (q := q) (fun i => Polynomial.C (gen q i) * Polynomial.X) (by
    have h := congrArg (fun a => Polynomial.C a * Polynomial.X ^ 2) (gen_rel (q := q))
    simp only [map_zero, zero_mul] at h
    rw [← h]
    simp only [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ext n
    simp only [Polynomial.coeff_smul, Polynomial.coeff_C_mul, ← mul_assoc, Polynomial.coeff_mul_X_pow',
      Polynomial.coeff_C]
    rw [show Polynomial.C (gen q i) * Polynomial.X * Polynomial.C (gen q j) * Polynomial.X =
      Polynomial.C (gen q i * gen q j) * Polynomial.X ^ 2 by
        rw [mul_assoc (Polynomial.C (gen q i)), Polynomial.X_mul_C, ← mul_assoc, ← Polynomial.C_mul, pow_two,
          mul_assoc]]
    simp only [Polynomial.coeff_mul_X_pow', Polynomial.coeff_C]
    split_ifs <;> simp)
  refine ⟨F, fun l => ?_⟩
  induction l with
  | nil => simp [word_eq]
  | cons i l ih =>
    rw [word_eq, List.map_cons, List.prod_cons, map_mul, hF, ← word_eq, ih, List.length_cons, pow_succ',
      Polynomial.C_mul]
    simp only [mul_assoc]
    rw [← mul_assoc Polynomial.X, Polynomial.X_mul_C, mul_assoc]

/-- operators of the Ore extension `y₁ y₀ = β y₀ y₁ + α y₀²` -/
noncomputable def Y0 (K : Type) [Field K] : Module.End K (ℕ × ℕ →₀ K) :=
  Finsupp.lsum K fun p => Finsupp.lsingle (p.1 + 1, p.2)

def cc (α β : K) : ℕ → K
  | 0 => 0
  | n + 1 => β * cc α β n + α

noncomputable def Y1 (α β : K) : Module.End K (ℕ × ℕ →₀ K) :=
  Finsupp.lsum K fun p => β ^ p.1 • Finsupp.lsingle (p.1, p.2 + 1) + cc α β p.1 • Finsupp.lsingle (p.1 + 1, p.2)

lemma Y0_single (i j : ℕ) (c : K) : Y0 K (Finsupp.single (i, j) c) = Finsupp.single (i + 1, j) c := by
  simp [Y0]

lemma Y1_single (α β : K) (i j : ℕ) (c : K) : Y1 α β (Finsupp.single (i, j) c) =
    β ^ i • Finsupp.single (i, j + 1) c + cc α β i • Finsupp.single (i + 1, j) c := by
  simp [Y1]

lemma Y_rel (α β : K) : Y1 α β * Y0 K = β • (Y0 K * Y1 α β) + α • (Y0 K * Y0 K) := by
  refine Finsupp.lhom_ext fun ⟨i, j⟩ c => ?_
  simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply, Y0_single, Y1_single, map_add,
    map_smul, cc]
  rw [pow_succ']
  module

lemma Y0_pow (n i j : ℕ) (c : K) :
    (Y0 K ^ n) (Finsupp.single (i, j) c) = Finsupp.single (i + n, j) c := by
  induction n generalizing i with
  | zero => simp
  | succ n ih => rw [pow_succ, Module.End.mul_apply, Y0_single, ih]; congr 2; omega

/-- Three linearly independent elements of degree `m ≥ 2`. -/
lemma three [IsAlgClosed K] (hq : q.det ≠ 0) (m : ℕ) (hm : 2 ≤ m) :
    ∃ v : Fin 3 → Alg q, LinearIndependent K v ∧ ∀ i, v i ∈ S q m := by
  -- an isotropic vector
  obtain ⟨p, hp0, hp⟩ : ∃ p : Fin 2 → K, p ≠ 0 ∧
      q 0 0 * p 0 * p 0 + (q 0 1 + q 1 0) * p 0 * p 1 + q 1 1 * p 1 * p 1 = 0 := by
    by_cases h : q 0 0 = 0
    · exact ⟨![1, 0], fun h => one_ne_zero (congrFun h 0), by simp [h]⟩
    · obtain ⟨z, hz⟩ := IsAlgClosed.exists_root
        (Polynomial.C (q 0 0) * Polynomial.X ^ 2 + Polynomial.C (q 0 1 + q 1 0) * Polynomial.X +
          Polynomial.C (q 1 1)) (by rw [Polynomial.degree_quadratic h]; norm_num)
      refine ⟨![z, 1], fun h => one_ne_zero (congrFun h 1), ?_⟩
      simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X] at hz
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination hz
  -- complete it to a basis
  obtain ⟨r, hr⟩ : ∃ r : Fin 2 → K, r 0 * p 1 - r 1 * p 0 = 1 := by
    by_cases h : p 1 = 0
    · have h0 : p 0 ≠ 0 := fun h0 => hp0 (by ext i; fin_cases i <;> simp [h, h0])
      exact ⟨![0, -(p 0)⁻¹], by simp [h0]⟩
    · exact ⟨![(p 1)⁻¹, 0], by simp [h]⟩
  -- `x_i = r i • y₀ + p i • y₁`
  set a := q 0 0 * r 0 * r 0 + (q 0 1 + q 1 0) * r 0 * r 1 + q 1 1 * r 1 * r 1 with ha
  set b := q 0 0 * r 0 * p 0 + q 0 1 * r 0 * p 1 + q 1 0 * r 1 * p 0 + q 1 1 * r 1 * p 1 with hb
  set c := q 0 0 * p 0 * r 0 + q 0 1 * p 0 * r 1 + q 1 0 * p 1 * r 0 + q 1 1 * p 1 * r 1 with hc
  have hdet : b * c = -q.det := by
    rw [Matrix.det_fin_two, hb, hc]
    linear_combination (q 0 0 * r 0 * r 0 + (q 0 1 + q 1 0) * r 0 * r 1 + q 1 1 * r 1 * r 1) * hp -
      (q 0 0 * q 1 1 - q 0 1 * q 1 0) * (r 0 * p 1 - r 1 * p 0 + 1) * hr
  have hc0 : c ≠ 0 := by
    rintro h; rw [h, mul_zero] at hdet; exact hq (neg_eq_zero.1 hdet.symm)
  have hY := Y_rel (-(a / c)) (-(b / c))
  have hY' : a • (Y0 K * Y0 K) + b • (Y0 K * Y1 (-(a / c)) (-(b / c))) +
      c • (Y1 (-(a / c)) (-(b / c)) * Y0 K) = 0 := by
    rw [hY, smul_add, smul_smul, smul_smul, show c * -(b / c) = -b by field_simp,
      show c * -(a / c) = -a by field_simp]
    module
  obtain ⟨F, hF⟩ := exists_lift (q := q) (R := Module.End K (ℕ × ℕ →₀ K))
    (fun i => r i • Y0 K + p i • Y1 (-(a / c)) (-(b / c))) (by
      rw [← hY']
      have hp' : (q 0 0 * p 0 * p 0 + (q 0 1 + q 1 0) * p 0 * p 1 + q 1 1 * p 1 * p 1) •
        (Y1 (-(a / c)) (-(b / c)) * Y1 (-(a / c)) (-(b / c))) = 0 := by rw [hp, zero_smul]
      rw [← add_zero (a • _ + _ + _), ← hp', ha, hb, hc]
      simp only [Fin.sum_univ_two, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
      module)
  -- `y₀ = p 1 • x₀ - p 0 • x₁`, `y₁ = r 0 • x₁ - r 1 • x₀`
  have hx : ∀ i, gen q i ∈ S q 1 := fun i => Submodule.subset_span ⟨[i], rfl, by simp [word_eq]⟩
  let y0 : Alg q := p 1 • gen q 0 - p 0 • gen q 1
  let y1 : Alg q := r 0 • gen q 1 - r 1 • gen q 0
  have hy0 : y0 ∈ S q 1 := Submodule.sub_mem _ (Submodule.smul_mem _ _ (hx 0)) (Submodule.smul_mem _ _ (hx 1))
  have hy1 : y1 ∈ S q 1 := Submodule.sub_mem _ (Submodule.smul_mem _ _ (hx 1)) (Submodule.smul_mem _ _ (hx 0))
  have hF0 : F y0 = Y0 K := by
    simp only [y0, map_sub, map_smul, hF]
    trans (r 0 * p 1 - r 1 * p 0) • Y0 K
    · module
    · rw [hr, one_smul]
  have hF1 : F y1 = Y1 (-(a / c)) (-(b / c)) := by
    simp only [y1, map_sub, map_smul, hF]
    trans (r 0 * p 1 - r 1 * p 0) • Y1 (-(a / c)) (-(b / c))
    · module
    · rw [hr, one_smul]
  refine ⟨fun i => y0 ^ (m - i) * y1 ^ (i : ℕ), ?_, fun i => ?_⟩
  · let vac : ℕ × ℕ →₀ K := Finsupp.single (0, 0) 1
    let ev : Alg q →ₗ[K] (ℕ × ℕ →₀ K) := (LinearMap.applyₗ vac).comp F.toLinearMap
    apply LinearIndependent.of_comp ev
    have hb := (Finsupp.basisSingleOne (R := K) (ι := ℕ × ℕ)).linearIndependent
    have hinj : Function.Injective fun i : Fin 3 => ((m - i, i) : ℕ × ℕ) := fun i j h =>
      Fin.ext (congrArg Prod.snd h)
    convert hb.comp _ hinj using 1
    funext i
    have h1 : ∀ i : Fin 3, (Y1 (-(a / c)) (-(b / c)) ^ (i : ℕ)) vac = Finsupp.single (0, (i : ℕ)) 1 := by
      intro i
      fin_cases i <;> simp [vac, pow_succ, Y1_single, cc]
    change F (y0 ^ (m - i) * y1 ^ (i : ℕ)) vac = _
    rw [map_mul, map_pow, map_pow, hF0, hF1, Module.End.mul_apply, h1, Y0_pow]
    simp
  · have h := S_mul (S_pow hy0 (m - i)) (S_pow hy1 i)
    rwa [Nat.sub_add_cancel (by omega)] at h

/-- If both generators have the same degree, the identity component is not generated by two elements. -/
lemma same_degree [IsAlgClosed K] {G : Type} [Group G] [Finite G] (hq : q.det ≠ 0) (g : Fin 2 → G)
    (h01 : g 0 = g 1) (h1 : g 0 ≠ 1) (a b : Alg q)
    (hab : Subalgebra.toSubmodule (Algebra.adjoin K {a, b}) = identityComponent q g) : False := by
  have hg : ∀ l : List (Fin 2), (l.map g).prod = g 0 ^ l.length := by
    intro l
    have : g = fun _ => g 0 := by funext i; fin_cases i; exacts [rfl, h01.symm]
    rw [this]; simp
  set m := orderOf (g 0) with hm
  have hm2 : 2 ≤ m := by
    have h2 := orderOf_pos (g 0)
    have h3 : m ≠ 1 := fun h => h1 (orderOf_eq_one_iff.1 h)
    omega
  obtain ⟨F, hF⟩ := exists_deg (q := q)
  -- low degrees of elements of the identity component
  have hlow : ∀ y ∈ identityComponent q g, (∃ s : K, (F y).coeff 0 = algebraMap K _ s) ∧
      ∀ j, 0 < j → j < m → (F y).coeff j = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨l, hl, rfl⟩ := hy
      rw [hg] at hl
      have hd : m ∣ l.length := orderOf_dvd_of_pow_eq_one hl
      rw [hF]
      refine ⟨?_, fun j hj hjm => ?_⟩
      · rcases Nat.eq_zero_or_pos l.length with h0 | h0
        · rw [List.length_eq_zero_iff.1 h0]; exact ⟨1, by simp [word_eq]⟩
        · exact ⟨0, by rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega)]; simp⟩
      · have : j ≠ l.length := by rintro rfl; exact absurd (Nat.le_of_dvd hj hd) (by omega)
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg this, mul_zero]
    | zero => exact ⟨⟨0, by simp⟩, by simp⟩
    | add y z _ _ h1 h2 =>
      obtain ⟨⟨s, hs⟩, h1⟩ := h1; obtain ⟨⟨t, ht⟩, h2⟩ := h2
      refine ⟨⟨s + t, by simp [hs, ht]⟩, fun j hj hjm => by simp [h1 j hj hjm, h2 j hj hjm]⟩
    | smul c y _ h1 =>
      obtain ⟨⟨s, hs⟩, h1⟩ := h1
      refine ⟨⟨c * s, by simp [hs, Algebra.smul_def]⟩, fun j hj hjm => by simp [h1 j hj hjm]⟩
  have hmem : ∀ y, y ∈ Algebra.adjoin K {a, b} ↔ y ∈ identityComponent q g := fun y => by
    rw [← hab]; rfl
  let V : Submodule K (Alg q) := Submodule.span K {(F a).coeff m, (F b).coeff m}
  have htop : ∀ y ∈ Algebra.adjoin K {a, b}, (F y).coeff m ∈ V := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with rfl | rfl
      · exact Submodule.subset_span (by simp)
      · exact Submodule.subset_span (by simp)
    | algebraMap s =>
      rw [AlgHom.commutes, Polynomial.algebraMap_apply, Polynomial.coeff_C, if_neg (by omega)]
      exact Submodule.zero_mem _
    | add y z _ _ h1 h2 => rw [map_add, Polynomial.coeff_add]; exact Submodule.add_mem _ h1 h2
    | mul y z hy hz h1 h2 =>
      obtain ⟨⟨s, hs⟩, hy0⟩ := hlow y ((hmem y).1 hy)
      obtain ⟨⟨t, ht⟩, hz0⟩ := hlow z ((hmem z).1 hz)
      have : (F (y * z)).coeff m = s • (F z).coeff m + t • (F y).coeff m := by
        rw [map_mul, Polynomial.coeff_mul, Finset.sum_eq_add_of_mem (0, m) (m, 0)
          (by simp) (by simp) (by simp; omega)]
        · rw [hs, ht, Algebra.smul_def, Algebra.smul_def, Algebra.commutes t]
        · rintro ⟨i, j⟩ hij ⟨h1, h2⟩
          have hij := Finset.HasAntidiagonal.mem_antidiagonal.1 hij
          simp only [ne_eq, Prod.mk.injEq, not_and] at hij h1 h2
          rw [hy0 i (by omega) (by omega), zero_mul]
      rw [this]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ h2) (Submodule.smul_mem _ _ h1)
  obtain ⟨v, hv, hvS⟩ := three hq m hm2
  have hvV : ∀ y ∈ S q m, y ∈ V := by
    intro y hy
    have hyc : (F y).coeff m = y := by
      induction hy using Submodule.span_induction with
      | mem y hy => obtain ⟨l, hl, rfl⟩ := hy; rw [hF, hl]; simp
      | zero => simp
      | add y z _ _ h1 h2 => simp [h1, h2]
      | smul c y _ h1 => simp [h1]
    rw [← hyc]
    refine htop y ((hmem y).2 (Submodule.span_mono ?_ hy))
    rintro _ ⟨l, hl, rfl⟩
    exact ⟨l, by rw [hg, hl]; exact pow_orderOf_eq_one _, rfl⟩
  have : Module.Finite K V := Module.Finite.span_of_finite K (Set.toFinite _)
  have h3 : Module.finrank K (Submodule.span K (Set.range v)) = 3 := by
    rw [finrank_span_eq_card hv]; simp
  have h4 : Module.finrank K (Submodule.span K (Set.range v)) ≤ Module.finrank K V :=
    Submodule.finrank_mono (Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hvV _ (hvS i)))
  have h5 : Module.finrank K V ≤ 2 := by
    classical
    have := finrank_span_finset_le_card (R := K) ({(F a).coeff m, (F b).coeff m} : Finset (Alg q))
    push_cast at this
    exact this.trans (Finset.card_le_two)
  omega

end DualRefl

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_31907_c2.main := by
  intro K _ _ G _ _ q g hq hh h1 ⟨a, b, hab⟩
  have hne : g 0 ≠ g 1 := fun h => DualRefl.same_degree hq g h (h1 0) a b hab
  rw [Matrix.det_fin_two] at hq
  by_cases h00 : q 0 0 = 0
  · have h01 : q 0 1 ≠ 0 := fun h => hq (by rw [h00, h]; ring)
    have h10 : q 1 0 ≠ 0 := fun h => hq (by rw [h00, h]; ring)
    refine Or.inl ⟨h00, ?_, h01, h10⟩
    by_contra h11
    exact hne (mul_right_cancel (hh 0 1 1 1 h01 h11))
  · have h01 : q 0 1 = 0 := by
      by_contra h; exact hne (mul_left_cancel (hh 0 0 0 1 h00 h))
    have h10 : q 1 0 = 0 := by
      by_contra h; exact hne (mul_right_cancel (hh 0 0 1 0 h00 h))
    exact Or.inr ⟨h01, h10, h00, fun h => hq (by rw [h, h01]; ring)⟩
