import OMAStatements.S_arxiv_1804_01480_c2
import Mathlib


namespace GaudinAff

open OMA.S_arxiv_1804_01480_c2

section lfs
variable {V : Type} [AddCommGroup V] [Module ℂ V]

def LF (F : ℤ → Module.End ℂ V) : Prop := ∀ v, (Function.support fun n => F n v).Finite

noncomputable def lfs (F : ℤ → Module.End ℂ V) (h : LF F) : Module.End ℂ V where
  toFun v := ∑ᶠ n, F n v
  map_add' v w := by simp [finsum_add_distrib (h v) (h w)]
  map_smul' c v := by simp [smul_finsum' c (h v)]

theorem commute_lfs (X : Module.End ℂ V) (F : ℤ → Module.End ℂ V) (h : LF F)
    (hc : ∀ n, Commute X (F n)) : Commute X (lfs F h) :=
  LinearMap.ext fun v => (map_finsum X (h v)).trans (finsum_congr fun n => congr($((hc n).eq) v))

theorem key (f a b : ℤ → V) (m p q : ℤ) (hf : f.support.Finite) (ha : ∀ n, n ≠ p → a n = 0)
    (hb : ∀ n, n ≠ q → b n = 0) : ∑ᶠ n, (f n - f (n + m) + a n + b n) = a p + b q := by
  have hf' : (Function.support fun n => f (n + m)).Finite := hf.preimage (add_left_injective m).injOn
  have hs := (hf.union hf').subset (Function.support_sub _ _)
  have ha' := (Set.finite_singleton p).subset (Function.support_subset_iff'.2 ha)
  have hb' := (Set.finite_singleton q).subset (Function.support_subset_iff'.2 hb)
  rw [finsum_add_distrib ((hs.union ha').subset (Function.support_add _ _)) hb', finsum_add_distrib hs ha',
    finsum_sub_distrib hf hf', finsum_eq_single _ _ ha, finsum_eq_single _ _ hb,
    show ∑ᶠ n, f (n + m) = ∑ᶠ n, f n from finsum_comp_equiv (Equiv.addRight m), sub_self, zero_add]

theorem s1 {E : Type} [Ring E] {X Y Z W : E} (h1 : Commute Z Y) (h2 : Commute X W) :
    X * Y * (Z + W) - (Z + W) * (X * Y) = (X * Z - Z * X) * Y + X * (Y * W - W * Y) := by
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, h1.eq, h2.left_comm]; abel

end lfs

section
variable {g : Type} [LieRing g] [LieAlgebra ℂ g] {κ : LinearMap.BilinForm ℂ g}
  {N : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (A : AffineSites κ N V)
  {ι : Type} [Fintype ι] [DecidableEq ι] (I I' : Module.Basis ι ℂ g)

theorem lfQ {i j : Fin N} (hij : i ≠ j) (p : ℤ) (f : g → g) :
    LF fun n => ∑ a, A.J i (p - n) (f (I' a)) * A.J j n (I a) := by
  intro v
  choose M1 h1 using fun a => A.smooth j (I a) v
  choose M2 h2 using fun a => A.smooth i (f (I' a)) v
  refine (Set.finite_iUnion fun a => Set.finite_Icc (p - M2 a) (M1 a)).subset
    (Function.support_subset_iff'.2 fun n hn => ?_)
  simp only [LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases h : M1 a < n
  · rw [Module.End.mul_apply, h1 a _ h.le, map_zero]
  · rw [(A.comm i j hij _ _ _ _).eq, Module.End.mul_apply, h2 a _ (by simp at hn; have := hn a; omega), map_zero]

noncomputable def P (i j : Fin N) (n : ℤ) : Module.End ℂ V :=
  ∑ a, A.J i (-n) (I' a) * A.J j n (I a)

theorem lfP {i j : Fin N} (hij : i ≠ j) : LF (P A I I' i j) := by
  unfold P
  simpa using lfQ A I I' hij 0 id

noncomputable def Om (i j : Fin N) (hij : i ≠ j) : Module.End ℂ V :=
  A.level i • A.D j + A.level j • A.D i + lfs (P A I I' i j) (lfP A I I' hij)

theorem comm_Om {i j : Fin N} (hij : i ≠ j) {X : Module.End ℂ V} (h1 : Commute (A.D j) X)
    (h2 : Commute (A.D i) X) (h3 : ∀ n, Commute X (P A I I' i j n)) : Commute (Om A I I' i j hij) X :=
  ((h1.smul_left _).add_left (h2.smul_left _)).add_left (commute_lfs _ _ _ h3).symm

variable (hs : ∀ x y, κ x y = κ y x) (hinv : ∀ x y w, κ ⁅x, y⁆ w = κ x ⁅y, w⁆)
  (hd : ∀ a b, κ (I a) (I' b) = if a = b then 1 else 0)

include hd in
theorem exp1 (y : g) : y = ∑ b, κ y (I' b) • I b := by
  have : ∑ b, (κ.flip (I' b)).smulRight (I b) = LinearMap.id := I.ext fun a => by simp [hd]
  simpa using congr($this y).symm

include hd in
theorem exp2 (y : g) : y = ∑ b, κ (I b) y • I' b := by
  have : ∑ b, (κ (I b)).smulRight (I' b) = LinearMap.id := I'.ext fun a => by simp [hd]
  simpa using congr($this y).symm

include hinv hd in
theorem casimir (F G : g →ₗ[ℂ] Module.End ℂ V) (x : g) :
    ∑ a, F (I' a) * G ⁅I a, x⁆ = - ∑ a, F ⁅I' a, x⁆ * G (I a) := by
  conv_lhs => enter [2, a]; rw [exp1 I I' hd ⁅I a, x⁆]
  conv_rhs => enter [1, 2, a]; rw [exp2 I I' hd ⁅I' a, x⁆]
  simp [hinv, ← lie_skew x, -lie_skew, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_comm

noncomputable def U (i j : Fin N) (m : ℤ) (x : g) (n : ℤ) : Module.End ℂ V :=
  ∑ a, A.J i (m - n) ⁅I' a, x⁆ * A.J j n (I a)

include hinv hs hd in
theorem P_comm {i j : Fin N} (hij : i ≠ j) (m : ℤ) (x : g) (n : ℤ) :
    P A I I' i j n * (A.J i m x + A.J j m x) - (A.J i m x + A.J j m x) * P A I I' i j n =
    U A I I' i j m x n - U A I I' i j m x (n + m)
      + (if m - n = 0 then -n * A.level i else 0 : ℂ) • A.J j n x
      + (if n + m = 0 then n * A.level j else 0 : ℂ) • A.J i (-n) x := by
  have e a : A.J i (-n) (I' a) * A.J j n (I a) * (A.J i m x + A.J j m x)
      - (A.J i m x + A.J j m x) * (A.J i (-n) (I' a) * A.J j n (I a)) =
      A.J i (m - n) ⁅I' a, x⁆ * A.J j n (I a) + A.J i (-n) (I' a) * A.J j (n + m) ⁅I a, x⁆
      + (if m - n = 0 then -n * A.level i else 0 : ℂ) • A.J j n (κ x (I' a) • I a)
      + (if n + m = 0 then n * A.level j else 0 : ℂ) • A.J i (-n) (κ (I a) x • I' a) := by
    rw [s1 (A.comm i j hij m n x (I a)) (A.comm i j hij (-n) m (I' a) x), A.rel, A.rel,
      show -n + m = m - n by ring, add_mul, mul_add, hs x]
    simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, map_smul, smul_smul]
    split_ifs <;> push_cast <;> module
  rw [P, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp only [e, Finset.sum_add_distrib, ← Finset.smul_sum, ← map_sum, ← exp1 I I' hd, ← exp2 I I' hd]
  rw [casimir I I' hinv hd, U, U, show m - (n + m) = -n by ring, ← sub_eq_add_neg]

include hinv hs hd in
theorem Om_J {i j : Fin N} (hij : i ≠ j) (m : ℤ) (x : g) :
    Commute (Om A I I' i j hij) (A.J i m x + A.J j m x) := by
  have hq : lfs _ (lfP A I I' hij) * (A.J i m x + A.J j m x)
        - (A.J i m x + A.J j m x) * lfs _ (lfP A I I' hij) =
      (-m * A.level i : ℂ) • A.J j m x + (-m * A.level j : ℂ) • A.J i m x := by
    refine LinearMap.ext fun v => ?_
    have h := lfP A I I' hij
    simp only [LinearMap.sub_apply, Module.End.mul_apply]
    refine (congrArg _ (map_finsum (_ : Module.End ℂ V) (h v))).trans ?_
    refine (finsum_sub_distrib (h _) ((h v).subset (Function.support_comp_subset (map_zero (_ : Module.End ℂ V)) _))).symm.trans ?_
    refine (finsum_congr fun n => congr($(P_comm A I I' hs hinv hd hij m x n) v)).trans
      ((key (fun n => U A I I' i j m x n v) _ _ m m (-m) (lfQ A I I' hij m (⁅·, x⁆) v)
        (fun n h => by rw [if_neg (by omega), zero_smul, LinearMap.zero_apply])
        (fun n h => by rw [if_neg (by omega), zero_smul, LinearMap.zero_apply])).trans ?_)
    simp
  rw [commute_iff_eq, Om, add_mul _ (lfs _ _), mul_add _ _ (lfs _ _), sub_eq_iff_eq_add.1 hq]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, eq_add_of_sub_eq (A.relD _ _ _),
    (A.commD i j hij m x).eq, (A.commD j i hij.symm m x).eq]
  module

theorem Om_D {i j : Fin N} (hij : i ≠ j) : Commute (Om A I I' i j hij) (A.D i + A.D j) :=
  comm_Om A I I' hij ((A.commDD j i hij.symm).add_right (Commute.refl _))
    ((Commute.refl _).add_right (A.commDD i j hij)) fun n => Commute.sum_right _ _ _ fun a _ => by
    rw [commute_iff_eq, eq_comm, ← sub_eq_zero, s1 (A.commD i j hij n (I a))
      (A.commD j i hij.symm (-n) (I' a)).symm, ← neg_sub (A.D i * _), A.relD, ← neg_sub (A.D j * _), A.relD]
    simp

theorem Om_J' {i j k : Fin N} (hij : i ≠ j) (hi : i ≠ k) (hj : j ≠ k) (m : ℤ) (x : g) :
    Commute (Om A I I' i j hij) (A.J k m x) :=
  comm_Om A I I' hij (A.commD j k hj m x) (A.commD i k hi m x) fun _ => Commute.sum_right _ _ _ fun _ _ =>
    (A.comm k i hi.symm _ _ _ _).mul_right (A.comm k j hj.symm _ _ _ _)

theorem Om_D' {i j k : Fin N} (hij : i ≠ j) (hi : i ≠ k) (hj : j ≠ k) :
    Commute (Om A I I' i j hij) (A.D k) :=
  comm_Om A I I' hij (A.commDD j k hj) (A.commDD i k hi) fun _ => Commute.sum_right _ _ _ fun _ _ =>
    (A.commD k i hi.symm _ _).mul_right (A.commD k j hj.symm _ _)

theorem Om4 {i j k l : Fin N} (hij : i ≠ j) (hkl : k ≠ l) (h1 : i ≠ k) (h2 : i ≠ l) (h3 : j ≠ k)
    (h4 : j ≠ l) : Commute (Om A I I' i j hij) (Om A I I' k l hkl) :=
  (comm_Om A I I' hkl (Om_D' A I I' hij h2 h4).symm (Om_D' A I I' hij h1 h3).symm fun _ =>
    Commute.sum_right _ _ _ fun _ _ =>
      (Om_J' A I I' hij h1 h3 _ _).mul_right (Om_J' A I I' hij h2 h4 _ _)).symm

include hinv hs hd in
theorem Om3 {i j k : Fin N} (hij : i ≠ j) (hi : i ≠ k) (hj : j ≠ k) :
    Commute (Om A I I' i j hij) (Om A I I' i k hi + Om A I I' j k hj) := by
  have e : lfs (fun n => P A I I' i k n + P A I I' j k n) (fun v =>
      ((lfP A I I' hi v).union (lfP A I I' hj v)).subset (Function.support_add _ _)) =
      lfs _ (lfP A I I' hi) + lfs _ (lfP A I I' hj) :=
    LinearMap.ext fun v => finsum_add_distrib (lfP A I I' hi v) (lfP A I I' hj v)
  have : Commute (Om A I I' i j hij) (lfs _ (lfP A I I' hi) + lfs _ (lfP A I I' hj)) := by
    rw [← e]
    refine commute_lfs _ _ _ fun n => ?_
    rw [P, P, ← Finset.sum_add_distrib]
    refine Commute.sum_right _ _ _ fun a _ => ?_
    rw [← add_mul]
    exact (Om_J A I I' hs hinv hd hij _ _).mul_right (Om_J' A I I' hij hi hj _ _)
  rw [Om.eq_1 _ _ _ i k, Om.eq_1 _ _ _ j k, add_add_add_comm _ (lfs _ _), add_add_add_comm (A.level i • A.D k),
    ← add_smul, ← smul_add]
  exact (((Om_D' A I I' hij hi hj).smul_right _).add_right ((Om_D A I I' hij).smul_right _)).add_right this

include hs hd in
theorem Om_symm {i j : Fin N} (hij : i ≠ j) : Om A I I' i j hij = Om A I I' j i hij.symm := by
  have hP n : P A I I' i j (-n) = P A I I' j i n := by
    rw [P, P, neg_neg]
    conv_rhs => enter [2, a]; rw [exp1 I I' hd (I' a)]
    conv_lhs => enter [2, a]; rw [(A.comm i j hij _ _ _ _).eq, exp1 I I' hd (I' a)]
    simp [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [hs]
  rw [Om, Om, add_comm (A.level i • _)]
  exact congrArg _ (LinearMap.ext fun v =>
    (finsum_comp_equiv (Equiv.neg ℤ)).symm.trans (finsum_congr fun n => congr($(hP n) v)))

end

theorem gaudin {E : Type} [Ring E] [Algebra ℂ E] {N : ℕ} (W : Fin N → Fin N → E)
    (hsym : ∀ i j, W i j = W j i)
    (h3 : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → Commute (W i j) (W i k + W j k))
    (h4 : ∀ i j k l, i ≠ j → k ≠ l → i ≠ k → i ≠ l → j ≠ k → j ≠ l → Commute (W i j) (W k l))
    (z : Fin N → ℂ) (hz : Function.Injective z) (i j : Fin N) :
    Commute (∑ k, (z i - z k)⁻¹ • W i k) (∑ k, (z j - z k)⁻¹ • W j k) := by
  by_cases hij : i = j
  · subst hij; exact Commute.refl _
  let := @LieRing.ofAssociativeRing E _
  set f := fun k l => ((z j - z l)⁻¹ * (z i - z k)⁻¹) • ⁅W i k, W j l⁆
  have h0 k : f i k = 0 ∧ f k j = 0 := by simp [f]
  have h5 : f j i = 0 := by simp [f, hsym j i]
  have e k l : f k l = (if l = k then f k k else 0) + (if l = i then f k i else 0)
      + (if k = j then f j l else 0) := by
    by_cases hk : k = j
    · simp [hk, h5, (h0 _).2]
    by_cases hki : k = i
    · simp [hki, (h0 _).1, hij]
    by_cases hlk : l = k
    · simp [hlk, hk, hki]
    by_cases hli : l = i
    · simp [hli, hk, Ne.symm hki]
    rw [if_neg hlk, if_neg hli, if_neg hk, add_zero, add_zero]
    by_cases hlj : l = j
    · rw [hlj]; exact (h0 _).2
    simp [f, (h4 i k j l (Ne.symm hki) (Ne.symm hlj) hij (Ne.symm hli) hk (Ne.symm hlk)).lie_eq]
  have key k : f k k + f k i + f j k = 0 := by
    by_cases hi : i = k
    · simp [← hi, (h0 _).1, h5]
    by_cases hj : j = k
    · simp [← hj, (h0 _).2, h5]
    have b1 : ⁅W i j, W j k⁆ = -⁅W i j, W i k⁆ :=
      eq_neg_of_add_eq_zero_right ((lie_add _ _ _).symm.trans (h3 i j k hij hi hj).lie_eq)
    have b2 : ⁅W i k, W j k⁆ = -⁅W i k, W i j⁆ := by
      have := (h3 i k j hi hij (Ne.symm hj)).lie_eq
      rw [lie_add, hsym k j] at this
      exact eq_neg_of_add_eq_zero_right this
    have z1 := sub_ne_zero.2 (hz.ne hij)
    have z2 := sub_ne_zero.2 (hz.ne hi)
    have z3 := sub_ne_zero.2 (hz.ne hj)
    have p : (z j - z k)⁻¹ * (z i - z j)⁻¹ = (z i - z k)⁻¹ * ((z i - z j)⁻¹ + (z j - z k)⁻¹) := by
      field_simp; ring
    simp only [f]
    rw [hsym j i, b1, b2, ← neg_sub (z i) (z j), inv_neg, p, ← lie_skew (W i k) (W i j)]
    module
  rw [commute_iff_lie_eq, sum_lie]
  simp only [lie_sum, smul_lie, lie_smul, smul_smul]
  refine (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => e k l).trans ?_
  simp only [Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_const_zero]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun k _ => key k

theorem comm_sum_all {E : Type} [Ring E] {N : ℕ} (X : E) (f : Fin N → E) (i j : Fin N) (hij : i ≠ j)
    (h : Commute X (f i + f j)) (h' : ∀ k, i ≠ k → j ≠ k → Commute X (f k)) :
    Commute X (∑ k, f k) := by
  rw [← Finset.sum_add_sum_compl {i, j}, Finset.sum_pair hij]
  refine h.add_right (Commute.sum_right _ _ _ fun k hk => ?_)
  simp at hk
  exact h' k (Ne.symm hk.1) (Ne.symm hk.2)

end GaudinAff

open GaudinAff OMA.S_arxiv_1804_01480_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1804_01480_c2.main := by
  intro g _ _ κ hs hinv ι _ _ I I' hd N V _ _ A z hz
  refine ⟨fun i j hij v => ?_, ?_⟩
  · simpa [Function.support, P, LinearMap.sum_apply] using lfP A I I' hij v
  let W : Fin N → Fin N → Module.End ℂ V := fun i j => if h : i ≠ j then Om A I I' i j h else 0
  have hW : ∀ i j (h : i ≠ j), W i j = Om A I I' i j h := fun i j h => dif_pos h
  refine ⟨fun i => ∑ k, (z i - z k)⁻¹ • W i k, fun i v => ?_, gaudin W (fun i j => ?_)
    (fun i j k h1 h2 h3 => ?_) (fun i j k l h1 h2 h3 h4 h5 h6 => ?_) z hz, fun i n x => ?_, fun i => ?_⟩
  · rw [LinearMap.sum_apply]
    refine (Finset.sum_erase (a := i) _ (by simp)).symm.trans (Finset.sum_congr rfl fun k hk => ?_)
    rw [hW i k (Finset.ne_of_mem_erase hk).symm]
    simp [Om, pairTerm, lfs, P]
  · by_cases h : i = j
    · rw [h]
    · rw [hW i j h, hW j i (Ne.symm h)]; exact Om_symm A I I' hs hd h
  · rw [hW _ _ h1, hW _ _ h2, hW _ _ h3]; exact Om3 A I I' hs hinv hd h1 h2 h3
  · rw [hW _ _ h1, hW _ _ h2]; exact Om4 A I I' h1 h2 h3 h4 h5 h6
  · refine Commute.sum_left _ _ _ fun k _ => ?_
    by_cases h : i = k
    · simp [h]
    rw [hW i k h]
    exact (comm_sum_all _ (fun k => A.J k n x) i k h (Om_J A I I' hs hinv hd h n x)
      fun l h1 h2 => Om_J' A I I' h h1 h2 n x).smul_left _
  · refine Commute.sum_left _ _ _ fun k _ => ?_
    by_cases h : i = k
    · simp [h]
    rw [hW i k h]
    exact (comm_sum_all _ A.D i k h (Om_D A I I' h) fun l h1 h2 => Om_D' A I I' h h1 h2).smul_left _
