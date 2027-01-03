import OMAReductions.R_mo_163406_R2
import Mathlib

/-!
# A concentrated set from an unbounded family of size `ℵ₁` (`mo-163406.R2.H1`)

Question: https://mathoverflow.net/questions/163406

If some family of at most `ℵ₁` sequences of natural numbers has no common eventual bound, then there is an uncountable set
`A` of reals concentrated on a countable set `D`: every closed set missing `D` meets `A` in a countable set.

This is a classical fact about the bounding number `𝔟`, as the reduction file also says: a `𝔟`-scale together with the finite
sets is `𝔟`-concentrated on the finite sets; the case needed here is `𝔟 = ℵ₁`. See section 1.2 of V. Haberl, P. Szewczak and
L. Zdomskyy, *Concentrated sets and the Hurewicz property*, arXiv:2511.09320, and the references there. No novelty is claimed.
The argument below was written for this file. The file does not settle the question: the other hypothesis `H2` is untouched.

Proof.
1. `exists_scale`: index the family by the first uncountable ordinal and let `f i` eventually bound the members up to `i`.
   For every `g`, only countably many `f i` lie eventually below `g`.
2. `code` maps sequences in the one-point compactification of `ℕ` continuously to `ℝ`. Sequences that take the value infinity
   have codes in the countable set `ends`. Different sequences of natural numbers have different codes.
3. `bounded_of_closed`: the preimage of a closed set missing `ends` is compact and has only finite values, so each coordinate
   is bounded on it. Hence it contains only countably many `f i`.
-/

namespace OMA.Conc

open Set Filter Topology Cardinal

/-- The weight `4^{-(m+1)}` of a natural number, and `0` for the point at infinity. -/
noncomputable def wt : OnePoint ℕ → ℝ := fun x => OnePoint.elim x 0 fun m : ℕ => (1/4 : ℝ)^(m+1)

theorem wt_coe (m : ℕ) : wt (m : OnePoint ℕ) = (1/4 : ℝ)^(m+1) := rfl
theorem wt_infty : wt OnePoint.infty = 0 := rfl

theorem wt_nonneg (x : OnePoint ℕ) : 0 ≤ wt x := by
  induction x using OnePoint.rec with
  | infty => rw [wt_infty]
  | coe m => rw [wt_coe]; positivity

theorem wt_le (x : OnePoint ℕ) : wt x ≤ 1/4 := by
  induction x using OnePoint.rec with
  | infty => rw [wt_infty]; norm_num
  | coe m =>
    rw [wt_coe, pow_succ]
    have : (1/4 : ℝ)^m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith

theorem continuous_wt : Continuous wt := by
  rw [OnePoint.continuous_iff_from_nat]
  change Tendsto (fun m : ℕ => (1/4 : ℝ)^(m+1)) atTop (𝓝 0)
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp (tendsto_add_atTop_nat 1)

/-- The coding map: the sum over `n` of the products of the first `n+1` weights. -/
noncomputable def code (x : ℕ → OnePoint ℕ) : ℝ := ∑' n, ∏ k ∈ Finset.range (n+1), wt (x k)

theorem term_nonneg (x : ℕ → OnePoint ℕ) (n : ℕ) : 0 ≤ ∏ k ∈ Finset.range (n+1), wt (x k) :=
  Finset.prod_nonneg fun _ _ => wt_nonneg _

theorem term_le (x : ℕ → OnePoint ℕ) (n : ℕ) :
    ∏ k ∈ Finset.range (n+1), wt (x k) ≤ (1/4 : ℝ)^(n+1) := by
  calc ∏ k ∈ Finset.range (n+1), wt (x k) ≤ ∏ _k ∈ Finset.range (n+1), (1/4 : ℝ) :=
        Finset.prod_le_prod (fun k _ => wt_nonneg _) (fun k _ => wt_le _)
    _ = (1/4 : ℝ)^(n+1) := by simp

theorem summable_bound : Summable fun n : ℕ => (1/4 : ℝ)^(n+1) :=
  (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (by norm_num) (by norm_num))

theorem summable_term (x : ℕ → OnePoint ℕ) : Summable fun n => ∏ k ∈ Finset.range (n+1), wt (x k) :=
  Summable.of_nonneg_of_le (term_nonneg x) (term_le x) summable_bound

theorem continuous_code : Continuous code := by
  refine continuous_tsum (u := fun n : ℕ => (1/4 : ℝ)^(n+1)) (fun n => ?_) summable_bound (fun n x => ?_)
  · exact continuous_finsetProd _ fun k _ => continuous_wt.comp (continuous_apply k)
  · rw [Real.norm_of_nonneg (term_nonneg x n)]
    exact term_le x n

theorem code_nonneg (x : ℕ → OnePoint ℕ) : 0 ≤ code x := tsum_nonneg (term_nonneg x)

theorem code_le (x : ℕ → OnePoint ℕ) : code x ≤ 1/3 := by
  refine ((summable_term x).tsum_le_tsum (term_le x) summable_bound).trans (le_of_eq ?_)
  simp_rw [pow_succ]
  rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

theorem code_rec (x : ℕ → OnePoint ℕ) : code x = wt (x 0) * (1 + code fun n => x (n+1)) := by
  unfold code
  rw [(summable_term x).tsum_eq_zero_add, mul_add, ← tsum_mul_left]
  congr 1
  exact tsum_congr fun n => by rw [Finset.prod_range_succ' _ (n+1), mul_comm]

theorem code_lt {f g : ℕ → ℕ} (h : f 0 < g 0) :
    code (fun n => (g n : OnePoint ℕ)) < code fun n => (f n : OnePoint ℕ) := by
  rw [code_rec, code_rec fun n => (f n : OnePoint ℕ)]
  have h1 := code_le fun n => (g (n+1) : OnePoint ℕ)
  have h2 := code_nonneg fun n => (f (n+1) : OnePoint ℕ)
  have h3 : wt (g 0 : OnePoint ℕ) ≤ wt (f 0 : OnePoint ℕ) * (1/4) := by
    rw [wt_coe, wt_coe, ← pow_succ]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h4 : 0 < wt (f 0 : OnePoint ℕ) := by rw [wt_coe]; positivity
  have h5 := wt_nonneg (g 0 : OnePoint ℕ)
  nlinarith

/-- Different sequences of natural numbers have different codes. -/
theorem code_injective : Function.Injective fun f : ℕ → ℕ => code fun n => (f n : OnePoint ℕ) := by
  have key : ∀ (n : ℕ) (f g : ℕ → ℕ),
      code (fun n => (f n : OnePoint ℕ)) = code (fun n => (g n : OnePoint ℕ)) → f n = g n := by
    intro n
    induction n with
    | zero =>
      intro f g h
      rcases lt_trichotomy (f 0) (g 0) with h1 | h1 | h1
      · exact absurd h (code_lt h1).ne'
      · exact h1
      · exact absurd h (code_lt h1).ne
    | succ n ih =>
      intro f g h
      have h0 : f 0 = g 0 := by
        rcases lt_trichotomy (f 0) (g 0) with h1 | h1 | h1
        · exact absurd h (code_lt h1).ne'
        · exact h1
        · exact absurd h (code_lt h1).ne
      refine ih (fun n => f (n+1)) (fun n => g (n+1)) ?_
      rw [code_rec, code_rec fun n => (g n : OnePoint ℕ), h0] at h
      have h4 : wt (g 0 : OnePoint ℕ) ≠ 0 := by rw [wt_coe]; positivity
      exact add_left_cancel (mul_left_cancel₀ h4 h)
  exact fun f g h => funext fun n => key n f g h

/-- A finite list followed by the point at infinity. -/
def pad (L : List ℕ) : ℕ → OnePoint ℕ := fun k => if h : k < L.length then ((L[k] : ℕ) : OnePoint ℕ) else OnePoint.infty

/-- The countable set of codes of finite lists. -/
def ends : Set ℝ := range fun L : List ℕ => code (pad L)

/-- A sequence that takes the value infinity has its code in `ends`. -/
theorem code_mem_ends {x : ℕ → OnePoint ℕ} (h : ∃ n, x n = OnePoint.infty) : code x ∈ ends := by
  classical
  let N := Nat.find h
  have hN : x N = OnePoint.infty := Nat.find_spec h
  have hlt : ∀ k < N, ∃ m : ℕ, (m : OnePoint ℕ) = x k := fun k hk =>
    OnePoint.ne_infty_iff_exists.mp (Nat.find_min h hk)
  choose! a ha using hlt
  refine ⟨List.ofFn fun i : Fin N => a i, ?_⟩
  have h1 : ∀ k < N, pad (List.ofFn fun i : Fin N => a i) k = x k := by
    intro k hk
    simp [pad, hk, ha k hk]
  have h2 : pad (List.ofFn fun i : Fin N => a i) N = OnePoint.infty := by simp [pad]
  unfold code
  refine tsum_congr fun n => ?_
  by_cases hn : n < N
  · exact Finset.prod_congr rfl fun k hk => by rw [h1 k (by have := Finset.mem_range.mp hk; omega)]
  · have hm : N ∈ Finset.range (n+1) := Finset.mem_range.mpr (by omega)
    rw [Finset.prod_eq_zero hm (by rw [h2, wt_infty]), Finset.prod_eq_zero hm (by rw [hN, wt_infty])]

/-- The sequences whose codes lie in a closed set missing `ends` have a common bound. -/
theorem bounded_of_closed {S : Set ℝ} (hS : IsClosed S) (hd : Disjoint S ends) :
    ∃ g : ℕ → ℕ, ∀ f : ℕ → ℕ, code (fun n => (f n : OnePoint ℕ)) ∈ S → ∀ n, f n ≤ g n := by
  have hC : IsCompact (code ⁻¹' S) := (hS.preimage continuous_code).isCompact
  have key : ∀ n, ∃ b : ℕ, ∀ m : ℕ, (m : OnePoint ℕ) ∈ (fun x : ℕ → OnePoint ℕ => x n) '' (code ⁻¹' S) → m ≤ b := by
    intro n
    have hc : IsClosed ((fun x : ℕ → OnePoint ℕ => x n) '' (code ⁻¹' S)) :=
      (hC.image (continuous_apply n)).isClosed
    have hi : OnePoint.infty ∉ (fun x : ℕ → OnePoint ℕ => x n) '' (code ⁻¹' S) := by
      rintro ⟨x, hx, hxn⟩
      exact Set.disjoint_left.mp hd hx (code_mem_ends ⟨n, hxn⟩)
    have ht : Tendsto (fun m : ℕ => (m : OnePoint ℕ)) atTop (𝓝 OnePoint.infty) := by
      have := OnePoint.tendsto_coe_infty (X := ℕ)
      rwa [coclosedCompact_eq_cocompact, cocompact_eq_cofinite, Nat.cofinite_eq_atTop] at this
    obtain ⟨b, hb⟩ := eventually_atTop.mp (ht.eventually (hc.isOpen_compl.mem_nhds hi))
    exact ⟨b, fun m hm => le_of_not_ge fun h => hb m h hm⟩
  choose g hg using key
  exact ⟨g, fun f hf n => hg n (f n) ⟨_, hf, rfl⟩⟩

/-- Countably many sequences have a common eventual bound. -/
theorem countable_bound {ι : Type*} {s : Set ι} (hs : s.Countable) (e : ι → ℕ → ℕ) :
    ∃ g : ℕ → ℕ, ∀ i ∈ s, ∀ᶠ n in atTop, e i n ≤ g n := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, by simp⟩
  obtain ⟨c, rfl⟩ := hs.exists_eq_range hne
  refine ⟨fun n => (Finset.range (n+1)).sup fun k => e (c k) n, ?_⟩
  rintro _ ⟨k, rfl⟩
  filter_upwards [eventually_ge_atTop k] with n hn
  exact Finset.le_sup (f := fun k => e (c k) n) (Finset.mem_range.mpr (by omega))

/-- An unbounded family of size at most `ℵ₁` gives `ℵ₁` sequences of which only countably many
lie eventually below any given one. -/
theorem exists_scale (h : ¬ ∀ F : Set (ℕ → ℕ), #F ≤ ℵ₁ →
      ∃ g : ℕ → ℕ, ∀ f ∈ F, ∀ᶠ n in atTop, f n ≤ g n) :
    ∃ (I : Type) (f : I → ℕ → ℕ), Uncountable I ∧
      ∀ g : ℕ → ℕ, {i | ∀ᶠ n in atTop, f i n ≤ g n}.Countable := by
  obtain ⟨F, hF, hun⟩ : ∃ F : Set (ℕ → ℕ), #F ≤ ℵ₁ ∧
      ∀ g : ℕ → ℕ, ∃ p ∈ F, ¬ ∀ᶠ n in atTop, p n ≤ g n := by
    by_contra hno
    refine h fun F hF => ?_
    by_contra hg
    exact hno ⟨F, hF, fun g => by
      by_contra hp
      exact hg ⟨g, fun p hpF => by_contra fun hb => hp ⟨p, hpF, hb⟩⟩⟩
  have hne : F.Nonempty := by
    obtain ⟨f, hf, _⟩ := hun 0
    exact ⟨f, hf⟩
  let I := (ℵ₁ : Cardinal.{0}).ord.ToType
  have hI : #I = ℵ₁ := mk_ord_toType _
  have hinit : ∀ i : I, (Iic i).Countable := by
    intro i
    have h1 : (Iio i).Countable := by
      rw [← le_aleph0_iff_set_countable, ← lt_aleph_one_iff]
      have h2 := mk_Iio_lt i (by rw [hI, Ordinal.type_toType])
      rwa [hI] at h2
    rw [← Iio_insert]
    exact h1.insert i
  have := hne.to_subtype
  obtain ⟨e, he⟩ : ∃ e : I → F, Function.Surjective e := by
    obtain ⟨j⟩ : Nonempty (F ↪ I) := by rw [← Cardinal.le_def, hI]; exact hF
    exact ⟨Function.invFun j, Function.invFun_surjective j.injective⟩
  choose f hf using fun i : I => countable_bound (hinit i) fun j => (e j : ℕ → ℕ)
  refine ⟨I, f, ?_, fun g => ?_⟩
  · rw [← aleph0_lt_mk_iff, hI]; exact aleph0_lt_aleph_one
  by_contra hT
  obtain ⟨p, hp, hpg⟩ := hun g
  obtain ⟨j, hj⟩ := he ⟨p, hp⟩
  have : ∃ i ∈ {i | ∀ᶠ n in atTop, f i n ≤ g n}, j ≤ i := by
    by_contra! hno
    exact hT ((hinit j).mono fun i hi => (hno i hi).le)
  obtain ⟨i, hi, hji⟩ := this
  apply hpg
  have h1 := hf i j hji
  rw [hj] at h1
  filter_upwards [h1, hi] with n a b using a.trans b

theorem concentrated (h : ¬ ∀ F : Set (ℕ → ℕ), #F ≤ ℵ₁ →
      ∃ g : ℕ → ℕ, ∀ f ∈ F, ∀ᶠ n in atTop, f n ≤ g n) :
    ∃ A D : Set ℝ, ¬ A.Countable ∧ D.Countable ∧
      ∀ S : Set ℝ, IsClosed S → Disjoint S D → (A ∩ S).Countable := by
  obtain ⟨I, f, hI, hf⟩ := exists_scale h
  let c : I → ℝ := fun i => code fun n => (f i n : OnePoint ℕ)
  have small : ∀ S : Set ℝ, IsClosed S → Disjoint S ends → (c ⁻¹' S).Countable := by
    intro S hS hd
    obtain ⟨g, hg⟩ := bounded_of_closed hS hd
    exact (hf g).mono fun i hi => Eventually.of_forall (hg (f i) hi)
  refine ⟨range c, ends, fun hA => ?_, countable_range _, fun S hS hd => ?_⟩
  · have hinj : ∀ v ∈ range c, (c ⁻¹' {v}).Countable := by
      rintro _ ⟨j, rfl⟩
      refine (hf (f j)).mono fun i hi => ?_
      have : f i = f j := code_injective hi
      exact Eventually.of_forall fun n => (congrFun this n).le
    have hall : (⋃ v ∈ range c, c ⁻¹' {v}).Countable := hA.biUnion hinj
    refine not_countable_univ (α := I) (hall.mono fun i _ => ?_)
    exact mem_iUnion₂.mpr ⟨c i, ⟨i, rfl⟩, rfl⟩
  · refine ((small S hS hd).image c).mono ?_
    rintro _ ⟨⟨i, rfl⟩, hi⟩
    exact ⟨i, hi, rfl⟩

end OMA.Conc

/-- An unbounded family of at most `ℵ₁` sequences gives an uncountable concentrated set of reals. -/
theorem OMA.solution : OMA.R_mo_163406_R2.H1 := fun h => OMA.Conc.concentrated h
