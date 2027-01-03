import OMAStatements.S_mo_433694
import Mathlib

-- Problem: mo-433694
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_433694 Module Filter Topology
open scoped ContDiff

namespace ConformalElim

variable {A V : Type} [CommRing A] [Algebra ℝ A] [AddCommGroup V] [Module ℝ V]

lemma firstRelation [Module.Finite ℝ V] (v : ℕ → V) :
    ∃ (m : ℕ) (a : Fin m → ℝ), m ≤ finrank ℝ V ∧
      LinearIndependent ℝ (fun i : Fin m => v i.val) ∧
      ∑ i, a i • v i.val = v m := by
  by_contra! h
  have hi (m : ℕ) : LinearIndependent ℝ (fun i : Fin m => v i.val) := by
    induction m with
    | zero => exact linearIndependent_empty_type
    | succ m ih =>
      have hm : m ≤ finrank ℝ V := by simpa using ih.fintype_card_le_finrank
      rw [← Fin.snoc_init_self (fun i : Fin (m+1) => v i.val)]
      apply ih.finSnoc
      intro hx
      obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hx
      exact h m a hm ih ha
  simpa using (hi (finrank ℝ V + 1)).fintype_card_le_finrank

lemma transfer (C : Calculus A V) (n : ℕ) (S : A) (m : ℕ) (a : Fin m → ℝ)
    (ha : ∑ i, a i • C.D (scalar C S i.val) = C.D (scalar C S m))
    (w : A) (hw : ConformalData C n S w) : Equation C n S a w := by
  obtain ⟨X, x, hx, hS, hp⟩ := hw
  have hr (i : ℕ) : response C n S w i = X (scalar C S i) := by
    induction i with
    | zero => exact hS.symm
    | succ i ih => rw [response, ih, scalar, hp]
  unfold Equation
  simp only [hr, hx]
  simpa only [map_sum, map_smul, smul_eq_mul] using congrArg x ha

-- Include one extra hyperplane so x is nonzero even for the empty family.
lemma direction [Nontrivial V] (C : Calculus A V) {m : ℕ}
    (v : Fin m → V) (hv : LinearIndependent ℝ v) :
    ∃ d, C.B d d ≠ 0 ∧ ∀ i, C.B (v i) d ≠ 0 := by
  have sep (u : V) (hu : u ≠ 0) : ∃ y, C.B u y ≠ 0 := by
    by_contra! h
    apply hu
    apply C.regular
    ext y
    simp [h]
  obtain ⟨u, hu⟩ := exists_ne (0 : V)
  let w : Option (Fin m) → V := fun i => i.elim u v
  have hw (i) : w i ≠ 0 := by
    cases i with
    | none => exact hu
    | some j => exact hv.ne_zero j
  obtain ⟨x, hx⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
    (fun i => C.B (w i)) (fun i => sep _ (hw i))
  have hxv (i) : C.B (v i) x ≠ 0 := hx (some i)
  by_cases hxx : C.B x x = 0
  · have hn : x ≠ 0 := by
      intro he
      exact hx none (by rw [he, map_zero])
    obtain ⟨y, hy⟩ := sep x hn
    have hf : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, C.B (v i) x + t * C.B (v i) y ≠ 0 := by
      apply eventually_all.mpr
      intro i
      apply ContinuousAt.eventually_ne (by fun_prop)
      simpa using hxv i
    have hg : ∀ᶠ t : ℝ in 𝓝 0, 2 * C.B x y + t * C.B y y ≠ 0 := by
      apply ContinuousAt.eventually_ne (by fun_prop)
      simpa using mul_ne_zero (two_ne_zero : (2 : ℝ) ≠ 0) hy
    have ht : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 := self_mem_nhdsWithin
    obtain ⟨t, ht0, ht1, ht2⟩ := (ht.and ((hf.and hg).filter_mono nhdsWithin_le_nhds)).exists
    refine ⟨x + t • y, ?_, fun i => ?_⟩
    · rw [show C.B (x + t • y) (x + t • y) = t * (2 * C.B x y + t * C.B y y) by
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          smul_eq_mul, hxx, C.symm y x]
        ring]
      exact mul_ne_zero ht0 ht2
    · simpa only [map_add, map_smul, smul_eq_mul] using ht1 i
  · exact ⟨x, hxx, hxv⟩

lemma pairPower (C : Calculus A V) (u z : A) (k : ℕ) :
    C.pair u (z ^ (k+1)) = (k+1 : A) * z^k * C.pair u z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ z (k+1), C.product, ih, pow_succ, Nat.cast_succ]
    ring

lemma lapPower (C : Calculus A V) (z : A) (k : ℕ) :
    C.lap (z^(k+2)) =
      z^k * ((k+2 : A) * (z * C.lap z + (k+1 : A) * C.pair z z)) := by
  induction k with
  | zero =>
    rw [zero_add, pow_two, C.lapProduct, Nat.cast_zero]
    ring
  | succ k ih =>
    rw [pow_succ z (k+2), C.lapProduct, ih, C.swap (z^(k+2)) z,
      pairPower C z z (k+1), Nat.cast_succ]
    ring

-- With i+k=m the i-th response vanishes to order k, with nonzero leading term.
lemma factor (C : Calculus A V) {n m : ℕ} (hn : 0 < n) (S z : A)
    (hz : C.ev z = 0) (hzz : C.ev (C.pair z z) ≠ 0)
    (hp : ∀ i < m, C.ev (C.pair (scalar C S i) z) ≠ 0)
    (i k : ℕ) (hik : i+k=m) :
    ∃ b, response C n S (z^(m+2)) i = z^k * b ∧ C.ev b ≠ 0 := by
  induction i generalizing k with
  | zero =>
    rw [zero_add] at hik
    subst k
    refine ⟨-(n : A) * ((m+2 : A) * (z * C.lap z + (m+1 : A) * C.pair z z))
      - S * z^2, ?_, ?_⟩
    · rw [response, lapPower, pow_add]
      ring
    · simp [map_ofNat, hz, hzz, hn.ne', show (m : ℝ) + 2 ≠ 0 by positivity,
        show (m : ℝ) + 1 ≠ 0 by positivity]
  | succ i ih =>
    obtain ⟨b, hb, hb0⟩ := ih (k+1) (by omega)
    let s := scalar C S i
    refine ⟨2 * (((k+1 : A) * C.pair s z) * b + z * C.pair s b)
      - z^(i+3) * scalar C S (i+1), ?_, ?_⟩
    · rw [response, hb, C.product, pairPower,
        show z^(m+2) = z^k * z^(i+3) by rw [← pow_add, show k+(i+3) = m+2 by omega],
        pow_succ z k]
      dsimp only [s]
      ring
    · have hs : C.ev (C.pair s z) ≠ 0 := hp i (by omega)
      simp [map_ofNat, hz, hs, hb0, show (k : ℝ) + 1 ≠ 0 by positivity]

lemma witness [Nontrivial V] (C : Calculus A V) {n : ℕ} (hn : 0 < n)
    (S : A) {m : ℕ} (a : Fin m → ℝ)
    (hi : LinearIndependent ℝ (fun i : Fin m => C.D (scalar C S i.val))) :
    ∃ z, C.ev z = 0 ∧ ¬ Equation C n S a (z^(m+2)) := by
  obtain ⟨d, hd, hv⟩ := direction C _ hi
  obtain ⟨z, hz, hdz⟩ := C.coordinates d
  have hzz : C.ev (C.pair z z) ≠ 0 := by rwa [C.atPoint, hdz]
  have hp (i : ℕ) (h : i < m) : C.ev (C.pair (scalar C S i) z) ≠ 0 := by
    rw [C.atPoint, hdz]
    exact hv ⟨i, h⟩
  have hf := factor C hn S z hz hzz hp
  refine ⟨z, hz, ?_⟩
  intro he
  have hzero (i : Fin m) : C.ev (response C n S (z^(m+2)) i.val) = 0 := by
    obtain ⟨b, hb, _⟩ := hf i.val (m-i.val) (by omega)
    rw [hb, map_mul, map_pow, hz, zero_pow (by omega : m-i.val ≠ 0), zero_mul]
  obtain ⟨b, hb, hb0⟩ := hf m 0 rfl
  unfold Equation at he
  simp only [hzero, mul_zero, Finset.sum_const_zero, hb, pow_zero, one_mul] at he
  exact hb0 he.symm

lemma primitive (w : ℝ → ℝ) (hw : ContDiff ℝ ∞ w) :
    ∃ X : ℝ → ℝ, ContDiff ℝ ∞ X ∧ ∀ t, 2 * deriv X t = w t := by
  let f := fun t => w t / 2
  let X := fun t => ∫ s in (0 : ℝ)..t, f s
  have hf : Continuous f := (hw.div_const 2).continuous
  have hd (t : ℝ) : HasDerivAt X (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  have h : deriv X = f := funext fun t => (hd t).deriv
  refine ⟨X, contDiff_infty_iff_deriv.mpr ⟨fun t => (hd t).differentiableAt, ?_⟩, ?_⟩
  · rw [h]
    exact hw.div_const 2
  · intro t
    rw [h]
    dsimp [f]
    ring

end ConformalElim

open ConformalElim

theorem OMA.solution : type_of% @OMA.S_mo_433694.main := by
  refine ⟨?_, primitive⟩
  intro R W _ _ _ _ _ C n hn hdim S
  haveI : Nontrivial W := (finrank_pos_iff (R := ℝ)).mp (by omega)
  obtain ⟨m, a, hm, hi, ha⟩ := firstRelation (fun i => C.D (scalar C S i))
  exact ⟨transfer C n S, m, a, hm.trans_eq hdim, hi, ha,
    transfer C n S m a ha, witness C hn S a hi⟩
