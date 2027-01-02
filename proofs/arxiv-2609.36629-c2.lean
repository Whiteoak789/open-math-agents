import OMAStatements.S_arxiv_2609_36629_c2
import Mathlib

/- The rounding bound below is adapted from Mathlib's `GaussianInt.normSq_div_sub_div_lt_one` and
`GaussianInt.norm_mod_lt` (Mathlib, Apache License 2.0), with the constant 1 replaced by 1/2. -/

namespace Kd0Farey

open Complex GaussianInt OMA.S_arxiv_2609_36629_c2

lemma normSq_div_sub_div_le_half (x y : GaussianInt) :
    Complex.normSq ((x / y : ℂ) - ((x / y : GaussianInt) : ℂ)) ≤ 1 / 2 :=
  calc
    Complex.normSq ((x / y : ℂ) - ((x / y : GaussianInt) : ℂ))
    _ = Complex.normSq
      ((x / y : ℂ).re - ((x / y : GaussianInt) : ℂ).re +
        ((x / y : ℂ).im - ((x / y : GaussianInt) : ℂ).im) * I : ℂ) :=
      congr_arg _ <| by apply Complex.ext <;> simp
    _ ≤ Complex.normSq (1 / 2 + 1 / 2 * I) := by
      have : |(2⁻¹ : ℝ)| = 2⁻¹ := abs_of_nonneg (by simp)
      exact normSq_le_normSq_of_re_le_of_im_le
        (by rw [toComplex_re_div]; simp [normSq, this]; simpa using abs_sub_round (x / y : ℂ).re)
        (by rw [toComplex_im_div]; simp [normSq, this]; simpa using abs_sub_round (x / y : ℂ).im)
    _ = 1 / 2 := by simp [normSq]; norm_num

lemma two_norm_mod_le (x : GaussianInt) {y : GaussianInt} (hy : y ≠ 0) :
    2 * Zsqrtd.norm (x % y) ≤ Zsqrtd.norm y := by
  have h0 : (y : ℂ) ≠ 0 := by rwa [Ne, ← toComplex_zero, toComplex_inj]
  have key : ((Zsqrtd.norm (x % y) : ℤ) : ℝ) ≤ ((Zsqrtd.norm y : ℤ) : ℝ) / 2 :=
    calc ((Zsqrtd.norm (x % y) : ℤ) : ℝ)
        = Complex.normSq (x - y * (x / y : GaussianInt) : ℂ) := by simp [mod_def]
      _ = Complex.normSq (y : ℂ) * Complex.normSq (x / y - (x / y : GaussianInt) : ℂ) := by
        rw [← normSq_mul, mul_sub, mul_div_cancel₀ _ h0]
      _ ≤ Complex.normSq (y : ℂ) * (1 / 2) :=
        mul_le_mul_of_nonneg_left (normSq_div_sub_div_le_half _ _) (normSq_nonneg _)
      _ = ((Zsqrtd.norm y : ℤ) : ℝ) / 2 := by rw [intCast_real_norm]; ring
  have : ((2 * Zsqrtd.norm (x % y) : ℤ) : ℝ) ≤ ((Zsqrtd.norm y : ℤ) : ℝ) := by
    push_cast; linarith
  exact_mod_cast this

/-- The map `(x, y) ↦ (a x + y, x)`, the action of `[[a, 1], [1, 0]]` on columns. -/
def step (a : GaussianInt) (v : GaussianInt × GaussianInt) : GaussianInt × GaussianInt :=
  (a * v.1 + v.2, v.1)

lemma step_edge (a : GaussianInt) {v w : GaussianInt × GaussianInt} (h : IsFareyEdge v w) :
    IsFareyEdge (step a v) (step a w) := by
  unfold IsFareyEdge step at *
  have : (a * v.1 + v.2) * w.1 - (a * w.1 + w.2) * v.1 = -(v.1 * w.2 - w.1 * v.2) := by ring
  simp only [this]
  exact h.neg

lemma path_aux (n : ℕ) : ∀ p q : GaussianInt, (Zsqrtd.norm q).natAbs = n → IsCoprime p q →
    ∃ L : List (GaussianInt × GaussianInt),
      (∃ u : GaussianInt, IsUnit u ∧ L.head? = some (u, 0)) ∧
      L.getLast? = some (p, q) ∧
      L.IsChain IsFareyEdge ∧
      (q = 0 → L.length = 1) ∧
      (q ≠ 0 → (2 : ℤ) ^ L.length ≤ 4 * Zsqrtd.norm q) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro p q hn hpq
  by_cases hq : q = 0
  · subst hq
    have hp : IsUnit p := isCoprime_zero_right.1 hpq
    exact ⟨[(p, 0)], ⟨p, hp, rfl⟩, rfl, List.isChain_singleton _, fun _ => rfl,
      fun h => absurd rfl h⟩
  · set a := p / q with ha
    set r := p % q with hr
    have hpr : p = a * q + r := by rw [hr, mod_def, ha]; ring
    have hqr : IsCoprime q r := by
      obtain ⟨u, v, huv⟩ := hpq
      refine ⟨u * a + v, u, ?_⟩
      rw [hpr] at huv
      linear_combination huv
    have hlt : (Zsqrtd.norm r).natAbs < n := by
      rw [← hn]; exact natAbs_norm_mod_lt p hq
    obtain ⟨L', ⟨u, hu, hhead⟩, hlast, hchain, hlen0, hlen⟩ := ih _ hlt q r rfl hqr
    have hne : L' ≠ [] := by rintro rfl; simp at hlast
    refine ⟨(1, 0) :: L'.map (step a), ⟨1, isUnit_one, rfl⟩, ?_, ?_, fun h => absurd h hq, ?_⟩
    · rw [List.getLast?_cons, List.getLast?_map, hlast]
      simp [step, hpr, mul_comm]
    · rw [List.isChain_cons]
      refine ⟨?_, ?_⟩
      · intro y hy
        rw [List.head?_map, hhead] at hy
        simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hy
        subst hy
        unfold IsFareyEdge step
        simpa using hu
      · rw [List.isChain_map]
        exact hchain.imp (fun v w h => step_edge a h)
    · intro _
      have hq1 : 0 < Zsqrtd.norm q := norm_pos.2 hq
      simp only [List.length_cons, List.length_map]
      by_cases hr0 : r = 0
      · rw [hlen0 hr0]; norm_num; omega
      · have h1 := hlen hr0
        have h2 := two_norm_mod_le p hq
        rw [← hr] at h2
        rw [pow_succ]
        linarith

end Kd0Farey

open Kd0Farey in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_36629_c2.main := by
  intro p q hpq
  obtain ⟨L, h1, h2, h3, _, h5⟩ := path_aux _ p q rfl hpq
  exact ⟨L, h1, h2, h3, h5⟩
