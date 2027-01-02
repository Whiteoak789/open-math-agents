import OMAReductions.R_Borsuk_borsuk_conjecture_four_R3_H2_R2

/-!
# Borsuk covers for thin sets in four dimensions

An elementary coordinate argument for H2 of the following reduction.
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Borsuk.borsuk_conjecture.four.R3.H2.R2.lean

Bisect the two unrestricted coordinates of a slab, or cut the axial
coordinate of a tube into fifths. Parseval gives a common diameter bound
for the cells. The argument does not require unit diameter or closedness.
-/

open Metric Bornology Borsuk
open scoped RealInnerProductSpace
open OMA.R_Borsuk_borsuk_conjecture_four_R3_H2_R2

namespace ThinCover

private abbrev E := EuclideanSpace ℝ (Fin 4)

/-- Closed intervals allow a point at the upper endpoint of the last cell. -/
private lemma cell {w z : ℝ} (hz : 0 ≤ z) (n : ℕ) (hn : 0 < n) (h : z ≤ n * w) :
    ∃ i : Fin n, (i.val : ℝ) * w ≤ z ∧ z ≤ i.val * w + w := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at h
    by_cases hl : (k : ℝ) * w ≤ z
    · exact ⟨Fin.last k, hl, h⟩
    · have hk : 0 < k := by
        by_contra! hk
        have : k = 0 := by omega
        simp [this, hz] at hl
      obtain ⟨i, hi⟩ := ih hk (le_of_not_ge hl)
      exact ⟨i.castSucc, hi⟩

/-- Split one projection into n cells, using its infimum as origin. -/
private lemma cut {s : Set E} (hb : IsBounded s) (v : E) (hv : ‖v‖ = 1)
    (n : ℕ) (hn : 0 < n) :
    ∃ f : s → Fin n, ∀ x y : s, f x = f y →
      ⟪x.val - y.val, v⟫ ^ 2 ≤ (diam s / n) ^ 2 := by
  let p : s → ℝ := fun x => ⟪x.val, v⟫
  have diff (x y : s) : p x - p y ≤ diam s := by
    change ⟪x.val, v⟫ - ⟪y.val, v⟫ ≤ _
    rw [← inner_sub_left]
    refine (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans ?_)
    rw [hv, mul_one, ← dist_eq_norm]
    exact dist_le_diam_of_mem hb x.property y.property
  let a := sInf (Set.range p)
  have locate (x : s) : ∃ i : Fin n, (i.val : ℝ) * (diam s / n) ≤ p x - a ∧
      p x - a ≤ i.val * (diam s / n) + diam s / n := by
    have low : p x - diam s ∈ lowerBounds (Set.range p) := by
      rintro _ ⟨y, rfl⟩
      linarith only [diff x y]
    have h₁ : a ≤ p x := csInf_le ⟨_, low⟩ ⟨x, rfl⟩
    have h₂ : p x - diam s ≤ a := le_csInf ⟨_, x, rfl⟩ low
    apply cell (sub_nonneg.mpr h₁) n hn
    rw [mul_div_cancel₀ _ (by positivity : (n : ℝ) ≠ 0)]
    linarith only [h₂]
  choose f hf using locate
  refine ⟨f, fun x y hxy => ?_⟩
  have hx := hf x
  rw [hxy] at hx
  rw [inner_sub_left]
  change (p x - p y) ^ 2 ≤ _
  apply sq_le_sq' <;> linarith only [hx.1, hx.2, (hf y).1, (hf y).2]

/-- Pad a coloring with unused labels if fewer than five colors suffice. -/
private lemma cover {s : Set E} (hb : IsBounded s) (ht : s.Nontrivial)
    {ι : Type} [Fintype ι] (f : s → ι) (hn : Fintype.card ι ≤ 5)
    {q : ℝ} (hq : q < diam s ^ 2)
    (h : ∀ x y : s, f x = f y → dist x.val y.val ^ 2 ≤ q) :
    HasBorsukCover 5 s := by
  obtain ⟨e⟩ : Nonempty (ι ↪ Fin 5) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hn)
  refine hasBorsukCover_of_dist_le hb ht ((Real.sqrt_lt' (diam_pos_of_nontrivial hb ht)).mpr hq)
    (fun i => Subtype.val '' {x : s | e (f x) = i}) ?_ ?_
  · intro x hx
    exact Set.mem_iUnion.mpr ⟨e (f ⟨x, hx⟩), ⟨x, hx⟩, rfl, rfl⟩
  · rintro i _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact Real.le_sqrt_of_sq_le (h x y (e.injective (Eq.trans hx (Eq.symm hy))))

private lemma parseval {u : Fin 4 → E} (hu : Orthonormal ℝ u) (x y : E) :
    dist x y ^ 2 = ⟪x - y, u 0⟫ ^ 2 + ⟪x - y, u 1⟫ ^ 2 +
      ⟪x - y, u 2⟫ ^ 2 + ⟪x - y, u 3⟫ ^ 2 := by
  have hs := hu.linearIndependent.span_eq_top_of_card_eq_finrank (by simp [E])
  have h := (OrthonormalBasis.mk hu hs.ge).sum_sq_inner_left (x - y)
  rw [OrthonormalBasis.coe_mk, Fin.sum_univ_four] at h
  rw [dist_eq_norm]
  exact h.symm

private lemma sq_bound {a w : ℝ} (h : |a| ≤ w) : a ^ 2 ≤ w ^ 2 :=
  sq_le_sq.mpr (h.trans (le_abs_self w))

end ThinCover

open ThinCover

theorem OMA.solution : OMA.R_Borsuk_borsuk_conjecture_four_R3_H2_R2.H2 := by
  rintro s hb ht _ ⟨u, hn, ho, hw⟩
  have hu : Orthonormal ℝ u := ⟨hn, fun i j => ho i j⟩
  rcases hw with ⟨w₂, w₃, _, _, hlt, h₂, h₃⟩ | ⟨w₁, w₂, w₃, _, _, _, hlt, h₁, h₂, h₃⟩
  · obtain ⟨f, hf⟩ := cut hb (u 0) (hn 0) 2 (by decide)
    obtain ⟨g, hg⟩ := cut hb (u 1) (hn 1) 2 (by decide)
    refine cover hb ht (fun x => (f x, g x)) (by simp)
      (q := 2 * (diam s / 2) ^ 2 + w₂ ^ 2 + w₃ ^ 2) (by linarith only [hlt]) ?_
    intro x y h
    have h0 := hf x y (congrArg Prod.fst h)
    have h1 := hg x y (congrArg Prod.snd h)
    norm_num at h0 h1
    rw [parseval hu]
    linarith only [h0, h1, sq_bound (h₂ _ x.property _ y.property),
      sq_bound (h₃ _ x.property _ y.property)]
  · obtain ⟨f, hf⟩ := cut hb (u 0) (hn 0) 5 (by decide)
    refine cover hb ht f (by simp)
      (q := (diam s / 5) ^ 2 + w₁ ^ 2 + w₂ ^ 2 + w₃ ^ 2) (by linarith only [hlt]) ?_
    intro x y h
    have h0 := hf x y h
    norm_num at h0
    rw [parseval hu]
    linarith only [h0, sq_bound (h₁ _ x.property _ y.property),
      sq_bound (h₂ _ x.property _ y.property), sq_bound (h₃ _ x.property _ y.property)]
