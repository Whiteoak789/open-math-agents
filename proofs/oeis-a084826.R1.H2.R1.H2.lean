import OMAReductions.R_oeis_a084826_R1_H2_R1

-- Step oeis-a084826.R1.H2.R1.H2
-- Credit: @Cube-Oakley

-- Eight equal spheres in a cube: the optimal radius is 1/4.
-- J. Schaer, On the densest packing of spheres in a cube, Canad. Math. Bull. 9 (1966) 265-270.
-- https://doi.org/10.4153/CMB-1966-033-0
-- Proof here: one centre per octant, then a linearised sum over the 12 edges of the cube.

namespace A084826Schaer

open OMA.S_oeis_a084826 OMA.R_oeis_a084826_R1_H2_R1 Finset

abbrev O := Fin 3 → Bool

/-- Inward displacement of the coordinate `x` from the corner of its octant. -/
noncomputable def disp (r x : ℝ) : ℝ := if x ≤ 1 / 2 then x - r else 1 - r - x

lemma disp_bd {r x : ℝ} (h1 : r ≤ x) (h2 : x ≤ 1 - r) : 0 ≤ disp r x ∧ disp r x ≤ 1 / 2 - r := by
  unfold disp; split_ifs <;> constructor <;> linarith

lemma same_eq {r x y : ℝ} (hs : (x ≤ 1 / 2 ↔ y ≤ 1 / 2)) :
    (x - y) ^ 2 = (disp r x - disp r y) ^ 2 := by
  unfold disp
  by_cases h : x ≤ 1 / 2
  · rw [if_pos h, if_pos (hs.1 h)]; ring
  · rw [if_neg h, if_neg (fun h' => h (hs.2 h'))]; ring

lemma opp_eq {r x y : ℝ} (hs : ¬ (x ≤ 1 / 2 ↔ y ≤ 1 / 2)) :
    (x - y) ^ 2 = (2 * (1 / 2 - r) - (disp r x + disp r y)) ^ 2 := by
  unfold disp
  by_cases h : x ≤ 1 / 2
  · rw [if_pos h, if_neg (fun h' => hs ⟨fun _ => h', fun _ => h⟩)]; ring
  · have h' : y ≤ 1 / 2 := by by_contra h'; exact hs ⟨fun a => absurd a h, fun a => absurd a h'⟩
    rw [if_neg h, if_pos h']; ring

lemma sq_lt {r : ℝ} (hr : 1 / 4 < r) (h0 : 0 ≤ 1 / 2 - r) : 4 * (1 / 2 - r) ^ 2 < 4 * r ^ 2 := by
  nlinarith

lemma close3 {r : ℝ} (hr : 1 / 4 < r) (h0 : 0 ≤ 1 / 2 - r) (a b : Fin 3 → ℝ)
    (ha : ∀ t, 0 ≤ a t ∧ a t ≤ 1 / 2 - r) (hb : ∀ t, 0 ≤ b t ∧ b t ≤ 1 / 2 - r)
    (hk : 4 * r ^ 2 ≤ ∑ t, (a t - b t) ^ 2) : False := by
  have q : ∑ t, (a t - b t) ^ 2 ≤ ∑ _t : Fin 3, (1 / 2 - r) ^ 2 :=
    sum_le_sum fun t _ => by nlinarith [ha t, hb t, mul_nonneg (ha t).1 (hb t).1]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at q; push_cast at q
  nlinarith [sq_lt hr h0]

lemma edge3 {r : ℝ} (hr : 1 / 4 < r) (h0 : 0 ≤ 1 / 2 - r) (a b q : Fin 3 → ℝ) (t : Fin 3)
    (ha : ∀ t, 0 ≤ a t ∧ a t ≤ 1 / 2 - r) (hb : ∀ t, 0 ≤ b t ∧ b t ≤ 1 / 2 - r)
    (ht : q t = (2 * (1 / 2 - r) - (a t + b t)) ^ 2)
    (hs : ∀ s, s ≠ t → q s = (a s - b s) ^ 2)
    (hk : 4 * r ^ 2 ≤ ∑ s, q s) : 3 * (a t + b t) < ∑ s, (a s + b s) := by
  set h := 1 / 2 - r with hh
  have hlt : 4 * h ^ 2 < 4 * r ^ 2 := sq_lt hr h0
  have per : ∀ s, q s ≤ h * (a s + b s) + (if s = t then 4 * h ^ 2 - 3 * h * (a t + b t) else 0) := by
    intro s
    obtain ⟨a0, a1⟩ := ha s
    obtain ⟨b0, b1⟩ := hb s
    split_ifs with e
    · subst e
      rw [ht]
      nlinarith [mul_nonneg (add_nonneg a0 b0) (add_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 b1))]
    · rw [hs s e]
      nlinarith [mul_nonneg a0 b0, mul_nonneg a0 (sub_nonneg.2 a1), mul_nonneg b0 (sub_nonneg.2 b1)]
  have tot := sum_le_sum fun s (_ : s ∈ univ) => per s
  rw [sum_add_distrib, ← mul_sum, sum_ite_eq' univ t] at tot
  simp only [mem_univ, if_true] at tot
  have : h * (3 * (a t + b t)) < h * ∑ s, (a s + b s) := by linarith
  exact lt_of_mul_lt_mul_left this h0

def flip (o : O) (t : Fin 3) : O := Function.update o t (!o t)

lemma flip_flip (o : O) (t : Fin 3) : flip (flip o t) t = o := by
  revert o t; decide

lemma flip_ne (o : O) (t : Fin 3) : flip o t ≠ o := by
  revert o t; decide

lemma flip_self (o : O) (t : Fin 3) : flip o t t = !o t := by
  revert o t; decide

lemma flip_other (o : O) (t s : Fin 3) (h : s ≠ t) : flip o t s = o s := by
  revert o t s; decide

lemma sum_flip (t : Fin 3) (g : O → ℝ) : ∑ o, g (flip o t) = ∑ o, g o :=
  Fintype.sum_equiv ⟨fun o => flip o t, fun o => flip o t, fun o => flip_flip o t,
    fun o => flip_flip o t⟩ _ _ (fun _ => rfl)

lemma fits8_le {r : ℝ} (hr : 0 < r) (h : Fits 8 r) : r ≤ 1 / 4 := by
  by_contra hcon
  have hr4 : 1 / 4 < r := not_le.mp hcon
  obtain ⟨c, hc, hd⟩ := h
  have hh : 0 ≤ 1 / 2 - r := by linarith [(hc 0 0).1, (hc 0 0).2]
  let f : Fin 8 → O := fun i t => decide (c i t ≤ 1 / 2)
  have bd : ∀ i t, 0 ≤ disp r (c i t) ∧ disp r (c i t) ≤ 1 / 2 - r :=
    fun i t => disp_bd (hc i t).1 (hc i t).2
  have key : ∀ i j, i ≠ j → 4 * r ^ 2 ≤ ∑ t, (c i t - c j t) ^ 2 := by
    intro i j hij
    rw [Fin.sum_univ_three]; exact four_sq_le hr.le (hd i j hij)
  have inj : Function.Injective f := by
    intro i j e
    by_contra hij
    refine close3 hr4 hh _ _ (bd i) (bd j) ?_
    refine (key i j hij).trans (le_of_eq (sum_congr rfl fun t _ => same_eq ?_))
    simpa [f] using congrFun e t
  have bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2 ⟨inj, by simp⟩
  obtain ⟨g, hg⟩ : ∃ g : O → Fin 8, ∀ o, f (g o) = o :=
    ⟨fun o => (bij.2 o).choose, fun o => (bij.2 o).choose_spec⟩
  let D : O → Fin 3 → ℝ := fun o t => disp r (c (g o) t)
  have E : ∀ (o : O) (t : Fin 3),
      3 * (D o t + D (flip o t) t) < ∑ s, (D o s + D (flip o t) s) := by
    intro o t
    have hne : g o ≠ g (flip o t) := fun e => flip_ne o t (by rw [← hg (flip o t), ← e, hg])
    refine edge3 hr4 hh (D o) (D (flip o t)) _ t (bd _) (bd _) (opp_eq ?_)
      (fun s hs => same_eq ?_) (key _ _ hne)
    · have e : f (g o) t ≠ f (g (flip o t)) t := by rw [hg, hg, flip_self]; cases o t <;> simp
      simpa [f] using e
    · have e : f (g o) s = f (g (flip o t)) s := by rw [hg, hg, flip_other o t s hs]
      simpa [f] using e
  have tot : ∑ t : Fin 3, ∑ o : O, 3 * (D o t + D (flip o t) t) <
      ∑ t : Fin 3, ∑ o : O, ∑ s, (D o s + D (flip o t) s) :=
    sum_lt_sum_of_nonempty univ_nonempty fun t _ =>
      sum_lt_sum_of_nonempty univ_nonempty fun o _ => E o t
  have L : ∀ t, ∑ o : O, 3 * (D o t + D (flip o t) t) = 6 * ∑ o, D o t := by
    intro t
    rw [← mul_sum, sum_add_distrib, sum_flip t (fun o => D o t)]; ring
  have R : ∀ t, ∑ o : O, ∑ s, (D o s + D (flip o t) s) = 2 * ∑ s, ∑ o, D o s := by
    intro t
    simp only [sum_add_distrib]
    rw [sum_flip t (fun o => ∑ s, D o s), sum_comm]; ring
  simp only [L, R] at tot
  rw [← mul_sum] at tot
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at tot
  push_cast at tot
  linarith

end A084826Schaer

theorem OMA.solution : OMA.R_oeis_a084826_R1_H2_R1.H2 :=
  OMA.R_oeis_a084826_R1_H2_R1.rad_le (by norm_num) fun _ hr h => A084826Schaer.fits8_le hr h
