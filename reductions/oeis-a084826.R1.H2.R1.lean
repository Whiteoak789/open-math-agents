import OMAReductions.R_oeis_a084826_R1

-- Reduction oeis-a084826.R1.H2.R1 of step oeis-a084826.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a084826_R1_H2_R1

open OMA.S_oeis_a084826

/-- No packing of `k` equal balls in the unit cube with `11 <= k <= 30` beats the simple cubic
lattice density `pi / 6`, that is, `8 k r ^ 3 <= 1` for the optimal radius `r`. -/
def H1 : Prop := ∀ k : ℕ, 11 ≤ k → k ≤ 30 → 8 * (k : ℝ) * rad k ^ 3 ≤ 1

/-- Eight equal balls in the unit cube have radius at most `1 / 4` (Schaer, 1966). -/
def H2 : Prop := rad 8 ≤ 1 / 4

/-- The odd values from `33` to `63`. -/
def H3 : Prop := ∀ m : ℕ, m % 2 ≠ 0 → 33 ≤ m → m ≤ 63 →
    (IsRecord m ↔ m ∈ ({2, 3, 4, 6, 7, 8, 31, 32, 48, 60, 61, 62, 63} : Finset ℕ))

/-! Basic facts about `Fits`, `rad` and `density`. -/

lemma dist_sq_eq' (x y : EuclideanSpace ℝ (Fin 3)) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_three, Real.dist_eq, sq_abs]

lemma four_sq_le {x y : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr : 0 ≤ r)
    (h : 2 * r ≤ dist x y) :
    4 * r ^ 2 ≤ (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 := by
  rw [← dist_sq_eq']
  nlinarith

lemma le_dist_of_sq {x y : EuclideanSpace ℝ (Fin 3)} {d : ℝ}
    (h : d ^ 2 ≤ (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2) : d ≤ dist x y := by
  have h2 := dist_sq_eq' x y
  have h3 : 0 ≤ dist x y := dist_nonneg
  nlinarith

lemma sq_sub_le {a b lo hi : ℝ} (ha : lo ≤ a ∧ a ≤ hi) (hb : lo ≤ b ∧ b ≤ hi) :
    (a - b) ^ 2 ≤ (hi - lo) ^ 2 := by
  nlinarith [mul_nonneg (add_nonneg (sub_nonneg.2 ha.2) (sub_nonneg.2 hb.1))
    (add_nonneg (sub_nonneg.2 hb.2) (sub_nonneg.2 ha.1))]

lemma fits_le_half {m : ℕ} {r : ℝ} (hm : 0 < m) (h : Fits m r) : r ≤ 1 / 2 := by
  obtain ⟨c, hc, -⟩ := h
  have := hc ⟨0, hm⟩ 0
  linarith [this.1, this.2]

lemma le_rad {m : ℕ} (hm : 0 < m) {r : ℝ} (hr : 0 < r) (h : Fits m r) : r ≤ rad m :=
  le_csSup ⟨1 / 2, fun _ hx => fits_le_half hm hx.2⟩ ⟨hr, h⟩

lemma rad_le {m : ℕ} {R : ℝ} (hR : 0 ≤ R) (h : ∀ r, 0 < r → Fits m r → r ≤ R) :
    rad m ≤ R :=
  Real.sSup_le (fun r hr => h r hr.1 hr.2) hR

lemma rad_nonneg (m : ℕ) : 0 ≤ rad m :=
  Real.sSup_nonneg (fun _ hr => hr.1.le)

lemma density_eq (m : ℕ) : density m = (4 / 3 * Real.pi) * ((m : ℝ) * rad m ^ 3) := by
  unfold density; ring

lemma density_lt_iff (k m : ℕ) :
    density k < density m ↔ (k : ℝ) * rad k ^ 3 < (m : ℝ) * rad m ^ 3 := by
  rw [density_eq, density_eq]
  constructor
  · intro h; exact lt_of_mul_lt_mul_left h (by positivity)
  · intro h; exact mul_lt_mul_of_pos_left h (by positivity)

lemma fits_succ {m : ℕ} {r : ℝ} (h : Fits (m + 1) r) : Fits m r := by
  obtain ⟨c, hc, hd⟩ := h
  exact ⟨fun i => c i.castSucc, fun i t => hc _ t,
    fun i j hij => hd _ _ (fun e => hij (Fin.castSucc_injective _ e))⟩

lemma v3_0 (x y z : ℝ) : (![x, y, z] : Fin 3 → ℝ) 0 = x := rfl
lemma v3_1 (x y z : ℝ) : (![x, y, z] : Fin 3 → ℝ) 1 = y := rfl
lemma v3_2 (x y z : ℝ) : (![x, y, z] : Fin 3 → ℝ) 2 = z := rfl

lemma coords_of {x : EuclideanSpace ℝ (Fin 3)} {lo hi : ℝ} (h0 : lo ≤ x 0 ∧ x 0 ≤ hi)
    (h1 : lo ≤ x 1 ∧ x 1 ≤ hi) (h2 : lo ≤ x 2 ∧ x 2 ≤ hi) : ∀ t, lo ≤ x t ∧ x t ≤ hi := by
  intro t
  fin_cases t
  · exact h0
  · exact h1
  · exact h2

/-! Explicit packings (lower bounds for `rad`). -/

lemma fits3 : Fits 3 (2928 / 10000) := by
  refine ⟨![!₂[2928 / 10000, 2928 / 10000, 2928 / 10000],
    !₂[7072 / 10000, 7072 / 10000, 2928 / 10000],
    !₂[7072 / 10000, 2928 / 10000, 7072 / 10000]], ?_, ?_⟩
  · intro i t
    fin_cases i <;> fin_cases t <;> norm_num
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | (apply le_dist_of_sq; simp; norm_num)

lemma fits4 : Fits 4 (2928 / 10000) := by
  refine ⟨![!₂[2928 / 10000, 2928 / 10000, 2928 / 10000],
    !₂[7072 / 10000, 7072 / 10000, 2928 / 10000],
    !₂[7072 / 10000, 2928 / 10000, 7072 / 10000],
    !₂[2928 / 10000, 7072 / 10000, 7072 / 10000]], ?_, ?_⟩
  · intro i t
    fin_cases i <;> fin_cases t <;> norm_num
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | (apply le_dist_of_sq; simp; norm_num)

lemma fits8 : Fits 8 (1 / 4) := by
  refine ⟨![!₂[1 / 4, 1 / 4, 1 / 4], !₂[3 / 4, 1 / 4, 1 / 4],
    !₂[1 / 4, 3 / 4, 1 / 4], !₂[3 / 4, 3 / 4, 1 / 4],
    !₂[1 / 4, 1 / 4, 3 / 4], !₂[3 / 4, 1 / 4, 3 / 4],
    !₂[1 / 4, 3 / 4, 3 / 4], !₂[3 / 4, 3 / 4, 3 / 4]], ?_, ?_⟩
  · intro i t
    fin_cases i <;> fin_cases t <;> norm_num
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | (apply le_dist_of_sq; simp; norm_num)

lemma fits7 : Fits 7 (1 / 4) := fits_succ fits8

set_option maxRecDepth 100000 in
/-- The face-centred cubic sites `(a, b, c) / 3` with `a + b + c` even, except `(3, 3, 2)`,
coded as `16 a + 4 b + c`: codes are below `64` and distinct sites differ by at least `2`
in squared lattice distance. -/
lemma fcc31_facts (v : Fin 31 → ℕ) (hv : v = ![0, 2, 5, 7, 8, 10, 13, 15, 17, 19, 20, 22, 25,
    27, 28, 30, 32, 34, 37, 39, 40, 42, 45, 47, 49, 51, 52, 54, 57, 59, 60]) :
    (∀ i, v i < 64) ∧ ∀ i j : Fin 31, i ≠ j →
      2 ≤ (v i / 16 - v j / 16 + (v j / 16 - v i / 16)) ^ 2 +
        (v i / 4 % 4 - v j / 4 % 4 + (v j / 4 % 4 - v i / 4 % 4)) ^ 2 +
        (v i % 4 - v j % 4 + (v j % 4 - v i % 4)) ^ 2 := by
  subst hv
  exact ⟨by decide, by decide +kernel⟩

lemma coord_sq (r w : ℝ) (x y : ℕ) :
    (r + w * (x : ℝ) - (r + w * (y : ℝ))) ^ 2 = w ^ 2 * ((x - y + (y - x) : ℕ) : ℝ) ^ 2 := by
  rcases le_total x y with h | h
  · have e : x - y + (y - x) = y - x := by omega
    rw [e, Nat.cast_sub h]; ring
  · have e : x - y + (y - x) = x - y := by omega
    rw [e, Nat.cast_sub h]; ring

/-- Thirty-one balls of radius `0.1601`: sites `0.1601 + 0.2266 * (a, b, c)`. -/
lemma fits31 : Fits 31 (1601 / 10000) := by
  obtain ⟨v, hv⟩ : ∃ v : Fin 31 → ℕ, v = ![0, 2, 5, 7, 8, 10, 13, 15, 17, 19, 20, 22, 25,
      27, 28, 30, 32, 34, 37, 39, 40, 42, 45, 47, 49, 51, 52, 54, 57, 59, 60] := ⟨_, rfl⟩
  obtain ⟨hlt, hsep⟩ := fcc31_facts v hv
  refine ⟨fun i => !₂[1601 / 10000 + 2266 / 10000 * ((v i / 16 : ℕ) : ℝ),
      1601 / 10000 + 2266 / 10000 * ((v i / 4 % 4 : ℕ) : ℝ),
      1601 / 10000 + 2266 / 10000 * ((v i % 4 : ℕ) : ℝ)], ?_, ?_⟩
  · intro i
    have hl := hlt i
    have a0 : ((v i / 16 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (show v i / 16 ≤ 3 by omega)
    have a1 : ((v i / 4 % 4 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (show v i / 4 % 4 ≤ 3 by omega)
    have a2 : ((v i % 4 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (show v i % 4 ≤ 3 by omega)
    have z0 : (0 : ℝ) ≤ ((v i / 16 : ℕ) : ℝ) := Nat.cast_nonneg _
    have z1 : (0 : ℝ) ≤ ((v i / 4 % 4 : ℕ) : ℝ) := Nat.cast_nonneg _
    have z2 : (0 : ℝ) ≤ ((v i % 4 : ℕ) : ℝ) := Nat.cast_nonneg _
    apply coords_of
    · simp only [v3_0]; constructor <;> linarith
    · simp only [v3_1]; constructor <;> linarith
    · simp only [v3_2]; constructor <;> linarith
  · intro i j hij
    apply le_dist_of_sq
    simp only [v3_0, v3_1, v3_2]
    rw [coord_sq, coord_sq, coord_sq]
    have key := hsep i j hij
    have hk : (2 : ℝ) ≤ ((v i / 16 - v j / 16 + (v j / 16 - v i / 16) : ℕ) : ℝ) ^ 2 +
        ((v i / 4 % 4 - v j / 4 % 4 + (v j / 4 % 4 - v i / 4 % 4) : ℕ) : ℝ) ^ 2 +
        ((v i % 4 - v j % 4 + (v j % 4 - v i % 4) : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast key
    nlinarith

/-! Upper bounds for `rad` from pigeonhole arguments. -/

lemma fits2_le {r : ℝ} (hr : 0 < r) (h : Fits 2 r) : r ≤ 8 / 25 := by
  obtain ⟨c, hc, hd⟩ := h
  have key := four_sq_le hr.le (hd 0 1 (by decide))
  have e : ∀ t, (c 0 t - c 1 t) ^ 2 ≤ ((1 - r) - r) ^ 2 := fun t => sq_sub_le (hc 0 t) (hc 1 t)
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  have hh : r ≤ 1 / 2 := by linarith [(hc 0 0).1, (hc 0 0).2]
  nlinarith

lemma rad2_le : rad 2 ≤ 8 / 25 := rad_le (by norm_num) fun _ hr h => fits2_le hr h

lemma rad3_le : rad 3 ≤ 8 / 25 := rad_le (by norm_num) fun _ hr h => fits2_le hr (fits_succ h)

/-- Nine points: two of them share one of the eight sub-cubes. -/
lemma fits9_le {r : ℝ} (hr : 0 < r) (h : Fits 9 r) : r ≤ 2321 / 10000 := by
  obtain ⟨c, hc, hd⟩ := h
  let f : Fin 9 → (Fin 3 → Bool) := fun i t => decide (c i t ≤ 1 / 2)
  have hcard : Fintype.card (Fin 3 → Bool) < Fintype.card (Fin 9) := by simp
  obtain ⟨i, j, hij, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have key := four_sq_le hr.le (hd i j hij)
  have hcoord : ∀ t, (c i t - c j t) ^ 2 ≤ ((1 - 2 * r) / 2) ^ 2 := by
    intro t
    have ht : (c i t ≤ 1 / 2 ↔ c j t ≤ 1 / 2) := by
      have := congrFun hf t
      simpa [f] using this
    by_cases h1 : c i t ≤ 1 / 2
    · have h2 : c j t ≤ 1 / 2 := ht.1 h1
      have := sq_sub_le (lo := r) (hi := 1 / 2) ⟨(hc i t).1, h1⟩ ⟨(hc j t).1, h2⟩
      have hx : (1 / 2 - r) = (1 - 2 * r) / 2 := by ring
      rw [hx] at this; exact this
    · have h2 : ¬ c j t ≤ 1 / 2 := fun h => h1 (ht.2 h)
      have h1' := not_le.mp h1
      have h2' := not_le.mp h2
      have := sq_sub_le (lo := 1 / 2) (hi := 1 - r) ⟨h1'.le, (hc i t).2⟩ ⟨h2'.le, (hc j t).2⟩
      have hx : (1 - r - 1 / 2) = (1 - 2 * r) / 2 := by ring
      rw [hx] at this; exact this
  have e0 := hcoord 0
  have e1 := hcoord 1
  have e2 := hcoord 2
  have hh : r ≤ 1 / 2 := by linarith [(hc i 0).1, (hc i 0).2]
  nlinarith

lemma rad9_le : rad 9 ≤ 2321 / 10000 := rad_le (by norm_num) fun _ hr h => fits9_le hr h

lemma rad10_le : rad 10 ≤ 2321 / 10000 :=
  rad_le (by norm_num) fun _ hr h => fits9_le hr (fits_succ h)

/-! Grid certificates. A coordinate in `[r, r + k w]` lies in one of `k` cells of width `w`;
two points whose cells differ by `d` in a coordinate are within `(d + 1) w` there. A cell pair
is compatible when this crude bound still allows the two points to be far apart; a
kernel-checked search shows that no large family of cells is pairwise compatible. -/

lemma pair_sq {w a b : ℝ} {i j : ℕ} (hw : 0 ≤ w)
    (ha : (i : ℝ) * w ≤ a ∧ a ≤ ((i : ℝ) + 1) * w)
    (hb : (j : ℝ) * w ≤ b ∧ b ≤ ((j : ℝ) + 1) * w) :
    (a - b) ^ 2 ≤ (((i - j + (j - i) : ℕ) : ℝ) + 1) ^ 2 * w ^ 2 := by
  rcases le_total i j with h | h
  · have e : i - j + (j - i) = j - i := by omega
    have hc : ((j - i : ℕ) : ℝ) = (j : ℝ) - i := Nat.cast_sub h
    have hij : (i : ℝ) ≤ j := Nat.cast_le.2 h
    rw [e, hc]
    have h1 : a - b ≤ ((j : ℝ) - i + 1) * w := by
      nlinarith [mul_nonneg (sub_nonneg.2 hij) hw]
    have h2 : -(((j : ℝ) - i + 1) * w) ≤ a - b := by nlinarith
    have := sq_le_sq' h2 h1
    nlinarith [this]
  · have e : i - j + (j - i) = i - j := by omega
    have hc : ((i - j : ℕ) : ℝ) = (i : ℝ) - j := Nat.cast_sub h
    have hij : (j : ℝ) ≤ i := Nat.cast_le.2 h
    rw [e, hc]
    have h1 : a - b ≤ ((i : ℝ) - j + 1) * w := by nlinarith
    have h2 : -(((i : ℝ) - j + 1) * w) ≤ a - b := by
      nlinarith [mul_nonneg (sub_nonneg.2 hij) hw]
    have := sq_le_sq' h2 h1
    nlinarith [this]

lemma close_grid {w r : ℝ} (hw : 0 ≤ w) {p q : EuclideanSpace ℝ (Fin 3)} (ip iq : Fin 3 → ℕ)
    (hp : ∀ t, (ip t : ℝ) * w ≤ p t - r ∧ p t - r ≤ ((ip t : ℝ) + 1) * w)
    (hq : ∀ t, (iq t : ℝ) * w ≤ q t - r ∧ q t - r ≤ ((iq t : ℝ) + 1) * w) (T : ℕ)
    (h : (ip 0 - iq 0 + (iq 0 - ip 0) + 1) ^ 2 + (ip 1 - iq 1 + (iq 1 - ip 1) + 1) ^ 2 +
      (ip 2 - iq 2 + (iq 2 - ip 2) + 1) ^ 2 ≤ T) :
    (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2 ≤ (T : ℝ) * w ^ 2 := by
  have h0 := pair_sq hw (hp 0) (hq 0)
  have h1 := pair_sq hw (hp 1) (hq 1)
  have h2 := pair_sq hw (hp 2) (hq 2)
  have hR : (((ip 0 - iq 0 + (iq 0 - ip 0) : ℕ) : ℝ) + 1) ^ 2 +
      (((ip 1 - iq 1 + (iq 1 - ip 1) : ℕ) : ℝ) + 1) ^ 2 +
      (((ip 2 - iq 2 + (iq 2 - ip 2) : ℕ) : ℝ) + 1) ^ 2 ≤ (T : ℝ) := by
    exact_mod_cast h
  have e : ∀ t, p t - q t = (p t - r) - (q t - r) := fun t => by ring
  rw [e 0, e 1, e 2]
  have hw2 : 0 ≤ w ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hR hw2]

lemma exists_idx3 {w y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 3 * w) :
    ∃ n : ℕ, n < 3 ∧ (n : ℝ) * w ≤ y ∧ y ≤ ((n : ℝ) + 1) * w := by
  by_cases ha : y ≤ w
  · exact ⟨0, by norm_num, by simpa using h0, by simpa using ha⟩
  · have ha' := not_le.mp ha
    by_cases hb : y ≤ 2 * w
    · refine ⟨1, by norm_num, ?_, ?_⟩ <;> push_cast <;> linarith
    · have hb' := not_le.mp hb
      refine ⟨2, by norm_num, ?_, ?_⟩ <;> push_cast <;> linarith

lemma exists_idx4 {w y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 4 * w) :
    ∃ n : ℕ, n < 4 ∧ (n : ℝ) * w ≤ y ∧ y ≤ ((n : ℝ) + 1) * w := by
  by_cases ha : y ≤ w
  · exact ⟨0, by norm_num, by simpa using h0, by simpa using ha⟩
  · have ha' := not_le.mp ha
    by_cases hb : y ≤ 2 * w
    · refine ⟨1, by norm_num, ?_, ?_⟩ <;> push_cast <;> linarith
    · have hb' := not_le.mp hb
      by_cases hc : y ≤ 3 * w
      · refine ⟨2, by norm_num, ?_, ?_⟩ <;> push_cast <;> linarith
      · have hc' := not_le.mp hc
        refine ⟨3, by norm_num, ?_, ?_⟩ <;> push_cast <;> linarith

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- No six cells of the `3 x 3 x 3` grid (coded `9 a + 3 b + c`) are pairwise compatible. -/
theorem noclique3 (S : ℕ → ℕ → ℕ)
    (hS : S = fun a b => (a / 9 - b / 9 + (b / 9 - a / 9) + 1) ^ 2 +
      (a / 3 % 3 - b / 3 % 3 + (b / 3 % 3 - a / 3 % 3) + 1) ^ 2 +
      (a % 3 - b % 3 + (b % 3 - a % 3) + 1) ^ 2) :
    ∀ a0 : Fin 27, ∀ a1 : Fin 27, a0 < a1 → 12 ≤ S a0 a1 →
    ∀ a2 : Fin 27, a1 < a2 → 12 ≤ S a0 a2 → 12 ≤ S a1 a2 →
    ∀ a3 : Fin 27, a2 < a3 → 12 ≤ S a0 a3 → 12 ≤ S a1 a3 → 12 ≤ S a2 a3 →
    ∀ a4 : Fin 27, a3 < a4 → 12 ≤ S a0 a4 → 12 ≤ S a1 a4 → 12 ≤ S a2 a4 → 12 ≤ S a3 a4 →
    ∀ a5 : Fin 27, a4 < a5 → 12 ≤ S a0 a5 → 12 ≤ S a1 a5 → 12 ≤ S a2 a5 → 12 ≤ S a3 a5 →
      12 ≤ S a4 a5 → False := by
  subst hS
  decide +kernel

/-- Six points: some pair lies in incompatible cells of the `3`-grid. -/
lemma g6 {r : ℝ} (hr : 0 < r) (h : Fits 6 r) : 4 * r ^ 2 ≤ 11 * ((1 - 2 * r) / 3) ^ 2 := by
  obtain ⟨c, hc, hd⟩ := h
  have hh : r ≤ 1 / 2 := by linarith [(hc 0 0).1, (hc 0 0).2]
  set w := (1 - 2 * r) / 3 with hw_def
  have hw : 0 ≤ w := by rw [hw_def]; linarith
  have hidx : ∀ (i : Fin 6) (t : Fin 3), ∃ n : ℕ, n < 3 ∧ (n : ℝ) * w ≤ c i t - r ∧
      c i t - r ≤ ((n : ℝ) + 1) * w := fun i t =>
    exists_idx3 (by linarith [(hc i t).1]) (by rw [hw_def]; linarith [(hc i t).2])
  choose ix hix using hidx
  obtain ⟨S, hS⟩ : ∃ S : ℕ → ℕ → ℕ, S = fun a b => (a / 9 - b / 9 + (b / 9 - a / 9) + 1) ^ 2 +
      (a / 3 % 3 - b / 3 % 3 + (b / 3 % 3 - a / 3 % 3) + 1) ^ 2 +
      (a % 3 - b % 3 + (b % 3 - a % 3) + 1) ^ 2 := ⟨_, rfl⟩
  have hself : ∀ a, S a a = 3 := fun a => by rw [hS]; simp
  have hdec : ∀ i j, S (9 * ix i 0 + 3 * ix i 1 + ix i 2) (9 * ix j 0 + 3 * ix j 1 + ix j 2) =
      (ix i 0 - ix j 0 + (ix j 0 - ix i 0) + 1) ^ 2 +
      (ix i 1 - ix j 1 + (ix j 1 - ix i 1) + 1) ^ 2 +
      (ix i 2 - ix j 2 + (ix j 2 - ix i 2) + 1) ^ 2 := by
    intro i j
    have a0 := (hix i 0).1
    have a1 := (hix i 1).1
    have a2 := (hix i 2).1
    have b0 := (hix j 0).1
    have b1 := (hix j 1).1
    have b2 := (hix j 2).1
    have d0 : (9 * ix i 0 + 3 * ix i 1 + ix i 2) / 9 = ix i 0 := by omega
    have d1 : (9 * ix i 0 + 3 * ix i 1 + ix i 2) / 3 % 3 = ix i 1 := by omega
    have d2 : (9 * ix i 0 + 3 * ix i 1 + ix i 2) % 3 = ix i 2 := by omega
    have e0 : (9 * ix j 0 + 3 * ix j 1 + ix j 2) / 9 = ix j 0 := by omega
    have e1 : (9 * ix j 0 + 3 * ix j 1 + ix j 2) / 3 % 3 = ix j 1 := by omega
    have e2 : (9 * ix j 0 + 3 * ix j 1 + ix j 2) % 3 = ix j 2 := by omega
    rw [hS]
    simp only [d0, d1, d2, e0, e1, e2]
  by_contra hcon
  have hcon' : 11 * w ^ 2 < 4 * r ^ 2 := lt_of_not_ge hcon
  have hcomp : ∀ i j, i ≠ j →
      12 ≤ S (9 * ix i 0 + 3 * ix i 1 + ix i 2) (9 * ix j 0 + 3 * ix j 1 + ix j 2) := by
    intro i j hij
    by_contra hne
    rw [hdec] at hne
    have h1 := close_grid hw (ix i) (ix j) (fun t => (hix i t).2) (fun t => (hix j t).2) 11
      (Nat.le_of_lt_succ (not_le.mp hne))
    have h2 := four_sq_le hr.le (hd i j hij)
    push_cast at h1
    linarith
  have hcode : ∀ i, 9 * ix i 0 + 3 * ix i 1 + ix i 2 < 27 := fun i => by
    have := (hix i 0).1
    have := (hix i 1).1
    have := (hix i 2).1
    omega
  let F : Fin 6 → Fin 27 := fun i => ⟨9 * ix i 0 + 3 * ix i 1 + ix i 2, hcode i⟩
  have hFinj : Function.Injective F := by
    intro i j hij
    by_contra hne
    have h1 := hcomp i j hne
    have e : 9 * ix i 0 + 3 * ix i 1 + ix i 2 = 9 * ix j 0 + 3 * ix j 1 + ix j 2 :=
      congrArg Fin.val hij
    rw [← e, hself] at h1
    omega
  have hcard : (Finset.univ.image F).card = 6 := by
    rw [Finset.card_image_of_injective _ hFinj]; simp
  set g := (Finset.univ.image F).orderEmbOfFin hcard with hg_def
  have hg : ∀ p q, p ≠ q → 12 ≤ S (g p) (g q) := by
    intro p q hpq
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (Finset.orderEmbOfFin_mem _ hcard p)
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (Finset.orderEmbOfFin_mem _ hcard q)
    have hij : i ≠ j := by
      rintro rfl
      exact hpq (g.injective (hi.symm.trans hj))
    rw [← hi, ← hj]
    exact hcomp i j hij
  have hm := g.strictMono
  exact noclique3 S hS (g 0) (g 1) (hm (by decide)) (hg 0 1 (by decide))
    (g 2) (hm (by decide)) (hg 0 2 (by decide)) (hg 1 2 (by decide))
    (g 3) (hm (by decide)) (hg 0 3 (by decide)) (hg 1 3 (by decide)) (hg 2 3 (by decide))
    (g 4) (hm (by decide)) (hg 0 4 (by decide)) (hg 1 4 (by decide)) (hg 2 4 (by decide))
      (hg 3 4 (by decide))
    (g 5) (hm (by decide)) (hg 0 5 (by decide)) (hg 1 5 (by decide)) (hg 2 5 (by decide))
      (hg 3 5 (by decide)) (hg 4 5 (by decide))

lemma rad6_le : rad 6 ≤ 2626 / 10000 := by
  apply rad_le (by norm_num)
  intro r hr h
  have hh : r ≤ 1 / 2 := fits_le_half (by norm_num) h
  have := g6 hr h
  nlinarith

lemma rad7_le : rad 7 ≤ 2626 / 10000 := by
  apply rad_le (by norm_num)
  intro r hr h
  have h6 := fits_succ h
  have hh : r ≤ 1 / 2 := fits_le_half (by norm_num) h6
  have := g6 hr h6
  nlinarith

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- No five cells of the `4 x 4 x 4` grid (coded `16 a + 4 b + c`) are pairwise compatible. -/
theorem noclique4 (S : ℕ → ℕ → ℕ)
    (hS : S = fun a b => (a / 16 - b / 16 + (b / 16 - a / 16) + 1) ^ 2 +
      (a / 4 % 4 - b / 4 % 4 + (b / 4 % 4 - a / 4 % 4) + 1) ^ 2 +
      (a % 4 - b % 4 + (b % 4 - a % 4) + 1) ^ 2) :
    ∀ a0 : Fin 64, ∀ a1 : Fin 64, a0 < a1 → 23 ≤ S a0 a1 →
    ∀ a2 : Fin 64, a1 < a2 → 23 ≤ S a0 a2 → 23 ≤ S a1 a2 →
    ∀ a3 : Fin 64, a2 < a3 → 23 ≤ S a0 a3 → 23 ≤ S a1 a3 → 23 ≤ S a2 a3 →
    ∀ a4 : Fin 64, a3 < a4 → 23 ≤ S a0 a4 → 23 ≤ S a1 a4 → 23 ≤ S a2 a4 → 23 ≤ S a3 a4 →
      False := by
  subst hS
  decide +kernel

/-- Five points: some pair lies in incompatible cells of the `4`-grid. -/
lemma g5 {r : ℝ} (hr : 0 < r) (h : Fits 5 r) : 4 * r ^ 2 ≤ 22 * ((1 - 2 * r) / 4) ^ 2 := by
  obtain ⟨c, hc, hd⟩ := h
  have hh : r ≤ 1 / 2 := by linarith [(hc 0 0).1, (hc 0 0).2]
  set w := (1 - 2 * r) / 4 with hw_def
  have hw : 0 ≤ w := by rw [hw_def]; linarith
  have hidx : ∀ (i : Fin 5) (t : Fin 3), ∃ n : ℕ, n < 4 ∧ (n : ℝ) * w ≤ c i t - r ∧
      c i t - r ≤ ((n : ℝ) + 1) * w := fun i t =>
    exists_idx4 (by linarith [(hc i t).1]) (by rw [hw_def]; linarith [(hc i t).2])
  choose ix hix using hidx
  obtain ⟨S, hS⟩ : ∃ S : ℕ → ℕ → ℕ, S = fun a b => (a / 16 - b / 16 + (b / 16 - a / 16) + 1) ^ 2 +
      (a / 4 % 4 - b / 4 % 4 + (b / 4 % 4 - a / 4 % 4) + 1) ^ 2 +
      (a % 4 - b % 4 + (b % 4 - a % 4) + 1) ^ 2 := ⟨_, rfl⟩
  have hself : ∀ a, S a a = 3 := fun a => by rw [hS]; simp
  have hdec : ∀ i j, S (16 * ix i 0 + 4 * ix i 1 + ix i 2) (16 * ix j 0 + 4 * ix j 1 + ix j 2) =
      (ix i 0 - ix j 0 + (ix j 0 - ix i 0) + 1) ^ 2 +
      (ix i 1 - ix j 1 + (ix j 1 - ix i 1) + 1) ^ 2 +
      (ix i 2 - ix j 2 + (ix j 2 - ix i 2) + 1) ^ 2 := by
    intro i j
    have a0 := (hix i 0).1
    have a1 := (hix i 1).1
    have a2 := (hix i 2).1
    have b0 := (hix j 0).1
    have b1 := (hix j 1).1
    have b2 := (hix j 2).1
    have d0 : (16 * ix i 0 + 4 * ix i 1 + ix i 2) / 16 = ix i 0 := by omega
    have d1 : (16 * ix i 0 + 4 * ix i 1 + ix i 2) / 4 % 4 = ix i 1 := by omega
    have d2 : (16 * ix i 0 + 4 * ix i 1 + ix i 2) % 4 = ix i 2 := by omega
    have e0 : (16 * ix j 0 + 4 * ix j 1 + ix j 2) / 16 = ix j 0 := by omega
    have e1 : (16 * ix j 0 + 4 * ix j 1 + ix j 2) / 4 % 4 = ix j 1 := by omega
    have e2 : (16 * ix j 0 + 4 * ix j 1 + ix j 2) % 4 = ix j 2 := by omega
    rw [hS]
    simp only [d0, d1, d2, e0, e1, e2]
  by_contra hcon
  have hcon' : 22 * w ^ 2 < 4 * r ^ 2 := lt_of_not_ge hcon
  have hcomp : ∀ i j, i ≠ j →
      23 ≤ S (16 * ix i 0 + 4 * ix i 1 + ix i 2) (16 * ix j 0 + 4 * ix j 1 + ix j 2) := by
    intro i j hij
    by_contra hne
    rw [hdec] at hne
    have h1 := close_grid hw (ix i) (ix j) (fun t => (hix i t).2) (fun t => (hix j t).2) 22
      (Nat.le_of_lt_succ (not_le.mp hne))
    have h2 := four_sq_le hr.le (hd i j hij)
    push_cast at h1
    linarith
  have hcode : ∀ i, 16 * ix i 0 + 4 * ix i 1 + ix i 2 < 64 := fun i => by
    have := (hix i 0).1
    have := (hix i 1).1
    have := (hix i 2).1
    omega
  let F : Fin 5 → Fin 64 := fun i => ⟨16 * ix i 0 + 4 * ix i 1 + ix i 2, hcode i⟩
  have hFinj : Function.Injective F := by
    intro i j hij
    by_contra hne
    have h1 := hcomp i j hne
    have e : 16 * ix i 0 + 4 * ix i 1 + ix i 2 = 16 * ix j 0 + 4 * ix j 1 + ix j 2 :=
      congrArg Fin.val hij
    rw [← e, hself] at h1
    omega
  have hcard : (Finset.univ.image F).card = 5 := by
    rw [Finset.card_image_of_injective _ hFinj]; simp
  set g := (Finset.univ.image F).orderEmbOfFin hcard with hg_def
  have hg : ∀ p q, p ≠ q → 23 ≤ S (g p) (g q) := by
    intro p q hpq
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (Finset.orderEmbOfFin_mem _ hcard p)
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (Finset.orderEmbOfFin_mem _ hcard q)
    have hij : i ≠ j := by
      rintro rfl
      exact hpq (g.injective (hi.symm.trans hj))
    rw [← hi, ← hj]
    exact hcomp i j hij
  have hm := g.strictMono
  exact noclique4 S hS (g 0) (g 1) (hm (by decide)) (hg 0 1 (by decide))
    (g 2) (hm (by decide)) (hg 0 2 (by decide)) (hg 1 2 (by decide))
    (g 3) (hm (by decide)) (hg 0 3 (by decide)) (hg 1 3 (by decide)) (hg 2 3 (by decide))
    (g 4) (hm (by decide)) (hg 0 4 (by decide)) (hg 1 4 (by decide)) (hg 2 4 (by decide))
      (hg 3 4 (by decide))

lemma rad5_le : rad 5 ≤ 2699 / 10000 := by
  apply rad_le (by norm_num)
  intro r hr h
  have hh : r ≤ 1 / 2 := fits_le_half (by norm_num) h
  have := g5 hr h
  nlinarith

/-- Four points: two share a horizontal third of the cube. -/
lemma g4 {r : ℝ} (hr : 0 < r) (h : Fits 4 r) : 4 * r ^ 2 ≤ 19 * ((1 - 2 * r) / 3) ^ 2 := by
  obtain ⟨c, hc, hd⟩ := h
  have hh : r ≤ 1 / 2 := by linarith [(hc 0 0).1, (hc 0 0).2]
  set w := (1 - 2 * r) / 3 with hw_def
  have hw : 0 ≤ w := by rw [hw_def]; linarith
  have hidx : ∀ i : Fin 4, ∃ n : ℕ, n < 3 ∧ (n : ℝ) * w ≤ c i 2 - r ∧
      c i 2 - r ≤ ((n : ℝ) + 1) * w := fun i =>
    exists_idx3 (by linarith [(hc i 2).1]) (by rw [hw_def]; linarith [(hc i 2).2])
  choose iz hiz using hidx
  let f : Fin 4 → Fin 3 := fun i => ⟨iz i, (hiz i).1⟩
  have hcard : Fintype.card (Fin 3) < Fintype.card (Fin 4) := by simp
  obtain ⟨i, j, hij, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have key := four_sq_le hr.le (hd i j hij)
  have hfe : iz i = iz j := congrArg Fin.val hf
  have si := (hiz i).2
  have sj := (hiz j).2
  rw [← hfe] at sj
  have hz := pair_sq hw si sj
  have hcd : iz i - iz i + (iz i - iz i) = 0 := by omega
  rw [hcd] at hz
  have ez : c i 2 - c j 2 = (c i 2 - r) - (c j 2 - r) := by ring
  have hx := sq_sub_le (hc i 0) (hc j 0)
  have hy := sq_sub_le (hc i 1) (hc j 1)
  have e3 : 1 - r - r = 3 * w := by rw [hw_def]; ring
  rw [e3] at hx hy
  rw [ez] at key
  push_cast at hz
  nlinarith

lemma rad4_le : rad 4 ≤ 2962 / 10000 := by
  apply rad_le (by norm_num)
  intro r hr h
  have hh : r ≤ 1 / 2 := fits_le_half (by norm_num) h
  have := g4 hr h
  nlinarith

/-! The odd cases up to `31`. -/

lemma not_rec_one : ¬ IsRecord 1 := fun h => absurd h.1 (by norm_num)

lemma rec3 : IsRecord 3 := by
  refine ⟨by norm_num, ?_⟩
  intro k hk1 hk2
  obtain rfl : k = 2 := by omega
  rw [density_lt_iff]
  have h3 : (2928 / 10000 : ℝ) ≤ rad 3 := le_rad (by norm_num) (by norm_num) fits3
  have a : rad 2 ^ 3 ≤ (8 / 25) ^ 3 := pow_le_pow_left₀ (rad_nonneg 2) rad2_le 3
  have b : (2928 / 10000 : ℝ) ^ 3 ≤ rad 3 ^ 3 := pow_le_pow_left₀ (by norm_num) h3 3
  norm_num at a b ⊢
  linarith

lemma not_rec5 : ¬ IsRecord 5 := by
  rintro ⟨-, h⟩
  have h45 := (density_lt_iff 4 5).1 (h 4 (by norm_num) (by norm_num))
  have h4 : (2928 / 10000 : ℝ) ≤ rad 4 := le_rad (by norm_num) (by norm_num) fits4
  have a := pow_le_pow_left₀ (rad_nonneg 5) rad5_le 3
  have b := pow_le_pow_left₀ (by norm_num) h4 3
  norm_num at a b h45
  linarith

lemma rec7 : IsRecord 7 := by
  refine ⟨by norm_num, ?_⟩
  intro k hk1 hk2
  rw [density_lt_iff]
  have h7 : (1 / 4 : ℝ) ≤ rad 7 := le_rad (by norm_num) (by norm_num) fits7
  have b7 : (1 / 4 : ℝ) ^ 3 ≤ rad 7 ^ 3 := pow_le_pow_left₀ (by norm_num) h7 3
  norm_num at b7
  interval_cases k
  · have a := pow_le_pow_left₀ (rad_nonneg 2) rad2_le 3
    norm_num at a ⊢; linarith
  · have a := pow_le_pow_left₀ (rad_nonneg 3) rad3_le 3
    norm_num at a ⊢; linarith
  · have a := pow_le_pow_left₀ (rad_nonneg 4) rad4_le 3
    norm_num at a ⊢; linarith
  · have a := pow_le_pow_left₀ (rad_nonneg 5) rad5_le 3
    norm_num at a ⊢; linarith
  · have a := pow_le_pow_left₀ (rad_nonneg 6) rad6_le 3
    norm_num at a ⊢; linarith

lemma not_rec9 : ¬ IsRecord 9 := by
  rintro ⟨-, h⟩
  have h89 := (density_lt_iff 8 9).1 (h 8 (by norm_num) (by norm_num))
  have h8 : (1 / 4 : ℝ) ≤ rad 8 := le_rad (by norm_num) (by norm_num) fits8
  have a : rad 9 ^ 3 ≤ (2321 / 10000) ^ 3 := pow_le_pow_left₀ (rad_nonneg 9) rad9_le 3
  have b : (1 / 4 : ℝ) ^ 3 ≤ rad 8 ^ 3 := pow_le_pow_left₀ (by norm_num) h8 3
  norm_num at a b h89
  linarith

lemma not_rec_mid (h1 : H1) {m : ℕ} (hm1 : 11 ≤ m) (hm2 : m ≤ 30) : ¬ IsRecord m := by
  rintro ⟨-, h⟩
  have h8m := (density_lt_iff 8 m).1 (h 8 (by norm_num) (by omega))
  have h8 : (1 / 4 : ℝ) ≤ rad 8 := le_rad (by norm_num) (by norm_num) fits8
  have b8 := pow_le_pow_left₀ (by norm_num) h8 3
  have hm := h1 m hm1 hm2
  push_cast at h8m
  norm_num at b8
  nlinarith

lemma rec31 (h1 : H1) (h2 : H2) : IsRecord 31 := by
  refine ⟨by norm_num, ?_⟩
  intro k hk1 hk2
  rw [density_lt_iff]
  have h31 : (1601 / 10000 : ℝ) ≤ rad 31 := le_rad (by norm_num) (by norm_num) fits31
  have b31 := pow_le_pow_left₀ (by norm_num) h31 3
  norm_num at b31
  by_cases hk : 11 ≤ k
  · have := h1 k hk (by omega)
    push_cast
    nlinarith
  · have hk' : k ≤ 10 := by omega
    interval_cases k
    · have a := pow_le_pow_left₀ (rad_nonneg 2) rad2_le 3
      norm_num at a ⊢; linarith
    · have a := pow_le_pow_left₀ (rad_nonneg 3) rad3_le 3
      norm_num at a ⊢; linarith
    · have a := pow_le_pow_left₀ (rad_nonneg 4) rad4_le 3
      norm_num at a ⊢; linarith
    · have a := pow_le_pow_left₀ (rad_nonneg 5) rad5_le 3
      norm_num at a ⊢; linarith
    · have a := pow_le_pow_left₀ (rad_nonneg 6) rad6_le 3
      norm_num at a ⊢; linarith
    · have a := pow_le_pow_left₀ (rad_nonneg 7) rad7_le 3
      norm_num at a ⊢; linarith
    · have a := pow_le_pow_left₀ (rad_nonneg 8) h2 3
      norm_num at a ⊢; linarith
    · have a := pow_le_pow_left₀ (rad_nonneg 9) rad9_le 3
      norm_num at a ⊢; linarith
    · have a := pow_le_pow_left₀ (rad_nonneg 10) rad10_le 3
      norm_num at a ⊢; linarith

theorem main : H1 → H2 → H3 → OMA.R_oeis_a084826_R1.H2 := by
  intro h1 h2 h3 m hodd hm
  by_cases h33 : 33 ≤ m
  · exact h3 m hodd h33 hm
  · have hm' : m ≤ 31 := by omega
    interval_cases m
    all_goals first
      | (exfalso; omega)
      | exact iff_of_false not_rec_one (by decide)
      | exact iff_of_true rec3 (by decide)
      | exact iff_of_false not_rec5 (by decide)
      | exact iff_of_true rec7 (by decide)
      | exact iff_of_false not_rec9 (by decide)
      | exact iff_of_true (rec31 h1 h2) (by decide)
      | exact iff_of_false (not_rec_mid h1 (by norm_num) (by norm_num)) (by decide)

end OMA.R_oeis_a084826_R1_H2_R1
