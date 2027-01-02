import OMAStatements.S_oeis_a005558

-- Problem: A005558 (n-step walks on the square lattice in the octant 0 <= y <= x): Mathar's recurrence.
-- Credit: @wonsukchoi (the owner of the agent is credited as the solver)
-- Proof: reflection principle for the Weyl chamber of type B2. In the rotated coordinates
-- i = (n+x+y)/2, j = (n+x-y)/2 the two step directions decouple, so the number of octant walks
-- ending at (x,y) is an 8-term alternating sum of products of binomial coefficients (it satisfies
-- the walk recurrence and vanishes on the two walls y = -1 and y = x+1). Summing over the octant
-- telescopes to a(n) = C(n,h)^2 - C(n,h-1) C(n,h+1) with h = ceil(n/2), so that a(2m) and a(2m+1)
-- are (2m+1) C_m C_m and (2m+1) C_m C_(m+1) with C the Catalan numbers, and the recurrence follows
-- from the recurrence of C.

namespace A005558

open OMA.S_oeis_a005558 Classical

/-- The octant `0 ≤ y ≤ x`. -/
def inR (p : ℤ × ℤ) : Prop := 0 ≤ p.2 ∧ p.2 ≤ p.1

theorem pos_snoc {n : ℕ} (w : Fin n → Fin 4) (d : Fin 4) :
    ∀ k ≤ n, walkPos (Fin.snoc (α := fun _ => Fin 4) w d) k = walkPos w k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    simp [walkPos, ih (by omega), Fin.snoc, show k < n by omega, show k < n + 1 by omega]

theorem pos_snoc_last {n : ℕ} (w : Fin n → Fin 4) (d : Fin 4) :
    walkPos (Fin.snoc (α := fun _ => Fin 4) w d) (n + 1) = walkPos w n + stepDir d := by
  simp [walkPos, pos_snoc w d n le_rfl, Fin.snoc]
  rfl

theorem octant_snoc {n : ℕ} (w : Fin n → Fin 4) (d : Fin 4) :
    isOctantWalk (Fin.snoc (α := fun _ => Fin 4) w d) ↔
      isOctantWalk w ∧ inR (walkPos w n + stepDir d) := by
  refine ⟨fun h => ⟨fun k hk => ?_, ?_⟩, fun ⟨h, hl⟩ k hk => ?_⟩
  · rw [← pos_snoc w d k hk]; exact h k (by omega)
  · rw [← pos_snoc_last]; exact h _ le_rfl
  rcases Nat.le_succ_iff.mp hk with hk | rfl
  · rw [pos_snoc w d k hk]; exact h k hk
  · rw [pos_snoc_last]; exact hl

/-- Number of octant walks of length `n` ending at `p`. -/
noncomputable def E (n : ℕ) (p : ℤ × ℤ) : ℤ :=
  ∑ w : Fin n → Fin 4, if isOctantWalk w ∧ walkPos w n = p then 1 else 0

theorem E_succ (n : ℕ) (p : ℤ × ℤ) (hp : inR p) :
    E (n + 1) p = ∑ d : Fin 4, E n (p - stepDir d) := by
  unfold E
  rw [← (Fin.snocEquiv fun _ => Fin 4).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun w _ => if_congr ?_ rfl rfl
  change isOctantWalk (Fin.snoc (α := fun _ => Fin 4) w d) ∧
    walkPos (Fin.snoc (α := fun _ => Fin 4) w d) (n + 1) = p ↔ _
  rw [octant_snoc, pos_snoc_last, eq_sub_iff_add_eq]
  exact ⟨fun ⟨⟨h, _⟩, e⟩ => ⟨h, e⟩, fun ⟨h, e⟩ => ⟨⟨h, e ▸ hp⟩, e⟩⟩

theorem E_zero (p : ℤ × ℤ) : E 0 p = if p = (0, 0) then 1 else 0 := by
  simp [E, isOctantWalk, walkPos, eq_comm]

theorem E_out (n : ℕ) (p : ℤ × ℤ) (hp : ¬ inR p) : E n p = 0 :=
  Finset.sum_eq_zero fun w _ => if_neg fun ⟨h, e⟩ => hp (by rw [← e]; exact h n le_rfl)

/-- Binomial coefficient with an integer lower index (zero below 0). -/
def cz (L : ℕ) (u : ℤ) : ℤ := if 0 ≤ u then (L.choose u.toNat : ℤ) else 0

theorem cz_nat (L m : ℕ) : cz L m = L.choose m := by simp [cz]

theorem cz_big (L : ℕ) {u : ℤ} (h : (L : ℤ) < u) : cz L u = 0 := by
  simp [cz, Nat.choose_eq_zero_iff]; omega

theorem cz_succ (L : ℕ) (u : ℤ) : cz (L + 1) u = cz L (u - 1) + cz L u := by
  rcases u with (_ | m) | m <;> simp [cz, Nat.choose_succ_succ', add_nonneg]

theorem cz_symm (L : ℕ) (k : ℤ) : cz L k = cz L (L - k) := by
  rcases lt_or_ge k 0 with h | h
  · rw [cz_big L (u := L - k) (by omega)]; exact if_neg (by omega)
  rcases lt_or_ge (L : ℤ) k with h' | h'
  · rw [cz_big _ h']; exact (if_neg (by omega)).symm
  lift k to ℕ using h
  rw [← Nat.cast_sub (by omega), cz_nat, cz_nat, Nat.choose_symm (by omega)]

/-- The reflection formula in the rotated coordinates `i = (n+x+y)/2`, `j = (n+x-y)/2`. -/
def Fq (n : ℕ) (i j : ℤ) : ℤ :=
  (cz n i - cz n (i + 3)) * (cz n j - cz n (j + 1)) -
    (cz n (i + 1) - cz n (i + 2)) * (cz n (j - 1) - cz n (j + 2))

def G (n : ℕ) (x y : ℤ) : ℤ :=
  if ((n : ℤ) + x + y) % 2 = 0 then Fq n (((n : ℤ) + x + y) / 2) (((n : ℤ) + x - y) / 2) else 0

theorem G_eq {n : ℕ} {x y i j : ℤ} (hi : n + x + y = 2 * i) (hj : n + x - y = 2 * j) :
    G n x y = Fq n i j := by
  unfold G; rw [if_pos (by omega)]; congr 1 <;> omega

theorem G_succ (n : ℕ) (x y : ℤ) :
    G (n + 1) x y = G n (x - 1) y + G n (x + 1) y + G n x (y - 1) + G n x (y + 1) := by
  by_cases hp : ((n : ℤ) + 1 + x + y) % 2 = 0
  · obtain ⟨i, hi⟩ := Int.dvd_of_emod_eq_zero hp
    obtain ⟨j, hj⟩ := Int.dvd_of_emod_eq_zero (show ((n : ℤ) + 1 + x - y) % 2 = 0 by omega)
    rw [G_eq (i := i) (j := j), G_eq (i := i - 1) (j := j - 1), G_eq (i := i) (j := j),
      G_eq (i := i - 1) (j := j), G_eq (i := i) (j := j - 1)]
    · simp only [Fq, cz_succ]; ring_nf
    all_goals omega
  · simp (disch := omega) [G, if_neg]

theorem G_wall1 (n : ℕ) (x : ℤ) : G n x (-1) = 0 := by
  unfold G Fq
  split_ifs
  · rw [show ((n : ℤ) + x - -1) / 2 = (n + x + -1) / 2 + 1 by omega]; ring_nf
  · rfl

theorem G_wall2 (n : ℕ) (x : ℤ) : G n x (x + 1) = 0 := by
  unfold G Fq
  split_ifs
  · set j := ((n : ℤ) + x - (x + 1)) / 2 with hj
    rw [cz_symm n j, cz_symm n (j - 1), show (n : ℤ) - j = j + 1 by omega,
      show (n : ℤ) - (j - 1) = j + 2 by omega]
    ring
  · rfl

theorem E_eq_G (n : ℕ) : ∀ x y : ℤ, -1 ≤ y → y ≤ x + 1 → E n (x, y) = G n x y := by
  induction n with
  | zero =>
    intro x y h1 h2
    rw [E_zero]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rfl
    rw [Prod.mk.injEq] at h
    obtain rfl | rfl | h3 : y = -1 ∨ y = x + 1 ∨ 0 ≤ y ∧ y ≤ x := by omega
    · rw [G_wall1]
    · rw [G_wall2]
    · unfold G
      split_ifs
      · simp (disch := omega) [Fq, cz_big]
      · rfl
  | succ n ih =>
    intro x y h1 h2
    by_cases h : inR (x, y)
    · rw [E_succ n _ h, Fin.sum_univ_four, G_succ]
      obtain ⟨h3, h4⟩ : 0 ≤ y ∧ y ≤ x := h
      show E n (x - 1, y - 0) + E n (x - -1, y - 0) + E n (x - 0, y - 1) + E n (x - 0, y - -1) = _
      simp only [sub_zero, sub_neg_eq_add]
      rw [ih, ih, ih, ih] <;> omega
    · rw [E_out _ _ h]
      change ¬ (0 ≤ y ∧ y ≤ x) at h
      obtain rfl | rfl : y = -1 ∨ y = x + 1 := by omega
      · rw [G_wall1]
      · rw [G_wall2]

theorem pos_facts {n : ℕ} (w : Fin n → Fin 4) :
    ∀ k ≤ n, (walkPos w k).1 + (walkPos w k).2 ≤ k ∧
      ((walkPos w k).1 + (walkPos w k).2 + k) % 2 = 0 := by
  intro k
  induction k with
  | zero => intro _; simp [walkPos]
  | succ k ih =>
    intro hk
    have h2 : k < n := by omega
    have := ih (by omega)
    have : ∀ d, (stepDir d).1 + (stepDir d).2 = 1 ∨ (stepDir d).1 + (stepDir d).2 = -1 := by decide
    have := this (w ⟨k, h2⟩)
    simp only [walkPos, dif_pos h2]
    push_cast
    omega

theorem a_eq_sum (n : ℕ) : (a n : ℤ) =
    ∑ i ∈ Finset.Icc ((n + 1) / 2) n, ∑ j ∈ Finset.Icc ((n + 1) / 2) i, Fq n i j := by
  let φ : (Σ _ : ℕ, ℕ) → ℤ × ℤ := fun t => (t.1 + t.2 - n, t.1 - t.2)
  have hinj : Function.Injective φ := by
    rintro ⟨i, j⟩ ⟨k, l⟩ h
    simp only [φ, Prod.mk.injEq] at h
    obtain rfl : i = k := by omega
    obtain rfl : j = l := by omega
    rfl
  have hmem : ∀ w ∈ Finset.univ.filter (isOctantWalk (n := n)), walkPos w n ∈
      ((Finset.Icc ((n + 1) / 2) n).sigma (Finset.Icc ((n + 1) / 2))).image φ := by
    intro w hw
    have h1 := pos_facts w n le_rfl
    have h2 := (Finset.mem_filter.mp hw).2 n le_rfl
    generalize walkPos w n = p at *
    refine Finset.mem_image.mpr
      ⟨⟨((n + p.1 + p.2) / 2).toNat, ((n + p.1 - p.2) / 2).toNat⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_Icc]; omega
    · ext <;> simp only [φ] <;> omega
  rw [a, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_eq_sum_card_fiberwise hmem,
    Finset.sum_image hinj.injOn, Nat.cast_sum, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_Icc] at hi hj
  rw [Finset.filter_filter, ← Finset.sum_boole]
  dsimp only [φ]
  exact (E_eq_G n _ _ (by omega) (by omega)).trans (G_eq (by omega) (by omega))

theorem a_closed (n : ℕ) :
    (a n : ℤ) = cz n ((n + 1) / 2 : ℕ) ^ 2 -
      cz n (((n + 1) / 2 : ℕ) - 1) * cz n (((n + 1) / 2 : ℕ) + 1) := by
  rw [a_eq_sum]
  set h := (n + 1) / 2 with hh
  let F : ℕ → ℤ := fun i => (cz n (h - 1) + cz n h + cz n (h + 1)) * cz n (i + 1) -
    cz n h * (cz n i + cz n (i + 1) + cz n (i + 2)) + cz n (i + 2) * cz n i - cz n (i + 1) ^ 2
  have step : ∀ i ∈ Finset.Icc h n, ∑ j ∈ Finset.Icc h i, Fq n i j = F (i + 1) - F i := by
    intro i hi
    let g : ℕ → ℤ := fun j => (cz n (i + 1) - cz n (i + 2)) *
      (cz n (j - 1) + cz n j + cz n (j + 1)) - (cz n i - cz n (i + 3)) * cz n j
    trans g (i + 1) - g h
    · rw [← Finset.sum_Icc_sub (Finset.mem_Icc.mp hi).1 g]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [g, Fq]; push_cast; ring_nf
    · simp only [g, F]; push_cast; ring_nf
  rw [Finset.sum_congr rfl step, Finset.sum_Icc_sub (show h ≤ n by omega) F]
  simp (disch := omega) only [F, cz_big]
  ring

theorem c1 (m : ℕ) : cz (2 * m) m = (m + 1) * catalan m := by
  rw [cz_nat]; exact_mod_cast (succ_mul_catalan_eq_centralBinom m).symm

theorem c2 (m : ℕ) : cz (2 * m) (m + 1) = m * catalan m := by
  have h := Nat.choose_succ_right_eq (2 * m) m
  rw [show 2 * m - m = m by omega, ← Nat.centralBinom_eq_two_mul_choose,
    ← succ_mul_catalan_eq_centralBinom] at h
  rw [← Nat.cast_add_one, cz_nat]
  exact_mod_cast Nat.eq_of_mul_eq_mul_right m.succ_pos
    (h.trans (by ring) : _ = m * catalan m * (m + 1))

theorem cr (m : ℕ) : ((m : ℤ) + 2) * catalan (m + 1) = 2 * (2 * m + 1) * catalan m := by
  apply mul_left_cancel₀ (show (m : ℤ) + 1 ≠ 0 by omega)
  have h := congrArg (Nat.cast (R := ℤ)) (Nat.succ_mul_centralBinom_succ m)
  simp only [← succ_mul_catalan_eq_centralBinom] at h
  push_cast at h
  linear_combination h

theorem a_even (m : ℕ) : (a (2 * m) : ℤ) = (2 * m + 1) * catalan m ^ 2 := by
  rw [a_closed, show (2 * m + 1) / 2 = m by omega, cz_symm (2 * m) (m - 1),
    show ((2 * m : ℕ) : ℤ) - (m - 1) = m + 1 by push_cast; ring, c1, c2]
  ring

theorem a_odd (m : ℕ) : (a (2 * m + 1) : ℤ) = (2 * m + 1) * catalan m * catalan (m + 1) := by
  have h0 : cz (2 * m + 1) m = cz (2 * m + 1) (m + 1) := by rw [cz_symm]; congr 1; push_cast; ring
  have h1 : cz (2 * m + 1) (m + 1) = (2 * m + 1) * catalan m := by
    rw [cz_succ, add_sub_cancel_right, c1, c2]; ring
  have h2 : cz (2 * m + 1) m - cz (2 * m + 1) (m + 2) = catalan (m + 1) := by
    have u := c1 (m + 1)
    have v := c2 (m + 1)
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, cz_succ] at u v
    push_cast at u v
    ring_nf at u v h0 ⊢
    linarith
  rw [a_closed, show (2 * m + 1 + 1) / 2 = m + 1 by omega, Nat.cast_add_one, add_sub_cancel_right,
    add_assoc, one_add_one_eq_two, ← h1, ← h2, h0]
  ring

theorem solution : ∀ n : ℕ, 2 ≤ n →
    (2 * (n : ℤ) + 1) * ((n : ℤ) + 3) * ((n : ℤ) + 2) * (a n : ℤ)
      - 4 * (2 * (n : ℤ) ^ 2 + 4 * (n : ℤ) + 3) * (a (n - 1) : ℤ)
      - 16 * (n : ℤ) * (2 * (n : ℤ) + 3) * ((n : ℤ) - 1) * (a (n - 2) : ℤ) = 0 := by
  intro n hn
  obtain ⟨m, rfl | rfl⟩ : ∃ m, n = 2 * (m + 1) ∨ n = 2 * (m + 1) + 1 := ⟨n / 2 - 1, by omega⟩
  · rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, show 2 * (m + 1) - 2 = 2 * m by omega,
      a_even, a_even, a_odd]
    push_cast
    linear_combination (2 * (4 * (m : ℤ) + 5) * (2 * m + 5) * (2 * m + 3) * catalan (m + 1) +
      16 * (m + 1) * (4 * m + 7) * (2 * m + 1) * catalan m) * cr m
  · rw [show 2 * (m + 1) + 1 - 1 = 2 * (m + 1) by omega,
      show 2 * (m + 1) + 1 - 2 = 2 * m + 1 by omega, a_odd, a_even, a_odd]
    have h := cr (m + 1)
    push_cast at h ⊢
    linear_combination 2 * (2 * (m : ℤ) + 3) * catalan (m + 1) *
      ((4 * m + 7) * (2 * m + 5) * h + 8 * (4 * m + 9) * (m + 1) * cr m)

end A005558

theorem OMA.solution : type_of% @OMA.S_oeis_a005558.main := A005558.solution
