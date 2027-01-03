import OMAStatements.S_oeis_a340726_c2

-- Credit: @JJYYY-JJY
/-!
# A340726 via integer intervals of constant load

Source: https://oeis.org/A340726. The interval formulation is a reduction,
not a claim that either of the remaining optimization problems is settled.

Replace each resistor by the interval between its endpoint potentials.
An interval [a,b) contributes b-a units of load at each integer cut it
crosses. Kirchhoff gives a rectangular load profile: A on [0,V), zero
outside. Conversely, take one vertex per distinct endpoint voltage, adding
0 and V. Successive differences of the profile give exactly the node laws.
Reciprocity makes every coprime output automatically voltage-minimal.

This eliminates the graph, internal nodes, orientation, and minimality from
both subproblems. We may ignore coprime inputs. H1 treats laminar inputs
(disjoint or nested intervals); H2 treats inputs with a proper crossing.
Zero-length intervals are allowed, so the number of resistors stays exact.
-/

namespace OMA.R_oeis_a340726_c2_R2
open OMA.S_oeis_a340726_c2 Finset

/-- No two intervals cross strictly. In particular parallel runs are allowed. -/
def H1 : Prop :=
  ∀ (n V A : ℕ), 1 ≤ n → 0 < V → 0 < A → ¬ Nat.Coprime V A →
  ∀ x y : Fin n → ℤ, (∀ i, x i ≤ y i) →
    (∀ k : ℤ, (∑ i, if x i ≤ k ∧ k < y i then y i - x i else 0) =
      if 0 ≤ k ∧ k < V then (A : ℤ) else 0) →
    (∀ i j, x i < x j → x j < y i → y j ≤ y i) →
    ∃ (W B : ℕ) (l r : Fin n → ℤ), 0 < W ∧ 0 < B ∧ Nat.Coprime W B ∧
      (V / Nat.gcd V A) * (A / Nat.gcd V A) ≤ W * B ∧
      ∀ k : ℤ, (∑ i, if l i ≤ k ∧ k < r i then r i - l i else 0) =
        if 0 ≤ k ∧ k < W then (B : ℤ) else 0

/-- At least one pair has strictly interlaced endpoints. -/
def H2 : Prop :=
  ∀ (n V A : ℕ), 1 ≤ n → 0 < V → 0 < A → ¬ Nat.Coprime V A →
  ∀ x y : Fin n → ℤ, (∀ i, x i ≤ y i) →
    (∀ k : ℤ, (∑ i, if x i ≤ k ∧ k < y i then y i - x i else 0) =
      if 0 ≤ k ∧ k < V then (A : ℤ) else 0) →
    (∃ i j, x i < x j ∧ x j < y i ∧ y i < y j) →
    ∃ (W B : ℕ) (l r : Fin n → ℤ), 0 < W ∧ 0 < B ∧ Nat.Coprime W B ∧
      (V / Nat.gcd V A) * (A / Nat.gcd V A) ≤ W * B ∧
      ∀ k : ℤ, (∑ i, if l i ≤ k ∧ k < r i then r i - l i else 0) =
        if 0 ≤ k ∧ k < W then (B : ℤ) else 0

variable {n m V A : ℕ} {e : Fin n → Fin m × Fin m} {s t : Fin m}

/-- Summation by parts, using a test function grounded at the sink. -/
private lemma pairing {u : Fin m → ℤ} (hs : outflow e u s = A)
    (law : ∀ z, z ≠ s → z ≠ t → outflow e u z = 0) (f : Fin m → ℤ) :
    (∑ i, (u (e i).1 - u (e i).2) * (f (e i).1 - f (e i).2)) =
      (A : ℤ) * (f s - f t) := by
  calc
    _ = ∑ z, outflow e u z * (f z - f t) := by
      simp only [outflow, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      simp [add_mul, ite_mul, sum_add_distrib]
      ring
    _ = _ := by
      rw [sum_eq_single s, hs]
      · intro z _ hzs
        by_cases hzt : z = t
        · simp [hzt]
        · rw [law z hzs hzt, zero_mul]
      · simp

/-- Two integer states on a fixed network have the same terminal ratio. -/
private lemma minimal (hc : Nat.Coprime V A) (h : IntegerState e s t V A)
    {W B : ℕ} (hw : 0 < W) (h' : IntegerState e s t W B) : V ≤ W := by
  obtain ⟨u, us, ut, ha, hu⟩ := h
  obtain ⟨v, vs, vt, hb, hv⟩ := h'
  have hcross : (A : ℤ) * W = (B : ℤ) * V := by
    have a := pairing ha hu v
    have b := pairing hb hv u
    rw [vs, vt, sub_zero] at a
    rw [us, ut, sub_zero] at b
    rw [← a, ← b]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  have eq : A * W = B * V := by exact_mod_cast hcross
  exact Nat.le_of_dvd hw (hc.dvd_of_dvd_mul_left (eq.symm ▸ dvd_mul_left V B))

private lemma oneCut (a b k : ℤ) :
    (if min a b ≤ k ∧ k < max a b then max a b - min a b else 0) =
      (a - b) * ((if k < a then 1 else 0) - (if k < b then 1 else 0)) := by
  split_ifs <;> simp <;> omega

private lemma profile (h : IntegerState e s t V A) :
    ∃ x y : Fin n → ℤ, (∀ i, x i ≤ y i) ∧
      ∀ k : ℤ, (∑ i, if x i ≤ k ∧ k < y i then y i - x i else 0) =
        if 0 ≤ k ∧ k < V then (A : ℤ) else 0 := by
  obtain ⟨u, us, ut, ha, hu⟩ := h
  refine ⟨fun i => min (u (e i).1) (u (e i).2), fun i => max (u (e i).1) (u (e i).2),
    fun _ => min_le_max, fun k => ?_⟩
  simp only [oneCut]
  rw [pairing ha hu (fun z => if k < u z then 1 else 0)]
  rw [us, ut]
  split_ifs <;> simp <;> omega

/-- A reversed interval in a witness contributes nothing and is made a loop. -/
private lemma difference (a b z : ℤ) :
    (if a ≤ z - 1 ∧ z - 1 < b then b - a else 0) -
      (if a ≤ z ∧ z < b then b - a else 0) =
    (if a = z then z - max a b else 0) + (if max a b = z then z - a else 0) := by
  split_ifs <;> omega

/-- Recover Kirchhoff by differencing at every distinct endpoint. -/
private lemma realize (hv : 0 < V) (ha : 0 < A) (hc : Nat.Coprime V A)
    (l r : Fin n → ℤ) (load : ∀ k : ℤ,
      (∑ i, if l i ≤ k ∧ k < r i then r i - l i else 0) =
        if 0 ≤ k ∧ k < V then (A : ℤ) else 0) :
    ∃ (m : ℕ) (e : Fin n → Fin m × Fin m) (s t : Fin m), IsSpecific e s t V A := by
  let b := fun i => max (l i) (r i)
  let U : Finset ℤ := insert (V : ℤ) (insert 0 (univ.image l ∪ univ.image b))
  let q := Fintype.equivFin ↥U
  let u := fun z => (q.symm z).val
  let s := q ⟨V, by simp [U]⟩
  let t := q ⟨0, by simp [U]⟩
  let e := fun i : Fin n => (q ⟨l i, by simp [U]⟩, q ⟨b i, by simp [U]⟩)
  have inj : Function.Injective u := fun _ _ h => q.symm.injective (Subtype.ext h)
  have us : u s = V := by simp [u, s]
  have ut : u t = 0 := by simp [u, t]
  have law (z) (hz : z ≠ t) : outflow e u z = if z = s then (A : ℤ) else 0 := by
    have hn : u z ≠ 0 := ut ▸ inj.ne hz
    have he : u z = (V : ℤ) ↔ z = s := by rw [← us, inj.eq_iff]
    have d := congrArg₂ (· - ·) (load (u z - 1)) (load (u z))
    rw [← sum_sub_distrib] at d
    calc
      _ = _ := by
        refine Eq.trans ?_ d
        apply sum_congr rfl
        intro i _
        have h1 : u (e i).1 = l i := by simp [u, e]
        have h2 : u (e i).2 = max (l i) (r i) := by simp [u, e, b]
        rw [difference, ← h2, ← h1]
        simp only [inj.eq_iff]
      _ = _ := by split_ifs <;> omega
  have hst : s ≠ t := by intro h; rw [h, ut] at us; omega
  have state : IntegerState e s t V A := by
    refine ⟨u, us, ut, by simp [law s hst], fun z hzs hzt => ?_⟩
    simp [law z hzt, hzs]
  exact ⟨_, e, s, t, hv, ha, state, fun _ _ hw h => minimal hc state hw h⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a340726_c2.main := by
  intro h₁ h₂ n hn m e s t V A h
  by_cases hc : Nat.Coprime V A
  · exact ⟨m, e, s, t, V, A, h, hc, by simp [hc.gcd_eq_one]⟩
  obtain ⟨x, y, hxy, load⟩ := profile h.2.2.1
  have witness : ∃ (W B : ℕ) (l r : Fin n → ℤ), 0 < W ∧ 0 < B ∧ Nat.Coprime W B ∧
      (V / Nat.gcd V A) * (A / Nat.gcd V A) ≤ W * B ∧
      ∀ k : ℤ, (∑ i, if l i ≤ k ∧ k < r i then r i - l i else 0) =
        if 0 ≤ k ∧ k < W then (B : ℤ) else 0 := by
    by_cases lam : ∀ i j, x i < x j → x j < y i → y j ≤ y i
    · exact h₁ n V A hn h.1 h.2.1 hc x y hxy load lam
    · push Not at lam
      exact h₂ n V A hn h.1 h.2.1 hc x y hxy load lam
  obtain ⟨W, B, l, r, hw, hb, cop, bound, hload⟩ := witness
  obtain ⟨m', e', s', t', h'⟩ := realize hw hb cop l r hload
  exact ⟨m', e', s', t', W, B, h', cop, bound⟩

end OMA.R_oeis_a340726_c2_R2
