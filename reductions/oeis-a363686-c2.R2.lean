import OMAStatements.S_oeis_a363686_c2

-- Credit: @JJYYY-JJY
-- Source: Andrä Knispel, https://oeis.org/A363686 (Comments, u- and d-predecessors).
/-!
# Decode the residue tree, then separate recurrence from escape

Multiplying a child congruence by 3 and adding 1 recovers the parent congruence
with both sides and the modulus scaled by 2 or 4. This gives a deterministic
inverse and proves disjointness unconditionally, even across different depths.

Stop the odd map at 5 modulo 8. A missing integer generates an orbit of missing
integers. After one step none are multiples of 3. In any nonempty forward-invariant
set of such integers the least element lies in only four classes modulo 32.
Apply this sieve both to the full set and to its periodic points. Conversely,
coverage alone forces both criteria: a word of length k gives a hit at time k.
-/

namespace OMA.R_oeis_a363686_c2_R2

open OMA.S_oeis_a363686_c2 Function Filter

/-- Rule out returns to a possible cycle minimum. -/
def H1 : Prop :=
  let T := fun n : ℕ ↦ if n % 8 = 5 then n else
    if n % 4 = 3 then (3*n+1)/2 else (3*n+1)/4
  ∀ n : ℕ, n % 3 ≠ 0 → (n % 32 = 7 ∨ n % 32 = 15 ∨ n % 32 = 27 ∨ n % 32 = 31) →
    ∀ k : ℕ, 0 < k → T^[k] n ≠ n

/-- Rule out escape to infinity from the same set of starting values. -/
def H2 : Prop :=
  let T := fun n : ℕ ↦ if n % 8 = 5 then n else
    if n % 4 = 3 then (3*n+1)/2 else (3*n+1)/4
  ∀ n : ℕ, n % 3 ≠ 0 → (n % 32 = 7 ∨ n % 32 = 15 ∨ n % 32 = 27 ∨ n % 32 = 31) →
    ¬ Tendsto (fun k : ℕ ↦ T^[k] n) atTop atTop

/-- The predecessor chosen among three lifts maps into the original scaled class. -/
lemma child_spec (e : ℕ) (he : e = 2 ∨ e = 4) (q : ℕ × ℕ)
    (ho : q.1 % 2 = 1) (hc : q.2.Coprime 3) :
    3 * (child e q).1 + 1 ≡ e * q.1 [MOD e * q.2] := by
  have hn := Nat.prime_three.coprime_iff_not_dvd.mp hc.symm
  let m := if 3 ∣ e * q.1 - 1 then q.1 else
    if 3 ∣ e * (q.1 + q.2) - 1 then q.1 + q.2 else q.1 + 2 * q.2
  have hm : m ≡ q.1 [MOD q.2] := by
    unfold m
    split_ifs
    · exact Nat.ModEq.refl _
    · simp [Nat.ModEq]
    · exact Nat.add_mul_modulus_modEq_iff.mpr (Nat.ModEq.refl _)
  have exact_div : 3 * ((e*m - 1) / 3) + 1 = e*m := by
    have hr : q.1 % 3 = 0 ∨ q.1 % 3 = 1 ∨ q.1 % 3 = 2 := by omega
    have hs : q.2 % 3 = 1 ∨ q.2 % 3 = 2 := by omega
    rcases he with rfl | rfl <;> unfold m <;> split_ifs <;> omega
  change 3 * ((e*m - 1) / 3) + 1 ≡ e * q.1 [MOD e * q.2]
  rw [exact_div]
  exact hm.mul_left' e

private lemma invariants (w : List Bool) :
    (node w).1 % 2 = 1 ∧ 2 ∣ (node w).2 ∧ (node w).2.Coprime 3 := by
  induction w with
  | nil => decide
  | cons b w ih =>
    let e := if b then 4 else 2
    have he : e = 2 ∨ e = 4 := by cases b <;> simp [e]
    have hd : 2 ∣ e := by omega
    have hp : e.Coprime 3 := by rcases he with h | h <;> rw [h] <;> decide
    change (child e (node w)).1 % 2 = 1 ∧ 2 ∣ e * (node w).2 ∧ (e * (node w).2).Coprime 3
    refine ⟨?_, dvd_mul_of_dvd_left hd _, hp.mul_left ih.2.2⟩
    have h := child_spec e he (node w) ih.1 ih.2.2
    have d := (h.dvd_iff (dvd_mul_of_dvd_left hd _)).mpr (dvd_mul_of_dvd_left hd _)
    omega

private lemma decode (w : List Bool) (e : ℕ) (he : e = 2 ∨ e = 4) (n : ℕ) :
    n ≡ (child e (node w)).1 [MOD (child e (node w)).2] ↔
    3*n+1 ≡ e * (node w).1 [MOD e * (node w).2] := by
  obtain ⟨ho, _, hc⟩ := invariants w
  have hp : e.Coprime 3 := by rcases he with h | h <;> rw [h] <;> decide
  have h := child_spec e he (node w) ho hc
  constructor
  · intro h'
    exact ((h'.mul_left 3).add_right 1).trans h
  · intro h'
    exact Nat.ModEq.cancel_left_of_coprime (hp.mul_left hc).gcd_eq_one
      (Nat.ModEq.add_right_cancel' 1 (h'.trans h.symm))

lemma u_iff (n : ℕ) (w : List Bool) :
    n ≡ (node (false :: w)).1 [MOD (node (false :: w)).2] ↔
    n % 4 = 3 ∧ (3*n+1)/2 ≡ (node w).1 [MOD (node w).2] := by
  refine (decode w 2 (Or.inl rfl) n).trans ?_
  obtain ⟨ho, hd, _⟩ := invariants w
  constructor
  · intro h
    have small := h.of_dvd (Nat.mul_dvd_mul_left 2 hd)
    unfold Nat.ModEq at small
    have r : n % 4 = 3 := by omega
    refine ⟨r, Nat.ModEq.mul_left_cancel' (c := 2) (by decide) ?_⟩
    rwa [show 2 * ((3*n+1)/2) = 3*n+1 by omega]
  · rintro ⟨r, h⟩
    have h' := h.mul_left' 2
    rwa [show 2 * ((3*n+1)/2) = 3*n+1 by omega] at h'

lemma d_iff (n : ℕ) (w : List Bool) :
    n ≡ (node (true :: w)).1 [MOD (node (true :: w)).2] ↔
    n % 8 = 1 ∧ (3*n+1)/4 ≡ (node w).1 [MOD (node w).2] := by
  refine (decode w 4 (Or.inr rfl) n).trans ?_
  obtain ⟨ho, hd, _⟩ := invariants w
  constructor
  · intro h
    have small := h.of_dvd (Nat.mul_dvd_mul_left 4 hd)
    unfold Nat.ModEq at small
    have r : n % 8 = 1 := by omega
    refine ⟨r, Nat.ModEq.mul_left_cancel' (c := 4) (by decide) ?_⟩
    rwa [show 4 * ((3*n+1)/4) = 3*n+1 by omega]
  · rintro ⟨r, h⟩
    have h' := h.mul_left' 4
    rwa [show 4 * ((3*n+1)/4) = 3*n+1 by omega] at h'

lemma word_unique (n : ℕ) (w v : List Bool) (hw : n ≡ (node w).1 [MOD (node w).2])
    (hv : n ≡ (node v).1 [MOD (node v).2]) : w = v := by
  induction w generalizing n v with
  | nil =>
    change n % 8 = 5 at hw
    rcases v with _ | ⟨b, v⟩
    · rfl
    cases b
    · rw [u_iff] at hv; omega
    · rw [d_iff] at hv; omega
  | cons a w ih =>
    rcases v with _ | ⟨b, v⟩
    · change n % 8 = 5 at hv
      cases a
      · rw [u_iff] at hw; omega
      · rw [d_iff] at hw; omega
    cases a <;> cases b <;> simp only [u_iff, d_iff] at hw hv
    · rw [ih _ _ hw.2 hv.2]
    · omega
    · omega
    · rw [ih _ _ hw.2 hv.2]

-- At a minimum the quarter-step would decrease the value. Of the eight
-- remaining classes mod 32, four hit the terminal class or drop within three steps.
private lemma sieve (n : ℕ) (hn : n % 2 = 1) (gt : 1 < n) (h : n % 8 ≠ 5)
    (T : ℕ → ℕ) (step : ∀ x, T x = if x % 8 = 5 then x else
      if x % 4 = 3 then (3*x+1)/2 else (3*x+1)/4)
    (min : n ≤ T n) (min₃ : n ≤ T (T (T n))) (h₁ : T n % 8 ≠ 5) (h₂ : T (T n) % 8 ≠ 5) :
    n % 32 = 7 ∨ n % 32 = 15 ∨ n % 32 = 27 ∨ n % 32 = 31 := by
  have up : n % 4 = 3 := by
    by_contra hd
    rw [step, if_neg h, if_neg hd] at min
    omega
  have e : T n = (3*n+1)/2 := by rw [step, if_neg h, if_pos up]
  have r : n % 32 % 4 = 3 := by rw [Nat.mod_mod_of_dvd n (by decide : 4 ∣ 32), up]
  have cases : n % 32 = 3 ∨ n % 32 = 11 ∨ n % 32 = 19 ∨ n % 32 = 23 ∨
      n % 32 = 7 ∨ n % 32 = 15 ∨ n % 32 = 27 ∨ n % 32 = 31 := by omega
  rcases cases with a | a | a | a | rest
  · omega
  · have t₁ : T n = 48 * (n / 32) + 17 := by omega
    have t₂ : T (T n) = 36 * (n / 32) + 13 := by
      rw [step (T n), if_neg h₁, if_neg (by omega)]
      omega
    rw [step (T (T n)), if_neg h₂, if_neg (by omega)] at min₃
    omega
  · omega
  · rw [step (T n), if_neg h₁] at h₂
    split at h₂ <;> omega
  · exact rest

private lemma least_seed (T : ℕ → ℕ) (step : ∀ x, T x = if x % 8 = 5 then x else
      if x % 4 = 3 then (3*x+1)/2 else (3*x+1)/4)
    (P : ℕ → Prop) (ex : ∃ n, P n) (stable : ∀ n, P n → P (T n))
    (safe : ∀ n, P n → n % 2 = 1 ∧ 1 < n ∧ n % 8 ≠ 5) :
    ∃ n, P n ∧ (n % 32 = 7 ∨ n % 32 = 15 ∨ n % 32 = 27 ∨ n % 32 = 31) := by
  classical
  let n := Nat.find ex
  have hn : P n := Nat.find_spec ex
  have h₁ := stable n hn
  obtain ⟨ho, gt, h⟩ := safe n hn
  have h₂ := stable _ h₁
  exact ⟨n, hn, sieve n ho gt h T step (Nat.find_min' ex h₁)
    (Nat.find_min' ex (stable _ h₂)) (safe _ h₁).2.2 (safe _ h₂).2.2⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a363686_c2.main := by
  intro cycles escape n hn gt
  suffices covered : ∃ w, n ≡ (node w).1 [MOD (node w).2] by
    obtain ⟨w, hw⟩ := covered
    exact ⟨w, hw, fun v hv ↦ word_unique n v w hv hw⟩
  by_contra missing
  let T := fun x : ℕ ↦ if x % 8 = 5 then x else
    if x % 4 = 3 then (3*x+1)/2 else (3*x+1)/4
  let B := fun x : ℕ ↦ x % 2 = 1 ∧ 1 < x ∧ ¬ ∃ w, x ≡ (node w).1 [MOD (node w).2]
  have safe (x : ℕ) (hx : B x) : x % 2 = 1 ∧ 1 < x ∧ x % 8 ≠ 5 := by
    exact ⟨hx.1, hx.2.1, fun h ↦ hx.2.2 ⟨[], h⟩⟩
  let P := fun x ↦ B x ∧ x % 3 ≠ 0
  have next (x : ℕ) (hx : B x) : P (T x) := by
    obtain ⟨odd, big, h⟩ := safe x hx
    simp only [T, if_neg h, P, B]
    split_ifs with r
    · refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
      rintro ⟨w, hw⟩
      exact hx.2.2 ⟨false :: w, (u_iff _ _).mpr ⟨r, hw⟩⟩
    · refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
      rintro ⟨w, hw⟩
      exact hx.2.2 ⟨true :: w, (d_iff _ _).mpr ⟨by omega, hw⟩⟩
  have stable (x) (hx : P x) : P (T x) := next x hx.1
  have ex : ∃ x, P x := ⟨T n, next n ⟨Nat.odd_iff.mp hn, gt, missing⟩⟩
  obtain ⟨x, hx, rx⟩ := least_seed T (fun _ ↦ rfl) P ex stable (fun _ h ↦ safe _ h.1)
  -- A nonescaping injective sequence of naturals is impossible.
  have repeat_orbit : ¬ Injective (fun k : ℕ ↦ T^[k] x) := by
    intro inj
    apply escape x hx.2 rx
    simpa only [Nat.cofinite_eq_atTop] using inj.tendsto_cofinite
  have orbit (i : ℕ) : P (T^[i] x) := by
    induction i with
    | zero => exact hx
    | succ i ih => rw [iterate_succ_apply']; exact stable _ ih
  let Q := fun y ↦ P y ∧ ∃ k : ℕ, 0 < k ∧ IsPeriodicPt T k y
  have periodic : ∃ y, Q y := by
    obtain ⟨i, j, he, ne⟩ := not_injective_iff.mp repeat_orbit
    change T^[i] x = T^[j] x at he
    rcases lt_or_gt_of_ne ne with lt | lt
    · refine ⟨_, orbit i, j-i, by omega, ?_⟩
      change T^[j-i] (T^[i] x) = T^[i] x
      rw [← iterate_add_apply, Nat.sub_add_cancel lt.le, he]
    · refine ⟨_, orbit j, i-j, by omega, ?_⟩
      change T^[i-j] (T^[j] x) = T^[j] x
      rw [← iterate_add_apply, Nat.sub_add_cancel lt.le, he]
  have forward (y) (hy : Q y) : Q (T y) := by
    obtain ⟨py, k, hk, hp⟩ := hy
    exact ⟨stable y py, k, hk, hp.apply⟩
  obtain ⟨y, ⟨py, k, hk, hp⟩, ry⟩ :=
    least_seed T (fun _ ↦ rfl) Q periodic forward (fun _ h ↦ safe _ h.1.1)
  exact cycles y py.2 ry k hk hp

/-- The two criteria are necessary even if one asks only for coverage. -/
theorem necessary (cover : ∀ n : ℕ, Odd n → 1 < n → ∃ w, n ≡ (node w).1 [MOD (node w).2]) :
    H1 ∧ H2 := by
  let T := fun x : ℕ ↦ if x % 8 = 5 then x else
    if x % 4 = 3 then (3*x+1)/2 else (3*x+1)/4
  have hit (x : ℕ) (w : List Bool) (h : x ≡ (node w).1 [MOD (node w).2]) :
      T^[w.length] x % 8 = 5 := by
    induction w generalizing x with
    | nil => exact h
    | cons b w ih =>
      rw [List.length_cons, iterate_succ_apply]
      cases b
      · obtain ⟨r, hw⟩ := (u_iff x w).mp h
        rw [show T x = (3*x+1)/2 by simp [T, show x % 8 ≠ 5 by omega, r]]
        exact ih _ hw
      · obtain ⟨r, hw⟩ := (d_iff x w).mp h
        rw [show T x = (3*x+1)/4 by simp [T, r, show x % 4 ≠ 3 by omega]]
        exact ih _ hw
  have stops (n : ℕ) (r : n % 32 = 7 ∨ n % 32 = 15 ∨ n % 32 = 27 ∨ n % 32 = 31) :
      ∃ k, T^[k] n % 8 = 5 ∧ ∀ j ≥ k, T^[j] n = T^[k] n := by
    obtain ⟨w, hw⟩ := cover n (Nat.odd_iff.mpr (by omega)) (by omega)
    have h := hit n w hw
    refine ⟨w.length, h, ?_⟩
    intro j hj
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [Nat.add_comm, iterate_add_apply]
    exact iterate_fixed (show T (T^[w.length] n) = T^[w.length] n from if_pos h) a
  constructor
  · intro n _ r p hp ret
    obtain ⟨k, hitk, eq⟩ := stops n r
    have periodic : IsPeriodicPt T p n := ret
    have hn : T^[k] n = n := (eq (p*k) (Nat.le_mul_of_pos_left k hp)).symm.trans
      (periodic.mul_const k)
    rw [hn] at hitk
    omega
  · intro n _ r grow
    obtain ⟨k, _, eq⟩ := stops n r
    obtain ⟨j, hj, big⟩ := ((eventually_ge_atTop k).and
      (tendsto_atTop.mp grow (T^[k] n + 1))).exists
    change T^[k] n + 1 ≤ T^[j] n at big
    rw [eq j hj] at big
    omega

end OMA.R_oeis_a363686_c2_R2
