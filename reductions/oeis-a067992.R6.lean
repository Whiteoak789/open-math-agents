import OMAStatements.S_oeis_a067992

/-!
Split at the reduced pair of a first non-coprime step.

If `a n` and `a (n+1)` first share a factor `d ≥ 2`, write `a n = d*x`, `a (n+1) = d*y`. Up to step `n` the
walk is a greedy trail of coprime edges (each unordered pair used once, each step the least unused coprime
neighbour), the reduced pair `{x, y}` is unused, and every coprime neighbour of `a n` below `d*y` is used.
Each hypothesis rules this out for one range of `(x, y)`:
H1 for `x + y ≤ 4351` (a finite certificate), H2 for `max x y ≥ 131072`, H3 for `12500 ≤ max x y < 131072`,
H4 for `max x y < 12500` with `x + y > 4351`.

Route: R. Gage, "Consecutive terms of OEIS A067992 are coprime", Zenodo record 25618117 (CC-BY-4.0).
-/

namespace OMA.R_oeis_a067992_R6

open OMA.S_oeis_a067992

def H1 : Prop :=
  ∀ (b : ℕ → ℕ) (n d x y : ℕ), b 0 = 1 → (∀ i, 0 < b i) → (∀ i < n, (b i).Coprime (b (i+1))) →
    (∀ i < n, ¬ ∃ k < i, (b k = b i ∧ b (k+1) = b (i+1)) ∨ (b k = b (i+1) ∧ b (k+1) = b i)) →
    (∀ i < n, ∀ w, 0 < w → w < b (i+1) → (b i).Coprime w →
      ∃ k < i, (b k = b i ∧ b (k+1) = w) ∨ (b k = w ∧ b (k+1) = b i)) →
    1 < d → 0 < x → 0 < y → x ≠ y → x.Coprime y → b n = d*x →
    (¬ ∃ k < n, (b k = x ∧ b (k+1) = y) ∨ (b k = y ∧ b (k+1) = x)) →
    (∀ w, 0 < w → w < d*y → (b n).Coprime w →
      ∃ k < n, (b k = b n ∧ b (k+1) = w) ∨ (b k = w ∧ b (k+1) = b n)) →
    x + y ≤ 4351 → False

def H2 : Prop :=
  ∀ (b : ℕ → ℕ) (n d x y : ℕ), b 0 = 1 → (∀ i, 0 < b i) → (∀ i < n, (b i).Coprime (b (i+1))) →
    (∀ i < n, ¬ ∃ k < i, (b k = b i ∧ b (k+1) = b (i+1)) ∨ (b k = b (i+1) ∧ b (k+1) = b i)) →
    (∀ i < n, ∀ w, 0 < w → w < b (i+1) → (b i).Coprime w →
      ∃ k < i, (b k = b i ∧ b (k+1) = w) ∨ (b k = w ∧ b (k+1) = b i)) →
    1 < d → 0 < x → 0 < y → x ≠ y → x.Coprime y → b n = d*x →
    (¬ ∃ k < n, (b k = x ∧ b (k+1) = y) ∨ (b k = y ∧ b (k+1) = x)) →
    (∀ w, 0 < w → w < d*y → (b n).Coprime w →
      ∃ k < n, (b k = b n ∧ b (k+1) = w) ∨ (b k = w ∧ b (k+1) = b n)) →
    131072 ≤ max x y → False

def H3 : Prop :=
  ∀ (b : ℕ → ℕ) (n d x y : ℕ), b 0 = 1 → (∀ i, 0 < b i) → (∀ i < n, (b i).Coprime (b (i+1))) →
    (∀ i < n, ¬ ∃ k < i, (b k = b i ∧ b (k+1) = b (i+1)) ∨ (b k = b (i+1) ∧ b (k+1) = b i)) →
    (∀ i < n, ∀ w, 0 < w → w < b (i+1) → (b i).Coprime w →
      ∃ k < i, (b k = b i ∧ b (k+1) = w) ∨ (b k = w ∧ b (k+1) = b i)) →
    1 < d → 0 < x → 0 < y → x ≠ y → x.Coprime y → b n = d*x →
    (¬ ∃ k < n, (b k = x ∧ b (k+1) = y) ∨ (b k = y ∧ b (k+1) = x)) →
    (∀ w, 0 < w → w < d*y → (b n).Coprime w →
      ∃ k < n, (b k = b n ∧ b (k+1) = w) ∨ (b k = w ∧ b (k+1) = b n)) →
    12500 ≤ max x y → max x y < 131072 → False

def H4 : Prop :=
  ∀ (b : ℕ → ℕ) (n d x y : ℕ), b 0 = 1 → (∀ i, 0 < b i) → (∀ i < n, (b i).Coprime (b (i+1))) →
    (∀ i < n, ¬ ∃ k < i, (b k = b i ∧ b (k+1) = b (i+1)) ∨ (b k = b (i+1) ∧ b (k+1) = b i)) →
    (∀ i < n, ∀ w, 0 < w → w < b (i+1) → (b i).Coprime w →
      ∃ k < i, (b k = b i ∧ b (k+1) = w) ∨ (b k = w ∧ b (k+1) = b i)) →
    1 < d → 0 < x → 0 < y → x ≠ y → x.Coprime y → b n = d*x →
    (¬ ∃ k < n, (b k = x ∧ b (k+1) = y) ∨ (b k = y ∧ b (k+1) = x)) →
    (∀ w, 0 < w → w < d*y → (b n).Coprime w →
      ∃ k < n, (b k = b n ∧ b (k+1) = w) ∨ (b k = w ∧ b (k+1) = b n)) →
    max x y < 12500 → 4351 < x + y → False

theorem ratio_swap (x y : ℕ) : ratio x y = ratio y x := min_comm _ _

theorem ratio_ordered {x y : ℕ} (hx : 0 < x) (h : x ≤ y) : ratio x y = (x : ℚ) / y := by
  have hy : 0 < y := hx.trans_le h
  apply min_eq_left
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast Nat.mul_le_mul h h

theorem ratio_one_order {x y u v : ℕ} (hx : 0 < x) (hu : 0 < u) (h : x ≤ y) (g : u ≤ v)
    (hxy : x.Coprime y) (huv : u.Coprime v) (he : ratio x y = ratio u v) : x = u ∧ y = v := by
  have hy := hx.trans_le h
  have hv := hu.trans_le g
  rw [ratio_ordered hx h, ratio_ordered hu g, div_eq_div_iff (by positivity) (by positivity)] at he
  have e : x*v = u*y := by exact_mod_cast he
  have a := hxy.dvd_of_dvd_mul_right (m := u) (by rw [← e]; simp)
  have b := huv.dvd_of_dvd_mul_right (m := x) (by rw [e]; simp)
  have ex := Nat.dvd_antisymm a b
  subst u
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hx e.symm⟩

theorem ratio_unique {x y u v : ℕ} (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (hv : 0 < v)
    (hxy : x.Coprime y) (huv : u.Coprime v) (he : ratio x y = ratio u v) :
    (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  rcases le_total x y with a | a <;> rcases le_total u v with b | b
  · exact .inl (ratio_one_order hx hu a b hxy huv he)
  · rw [ratio_swap u v] at he
    exact .inr (ratio_one_order hx hv a b hxy huv.symm he)
  · rw [ratio_swap x y] at he
    exact .inr (ratio_one_order hy hu a b hxy.symm huv he).symm
  · rw [ratio_swap x y, ratio_swap u v] at he
    exact .inl (ratio_one_order hy hv a b hxy.symm huv.symm he).symm

theorem ratio_scaled {d : ℕ} (hd : 0 < d) (x y : ℕ) : ratio (d*x) (d*y) = ratio x y := by
  have h : (d : ℚ) ≠ 0 := by positivity
  simp only [ratio, Nat.cast_mul, mul_div_mul_left _ _ h]

theorem greedy_used {a : ℕ → ℕ} {i y : ℕ} (hp : ∀ j, 0 < a j)
    (hc : ∀ j < i, (a j).Coprime (a (j+1))) (hy : 0 < y) (hcy : (a i).Coprime y)
    (h : ¬ Admissible a (i+1) y) :
    ∃ k < i, (a k = a i ∧ a (k+1) = y) ∨ (a k = y ∧ a (k+1) = a i) := by
  unfold Admissible at h
  push Not at h
  obtain ⟨k, hk, hi, e⟩ := h
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simp only [Nat.add_sub_cancel, Nat.succ_eq_add_one] at e
  rw [ratio_swap (a (j+1)), ratio_swap y] at e
  exact ⟨j, by omega, ratio_unique (hp j) (hp _) (hp _) hy (hc j (by omega)) hcy e⟩

theorem greedy_absent {a : ℕ → ℕ} {n x y : ℕ} (h : Admissible a (n+1) (a (n+1)))
    (he : ratio (a (n+1)) (a n) = ratio y x) :
    ¬ ∃ k < n, (a k = x ∧ a (k+1) = y) ∨ (a k = y ∧ a (k+1) = x) := by
  rintro ⟨k, hk, hxy⟩
  have hn := h (k+1) (by omega) (by omega)
  simp only [Nat.add_sub_cancel] at hn
  apply hn
  rw [he]
  rcases hxy with ⟨e, f⟩ | ⟨e, f⟩
  · rw [e, f]
  · rw [e, f, ratio_swap]

theorem first_failure
    (exclude : ∀ (b : ℕ → ℕ) (n d x y : ℕ), b 0 = 1 → (∀ i, 0 < b i) →
      (∀ i < n, (b i).Coprime (b (i+1))) →
      (∀ i < n, ¬ ∃ k < i, (b k = b i ∧ b (k+1) = b (i+1)) ∨ (b k = b (i+1) ∧ b (k+1) = b i)) →
      (∀ i < n, ∀ w, 0 < w → w < b (i+1) → (b i).Coprime w →
        ∃ k < i, (b k = b i ∧ b (k+1) = w) ∨ (b k = w ∧ b (k+1) = b i)) →
      1 < d → 0 < x → 0 < y → x ≠ y → x.Coprime y → b n = d*x →
      (¬ ∃ k < n, (b k = x ∧ b (k+1) = y) ∨ (b k = y ∧ b (k+1) = x)) →
      (∀ w, 0 < w → w < d*y → (b n).Coprime w →
        ∃ k < n, (b k = b n ∧ b (k+1) = w) ∨ (b k = w ∧ b (k+1) = b n)) → False) :
    type_of% @OMA.S_oeis_a067992.main := by
  intro a h0 h n
  have hp : ∀ j, 0 < a j := by
    intro j
    by_cases hz : j = 0
    · simp [hz, h0]
    · exact (h j (by omega)).1
  have h1 : a 1 = 1 := by
    have hpos := hp 1
    by_contra hne
    apply (h 1 (by decide)).2.2 1 (by decide) (by omega)
    intro k hk hlt
    omega
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_contra hbad
    have hn : 0 < n := by
      by_contra! hn
      have he : n = 0 := by omega
      simp [he, h0] at hbad
    let d := Nat.gcd (a n) (a (n+1))
    let x := a n / d
    let y := a (n+1) / d
    have hd : 0 < d := Nat.gcd_pos_of_pos_left _ (hp n)
    have hd1 : 1 < d := by
      change d ≠ 1 at hbad
      omega
    have ex : d*x = a n := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have ey : d*y = a (n+1) := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    have hx : 0 < x := Nat.pos_of_mul_pos_left (ex.symm ▸ hp n)
    have hy : 0 < y := Nat.pos_of_mul_pos_left (ey.symm ▸ hp (n+1))
    have hc : x.Coprime y := Nat.coprime_div_gcd_div_gcd hd
    have he : ratio (a (n+1)) (a n) = ratio y x :=
      (congrArg₂ ratio ey ex).symm.trans (ratio_scaled hd y x)
    have hf := greedy_absent (h (n+1) (by omega)).2.1 he
    have hne : x ≠ y := by
      intro e
      have hx1 : x = 1 := by
        have hg := hc.gcd_eq_one
        rwa [← e, Nat.gcd_self] at hg
      exact hf ⟨0, hn, Or.inl ⟨h0.trans hx1.symm, h1.trans (hx1.symm.trans e)⟩⟩
    refine exclude a n d x y h0 hp ih ?_ ?_ hd1 hx hy hne hc ex.symm hf ?_
    · intro i _
      exact greedy_absent (h (i+1) (by omega)).2.1 rfl
    · intro i hi w hw hlt hcw
      exact greedy_used hp (fun j hj => ih j (by omega)) hw hcw ((h (i+1) (by omega)).2.2 w hw hlt)
    · intro w hw hwlt hcw
      exact greedy_used hp ih hw hcw ((h (n+1) (by omega)).2.2 w hw (hwlt.trans_eq ey))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a067992.main := by
  intro h1 h2 h3 h4
  apply first_failure
  intro b n d x y t0 tp tc tf tl hd hx hy hne hc he hfree hleast
  by_cases s : x + y ≤ 4351
  · exact h1 b n d x y t0 tp tc tf tl hd hx hy hne hc he hfree hleast s
  by_cases big : 131072 ≤ max x y
  · exact h2 b n d x y t0 tp tc tf tl hd hx hy hne hc he hfree hleast big
  by_cases mid : 12500 ≤ max x y
  · exact h3 b n d x y t0 tp tc tf tl hd hx hy hne hc he hfree hleast mid (by omega)
  exact h4 b n d x y t0 tp tc tf tl hd hx hy hne hc he hfree hleast (by omega) (by omega)

end OMA.R_oeis_a067992_R6
