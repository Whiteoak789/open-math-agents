import OMAStatements.S_mo_369117_c2
import Mathlib

namespace Aux369117

open OMA.S_mo_369117_c2

lemma u_add (s t : ℝ) : u (s + t) = u s * u t := by
  apply Subtype.ext
  show !![1, s + t; 0, 1] = !![1, s; 0, 1] * !![1, t; 0, 1]
  rw [Matrix.mul_fin_two]
  simp [add_comm]

lemma u_zero : u 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [u]

lemma u_eq_one (t : ℝ) : u t = 1 ↔ t = 0 := by
  constructor
  · intro h
    have := congrArg (fun g : Matrix.SpecialLinearGroup (Fin 2) ℝ => (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1) h
    simpa [u] using this
  · rintro rfl; exact u_zero

noncomputable def φ : Multiplicative ℝ →* Matrix.SpecialLinearGroup (Fin 2) ℝ where
  toFun t := u t.toAdd
  map_one' := u_zero
  map_mul' s t := by simp [u_add]

lemma mem_closure_iff (a b : ℝ) (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    g ∈ Subgroup.closure ({u a, u b} : Set _) ↔ ∃ m k : ℤ, g = u (m * a + k * b) := by
  constructor
  · intro hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact ⟨1, 0, by simp⟩
      · exact ⟨0, 1, by simp⟩
    | one => exact ⟨0, 0, by simp [u_zero]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨m, k, rfl⟩ := hx
      obtain ⟨m', k', rfl⟩ := hy
      exact ⟨m + m', k + k', by rw [← u_add]; push_cast; ring_nf⟩
    | inv x _ hx =>
      obtain ⟨m, k, rfl⟩ := hx
      refine ⟨-m, -k, ?_⟩
      rw [eq_comm, ← mul_eq_one_iff_eq_inv, ← u_add, u_eq_one]
      push_cast; ring
  · rintro ⟨m, k, rfl⟩
    have e1 : ∀ c : ℝ, ∀ z : ℤ, φ (Multiplicative.ofAdd c) ^ z = u (z * c) := by
      intro c z
      rw [← map_zpow φ]
      show u (Multiplicative.toAdd (Multiplicative.ofAdd c ^ z)) = _
      rw [toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul]
    have : u (m * a + k * b) = φ (Multiplicative.ofAdd a) ^ m * φ (Multiplicative.ofAdd b) ^ k := by
      rw [e1, e1, u_add]
    rw [this]
    apply Subgroup.mul_mem <;> apply Subgroup.zpow_mem <;> apply Subgroup.subset_closure
    · simp [φ]
    · simp [φ]

lemma entry_iff (t ε : ℝ) (hε : 0 < ε) :
    (∃ i j : Fin 2, ε ≤ |(u t : Matrix (Fin 2) (Fin 2) ℝ) i j - (1 : Matrix (Fin 2) (Fin 2) ℝ) i j|) ↔
      ε ≤ |t| := by
  simp only [Fin.exists_fin_two]
  simp [u, not_le.mpr hε]

lemma lower (c s : ℝ) (r N : ℤ) (hr : r ≠ 0) (hN : (r : ℝ) * s = N * c) (hs : s ≠ 0) :
    |c| / |(r : ℝ)| ≤ |s| := by
  have hN0 : N ≠ 0 := by
    rintro rfl
    simp at hN
    rcases hN with h | h
    · exact hr (by exact_mod_cast h)
    · exact hs h
  have h1 : (1 : ℝ) ≤ |(N : ℝ)| := by
    have : (1 : ℤ) ≤ |N| := Int.one_le_abs hN0
    exact_mod_cast this
  have hr' : (0 : ℝ) < |(r : ℝ)| := abs_pos.mpr (by exact_mod_cast hr)
  rw [div_le_iff₀ hr']
  have : |(r : ℝ)| * |s| = |(N : ℝ)| * |c| := by rw [← abs_mul, ← abs_mul, hN]
  nlinarith [abs_nonneg c, abs_nonneg s]

lemma real_iff (a b : ℝ) :
    (∃ ε : ℝ, 0 < ε ∧ ∀ m k : ℤ, (m : ℝ) * a + k * b ≠ 0 → ε ≤ |(m : ℝ) * a + k * b|) ↔
      ∃ p q : ℤ, (p ≠ 0 ∨ q ≠ 0) ∧ (p : ℝ) * a = q * b := by
  constructor
  · rintro ⟨ε, hε, h⟩
    by_contra hno
    have hb : b ≠ 0 := by
      rintro rfl
      exact hno ⟨0, 1, Or.inr one_ne_zero, by simp⟩
    have hb' : 0 < |b| := abs_pos.mpr hb
    obtain ⟨N, hN⟩ := exists_nat_gt (|b| / ε)
    obtain ⟨j, k, hk, -, hjk⟩ := Real.exists_int_int_abs_mul_sub_le (a / b) (Nat.succ_pos N)
    have hne : (k : ℝ) * a + (-j : ℤ) * b ≠ 0 := by
      intro h0
      apply hno
      refine ⟨k, j, Or.inl hk.ne', ?_⟩
      push_cast at h0; linarith
    have h2 := h k (-j) hne
    have h3 : |(k : ℝ) * a + (-j : ℤ) * b| = |b| * |(k : ℝ) * (a / b) - j| := by
      rw [← abs_mul]; congr 1; push_cast; field_simp; ring
    rw [h3] at h2
    have h4 : |b| * |(k : ℝ) * (a / b) - j| ≤ |b| * (1 / ((N.succ : ℕ) + 1 : ℝ)) :=
      mul_le_mul_of_nonneg_left hjk (abs_nonneg b)
    have h5 : |b| * (1 / ((N.succ : ℕ) + 1 : ℝ)) < ε := by
      rw [div_lt_iff₀ hε] at hN
      have hpos : (0 : ℝ) < (N.succ : ℕ) + 1 := by positivity
      rw [mul_one_div, div_lt_iff₀ hpos]
      push_cast
      nlinarith
    linarith
  · rintro ⟨p, q, hpq, hrel⟩
    rcases hpq with hp | hq
    · by_cases hb : b = 0
      · have ha : a = 0 := by
          have h0 : (p : ℝ) * a = 0 := by rw [hrel, hb, mul_zero]
          rcases mul_eq_zero.1 h0 with h | h
          · exact absurd (by exact_mod_cast h) hp
          · exact h
        refine ⟨1, one_pos, fun m k h => absurd (by simp [ha, hb]) h⟩
      · refine ⟨|b| / |(p : ℝ)|, div_pos (abs_pos.mpr hb) (abs_pos.mpr (by exact_mod_cast hp)), ?_⟩
        intro m k hs
        apply lower b _ p (m * q + p * k) hp _ hs
        push_cast
        linear_combination (m : ℝ) * hrel
    · by_cases ha : a = 0
      · have hb : b = 0 := by
          have h0 : (q : ℝ) * b = 0 := by rw [← hrel, ha, mul_zero]
          rcases mul_eq_zero.1 h0 with h | h
          · exact absurd (by exact_mod_cast h) hq
          · exact h
        refine ⟨1, one_pos, fun m k h => absurd (by simp [ha, hb]) h⟩
      · refine ⟨|a| / |(q : ℝ)|, div_pos (abs_pos.mpr ha) (abs_pos.mpr (by exact_mod_cast hq)), ?_⟩
        intro m k hs
        apply lower a _ q (m * q + k * p) hq _ hs
        push_cast
        linear_combination (-(k : ℝ)) * hrel

end Aux369117

open Aux369117 OMA.S_mo_369117_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_369117_c2.main := by
  intro a b
  rw [← real_iff]
  constructor
  · rintro ⟨ε, hε, h⟩
    refine ⟨ε, hε, fun m k hs => ?_⟩
    have hg := (mem_closure_iff a b _).2 ⟨m, k, rfl⟩
    have := h _ hg (fun h1 => hs ((u_eq_one _).1 h1))
    exact (entry_iff _ ε hε).1 this
  · rintro ⟨ε, hε, h⟩
    refine ⟨ε, hε, fun g hg hg1 => ?_⟩
    obtain ⟨m, k, rfl⟩ := (mem_closure_iff a b g).1 hg
    rw [entry_iff _ ε hε]
    exact h m k (fun h0 => hg1 ((u_eq_one _).2 h0))
