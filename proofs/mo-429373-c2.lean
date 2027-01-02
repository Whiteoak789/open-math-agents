import OMAStatements.S_mo_429373_c2
-- Problem: mo-429373-c2
-- Upstream: open-math-agents statements/mo-429373-c2.lean (declaration OMA.S_mo_429373_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
/-! Automorphism group of the (n+1)-dimensional Lorentz cone equals CO+(1,n) via null-cone preservation on e_0 ± e_i and √2 e_0 + e_i + e_j, polarization, and Cauchy-Schwarz time-orientation. -/
namespace OMA.P1
open OMA.S_mo_429373_c2

private def lorentzB (n : ℕ) (u v : Fin (n + 1) → ℝ) : ℝ :=
  u 0 * v 0 - ∑ i : Fin n, u i.succ * v i.succ

private lemma lorentzB_self (n : ℕ) (v : Fin (n + 1) → ℝ) :
    lorentzB n v v = lorentzQ n v := by
  simp only [lorentzB, lorentzQ, sq]

private lemma lorentzB_comm (n : ℕ) (u v : Fin (n + 1) → ℝ) :
    lorentzB n u v = lorentzB n v u := by
  simp only [lorentzB, mul_comm]

private lemma lorentzB_add_left (n : ℕ) (u₁ u₂ v : Fin (n + 1) → ℝ) :
    lorentzB n (u₁ + u₂) v = lorentzB n u₁ v + lorentzB n u₂ v := by
  simp only [lorentzB, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

private lemma lorentzB_add_right (n : ℕ) (u v₁ v₂ : Fin (n + 1) → ℝ) :
    lorentzB n u (v₁ + v₂) = lorentzB n u v₁ + lorentzB n u v₂ := by
  rw [lorentzB_comm, lorentzB_add_left, lorentzB_comm, lorentzB_comm n v₂ u]

private lemma lorentzB_smul_left (n : ℕ) (a : ℝ) (u v : Fin (n + 1) → ℝ) :
    lorentzB n (a • u) v = a * lorentzB n u v := by
  simp only [lorentzB, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring

private lemma lorentzB_smul_right (n : ℕ) (a : ℝ) (u v : Fin (n + 1) → ℝ) :
    lorentzB n u (a • v) = a * lorentzB n u v := by
  rw [lorentzB_comm, lorentzB_smul_left, lorentzB_comm]

private lemma lorentzB_sum_left {ι : Type*} (s : Finset ι) (n : ℕ)
    (f : ι → Fin (n + 1) → ℝ) (v : Fin (n + 1) → ℝ) :
    lorentzB n (∑ k ∈ s, f k) v = ∑ k ∈ s, lorentzB n (f k) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lorentzB]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, lorentzB_add_left, ih, Finset.sum_insert ha]

private lemma lorentzB_sum_right {ι : Type*} (s : Finset ι) (n : ℕ)
    (u : Fin (n + 1) → ℝ) (f : ι → Fin (n + 1) → ℝ) :
    lorentzB n u (∑ k ∈ s, f k) = ∑ k ∈ s, lorentzB n u (f k) := by
  rw [lorentzB_comm, lorentzB_sum_left]
  refine Finset.sum_congr rfl fun k _ => lorentzB_comm n _ _

private lemma lorentzQ_add (n : ℕ) (u v : Fin (n + 1) → ℝ) :
    lorentzQ n (u + v) = lorentzQ n u + 2 * lorentzB n u v + lorentzQ n v := by
  rw [← lorentzB_self, lorentzB_add_left, lorentzB_add_right, lorentzB_add_right,
    lorentzB_self, lorentzB_self, lorentzB_comm n v u]
  ring

private lemma lorentzQ_smul (n : ℕ) (a : ℝ) (v : Fin (n + 1) → ℝ) :
    lorentzQ n (a • v) = a ^ 2 * lorentzQ n v := by
  rw [← lorentzB_self, lorentzB_smul_left, lorentzB_smul_right, lorentzB_self]
  ring

private lemma lorentzQ_sub (n : ℕ) (u v : Fin (n + 1) → ℝ) :
    lorentzQ n (u - v) = lorentzQ n u - 2 * lorentzB n u v + lorentzQ n v := by
  have h : u - v = u + (-1 : ℝ) • v := by ext i; simp [sub_eq_add_neg]
  rw [h, lorentzQ_add, lorentzB_smul_right, lorentzQ_smul]
  ring

private lemma lorentzB_polarization (n : ℕ) (u v : Fin (n + 1) → ℝ) :
    2 * lorentzB n u v = lorentzQ n (u + v) - lorentzQ n u - lorentzQ n v := by
  linarith [lorentzQ_add n u v]

private lemma lorentzB_pos_of_pos_pos {n : ℕ} {u v : Fin (n + 1) → ℝ}
    (hu0 : 0 < u 0) (huQ : 0 < lorentzQ n u) (hv0 : 0 < v 0) (hvQ : 0 < lorentzQ n v) :
    0 < lorentzB n u v := by
  have hcs : (∑ i : Fin n, u i.succ * v i.succ) ^ 2 ≤
      (∑ i : Fin n, (u i.succ) ^ 2) * (∑ i : Fin n, (v i.succ) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin n => u i.succ) (fun i : Fin n => v i.succ)
  have hu_lt : ∑ i : Fin n, (u i.succ) ^ 2 < (u 0) ^ 2 := by
    unfold lorentzQ at huQ; linarith
  have hv_lt : ∑ i : Fin n, (v i.succ) ^ 2 < (v 0) ^ 2 := by
    unfold lorentzQ at hvQ; linarith
  have hu_nn : 0 ≤ ∑ i : Fin n, (u i.succ) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hv_nn : 0 ≤ ∑ i : Fin n, (v i.succ) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hprod : (∑ i : Fin n, u i.succ * v i.succ) ^ 2 < (u 0 * v 0) ^ 2 := by
    calc (∑ i : Fin n, u i.succ * v i.succ) ^ 2
        ≤ (∑ i : Fin n, (u i.succ) ^ 2) * (∑ i : Fin n, (v i.succ) ^ 2) := hcs
      _ < (u 0) ^ 2 * (v 0) ^ 2 := by
          have h1 : (∑ i : Fin n, (u i.succ) ^ 2) * (∑ i : Fin n, (v i.succ) ^ 2) ≤
              (∑ i : Fin n, (u i.succ) ^ 2) * (v 0) ^ 2 :=
            mul_le_mul_of_nonneg_left (le_of_lt hv_lt) hu_nn
          have h2 : (∑ i : Fin n, (u i.succ) ^ 2) * (v 0) ^ 2 < (u 0) ^ 2 * (v 0) ^ 2 :=
            mul_lt_mul_of_pos_right hu_lt (sq_pos_of_pos hv0)
          exact lt_of_le_of_lt h1 h2
      _ = (u 0 * v 0) ^ 2 := by ring
  have habs : |∑ i : Fin n, u i.succ * v i.succ| < u 0 * v 0 := by
    have h1 := sq_lt_sq.mp hprod
    rwa [abs_of_pos (mul_pos hu0 hv0)] at h1
  unfold lorentzB
  linarith [(abs_lt.mp habs).2]

private lemma lorentz_preserve_forward {n : ℕ}
    (g : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ))
    (c : ℝ) (hc : 0 < c) (hQ : ∀ v, lorentzQ n (g v) = c * lorentzQ n v)
    (he0 : 0 < g (Pi.single 0 1) 0) :
    ∀ v, v ∈ lorentzCone n → g v ∈ lorentzCone n := by
  intro v ⟨hv0, hvQ⟩
  have hgvQ : 0 < lorentzQ n (g v) := by rw [hQ v]; exact mul_pos hc hvQ
  refine ⟨?_, hgvQ⟩
  have hB : ∀ x y, lorentzB n (g x) (g y) = c * lorentzB n x y := fun x y => by
    have h1 := lorentzB_polarization n (g x) (g y)
    have h2 := lorentzB_polarization n x y
    rw [← map_add, hQ (x + y), hQ x, hQ y] at h1
    nlinarith
  have he0Q : lorentzQ n (Pi.single 0 (1 : ℝ)) = 1 := by
    simp [lorentzQ, Pi.single_apply]
  have hge0Q : 0 < lorentzQ n (g (Pi.single 0 1)) := by
    rw [hQ, he0Q, mul_one]; exact hc
  have hBe0v : lorentzB n (Pi.single 0 (1 : ℝ)) v = v 0 := by
    simp [lorentzB, Pi.single_apply]
  have hBpos : 0 < lorentzB n (g (Pi.single 0 1)) (g v) := by
    rw [hB, hBe0v]; exact mul_pos hc hv0
  by_contra hle
  push_neg at hle
  have hne : g v 0 ≠ 0 := by
    intro hz
    unfold lorentzQ at hgvQ
    rw [hz] at hgvQ
    have hnn : 0 ≤ ∑ i : Fin n, (g v i.succ) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    linarith
  have hneg : 0 < (-g v) 0 := by simp; exact lt_of_le_of_ne hle hne
  have hnegQ : 0 < lorentzQ n (-g v) := by
    have : -g v = (-1 : ℝ) • g v := by ext i; simp
    rw [this, lorentzQ_smul]; norm_num; exact hgvQ
  have hBneg := lorentzB_pos_of_pos_pos he0 hge0Q hneg hnegQ
  have hBneg_eq : lorentzB n (g (Pi.single 0 1)) (-g v) =
      -lorentzB n (g (Pi.single 0 1)) (g v) := by
    have : -g v = (-1 : ℝ) • g v := by ext i; simp
    rw [this, lorentzB_smul_right]; ring
  linarith

private lemma quad_nonneg_of_pos_shift (a b d : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → 0 < a + b * ε + d * ε ^ 2) : 0 ≤ a := by
  by_contra ha
  push_neg at ha
  let ε : ℝ := min 1 ((-a) / (2 * (|b| + |d| + 1)))
  have hden : 0 < 2 * (|b| + |d| + 1) := by positivity
  have hε_pos : 0 < ε := lt_min one_pos (div_pos (neg_pos.mpr ha) hden)
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  have hε_le2 : ε ≤ (-a) / (2 * (|b| + |d| + 1)) := min_le_right _ _
  have hε_sq : ε ^ 2 ≤ ε := by nlinarith
  have hb : b * ε ≤ |b| * ε := mul_le_mul_of_nonneg_right (le_abs_self b) (le_of_lt hε_pos)
  have hd : d * ε ^ 2 ≤ |d| * ε := by
    calc d * ε ^ 2 ≤ |d| * ε ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self d) (sq_nonneg ε)
      _ ≤ |d| * ε := mul_le_mul_of_nonneg_left hε_sq (abs_nonneg d)
  have hmul : (|b| + |d| + 1) * ε ≤ (-a) / 2 := by
    have h1 := (le_div_iff₀ hden).mp hε_le2
    linarith
  have hpos := h ε hε_pos
  linarith

private lemma null_preserved {n : ℕ}
    (g : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ))
    (hpres : ∀ v, g v ∈ lorentzCone n ↔ v ∈ lorentzCone n) :
    ∀ v, lorentzQ n v = 0 → lorentzQ n (g v) = 0 := by
  have hpos_case : ∀ v, lorentzQ n v = 0 → 0 < v 0 → lorentzQ n (g v) = 0 := by
    intro v hvQ hv0
    let e0 : Fin (n + 1) → ℝ := Pi.single 0 1
    have he0_cone : ∀ ε : ℝ, 0 < ε → v + ε • e0 ∈ lorentzCone n := by
      intro ε hε
      constructor
      · simp [e0, Pi.single_apply]; linarith
      · rw [lorentzQ_add, hvQ, lorentzQ_smul, lorentzB_smul_right]
        have h1 : lorentzB n v e0 = v 0 := by simp [lorentzB, e0, Pi.single_apply]
        have h2 : lorentzQ n e0 = 1 := by simp [lorentzQ, e0, Pi.single_apply]
        rw [h1, h2]
        nlinarith
    have hQ_ge : 0 ≤ lorentzQ n (g v) := by
      refine quad_nonneg_of_pos_shift (lorentzQ n (g v))
        (2 * lorentzB n (g v) (g e0)) (lorentzQ n (g e0)) fun ε hε => ?_
      have hmem := (hpres (v + ε • e0)).mpr (he0_cone ε hε)
      have hq := hmem.2
      rw [map_add, map_smul, lorentzQ_add, lorentzB_smul_right, lorentzQ_smul] at hq
      linarith
    have h0_ge : 0 ≤ g v 0 := by
      refine quad_nonneg_of_pos_shift (g v 0) (g e0 0) 0 fun ε hε => ?_
      have hmem := (hpres (v + ε • e0)).mpr (he0_cone ε hε)
      have h0 := hmem.1
      rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0
      linarith
    by_contra hne
    have hQ_pos : 0 < lorentzQ n (g v) := lt_of_le_of_ne hQ_ge (Ne.symm hne)
    have h0_ne : g v 0 ≠ 0 := by
      intro hz
      unfold lorentzQ at hQ_pos
      rw [hz] at hQ_pos
      have hnn : 0 ≤ ∑ i : Fin n, (g v i.succ) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      linarith
    have h0_pos : 0 < g v 0 := lt_of_le_of_ne h0_ge (Ne.symm h0_ne)
    have hv_in : v ∈ lorentzCone n := (hpres v).mp ⟨h0_pos, hQ_pos⟩
    linarith [hv_in.2]
  intro v hvQ
  rcases lt_trichotomy (v 0) 0 with hlt | heq | hgt
  · have hnv0 : 0 < (-v) 0 := by simp; linarith
    have hnvQ : lorentzQ n (-v) = 0 := by
      have : -v = (-1 : ℝ) • v := by ext i; simp
      rw [this, lorentzQ_smul, hvQ, mul_zero]
    have hres := hpos_case (-v) hnvQ hnv0
    rw [map_neg] at hres
    have : -g v = (-1 : ℝ) • g v := by ext i; simp
    rw [this, lorentzQ_smul] at hres
    linarith
  · have hv_zero : v = 0 := by
      unfold lorentzQ at hvQ
      rw [heq] at hvQ
      have hsum0 : ∑ i : Fin n, (v i.succ) ^ 2 = 0 := by linarith
      have hall : ∀ i : Fin n, v i.succ = 0 := fun i => by
        have hsq := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (v j.succ))).mp hsum0 i (Finset.mem_univ i)
        exact sq_eq_zero_iff.mp hsq
      ext k
      refine Fin.cases ?_ ?_ k
      · exact heq
      · exact hall
    rw [hv_zero, map_zero]
    simp [lorentzQ]
  · exact hpos_case v hvQ hgt

private lemma basis_decomp {n : ℕ} (v : Fin (n + 1) → ℝ) :
    v = v 0 • Pi.single 0 1 + ∑ i : Fin n, v i.succ • Pi.single i.succ 1 := by
  ext k
  refine Fin.cases ?_ ?_ k
  · simp [Pi.single_apply]
  · intro j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.single_apply]
    have h0 : (j.succ : Fin (n + 1)) ≠ 0 := Fin.succ_ne_zero j
    simp [h0, Fin.succ_inj]

theorem sol_aux :
    ∀ n : ℕ, 1 ≤ n →
      ∀ g : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ),
        (∀ v, g v ∈ lorentzCone n ↔ v ∈ lorentzCone n) ↔
        (∃ c : ℝ, 0 < c ∧ (∀ v, lorentzQ n (g v) = c * lorentzQ n v) ∧
          0 < g (Pi.single 0 1) 0) := by
  intro n _ g
  let e0 : Fin (n + 1) → ℝ := Pi.single 0 1
  let e : Fin n → (Fin (n + 1) → ℝ) := fun i => Pi.single i.succ 1
  constructor
  · intro hpres
    have he0_in : e0 ∈ lorentzCone n := by
      simp [lorentzCone, lorentzQ, e0, Pi.single_apply]
    have hge0_in : g e0 ∈ lorentzCone n := (hpres e0).mpr he0_in
    let c : ℝ := lorentzQ n (g e0)
    have hc : 0 < c := hge0_in.2
    have hnull := null_preserved g hpres
    have hB0i : ∀ i : Fin n, lorentzB n (g e0) (g (e i)) = 0 ∧ lorentzQ n (g (e i)) = -c := by
      intro i
      have hplus : lorentzQ n (e0 + e i) = 0 := by
        simp [lorentzQ, e0, e, Pi.single_apply, Fin.succ_ne_zero, Fin.succ_inj]
      have hminus : lorentzQ n (e0 - e i) = 0 := by
        simp [lorentzQ, e0, e, Pi.single_apply, Fin.succ_ne_zero, Fin.succ_inj]
      have h1 := hnull _ hplus
      have h2 := hnull _ hminus
      rw [map_add, lorentzQ_add] at h1
      rw [map_sub, lorentzQ_sub] at h2
      constructor <;> linarith
    have hBij : ∀ i j : Fin n, i ≠ j → lorentzB n (g (e i)) (g (e j)) = 0 := by
      intro i j hij
      let w : Fin (n + 1) → ℝ := Real.sqrt 2 • e0 + (e i + e j)
      have hwQ : lorentzQ n w = 0 := by
        have hsum : ∑ k : Fin n, ((e i + e j) k.succ) ^ 2 = 2 := by
          have hterm : ∀ k : Fin n, ((e i + e j) k.succ) ^ 2 =
              (if k = i then (1 : ℝ) else 0) + (if k = j then (1 : ℝ) else 0) := by
            intro k
            simp only [Pi.add_apply, e, Pi.single_apply, Fin.succ_inj]
            by_cases hki : k = i <;> by_cases hkj : k = j
            · exact absurd (hki.symm.trans hkj) hij
            · simp [hki, hij]
            · simp [hkj, hij.symm]
            · simp [hki, hkj]
          simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
          norm_num
        have hw0 : w 0 = Real.sqrt 2 := by
          simp [w, e0, e, Pi.single_apply, (Fin.succ_ne_zero _).symm]
        have hwk : ∀ k : Fin n, w k.succ = (e i + e j) k.succ := fun k => by
          simp [w, e0, Pi.single_apply, Fin.succ_ne_zero]
        unfold lorentzQ
        rw [hw0, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        simp only [hwk, hsum, sub_self]
      have hgwQ := hnull w hwQ
      rw [show g w = Real.sqrt 2 • g e0 + (g (e i) + g (e j)) by simp [w, map_add, map_smul]] at hgwQ
      rw [lorentzQ_add, lorentzQ_smul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        lorentzB_smul_left, lorentzB_add_right, (hB0i i).1, (hB0i j).1,
        lorentzQ_add, (hB0i i).2, (hB0i j).2] at hgwQ
      linarith
    refine ⟨c, hc, ?_, hge0_in.1⟩
    intro v
    have hgv : g v = v 0 • g e0 + ∑ i : Fin n, v i.succ • g (e i) := by
      conv_lhs => rw [basis_decomp v]
      simp [map_add, map_sum, map_smul, e0, e]
    rw [hgv, lorentzQ_add, lorentzQ_smul, lorentzB_smul_left, lorentzB_sum_right]
    have hcross : ∑ i : Fin n, lorentzB n (g e0) (v i.succ • g (e i)) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [lorentzB_smul_right, (hB0i i).1, mul_zero]
    rw [hcross, mul_zero, mul_zero, add_zero]
    have hspatial : lorentzQ n (∑ i : Fin n, v i.succ • g (e i)) =
        -c * ∑ i : Fin n, (v i.succ) ^ 2 := by
      rw [← lorentzB_self, lorentzB_sum_left]
      have hterm : ∀ i : Fin n,
          lorentzB n (v i.succ • g (e i)) (∑ j : Fin n, v j.succ • g (e j)) =
            -c * (v i.succ) ^ 2 := by
        intro i
        rw [lorentzB_smul_left, lorentzB_sum_right]
        rw [Finset.sum_eq_single i]
        · rw [lorentzB_smul_right, lorentzB_self, (hB0i i).2]; ring
        · intro j _ hji
          rw [lorentzB_smul_right, hBij i j hji.symm, mul_zero]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      simp only [hterm, ← Finset.mul_sum]
    rw [hspatial]
    have hge0_c : lorentzQ n (g e0) = c := rfl
    rw [hge0_c]
    unfold lorentzQ
    ring
  · rintro ⟨c, hc, hQ, hge0⟩ v
    constructor
    · intro hgv
      have hQ_symm : ∀ w, lorentzQ n (g.symm w) = c⁻¹ * lorentzQ n w := fun w => by
        have h := hQ (g.symm w)
        rw [g.apply_symm_apply] at h
        have hcne : c ≠ 0 := ne_of_gt hc
        field_simp [hcne]
        linarith
      have hsymm_e0 : 0 < g.symm e0 0 := by
        have hB : ∀ x y, lorentzB n (g x) (g y) = c * lorentzB n x y := fun x y => by
          have h1 := lorentzB_polarization n (g x) (g y)
          have h2 := lorentzB_polarization n x y
          rw [← map_add, hQ (x + y), hQ x, hQ y] at h1
          nlinarith
        have h1 := hB e0 (g.symm e0)
        rw [g.apply_symm_apply] at h1
        have h2 : lorentzB n (g e0) e0 = g e0 0 := by
          simp [lorentzB, e0, Pi.single_apply]
        have h3 : lorentzB n e0 (g.symm e0) = g.symm e0 0 := by
          simp [lorentzB, e0, Pi.single_apply]
        rw [h2, h3] at h1
        nlinarith
      have hres := lorentz_preserve_forward g.symm c⁻¹ (inv_pos.mpr hc) hQ_symm hsymm_e0 (g v) hgv
      rwa [g.symm_apply_apply] at hres
    · exact lorentz_preserve_forward g c hc hQ hge0 v


end OMA.P1

theorem OMA.solution : type_of% @OMA.S_mo_429373_c2.main := OMA.P1.sol_aux
