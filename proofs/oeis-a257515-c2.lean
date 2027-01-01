import OMAStatements.S_oeis_a257515_c2
import Mathlib

namespace OMA.P_oeis_a257515_c2

open OMA.S_oeis_a257515_c2 PowerSeries

/-- Paths from height `h` counted by the entry. -/
def W (h : ℕ) (p : List Step) : Prop := IsMotzkin h p ∧ ∀ x ∈ levelHeights h p, x % 2 = 0

lemma W_nil (h : ℕ) : W h [] ↔ h = 0 := by simp [W, IsMotzkin, levelHeights]

lemma W_U (h : ℕ) (p : List Step) : W h (Step.U :: p) ↔ W (h + 1) p := by
  simp [W, IsMotzkin, levelHeights]

lemma W_D0 (p : List Step) : ¬ W 0 (Step.D :: p) := by simp [W, IsMotzkin]

lemma W_D (h : ℕ) (p : List Step) : W (h + 1) (Step.D :: p) ↔ W h p := by
  simp [W, IsMotzkin, levelHeights]

lemma W_H (h : ℕ) (c : Fin 2) (p : List Step) : W h (Step.H c :: p) ↔ h % 2 = 0 ∧ W h p := by
  simp only [W, IsMotzkin, levelHeights, List.mem_cons, forall_eq_or_imp]
  tauto

/-- All step lists with x-extent `m`. -/
def ws : ℕ → List (List Step)
  | 0 => [[]]
  | 1 => (ws 0).map (List.cons Step.U) ++ (ws 0).map (List.cons Step.D)
  | 2 => (ws 1).map (List.cons Step.U) ++ (ws 1).map (List.cons Step.D)
  | (m + 3) => (ws (m + 2)).map (List.cons Step.U) ++ (ws (m + 2)).map (List.cons Step.D) ++
      (ws m).map (List.cons (Step.H 0)) ++ (ws m).map (List.cons (Step.H 1))

lemma mem_ws : ∀ (p : List Step) (m : ℕ), p ∈ ws m ↔ xLength p = m
  | [], m => by rcases m with _ | _ | _ | m <;> simp [ws, xLength]
  | (x :: q), m => by
    have ih := mem_ws q
    rcases x with _ | _ | c
    · rcases m with _ | _ | _ | m <;> rw [ws] <;> simp [xLength, ih]
    · rcases m with _ | _ | _ | m <;> rw [ws] <;> simp [xLength, ih]
    · rcases m with _ | _ | _ | m
      · simp [ws, xLength]
      · rw [ws]; simp [xLength]
      · rw [ws]; simp [xLength]
      · rw [ws]; fin_cases c <;> simp [xLength, ih]

theorem nodup_ws : ∀ m, (ws m).Nodup
  | 0 => by simp [ws]
  | 1 => by simp [ws]
  | 2 => by simp [ws]
  | (m + 3) => by
    have h0 := nodup_ws (m + 2)
    have h1 := nodup_ws m
    simp only [ws]
    simp [List.nodup_append, List.Nodup.map List.cons_injective h0,
      List.Nodup.map List.cons_injective h1]
    all_goals aesop

open Classical in
/-- The number of step lists of x-extent `m` counted from height `h`. -/
noncomputable def g (m h : ℕ) : ℕ := (ws m).countP (fun p => decide (W h p))

lemma g_zero (h : ℕ) : g 0 h = if h = 0 then 1 else 0 := by
  classical
  by_cases hh : h = 0 <;> simp [g, ws, W_nil, hh]

open Classical in
lemma cU (m h : ℕ) : (ws m).countP (fun p => decide (W h (Step.U :: p))) = g m (h + 1) := by
  classical
  simp only [g, W_U]

open Classical in
lemma cD (m h : ℕ) : (ws m).countP (fun p => decide (W h (Step.D :: p))) =
    if h = 0 then 0 else g m (h - 1) := by
  classical
  rcases h with _ | h
  · simp [W_D0]
  · simp [g, W_D]

open Classical in
lemma cH (m h : ℕ) (c : Fin 2) : (ws m).countP (fun p => decide (W h (Step.H c :: p))) =
    if h % 2 = 0 then g m h else 0 := by
  classical
  by_cases hp : h % 2 = 0
  · simp [g, W_H, hp]
  · simp [W_H, hp]

lemma g_one (h : ℕ) : g 1 h = g 0 (h + 1) + (if h = 0 then 0 else g 0 (h - 1)) := by
  classical
  have e1 := cU 0 h
  have e2 := cD 0 h
  simp only [g, ws, List.countP_append, List.countP_map, Function.comp_def] at e1 e2 ⊢
  rw [e1, e2]

lemma g_two (h : ℕ) : g 2 h = g 1 (h + 1) + (if h = 0 then 0 else g 1 (h - 1)) := by
  classical
  have e1 := cU 1 h
  have e2 := cD 1 h
  simp only [g, List.countP_append, List.countP_map, Function.comp_def] at e1 e2 ⊢
  rw [show ws 2 = (ws 1).map (List.cons Step.U) ++ (ws 1).map (List.cons Step.D) from rfl,
    List.countP_append, List.countP_map, List.countP_map]
  simp only [Function.comp_def]
  rw [e1, e2]

lemma g_three (m h : ℕ) : g (m + 3) h = g (m + 2) (h + 1) + (if h = 0 then 0 else g (m + 2) (h - 1)) +
    2 * (if h % 2 = 0 then g m h else 0) := by
  classical
  have e1 := cU (m + 2) h
  have e2 := cD (m + 2) h
  have e3 := cH m h
  simp only [g, List.countP_append, List.countP_map, Function.comp_def] at e1 e2 e3 ⊢
  rw [show ws (m + 3) = (ws (m + 2)).map (List.cons Step.U) ++ (ws (m + 2)).map (List.cons Step.D) ++
      (ws m).map (List.cons (Step.H 0)) ++ (ws m).map (List.cons (Step.H 1)) from rfl]
  simp only [List.countP_append, List.countP_map, Function.comp_def]
  rw [e1, e2, e3 0, e3 1]
  ring

/-- The generating function of the paths counted from height `h`, by x-extent. -/
noncomputable def Φ (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => (g m h : ℚ)

noncomputable def c2 (h : ℕ) : ℚ⟦X⟧ := if h = 0 then 0 else 1
noncomputable def e (h : ℕ) : ℚ⟦X⟧ := if h % 2 = 0 then 2 else 0
noncomputable def δ (h : ℕ) : ℚ⟦X⟧ := if h = 0 then 1 else 0

lemma t2 (n : ℕ) (f : ℚ⟦X⟧) : coeff n (2 * f) = 2 * coeff n f := by
  rw [← map_ofNat C 2, coeff_C_mul]

lemma Φ_rec (h : ℕ) :
    Φ h = δ h + X * (Φ (h + 1) + c2 h * Φ (h - 1) + X ^ 2 * (e h * Φ h)) := by
  ext n
  rcases n with _ | _ | _ | m
  · by_cases hh : h = 0 <;> simp [Φ, δ, g_zero, hh]
  · rw [map_add, coeff_succ_X_mul]
    have hδ : coeff 1 (δ h) = 0 := by
      unfold δ
      split_ifs <;> simp
    rw [hδ]
    simp only [Φ, coeff_mk]
    rw [g_one]
    by_cases h0 : h = 0 <;> simp [c2, h0]
  · rw [map_add, coeff_succ_X_mul]
    have hδ : coeff 2 (δ h) = 0 := by
      unfold δ
      split_ifs <;> simp
    rw [hδ]
    simp only [Φ, coeff_mk]
    rw [g_two]
    by_cases h0 : h = 0 <;> simp [c2, h0, coeff_X_pow_mul']
  · rw [map_add, coeff_succ_X_mul]
    have hδ : coeff (m + 3) (δ h) = 0 := by
      unfold δ
      split_ifs <;> simp
    rw [hδ]
    simp only [Φ, coeff_mk]
    rw [g_three]
    by_cases h0 : h = 0 <;> by_cases hp : h % 2 = 0 <;>
      simp [c2, e, h0, hp, coeff_X_pow_mul', t2]

lemma uniq (D : ℕ → ℚ⟦X⟧)
    (hD : ∀ h, D h = X * (D (h + 1) + c2 h * D (h - 1) + X ^ 2 * (e h * D h))) :
    ∀ h, D h = 0 := by
  have hd : ∀ n : ℕ, ∀ h, X ^ n ∣ D h := by
    intro n
    induction n with
    | zero => intro h; simp
    | succ n ih =>
      intro h
      rw [hD h, pow_succ, mul_comm (X ^ n) X]
      apply mul_dvd_mul_left
      exact dvd_add (dvd_add (ih (h + 1)) (Dvd.dvd.mul_left (ih (h - 1)) _))
        (Dvd.dvd.mul_left (Dvd.dvd.mul_left (ih h) _) _)
  intro h
  ext n
  have := (X_pow_dvd_iff.1 (hd (n + 1) h)) n (by omega)
  simpa using this

lemma S_sq : S ^ 2 = R := by
  rw [S, sq, ← coe_substAlgHom (.of_constantCoeff_zero' (by simp [R])),
    ← map_mul, ← binomialSeries_add, show (1 / 2 + 1 / 2 : ℚ) = (1 : ℕ) by norm_num,
    binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X]
  ring

lemma S_const : constantCoeff S = 1 := by
  have hR : constantCoeff (R - 1) = 0 := by simp [R]
  have hf : constantCoeff (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1) = 0 := by
    simp [binomialSeries_constantCoeff]
  have h := constantCoeff_subst_eq_zero hR _ hf
  rw [S, show PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) =
      1 + (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1) by ring,
    ← coe_substAlgHom (.of_constantCoeff_zero' hR), map_add, map_one, coe_substAlgHom, map_add,
    map_one, add_eq_left]
  exact h

lemma S_one : coeff 1 S = 0 := by
  have h := congrArg (coeff 1) S_sq
  rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simp [Finset.sum_range_succ, R, coeff_X_pow, S_const, ← map_ofNat C] at h
  linarith

/-- The numerator 1 - 2x^3 - S divided by x^2. -/
noncomputable def M : ℚ⟦X⟧ := PowerSeries.mk fun n => coeff (n + 2) (1 - 2 * X ^ 3 - S)

lemma X2M : X ^ 2 * M = 1 - 2 * X ^ 3 - S := by
  ext n
  rcases n with _ | _ | n
  · simp [S_const]
  · simp [S_one, coeff_X_pow_mul', ← map_ofNat C, coeff_X_pow]
  · simp [coeff_X_pow_mul', M]

/-- The series of the paths from height 0: the entry's g.f. -/
noncomputable def A : ℚ⟦X⟧ := M * (2 - 4 * X ^ 3 : ℚ⟦X⟧)⁻¹

lemma hQ : (2 - 4 * X ^ 3 : ℚ⟦X⟧) * (2 - 4 * X ^ 3 : ℚ⟦X⟧)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp [← map_ofNat C])

lemma AQ : A * (2 - 4 * X ^ 3) = M := by
  unfold A
  linear_combination M * hQ

lemma X2A : X ^ 2 * A = G := by
  unfold A G
  rw [← mul_assoc, X2M]

lemma S_eq : S = (1 - 2 * X ^ 3) - 2 * X ^ 2 * (1 - 2 * X ^ 3) * A := by
  linear_combination X2M + X ^ 2 * AQ

lemma h1' : A * (1 - 2 * X ^ 3) = 1 + X ^ 2 * A ^ 2 * (1 - 2 * X ^ 3) := by
  have h4 : (X ^ 2 * (4 * (1 - 2 * X ^ 3))) *
      (A * (1 - 2 * X ^ 3) - (1 + X ^ 2 * A ^ 2 * (1 - 2 * X ^ 3))) = 0 := by
    have hs := S_sq
    rw [S_eq, R] at hs
    linear_combination -hs
  rcases mul_eq_zero.1 h4 with h' | h'
  · exfalso
    rcases mul_eq_zero.1 h' with h'' | h''
    · exact pow_ne_zero 2 X_ne_zero h''
    · have := congrArg constantCoeff h''
      simp [← map_ofNat C] at this
  · exact sub_eq_zero.1 h'

/-- The series of paths from an odd height down to the next lower level, over x. -/
noncomputable def B : ℚ⟦X⟧ := (1 - X ^ 2 * A)⁻¹

lemma hB : B * (1 - X ^ 2 * A) = 1 :=
  PowerSeries.inv_mul_cancel _ (by simp)

lemma hA1 : A * (1 - 2 * X ^ 3 - X ^ 2 * B) = 1 := by
  linear_combination B * h1' + (1 - A * (1 - 2 * X ^ 3)) * hB

/-- The candidate solution. -/
noncomputable def Ψ (h : ℕ) : ℚ⟦X⟧ :=
  if h % 2 = 0 then (X ^ 2 * A * B) ^ (h / 2) * A else X * B * (X ^ 2 * A * B) ^ (h / 2) * A

lemma Ψ_even (j : ℕ) : Ψ (2 * j) = (X ^ 2 * A * B) ^ j * A := by
  unfold Ψ; rw [if_pos (by omega), show 2 * j / 2 = j by omega]

lemma Ψ_odd (j : ℕ) : Ψ (2 * j + 1) = X * B * (X ^ 2 * A * B) ^ j * A := by
  unfold Ψ; rw [if_neg (by omega), show (2 * j + 1) / 2 = j by omega]

lemma Ψ_rec (h : ℕ) :
    Ψ h = δ h + X * (Ψ (h + 1) + c2 h * Ψ (h - 1) + X ^ 2 * (e h * Ψ h)) := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' h
  · rcases j with _ | i
    · have e1 := Ψ_even 0
      have e2 := Ψ_odd 0
      simp only [δ, c2, e, Nat.mul_zero, zero_add, Nat.zero_mod, if_true, pow_zero,
        one_mul] at e1 e2 ⊢
      rw [e1, e2]
      linear_combination hA1
    · rw [show 2 * (i + 1) - 1 = 2 * i + 1 by omega, Ψ_even, Ψ_odd, Ψ_odd]
      simp only [δ, c2, e, if_neg (show ¬ (2 * (i + 1) = 0) by omega),
        if_pos (show 2 * (i + 1) % 2 = 0 by omega)]
      linear_combination (X ^ 2 * A * B) ^ (i + 1) * hA1
  · rw [show 2 * j + 1 + 1 = 2 * (j + 1) by ring, show 2 * j + 1 - 1 = 2 * j by omega, Ψ_even,
      Ψ_even, Ψ_odd]
    simp only [δ, c2, e, if_neg (show ¬ (2 * j + 1 = 0) by omega),
      if_neg (show ¬ ((2 * j + 1) % 2 = 0) by omega)]
    linear_combination (X * (X ^ 2 * A * B) ^ j * A) * hB

lemma Φ_eq_Ψ (h : ℕ) : Φ h = Ψ h := by
  have := uniq (fun h => Φ h - Ψ h) (fun h => by
    have e1 := Φ_rec h
    have e2 := Ψ_rec h
    linear_combination e1 - e2)
  exact sub_eq_zero.1 (this h)

lemma a_eq_g (n : ℕ) : a n = g n 0 := by
  classical
  let L := (ws n).filter (fun p => decide (W 0 p))
  have e : {p : List Step // xLength p = n ∧ IsMotzkin 0 p ∧ ∀ x ∈ levelHeights 0 p, x % 2 = 0} ≃
      {p // p ∈ L.toFinset} :=
    Equiv.subtypeEquivRight (fun p => by
      simp only [L, List.mem_toFinset, List.mem_filter, mem_ws, decide_eq_true_eq]
      rfl)
  rw [a, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    List.toFinset_card_of_nodup ((nodup_ws _).filter _), g, List.countP_eq_length_filter]

lemma a_eq_coeff (n : ℕ) : (a n : ℚ) = coeff (n + 2) G := by
  have h := congrArg (coeff n) (Φ_eq_Ψ 0)
  have h0 := Ψ_even 0
  simp only [Nat.mul_zero, pow_zero, one_mul] at h0
  rw [h0] at h
  simp only [Φ, coeff_mk] at h
  rw [a_eq_g, h, ← X2A, coeff_X_pow_mul]

/-- The former edition's numbers. -/
noncomputable def pa (n : ℕ) : ℚ := coeff (n + 2) G

/-- Mathar's recurrence for the coefficients of the g.f. (the former edition's theorem; the
argument is the proof of oeis-a257515 on upstream main). -/
theorem pa_rec : ∀ n : ℕ, 8 ≤ n →
    ((n : ℚ) + 2) * pa n + ((n : ℚ) + 1) * pa (n - 1) + ((n : ℚ) + 4) * pa (n - 2)
      + (-8 * (n : ℚ) + 12) * pa (n - 3) + (-24 * (n : ℚ) + 68) * pa (n - 4)
      + (-12 * (n : ℚ) + 40) * pa (n - 5) + (12 * (n : ℚ) - 44) * pa (n - 6)
      + (44 * (n : ℚ) - 200) * pa (n - 7) + (20 * (n : ℚ) - 120) * pa (n - 8) = 0 := by
  intro n hn
  obtain ⟨m, rfl⟩ := le_iff_exists_add'.1 hn
  -- Prove the square identity in the substitution algebra, for the whole radicand.
  have hS : S ^ 2 = R := by
    rw [S, sq, ← coe_substAlgHom (.of_constantCoeff_zero' (by simp [R])),
      ← map_mul, ← binomialSeries_add, show (1 / 2 + 1 / 2 : ℚ) = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X]
    ring
  unfold R at hS
  unfold pa G
  generalize hd : (_ * _⁻¹ : ℚ⟦X⟧) = G
  have hG := (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])).1 hd.symm
  have h1 := congrArg (d⁄dX ℚ) hS
  have h2 := congrArg (d⁄dX ℚ) hG
  simp [← map_ofNat C] at h1 h2
  simp only [map_ofNat] at h1 h2
  -- Eliminate the square root and its derivative before extracting coefficients.
  have key :
      (4 * X + 4 * X ^ 2 + 4 * X ^ 3 - 32 * X ^ 4 - 96 * X ^ 5 - 48 * X ^ 6 + 48 * X ^ 7
        + 176 * X ^ 8 + 80 * X ^ 9) * d⁄dX ℚ G + (16 * X ^ 2 + 16 * X ^ 3 + 80 * X ^ 4
        + 16 * X ^ 5 + 16 * X ^ 6 + 80 * X ^ 7) * G =
      8 * X ^ 2 + 8 * X ^ 3 + 40 * X ^ 4 + 8 * X ^ 5 + 8 * X ^ 6 + 40 * X ^ 7 := by
    refine mul_left_cancel₀ (a := (1 - 2 * X ^ 3 : ℚ⟦X⟧))
      (ne_of_apply_ne constantCoeff (by simp [map_ofNat])) ?_
    linear_combination -(X + X ^ 2 + 5 * X ^ 3) * ((-2 + 8 * X ^ 2 + 8 * X ^ 3 - 16 * X ^ 5
      - 8 * X ^ 6) * h2 - (8 * X + 12 * X ^ 2 - 40 * X ^ 4 - 24 * X ^ 5) * hG + (S * h1
      - 2 * d⁄dX ℚ S * hS))
  have h := congrArg (coeff (m+10)) key
  simp [← map_ofNat C, add_mul, sub_mul, mul_assoc, coeff_C_mul,
    coeff_derivative, coeff_X_pow_mul', add_assoc] at h ⊢
  linear_combination h/4

end OMA.P_oeis_a257515_c2

open OMA.P_oeis_a257515_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a257515_c2.main := by
  refine ⟨a_eq_coeff, fun n hn => ?_⟩
  simp only [a_eq_coeff]
  exact pa_rec n hn
