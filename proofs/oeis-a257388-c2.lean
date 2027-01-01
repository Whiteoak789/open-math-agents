import OMAStatements.S_oeis_a257388_c2
import Mathlib

/- The former edition's proof (upstream main, proofs/oeis-a257388.lean), restated as a lemma for
any function with the defining recursion; it derives Mathar's recurrence from that recursion. -/
namespace OMA.P_oeis_a257388_c2.Former

open PowerSeries

/- The former edition's proof (upstream main, proofs/oeis-a257388.lean), stated for any function
with the defining recursion instead of the former edition's `a`; the steps are unchanged. -/
lemma main' (a : ℕ → ℤ) (h0 : a 0 = 1) (h1 : a 1 = 4)
    (hrec : ∀ n, a (n + 2) = 4 ^ (n + 2) + ∑ k : Fin (n + 1), a k * a (n - k)) :
    ∀ n : ℕ, 3 ≤ n →
    ((n : ℤ) + 2) * a n + 8 * (-(n : ℤ) - 1) * a (n - 1) + 4 * (3 * (n : ℤ) + 1) * a (n - 2)
      + 8 * (2 * (n : ℤ) - 3) * a (n - 3) = 0 :=
  fun | m+3, _ => by
          have hW : (mk a : ℤ⟦X⟧) - X ^ 2 * mk a ^ 2 = mk ((4 : ℤ) ^ ·) := by
            ext n
            match n with
            | 0 => simp [h0]
            | 1 => simp [h1, coeff_X_pow_mul']
            | n + 2 =>
              rw [map_sub, coeff_X_pow_mul, sq, coeff_mul, coeff_mk, coeff_mk, hrec,
                Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (mk a) * coeff j (mk a)),
                Fin.sum_univ_eq_sum_range (fun k => a k * a (n - k))]
              simp
          have hD : (1 - (X + X) - (X + X)) * (mk ((4 : ℤ) ^ ·) : ℤ⟦X⟧) = 1 := by
            ext n; cases n <;> simp [sub_mul, add_mul, pow_succ] <;> ring
          have hG : (1 - (X + X) - (X + X)) * ((X + X) * X * mk a - 1) ^ 2 = 1 - (X + X) - (X + X) - (X + X) ^ 2 := by
            linear_combination (-4 * X ^ 2 * (1 - 4 * X)) * hW + (-4 * X ^ 2) * hD
          have h := congr(d⁄dX ℤ $hG)
          simp at h
          have hX (j : ℕ) : coeff j (X * d⁄dX ℤ (mk a)) = j * a j := by
            cases j <;> simp [coeff_derivative, mul_comm]
          let H := X*d⁄dX ℤ (mk a)
          have E : X * (8 • mk a + 4 • H + X * (X * (112 • mk a + 48 • H + X * (96 • mk a + 64 • H)) - 64 • mk a - 32 • H)) = 8 • X - 16 • X ^ 2 := by
            simp [H]
            linear_combination ((1 - 4 * X) * (2 * X ^ 2 * mk a - 1)) * h + (4 * (2 * X ^ 2 * mk a - 1) - 2 * (1 - 4 * X) * (4 * X * mk a + 2 * X * H)) * hG
          have E2 := congr(coeff (m+4) $E)
          simp [H, hX, coeff_X, -nsmul_eq_mul] at E2
          simp
          push_cast [nsmul_eq_mul] at E2 ⊢
          linarith

end OMA.P_oeis_a257388_c2.Former

namespace OMA.P_oeis_a257388_c2

open OMA.S_oeis_a257388_c2 PowerSeries

/-- Paths from height `h` counted by the entry. -/
def W (h : ℕ) (p : List Step) : Prop := IsMotzkin h p ∧ ∀ x ∈ levelHeights h p, x % 2 = 0

lemma W_nil (h : ℕ) : W h [] ↔ h = 0 := by simp [W, IsMotzkin, levelHeights]

lemma W_U (h : ℕ) (p : List Step) : W h (Step.U :: p) ↔ W (h + 1) p := by
  simp [W, IsMotzkin, levelHeights]

lemma W_D0 (p : List Step) : ¬ W 0 (Step.D :: p) := by simp [W, IsMotzkin]

lemma W_D (h : ℕ) (p : List Step) : W (h + 1) (Step.D :: p) ↔ W h p := by
  simp [W, IsMotzkin, levelHeights]

lemma W_H (h : ℕ) (c : Fin 4) (p : List Step) : W h (Step.H c :: p) ↔ h % 2 = 0 ∧ W h p := by
  simp only [W, IsMotzkin, levelHeights, List.mem_cons, forall_eq_or_imp]
  tauto

/-- All step lists of length `n`. -/
def ws : ℕ → List (List Step)
  | 0 => [[]]
  | (n + 1) => (ws n).map (List.cons Step.U) ++ (ws n).map (List.cons Step.D) ++
      (ws n).map (List.cons (Step.H 0)) ++
      (ws n).map (List.cons (Step.H 1)) ++
      (ws n).map (List.cons (Step.H 2)) ++
      (ws n).map (List.cons (Step.H 3))

lemma mem_ws : ∀ (n : ℕ) (p : List Step), p ∈ ws n ↔ p.length = n
  | 0, p => by cases p <;> simp [ws]
  | (n + 1), [] => by simp [ws]
  | (n + 1), (x :: q) => by
    have ih := mem_ws n q
    rcases x with _ | c | _
    · simp [ws, ih]
    · fin_cases c <;> simp [ws, ih]
    · simp [ws, ih]

theorem nodup_ws : ∀ n, (ws n).Nodup
  | 0 => by simp [ws]
  | (n + 1) => by
    have h0 := nodup_ws n
    simp only [ws]
    simp [List.nodup_append, List.Nodup.map List.cons_injective h0]
    all_goals aesop

open Classical in
/-- The number of step lists of length `m` counted from height `h`. -/
noncomputable def g (m h : ℕ) : ℕ := (ws m).countP (fun p => decide (W h p))

lemma g_zero (h : ℕ) : g 0 h = if h = 0 then 1 else 0 := by
  classical
  by_cases hh : h = 0 <;> simp [g, ws, W_nil, hh]

open Classical in
lemma countP_H (m h : ℕ) (c : Fin 4) :
    (ws m).countP (fun p => decide (W h (Step.H c :: p))) = if h % 2 = 0 then g m h else 0 := by
  classical
  by_cases hp : h % 2 = 0
  · simp [g, W_H, hp]
  · simp [W_H, hp]

lemma g_succ (m h : ℕ) :
    g (m + 1) h = g m (h + 1) + (if h = 0 then 0 else g m (h - 1)) +
      4 * (if h % 2 = 0 then g m h else 0) := by
  classical
  have e := countP_H m h
  have eU : List.countP (fun p => decide (W h (Step.U :: p))) (ws m) = g m (h + 1) := by
    simp only [g, W_U]
  have e3 : List.countP (fun p => decide (W h (Step.D :: p))) (ws m) =
      (if h = 0 then 0 else g m (h - 1)) := by
    rcases h with _ | h
    · simp [W_D0]
    · simp [g, W_D]
  simp only [g, ws, List.countP_append, List.countP_map, Function.comp_def] at e eU e3 ⊢
  rw [eU, e3, e 0, e 1, e 2, e 3]
  ring

/-- The generating function of the paths counted from height `h`. -/
noncomputable def Φ (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => (g m h : ℚ)

noncomputable def c2 (h : ℕ) : ℚ⟦X⟧ := if h = 0 then 0 else 1
noncomputable def e (h : ℕ) : ℚ⟦X⟧ := if h % 2 = 0 then 4 else 0
noncomputable def δ (h : ℕ) : ℚ⟦X⟧ := if h = 0 then 1 else 0

lemma Φ_rec (h : ℕ) :
    Φ h = δ h + X * (Φ (h + 1) + c2 h * Φ (h - 1) + e h * Φ h) := by
  ext n
  rcases n with _ | m
  · by_cases hh : h = 0 <;> simp [Φ, δ, g_zero, hh]
  · rw [map_add, coeff_succ_X_mul]
    have hδ : coeff (m + 1) (δ h) = 0 := by
      unfold δ
      split_ifs <;> simp
    have t1 : ∀ f : ℚ⟦X⟧, coeff m (4 * f) = 4 * coeff m f := by
      intro f; rw [← map_ofNat C 4, coeff_C_mul]
    rw [hδ]
    simp only [Φ, coeff_mk, g_succ, map_add]
    by_cases h0 : h = 0 <;> by_cases hp : h % 2 = 0 <;> simp [c2, e, h0, hp, t1]

lemma uniq (D : ℕ → ℚ⟦X⟧)
    (hD : ∀ h, D h = X * (D (h + 1) + c2 h * D (h - 1) + e h * D h)) :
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
        (Dvd.dvd.mul_left (ih h) _)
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

lemma S_unique (T : ℚ⟦X⟧) (hT : T ^ 2 = R) (h0 : constantCoeff T = 1) : T = S := by
  have h : (T - S) * (T + S) = 0 := by linear_combination hT - S_sq
  rcases mul_eq_zero.1 h with h' | h'
  · exact sub_eq_zero.1 h'
  · exfalso
    have := congrArg constantCoeff h'
    rw [map_add, h0, S_const, map_zero] at this
    norm_num at this

/-- The former edition's defining recursion. -/
def b : ℕ → ℕ
  | 0 => 1
  | 1 => 4
  | (n + 2) => 4 ^ (n + 2) + ∑ k : Fin (n + 1), b k * b (n - k)

/-- The series of the recursion. -/
noncomputable def A : ℚ⟦X⟧ := PowerSeries.mk fun n => (b n : ℚ)

/-- The geometric series 1/(1 - 4x). -/
noncomputable def C3 : ℚ⟦X⟧ := PowerSeries.mk fun n => (4 : ℚ) ^ n

lemma hC : C3 * (1 - 4 * X) = 1 := by
  have e : C3 * (1 - 4 * X) = C3 - C (4 : ℚ) * (C3 * X) := by
    rw [← map_ofNat C 4]; ring
  rw [e]
  ext n
  rcases n with _ | n
  · simp [C3]
  · rw [map_sub, coeff_C_mul, coeff_succ_mul_X]
    simp [C3, pow_succ]
    ring

lemma hA : A = C3 + X ^ 2 * A ^ 2 := by
  ext n
  match n with
  | 0 => simp [A, C3, b]
  | 1 => simp [A, C3, b, coeff_X_pow_mul']
  | n + 2 =>
    rw [map_add, coeff_X_pow_mul, sq, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i A * coeff j A)]
    simp only [A, C3, coeff_mk, b]
    rw [Fin.sum_univ_eq_sum_range (fun k => b k * b (n - k))]
    push_cast
    ring

lemma h1' : A * (1 - 4 * X) = 1 + X ^ 2 * A ^ 2 * (1 - 4 * X) := by
  linear_combination (1 - 4 * X) * hA + hC

/-- The series of paths from an odd height down to the next lower level, over x. -/
noncomputable def B : ℚ⟦X⟧ := (1 - X ^ 2 * A)⁻¹

lemma hB : B * (1 - X ^ 2 * A) = 1 :=
  PowerSeries.inv_mul_cancel _ (by simp)

lemma hA1 : A * (1 - 4 * X - X ^ 2 * B) = 1 := by
  linear_combination B * h1' + (1 - A * (1 - 4 * X)) * hB

/-- The candidate solution. -/
noncomputable def Ψ (h : ℕ) : ℚ⟦X⟧ :=
  if h % 2 = 0 then (X ^ 2 * A * B) ^ (h / 2) * A else X * B * (X ^ 2 * A * B) ^ (h / 2) * A

lemma Ψ_even (j : ℕ) : Ψ (2 * j) = (X ^ 2 * A * B) ^ j * A := by
  unfold Ψ; rw [if_pos (by omega), show 2 * j / 2 = j by omega]

lemma Ψ_odd (j : ℕ) : Ψ (2 * j + 1) = X * B * (X ^ 2 * A * B) ^ j * A := by
  unfold Ψ; rw [if_neg (by omega), show (2 * j + 1) / 2 = j by omega]

lemma Ψ_rec (h : ℕ) :
    Ψ h = δ h + X * (Ψ (h + 1) + c2 h * Ψ (h - 1) + e h * Ψ h) := by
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
  have e : {p : List Step // p.length = n ∧ IsMotzkin 0 p ∧ ∀ x ∈ levelHeights 0 p, x % 2 = 0} ≃
      {p // p ∈ L.toFinset} :=
    Equiv.subtypeEquivRight (fun p => by
      simp only [L, List.mem_toFinset, List.mem_filter, mem_ws, decide_eq_true_eq]
      rfl)
  rw [a, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    List.toFinset_card_of_nodup ((nodup_ws _).filter _), g, List.countP_eq_length_filter]

lemma a_eq_b (n : ℕ) : a n = b n := by
  have h := congrArg (coeff n) (Φ_eq_Ψ 0)
  have h0 := Ψ_even 0
  simp only [Nat.mul_zero, pow_zero, one_mul] at h0
  rw [h0] at h
  simp only [Φ, A, coeff_mk] at h
  rw [a_eq_g]
  exact_mod_cast h

lemma mk_a : PowerSeries.mk (fun n => (a n : ℚ)) = A := by
  ext n
  simp [A, a_eq_b]

lemma a_rec : a 0 = 1 ∧ a 1 = 4 ∧ ∀ n : ℕ, a (n + 2) = 4 ^ (n + 2) + ∑ k : Fin (n + 1), a k * a (n - k) := by
  simp only [a_eq_b]
  exact ⟨by rw [b], by rw [b], fun n => by rw [b]⟩

lemma gf : 2 * X ^ 2 * (1 - 4 * X) * PowerSeries.mk (fun n => (a n : ℚ)) = 1 - 4 * X - S := by
  rw [mk_a]
  have hu := S_unique (1 - 4 * X - 2 * X ^ 2 * (1 - 4 * X) * A)
    (by unfold R; linear_combination (-4 * X ^ 2 * (1 - 4 * X)) * h1') (by simp)
  linear_combination -hu

end OMA.P_oeis_a257388_c2

open OMA.P_oeis_a257388_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a257388_c2.main := by
  obtain ⟨r0, r1, r2⟩ := a_rec
  refine ⟨a_rec, gf, ?_⟩
  exact Former.main' (fun n => (OMA.S_oeis_a257388_c2.a n : ℤ)) (by simp [r0]) (by simp [r1])
    (fun n => by simp only [r2]; push_cast; rfl)
