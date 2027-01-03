import OMAStatements.S_oeis_a191307_c2
import Mathlib

namespace OMA.P_oeis_a191307_c2

open OMA.S_oeis_a191307_c2 PowerSeries Classical

instance : Fintype Step := ⟨{.U, .H, .D}, fun x => by cases x <;> simp⟩

/-- The sum of `f` over all step lists of length `n`. -/
def W (f : List Step → ℚ) (n : ℕ) : ℚ := ∑ g : Fin n → Step, f (List.ofFn g)

lemma W_succ (f : List Step → ℚ) (n : ℕ) : W f (n + 1) =
    W (fun p => f (.U :: p)) n + W (fun p => f (.H :: p)) n + W (fun p => f (.D :: p)) n := by
  rw [W, ← (Fin.consEquiv fun _ => Step).sum_comp, Fintype.sum_prod_type]
  simp [W, show (Finset.univ : Finset Step) = {.U, .H, .D} from rfl, Fin.consEquiv, add_assoc]

lemma W_zero (n : ℕ) : W (fun _ => 0) n = 0 := by simp [W]

lemma S_sq : S ^ 2 = 1 - 4 * X ^ 2 := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  rw [S, ← coe_substAlgHom u, ← map_pow, sq, ← binomialSeries_add,
    show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
    binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X]
  exact add_sub_cancel 1 R

/-- (1 - S)/(2x), the g.f. of the first passages from height 1 to height 0. -/
noncomputable def mu : ℚ⟦X⟧ := mk fun n => -coeff (n + 1) S / 2

lemma S_eq : S = 1 - 2 * (X * mu) := by
  ext (_ | n)
  · rw [S, coeff_subst' (.of_constantCoeff_zero' (by simp [R])),
      finsum_eq_single _ 0 fun d hd => by simp [R, hd]]
    simp
  · simp [mu, two_mul]

lemma mu_quad : X * mu ^ 2 - mu + X = 0 := by
  have h := S_sq
  rw [S_eq] at h
  refine (mul_eq_zero.1 (show 4 * X * (X * mu ^ 2 - mu + X) = 0 by
    linear_combination h)).resolve_left (ne_of_apply_ne (coeff 1) (by simp [← map_ofNat C]))

lemma mu0 : constantCoeff mu = 0 := by
  simpa using congrArg constantCoeff mu_quad

/-- The g.f. of the dispersed paths. -/
noncomputable def K : ℚ⟦X⟧ := (1 - X - X * mu)⁻¹

lemma hK : (1 - X - X * mu) * K = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp)

/-- Dispersed paths from height `h`. -/
lemma cD (m : ℕ) : ∀ h (c : ℚ), W (fun p => if IsDispersed h p then c else 0) m =
    c * coeff m (K * mu ^ h) := by
  induction m with
  | zero => rintro (_ | h) c <;> simp [W, IsDispersed, K, mu0]
  | succ m ih =>
    rintro (_ | h) c
    · rw [show K * mu ^ 0 = 1 + X * (K * mu ^ 1 + K * mu ^ 0) by linear_combination hK, map_add,
        coeff_one, if_neg m.succ_ne_zero, zero_add, coeff_succ_X_mul, map_add, mul_add, ← ih, ← ih,
        W_succ]
      simp [IsDispersed, W_zero]
      rfl
    · rw [show K * mu ^ (h + 1) = X * (K * mu ^ (h + 2) + K * mu ^ h) by
        linear_combination -(K * mu ^ h) * mu_quad, coeff_succ_X_mul, map_add, mul_add, ← ih, ← ih,
        W_succ]
      simp [IsDispersed, W_zero]
      rfl

/-- The first-peak totals over the dispersed paths from height `h` that start with an up step. -/
lemma tU (m : ℕ) : ∀ h : ℕ,
    W (fun p => if IsDispersed h (.U :: p) then (firstPeak h (.U :: p) : ℚ) else 0) m =
      coeff m (K * mu ^ (h + 1) * ((h : ℚ⟦X⟧) + 1 + mu ^ 2)) := by
  induction m with
  | zero => intro h; simp [W, IsDispersed, mu0]
  | succ m ih =>
    intro h
    rw [show K * mu ^ (h + 1) * ((h : ℚ⟦X⟧) + 1 + mu ^ 2) =
        X * (K * mu ^ (h + 2) * (((h + 1 : ℕ) : ℚ⟦X⟧) + 1 + mu ^ 2) + C (h + 1 : ℚ) * (K * mu ^ h)) by
      rw [map_add, map_natCast, map_one]; push_cast
      linear_combination -(K * mu ^ h * ((h : ℚ⟦X⟧) + 1 + mu ^ 2)) * mu_quad,
      coeff_succ_X_mul, map_add, ← ih, coeff_C_mul, ← cD, W_succ]
    simp [IsDispersed, firstPeak, W_zero]
    rfl

/-- The first-peak totals over all dispersed paths. -/
lemma t0 (m : ℕ) : W (fun p => if IsDispersed 0 p then (firstPeak 0 p : ℚ) else 0) m =
    coeff m (X * (K * (mu + mu ^ 3) * mk 1)) := by
  induction m with
  | zero => simp [W, firstPeak]
  | succ m ih =>
    rw [coeff_succ_X_mul, show K * (mu + mu ^ 3) * mk 1 =
        K * mu ^ (0 + 1) * (((0 : ℕ) : ℚ⟦X⟧) + 1 + mu ^ 2) + X * (K * (mu + mu ^ 3) * mk 1) by
      push_cast
      linear_combination K * (mu + mu ^ 3) * mk_one_mul_one_sub_eq_one ℚ,
      map_add, ← tU, ← ih, W_succ]
    simp [IsDispersed, firstPeak, W_zero]
    rfl

lemma G_eq : G = X ^ 3 * (X * (K * (mu + mu ^ 3) * mk 1)) := by
  rw [G, eq_comm, PowerSeries.eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C]), S_eq]
  linear_combination 2 * X ^ 4 * K * (mu + mu ^ 3) * (1 - 2 * X) * mk_one_mul_one_sub_eq_one ℚ
    + 2 * X ^ 4 * (mu + mu ^ 3) * (1 - mu) * hK
    - 2 * X * (X ^ 3 * (mu + mu ^ 3) * K + X ^ 2 * mu ^ 2 + (X - X ^ 2) * mu + 1 - X) * mu_quad

lemma a_eq_coeff (n : ℕ) : (a n : ℚ) = coeff (n + 3) G := by
  have h : {p : List Step | p.length = n ∧ IsDispersed 0 p} =
      List.ofFn '' {g : Fin n → Step | IsDispersed 0 (List.ofFn g)} := by
    ext p
    refine ⟨fun ⟨h, hp⟩ => ?_, fun ⟨g, hg, h⟩ => h ▸ ⟨List.length_ofFn, hg⟩⟩
    subst h
    exact ⟨p.get, by simpa, List.ofFn_get p⟩
  rw [G_eq, coeff_X_pow_mul, ← t0, a, h, finsum_mem_image List.ofFn_injective.injOn,
    finsum_mem_eq_toFinset_sum, Set.toFinset_ofPred, Finset.sum_filter, W]
  push_cast
  rfl

noncomputable abbrev D := d⁄dX ℚ

lemma ode (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

end OMA.P_oeis_a191307_c2

-- Mathar's recurrence is derived as in the former edition (oeis-a191307 on upstream main).
open OMA.S_oeis_a191307_c2 OMA.P_oeis_a191307_c2 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a191307_c2.main := by
  refine ⟨a_eq_coeff, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  simp only [a_eq_coeff, G]
  generalize e : (_ * _⁻¹ : ℚ⟦X⟧) = A
  -- The coefficient of this differential equation gives the recurrence.
  have q :
      -C 4 * D (D A) * X + C 4 * D (D A) * X ^ 2 + C 16 * D (D A) * X ^ 3
        - C 16 * D (D A) * X ^ 4 + C 16 * D A - C 40 * D A * X ^ 2 - C 32 * A + C 40 * A * X =
      0 := by
    refine mul_left_cancel₀ (a := (-1 + 5 * X - 7 * X ^ 2 + 4 * X ^ 4 : ℚ⟦X⟧))
      (ne_of_apply_ne constantCoeff (by simp [map_ofNat])) ?_
    have h := ode S (1 - X - X ^ 2)
      (A * (2 - 6 * X + 4 * X ^ 2) - (-1 + X + 3 * X ^ 2 - 2 * X ^ 3))
      (by rw [← e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    -- Differentiate the identity before expanding its polynomial coefficients.
    have h2 := congrArg D h
    -- Differentiate numerals as constant series before normalizing the coefficients.
    simp [S_sq, ← map_ofNat C] at h h2
    simp only [map_ofNat] at h h2 ⊢
    linear_combination (X - 2 * X ^ 2) * h2 + (-4 + 10 * X) * h
  have c := congrArg (coeff (k + 5)) q
  simp [coeff_mul_X_pow', coeff_derivative] at c ⊢
  linear_combination 1 / 4 * c
