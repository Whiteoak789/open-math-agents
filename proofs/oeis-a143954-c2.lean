import OMAStatements.S_oeis_a143954_c2
import Mathlib

namespace OMA.P_oeis_a143954_c2

open OMA.S_oeis_a143954_c2 PowerSeries

lemma len_ge : ∀ (p : List Step) (h : ℕ), IsDyck h p → h ≤ p.length
  | [], h, hp => by simp only [IsDyck] at hp; simp [hp]
  | Step.U :: q, h, hp => by
    have := len_ge q (h + 1) hp
    simp only [List.length_cons]; omega
  | Step.D :: q, 0, _ => by simp
  | Step.D :: q, h + 1, hp => by
    have := len_ge q h hp
    simp only [List.length_cons]; omega

/-- All step lists of length `n`. -/
def ws : ℕ → List (List Step)
  | 0 => [[]]
  | (n + 1) => (ws n).map (List.cons Step.U) ++ (ws n).map (List.cons Step.D)

lemma mem_ws : ∀ (n : ℕ) (p : List Step), p ∈ ws n ↔ p.length = n
  | 0, p => by cases p <;> simp [ws]
  | (n + 1), [] => by simp [ws]
  | (n + 1), (x :: q) => by
    have ih := mem_ws n q
    cases x <;> simp [ws, ih]

theorem nodup_ws : ∀ n, (ws n).Nodup
  | 0 => by simp [ws]
  | (n + 1) => by
    have h0 := nodup_ws n
    simp only [ws]
    refine List.Nodup.append (h0.map List.cons_injective) (h0.map List.cons_injective) ?_
    simp [List.disjoint_left]

open Classical in
/-- The paths of length `L` from height `h`. -/
noncomputable def g (L h : ℕ) : ℕ := (ws L).countP (fun p => decide (IsDyck h p))

lemma g_zero (h : ℕ) : g 0 h = if h = 0 then 1 else 0 := by
  classical
  by_cases h0 : h = 0 <;> simp [g, ws, IsDyck, h0]

lemma g_lt (L h : ℕ) (hl : L < h) : g L h = 0 := by
  classical
  rw [g, List.countP_eq_zero]
  intro p hp
  rw [mem_ws] at hp
  simp only [decide_eq_true_eq]
  intro hw
  have := len_ge p h hw
  omega

lemma g_succ (L h : ℕ) : g (L + 1) (h + 1) = g L (h + 2) + g L h := by
  classical
  simp [g, ws, List.countP_append, List.countP_map, Function.comp_def, IsDyck]
  all_goals (first | rfl | (congr 1 <;> (congr 1; funext p; exact decide_eq_decide.2 Iff.rfl)) | (congr 1; funext p; exact decide_eq_decide.2 Iff.rfl) | (intro _ _; exact decide_eq_false id))

lemma g_succ0 (L : ℕ) : g (L + 1) 0 = g L 1 := by
  classical
  simp only [g, ws, List.countP_append, List.countP_map, Function.comp_def]
  have h0 : List.countP (fun x => decide (IsDyck 0 (Step.D :: x))) (ws L) = 0 :=
    List.countP_eq_zero.2 (fun p _ => by simp only [decide_eq_true_eq]; simp [IsDyck])
  rw [h0, add_zero]
  rfl

/-- The generating functions by semilength. -/
noncomputable def Φ (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => (g (2 * m + h) h : ℚ)

lemma Φ_zero : Φ 0 = 1 + X * Φ 1 := by
  ext n
  rcases n with _ | m
  · simp [Φ, g_zero]
  · simp only [Φ, coeff_mk, map_add, coeff_one, coeff_succ_X_mul, if_neg (show m + 1 ≠ 0 by omega),
      zero_add]
    rw [show 2 * (m + 1) + 0 = (2 * m + 1) + 1 by ring, g_succ0]

lemma Φ_succ (h : ℕ) : Φ (h + 1) = X * Φ (h + 2) + Φ h := by
  ext n
  simp only [Φ, coeff_mk, map_add]
  rw [show 2 * n + (h + 1) = (2 * n + h) + 1 by ring, g_succ]
  rcases n with _ | k
  · have h1 := g_lt h (h + 2) (by omega)
    simp [h1]
  · simp only [coeff_succ_X_mul, coeff_mk]
    rw [show 2 * (k + 1) + h = 2 * k + (h + 2) by ring]
    push_cast; ring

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

lemma X_Cat : X * Cat = PowerSeries.C (1 / 2 : ℚ) * (1 - S) := by
  ext n
  rcases n with _ | n
  · simp [S_const]
  · rw [coeff_succ_X_mul]
    simp [Cat]

lemma S_eq : S = 1 - 2 * X * Cat := by
  rw [mul_assoc, X_Cat, ← mul_assoc, ← map_ofNat PowerSeries.C 2, ← map_mul]
  norm_num

lemma hq : X * Cat ^ 2 - Cat + 1 = 0 := by
  have h := S_sq
  rw [S_eq, R] at h
  have h4 : X * (4 * (X * Cat ^ 2 - Cat + 1)) = 0 := by
    linear_combination h
  rcases mul_eq_zero.1 h4 with h' | h'
  · exact absurd h' X_ne_zero
  · rcases mul_eq_zero.1 h' with h'' | h''
    · exact absurd h'' (by
        intro e
        have := congrArg constantCoeff e
        rw [← map_ofNat PowerSeries.C 4, constantCoeff_C, map_zero] at this
        norm_num at this)
    · exact h''

lemma Φ_eq : ∀ h, Φ h = Cat ^ (h + 1) := by
  have hd : ∀ n : ℕ, ∀ h, X ^ n ∣ Φ h - Cat ^ (h + 1) := by
    intro n
    induction n with
    | zero => exact fun h => by simp
    | succ n ih =>
      have xs : ∀ Y : ℚ⟦X⟧, X ^ n ∣ Y → X ^ (n + 1) ∣ X * Y := fun Y hY => by
        rw [pow_succ, mul_comm (X ^ n) X]; exact mul_dvd_mul_left _ hY
      intro h
      induction h with
      | zero =>
        have e : Φ 0 - Cat ^ (0 + 1) = X * (Φ 1 - Cat ^ (1 + 1)) := by
          rw [Φ_zero]; linear_combination hq
        rw [e]; exact xs _ (ih 1)
      | succ h ih2 =>
        have e : Φ (h + 1) - Cat ^ (h + 1 + 1) = X * (Φ (h + 2) - Cat ^ (h + 2 + 1))
            + (Φ h - Cat ^ (h + 1)) := by
          rw [Φ_succ]; linear_combination (Cat ^ (h + 1)) * hq
        rw [e]; exact dvd_add (xs _ (ih (h + 2))) ih2
  intro h
  have z : ∀ E : ℚ⟦X⟧, (∀ n : ℕ, X ^ n ∣ E) → E = 0 := fun E hE => by
    ext n
    have := (X_pow_dvd_iff.1 (hE (n + 1))) n (by omega)
    simpa using this
  exact sub_eq_zero.1 (z _ (fun n => hd n h))


lemma peaks_len : ∀ k : ℕ, (peaks k).length = 2 * k
  | 0 => by simp [peaks]
  | k + 1 => by
    simp only [peaks, List.length_cons, peaks_len k]
    ring

lemma peaks_D : ∀ (k h : ℕ) (B : List Step), IsDyck (h + 1) (peaks k ++ Step.D :: B) ↔ IsDyck h B
  | 0, h, B => by simp [peaks, IsDyck]
  | k + 1, h, B => by
    simp only [peaks, List.cons_append, IsDyck]
    exact peaks_D k h B

lemma peaks_app : ∀ i j : ℕ, peaks i ++ Step.U :: Step.D :: peaks j = peaks (i + 1 + j)
  | 0, j => by
    rw [show 0 + 1 + j = j + 1 by omega]
    simp [peaks]
  | i + 1, j => by
    rw [show i + 1 + 1 + j = (i + 1 + j) + 1 by omega]
    simp only [peaks, List.cons_append, peaks_app i j]

lemma mid_iff (i j h : ℕ) (B : List Step) :
    IsDyck h (Step.U :: (peaks i ++ Step.U :: Step.D :: peaks j ++ Step.D :: B)) ↔ IsDyck h B := by
  rw [peaks_app]
  simp only [IsDyck]
  exact peaks_D _ _ _

lemma pre_iff : ∀ (A : List Step) (h : ℕ) (M B : List Step), (∀ h', IsDyck h' M ↔ IsDyck h' B) →
    (IsDyck h (A ++ M) ↔ IsDyck h (A ++ B))
  | [], h, M, B, hM => by simpa using hM h
  | Step.U :: A, h, M, B, hM => by
    simp only [List.cons_append, IsDyck]
    exact pre_iff A (h + 1) M B hM
  | Step.D :: A, 0, M, B, hM => by simp [IsDyck]
  | Step.D :: A, h + 1, M, B, hM => by
    simp only [List.cons_append, IsDyck]
    exact pre_iff A h M B hM

lemma marked_iff (A B : List Step) (i j : ℕ) : IsDyck 0 (marked A B i j) ↔ IsDyck 0 (A ++ B) :=
  pre_iff A 0 _ B (fun h' => mid_iff i j h' B)

lemma marked_len (A B : List Step) (i j : ℕ) :
    (marked A B i j).length = A.length + B.length + 2 * i + 2 * j + 4 := by
  simp only [marked, List.length_append, List.length_cons, peaks_len]
  ring

open Classical in
/-- The Dyck paths of semilength m. -/
noncomputable def Dy (m : ℕ) : Finset (List Step) := (ws (2 * m)).toFinset.filter (fun p => IsDyck 0 p)

lemma card_Dy (m : ℕ) : (Dy m).card = g (2 * m) 0 := by
  classical
  rw [Dy, g, List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((nodup_ws _).filter _),
    List.toFinset_filter]
  simp only [decide_eq_true_eq]

/-- The pairs (A, B) whose concatenation is a Dyck path of semilength m. -/
noncomputable def PS (m : ℕ) : Finset (List Step × List Step) :=
  (Dy m).biUnion (fun p => (Finset.range (2 * m + 1)).image (fun k => (p.take k, p.drop k)))

lemma mem_PS (m : ℕ) (A B : List Step) :
    (A, B) ∈ PS m ↔ (A ++ B).length = 2 * m ∧ IsDyck 0 (A ++ B) := by
  classical
  simp only [PS, Dy, Finset.mem_biUnion, Finset.mem_filter, List.mem_toFinset, mem_ws,
    Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨p, ⟨hl, hd⟩, k, _, rfl, rfl⟩
    simp only [List.take_append_drop]
    exact ⟨hl, hd⟩
  · rintro ⟨hl, hd⟩
    refine ⟨A ++ B, ⟨hl, hd⟩, A.length, ?_, by simp, by simp⟩
    simp only [List.length_append] at hl
    omega

lemma card_PS (m : ℕ) : (PS m).card = (2 * m + 1) * g (2 * m) 0 := by
  classical
  rw [PS, Finset.card_biUnion]
  · rw [Finset.sum_congr rfl (g := fun _ => 2 * m + 1), Finset.sum_const, smul_eq_mul, card_Dy,
      mul_comm]
    intro p hp
    have hl : p.length = 2 * m := by
      simp only [Dy, Finset.mem_filter, List.mem_toFinset, mem_ws] at hp
      exact hp.1
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro k hk k' hk' e
    have e1 := congrArg (fun q : List Step × List Step => q.1.length) e
    simp only [List.length_take] at e1
    simp only [Finset.coe_range, Set.mem_Iio] at hk hk'
    omega
  · intro p _ p' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro ab h1 h2
    simp only [Finset.mem_image] at h1 h2
    obtain ⟨k, _, rfl⟩ := h1
    obtain ⟨k', _, e⟩ := h2
    apply hne
    have e1 := congrArg (fun q : List Step × List Step => q.1 ++ q.2) e
    simp only [List.take_append_drop] at e1
    exact e1.symm

/-- The marked paths of semilength N + 2, as a finite set. -/
noncomputable def TT (N : ℕ) : Finset ((List Step × List Step) × (ℕ × ℕ)) :=
  (Finset.HasAntidiagonal.antidiagonal N).biUnion (fun um => (Finset.HasAntidiagonal.antidiagonal um.1).biUnion
    (fun ij => (PS um.2).image (fun ab => (ab, ij))))

lemma mem_TT (N : ℕ) (q : (List Step × List Step) × (ℕ × ℕ)) : q ∈ TT N ↔
    (marked q.1.1 q.1.2 q.2.1 q.2.2).length = 2 * (N + 2) ∧
      IsDyck 0 (marked q.1.1 q.1.2 q.2.1 q.2.2) := by
  obtain ⟨⟨A, B⟩, ⟨i, j⟩⟩ := q
  simp only [TT, Finset.mem_biUnion, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_image, marked_iff,
    marked_len]
  constructor
  · rintro ⟨⟨u, m⟩, hum, ⟨i', j'⟩, hij, ⟨A', B'⟩, hab, e⟩
    have hum' := hum
    have hij' := hij
    simp only [Prod.mk.injEq] at e
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := e
    rw [mem_PS] at hab
    simp only [List.length_append] at hab
    simp only at hum' hij'
    exact ⟨by omega, hab.2⟩
  · rintro ⟨hl, hd⟩
    refine ⟨⟨i + j, N - i - j⟩, (by simp only; omega), ⟨i, j⟩, rfl, ⟨A, B⟩, ?_, rfl⟩
    rw [mem_PS]
    simp only [List.length_append]
    exact ⟨by omega, hd⟩

lemma card_TT (N : ℕ) : (TT N).card = ∑ um ∈ Finset.HasAntidiagonal.antidiagonal N,
    ∑ _ij ∈ Finset.HasAntidiagonal.antidiagonal um.1, (2 * um.2 + 1) * g (2 * um.2) 0 := by
  classical
  rw [TT, Finset.card_biUnion]
  · refine Finset.sum_congr rfl (fun um _ => ?_)
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl (fun ij _ => ?_)
      rw [Finset.card_image_of_injective _ (fun x y e => (Prod.mk.injEq _ _ _ _ ▸ e).1), card_PS]
    · intro ij _ ij' _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro q h1 h2
      simp only [Finset.mem_image] at h1 h2
      obtain ⟨_, _, rfl⟩ := h1
      obtain ⟨_, _, e⟩ := h2
      exact hne (congrArg Prod.snd e).symm
  · intro um hum um' hum' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro q h1 h2
    simp only [Finset.mem_biUnion, Finset.mem_image] at h1 h2
    have hu := Finset.HasAntidiagonal.mem_antidiagonal.1 (Finset.mem_coe.1 hum)
    have hu' := Finset.HasAntidiagonal.mem_antidiagonal.1 (Finset.mem_coe.1 hum')
    obtain ⟨ij, hij, _, _, rfl⟩ := h1
    obtain ⟨ij', hij', _, _, e⟩ := h2
    have e2 := congrArg Prod.snd e
    simp only at e2
    subst e2
    have h3 := Finset.HasAntidiagonal.mem_antidiagonal.1 hij
    have h4 := Finset.HasAntidiagonal.mem_antidiagonal.1 hij'
    apply hne
    ext <;> omega

lemma a_small (n : ℕ) (hn : n < 2) : a n = 0 := by
  rw [a, Nat.card_eq_zero]
  left
  constructor
  rintro ⟨q, hl, _⟩
  rw [marked_len] at hl
  omega

lemma a_eq (N : ℕ) : a (N + 2) = (TT N).card := by
  rw [a, Nat.card_congr (Equiv.subtypeEquivRight (fun q => (mem_TT N q).symm)),
    Nat.card_eq_fintype_card, Fintype.card_coe]

/-- The series of (2m + 1) times the Catalan numbers. -/
noncomputable def D : ℚ⟦X⟧ := 2 * X * d⁄dX ℚ Cat + Cat

lemma coeff_D (m : ℕ) : coeff m D = (2 * m + 1) * coeff m Cat := by
  have t : ∀ i : ℕ, coeff i (X * d⁄dX ℚ Cat) = i * coeff i Cat := by
    intro i
    cases i <;> simp [coeff_derivative, mul_comm]
  rw [D, map_add, mul_assoc, ← map_ofNat C 2, coeff_C_mul, t]
  ring

lemma hD : S * D = Cat := by
  have h1 := congrArg (d⁄dX ℚ) hq
  simp only [map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
    smul_eq_mul, map_zero, Derivation.map_one_eq_zero, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub,
    pow_one] at h1
  rw [S_eq, D]
  linear_combination (-2 * X) * h1

noncomputable def E : ℚ⟦X⟧ := (1 - X)⁻¹

lemma hE : (1 - X) * E = 1 := PowerSeries.mul_inv_cancel _ (by simp)

lemma coeff_E (n : ℕ) : coeff n E = 1 := by
  have h : E = PowerSeries.mk 1 := by
    have h2 : PowerSeries.mk 1 * (1 - X) = (1 : ℚ⟦X⟧) := PowerSeries.mk_one_mul_one_sub_eq_one ℚ
    have h3 := hE
    linear_combination (PowerSeries.mk 1) * h3 - E * h2
  rw [h, coeff_mk]
  rfl

lemma G_eq : G = X ^ 2 * (E * E * D) := by
  have hSV : S * S⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by rw [S_const]; norm_num)
  have hW : (1 - X) ^ 2 * ((1 - X) ^ 2 : ℚ⟦X⟧)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp)
  have h1 := hD
  have h2 := hE
  rw [G]
  linear_combination (-X ^ 2 * ((1 - X) ^ 2 : ℚ⟦X⟧)⁻¹ * S⁻¹) * h1
    + (X ^ 2 * D * ((1 - X) ^ 2 : ℚ⟦X⟧)⁻¹) * hSV
    + (-X ^ 2 * D * ((1 - X) ^ 2 : ℚ⟦X⟧)⁻¹ * (1 + (1 - X) * E)) * h2
    + (X ^ 2 * D * E ^ 2) * hW

lemma coeff_cat (m : ℕ) : coeff m Cat = (g (2 * m) 0 : ℚ) := by
  have h := Φ_eq 0
  rw [zero_add, pow_one] at h
  rw [← h, Φ, coeff_mk, add_zero]

lemma a_eq_coeff (n : ℕ) : (a n : ℚ) = coeff n G := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · rw [a_small n hn, G_eq, coeff_X_pow_mul', if_neg (by omega)]
    simp
  · obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [a_eq, card_TT, G_eq, coeff_X_pow_mul, coeff_mul]
    push_cast
    refine Finset.sum_congr rfl (fun um _ => ?_)
    rw [coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun ij _ => ?_)
    rw [coeff_E, coeff_E, coeff_D, coeff_cat]
    ring

/-- The former edition's numbers. -/
noncomputable def pa (n : ℕ) : ℚ :=
  coeff n
    ((-X + 4 * X ^ 2 + (X) * S)
      * (2 - 12 * X + 18 * X ^ 2 - 8 * X ^ 3 : PowerSeries ℚ)⁻¹)

lemma pa_eq (n : ℕ) : pa n = coeff n G := by
  have hQ : constantCoeff (2 - 12 * X + 18 * X ^ 2 - 8 * X ^ 3 : PowerSeries ℚ) ≠ 0 := by
    simp [← map_ofNat C]
  have hSV : S * S⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by rw [S_const]; norm_num)
  have hW : (1 - X) ^ 2 * ((1 - X) ^ 2 : ℚ⟦X⟧)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp)
  have k : G = (-X + 4 * X ^ 2 + (X) * S) * (2 - 12 * X + 18 * X ^ 2 - 8 * X ^ 3 : PowerSeries ℚ)⁻¹ := by
    rw [PowerSeries.eq_mul_inv_iff_mul_eq hQ, G]
    have h1 := S_sq
    have h2 := S_eq
    rw [R] at h1
    linear_combination (2 * X ^ 2 * Cat * S⁻¹ * (1 - 4 * X)) * hW
      + (-2 * X ^ 2 * Cat * S⁻¹ - X) * h1 + (2 * X ^ 2 * Cat * S) * hSV + (X * S) * h2
  rw [pa, k]

theorem pa_rec : ∀ n : ℕ, 3 ≤ n →
    (-(n : ℚ) + 1) * pa n + (6 * (n : ℚ) - 8) * pa (n - 1) + (-9 * (n : ℚ) + 13) * pa (n - 2)
      + (4 * (n : ℚ) - 6) * pa (n - 3) = 0 := by
  intro n hn
  obtain ⟨m, rfl⟩ := le_iff_exists_add'.1 hn
  -- Apply the binomial identity before expanding the radicand.
  have hS : S ^ 2 = R := by
    rw [sq, S, ← coe_substAlgHom (.of_constantCoeff_zero' (by simp [R])),
      ← map_mul, ← binomialSeries_add, show (1 / 2 + 1 / 2 : ℚ) = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X]
    ring
  unfold pa
  generalize hd : (_ * _⁻¹ : ℚ⟦X⟧) = G0
  have hG := (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])).1 hd.symm
  have h1 := congrArg (d⁄dX ℚ) hS
  have h2 := congrArg (d⁄dX ℚ) hG
  simp [R, ← map_ofNat C] at h1 h2 hS
  simp only [map_ofNat] at h1 h2 hS
  -- The polynomial differential equation encodes the recurrence.
  have key :
      (-1+6 * X-9 * X ^ 2+4 * X ^ 3) * (X * d⁄dX ℚ G0) + (1-2 * X-5 * X ^ 2+6 * X ^ 3) * G0 =
      -X ^ 2 := by
    apply mul_left_cancel₀ (a := 4 - 16 * X) (ne_of_apply_ne constantCoeff (by simp [map_ofNat]))
    linear_combination (2-12*X)*hG-(2*X-8*X^2)*h2-X^2*(S*h1-2*d⁄dX ℚ S*hS)
  have t (i : ℕ) : coeff i (X * d⁄dX ℚ G0) = i * coeff i G0 := by
    cases i <;> simp [coeff_derivative, mul_comm]
  have h := congrArg (coeff (m+3)) key
  simp [← map_ofNat C, add_mul, sub_mul, mul_assoc, coeff_C_mul, t, coeff_X_pow_mul'] at h ⊢
  linear_combination h

theorem core_result :
    (∀ n : ℕ, (a n : ℚ) = coeff n G) ∧
    (∀ n : ℕ, 3 ≤ n →
      (-(n : ℚ) + 1) * (a n : ℚ) + (6 * (n : ℚ) - 8) * (a (n - 1) : ℚ)
        + (-9 * (n : ℚ) + 13) * (a (n - 2) : ℚ) + (4 * (n : ℚ) - 6) * (a (n - 3) : ℚ) = 0) := by
  refine ⟨a_eq_coeff, fun n hn => ?_⟩
  simp only [a_eq_coeff, ← pa_eq]
  exact pa_rec n hn

end OMA.P_oeis_a143954_c2

open OMA.S_oeis_a143954_c2 OMA.P_oeis_a143954_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a143954_c2.main := core_result
