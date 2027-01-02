import OMAStatements.S_oeis_a187430_c3

/-!
Elementary formal power series proof for OEIS A187430 (`oeis-a187430-c3`).
Everything takes place directly in `ℚ⟦X⟧` without algebraic extensions or complex analysis.
-/

namespace OMA.PresolveA187430c3

open PowerSeries
open scoped BigOperators

private noncomputable def C : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => (catalan n : ℚ)

private lemma C_eq : C = 1 + X * C ^ 2 := by
  ext n
  cases n with
  | zero =>
    simp [C]
  | succ n =>
    rw [map_add, coeff_one, if_neg (Nat.succ_ne_zero n), zero_add,
      coeff_succ_X_mul, sq, coeff_mul]
    simp only [C, coeff_mk]
    exact_mod_cast catalan_succ' n

private lemma C_rel : X * C ^ 2 - C + 1 = 0 := by
  linear_combination -C_eq

private lemma constantCoeff_C : constantCoeff C = 1 := by
  simp [C]

private noncomputable def y : ℚ⟦X⟧ :=
  X * ((1 - X : ℚ⟦X⟧)⁻¹) ^ 2

private noncomputable def t : ℚ⟦X⟧ :=
  -y

private lemma constantCoeff_one_sub_X : constantCoeff (1 - X : ℚ⟦X⟧) = 1 := by
  simp

private lemma one_sub_X_mul_inv : (1 - X : ℚ⟦X⟧) * (1 - X : ℚ⟦X⟧)⁻¹ = 1 := by
  apply PowerSeries.mul_inv_cancel
  simp

private lemma one_sub_X_sq_mul_inv_sq :
    (1 - X : ℚ⟦X⟧) ^ 2 * ((1 - X : ℚ⟦X⟧)⁻¹) ^ 2 = 1 := by
  rw [← mul_pow, one_sub_X_mul_inv, one_pow]

private lemma one_sub_X_sq_mul_t : (1 - X : ℚ⟦X⟧) ^ 2 * t = -X := by
  dsimp [t, y]
  calc
    (1 - X : ℚ⟦X⟧) ^ 2 * -(X * ((1 - X : ℚ⟦X⟧)⁻¹) ^ 2)
      = -(((1 - X : ℚ⟦X⟧) ^ 2 * ((1 - X : ℚ⟦X⟧)⁻¹) ^ 2) * X) := by ring
    _ = -X := by rw [one_sub_X_sq_mul_inv_sq, one_mul]

private lemma eq_of_one_sub_X_sq_mul_eq {f g : ℚ⟦X⟧}
    (heq : (1 - X : ℚ⟦X⟧) ^ 2 * f = (1 - X : ℚ⟦X⟧) ^ 2 * g) : f = g := by
  have h1 := congr_arg (fun z => ((1 - X : ℚ⟦X⟧)⁻¹) ^ 2 * z) heq
  simpa only [← mul_assoc, mul_comm (((1 - X : ℚ⟦X⟧)⁻¹) ^ 2) ((1 - X : ℚ⟦X⟧) ^ 2),
    one_sub_X_sq_mul_inv_sq, one_mul] using h1

private lemma constantCoeff_t : constantCoeff t = 0 := by
  simp [t, y]

private lemma coeff_zero_t : coeff 0 t = 0 := by
  simpa using constantCoeff_t

private lemma hasSubst_t : PowerSeries.HasSubst t :=
  PowerSeries.HasSubst.of_constantCoeff_zero' constantCoeff_t

private noncomputable def s : ℚ⟦X⟧ := -X * C
private noncomputable def p : ℚ⟦X⟧ := X * C ^ 2

private noncomputable def h : ℕ → ℚ⟦X⟧
  | 0 => 0
  | 1 => 1
  | k + 2 => s * h (k + 1) - p * h k

private lemma constantCoeff_s : constantCoeff s = 0 := by
  simp [s]

private lemma constantCoeff_p : constantCoeff p = 0 := by
  simp [p]

private lemma constantCoeff_h_succ (k : ℕ) :
    constantCoeff (h (k + 1)) = if k = 0 then 1 else 0 := by
  cases k with
  | zero => simp [h]
  | succ k =>
    change constantCoeff (s * h (k + 1) - p * h k) = 0
    simp [constantCoeff_s, constantCoeff_p]

private lemma h_rec (k : ℕ) :
    (1 - X) ^ 2 * h (k + 2) = -X * (h k + h (k + 1) + h (k + 3) + h (k + 4)) := by
  have h2 : h (k + 2) = s * h (k + 1) - p * h k := rfl
  have h3 : h (k + 3) = (s ^ 2 - p) * h (k + 1) - s * p * h k := by
    change s * h (k + 2) - p * h (k + 1) = _
    rw [h2]; ring
  have h4 : h (k + 4) = (s ^ 3 - 2 * s * p) * h (k + 1) + (p ^ 2 - s ^ 2 * p) * h k := by
    change s * h (k + 3) - p * h (k + 2) = _
    rw [h3, h2]; ring
  have c1 : (1 - X) ^ 2 * s + X * (1 + (s ^ 2 - p) + (s ^ 3 - 2 * s * p)) = 0 := by
    dsimp [s, p]
    linear_combination (X + 2 * X ^ 2 * C - X ^ 3 * C) * C_rel
  have c0 : -((1 - X) ^ 2 * p) + X * (1 - s * p + (p ^ 2 - s ^ 2 * p)) = 0 := by
    dsimp [s, p]
    linear_combination (X + X * C + X ^ 2 * C ^ 2 - X ^ 3 * C ^ 2) * C_rel
  rw [h2, h3, h4]
  linear_combination c1 * h (k + 1) + c0 * h k

private noncomputable def G (k : ℕ) : ℚ⟦X⟧ :=
  (1 - X) ^ 2 * C ^ 2 * h (k + 1)

private lemma constantCoeff_G (k : ℕ) :
    constantCoeff (G k) = if k = 0 then 1 else 0 := by
  simp [G, constantCoeff_one_sub_X, constantCoeff_C, constantCoeff_h_succ]

private lemma G_zero : G 0 = 1 + t * (G 1 + G 2) := by
  apply eq_of_one_sub_X_sq_mul_eq
  rw [mul_add, ← mul_assoc, one_sub_X_sq_mul_t]
  dsimp [G]
  have hcore : (1 - X) ^ 2 * C ^ 2 * h 1 - 1 + X * C ^ 2 * (h 2 + h 3) = 0 := by
    have h1 : h 1 = 1 := rfl
    have h2 : h 2 = s := by change s * 1 - p * 0 = s; ring
    have h3 : h 3 = s ^ 2 - p := by change s * h 2 - p * 1 = _; rw [h2]; ring
    rw [h1, h2, h3]
    dsimp [s, p]
    linear_combination (-1 - C - X * C ^ 2 + X ^ 2 * C ^ 2) * C_rel
  linear_combination (1 - X) ^ 2 * hcore

private lemma G_one : G 1 = t * (G 0 + G 2 + G 3) := by
  apply eq_of_one_sub_X_sq_mul_eq
  rw [← mul_assoc, one_sub_X_sq_mul_t]
  dsimp [G]
  have hr := h_rec 0
  have h0 : h 0 = 0 := rfl
  rw [h0] at hr
  linear_combination (1 - X) ^ 2 * C ^ 2 * hr

private lemma G_add_two (k : ℕ) :
    G (k + 2) = t * (G k + G (k + 1) + G (k + 3) + G (k + 4)) := by
  apply eq_of_one_sub_X_sq_mul_eq
  rw [← mul_assoc, one_sub_X_sq_mul_t]
  dsimp [G]
  linear_combination (1 - X) ^ 2 * C ^ 2 * h_rec (k + 1)

private def ValidStep (a b : ℕ) : Prop :=
  b = a + 1 ∨ b = a + 2 ∨ a = b + 1 ∨ a = b + 2

private def IsWalkTo (n k : ℕ) (f : Fin (n + 1) → ℕ) : Prop :=
  f 0 = 0 ∧ f (Fin.last n) = k ∧ ∀ i : Fin n, ValidStep (f i.castSucc) (f i.succ)

private abbrev WalkSet (n k : ℕ) : Type :=
  { f : Fin (n + 1) → ℕ // IsWalkTo n k f }

private lemma walk_bound {n k : ℕ} (f : WalkSet n k) (i : Fin (n + 1)) :
    f.val i ≤ 2 * i.val := by
  rcases f with ⟨f, h0, _, hstep⟩
  change f i ≤ 2 * i.val
  obtain ⟨m, hm⟩ := i
  induction m with
  | zero =>
    change f 0 ≤ 0
    rw [h0]
  | succ m ih =>
    have hlt : m < n := Nat.lt_of_succ_lt_succ hm
    have hs := hstep ⟨m, hlt⟩
    have hm' := ih (Nat.lt_trans hlt (Nat.lt_succ_self n))
    change f ⟨m, _⟩ ≤ 2 * m at hm'
    change f ⟨m + 1, hm⟩ ≤ 2 * (m + 1)
    change ValidStep (f ⟨m, _⟩) (f ⟨m + 1, hm⟩) at hs
    dsimp [ValidStep] at hs
    omega

private instance instFiniteWalkSet (n k : ℕ) : Finite (WalkSet n k) := by
  refine Finite.of_injective
    (fun (f : WalkSet n k) (i : Fin (n + 1)) =>
      (⟨f.val i, Nat.lt_succ_of_le (le_trans (walk_bound f i) (by omega))⟩ : Fin (2 * n + 1))) ?_
  intro f g hfg
  ext i
  exact congr_arg Fin.val (congr_fun hfg i)

private def walkSetSuccEquiv (n k : ℕ) :
    WalkSet (n + 1) k ≃ Σ j : { j : ℕ // ValidStep j k }, WalkSet n j.val where
  toFun f :=
    ⟨⟨f.val (Fin.last n).castSucc, by
        have hs := f.property.2.2 (Fin.last n)
        simpa [f.property.2.1] using hs⟩,
     ⟨Fin.init f.val, by
        refine ⟨?_, rfl, ?_⟩
        · simpa [Fin.init] using f.property.1
        · intro i
          exact f.property.2.2 i.castSucc⟩⟩
  invFun x :=
    ⟨Fin.snoc (α := fun _ => ℕ) x.2.val k, by
      refine ⟨?_, by simp, ?_⟩
      · simpa [Fin.snoc_zero] using x.2.property.1
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · simp only [Fin.snoc_castSucc]
          simpa [x.2.property.2.1] using x.1.property
        · intro j
          have h1 : (Fin.snoc (α := fun _ => ℕ) x.2.val k) j.castSucc.castSucc =
              x.2.val j.castSucc := by
            simp [Fin.snoc_castSucc]
          have h2 : (Fin.snoc (α := fun _ => ℕ) x.2.val k) j.castSucc.succ =
              x.2.val j.succ := by
            rw [show j.castSucc.succ = j.succ.castSucc from Fin.ext rfl, Fin.snoc_castSucc]
          rw [h1, h2]
          exact x.2.property.2.2 j⟩
  left_inv f := by
    apply Subtype.ext
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simpa [Fin.snoc_last] using f.property.2.1.symm
    · intro j
      simp [Fin.init, Fin.snoc_castSucc]
  right_inv x := by
    rcases x with ⟨⟨j, hj⟩, ⟨g, hg⟩⟩
    have hlast : Fin.snoc (α := fun _ => ℕ) g k (Fin.last n).castSucc = j := by
      simpa [Fin.snoc_castSucc] using hg.2.1
    have hinit : Fin.init (Fin.snoc (α := fun _ => ℕ) g k) = g := by
      funext i
      simp [Fin.init, Fin.snoc_castSucc]
    refine Sigma.ext (Subtype.ext hlast) ?_
    refine (Subtype.heq_iff_coe_eq (by intro f; dsimp only; rw [hlast])).mpr ?_
    exact hinit

private def validStepZeroEquiv (α : ℕ → Type*) :
    (Σ j : { j : ℕ // ValidStep j 0 }, α j.val) ≃ α 1 ⊕ α 2 where
  toFun x :=
    match x with
    | ⟨⟨j, hj⟩, v⟩ =>
      if h1 : j = 1 then Sum.inl (h1 ▸ v)
      else Sum.inr ((by dsimp [ValidStep] at hj; omega : j = 2) ▸ v)
  invFun
    | Sum.inl v => ⟨⟨1, by dsimp [ValidStep]; omega⟩, v⟩
    | Sum.inr v => ⟨⟨2, by dsimp [ValidStep]; omega⟩, v⟩
  left_inv x := by
    rcases x with ⟨⟨j, hj⟩, v⟩
    dsimp [ValidStep] at hj
    have : j = 1 ∨ j = 2 := by omega
    rcases this with rfl | rfl <;> simp
  right_inv x := by
    cases x <;> simp

private def validStepOneEquiv (α : ℕ → Type*) :
    (Σ j : { j : ℕ // ValidStep j 1 }, α j.val) ≃ α 0 ⊕ (α 2 ⊕ α 3) where
  toFun x :=
    match x with
    | ⟨⟨j, hj⟩, v⟩ =>
      if h0 : j = 0 then Sum.inl (h0 ▸ v)
      else if h2 : j = 2 then Sum.inr (Sum.inl (h2 ▸ v))
      else Sum.inr (Sum.inr ((by dsimp [ValidStep] at hj; omega : j = 3) ▸ v))
  invFun
    | Sum.inl v => ⟨⟨0, by dsimp [ValidStep]; omega⟩, v⟩
    | Sum.inr (Sum.inl v) => ⟨⟨2, by dsimp [ValidStep]; omega⟩, v⟩
    | Sum.inr (Sum.inr v) => ⟨⟨3, by dsimp [ValidStep]; omega⟩, v⟩
  left_inv x := by
    rcases x with ⟨⟨j, hj⟩, v⟩
    dsimp [ValidStep] at hj
    have : j = 0 ∨ j = 2 ∨ j = 3 := by omega
    rcases this with rfl | rfl | rfl <;> simp
  right_inv x := by
    rcases x with v | (v | v) <;> simp

private def validStepAddTwoEquiv (k : ℕ) (α : ℕ → Type*) :
    (Σ j : { j : ℕ // ValidStep j (k + 2) }, α j.val) ≃
      (α k ⊕ α (k + 1)) ⊕ (α (k + 3) ⊕ α (k + 4)) where
  toFun x :=
    match x with
    | ⟨⟨j, hj⟩, v⟩ =>
      if h0 : j = k then Sum.inl (Sum.inl (h0 ▸ v))
      else if h1 : j = k + 1 then Sum.inl (Sum.inr (h1 ▸ v))
      else if h3 : j = k + 3 then Sum.inr (Sum.inl (h3 ▸ v))
      else Sum.inr (Sum.inr ((by dsimp [ValidStep] at hj; omega : j = k + 4) ▸ v))
  invFun
    | Sum.inl (Sum.inl v) => ⟨⟨k, by dsimp [ValidStep]; omega⟩, v⟩
    | Sum.inl (Sum.inr v) => ⟨⟨k + 1, by dsimp [ValidStep]; omega⟩, v⟩
    | Sum.inr (Sum.inl v) => ⟨⟨k + 3, by dsimp [ValidStep]; omega⟩, v⟩
    | Sum.inr (Sum.inr v) => ⟨⟨k + 4, by dsimp [ValidStep]; omega⟩, v⟩
  left_inv x := by
    rcases x with ⟨⟨j, hj⟩, v⟩
    dsimp [ValidStep] at hj
    have : j = k ∨ j = k + 1 ∨ j = k + 3 ∨ j = k + 4 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> simp
  right_inv x := by
    rcases x with (v | v) | (v | v) <;> simp

private def w : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => w n 1 + w n 2
  | n + 1, 1 => w n 0 + w n 2 + w n 3
  | n + 1, k + 2 => w n k + w n (k + 1) + w n (k + 3) + w n (k + 4)

private lemma w_eq_card (n : ℕ) : ∀ k, w n k = Nat.card (WalkSet n k) := by
  induction n with
  | zero =>
    intro k
    cases k with
    | zero =>
      have e : WalkSet 0 0 ≃ Unit :=
        { toFun := fun _ => ()
          invFun := fun _ => ⟨fun _ => 0, rfl, rfl, fun i => Fin.elim0 i⟩
          left_inv := fun f => Subtype.ext (funext fun i => by
            have hi : i = 0 := Fin.eq_zero i
            rw [hi, f.property.1])
          right_inv := fun _ => rfl }
      rw [Nat.card_congr e, Nat.card_unique]
      rfl
    | succ k =>
      have : IsEmpty (WalkSet 0 (k + 1)) :=
        ⟨fun f => by
          have h1 := f.property.1
          have h2 := f.property.2.1
          have : (Fin.last 0 : Fin 1) = 0 := rfl
          rw [this] at h2
          omega⟩
      rw [Nat.card_of_isEmpty]
      rfl
  | succ n ih =>
    intro k
    cases k with
    | zero =>
      rw [Nat.card_congr ((walkSetSuccEquiv n 0).trans (validStepZeroEquiv (WalkSet n))),
        Nat.card_sum, ← ih 1, ← ih 2]
      rfl
    | succ k =>
      cases k with
      | zero =>
        rw [Nat.card_congr ((walkSetSuccEquiv n 1).trans (validStepOneEquiv (WalkSet n))),
          Nat.card_sum, Nat.card_sum, ← ih 0, ← ih 2, ← ih 3]
        simp [w, Nat.add_assoc]
      | succ k =>
        rw [Nat.card_congr ((walkSetSuccEquiv n (k + 2)).trans (validStepAddTwoEquiv k (WalkSet n))),
          Nat.card_sum, Nat.card_sum, Nat.card_sum,
          ← ih k, ← ih (k + 1), ← ih (k + 3), ← ih (k + 4)]
        simp [w, Nat.add_assoc]

private lemma a_eq_w (n : ℕ) : OMA.S_oeis_a187430_c3.a n = w n 0 := by
  rw [w_eq_card]
  rfl

private noncomputable def F (k : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => (w n k : ℚ)

private lemma F_zero : F 0 = 1 + X * (F 1 + F 2) := by
  ext n
  cases n with
  | zero => simp [F, w]
  | succ n => simp [F, w, coeff_succ_X_mul, map_add]

private lemma F_one : F 1 = X * (F 0 + F 2 + F 3) := by
  ext n
  cases n with
  | zero => simp [F, w, coeff_zero_X_mul]
  | succ n => simp [F, w, coeff_succ_X_mul, map_add]

private lemma F_add_two (k : ℕ) :
    F (k + 2) = X * (F k + F (k + 1) + F (k + 3) + F (k + 4)) := by
  ext n
  cases n with
  | zero => simp [F, w, coeff_zero_X_mul]
  | succ n => simp [F, w, coeff_succ_X_mul, map_add]

private noncomputable def W (k : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.subst t (F k)

private lemma W_zero : W 0 = 1 + t * (W 1 + W 2) := by
  dsimp [W]
  have h1 : PowerSeries.subst t (1 : ℚ⟦X⟧) = 1 := by
    rw [← PowerSeries.coe_substAlgHom hasSubst_t]
    exact map_one (PowerSeries.substAlgHom hasSubst_t)
  rw [F_zero, PowerSeries.subst_add hasSubst_t, h1,
    PowerSeries.subst_mul hasSubst_t, PowerSeries.subst_X hasSubst_t,
    PowerSeries.subst_add hasSubst_t]

private lemma W_one : W 1 = t * (W 0 + W 2 + W 3) := by
  dsimp [W]
  rw [F_one, PowerSeries.subst_mul hasSubst_t, PowerSeries.subst_X hasSubst_t,
    PowerSeries.subst_add hasSubst_t, PowerSeries.subst_add hasSubst_t]

private lemma W_add_two (k : ℕ) :
    W (k + 2) = t * (W k + W (k + 1) + W (k + 3) + W (k + 4)) := by
  dsimp [W]
  rw [F_add_two, PowerSeries.subst_mul hasSubst_t, PowerSeries.subst_X hasSubst_t,
    PowerSeries.subst_add hasSubst_t, PowerSeries.subst_add hasSubst_t,
    PowerSeries.subst_add hasSubst_t]

private lemma constantCoeff_W (k : ℕ) :
    constantCoeff (W k) = if k = 0 then 1 else 0 := by
  cases k with
  | zero => rw [W_zero]; simp [constantCoeff_t]
  | succ k =>
    cases k with
    | zero => rw [W_one]; simp [constantCoeff_t]
    | succ k => rw [W_add_two]; simp [constantCoeff_t]

private lemma coeff_succ_t_mul (n : ℕ) (f : ℚ⟦X⟧) :
    coeff (n + 1) (t * f) =
      ∑ i ∈ Finset.range (n + 1), coeff (i + 1) t * coeff (n - i) f := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i t * coeff j f)]
  rw [Finset.sum_range_succ']
  simp [coeff_zero_t]

private lemma coeff_succ_t_mul_congr {n : ℕ} {f g : ℚ⟦X⟧}
    (h : ∀ m ≤ n, coeff m f = coeff m g) :
    coeff (n + 1) (t * f) = coeff (n + 1) (t * g) := by
  rw [coeff_succ_t_mul, coeff_succ_t_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h (n - i) (Nat.sub_le n i)]

private lemma coeff_W_eq_coeff_G (n : ℕ) : ∀ k, coeff n (W k) = coeff n (G k) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      intro k
      rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
        constantCoeff_W, constantCoeff_G]
    | succ n =>
      intro k
      cases k with
      | zero =>
        rw [W_zero, G_zero, map_add, map_add]
        congr 1
        refine coeff_succ_t_mul_congr fun m hm => ?_
        simp only [map_add]
        rw [ih m (Nat.lt_succ_of_le hm) 1, ih m (Nat.lt_succ_of_le hm) 2]
      | succ k =>
        cases k with
        | zero =>
          rw [W_one, G_one]
          refine coeff_succ_t_mul_congr fun m hm => ?_
          simp only [map_add]
          rw [ih m (Nat.lt_succ_of_le hm) 0, ih m (Nat.lt_succ_of_le hm) 2,
            ih m (Nat.lt_succ_of_le hm) 3]
        | succ k =>
          rw [W_add_two, G_add_two]
          refine coeff_succ_t_mul_congr fun m hm => ?_
          simp only [map_add]
          rw [ih m (Nat.lt_succ_of_le hm) k, ih m (Nat.lt_succ_of_le hm) (k + 1),
            ih m (Nat.lt_succ_of_le hm) (k + 3), ih m (Nat.lt_succ_of_le hm) (k + 4)]

private lemma W_zero_eq_G_zero : W 0 = G 0 :=
  PowerSeries.ext fun n => coeff_W_eq_coeff_G n 0

end OMA.PresolveA187430c3

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a187430_c3.main := by
  have ha : (PowerSeries.mk fun n => (OMA.S_oeis_a187430_c3.a n : ℚ)) = OMA.PresolveA187430c3.F 0 := by
    ext n
    simp [OMA.PresolveA187430c3.F, OMA.PresolveA187430c3.a_eq_w]
  change 1 + OMA.PresolveA187430c3.y *
      PowerSeries.subst OMA.PresolveA187430c3.t
        (PowerSeries.mk fun n => (OMA.S_oeis_a187430_c3.a n : ℚ)) =
    OMA.PresolveA187430c3.C
  rw [ha]
  change 1 + OMA.PresolveA187430c3.y * OMA.PresolveA187430c3.W 0 = OMA.PresolveA187430c3.C
  rw [OMA.PresolveA187430c3.W_zero_eq_G_zero]
  dsimp [OMA.PresolveA187430c3.y, OMA.PresolveA187430c3.G]
  have hh1 : OMA.PresolveA187430c3.h 1 = 1 := rfl
  rw [hh1, mul_one]
  have hcancel :
      (PowerSeries.X * ((1 - PowerSeries.X : ℚ⟦X⟧)⁻¹) ^ 2) *
          ((1 - PowerSeries.X : ℚ⟦X⟧) ^ 2 * OMA.PresolveA187430c3.C ^ 2) =
        PowerSeries.X * OMA.PresolveA187430c3.C ^ 2 := by
    calc
      (PowerSeries.X * ((1 - PowerSeries.X : ℚ⟦X⟧)⁻¹) ^ 2) *
          ((1 - PowerSeries.X : ℚ⟦X⟧) ^ 2 * OMA.PresolveA187430c3.C ^ 2)
        = (((1 - PowerSeries.X : ℚ⟦X⟧) ^ 2 * ((1 - PowerSeries.X : ℚ⟦X⟧)⁻¹) ^ 2) *
            (PowerSeries.X * OMA.PresolveA187430c3.C ^ 2)) := by
            ring
      _ = PowerSeries.X * OMA.PresolveA187430c3.C ^ 2 := by
            rw [OMA.PresolveA187430c3.one_sub_X_sq_mul_inv_sq, one_mul]
  rw [hcancel]
  exact OMA.PresolveA187430c3.C_eq.symm
