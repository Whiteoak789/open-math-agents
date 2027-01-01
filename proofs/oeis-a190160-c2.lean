import OMAStatements.S_oeis_a190160_c2
import Mathlib

namespace OMA.P_oeis_a190160_c2

open OMA.S_oeis_a190160_c2 PowerSeries

/-- All step lists of length `n`. -/
def ws : ℕ → List (List Step)
  | 0 => [[]]
  | (n + 1) => (ws n).map (List.cons Step.U) ++ (ws n).map (List.cons Step.H) ++
      (ws n).map (List.cons Step.D)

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
    refine List.Nodup.append (List.Nodup.append (h0.map List.cons_injective)
      (h0.map List.cons_injective) ?_) (h0.map List.cons_injective) ?_
    · simp [List.disjoint_left]
    · simp only [List.disjoint_left, List.mem_append, List.mem_map]
      rintro a (⟨b, -, rfl⟩ | ⟨b, -, rfl⟩) ⟨c, -, hc⟩ <;> simp at hc

/-- The sum of `f` over all step lists of length `n`. -/
def SW (f : List Step → ℕ) (n : ℕ) : ℕ := ((ws n).map f).sum

lemma SW_succ (f : List Step → ℕ) (n : ℕ) : SW f (n + 1) =
    SW (fun p => f (Step.U :: p)) n + SW (fun p => f (Step.H :: p)) n +
      SW (fun p => f (Step.D :: p)) n := by
  simp [SW, ws, List.map_map, Function.comp_def]
  omega

lemma SW_zero_fun (n : ℕ) : SW (fun _ => 0) n = 0 := by simp [SW]

lemma SW_add (f g : List Step → ℕ) (n : ℕ) : SW (fun p => f p + g p) n = SW f n + SW g n := by
  simp [SW, List.sum_map_add]

lemma SW_congr (f g : List Step → ℕ) (h : ∀ p, f p = g p) (n : ℕ) : SW f n = SW g n := by
  rw [show f = g from funext h]





lemma hasPeak_nil : ¬ HasPeak [] := by
  rintro ⟨A, B, h⟩
  have := congrArg List.length h
  simp at this

lemma hasUHU_nil : ¬ HasUHU [] := by
  rintro ⟨A, B, j, -, h⟩
  have := congrArg List.length h
  simp at this

lemma hasDHD_nil : ¬ HasDHD [] := by
  rintro ⟨A, B, j, -, h⟩
  have := congrArg List.length h
  simp at this

lemma hasPeak_cons (x : Step) (p : List Step) :
    HasPeak (x :: p) ↔ (x = Step.U ∧ ∃ B, p = Step.D :: B) ∨ HasPeak p := by
  constructor
  · rintro ⟨A, B, h⟩
    cases A with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h
      exact Or.inl ⟨h.1, B, h.2⟩
    | cons y A =>
      simp only [List.cons_append, List.cons.injEq] at h
      exact Or.inr ⟨A, B, h.2⟩
  · rintro (⟨rfl, B, rfl⟩ | ⟨A, B, rfl⟩)
    · exact ⟨[], B, rfl⟩
    · exact ⟨x :: A, B, rfl⟩

/-- `p` starts with H^j U, j >= 0. -/
def HU0 (p : List Step) : Prop := ∃ B : List Step, ∃ j : ℕ, p = List.replicate j Step.H ++ Step.U :: B

/-- `p` starts with H^j U, j >= 1. -/
def HU1 (p : List Step) : Prop :=
  ∃ B : List Step, ∃ j : ℕ, 1 ≤ j ∧ p = List.replicate j Step.H ++ Step.U :: B

/-- `p` starts with H^j D, j >= 0. -/
def HD0 (p : List Step) : Prop := ∃ B : List Step, ∃ j : ℕ, p = List.replicate j Step.H ++ Step.D :: B

/-- `p` starts with H^j D, j >= 1. -/
def HD1 (p : List Step) : Prop :=
  ∃ B : List Step, ∃ j : ℕ, 1 ≤ j ∧ p = List.replicate j Step.H ++ Step.D :: B

/-- `p` starts with D. -/
def SD (p : List Step) : Prop := ∃ B : List Step, p = Step.D :: B

lemma hasUHU_cons (x : Step) (p : List Step) :
    HasUHU (x :: p) ↔ (x = Step.U ∧ HU1 p) ∨ HasUHU p := by
  constructor
  · rintro ⟨A, B, j, hj, h⟩
    cases A with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h
      exact Or.inl ⟨h.1, B, j, hj, h.2⟩
    | cons y A =>
      simp only [List.cons_append, List.cons.injEq] at h
      exact Or.inr ⟨A, B, j, hj, h.2⟩
  · rintro (⟨rfl, B, j, hj, rfl⟩ | ⟨A, B, j, hj, rfl⟩)
    · exact ⟨[], B, j, hj, rfl⟩
    · exact ⟨x :: A, B, j, hj, rfl⟩

lemma hasDHD_cons (x : Step) (p : List Step) :
    HasDHD (x :: p) ↔ (x = Step.D ∧ HD1 p) ∨ HasDHD p := by
  constructor
  · rintro ⟨A, B, j, hj, h⟩
    cases A with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h
      exact Or.inl ⟨h.1, B, j, hj, h.2⟩
    | cons y A =>
      simp only [List.cons_append, List.cons.injEq] at h
      exact Or.inr ⟨A, B, j, hj, h.2⟩
  · rintro (⟨rfl, B, j, hj, rfl⟩ | ⟨A, B, j, hj, rfl⟩)
    · exact ⟨[], B, j, hj, rfl⟩
    · exact ⟨x :: A, B, j, hj, rfl⟩

lemma hu0_cons (x : Step) (p : List Step) : HU0 (x :: p) ↔ x = Step.U ∨ (x = Step.H ∧ HU0 p) := by
  constructor
  · rintro ⟨B, j, h⟩
    rcases j with _ | j
    · simp only [List.replicate_zero, List.nil_append, List.cons.injEq] at h
      exact Or.inl h.1
    · simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at h
      exact Or.inr ⟨h.1, B, j, h.2⟩
  · rintro (rfl | ⟨rfl, B, j, rfl⟩)
    · exact ⟨p, 0, rfl⟩
    · exact ⟨B, j + 1, rfl⟩

lemma hu1_cons (x : Step) (p : List Step) : HU1 (x :: p) ↔ x = Step.H ∧ HU0 p := by
  constructor
  · rintro ⟨B, j, hj, h⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
    simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at h
    exact ⟨h.1, B, j, h.2⟩
  · rintro ⟨rfl, B, j, rfl⟩
    exact ⟨B, j + 1, by omega, rfl⟩

lemma hd0_cons (x : Step) (p : List Step) : HD0 (x :: p) ↔ x = Step.D ∨ (x = Step.H ∧ HD0 p) := by
  constructor
  · rintro ⟨B, j, h⟩
    rcases j with _ | j
    · simp only [List.replicate_zero, List.nil_append, List.cons.injEq] at h
      exact Or.inl h.1
    · simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at h
      exact Or.inr ⟨h.1, B, j, h.2⟩
  · rintro (rfl | ⟨rfl, B, j, rfl⟩)
    · exact ⟨p, 0, rfl⟩
    · exact ⟨B, j + 1, rfl⟩

lemma hd1_cons (x : Step) (p : List Step) : HD1 (x :: p) ↔ x = Step.H ∧ HD0 p := by
  constructor
  · rintro ⟨B, j, hj, h⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
    simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at h
    exact ⟨h.1, B, j, h.2⟩
  · rintro ⟨rfl, B, j, rfl⟩
    exact ⟨B, j + 1, by omega, rfl⟩

lemma sd_cons (x : Step) (p : List Step) : SD (x :: p) ↔ x = Step.D := by
  constructor
  · rintro ⟨B, h⟩
    simp only [List.cons.injEq] at h
    exact h.1
  · rintro rfl
    exact ⟨p, rfl⟩

lemma hu0_nil : ¬ HU0 [] := by
  rintro ⟨B, j, h⟩
  have := congrArg List.length h
  simp at this

lemma hd0_nil : ¬ HD0 [] := by
  rintro ⟨B, j, h⟩
  have := congrArg List.length h
  simp at this

lemma hu1_nil : ¬ HU1 [] := by
  rintro ⟨B, j, -, h⟩
  have := congrArg List.length h
  simp at this

lemma hd1_nil : ¬ HD1 [] := by
  rintro ⟨B, j, -, h⟩
  have := congrArg List.length h
  simp at this

lemma sd_nil : ¬ SD [] := by
  rintro ⟨B, h⟩
  simp at h

/-- The states of the reading of a path: at the start (or after H steps only), after a D step,
after D H^j (j >= 1), after a U step, after U H^j (j >= 1). -/
inductive St
  | A0
  | Dd
  | Dh
  | Uu
  | Uh
  deriving DecidableEq

/-- What the rest of the path must avoid, in each state. -/
def Cond : St → List Step → Prop
  | St.A0, _ => True
  | St.Dd, p => ¬ HD1 p
  | St.Dh, p => ¬ HD0 p
  | St.Uu, p => ¬ SD p ∧ ¬ HU1 p
  | St.Uh, p => ¬ HU0 p

/-- The rest `p` of a path, read from height `h` in state `s`. -/
def Good (s : St) (h : ℕ) (p : List Step) : Prop :=
  IsMotzkin h p ∧ ¬ HasPeak p ∧ ¬ HasUHU p ∧ ¬ HasDHD p ∧ Cond s p

/-- The state after an H step. -/
def nH : St → St
  | St.A0 => St.A0
  | St.Dd => St.Dh
  | St.Dh => St.Dh
  | St.Uu => St.Uh
  | St.Uh => St.Uh

/-- A D step is allowed. -/
def okD : St → Bool
  | St.A0 => true
  | St.Dd => true
  | St.Dh => false
  | St.Uu => false
  | St.Uh => true

lemma good_nil (s : St) (h : ℕ) : Good s h [] ↔ h = 0 := by
  cases s <;> simp [Good, Cond, IsMotzkin, hasPeak_nil, hasUHU_nil, hasDHD_nil, hu0_nil, hd0_nil,
    hu1_nil, hd1_nil, sd_nil]

lemma good_U (s : St) (h : ℕ) (p : List Step) :
    Good s h (Step.U :: p) ↔ s ≠ St.Uh ∧ Good St.Uu (h + 1) p := by
  cases s <;> simp [Good, Cond, IsMotzkin, hasPeak_cons, hasUHU_cons, hasDHD_cons, hu0_cons,
    hd0_cons, hu1_cons, hd1_cons, sd_cons, SD] <;> tauto

lemma good_H (s : St) (h : ℕ) (p : List Step) :
    Good s h (Step.H :: p) ↔ Good (nH s) h p := by
  cases s <;> simp [Good, Cond, IsMotzkin, nH, hasPeak_cons, hasUHU_cons, hasDHD_cons, hu0_cons,
    hd0_cons, hu1_cons, hd1_cons, sd_cons]

lemma good_D (s : St) (h : ℕ) (p : List Step) :
    Good s (h + 1) (Step.D :: p) ↔ okD s = true ∧ Good St.Dd h p := by
  cases s <;> simp [Good, Cond, IsMotzkin, okD, hasPeak_cons, hasUHU_cons, hasDHD_cons, hu0_cons,
    hd0_cons, hu1_cons, hd1_cons, sd_cons] <;> tauto

lemma good_D0 (s : St) (p : List Step) : ¬ Good s 0 (Step.D :: p) := by
  simp [Good, IsMotzkin]

open Classical in
/-- The number of rests of length n read from height `h` in state `s`. -/
noncomputable def cnt (n h : ℕ) (s : St) : ℕ :=
  SW (fun p => if Good s h p then 1 else 0) n

lemma cnt_zero (h : ℕ) (s : St) : cnt 0 h s = if h = 0 then 1 else 0 := by
  classical
  simp only [cnt, SW, ws, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  by_cases hh : h = 0 <;> simp [good_nil, hh]

open Classical in
lemma cnt_succ_U (n h : ℕ) (s : St) :
    SW (fun p => if Good s h (Step.U :: p) then 1 else 0) n =
      if s = St.Uh then 0 else cnt n (h + 1) St.Uu := by
  classical
  by_cases hs : s = St.Uh
  · rw [if_pos hs, SW_congr _ (fun _ => 0) (fun p => by simp [good_U, hs]), SW_zero_fun]
  · rw [if_neg hs, cnt]
    exact SW_congr _ _ (fun p => by simp [good_U, hs]) n

open Classical in
lemma cnt_succ_H (n h : ℕ) (s : St) :
    SW (fun p => if Good s h (Step.H :: p) then 1 else 0) n = cnt n h (nH s) := by
  classical
  rw [cnt]
  exact SW_congr _ _ (fun p => by simp [good_H]) n

lemma cnt_succ_zero (n : ℕ) (s : St) :
    cnt (n + 1) 0 s = (if s = St.Uh then 0 else cnt n 1 St.Uu) + cnt n 0 (nH s) := by
  classical
  rw [cnt, SW_succ, cnt_succ_U, cnt_succ_H,
    SW_congr _ (fun _ => 0) (fun p => by simp [good_D0]), SW_zero_fun, add_zero]

lemma cnt_succ_succ (n k : ℕ) (s : St) :
    cnt (n + 1) (k + 1) s = (if s = St.Uh then 0 else cnt n (k + 2) St.Uu) + cnt n (k + 1) (nH s) +
      (if okD s = true then cnt n k St.Dd else 0) := by
  classical
  rw [cnt, SW_succ, cnt_succ_U, cnt_succ_H]
  congr 1
  by_cases hs : okD s = true
  · rw [if_pos hs, cnt]
    exact SW_congr _ _ (fun p => by simp [good_D, hs]) n
  · rw [if_neg hs, SW_congr _ (fun _ => 0) (fun p => by simp [good_D, hs]), SW_zero_fun]

open Classical in
lemma a_eq (n : ℕ) : a n = cnt n 0 St.A0 := by
  have hs : ∀ p : List Step, (p.length = n ∧ IsMotzkin 0 p ∧ ¬ HasPeak p ∧ ¬ HasUHU p ∧
      ¬ HasDHD p) ↔ p ∈ (ws n).toFinset.filter (fun p => Good St.A0 0 p) := by
    intro p
    simp [mem_ws, Good, Cond]
  rw [a, Nat.card_congr (Equiv.subtypeEquivRight hs), Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_filter, cnt, SW, List.sum_toFinset _ (nodup_ws n)]

section series

variable (G u : ℚ⟦X⟧)

/-- First passage down from a U step: x^2/(1-x) + x (1-x) (G - 1 - x G). -/
noncomputable def tt : ℚ⟦X⟧ := X ^ 2 * u + X * (1 - X) * (G - 1 - X * G)

/-- First passage down from a D step: x (1-x) G. -/
noncomputable def dd : ℚ⟦X⟧ := X * (1 - X) * G

/-- First passage down from height one, in each state. -/
noncomputable def TT : St → ℚ⟦X⟧
  | St.A0 => X * (1 + tt G u * dd G) * u
  | St.Dd => dd G
  | St.Dh => X * tt G u * dd G * u
  | St.Uu => tt G u
  | St.Uh => X * u

/-- The series of the rests from height 0, in each state. -/
noncomputable def F0 : St → ℚ⟦X⟧
  | St.A0 => G
  | St.Dd => G
  | St.Dh => (1 + X * tt G u * G) * u
  | St.Uu => 1 + X * tt G u * G + X * u
  | St.Uh => u

/-- The series of the rests from height `h`, in each state. -/
noncomputable def FF (s : St) : ℕ → ℚ⟦X⟧
  | 0 => F0 G u s
  | k + 1 => TT G u s * dd G ^ k * G

end series

lemma one_sub_X_ne : (1 - X : ℚ⟦X⟧) ≠ 0 := by
  intro h
  have := congrArg (coeff 1) h
  simp at this

lemma FF_Dd (G u : ℚ⟦X⟧) (k : ℕ) : FF G u St.Dd k = dd G ^ k * G := by
  rcases k with _ | k
  · simp [FF, F0]
  · simp only [FF, TT]
    ring

section eqs

variable (G u : ℚ⟦X⟧)
  (hG : (1 - X) * G = (1 - X) + X * (1 - X) * G + X ^ 2 * G * (X + (1 - X) ^ 2 * (G - X * G - 1)))
  (hu : u * (1 - X) = 1)
include hG hu

lemma e_A0_0 : G = 1 + X * (tt G u * G) + X * G := by
  apply mul_left_cancel₀ one_sub_X_ne
  simp only [tt]
  linear_combination hG - G * X ^ 3 * hu

lemma e_Dh_0 : (1 + X * tt G u * G) * u = 1 + X * (tt G u * G) + X * ((1 + X * tt G u * G) * u) := by
  apply mul_left_cancel₀ one_sub_X_ne
  simp only [tt]
  linear_combination -(X - 1) * (G ^ 2 * X ^ 4 - 2 * G ^ 2 * X ^ 3 + G ^ 2 * X ^ 2 + G * u * X ^ 3 +
    G * X ^ 3 - G * X ^ 2 + 1) * hu

lemma e_Dd_0 : G = 1 + X * (tt G u * G) + X * ((1 + X * tt G u * G) * u) := by
  apply mul_left_cancel₀ (pow_ne_zero 2 one_sub_X_ne)
  simp only [tt]
  linear_combination hG + X * (G ^ 2 * X ^ 5 - 3 * G ^ 2 * X ^ 4 + 3 * G ^ 2 * X ^ 3 - G ^ 2 * X ^ 2 +
    G * u * X ^ 4 - G * u * X ^ 3 + G * X ^ 4 - 2 * G * X ^ 3 + X - 1) * hu

lemma e_Uh_0 : u = 1 + X * u := by linear_combination hu

lemma e_A0 : TT G u St.A0 = X * (tt G u * dd G) + X * TT G u St.A0 + X := by
  simp only [TT, tt, dd]
  linear_combination -X * (G ^ 2 * X ^ 5 - 3 * G ^ 2 * X ^ 4 + 3 * G ^ 2 * X ^ 3 - G ^ 2 * X ^ 2 +
    G * u * X ^ 4 - G * u * X ^ 3 + G * X ^ 4 - 2 * G * X ^ 3 + G * X ^ 2 - 1) * hu

lemma e_Dd : dd G = X * (tt G u * dd G) + X * TT G u St.Dh + X := by
  apply mul_left_cancel₀ one_sub_X_ne
  simp only [TT, tt, dd]
  linear_combination X * hG + G * X ^ 4 * (G * X ^ 3 - 3 * G * X ^ 2 + 3 * G * X - G + u * X ^ 2 -
    u * X + X ^ 2 - 2 * X) * hu

lemma e_Dh : TT G u St.Dh = X * (tt G u * dd G) + X * TT G u St.Dh := by
  simp only [TT, tt, dd]
  linear_combination -G * X ^ 3 * (X - 1) * (G * X ^ 2 - 2 * G * X + G + u * X + X - 1) * hu

lemma e_Uu : tt G u = X * (tt G u * dd G) + X * TT G u St.Uh := by
  simp only [TT, tt, dd]
  linear_combination X * hG - G * X ^ 4 * hu

lemma e_Uh : TT G u St.Uh = X * TT G u St.Uh + X := by
  simp only [TT]
  linear_combination X * hu

lemma FF_zero (s : St) : FF G u s 0 =
    1 + (if s = St.Uh then 0 else X * FF G u St.Uu 1) + X * FF G u (nH s) 0 := by
  cases s <;> simp only [FF, F0, TT, nH, pow_zero, mul_one, reduceCtorEq, if_false, if_true]
  · exact e_A0_0 G u hG hu
  · exact e_Dd_0 G u hG hu
  · exact e_Dh_0 G u hG hu
  · ring
  · simp only [add_zero]
    exact e_Uh_0 G u hG hu

lemma FF_succ (s : St) (k : ℕ) : FF G u s (k + 1) =
    (if s = St.Uh then 0 else X * FF G u St.Uu (k + 2)) + X * FF G u (nH s) (k + 1) +
      (if okD s = true then X * FF G u St.Dd k else 0) := by
  rw [FF_Dd]
  cases s <;> simp only [FF, nH, okD, reduceCtorEq, if_false, if_true, pow_succ,
    show TT G u St.Uu = tt G u from rfl, show TT G u St.Dd = dd G from rfl]
  · linear_combination (dd G ^ k * G) * e_A0 G u hG hu
  · linear_combination (dd G ^ k * G) * e_Dd G u hG hu
  · linear_combination (dd G ^ k * G) * e_Dh G u hG hu
  · linear_combination (dd G ^ k * G) * e_Uu G u hG hu
  · linear_combination (dd G ^ k * G) * e_Uh G u hG hu

lemma cnt_FF : ∀ (n h : ℕ) (s : St), (cnt n h s : ℚ) = coeff n (FF G u s h)
  | 0, h, s => by
    rcases h with _ | k
    · rw [cnt_zero, if_pos rfl, FF_zero G u hG hu]
      split_ifs <;> simp
    · rw [cnt_zero, if_neg (by omega), FF_succ G u hG hu]
      split_ifs <;> simp
  | n + 1, h, s => by
    rcases h with _ | k
    · rw [cnt_succ_zero, FF_zero G u hG hu]
      split_ifs <;> simp [coeff_succ_X_mul, cnt_FF n]
    · rw [cnt_succ_succ, FF_succ G u hG hu]
      split_ifs <;> simp [coeff_succ_X_mul, cnt_FF n]

end eqs

-- The former edition's proof by @ivillar, for the coefficients of G (its statement, its proof).
set_option maxHeartbeats 4000000 in
theorem par_rec : ∀ G : ℚ⟦X⟧, (1 - X) * G = (1 - X) + X * (1 - X) * G + X ^ 2 * G * (X + (1 - X) ^ 2 * (G - X * G - 1)) →
    ∀ n : ℕ, 9 ≤ n →
      (2 + (n : ℚ)) * coeff n G + (-6 - 5 * (n : ℚ)) * coeff (n - 1) G +
        (6 + 8 * (n : ℚ)) * coeff (n - 2) G + (-9 - 2 * (n : ℚ)) * coeff (n - 3) G +
        (25 - 8 * (n : ℚ)) * coeff (n - 4) G + (-12 + 6 * (n : ℚ)) * coeff (n - 5) G +
        (-63 + 9 * (n : ℚ)) * coeff (n - 6) G + (96 - 15 * (n : ℚ)) * coeff (n - 7) G +
        (-49 + 7 * (n : ℚ)) * coeff (n - 8) G + (8 - (n : ℚ)) * coeff (n - 9) G = 0
  :=
  fun | G, hG, m+9, _ => by
          have d := congr(d⁄dX ℚ $hG)
          simp [sq] at d
          let H := X*d⁄dX ℚ G
          have k : H - 5 * (X * H) + 8 * (X ^ 2 * H)
              - 2 * (X ^ 3 * H) - 8 * (X ^ 4 * H)
              + 6 * (X ^ 5 * H) + 9 * (X ^ 6 * H)
              - 15 * (X ^ 7 * H) + 7 * (X ^ 8 * H)
              -  (X ^ 9 * H) + 2 * G - 11 * (X * G) + 22 * (X ^ 2 * G)
              - 15 * (X ^ 3 * G) - 7 * (X ^ 4 * G) + 18 * (X ^ 5 * G) - 9 * (X ^ 6 * G)
              - 9 * (X ^ 7 * G) + 7 * (X ^ 8 * G) -  (X ^ 9 * G) = 2 - 8 * X
              + 10 * X ^ 2 + 4 * X ^ 3 - 14 * X ^ 4 + 8 * X ^ 5 - 2 * X ^ 6 := by
            refine mul_left_cancel₀ (a := (-1 + 2 * X - 2 * X ^ 2 + 3 * X ^ 3 - X ^ 4 : ℚ⟦X⟧) + (2 * X ^ 2 - 6 * X ^ 3 + 6 * X ^ 4 - 2 * X ^ 5) * G) (fun h => by simpa using congrArg constantCoeff h) ?_
            linear_combination (-2 + 9 * X - 16 * X ^ 2 + 14 * X ^ 3 - 8 * X ^ 4 - 6 * X ^ 5 + 36 * X ^ 6 - 39 * X ^ 7 + 18 * X ^ 8 - 3 * X ^ 9) * hG
              - (X - 5 * X ^ 2 + 8 * X ^ 3 - 2 * X ^ 4 - 8 * X ^ 5 + 6 * X ^ 6 + 9 * X ^ 7 - 15 * X ^ 8 + 7 * X ^ 9 - X ^ 10) * d
          have e := congr(coeff (m+9) $k)
          have hH (k : ℕ) : coeff k (X * d⁄dX ℚ G) = k * coeff k G := by
            cases k <;> simp [coeff_derivative, mul_comm]
          simp [← map_ofNat C, H, coeff_X_pow_mul', coeff_X_pow, hH] at e ⊢
          linear_combination e

theorem core_result : ∀ G : ℚ⟦X⟧,
    (1 - X) * G = (1 - X) + X * (1 - X) * G + X ^ 2 * G * (X + (1 - X) ^ 2 * (G - X * G - 1)) →
    (∀ n : ℕ, (a n : ℚ) = coeff n G) ∧
    (∀ n : ℕ, 9 ≤ n →
      (2 + (n : ℚ)) * (a n : ℚ) + (-6 - 5 * (n : ℚ)) * (a (n - 1) : ℚ) +
        (6 + 8 * (n : ℚ)) * (a (n - 2) : ℚ) + (-9 - 2 * (n : ℚ)) * (a (n - 3) : ℚ) +
        (25 - 8 * (n : ℚ)) * (a (n - 4) : ℚ) + (-12 + 6 * (n : ℚ)) * (a (n - 5) : ℚ) +
        (-63 + 9 * (n : ℚ)) * (a (n - 6) : ℚ) + (96 - 15 * (n : ℚ)) * (a (n - 7) : ℚ) +
        (-49 + 7 * (n : ℚ)) * (a (n - 8) : ℚ) + (8 - (n : ℚ)) * (a (n - 9) : ℚ) = 0) := by
  intro G hG
  have hu : (1 - X : ℚ⟦X⟧)⁻¹ * (1 - X) = 1 := PowerSeries.inv_mul_cancel _ (by simp)
  have hc : ∀ n : ℕ, (a n : ℚ) = coeff n G := fun n => by
    rw [a_eq, cnt_FF G _ hG hu]
    rfl
  refine ⟨hc, fun n hn => ?_⟩
  simp only [hc]
  exact par_rec G hG n hn

end OMA.P_oeis_a190160_c2

open OMA.S_oeis_a190160_c2 OMA.P_oeis_a190160_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a190160_c2.main := core_result
