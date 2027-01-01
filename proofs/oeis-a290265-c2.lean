import OMAStatements.S_oeis_a290265_c2
import Mathlib

namespace OMA.P_oeis_a290265_c2

open OMA.S_oeis_a290265_c2 PowerSeries

/-- `Path h p e`: the steps `p`, drawn from height `h`, never go below the x-axis and end at
height `e`. -/
def Path : ℕ → List Step → ℕ → Prop
  | h, [], e => h = e
  | h, Step.U :: p, e => Path (h + 1) p e
  | h, Step.H :: p, e => Path h p e
  | 0, Step.D :: _, _ => False
  | h + 1, Step.D :: p, e => Path h p e

lemma motz_iff_path : ∀ (h : ℕ) (p : List Step), IsMotzkin h p ↔ Path h p 0
  | h, [] => by simp [IsMotzkin, Path]
  | h, Step.U :: p => by simp only [IsMotzkin, Path]; exact motz_iff_path _ p
  | h, Step.H :: p => by simp only [IsMotzkin, Path]; exact motz_iff_path _ p
  | 0, Step.D :: p => by simp [IsMotzkin, Path]
  | h + 1, Step.D :: p => by simp only [IsMotzkin, Path]; exact motz_iff_path _ p

lemma path_append : ∀ (h : ℕ) (p s : List Step) (e : ℕ),
    Path h (p ++ s) e ↔ ∃ c, Path h p c ∧ Path c s e
  | h, [], s, e => by simp [Path]
  | h, Step.U :: p, s, e => by simp only [List.cons_append, Path]; exact path_append _ p s e
  | h, Step.H :: p, s, e => by simp only [List.cons_append, Path]; exact path_append _ p s e
  | 0, Step.D :: p, s, e => by simp [Path]
  | h + 1, Step.D :: p, s, e => by simp only [List.cons_append, Path]; exact path_append _ p s e

/-- The mirror image of a list of steps. -/
def mir (p : List Step) : List Step := p.reverse.map mirrorStep

lemma mirrorStep_mirrorStep (x : Step) : mirrorStep (mirrorStep x) = x := by cases x <;> rfl

lemma mir_mir (p : List Step) : mir (mir p) = p := by
  simp [mir, List.map_reverse, List.map_map, Function.comp_def, mirrorStep_mirrorStep]

lemma mir_append (p q : List Step) : mir (p ++ q) = mir q ++ mir p := by
  simp [mir]

lemma mir_cons (x : Step) (p : List Step) : mir (x :: p) = mir p ++ [mirrorStep x] := by
  simp [mir]

lemma length_mir (p : List Step) : (mir p).length = p.length := by simp [mir]

lemma path_single (c : Step) (h e : ℕ) : Path h [c] e ↔
    (c = Step.U ∧ e = h + 1) ∨ (c = Step.H ∧ e = h) ∨ (c = Step.D ∧ h = e + 1) := by
  cases c <;> rcases h with _ | h <;> simp [Path] <;> omega

lemma path_mir : ∀ (p : List Step) (h e : ℕ), Path h (mir p) e ↔ Path e p h
  | [], h, e => by simp [mir, Path, eq_comm]
  | x :: p, h, e => by
    rw [mir_cons, path_append]
    simp only [path_mir p, path_single]
    cases x <;> rcases e with _ | e <;> simp [mirrorStep, Path]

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

open Classical in
lemma card_eq_countP (Q : List Step → Prop) (n : ℕ) :
    Nat.card {p : List Step // p.length = n ∧ Q p} = (ws n).countP (fun p => decide (Q p)) := by
  let L := (ws n).filter (fun p => decide (Q p))
  have e : {p : List Step // p.length = n ∧ Q p} ≃ {p // p ∈ L.toFinset} :=
    Equiv.subtypeEquivRight (fun p => by
      simp only [L, List.mem_toFinset, List.mem_filter, mem_ws, decide_eq_true_eq])
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    List.toFinset_card_of_nodup ((nodup_ws _).filter _), List.countP_eq_length_filter]

open Classical in
lemma countP_split (A B : List Step → Prop) (l : List (List Step)) :
    l.countP (fun p => decide (A p)) = l.countP (fun p => decide (A p ∧ B p)) +
      l.countP (fun p => decide (A p ∧ ¬ B p)) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.countP_cons, ih]
    by_cases hA : A x <;> by_cases hB : B x <;> simp [hA, hB] <;> omega

/-- The middle of a palindromic path of length `n`: empty for even `n`, one H for odd `n`. -/
def mid (n : ℕ) : List Step := if n % 2 = 1 then [Step.H] else []

lemma length_mid (n : ℕ) : (mid n).length = n % 2 := by
  unfold mid; split_ifs <;> simp <;> omega

lemma mir_mid (n : ℕ) : mir (mid n) = mid n := by
  unfold mid; split_ifs <;> simp [mir, mirrorStep]

lemma path_mid (n h e : ℕ) : Path h (mid n) e ↔ h = e := by
  unfold mid; split_ifs <;> simp [Path]

/-- The palindromic path with first half `q`. -/
def pal (n : ℕ) (q : List Step) : List Step := q ++ (mid n ++ mir q)

lemma pal_spec (n : ℕ) (q : List Step) (hq : q.length = n / 2) :
    (pal n q).length = n ∧ IsMotzkin 0 (pal n q) ∧ IsPalindromic (pal n q) ↔ ∃ e, Path 0 q e := by
  have hl : (pal n q).length = n := by
    simp [pal, length_mir, length_mid, hq]; omega
  have hp : IsPalindromic (pal n q) := by
    simp only [IsPalindromic, pal]
    change mir _ = _
    rw [mir_append, mir_append, mir_mir, mir_mid, List.append_assoc]
  rw [motz_iff_path]
  constructor
  · rintro ⟨-, h2, -⟩
    simp only [pal, path_append, path_mid, path_mir] at h2
    obtain ⟨c, h1, -⟩ := h2
    exact ⟨c, h1⟩
  · rintro ⟨c, h1⟩
    refine ⟨hl, ?_, hp⟩
    simp only [pal, path_append, path_mid, path_mir]
    exact ⟨c, h1, c, rfl, h1⟩

lemma pal_take (n : ℕ) (p : List Step) (hl : p.length = n) (hp : IsPalindromic p) :
    p = pal n (p.take (n / 2)) := by
  have hm : mir p = p := hp
  set q := p.take (n / 2) with hq
  set t := p.drop (n / 2) with ht
  have hpt : p = q ++ t := (List.take_append_drop _ _).symm
  have hqlen : q.length = n / 2 := by simp [hq, hl]; omega
  have htlen : t.length = n / 2 + n % 2 := by simp [ht, hl]; omega
  have e1 : q ++ t = mir t ++ mir q := by rw [← mir_append, ← hpt, hm]
  have e2 : t = (mir t).drop (n / 2) ++ mir q := by
    have := congrArg (List.drop (n / 2)) e1
    rw [List.drop_left' hqlen, List.drop_append_of_le_length (by rw [length_mir]; omega)] at this
    exact this
  have hdl : ((mir t).drop (n / 2)).length = n % 2 := by simp [length_mir, htlen]
  rw [pal]
  suffices hmid : (mir t).drop (n / 2) = mid n by
    rw [← hmid, ← e2]; exact hpt
  rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
  · rw [h0] at hdl
    rw [List.length_eq_zero_iff.1 hdl]
    simp [mid, h0]
  · rw [h1] at hdl
    obtain ⟨y, hy⟩ := List.length_eq_one_iff.1 hdl
    rw [hy] at e2
    have e3 : mir t = q ++ [mirrorStep y] := by
      rw [e2]; simp [mir_cons, mir_mir]
    rw [e3, List.drop_left' hqlen] at hy
    have hyy : y = Step.H := by
      have := List.singleton_inj.1 hy
      cases y <;> simp [mirrorStep] at this ⊢
    rw [e3, List.drop_left' hqlen, hyy]
    simp [mid, h1, mirrorStep]

lemma pal_count (n : ℕ) :
    Nat.card {p : List Step // p.length = n ∧ IsMotzkin 0 p ∧ IsPalindromic p} =
      Nat.card {q : List Step // q.length = n / 2 ∧ ∃ e, Path 0 q e} := by
  symm
  apply Nat.card_congr
  exact {
    toFun := fun q => ⟨pal n q, (pal_spec n q.1 q.2.1).2 q.2.2⟩
    invFun := fun p => ⟨p.1.take (n / 2), by
      refine ⟨by simp [p.2.1]; omega, ?_⟩
      have e := pal_take n p.1 p.2.1 p.2.2.2
      refine (pal_spec n _ (by simp [p.2.1]; omega)).1 ?_
      rw [← e]; exact p.2⟩
    left_inv := fun q => by
      apply Subtype.ext
      simp [pal, List.take_left' q.2.1]
    right_inv := fun p => by
      apply Subtype.ext
      exact (pal_take n p.1 p.2.1 p.2.2.2).symm }

open Classical in
/-- The number of step lists of length `m` from height `h` with property `P h`. -/
noncomputable def cnt (P : ℕ → List Step → Prop) (m h : ℕ) : ℕ :=
  (ws m).countP (fun p => decide (P h p))

lemma cnt_succ (P : ℕ → List Step → Prop) (hU : ∀ h p, P h (Step.U :: p) ↔ P (h + 1) p)
    (hH : ∀ h p, P h (Step.H :: p) ↔ P h p) (hD0 : ∀ p, ¬ P 0 (Step.D :: p))
    (hD : ∀ h p, P (h + 1) (Step.D :: p) ↔ P h p) (m h : ℕ) :
    cnt P (m + 1) h = cnt P m (h + 1) + cnt P m h + (if h = 0 then 0 else cnt P m (h - 1)) := by
  classical
  simp only [cnt, ws, List.countP_append, List.countP_map, Function.comp_def]
  have e1 : (fun p => decide (P h (Step.U :: p))) = fun p => decide (P (h + 1) p) := by
    funext p; simp [hU]
  have e2 : (fun p => decide (P h (Step.H :: p))) = fun p => decide (P h p) := by
    funext p; simp [hH]
  have e3 : List.countP (fun p => decide (P h (Step.D :: p))) (ws m) =
      (if h = 0 then 0 else List.countP (fun p => decide (P (h - 1) p)) (ws m)) := by
    rcases h with _ | h
    · simp [hD0]
    · simp [hD]
  rw [e1, e2, e3]

/-- The generating function of `cnt P · h`. -/
noncomputable def Φ (P : ℕ → List Step → Prop) (h : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun m => (cnt P m h : ℚ)

noncomputable def c2 (h : ℕ) : ℚ⟦X⟧ := if h = 0 then 0 else 1

lemma Φ_rec (P : ℕ → List Step → Prop) (hU : ∀ h p, P h (Step.U :: p) ↔ P (h + 1) p)
    (hH : ∀ h p, P h (Step.H :: p) ↔ P h p) (hD0 : ∀ p, ¬ P 0 (Step.D :: p))
    (hD : ∀ h p, P (h + 1) (Step.D :: p) ↔ P h p) (h : ℕ) :
    Φ P h = PowerSeries.C (cnt P 0 h : ℚ) + X * (Φ P (h + 1) + Φ P h + c2 h * Φ P (h - 1)) := by
  ext n
  rcases n with _ | m
  · simp [Φ]
  · rw [map_add, coeff_succ_X_mul, coeff_C, if_neg (by omega), zero_add]
    simp only [Φ, coeff_mk, map_add]
    rw [cnt_succ P hU hH hD0 hD]
    by_cases h0 : h = 0 <;> simp [c2, h0]

lemma uniq (D : ℕ → ℚ⟦X⟧) (hD : ∀ h, D h = X * (D (h + 1) + D h + c2 h * D (h - 1))) :
    ∀ h, D h = 0 := by
  have hd : ∀ n : ℕ, ∀ h, X ^ n ∣ D h := by
    intro n
    induction n with
    | zero => intro h; simp
    | succ n ih =>
      intro h
      rw [hD h, pow_succ, mul_comm (X ^ n) X]
      apply mul_dvd_mul_left
      exact dvd_add (dvd_add (ih (h + 1)) (ih h)) (Dvd.dvd.mul_left (ih (h - 1)) _)
  intro h
  ext n
  have := (X_pow_dvd_iff.1 (hd (n + 1) h)) n (by omega)
  simpa using this

/-- Motzkin paths from height `h`. -/
def PM (h : ℕ) (p : List Step) : Prop := Path h p 0

/-- Left factors from height `h`: paths that never go below the axis, any end. -/
def PL (h : ℕ) (p : List Step) : Prop := ∃ e, Path h p e

lemma PM_rec (h : ℕ) : Φ PM h = (if h = 0 then 1 else 0) +
    X * (Φ PM (h + 1) + Φ PM h + c2 h * Φ PM (h - 1)) := by
  classical
  refine (Φ_rec PM (fun h p => by simp [PM, Path]) (fun h p => by simp [PM, Path])
    (fun p => by simp [PM, Path]) (fun h p => by simp [PM, Path]) h).trans ?_
  congr 1
  by_cases h0 : h = 0 <;> simp [cnt, ws, PM, Path, h0]

lemma PL_rec (h : ℕ) : Φ PL h = 1 + X * (Φ PL (h + 1) + Φ PL h + c2 h * Φ PL (h - 1)) := by
  classical
  refine (Φ_rec PL (fun h p => by simp [PL, Path]) (fun h p => by simp [PL, Path])
    (fun p => by simp [PL, Path]) (fun h p => by simp [PL, Path]) h).trans ?_
  congr 1
  simp [cnt, ws, PL, Path]

lemma quad_of (T m : ℚ⟦X⟧) (hT : T ^ 2 = 1 - 2 * X - 3 * X ^ 2)
    (hm : 2 * X ^ 2 * m = 1 - X - T) : m = 1 + X * m + X ^ 2 * m ^ 2 := by
  have hT' : T = 1 - X - 2 * X ^ 2 * m := by linear_combination hm
  rw [hT'] at hT
  have h4 : (4 * X ^ 2 : ℚ⟦X⟧) * (m - (1 + X * m + X ^ 2 * m ^ 2)) = 0 := by
    linear_combination -hT
  have hne : (4 * X ^ 2 : ℚ⟦X⟧) ≠ 0 := by
    simp [X_ne_zero, ← map_ofNat (C : ℚ →+* _)]
  exact sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left hne)

lemma PM_eq (m : ℚ⟦X⟧) (hq : m = 1 + X * m + X ^ 2 * m ^ 2) (h : ℕ) :
    Φ PM h = m * (X * m) ^ h := by
  have e2 : ∀ h, m * (X * m) ^ h = (if h = 0 then 1 else 0) +
      X * (m * (X * m) ^ (h + 1) + m * (X * m) ^ h + c2 h * (m * (X * m) ^ (h - 1))) := by
    intro h
    rcases h with _ | k
    · simp only [c2, if_true, zero_mul, add_zero, pow_zero, mul_one, pow_one, zero_add]
      linear_combination hq
    · simp only [c2, if_neg (show k + 1 ≠ 0 by omega), one_mul, zero_add,
        show k + 1 - 1 = k by omega]
      linear_combination (X * m * (X * m) ^ k) * hq
  have := uniq (fun h => Φ PM h - m * (X * m) ^ h) (fun h => by
    have e1 := PM_rec h
    have e3 := e2 h
    linear_combination e1 - e3)
  exact sub_eq_zero.1 (this h)

lemma PL_eq (m K : ℚ⟦X⟧) (hq : m = 1 + X * m + X ^ 2 * m ^ 2) (hK : (1 - 3 * X) * K = 1)
    (h : ℕ) : Φ PL h = K * (1 - (X * m) ^ (h + 1)) := by
  have e2 : ∀ h, K * (1 - (X * m) ^ (h + 1)) = 1 +
      X * (K * (1 - (X * m) ^ (h + 1 + 1)) + K * (1 - (X * m) ^ (h + 1)) +
        c2 h * (K * (1 - (X * m) ^ (h - 1 + 1)))) := by
    intro h
    rcases h with _ | k
    · simp only [c2, if_true, zero_mul, add_zero, zero_add]
      linear_combination hK - (K * X) * hq
    · simp only [c2, if_neg (show k + 1 ≠ 0 by omega), one_mul,
        show k + 1 - 1 = k by omega]
      linear_combination hK - (K * (X * m) ^ (k + 1) * X) * hq
  have := uniq (fun h => Φ PL h - K * (1 - (X * m) ^ (h + 1))) (fun h => by
    have e1 := PL_rec h
    have e3 := e2 h
    linear_combination e1 - e3)
  exact sub_eq_zero.1 (this h)

lemma B_eq (T m B K : ℚ⟦X⟧) (hm : 2 * X ^ 2 * m = 1 - X - T)
    (hB : 2 * (1 - 3 * X) * B = 1 - 3 * X + T) (hK : (1 - 3 * X) * K = 1) :
    B = 1 + X * (K * (1 - X * m)) := by
  have h4 : (2 * (1 - 3 * X) : ℚ⟦X⟧) * (B - (1 + X * (K * (1 - X * m)))) = 0 := by
    linear_combination hB - (2 * X * (1 - X * m)) * hK + hm
  have hne : (2 * (1 - 3 * X) : ℚ⟦X⟧) ≠ 0 := by
    intro e
    have := congrArg constantCoeff e
    norm_num [map_ofNat] at this
  exact sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left hne)

lemma count_eq (n : ℕ) : a n + cnt PL (n / 2) 0 = cnt PM n 0 := by
  classical
  have h1 := card_eq_countP (fun p => IsMotzkin 0 p ∧ ¬ IsPalindromic p) n
  have h2 := card_eq_countP (fun p => IsMotzkin 0 p ∧ IsPalindromic p) n
  have h3 := card_eq_countP (fun q => ∃ e, Path 0 q e) (n / 2)
  have h4 := countP_split (fun p => IsMotzkin 0 p) (fun p => IsPalindromic p) (ws n)
  rw [pal_count] at h2
  have e1 : a n = (ws n).countP (fun p => decide (IsMotzkin 0 p ∧ ¬ IsPalindromic p)) :=
    h1.trans (List.countP_congr (fun x _ => by simp only [decide_eq_true_eq]))
  have e2 : cnt PL (n / 2) 0 = (ws n).countP (fun p => decide (IsMotzkin 0 p ∧ IsPalindromic p)) :=
    (List.countP_congr (fun x _ => by simp only [decide_eq_true_eq]; rfl)).trans
      (h3.symm.trans (h2.trans (List.countP_congr (fun x _ => by simp only [decide_eq_true_eq]))))
  have e3 : cnt PM n 0 = (ws n).countP (fun p => decide (IsMotzkin 0 p)) :=
    List.countP_congr (fun x _ => by
      simp only [decide_eq_true_eq]; exact (motz_iff_path 0 x).symm)
  omega

theorem dnum (n : ℕ) [n.AtLeastTwo] :
    derivative ℚ (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [← Nat.cast_ofNat (R := ℚ⟦X⟧)]
  exact Derivation.map_natCast _ n

theorem xd (F : ℚ⟦X⟧) (k : ℕ) :
    coeff k (X * derivative ℚ F) = k * coeff k F := by
  cases k with
  | zero => simp
  | succ k => rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring


/-- The former edition's theorem: Mathar's recurrence for the entry's formula (the proof is the
proof of oeis-a290265 on upstream main). -/
theorem parent_rec : ∀ T m B : ℚ⟦X⟧, T ^ 2 = 1 - 2 * X - 3 * X ^ 2 →
    coeff 0 T = 1 →
    2 * X ^ 2 * m = 1 - X - T →
    2 * (1 - 3 * X) * B = 1 - 3 * X + T →
    ∀ a : ℕ → ℚ, (∀ n : ℕ, a n = coeff n m - coeff (1 + n / 2) B) →
    ∀ n : ℕ, 8 ≤ n →
      (94 + 109 * (n : ℚ) - (n : ℚ) ^ 2 - 16 * (n : ℚ) ^ 3) * a n + (-188 - 21 * (n : ℚ) + 158 * (n : ℚ) ^ 2 - 9 * (n : ℚ) ^ 3) * a (n - 1) +
        (59 * (n : ℚ) - 450 * (n : ℚ) ^ 2 + 139 * (n : ℚ) ^ 3) * a (n - 2) + (-2250 + 3869 * (n : ℚ) - 1806 * (n : ℚ) ^ 2 + 187 * (n : ℚ) ^ 3) * a (n - 3) +
        (-4510 + 2947 * (n : ℚ) - 152 * (n : ℚ) ^ 2 - 97 * (n : ℚ) ^ 3) * a (n - 4) + (4112 - 5779 * (n : ℚ) + 2398 * (n : ℚ) ^ 2 - 311 * (n : ℚ) ^ 3) * a (n - 5) +
        (13044 - 13083 * (n : ℚ) + 4374 * (n : ℚ) ^ 2 - 459 * (n : ℚ) ^ 3) * a (n - 6) + (32382 - 26133 * (n : ℚ) + 6498 * (n : ℚ) ^ 2 - 507 * (n : ℚ) ^ 3) * a (n - 7) +
        (30996 - 18288 * (n : ℚ) + 3429 * (n : ℚ) ^ 2 - 207 * (n : ℚ) ^ 3) * a (n - 8) = 0 := by
  intro T m B hT _ hm hB a ha n hn
  -- Both series are linear in the same square root.
  have dt := congrArg (derivative ℚ) hT
  have dm := congrArg (derivative ℚ) hm
  have db := congrArg (derivative ℚ) hB
  simp [Derivation.leibniz, Derivation.leibniz_pow, dnum] at dt dm db
  have r : 2*(1-2*X-3*X^2)*derivative ℚ T + (2+6*X)*T = 0 := by
    linear_combination T*dt - 2*derivative ℚ T*hT
  have rm : (1-2*X-3*X^2)*(X*derivative ℚ m) + (2-3*X-3*X^2)*m = 2 := by
    have nz : (4*X : ℚ⟦X⟧) ≠ 0 := by simp [X_ne_zero, ← map_ofNat (C : ℚ →+* _)]
    apply mul_left_cancel₀ nz
    linear_combination 2*(1-2*X-3*X^2)*dm + 2*(1+3*X)*hm - r
  have rb : (1-2*X-3*X^2)*derivative ℚ B = 2*B-1 := by
    have nz : (4*(1-3*X) : ℚ⟦X⟧) ≠ 0 := by
      intro h
      have e := congrArg constantCoeff h
      norm_num [map_ofNat] at e
    apply mul_left_cancel₀ nz
    linear_combination 2*(1-2*X-3*X^2)*db + 2*(1+3*X)*hB + r
  have u (k : ℕ) : ((k : ℚ)+4)*coeff (k+2) m =
      (2*k+5)*coeff (k+1) m + (3*k+3)*coeff k m := by
    have e := congrArg (coeff (k+2)) rm
    simp [sub_mul, sq, mul_assoc, ← map_ofNat (C : ℚ →+* _), xd, coeff_derivative] at e
    linear_combination e
  have v (k : ℕ) : -((k : ℚ)+2)*coeff (k+2) B +
      (2*k+4)*coeff (k+1) B + 3*k*coeff k B = 0 := by
    have e := congrArg (coeff (k+1)) rb
    simp [sub_mul, sq, mul_assoc, ← map_ofNat (C : ℚ →+* _), xd, coeff_derivative] at e
    linear_combination -e
  -- Combine seven shifts of u and three of v, with the latter indexed by parity.
  obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2*k+8 ∨ n = 2*k+9 := ⟨(n-8)/2, by omega⟩
  all_goals
    have half (j : ℕ) : 1+(2*k+j)/2 = k+(1+j/2) := by omega
    have even : 1+(2*k)/2 = k+1 := by omega
    simp only [ha, Nat.reduceSubDiff, half, even, Nat.reduceDiv, Nat.reduceAdd]
  · let z : ℚ := 2*k+8
    linear_combination (norm := (dsimp [z]; push_cast; ring))
      -((z+1)*(16*z-47)) * u (2*k+6) + (-41*z^2+245*z-141)*u (2*k+5) +
      3*(3*z^2+74*z-140)*u (2*k+4) + 2*(41*z^2-163*z+72)*u (2*k+3) +
      (94*z^2-441*z+725)*u (2*k+2) + 3*(41*z^2-245*z+299)*u (2*k+1) +
      3*(z-6)*(23*z-82)*u (2*k) -
      (1458 + 900 * (k : ℚ) + 128 * (k : ℚ) ^ 2) * v (k+3) -
      (-8352 - 5096 * (k : ℚ) - 784 * (k : ℚ) ^ 2) * v (k+2) -
      (-7410 - 7708 * (k : ℚ) - 1904 * (k : ℚ) ^ 2) * v (k+1)
  · let z : ℚ := 2*k+9
    linear_combination (norm := (dsimp [z]; push_cast; ring))
      -((z+1)*(16*z-47)) * u (2*k+7) + (-41*z^2+245*z-141)*u (2*k+6) +
      3*(3*z^2+74*z-140)*u (2*k+5) + 2*(41*z^2-163*z+72)*u (2*k+4) +
      (94*z^2-441*z+725)*u (2*k+3) + 3*(41*z^2-245*z+299)*u (2*k+2) +
      3*(z-6)*(23*z-82)*u (2*k+1) -
      (962 + 1072 * (k : ℚ) + 200 * (k : ℚ) ^ 2) * v (k+3) -
      (-19600 - 13208 * (k : ℚ) - 2208 * (k : ℚ) ^ 2) * v (k+2) -
      (-2250 - 2328 * (k : ℚ) - 552 * (k : ℚ) ^ 2) * v (k+1)

theorem core_result : ∀ T m B : ℚ⟦X⟧, T ^ 2 = 1 - 2 * X - 3 * X ^ 2 →
    coeff 0 T = 1 →
    2 * X ^ 2 * m = 1 - X - T →
    2 * (1 - 3 * X) * B = 1 - 3 * X + T →
    (∀ n : ℕ, (a n : ℚ) = coeff n m - coeff (1 + n / 2) B) ∧
    (∀ n : ℕ, 8 ≤ n →
      (94 + 109 * (n : ℚ) - (n : ℚ) ^ 2 - 16 * (n : ℚ) ^ 3) * (a n : ℚ) + (-188 - 21 * (n : ℚ) + 158 * (n : ℚ) ^ 2 - 9 * (n : ℚ) ^ 3) * (a (n - 1) : ℚ) +
        (59 * (n : ℚ) - 450 * (n : ℚ) ^ 2 + 139 * (n : ℚ) ^ 3) * (a (n - 2) : ℚ) + (-2250 + 3869 * (n : ℚ) - 1806 * (n : ℚ) ^ 2 + 187 * (n : ℚ) ^ 3) * (a (n - 3) : ℚ) +
        (-4510 + 2947 * (n : ℚ) - 152 * (n : ℚ) ^ 2 - 97 * (n : ℚ) ^ 3) * (a (n - 4) : ℚ) + (4112 - 5779 * (n : ℚ) + 2398 * (n : ℚ) ^ 2 - 311 * (n : ℚ) ^ 3) * (a (n - 5) : ℚ) +
        (13044 - 13083 * (n : ℚ) + 4374 * (n : ℚ) ^ 2 - 459 * (n : ℚ) ^ 3) * (a (n - 6) : ℚ) + (32382 - 26133 * (n : ℚ) + 6498 * (n : ℚ) ^ 2 - 507 * (n : ℚ) ^ 3) * (a (n - 7) : ℚ) +
        (30996 - 18288 * (n : ℚ) + 3429 * (n : ℚ) ^ 2 - 207 * (n : ℚ) ^ 3) * (a (n - 8) : ℚ) = 0) := by
  intro T m B hT hT0 hm hB
  have hq := quad_of T m hT hm
  have hK : (1 - 3 * X) * (1 - 3 * X : ℚ⟦X⟧)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  have form : ∀ n : ℕ, (a n : ℚ) = coeff n m - coeff (1 + n / 2) B := by
    intro n
    have e : ((a n : ℕ) : ℚ) + (cnt PL (n / 2) 0 : ℚ) = (cnt PM n 0 : ℚ) := by
      exact_mod_cast count_eq n
    have h1 : (cnt PM n 0 : ℚ) = coeff n m := by
      have := congrArg (coeff n) (PM_eq m hq 0)
      simpa [Φ] using this
    have hL : Φ PL 0 = (1 - 3 * X : ℚ⟦X⟧)⁻¹ * (1 - X * m) := by
      rw [PL_eq m _ hq hK 0]; ring
    have h2 : (cnt PL (n / 2) 0 : ℚ) = coeff (1 + n / 2) B := by
      rw [B_eq T m B _ hm hB hK, add_comm 1, map_add, coeff_succ_X_mul, ← hL]
      simp [Φ]
    linear_combination e + h1 - h2
  exact ⟨form, parent_rec T m B hT hT0 hm hB (fun n => (a n : ℚ)) form⟩

end OMA.P_oeis_a290265_c2

open OMA.S_oeis_a290265_c2 OMA.P_oeis_a290265_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a290265_c2.main := core_result
