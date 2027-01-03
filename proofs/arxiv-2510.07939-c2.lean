import OMAStatements.S_arxiv_2510_07939_c2

namespace OMA.S_arxiv_2510_07939_c2_Proof

open OMA.S_arxiv_2510_07939_c2

private theorem actV_zero {k : Type*} [CommRing k] (m : ℕ) (c : Fin m → k) :
    actV m 0 c = c := by
  funext r
  unfold actV
  rw [Finset.sum_eq_single r]
  · simp
  · intro i _ hi
    split_ifs with h
    · have hne : r.val - i.val ≠ 0 := by
        intro h0
        apply hi
        exact Fin.ext (by omega)
      simp [hne]
    · rfl
  · simp

private theorem choose_mul_choose_eq (r j i : ℕ) (hij : i ≤ j) (_hjr : j ≤ r) :
    Nat.choose r j * Nat.choose j i = Nat.choose r i * Nat.choose (r - i) (j - i) :=
  Nat.choose_mul hij

private theorem actV_add {k : Type*} [CommRing k] (m : ℕ) (α β : k) (c : Fin m → k) :
    actV m (α + β) c = actV m α (actV m β c) := by
  funext r
  unfold actV
  have hrhs :
      (∑ j : Fin m,
          if j.val ≤ r.val then
            (Nat.choose r.val j.val : k) * (-α) ^ (r.val - j.val) *
              ∑ i : Fin m,
                if i.val ≤ j.val then
                  (Nat.choose j.val i.val : k) * (-β) ^ (j.val - i.val) * c i
                else 0
          else 0) =
      ∑ i : Fin m,
        ∑ j : Fin m,
          if i.val ≤ j.val ∧ j.val ≤ r.val then
            (Nat.choose r.val j.val : k) * (Nat.choose j.val i.val : k) *
              (-α) ^ (r.val - j.val) * (-β) ^ (j.val - i.val) * c i
          else 0 := by
    calc
      (∑ j : Fin m,
          if j.val ≤ r.val then
            (Nat.choose r.val j.val : k) * (-α) ^ (r.val - j.val) *
              ∑ i : Fin m,
                if i.val ≤ j.val then
                  (Nat.choose j.val i.val : k) * (-β) ^ (j.val - i.val) * c i
                else 0
          else 0)
        = ∑ j : Fin m, ∑ i : Fin m,
            if i.val ≤ j.val ∧ j.val ≤ r.val then
              (Nat.choose r.val j.val : k) * (Nat.choose j.val i.val : k) *
                (-α) ^ (r.val - j.val) * (-β) ^ (j.val - i.val) * c i
            else 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hjr : j.val ≤ r.val
          · rw [if_pos hjr, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hij : i.val ≤ j.val
            · rw [if_pos hij, if_pos ⟨hij, hjr⟩]; ring
            · rw [if_neg hij, if_neg (by tauto)]; ring
          · rw [if_neg hjr]
            symm
            refine Finset.sum_eq_zero fun i _ => ?_
            rw [if_neg (by tauto)]
      _ = _ := Finset.sum_comm
  rw [hrhs]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hir : i.val ≤ r.val
  · rw [if_pos hir]
    have hfilt :
        (∑ j : Fin m,
            if i.val ≤ j.val ∧ j.val ≤ r.val then
              (Nat.choose r.val j.val : k) * (Nat.choose j.val i.val : k) *
                (-α) ^ (r.val - j.val) * (-β) ^ (j.val - i.val) * c i
            else 0) =
        ∑ j ∈ (Finset.univ.filter fun j : Fin m => i.val ≤ j.val ∧ j.val ≤ r.val),
          (Nat.choose r.val j.val : k) * (Nat.choose j.val i.val : k) *
            (-α) ^ (r.val - j.val) * (-β) ^ (j.val - i.val) * c i := by
      rw [← Finset.sum_filter]
    rw [hfilt]
    have hbij :
        (∑ j ∈ (Finset.univ.filter fun j : Fin m => i.val ≤ j.val ∧ j.val ≤ r.val),
            (Nat.choose r.val j.val : k) * (Nat.choose j.val i.val : k) *
              (-α) ^ (r.val - j.val) * (-β) ^ (j.val - i.val) * c i) =
        ∑ t ∈ Finset.range (r.val - i.val + 1),
          (Nat.choose r.val i.val : k) *
            ((-β) ^ t * (-α) ^ (r.val - i.val - t) * (Nat.choose (r.val - i.val) t : k)) *
            c i := by
      refine Finset.sum_bij
        (fun j _ => j.val - i.val) ?hi ?hinj ?hsurj ?hval
      · intro j hj
        have h1 := (Finset.mem_filter.mp hj).2
        exact Finset.mem_range.mpr (by omega)
      · intro j1 hj1 j2 hj2 heq
        have h1 := (Finset.mem_filter.mp hj1).2
        have h2 := (Finset.mem_filter.mp hj2).2
        exact Fin.ext (by omega)
      · intro t ht
        have ht' : t ≤ r.val - i.val := by
          have := Finset.mem_range.mp ht; omega
        refine ⟨⟨i.val + t, by omega⟩, ?_, by simp⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        dsimp only
        omega
      · intro j hj
        have h1 := (Finset.mem_filter.mp hj).2
        have hc : (Nat.choose r.val j.val : k) * (Nat.choose j.val i.val : k) =
            (Nat.choose r.val i.val : k) * (Nat.choose (r.val - i.val) (j.val - i.val) : k) := by
          have h := congrArg (Nat.cast (R := k)) (choose_mul_choose_eq r.val j.val i.val h1.1 h1.2)
          push_cast at h
          exact h
        rw [show r.val - i.val - (j.val - i.val) = r.val - j.val by omega, hc]
        ring
    rw [hbij, ← Finset.sum_mul, ← Finset.mul_sum, ← add_pow (-β) (-α) (r.val - i.val)]
    rw [show -β + -α = -(α + β) by ring]
  · rw [if_neg hir]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg (by omega)]

private theorem actTensor_two_eq {k : Type*} [CommRing k] (m : ℕ) (α : k)
    (t : Fin 2 × Fin m → k) (p : Fin 2 × Fin m) :
    actTensor 2 m α t p =
      if p.1.val = 0 then
        ∑ b : Fin m,
          (if b.val ≤ p.2.val then (Nat.choose p.2.val b.val : k) * (-α) ^ (p.2.val - b.val) else 0) *
            t (0, b)
      else
        (-α) * ∑ b : Fin m,
          (if b.val ≤ p.2.val then (Nat.choose p.2.val b.val : k) * (-α) ^ (p.2.val - b.val) else 0) *
            t (0, b) +
        ∑ b : Fin m,
          (if b.val ≤ p.2.val then (Nat.choose p.2.val b.val : k) * (-α) ^ (p.2.val - b.val) else 0) *
            t (1, b) := by
  unfold actTensor
  rw [Fin.sum_univ_two]
  have hp : p.1.val = 0 ∨ p.1.val = 1 := by omega
  rcases hp with h0 | h1
  · simp [h0]
  · simp [h1, Finset.mul_sum, mul_assoc]

private theorem actTensor_embedY {k : Type*} [CommRing k] (m : ℕ) (α : k)
    (b : Fin (m + 1) → k) :
    actTensor 2 m α (embedY m b) = embedY m (actV (m + 1) α b) := by
  funext ⟨q, r⟩
  rw [actTensor_two_eq]
  have hq : q.val = 0 ∨ q.val = 1 := by omega
  rcases hq with h0 | h1
  · simp only [h0, ↓reduceIte, embedY, Fin.val_zero, actV]
    rw [Fin.sum_univ_castSucc]
    have hlast : ¬ (Fin.last m).val ≤ r.val := by
      simp only [Fin.val_last]; omega
    simp only [hlast, ↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Fin.val_castSucc]
    split_ifs with hj
    · rfl
    · ring
  · simp only [h1, one_ne_zero, ↓reduceIte, embedY, Fin.val_zero, Fin.val_one, actV]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.zero_le, ↓reduceIte, Nat.choose_zero_right, Nat.cast_one,
      Nat.sub_zero, one_mul, Fin.val_succ]
    -- Rewrite LHS as sum over Fin m matching the succ decomposition
    have hlhs0 :
        ∑ j : Fin m,
          (if j.val ≤ r.val then (Nat.choose r.val j.val : k) * (-α) ^ (r.val - j.val) else 0) *
            b j.castSucc =
        ∑ j : Fin m,
          (if j.val ≤ r.val then (Nat.choose r.val j.val : k) * (-α) ^ (r.val - j.val) *
            b j.castSucc else 0) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    have hlhs1 :
        ∑ j : Fin m,
          (if j.val ≤ r.val then (Nat.choose r.val j.val : k) * (-α) ^ (r.val - j.val) else 0) *
            b j.succ =
        ∑ j : Fin m,
          (if j.val ≤ r.val then (Nat.choose r.val j.val : k) * (-α) ^ (r.val - j.val) *
            b j.succ else 0) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    rw [show (∑ j : Fin m,
        (if j.val ≤ r.val then (Nat.choose r.val j.val : k) * (-α) ^ (r.val - j.val) else 0) *
          b ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) =
        ∑ j : Fin m,
          if j.val ≤ r.val then (Nat.choose r.val j.val : k) * (-α) ^ (r.val - j.val) *
            b j.castSucc else 0 from hlhs0,
        show (∑ j : Fin m,
        (if j.val ≤ r.val then (Nat.choose r.val j.val : k) * (-α) ^ (r.val - j.val) else 0) *
          b ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) =
        ∑ j : Fin m,
          if j.val ≤ r.val then (Nat.choose r.val j.val : k) * (-α) ^ (r.val - j.val) *
            b j.succ else 0 from hlhs1, Finset.mul_sum]
    have hsplit :
        (∑ j : Fin m,
          (-α) * (if j.val ≤ r.val then (Nat.choose r.val j.val : k) * (-α) ^ (r.val - j.val) *
            b j.castSucc else 0)) =
        (-α) ^ (r.val + 1) * b 0 +
        ∑ j : Fin (m - 1),
          (if j.val + 1 ≤ r.val then
            (Nat.choose r.val (j.val + 1) : k) * (-α) ^ (r.val - j.val) *
              b ⟨j.val + 1, by omega⟩
          else 0) := by
      cases m with
      | zero => exact Fin.elim0 r
      | succ m' =>
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, Nat.zero_le, ↓reduceIte, Nat.choose_zero_right, Nat.cast_one,
          Nat.sub_zero, one_mul, Fin.castSucc_zero, Fin.val_succ]
        congr 1
        · rw [← mul_assoc, ← pow_succ']
        · refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs with h
          · have hpow : (-α) * (-α) ^ (r.val - (j.val + 1)) = (-α) ^ (r.val - j.val) := by
              rw [← pow_succ', show r.val - (j.val + 1) + 1 = r.val - j.val by omega]
            calc
              (-α) * ((Nat.choose r.val (j.val + 1) : k) * (-α) ^ (r.val - (j.val + 1)) *
                  b j.succ.castSucc)
                = (Nat.choose r.val (j.val + 1) : k) * ((-α) * (-α) ^ (r.val - (j.val + 1))) *
                  b j.succ.castSucc := by ring
              _ = _ := by rw [hpow]; rfl
          · ring
    have hsplit2 :
        (∑ j : Fin m,
          if j.val ≤ r.val then (Nat.choose r.val j.val : k) * (-α) ^ (r.val - j.val) *
            b j.succ else 0) =
        (∑ j : Fin (m - 1),
          if j.val ≤ r.val then (Nat.choose r.val j.val : k) * (-α) ^ (r.val - j.val) *
            b ⟨j.val + 1, by omega⟩ else 0) +
        (if m - 1 ≤ r.val then (Nat.choose r.val (m - 1) : k) * (-α) ^ (r.val - (m - 1)) *
          b ⟨m, Nat.lt_succ_self m⟩ else 0) := by
      cases m with
      | zero => exact Fin.elim0 r
      | succ m' =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel]
        rfl
    have hsplit_rhs :
        (∑ j : Fin m,
          if j.val + 1 ≤ r.val + 1 then
            (Nat.choose (r.val + 1) (j.val + 1) : k) * (-α) ^ (r.val + 1 - (j.val + 1)) *
              b j.succ
          else 0) =
        (∑ j : Fin (m - 1),
          if j.val ≤ r.val then
            (Nat.choose (r.val + 1) (j.val + 1) : k) * (-α) ^ (r.val - j.val) *
              b ⟨j.val + 1, by omega⟩
          else 0) +
        (if m - 1 ≤ r.val then
          (Nat.choose (r.val + 1) m : k) * (-α) ^ (r.val - (m - 1)) *
            b ⟨m, Nat.lt_succ_self m⟩
        else 0) := by
      cases m with
      | zero => exact Fin.elim0 r
      | succ m' =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel,
          Nat.add_le_add_iff_right, Nat.add_sub_add_right]
        rfl
    rw [hsplit, hsplit2, hsplit_rhs]
    have hmid :
        (∑ j : Fin (m - 1),
          if j.val + 1 ≤ r.val then
            (Nat.choose r.val (j.val + 1) : k) * (-α) ^ (r.val - j.val) *
              b ⟨j.val + 1, by omega⟩
          else 0) +
        (∑ j : Fin (m - 1),
          if j.val ≤ r.val then (Nat.choose r.val j.val : k) * (-α) ^ (r.val - j.val) *
            b ⟨j.val + 1, by omega⟩ else 0) =
        ∑ j : Fin (m - 1),
          if j.val ≤ r.val then
            (Nat.choose (r.val + 1) (j.val + 1) : k) * (-α) ^ (r.val - j.val) *
              b ⟨j.val + 1, by omega⟩
          else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hjr : j.val ≤ r.val
      · rw [if_pos hjr, if_pos hjr]
        by_cases hjr' : j.val + 1 ≤ r.val
        · rw [if_pos hjr', Nat.choose_succ_succ r.val j.val]
          push_cast
          ring
        · have heq : j.val = r.val := by omega
          rw [if_neg hjr', zero_add]
          congr 2
          rw [heq, Nat.choose_self, Nat.choose_self]
      · rw [if_neg hjr, if_neg (by omega), if_neg hjr, add_zero]
    have hend :
        (if m - 1 ≤ r.val then (Nat.choose r.val (m - 1) : k) * (-α) ^ (r.val - (m - 1)) *
          b ⟨m, Nat.lt_succ_self m⟩ else 0) =
        (if m - 1 ≤ r.val then (Nat.choose (r.val + 1) m : k) * (-α) ^ (r.val - (m - 1)) *
          b ⟨m, Nat.lt_succ_self m⟩ else 0) := by
      split_ifs with hm
      · have heq : r.val = m - 1 := by omega
        have hm1 : m - 1 + 1 = m := by omega
        congr 2
        rw [heq, hm1, Nat.choose_self, Nat.choose_self]
      · rfl
    calc
      ((-α) ^ (r.val + 1) * b 0 +
          ∑ j : Fin (m - 1),
            if j.val + 1 ≤ r.val then
              (Nat.choose r.val (j.val + 1) : k) * (-α) ^ (r.val - j.val) *
                b ⟨j.val + 1, by omega⟩
            else 0) +
        ((∑ j : Fin (m - 1),
            if j.val ≤ r.val then (Nat.choose r.val j.val : k) * (-α) ^ (r.val - j.val) *
              b ⟨j.val + 1, by omega⟩ else 0) +
          if m - 1 ≤ r.val then (Nat.choose r.val (m - 1) : k) * (-α) ^ (r.val - (m - 1)) *
            b ⟨m, Nat.lt_succ_self m⟩ else 0)
        = (-α) ^ (r.val + 1) * b 0 +
          (((∑ j : Fin (m - 1),
              if j.val + 1 ≤ r.val then
                (Nat.choose r.val (j.val + 1) : k) * (-α) ^ (r.val - j.val) *
                  b ⟨j.val + 1, by omega⟩
              else 0) +
            ∑ j : Fin (m - 1),
              if j.val ≤ r.val then (Nat.choose r.val j.val : k) * (-α) ^ (r.val - j.val) *
                b ⟨j.val + 1, by omega⟩ else 0) +
          if m - 1 ≤ r.val then (Nat.choose r.val (m - 1) : k) * (-α) ^ (r.val - (m - 1)) *
            b ⟨m, Nat.lt_succ_self m⟩ else 0) := by ring
      _ = _ := by rw [hmid, hend]

private theorem mul_choose_pred (r i : ℕ) (hi : i ≤ r) :
    r * Nat.choose (r - 1) i = (r - i) * Nat.choose r i := by
  cases r with
  | zero => simp
  | succ r' =>
    have h := Nat.add_one_mul_choose_eq r' i
    -- h : (r' + 1) * C(r', i) = C(r' + 1, i + 1) * (i + 1)
    have h2 := Nat.choose_succ_right_eq (r' + 1) i
    -- h2 : C(r' + 1, i + 1) * (i + 1) = C(r' + 1, i) * (r' + 1 - i)
    simp only [Nat.add_sub_cancel]
    linarith

private theorem choose_mul_succ (r i : ℕ) :
    Nat.choose r (i + 1) * (i + 1) = r * Nat.choose (r - 1) i := by
  cases r with
  | zero => simp
  | succ r' =>
    have h := Nat.add_one_mul_choose_eq r' i
    simp only [Nat.add_sub_cancel]
    linarith

private theorem actTensor_embedX_row0 {k : Type*} [CommRing k] (m : ℕ) (α : k)
    (a : Fin (m - 1) → k) (r : Fin m) :
    ∑ b : Fin m,
      (if b.val ≤ r.val then (Nat.choose r.val b.val : k) * (-α) ^ (r.val - b.val) else 0) *
        embedX m a (0, b) =
    embedX m (actV (m - 1) α a) (0, r) := by
  cases m with
  | zero => exact Fin.elim0 r
  | succ m' =>
    rw [Fin.sum_univ_succ]
    simp only [Nat.add_sub_cancel, embedX, Fin.val_zero, ↓reduceIte, Nat.not_le_of_gt Nat.zero_lt_one,
      ↓reduceDIte, mul_zero, zero_add, Fin.val_succ, Nat.le_add_left,
      Nat.add_sub_cancel, actV]
    by_cases hr : 1 ≤ r.val
    · rw [dif_pos hr, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i.val ≤ r.val - 1
      · have hi' : i.val + 1 ≤ r.val := by omega
        rw [if_pos hi', if_pos hi]
        have hc : (Nat.choose r.val (i.val + 1) : k) * ((i.val + 1 : ℕ) : k) =
            (r.val : k) * (Nat.choose (r.val - 1) i.val : k) := by
          have h := congrArg (Nat.cast (R := k)) (choose_mul_succ r.val i.val)
          rw [Nat.cast_mul, Nat.cast_mul] at h
          exact h
        have hsub : r.val - (i.val + 1) = r.val - 1 - i.val := by omega
        rw [hsub]
        calc
          (Nat.choose r.val (i.val + 1) : k) * (-α) ^ (r.val - 1 - i.val) *
              (((i.val + 1 : ℕ) : k) * a i)
            = ((Nat.choose r.val (i.val + 1) : k) * ((i.val + 1 : ℕ) : k)) *
              (-α) ^ (r.val - 1 - i.val) * a i := by ring
          _ = (r.val : k) * ((Nat.choose (r.val - 1) i.val : k) *
              (-α) ^ (r.val - 1 - i.val) * a i) := by rw [hc]; ring
      · have hi' : ¬ i.val + 1 ≤ r.val := by omega
        rw [if_neg hi', if_neg hi]; ring
    · rw [dif_neg hr]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [if_neg (by omega)]; ring

private theorem actTensor_embedX {k : Type*} [CommRing k] (m : ℕ) (α : k)
    (a : Fin (m - 1) → k) :
    actTensor 2 m α (embedX m a) = embedX m (actV (m - 1) α a) := by
  funext ⟨q, r⟩
  rw [actTensor_two_eq]
  have hq : q.val = 0 ∨ q.val = 1 := by omega
  rcases hq with h0 | h1
  · have hq0 : q = 0 := Fin.ext h0
    rw [hq0]
    simp only [Fin.val_zero, ↓reduceIte]
    exact actTensor_embedX_row0 m α a r
  · have hq1 : q = 1 := Fin.ext h1
    rw [hq1]
    simp only [Fin.val_one, one_ne_zero, ↓reduceIte]
    rw [actTensor_embedX_row0 m α a r]
    cases m with
    | zero => exact Fin.elim0 r
    | succ m' =>
      rw [Fin.sum_univ_castSucc]
      simp only [Nat.add_sub_cancel, embedX, Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte,
        Fin.val_castSucc, Fin.isLt, ↓reduceDIte, Fin.val_last, lt_self_iff_false,
        mul_zero, add_zero, actV]
      have hterm1 :
          (-α) * (if h : 1 ≤ r.val then
            (r.val : k) * ∑ i : Fin m',
              if i.val ≤ r.val - 1 then
                (Nat.choose (r.val - 1) i.val : k) * (-α) ^ (r.val - 1 - i.val) * a i
              else 0
          else 0) =
          ∑ i : Fin m',
            if i.val < r.val then
              (r.val : k) * (Nat.choose (r.val - 1) i.val : k) *
                (-α) ^ (r.val - i.val) * a i
            else 0 := by
        by_cases hr : 1 ≤ r.val
        · rw [dif_pos hr, mul_left_comm, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi : i.val < r.val
          · have hi' : i.val ≤ r.val - 1 := by omega
            rw [if_pos hi', if_pos hi]
            have hpow : (-α) * (-α) ^ (r.val - 1 - i.val) = (-α) ^ (r.val - i.val) := by
              rw [← pow_succ', show r.val - 1 - i.val + 1 = r.val - i.val by omega]
            calc
              (r.val : k) * ((-α) * ((Nat.choose (r.val - 1) i.val : k) *
                  (-α) ^ (r.val - 1 - i.val) * a i))
                = (r.val : k) * (Nat.choose (r.val - 1) i.val : k) *
                  ((-α) * (-α) ^ (r.val - 1 - i.val)) * a i := by ring
              _ = _ := by rw [hpow]
          · have hi' : ¬ i.val ≤ r.val - 1 := by omega
            rw [if_neg hi', if_neg hi]; ring
        · rw [dif_neg hr, mul_zero]
          symm
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [if_neg (by omega)]
      refine (congrArg (· + _) hterm1).trans ?_
      rw [← Finset.sum_add_distrib]
      by_cases hrm : r.val < m'
      · rw [dif_pos hrm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hai : a ⟨i.val, by omega⟩ = a i := congrArg a (Fin.ext rfl)
        by_cases hi : i.val ≤ r.val
        · by_cases hilt : i.val < r.val
          · rw [if_pos hilt, if_pos hi, if_pos hi]
            have hc : (r.val : k) * (Nat.choose (r.val - 1) i.val : k) =
                ((r.val : k) - (i.val : k)) * (Nat.choose r.val i.val : k) := by
              have hnat := mul_choose_pred r.val i.val hi
              have hsub : ((r.val - i.val : ℕ) : k) = (r.val : k) - (i.val : k) :=
                Nat.cast_sub hi
              have hc' : (r.val : k) * (Nat.choose (r.val - 1) i.val : k) =
                  ((r.val - i.val : ℕ) : k) * (Nat.choose r.val i.val : k) := by
                have h := congrArg (Nat.cast (R := k)) hnat
                rw [Nat.cast_mul, Nat.cast_mul] at h
                exact h
              rw [hc', hsub]
            rw [hc, hai]
            push_cast
            ring
          · have heq : i.val = r.val := by omega
            rw [if_neg hilt, zero_add, if_pos hi, if_pos hi, hai]
            rw [show ((i.val + 1 : ℕ) : k) = ((r.val + 1 : ℕ) : k) by rw [heq]]
            ring
        · rw [if_neg (by omega), if_neg hi, if_neg hi]; ring
      · have hreq : r.val = m' := by omega
        rw [dif_neg hrm]
        refine Finset.sum_eq_zero fun i _ => ?_
        have hai : a ⟨i.val, by omega⟩ = a i := congrArg a (Fin.ext rfl)
        have hilt : i.val < r.val := by omega
        have hi : i.val ≤ r.val := by omega
        rw [if_pos hilt, if_pos hi]
        have hc : (r.val : k) * (Nat.choose (r.val - 1) i.val : k) =
            ((r.val : k) - (i.val : k)) * (Nat.choose r.val i.val : k) := by
          have hnat := mul_choose_pred r.val i.val hi
          have hsub : ((r.val - i.val : ℕ) : k) = (r.val : k) - (i.val : k) :=
            Nat.cast_sub hi
          have hc' : (r.val : k) * (Nat.choose (r.val - 1) i.val : k) =
              ((r.val - i.val : ℕ) : k) * (Nat.choose r.val i.val : k) := by
            have h := congrArg (Nat.cast (R := k)) hnat
            rw [Nat.cast_mul, Nat.cast_mul] at h
            exact h
          rw [hc', hsub]
        rw [hc, hai, hreq]
        push_cast
        ring

private theorem embedX_diff {k : Type*} [CommRing k] (m : ℕ) (a : Fin (m - 1) → k)
    (r : Fin (m - 1)) :
    embedX m a (0, ⟨r.val + 1, by omega⟩) - embedX m a (1, ⟨r.val, by omega⟩) =
    (m : k) * a r := by
  unfold embedX
  simp only [Fin.val_zero, ↓reduceIte, Nat.le_add_left, ↓reduceDIte, Nat.add_sub_cancel,
    Fin.val_one, one_ne_zero, r.isLt]
  push_cast
  ring

private theorem embedY_diff {k : Type*} [CommRing k] (m : ℕ) (b : Fin (m + 1) → k)
    (r : Fin (m - 1)) :
    embedY m b (0, ⟨r.val + 1, by omega⟩) - embedY m b (1, ⟨r.val, by omega⟩) = 0 := by
  unfold embedY
  simp

private noncomputable def tensorEquiv {k : Type*} [Field k] (m : ℕ) (hm : 2 ≤ m)
    (hmk : (m : k) ≠ 0) :
    (Fin 2 × Fin m → k) ≃ₗ[k] (Fin (m - 1) → k) × (Fin (m + 1) → k) :=
  let projX : (Fin 2 × Fin m → k) → (Fin (m - 1) → k) :=
    fun t r => (m : k)⁻¹ * (t (0, ⟨r.val + 1, by omega⟩) - t (1, ⟨r.val, by omega⟩))
  let projY : (Fin 2 × Fin m → k) → (Fin (m + 1) → k) :=
    fun t j =>
      if hj : j.val < m then
        t (0, ⟨j.val, hj⟩) - embedX m (projX t) (0, ⟨j.val, hj⟩)
      else
        t (1, ⟨m - 1, by omega⟩) - embedX m (projX t) (1, ⟨m - 1, by omega⟩)
  { toFun := fun t => (projX t, projY t)
    invFun := fun p => embedX m p.1 + embedY m p.2
    map_add' := fun t₁ t₂ => by
      have hX : projX (t₁ + t₂) = projX t₁ + projX t₂ := by
        funext r
        simp only [projX, Pi.add_apply]
        ring
      have hEX : ∀ q, embedX m (projX (t₁ + t₂)) q =
          embedX m (projX t₁) q + embedX m (projX t₂) q := by
        intro q
        rw [hX]
        unfold embedX
        simp only [Pi.add_apply]
        split_ifs <;> ring
      ext j
      · exact congrFun hX j
      · simp only [projY, Prod.snd_add, Pi.add_apply, hEX]
        split_ifs <;> ring
    map_smul' := fun c t => by
      have hX : projX (c • t) = c • projX t := by
        funext r
        simp only [projX, Pi.smul_apply, smul_eq_mul]
        ring
      have hEX : ∀ q, embedX m (projX (c • t)) q = c * embedX m (projX t) q := by
        intro q
        rw [hX]
        unfold embedX
        simp only [Pi.smul_apply, smul_eq_mul]
        split_ifs <;> ring
      ext j
      · exact congrFun hX j
      · simp only [projY, Prod.smul_snd, RingHom.id_apply, Pi.smul_apply,
          smul_eq_mul, hEX]
        split_ifs <;> ring
    left_inv := fun t => by
      funext ⟨q, r⟩
      have hq : q.val = 0 ∨ q.val = 1 := by omega
      rcases hq with h0 | h1
      · have hq0 : q = 0 := Fin.ext h0
        rw [hq0]
        simp only [Pi.add_apply, embedY, Fin.val_zero, ↓reduceIte, projY, r.isLt, ↓reduceDIte]
        ring
      · have hq1 : q = 1 := Fin.ext h1
        rw [hq1]
        simp only [Pi.add_apply, embedY, Fin.val_one, one_ne_zero, ↓reduceIte, projY]
        by_cases hlt : r.val < m - 1
        · have hlt' : r.val + 1 < m := by omega
          rw [dif_pos hlt']
          have hdiff := embedX_diff m (projX t) ⟨r.val, hlt⟩
          have hval : (m : k) * projX t ⟨r.val, hlt⟩ =
              t (0, ⟨r.val + 1, hlt'⟩) - t (1, ⟨r.val, r.isLt⟩) := by
            simp only [projX, ← mul_assoc, mul_inv_cancel₀ hmk, one_mul]
          have hsub : embedX m (projX t) (1, r) - embedX m (projX t) (0, ⟨r.val + 1, hlt'⟩) =
              -(t (0, ⟨r.val + 1, hlt'⟩) - t (1, ⟨r.val, r.isLt⟩)) := by
            have hr_eq : (⟨r.val, r.isLt⟩ : Fin m) = r := Fin.ext rfl
            rw [← hval, ← hdiff, hr_eq]
            ring
          calc
            embedX m (projX t) (1, r) +
                (t (0, ⟨r.val + 1, hlt'⟩) - embedX m (projX t) (0, ⟨r.val + 1, hlt'⟩))
              = t (0, ⟨r.val + 1, hlt'⟩) +
                (embedX m (projX t) (1, r) - embedX m (projX t) (0, ⟨r.val + 1, hlt'⟩)) := by ring
            _ = t (1, r) := by
                have hr_eq : (⟨r.val, r.isLt⟩ : Fin m) = r := Fin.ext rfl
                rw [hsub, hr_eq]; ring
        · have hnot : ¬ r.val + 1 < m := by omega
          rw [dif_neg hnot]
          have hreq : (⟨m - 1, by omega⟩ : Fin m) = r := Fin.ext (by dsimp; omega)
          rw [hreq]
          ring
    right_inv := fun ⟨a, b⟩ => by
      have hX : projX (embedX m a + embedY m b) = a := by
        funext r
        simp only [projX, Pi.add_apply]
        have hx := embedX_diff m a r
        have hy := embedY_diff m b r
        calc
          (m : k)⁻¹ *
              ((embedX m a (0, ⟨r.val + 1, by omega⟩) + embedY m b (0, ⟨r.val + 1, by omega⟩)) -
               (embedX m a (1, ⟨r.val, by omega⟩) + embedY m b (1, ⟨r.val, by omega⟩)))
            = (m : k)⁻¹ *
              ((embedX m a (0, ⟨r.val + 1, by omega⟩) - embedX m a (1, ⟨r.val, by omega⟩)) +
               (embedY m b (0, ⟨r.val + 1, by omega⟩) - embedY m b (1, ⟨r.val, by omega⟩))) := by
                ring
          _ = (m : k)⁻¹ * ((m : k) * a r + 0) := by rw [hx, hy]
          _ = a r := by rw [add_zero, ← mul_assoc, inv_mul_cancel₀ hmk, one_mul]
      ext j
      · exact congrFun hX j
      · simp only [projY, hX, Pi.add_apply]
        split_ifs with hj
        · simp [embedY]
        · have hjm : j.val = m := by omega
          have hjeq : (⟨m - 1 + 1, by omega⟩ : Fin (m + 1)) = j := Fin.ext (by dsimp; omega)
          simp [embedY, hjeq] }

private theorem actTensor_add {k : Type*} [CommRing k] (r m : ℕ) (α : k)
    (t₁ t₂ : Fin r × Fin m → k) :
    actTensor r m α (t₁ + t₂) = actTensor r m α t₁ + actTensor r m α t₂ := by
  funext p
  simp only [actTensor, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem tensorEquiv_equivariant {k : Type*} [Field k] (m : ℕ) (hm : 2 ≤ m)
    (hmk : (m : k) ≠ 0) (α : k) (t : Fin 2 × Fin m → k) :
    tensorEquiv m hm hmk (actTensor 2 m α t) =
      actProd (m - 1) (m + 1) α (tensorEquiv m hm hmk t) := by
  set e := tensorEquiv m hm hmk
  have hsymm : ∀ x, actTensor 2 m α (e.symm x) = e.symm (actProd (m - 1) (m + 1) α x) := by
    rintro ⟨a, b⟩
    change actTensor 2 m α (embedX m a + embedY m b) =
      embedX m (actV (m - 1) α a) + embedY m (actV (m + 1) α b)
    rw [actTensor_add, actTensor_embedX, actTensor_embedY]
  have h := hsymm (e t)
  rw [e.symm_apply_apply] at h
  have h2 := congrArg e h
  rwa [e.apply_symm_apply] at h2

private theorem obstruction_subset {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p]
    (a : Fin (p - 1) → k) :
    ∃ b : Fin (p + 1) → k, embedX (k := k) p a = embedY (k := k) p b := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp0 : (p : k) = 0 := CharP.cast_eq_zero k p
  let b : Fin (p + 1) → k := fun j =>
    if h1 : 1 ≤ j.val then
      if h2 : j.val < p then
        (j.val : k) * a ⟨j.val - 1, by omega⟩
      else 0
    else 0
  refine ⟨b, ?_⟩
  funext ⟨q, r⟩
  have hq : q.val = 0 ∨ q.val = 1 := by omega
  rcases hq with h0 | h1
  · simp only [embedX, embedY, h0, ↓reduceIte, b, r.isLt, ↓reduceDIte]
  · simp only [embedX, embedY, h1, one_ne_zero, ↓reduceIte, b, Nat.le_add_left, ↓reduceDIte,
      Nat.add_sub_cancel]
    by_cases hlt : r.val < p - 1
    · have hlt' : r.val + 1 < p := by omega
      rw [dif_pos hlt, dif_pos hlt', hp0, sub_zero]
    · have hnot : ¬ r.val + 1 < p := by omega
      rw [dif_neg hlt, dif_neg hnot]

private def actTensor3_curry {k : Type*} [Field k] {m m₁ m₂ : ℕ}
    (e : (Fin 2 × Fin m → k) ≃ₗ[k] (Fin m₁ → k) × (Fin m₂ → k)) :
    (Fin 2 × Fin 2 × Fin m → k) ≃ₗ[k]
      (Fin 2 × Fin m₁ → k) × (Fin 2 × Fin m₂ → k) where
  toFun t :=
    (fun ⟨q, i⟩ => (e (fun p => t (q, p))).1 i,
     fun ⟨q, i⟩ => (e (fun p => t (q, p))).2 i)
  invFun x := fun ⟨q, p⟩ => e.symm (fun i => x.1 (q, i), fun i => x.2 (q, i)) p
  map_add' t₁ t₂ := by
    ext ⟨q, i⟩
    · change (e ((fun p => t₁ (q, p)) + (fun p => t₂ (q, p)))).1 i = _
      rw [e.map_add]; rfl
    · change (e ((fun p => t₁ (q, p)) + (fun p => t₂ (q, p)))).2 i = _
      rw [e.map_add]; rfl
  map_smul' c t := by
    ext ⟨q, i⟩
    · change (e (c • fun p => t (q, p))).1 i = _
      rw [e.map_smul]; rfl
    · change (e (c • fun p => t (q, p))).2 i = _
      rw [e.map_smul]; rfl
  left_inv t := by
    funext ⟨q, p⟩
    change e.symm (e (fun p' => t (q, p'))) p = t (q, p)
    rw [e.symm_apply_apply]
  right_inv x := by
    ext ⟨q, i⟩
    · change (e (e.symm (fun i' => x.1 (q, i'), fun i' => x.2 (q, i')))).1 i = x.1 (q, i)
      rw [e.apply_symm_apply]
    · change (e (e.symm (fun i' => x.1 (q, i'), fun i' => x.2 (q, i')))).2 i = x.2 (q, i)
      rw [e.apply_symm_apply]

private theorem actTensor3_curry_equivariant {k : Type*} [Field k] {m m₁ m₂ : ℕ}
    (e : (Fin 2 × Fin m → k) ≃ₗ[k] (Fin m₁ → k) × (Fin m₂ → k))
    (α : k)
    (he : ∀ t, e (actTensor 2 m α t) = actProd m₁ m₂ α (e t))
    (t : Fin 2 × Fin 2 × Fin m → k) :
    actTensor3_curry e (actTensor3 2 2 m α t) =
      (actTensor 2 m₁ α (actTensor3_curry e t).1,
       actTensor 2 m₂ α (actTensor3_curry e t).2) := by
  have hslice : ∀ q : Fin 2,
      (fun p : Fin 2 × Fin m => actTensor3 2 2 m α t (q, p)) =
      ∑ a : Fin 2,
        (if a.val ≤ q.val then (Nat.choose q.val a.val : k) * (-α) ^ (q.val - a.val) else 0) •
          actTensor 2 m α (fun p => t (a, p)) := by
    intro q
    funext ⟨b, c⟩
    unfold actTensor3 actTensor
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun b' _ => ?_
    refine Finset.sum_congr rfl fun c' _ => ?_
    ring
  have hfst : ∀ q : Fin 2, ∀ i : Fin m₁,
      (e (fun p => actTensor3 2 2 m α t (q, p))).1 i =
      actTensor 2 m₁ α (actTensor3_curry e t).1 (q, i) := by
    intro q i
    rw [hslice q, map_sum, Prod.fst_sum, Finset.sum_apply]
    have hlhs :
        (∑ a : Fin 2,
          (e ((if a.val ≤ q.val then (Nat.choose q.val a.val : k) * (-α) ^ (q.val - a.val) else 0) •
            actTensor 2 m α (fun p => t (a, p)))).1 i) =
        ∑ a : Fin 2,
          (if a.val ≤ q.val then (Nat.choose q.val a.val : k) * (-α) ^ (q.val - a.val) else 0) *
            actV m₁ α (e (fun p => t (a, p))).1 i := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [e.map_smul, he]
      rfl
    rw [hlhs]
    unfold actTensor actV actTensor3_curry
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  have hsnd : ∀ q : Fin 2, ∀ i : Fin m₂,
      (e (fun p => actTensor3 2 2 m α t (q, p))).2 i =
      actTensor 2 m₂ α (actTensor3_curry e t).2 (q, i) := by
    intro q i
    rw [hslice q, map_sum, Prod.snd_sum, Finset.sum_apply]
    have hlhs :
        (∑ a : Fin 2,
          (e ((if a.val ≤ q.val then (Nat.choose q.val a.val : k) * (-α) ^ (q.val - a.val) else 0) •
            actTensor 2 m α (fun p => t (a, p)))).2 i) =
        ∑ a : Fin 2,
          (if a.val ≤ q.val then (Nat.choose q.val a.val : k) * (-α) ^ (q.val - a.val) else 0) *
            actV m₂ α (e (fun p => t (a, p))).2 i := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [e.map_smul, he]
      rfl
    rw [hlhs]
    unfold actTensor actV actTensor3_curry
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  ext ⟨q, i⟩
  · exact hfst q i
  · exact hsnd q i

private def prodAssoc4 {k : Type*} [CommRing k] (a b c d : ℕ) :
    (((Fin a → k) × (Fin b → k)) × ((Fin c → k) × (Fin d → k))) ≃ₗ[k]
      ((Fin a → k) × (Fin b → k) × (Fin c → k) × (Fin d → k)) where
  toFun x := (x.1.1, x.1.2, x.2.1, x.2.2)
  invFun y := ((y.1, y.2.1), (y.2.2.1, y.2.2.2))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

private theorem cast_ne_zero_of_not_dvd {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p]
    {n : ℕ} (h : ¬ p ∣ n) : (n : k) ≠ 0 := by
  intro h0
  exact h ((CharP.cast_eq_zero_iff k p n).mp h0)

end OMA.S_arxiv_2510_07939_c2_Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_07939_c2.main := by
  open OMA.S_arxiv_2510_07939_c2 OMA.S_arxiv_2510_07939_c2_Proof in
  intro p _ k _ _ G
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun m c => actV_zero m c
  · exact fun m α β c => actV_add m α β c
  · intro m hm hndvd
    have hmk : (m : k) ≠ 0 := cast_ne_zero_of_not_dvd hndvd
    refine ⟨tensorEquiv m hm hmk, ?_⟩
    intro α _ t
    exact tensorEquiv_equivariant m hm hmk α t
  · intro a
    exact obstruction_subset (p := p) (k := k) a
  · intro α _ a
    exact actTensor_embedX p α a
  · intro α _ b
    exact actTensor_embedY p α b
  · intro m hm hndvd0 hndvd1 hndvd2
    have hmk : (m : k) ≠ 0 := cast_ne_zero_of_not_dvd hndvd0
    have hmk1 : ((m - 1 : ℕ) : k) ≠ 0 := cast_ne_zero_of_not_dvd hndvd1
    have hmk2 : ((m + 1 : ℕ) : k) ≠ 0 := cast_ne_zero_of_not_dvd hndvd2
    let e0 := tensorEquiv (k := k) m (by omega) hmk
    let e1 := tensorEquiv (k := k) (m - 1) (by omega) hmk1
    let e2 := tensorEquiv (k := k) (m + 1) (by omega) hmk2
    -- Align Fin (m - 1 - 1) with Fin (m - 2) and Fin (m - 1 + 1) with Fin m
    have hm_sub : m - 1 - 1 = m - 2 := by omega
    have hm_add : m - 1 + 1 = m := by omega
    let castSub : (Fin (m - 1 - 1) → k) ≃ₗ[k] (Fin (m - 2) → k) :=
      LinearEquiv.funCongrLeft k k (finCongr hm_sub.symm)
    let castAdd : (Fin (m - 1 + 1) → k) ≃ₗ[k] (Fin m → k) :=
      LinearEquiv.funCongrLeft k k (finCongr hm_add.symm)
    let e1' : (Fin 2 × Fin (m - 1) → k) ≃ₗ[k] (Fin (m - 2) → k) × (Fin m → k) :=
      e1.trans (castSub.prodCongr castAdd)
    let castSub2 : (Fin (m + 1 - 1) → k) ≃ₗ[k] (Fin m → k) :=
      LinearEquiv.funCongrLeft k k (finCongr (Nat.add_sub_cancel m 1).symm)
    let e2' : (Fin 2 × Fin (m + 1) → k) ≃ₗ[k] (Fin m → k) × (Fin (m + 2) → k) :=
      e2.trans (castSub2.prodCongr (LinearEquiv.refl k _))
    let E := (actTensor3_curry e0).trans
      ((e1'.prodCongr e2').trans
        (prodAssoc4 (m - 2) m m (m + 2)))
    refine ⟨E, ?_⟩
    intro α _ t
    have he0 : ∀ s, e0 (actTensor 2 m α s) = actProd (m - 1) (m + 1) α (e0 s) :=
      tensorEquiv_equivariant m (by omega) hmk α
    have he1 : ∀ s, e1 (actTensor 2 (m - 1) α s) =
        actProd (m - 1 - 1) (m - 1 + 1) α (e1 s) :=
      tensorEquiv_equivariant (m - 1) (by omega) hmk1 α
    have he2 : ∀ s, e2 (actTensor 2 (m + 1) α s) =
      actProd (m + 1 - 1) (m + 2) α (e2 s) :=
      tensorEquiv_equivariant (m + 1) (by omega) hmk2 α
    have hcastV : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (c : Fin n₁ → k),
        LinearEquiv.funCongrLeft k k (finCongr h.symm) (actV n₁ α c) =
          actV n₂ α (LinearEquiv.funCongrLeft k k (finCongr h.symm) c) := by
      intro n₁ n₂ h c
      subst h
      rfl
    have hcurry := actTensor3_curry_equivariant e0 α he0 t
    change prodAssoc4 (m - 2) m m (m + 2)
      ((e1'.prodCongr e2') (actTensor3_curry e0 (actTensor3 2 2 m α t))) =
      actProd4 (m - 2) m m (m + 2) α
        (prodAssoc4 (m - 2) m m (m + 2) ((e1'.prodCongr e2') (actTensor3_curry e0 t)))
    rw [hcurry]
    dsimp only [LinearEquiv.prodCongr_apply, Prod.map_apply, prodAssoc4, LinearEquiv.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk, actProd4, e1', e2', LinearEquiv.trans_apply,
      LinearEquiv.refl_apply]
    rw [he1, he2]
    dsimp only [actProd]
    rw [hcastV hm_sub, hcastV hm_add, hcastV (Nat.add_sub_cancel m 1)]
