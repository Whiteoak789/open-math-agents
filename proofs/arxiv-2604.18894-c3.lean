import OMAStatements.S_arxiv_2604_18894_c3

namespace OMA.P_arxiv_2604_18894_c3

open OMA.S_arxiv_2604_18894_c3

variable {n : ℕ}

private theorem cast_ne_succ (i : Fin n) : i.castSucc ≠ i.succ := by
  intro h
  have := congrArg Fin.val h
  simp at this

private theorem kl_left (i : Fin n) : kl n i i.castSucc = -1 := by
  simp [kl, cast_ne_succ]

private theorem kl_right (i : Fin n) : kl n i i.succ = 1 := by
  simp [kl, (cast_ne_succ i).symm]

private theorem kl_above (s : Fin n) (t : Fin (n + 1)) (h : s.succ < t) :
    kl n s t = 0 := by
  have h' : s.castSucc < t := by
    change s.val + 1 < t.val at h
    exact Nat.lt_of_succ_lt h
  simp [kl, ne_of_gt h, ne_of_gt h']

private theorem swap_delta (v : Fin (n + 1) → ℝ) (s : Fin n) (t : Fin (n + 1)) :
    v (reflection s t) - v t = (v s.castSucc - v s.succ) * kl n s t := by
  by_cases hl : t = s.castSucc
  · subst t
    simp [reflection, kl_left]
  by_cases hr : t = s.succ
  · subst t
    simp [reflection, kl_right]
  simp [reflection, Equiv.swap_apply_of_ne_of_ne hl hr, kl, hl, hr]

private theorem kl_feasible : Feasible (kl n) := by
  classical
  refine ⟨?_, kl_right, ?_, ?_⟩
  · intro j
    simp [kl, Finset.sum_sub_distrib]
  · intro i j h
    exact kl_above j i.succ (Fin.succ_lt_succ_iff.mpr h)
  · intro s j
    by_cases he : s = j
    · subst s
      refine ⟨fun _ => 0, fun _ => le_rfl, ?_⟩
      intro t
      have h := swap_delta (kl n j) j t
      rw [kl_left, kl_right] at h
      simp only [zero_mul, Finset.sum_const_zero]
      linarith
    let c := kl n j s.castSucc - kl n j s.succ
    have hleft : s.castSucc ≠ j.castSucc := fun h => he (Fin.castSucc_injective _ h)
    have hright : s.succ ≠ j.succ := fun h => he (Fin.succ_injective _ h)
    have hc : 0 ≤ c := by
      simp only [c, kl, if_neg hleft, if_neg hright]
      split <;> split <;> norm_num
    refine ⟨fun k => (if k = j then 2 else 0) + (if k = s then c else 0), ?_, ?_⟩
    · intro k
      exact add_nonneg (by split <;> norm_num) (by split <;> first | exact hc | exact le_rfl)
    · intro t
      have h := swap_delta (kl n j) s t
      simp [add_mul, Finset.sum_add_distrib, ite_mul]
      change kl n j t + kl n j (reflection s t) = 2 * kl n j t + c * kl n s t
      dsimp [c]
      linarith

private theorem kl_trace : traceGram (kl n) = 2 * (n : ℝ) := by
  classical
  have hj (j : Fin n) : ∑ t, (kl n j t) ^ 2 = 2 := by
    calc
      _ = ∑ t : Fin (n + 1),
          ((if t = j.succ then 1 else 0) + (if t = j.castSucc then 1 else 0) : ℝ) := by
        apply Finset.sum_congr rfl
        intro t _
        by_cases hl : t = j.castSucc
        · subst t
          simp [kl_left, cast_ne_succ]
        by_cases hr : t = j.succ
        · subst t
          simp [kl_right, (cast_ne_succ j).symm]
        · simp [kl, hl, hr]
      _ = 2 := by simp [Finset.sum_add_distrib]; norm_num
  unfold traceGram
  simp_rw [hj]
  simp [mul_comm]

/-- The last possible nonzero coordinate reads off the corresponding coefficient. -/
private theorem leading (b : Columns n) (hb : Feasible b) (v : Fin (n + 1) → ℝ)
    (p : Fin n → ℝ) (h : ∀ t, v t = ∑ k, p k * b k t)
    (r : Fin n) (hv : ∀ i : Fin n, r < i → v i.succ = 0) :
    p r = v r.succ := by
  classical
  have aux (d : ℕ) (i : Fin n) (hi : n - i.val = d) (hri : r ≤ i) :
      p i = v i.succ := by
    induction d using Nat.strong_induction_on generalizing i with
    | h d ih =>
      rw [h, Finset.sum_eq_single i]
      · rw [hb.2.1 i, mul_one]
      · intro k _ hki
        rcases lt_or_gt_of_ne hki with hki | hik
        · rw [hb.2.2.1 i k hki, mul_zero]
        · have hd : n - k.val < d := by
            change i.val < k.val at hik
            omega
          rw [ih (n - k.val) hd k rfl (hri.trans hik.le),
            hv k (hri.trans_lt hik), zero_mul]
      · simp
  exact aux _ r rfl le_rfl

/-- Positivity for the preceding reflections puts the earlier coordinates in decreasing order. -/
private theorem adjacent (b : Columns n) (hb : Feasible b) (s j : Fin n)
    (hs : s < j) : b j s.succ ≤ b j s.castSucc := by
  classical
  obtain ⟨p, hp, he⟩ := hb.2.2.2 s j
  let q : Fin n → ℝ := fun k => p k - if k = j then 2 else 0
  let c := b j s.castSucc - b j s.succ
  have h (t : Fin (n + 1)) : c * kl n s t = ∑ k, q k * b k t := by
    calc
      c * kl n s t = b j (reflection s t) - b j t := (swap_delta (b j) s t).symm
      _ = (∑ k, p k * b k t) - 2 * b j t := by linarith [he t]
      _ = ∑ k, q k * b k t := by simp [q, sub_mul, Finset.sum_sub_distrib, ite_mul]
  have hi := leading b hb (fun t => c * kl n s t) q h s
    (fun i hi => by rw [kl_above s i.succ (Fin.succ_lt_succ_iff.mpr hi), mul_zero])
  change q s = c * kl n s s.succ at hi
  rw [kl_right, mul_one] at hi
  have hq : q s = p s := by simp [q, ne_of_lt hs]
  rw [hq] at hi
  have := hp s
  dsimp [c] at hi
  linarith

private theorem earlier (b : Columns n) (hb : Feasible b) (j : Fin n)
    (d a : Fin (n + 1)) (hd : d ≤ j.castSucc) (ha : a ≤ d) : b j d ≤ b j a := by
  induction d using Fin.induction generalizing a with
  | zero =>
    have ha' : a = 0 := le_antisymm ha (Fin.zero_le _)
    subst a
    exact le_rfl
  | succ i ih =>
    by_cases h : a = i.succ
    · subst a
      exact le_rfl
    have hi : i < j := by
      change i.val + 1 ≤ j.val at hd
      exact hd
    have ha' : a ≤ i.castSucc := by
      have hlt := lt_of_le_of_ne ha h
      change a.val < i.val + 1 at hlt
      exact Nat.le_of_lt_succ hlt
    exact (adjacent b hb i j hi).trans (ih a (by exact hi.le) ha')

private theorem nonpositive (b : Columns n) (hb : Feasible b) (j : Fin n) :
    ∀ t : Fin (n + 1), t ≠ j.succ → b j t ≤ 0 := by
  classical
  have hzero : b j 0 ≤ 0 := by
    have aux (d : ℕ) (i : Fin n) (hid : i.val = d) : b i 0 ≤ 0 := by
      induction d using Nat.strong_induction_on generalizing i with
      | h d ih =>
        have hlast : b i i.castSucc < 0 := by
          by_contra! hlast
          have hnonneg (t : Fin (n + 1)) : 0 ≤ b i t := by
            rcases lt_trichotomy t i.succ with ht | ht | ht
            · have ht' : t ≤ i.castSucc := by
                change t.val < i.val + 1 at ht
                exact Nat.le_of_lt_succ ht
              exact hlast.trans (earlier b hb i i.castSucc t le_rfl ht')
            · simpa [ht, hb.2.1 i]
            · obtain ⟨k, rfl⟩ := Fin.exists_succ_eq_of_ne_zero (ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) ht))
              rw [hb.2.2.1 k i (Fin.succ_lt_succ_iff.mp ht)]
          have hone : (1 : ℝ) ≤ ∑ t, b i t := by
            rw [← hb.2.1 i]
            exact Finset.single_le_sum (fun t _ => hnonneg t) (Finset.mem_univ _)
          linarith [hb.1 i]
        by_cases hfirst : i.val = 0
        · have he : i.castSucc = 0 := Fin.ext hfirst
          simpa [he] using hlast.le
        obtain ⟨p, hp, he⟩ := hb.2.2.2 i i
        let v : Fin (n + 1) → ℝ := fun t => b i t + b i (reflection i t)
        have htail (k : Fin n) (hk : i < k) : v k.succ = 0 := by
          have hl : k.succ ≠ i.castSucc := by
            intro heq
            have hval := congrArg Fin.val heq
            change k.val + 1 = i.val at hval
            change i.val < k.val at hk
            omega
          have hr : k.succ ≠ i.succ := ne_of_gt (Fin.succ_lt_succ_iff.mpr hk)
          simp [v, reflection, Equiv.swap_apply_of_ne_of_ne hl hr, hb.2.2.1 k i hk]
        have hdi := leading b hb v p he i htail
        change p i = b i i.succ + b i (reflection i i.succ) at hdi
        rw [hb.2.1 i, reflection, Equiv.swap_apply_right] at hdi
        have hsum : ∑ k ∈ Finset.univ.erase i, p k * b k 0 ≤ 0 := by
          apply Finset.sum_nonpos
          intro k _
          rcases lt_trichotomy k i with hk | rfl | hk
          · have hkd : k.val < d := by simpa [← hid] using hk
            exact mul_nonpos_of_nonneg_of_nonpos (hp k) (ih k.val hkd k rfl)
          · rename_i hmem
            simp at hmem
          · have hp0 := leading b hb v p he k (fun l hl => htail l (hk.trans hl))
            rw [htail k hk] at hp0
            simp [hp0]
        have h0l : (0 : Fin (n + 1)) ≠ i.castSucc := by
          intro heq
          exact hfirst (congrArg Fin.val heq.symm)
        have h0r : (0 : Fin (n + 1)) ≠ i.succ := by
          intro heq
          have hval := congrArg Fin.val heq
          change 0 = i.val + 1 at hval
          omega
        have eval := he 0
        rw [reflection, Equiv.swap_apply_of_ne_of_ne h0l h0r,
          ← Finset.sum_erase_add _ _ (Finset.mem_univ i), hdi] at eval
        have hprod : 0 ≤ (1 - b i i.castSucc) * (-b i 0) := by
          linarith [show (1 - b i i.castSucc) * (-b i 0) = -(∑ k ∈ Finset.univ.erase i,
            p k * b k 0) by linear_combination -eval]
        exact neg_nonneg.mp (nonneg_of_mul_nonneg_right hprod (by linarith))
    exact aux _ j rfl
  intro t ht
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · have ht' : t ≤ j.castSucc := by
      change t.val < j.val + 1 at hlt
      exact Nat.le_of_lt_succ hlt
    exact (earlier b hb j t 0 ht' (Fin.zero_le _)).trans hzero
  · obtain ⟨k, rfl⟩ := Fin.exists_succ_eq_of_ne_zero (ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hgt))
    rw [hb.2.2.1 k j (Fin.succ_lt_succ_iff.mp hgt)]

/-- Each column has squared norm at most two, with equality only for its simple root. -/
private theorem column (b : Columns n) (hb : Feasible b) (j : Fin n) :
    (∑ t, (b j t) ^ 2) ≤ 2 ∧ ((∑ t, (b j t) ^ 2) = 2 → b j = kl n j) := by
  classical
  let S := (Finset.univ : Finset (Fin (n + 1))).erase j.succ
  have hmem (t : Fin (n + 1)) : t ∈ S ↔ t ≠ j.succ := by simp [S]
  have hn t (ht : t ∈ S) : 0 ≤ -b j t := neg_nonneg.mpr (nonpositive b hb j t ((hmem t).mp ht))
  have hsum : ∑ t ∈ S, -b j t = 1 := by
    have h := Finset.sum_erase_add (Finset.univ : Finset (Fin (n + 1))) (b j)
      (Finset.mem_univ j.succ)
    rw [Finset.sum_neg_distrib]
    change (∑ t ∈ S, b j t) + b j j.succ = _ at h
    rw [hb.1 j, hb.2.1 j] at h
    linarith
  have hsq t (ht : t ∈ S) : (b j t) ^ 2 ≤ -b j t := by
    have hu : -b j t ≤ 1 := hsum ▸ Finset.single_le_sum hn ht
    nlinarith [mul_nonneg (hn t ht) (sub_nonneg.mpr hu)]
  have hsplit : (∑ t ∈ S, (b j t) ^ 2) + 1 = ∑ t, (b j t) ^ 2 := by
    simpa [S, hb.2.1 j] using
      (Finset.sum_erase_add (Finset.univ : Finset (Fin (n + 1))) (fun t => (b j t) ^ 2)
        (Finset.mem_univ j.succ))
  constructor
  · linarith [Finset.sum_le_sum hsq]
  intro heq
  have hgap : ∑ t ∈ S, (-b j t - (b j t) ^ 2) = 0 := by
    rw [Finset.sum_sub_distrib, hsum]
    linarith
  have hvalue t (ht : t ∈ S) : b j t = 0 ∨ b j t = -1 := by
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun t ht => sub_nonneg.mpr (hsq t ht))).mp hgap t ht
    have hp : b j t * (b j t + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hp with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  have hlastmem := (hmem j.castSucc).mpr (cast_ne_succ j)
  have hlast : b j j.castSucc = -1 := by
    rcases hvalue j.castSucc hlastmem with hz | hlast
    · have hall (t : Fin (n + 1)) (ht : t ∈ S) : -b j t = 0 := by
        rcases lt_or_gt_of_ne ((hmem t).mp ht) with hlt | hgt
        · have ht' : t ≤ j.castSucc := by
            change t.val < j.val + 1 at hlt
            exact Nat.le_of_lt_succ hlt
          have h := earlier b hb j j.castSucc t le_rfl ht'
          linarith [hn t ht]
        · obtain ⟨k, rfl⟩ := Fin.exists_succ_eq_of_ne_zero (ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hgt))
          rw [hb.2.2.1 k j (Fin.succ_lt_succ_iff.mp hgt), neg_zero]
      have hzsum := Finset.sum_eq_zero hall
      linarith
    · exact hlast
  have hrest : ∑ t ∈ S.erase j.castSucc, -b j t = 0 := by
    have h := Finset.sum_erase_add S (fun t => -b j t) hlastmem
    rw [hsum, hlast] at h
    linarith
  funext t
  by_cases hr : t = j.succ
  · subst t
    rw [hb.2.1 j, kl_right]
  by_cases hl : t = j.castSucc
  · subst t
    rw [hlast, kl_left]
  have ht : t ∈ S.erase j.castSucc :=
    Finset.mem_erase.mpr ⟨hl, (hmem t).mpr hr⟩
  have h := (Finset.sum_eq_zero_iff_of_nonneg
    (fun t ht => hn t (Finset.mem_of_mem_erase ht))).mp hrest t ht
  simp [kl, hr, hl, neg_eq_zero.mp h]

theorem global_max (n : ℕ) :
    Feasible (kl n) ∧ traceGram (kl n) = 2 * (n : ℝ) ∧
      ∀ b, Feasible b → traceGram b ≤ traceGram (kl n) ∧
        (traceGram b = traceGram (kl n) → b = kl n) := by
  classical
  refine ⟨kl_feasible, kl_trace, fun b hb => ⟨?_, ?_⟩⟩
  · rw [kl_trace]
    calc
      traceGram b ≤ ∑ _j : Fin n, (2 : ℝ) := Finset.sum_le_sum (fun j _ => (column b hb j).1)
      _ = _ := by simp [mul_comm]
  · intro heq
    have hg : ∑ j : Fin n, (2 - ∑ t, (b j t) ^ 2) = 0 := by
      rw [Finset.sum_sub_distrib, ← traceGram, heq, kl_trace]
      simp [mul_comm]
    funext j
    apply (column b hb j).2
    have h := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => sub_nonneg.mpr (column b hb j).1)).mp hg j (Finset.mem_univ j)
    linarith

end OMA.P_arxiv_2604_18894_c3

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_18894_c3.main :=
  fun n _ => OMA.P_arxiv_2604_18894_c3.global_max n
