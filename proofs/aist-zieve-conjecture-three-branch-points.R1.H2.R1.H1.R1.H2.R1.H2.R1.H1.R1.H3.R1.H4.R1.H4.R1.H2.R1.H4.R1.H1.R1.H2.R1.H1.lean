import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1

-- Proof for aist-zieve-conjecture-three-branch-points.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H1
-- Credit: @pokemonlover1234

/-!
# Universal F3-A High-Regime Closer (Leaf H1)

Decodes the postfix-encoded 4-constructor `S5Op` stacks into valid `S5Item` lists
and invokes `s5_originA_hi_regime_close` to construct the realizing permutation triple.
-/

namespace OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1

open Equiv Equiv.Perm
open Multiset (replicate)
open OMA.S_aist_zieve_conjecture_three_branch_points





private lemma multiset_count_map_eq_card_filter {α β : Type*} [DecidableEq β]
    (s : Multiset α) (f : α → β) (k : β) :
    (s.map f).count k = (s.filter (fun a => f a = k)).card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    by_cases h : f a = k
    · simp [h, ih]
    · simp [h, Ne.symm h, ih]



private lemma multiset_div_gcd {s : Multiset ℕ} {g : ℕ} (_hg : 0 < g) (hdvd : ∀ x ∈ s, g ∣ x) :
    (s.map (· / g)).map (g * ·) = s ∧ (s.map (· / g)).sum * g = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have ha : g ∣ a := hdvd a (Multiset.mem_cons_self _ _)
    have ht := ih (fun x hx => hdvd x (Multiset.mem_cons_of_mem hx))
    refine ⟨?_, ?_⟩
    · simp only [Multiset.map_cons, ht.1, Nat.mul_div_cancel' ha]
    · simp only [Multiset.map_cons, Multiset.sum_cons, Nat.add_mul, ht.2, Nat.div_mul_cancel ha]



private lemma multiset_min_exists {s : Multiset ℕ} (hs : s ≠ 0) :
    ∃ x ∈ s, ∀ y ∈ s, x ≤ y := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hs
  | cons a t ih =>
    by_cases ht : t = 0
    · subst ht; exact ⟨a, by simp, fun y hy => by simp at hy; omega⟩
    · rcases ih ht with ⟨m, hm, hmin⟩
      by_cases ham : a ≤ m
      · refine ⟨a, Multiset.mem_cons_self _ _, fun y hy => ?_⟩
        rcases Multiset.mem_cons.mp hy with rfl | hyt
        · exact le_rfl
        · exact le_trans ham (hmin y hyt)
      · refine ⟨m, Multiset.mem_cons_of_mem hm, fun y hy => ?_⟩
        rcases Multiset.mem_cons.mp hy with rfl | hyt
        · omega
        · exact hmin y hyt



private lemma multiset_max_exists {s : Multiset ℕ} (hs : s ≠ 0) :
    ∃ x ∈ s, ∀ y ∈ s, y ≤ x := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hs
  | cons a t ih =>
    by_cases ht : t = 0
    · subst ht; exact ⟨a, by simp, fun y hy => by simp at hy; omega⟩
    · rcases ih ht with ⟨m, hm, hmax⟩
      by_cases hma : m ≤ a
      · refine ⟨a, Multiset.mem_cons_self _ _, fun y hy => ?_⟩
        rcases Multiset.mem_cons.mp hy with rfl | hyt
        · exact le_rfl
        · exact le_trans (hmax y hyt) hma
      · refine ⟨m, Multiset.mem_cons_of_mem hm, fun y hy => ?_⟩
        rcases Multiset.mem_cons.mp hy with rfl | hyt
        · omega
        · exact hmax y hyt



private lemma multiset_sum_ge_mul_card {s : Multiset ℕ} {m : ℕ} (h : ∀ x ∈ s, m ≤ x) :
    s.card * m ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have ha := h a (Multiset.mem_cons_self _ _)
    have ht := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
    simp only [Multiset.card_cons, Multiset.sum_cons, Nat.add_mul, one_mul]; omega



private lemma multiset_gcd_pos {s : Multiset ℕ} (hs : s ≠ 0) (hpos : ∀ x ∈ s, 0 < x) :
    0 < s.gcd := by
  rcases Multiset.exists_mem_of_ne_zero hs with ⟨x, hx⟩
  by_contra h0
  have hg0 : s.gcd = 0 := by omega
  have hx0 : x = 0 := by
    have := Multiset.gcd_dvd hx
    rw [hg0] at this; exact zero_dvd_iff.mp this
  exact (hpos x hx).ne' hx0



private lemma multiset_min_le_gap {d : ℕ} {b c : Multiset ℕ} {x : ℕ}
    (hb2 : 2 ≤ b.card) (hc2 : 2 ≤ c.card)
    (hbsum : b.sum = d) (hcsum : c.sum = d) (hle : b.card + c.card - 1 ≤ d)
    (hxb : ∀ y ∈ b, x ≤ y) (hxc : ∀ y ∈ c, x ≤ y) :
    x ≤ d + 2 - (b.card + c.card) := by
  have h1 : b.card * x ≤ d := hbsum ▸ multiset_sum_ge_mul_card hxb
  have h2 : c.card * x ≤ d := hcsum ▸ multiset_sum_ge_mul_card hxc
  have h3 : (b.card + c.card) * x ≤ 2 * d := by rw [Nat.add_mul]; omega
  set u := b.card + c.card
  set f := d + 2 - u
  have hu4 : 4 ≤ u := by omega
  have hf1 : 1 ≤ f := by omega
  have hd_eq : d = u + f - 2 := by omega
  by_contra hgt
  have hxf : f + 1 ≤ x := by omega
  have hmul : u * (f + 1) ≤ u * x := Nat.mul_le_mul_left u hxf
  have hbound2 : u * (f + 1) + 4 ≤ 2 * u + 2 * f := by omega
  zify at hu4 hf1 hbound2
  nlinarith



private lemma multiset_gcd_eq_one_of_mem_one {s : Multiset ℕ} (h1 : 1 ∈ s) : s.gcd = 1 :=
  Nat.eq_one_of_dvd_one (Multiset.gcd_dvd h1)



private lemma erase_mem_swap {s : Multiset ℕ} {a b : ℕ} (ha : a ∈ s) (hb : b ∈ s.erase a) :
    a ∈ s.erase b := by
  by_cases hab : a = b
  · subst hab; exact hb
  · exact (Multiset.mem_erase_of_ne hab).mpr ha



private lemma multiset_coe_cons_eq {α : Type*} (a : α) (l : List α) :
    ((a :: l : List α) : Multiset α) = a ::ₘ (l : Multiset α) := rfl



private lemma list_length_mul_le_sum {L : List ℕ} {a : ℕ} (h : ∀ x ∈ L, a ≤ x) :
    L.length * a ≤ L.sum := by
  induction L with
  | nil => simp
  | cons x t ih =>
    have hx := h x List.mem_cons_self
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp [Nat.succ_mul]; omega



private noncomputable def orbSet {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
    Finset α := by
  classical
  exact Finset.univ.filter (fun x => p.SameCycle a x)



private noncomputable def oL {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) : ℕ :=
  (orbSet p a).card



private lemma mem_orbSet {α : Type*} [Fintype α] [DecidableEq α] {p : Perm α} {a x : α} :
    x ∈ orbSet p a ↔ p.SameCycle a x := by
  classical
  simp [orbSet]



private lemma self_mem_orbSet {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
    a ∈ orbSet p a :=
  mem_orbSet.mpr (SameCycle.refl p a)



private lemma orbSet_eq_of_sameCycle {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a b : α} (h : p.SameCycle a b) : orbSet p a = orbSet p b := by
  ext x
  simp only [mem_orbSet]
  exact ⟨fun hx => h.symm.trans hx, fun hx => h.trans hx⟩



private lemma orbSet_disjoint {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a b : α} (h : ¬ p.SameCycle a b) : Disjoint (orbSet p a) (orbSet p b) := by
  rw [Finset.disjoint_left]
  intro x ha hb
  exact h ((mem_orbSet.mp ha).trans (mem_orbSet.mp hb).symm)



private lemma orbSet_eq_singleton {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a : α} (h : p a = a) : orbSet p a = {a} := by
  ext x
  simp only [mem_orbSet, Finset.mem_singleton]
  exact ⟨fun hx => (hx.eq_of_left h).symm, fun hx => hx ▸ SameCycle.refl p a⟩



private lemma orbSet_eq_support_cycleOf {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a : α} (h : p a ≠ a) : orbSet p a = (p.cycleOf a).support := by
  classical
  ext x
  rw [mem_orbSet, mem_support_cycleOf_iff]
  exact ⟨fun hx => ⟨hx, mem_support.mpr h⟩, fun ⟨hx, _⟩ => hx⟩



private lemma oL_pos {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
    0 < oL p a :=
  Finset.card_pos.mpr ⟨a, self_mem_orbSet p a⟩



private lemma oL_eq_one_iff {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
    oL p a = 1 ↔ p a = a := by
  classical
  constructor
  · intro h1
    by_contra hne
    have hcyc : (p.cycleOf a).IsCycle := isCycle_cycleOf p hne
    have h2 : 2 ≤ (p.cycleOf a).support.card := hcyc.two_le_card_support
    rw [← orbSet_eq_support_cycleOf hne] at h2
    change 2 ≤ oL p a at h2
    omega
  · intro h
    simp [oL, orbSet_eq_singleton h]



private lemma oL_eq_card_cycleOf {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a : α} (h : p a ≠ a) : oL p a = (p.cycleOf a).support.card := by
  simp [oL, orbSet_eq_support_cycleOf h]



private lemma oL_of_sameCycle {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a b : α} (h : p.SameCycle a b) : oL p a = oL p b := by
  simp [oL, orbSet_eq_of_sameCycle h]



private lemma oL_inv {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
    oL p⁻¹ a = oL p a := by
  have horb : orbSet p⁻¹ a = orbSet p a := by
    ext x
    simp only [mem_orbSet]
    exact ⟨fun ⟨k, hk⟩ => ⟨-k, by simpa [zpow_neg] using hk⟩,
      fun ⟨k, hk⟩ => ⟨-k, by simpa [zpow_neg] using hk⟩⟩
  simp [oL, horb]



private lemma cycleType_sum_le {d : ℕ} (p : Perm (Fin d)) : p.cycleType.sum ≤ d := by
  rw [sum_cycleType]
  simpa using Finset.card_le_univ p.support



private lemma perm_apply_inv {α : Type*} (p : Perm α) (x : α) : p (p⁻¹ x) = x :=
  p.apply_symm_apply x



private lemma perm_inv_apply {α : Type*} (p : Perm α) (x : α) : p⁻¹ (p x) = x :=
  p.symm_apply_apply x



private lemma sameCycle_of_nat_pow {α : Type*} {p : Perm α} {a b : α} {k : ℕ}
    (hk : (p ^ k) a = b) : p.SameCycle a b :=
  ⟨(k : ℤ), by simpa [zpow_natCast] using hk⟩



private lemma sameCycle_inv_iff {α : Type*} (p : Perm α) (a b : α) :
    p⁻¹.SameCycle a b ↔ p.SameCycle a b :=
  ⟨fun ⟨k, hk⟩ => ⟨-k, by simpa [zpow_neg] using hk⟩,
   fun ⟨k, hk⟩ => ⟨-k, by simpa [zpow_neg] using hk⟩⟩



private lemma sameCycle_swap_mul {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
    ∀ x : α, (swap a b * p).SameCycle a x ↔ p.SameCycle a x ∨ p.SameCycle b x := by
  classical
  let q : Perm α := swap a b * p
  have hstep : ∀ u : α, ∀ n : ℕ, (∀ k < n, (p ^ k) u ≠ p⁻¹ a ∧ (p ^ k) u ≠ p⁻¹ b) →
      (q ^ n) u = (p ^ n) u := by
    intro u n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hr
      have ihn : (q ^ n) u = (p ^ n) u := ih (fun k hk => hr k (Nat.lt_succ_of_lt hk))
      rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ihn]
      have hna : p ((p ^ n) u) ≠ a := by
        intro h
        have := congrArg (fun z => p⁻¹ z) h
        rw [perm_inv_apply p] at this
        exact (hr n (Nat.lt_succ_self n)).1 this
      have hnb : p ((p ^ n) u) ≠ b := by
        intro h
        have := congrArg (fun z => p⁻¹ z) h
        rw [perm_inv_apply p] at this
        exact (hr n (Nat.lt_succ_self n)).2 this
      change swap a b (p ((p ^ n) u)) = p ((p ^ n) u)
      exact swap_apply_of_ne_of_ne hna hnb
  have hqa : ∀ y, p.SameCycle a y → q.SameCycle a y := by
    intro y hy
    obtain ⟨m, hm⟩ := hy.exists_nat_pow_eq
    have hex : ∃ n : ℕ, (p ^ n) a = y := ⟨m, hm⟩
    let n := Nat.find hex
    have hn : (p ^ n) a = y := Nat.find_spec hex
    have hr : ∀ k < n, (p ^ k) a ≠ p⁻¹ a ∧ (p ^ k) a ≠ p⁻¹ b := by
      intro k hk
      refine ⟨?_, ?_⟩
      · intro h
        have h1 : (p ^ (k + 1)) a = a := by rw [pow_succ', Perm.mul_apply, h, perm_apply_inv p]
        have hlt : n - (k + 1) < n := by omega
        have h2 : (p ^ (n - (k + 1))) a = y := by
          have h3 : (p ^ (n - (k + 1))) ((p ^ (k + 1)) a) = (p ^ n) a := by
            rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega)]
          rw [h1, hn] at h3
          exact h3
        exact Nat.find_min hex hlt h2
      · intro h
        apply hab
        have h1 : (p ^ (k + 1)) a = b := by rw [pow_succ', Perm.mul_apply, h, perm_apply_inv p]
        exact sameCycle_of_nat_pow h1
    exact sameCycle_of_nat_pow (by rw [hstep a n hr, hn])
  have hqab : q.SameCycle a b := by
    have hp : p.SameCycle a (p⁻¹ a) := ⟨-1, by simp⟩
    have h1 : q.SameCycle a (p⁻¹ a) := hqa (p⁻¹ a) hp
    have h2 : q (p⁻¹ a) = b := by
      change swap a b (p (p⁻¹ a)) = b
      rw [perm_apply_inv p, swap_apply_left]
    exact h1.trans ⟨1, by simpa using h2⟩
  have hqb : ∀ y, p.SameCycle b y → q.SameCycle b y := by
    intro y hy
    obtain ⟨m, hm⟩ := hy.exists_nat_pow_eq
    have hex : ∃ n : ℕ, (p ^ n) b = y := ⟨m, hm⟩
    let n := Nat.find hex
    have hn : (p ^ n) b = y := Nat.find_spec hex
    have hr : ∀ k < n, (p ^ k) b ≠ p⁻¹ a ∧ (p ^ k) b ≠ p⁻¹ b := by
      intro k hk
      refine ⟨?_, ?_⟩
      · intro h
        apply hab
        have h1 : (p ^ (k + 1)) b = a := by rw [pow_succ', Perm.mul_apply, h, perm_apply_inv p]
        exact (sameCycle_of_nat_pow h1).symm
      · intro h
        have h1 : (p ^ (k + 1)) b = b := by rw [pow_succ', Perm.mul_apply, h, perm_apply_inv p]
        have hlt : n - (k + 1) < n := by omega
        have h2 : (p ^ (n - (k + 1))) b = y := by
          have h3 : (p ^ (n - (k + 1))) ((p ^ (k + 1)) b) = (p ^ n) b := by
            rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega)]
          rw [h1, hn] at h3
          exact h3
        exact Nat.find_min hex hlt h2
    exact sameCycle_of_nat_pow (by rw [hstep b n hr, hn])
  have hclosed : ∀ u, (p.SameCycle a u ∨ p.SameCycle b u) →
      (p.SameCycle a (q u) ∨ p.SameCycle b (q u)) := by
    intro u hu
    change p.SameCycle a (swap a b (p u)) ∨ p.SameCycle b (swap a b (p u))
    by_cases h1 : p u = a
    · rw [h1, swap_apply_left]; exact Or.inr (SameCycle.refl p b)
    · by_cases h2 : p u = b
      · rw [h2, swap_apply_right]; exact Or.inl (SameCycle.refl p a)
      · rw [swap_apply_of_ne_of_ne h1 h2]
        rcases hu with ha | hb
        · exact Or.inl (sameCycle_apply_right.mpr ha)
        · exact Or.inr (sameCycle_apply_right.mpr hb)
  have hpow : ∀ n : ℕ, p.SameCycle a ((q ^ n) a) ∨ p.SameCycle b ((q ^ n) a) := by
    intro n
    induction n with
    | zero => exact Or.inl (SameCycle.refl p a)
    | succ n ih => rw [pow_succ', Perm.mul_apply]; exact hclosed _ ih
  intro x
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := hx.exists_nat_pow_eq
    rw [← hn]
    exact hpow n
  · intro hx
    rcases hx with ha | hb
    · exact hqa x ha
    · exact hqab.trans (hqb x hb)



private lemma sameCycle_swap_mul_other {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b x y : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
    (swap a b * p).SameCycle x y ↔ p.SameCycle x y := by
  have hfix : ∀ z, p.SameCycle x z → (swap a b * p) z = p z := by
    intro z hz
    change swap a b (p z) = p z
    apply swap_apply_of_ne_of_ne
    · intro h; exact ha (h ▸ sameCycle_apply_right.mpr hz).symm
    · intro h; exact hb (h ▸ sameCycle_apply_right.mpr hz).symm
  have hpow : ∀ k : ℕ, ((swap a b * p) ^ k) x = (p ^ k) x := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih]
      exact hfix _ (sameCycle_of_nat_pow rfl)
  constructor
  · intro hq
    obtain ⟨n, hn⟩ := hq.exists_nat_pow_eq
    rw [hpow n] at hn
    exact sameCycle_of_nat_pow hn
  · intro hp
    obtain ⟨n, hn⟩ := hp.exists_nat_pow_eq
    exact sameCycle_of_nat_pow (by rw [hpow n, hn])



private lemma sameCycle_mul_swap {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
    ∀ x : α, (p * swap a b).SameCycle a x ↔ p.SameCycle a x ∨ p.SameCycle b x := by
  intro x
  have hconj : p * swap a b = p * (swap a b * p) * p⁻¹ := by group
  rw [hconj]
  have h1 : (p * (swap a b * p) * p⁻¹).SameCycle a x ↔
      (swap a b * p).SameCycle (p⁻¹ a) (p⁻¹ x) := by
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have := congrArg (fun z => p⁻¹ z) hk
      rw [conj_zpow] at this
      simpa using this
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [conj_zpow]
      change p (((swap a b * p) ^ k) (p⁻¹ a)) = x
      rw [hk, perm_apply_inv p]
  rw [h1]
  have hpa : (swap a b * p).SameCycle a (p⁻¹ a) :=
    (sameCycle_swap_mul p hab (p⁻¹ a)).mpr (Or.inl ⟨-1, by simp⟩)
  have h2 : (swap a b * p).SameCycle (p⁻¹ a) (p⁻¹ x) ↔ (swap a b * p).SameCycle a (p⁻¹ x) :=
    ⟨fun h => hpa.trans h, fun h => hpa.symm.trans h⟩
  rw [h2, sameCycle_swap_mul p hab (p⁻¹ x)]
  simp [sameCycle_symm_apply_right]



private lemma sameCycle_mul_swap_other {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b x y : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
    (p * swap a b).SameCycle x y ↔ p.SameCycle x y := by
  have hconj : p * swap a b = p * (swap a b * p) * p⁻¹ := by group
  rw [hconj]
  have h1 : (p * (swap a b * p) * p⁻¹).SameCycle x y ↔
      (swap a b * p).SameCycle (p⁻¹ x) (p⁻¹ y) := by
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have := congrArg (fun z => p⁻¹ z) hk
      rw [conj_zpow] at this
      simpa using this
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [conj_zpow]
      change p (((swap a b * p) ^ k) (p⁻¹ x)) = y
      rw [hk, perm_apply_inv p]
  rw [h1]
  have ha' : ¬ p.SameCycle a (p⁻¹ x) := fun h => ha (sameCycle_symm_apply_right.mp h)
  have hb' : ¬ p.SameCycle b (p⁻¹ x) := fun h => hb (sameCycle_symm_apply_right.mp h)
  rw [sameCycle_swap_mul_other p ha' hb']
  exact ⟨fun h => by
      have := sameCycle_apply_left.mpr (sameCycle_apply_right.mpr h)
      simpa using this,
    fun h => sameCycle_symm_apply_left.mpr (sameCycle_symm_apply_right.mpr h)⟩



private lemma oL_swap_mul_left {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
    oL (swap a b * p) a = oL p a + oL p b := by
  have horb : orbSet (swap a b * p) a = orbSet p a ∪ orbSet p b := by
    ext x
    simp only [mem_orbSet, Finset.mem_union]
    exact sameCycle_swap_mul p hab x
  simp only [oL, horb, Finset.card_union_of_disjoint (orbSet_disjoint hab)]



private lemma oL_mul_swap_left {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
    oL (p * swap a b) a = oL p a + oL p b := by
  have horb : orbSet (p * swap a b) a = orbSet p a ∪ orbSet p b := by
    ext x
    simp only [mem_orbSet, Finset.mem_union]
    exact sameCycle_mul_swap p hab x
  simp only [oL, horb, Finset.card_union_of_disjoint (orbSet_disjoint hab)]



private lemma oL_swap_mul_other {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b x : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
    oL (swap a b * p) x = oL p x := by
  have horb : orbSet (swap a b * p) x = orbSet p x := by
    ext y
    simp only [mem_orbSet]
    exact sameCycle_swap_mul_other p ha hb
  simp [oL, horb]



private lemma oL_mul_swap_other {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b x : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
    oL (p * swap a b) x = oL p x := by
  have horb : orbSet (p * swap a b) x = orbSet p x := by
    ext y
    simp only [mem_orbSet]
    exact sameCycle_mul_swap_other p ha hb
  simp [oL, horb]



private def ext0 {m : ℕ} (p : Perm (Fin m)) : Perm (Fin (m + 1)) where
  toFun := Fin.cases 0 (fun i => (p i).succ)
  invFun := Fin.cases 0 (fun i => (p⁻¹ i).succ)
  left_inv := Fin.cases rfl (fun i => by simp)
  right_inv := Fin.cases rfl (fun i => by simp)



private lemma ext0_zero {m : ℕ} (p : Perm (Fin m)) : ext0 p 0 = 0 := rfl



private lemma ext0_succ {m : ℕ} (p : Perm (Fin m)) (i : Fin m) :
    ext0 p i.succ = (p i).succ := rfl



private lemma ext0_one {m : ℕ} : ext0 (1 : Perm (Fin m)) = 1 := by
  ext x; exact Fin.cases rfl (fun _ => rfl) x



private lemma ext0_mul {m : ℕ} (p q : Perm (Fin m)) : ext0 (p * q) = ext0 p * ext0 q := by
  ext x; exact Fin.cases rfl (fun _ => rfl) x



private lemma ext0_pow {m : ℕ} (p : Perm (Fin m)) (k : ℕ) :
    ext0 (p ^ k) = (ext0 p) ^ k := by
  induction k with
  | zero => exact ext0_one
  | succ k ih => rw [pow_succ, pow_succ, ext0_mul, ih]



private lemma ext0_sameCycle_succ {m : ℕ} (p : Perm (Fin m)) (i j : Fin m) :
    (ext0 p).SameCycle i.succ j.succ ↔ p.SameCycle i j := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    rw [← ext0_pow, ext0_succ] at hk
    exact sameCycle_of_nat_pow (Fin.succ_injective _ hk)
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    exact sameCycle_of_nat_pow (by rw [← ext0_pow, ext0_succ, hk])



private lemma ext0_not_sameCycle_zero {m : ℕ} (p : Perm (Fin m)) (i : Fin m) :
    ¬ (ext0 p).SameCycle i.succ 0 := by
  intro h
  have := h.symm.eq_of_left (ext0_zero p)
  exact Fin.succ_ne_zero i this.symm



private lemma ext0_sameCycle_iff {m : ℕ} (p : Perm (Fin m)) (a b : Fin m) :
    (ext0 p).SameCycle a.succ b.succ ↔ p.SameCycle a b := by
  have hinv : (ext0 p)⁻¹ = ext0 p⁻¹ := by
    apply Equiv.ext; intro v
    refine Fin.cases ?_ (fun i => ?_) v
    · rw [Perm.inv_eq_iff_eq]; simp [ext0_zero]
    · rw [Perm.inv_eq_iff_eq]; simp [ext0_succ]
  have hpow : ∀ n : ℤ, (ext0 p ^ n) a.succ = ((p ^ n) a).succ := by
    intro n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by ring, zpow_add, zpow_one, Perm.mul_apply, ih,
        ext0_succ, zpow_add, zpow_one, Perm.mul_apply]
    | pred n ih =>
      rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply, ih,
        hinv, ext0_succ, zpow_add, zpow_neg_one, Perm.mul_apply]
  constructor
  · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩; rw [hpow] at hk; exact Fin.succ_injective _ hk
  · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩; rw [hpow, hk]



private lemma ext0_oL_zero {m : ℕ} (p : Perm (Fin m)) : oL (ext0 p) 0 = 1 :=
  (oL_eq_one_iff (ext0 p) 0).mpr (ext0_zero p)



private lemma ext0_oL_succ {m : ℕ} (p : Perm (Fin m)) (i : Fin m) :
    oL (ext0 p) i.succ = oL p i := by
  have hbij : orbSet (ext0 p) i.succ = (orbSet p i).image Fin.succ := by
    ext x
    refine Fin.cases ?_ (fun j => ?_) x
    · simp [mem_orbSet, ext0_not_sameCycle_zero]
    · simp only [mem_orbSet, Finset.mem_image, ext0_sameCycle_succ, Fin.succ_inj]
      exact ⟨fun h => ⟨j, h, rfl⟩, fun ⟨k, hk, hkj⟩ => hkj ▸ hk⟩
  simp only [oL, hbij, Finset.card_image_of_injective _ (Fin.succ_injective m)]



private lemma ext0_cycleType {m : ℕ} (p : Perm (Fin m)) :
    (ext0 p).cycleType = p.cycleType := by
  let f : Fin m ≃ {x : Fin (m + 1) // x ≠ 0} :=
    { toFun := fun i => ⟨i.succ, Fin.succ_ne_zero i⟩
      invFun := fun x => x.1.pred x.2
      left_inv := fun i => Fin.pred_succ i
      right_inv := fun x => Subtype.ext (Fin.succ_pred x.1 x.2) }
  have h : ext0 p = p.extendDomain f := by
    apply Equiv.ext
    intro x
    refine Fin.cases ?_ (fun i => ?_) x
    · rw [ext0_zero]
      symm
      exact Equiv.Perm.extendDomain_apply_not_subtype p f (b := (0 : Fin (m + 1))) (by simp)
    · rw [ext0_succ]
      symm
      exact Equiv.Perm.extendDomain_apply_image p f i
  rw [h, Equiv.Perm.cycleType_extendDomain f]



private lemma sameCycle_mul_swap_zero_iff {m : ℕ} (p : Perm (Fin m)) (u a b : Fin m) :
    (ext0 p * swap u.succ (0 : Fin (m + 1))).SameCycle a.succ b.succ ↔ p.SameCycle a b := by
  let t : Perm (Fin (m + 1)) := swap u.succ 0
  let q : Perm (Fin (m + 1)) := ext0 p * t
  have hq0 : q 0 = (p u).succ := by simp [q, t, ext0_succ]
  have hqu : q u.succ = 0 := by simp [q, t, ext0_zero]
  have hqne : ∀ i : Fin m, i ≠ u → q i.succ = (p i).succ := by
    intro i hi
    have hne : i.succ ≠ u.succ := fun h => hi (Fin.succ_injective _ h)
    simp [q, t, swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero i), ext0_succ]
  have hstep : ∀ i : Fin m, q.SameCycle i.succ (p i).succ := by
    intro i
    by_cases hi : i = u
    · rw [hi]
      refine ⟨(2 : ℕ), ?_⟩
      rw [zpow_natCast, sq, Perm.mul_apply, hqu, hq0]
    · exact ⟨1, by simp [hqne i hi]⟩
  constructor
  · intro h
    by_contra hne
    have hinv : ∀ v : Fin (m + 1),
        (v = 0 → p.SameCycle a u) →
        (∀ i : Fin m, v = i.succ → p.SameCycle a i) →
        (q v = 0 → p.SameCycle a u) ∧ (∀ j : Fin m, q v = j.succ → p.SameCycle a j) := by
      intro v
      refine Fin.cases ?_ (fun i => ?_) v
      · intro h0 _
        have hau : p.SameCycle a u := h0 rfl
        rw [hq0]
        exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
          fun j hj => by rw [← Fin.succ_injective _ hj]; exact hau.trans ⟨1, rfl⟩⟩
      · intro _ hs
        have hai : p.SameCycle a i := hs i rfl
        by_cases hi : i = u
        · rw [hi, hqu]
          exact ⟨fun _ => hi ▸ hai, fun j hj => absurd hj.symm (Fin.succ_ne_zero j)⟩
        · rw [hqne i hi]
          exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
            fun j hj => by rw [← Fin.succ_injective _ hj]; exact hai.trans ⟨1, rfl⟩⟩
    have hinv_back : ∀ v : Fin (m + 1),
        (v = 0 → p.SameCycle a u) →
        (∀ i : Fin m, v = i.succ → p.SameCycle a i) →
        (q⁻¹ v = 0 → p.SameCycle a u) ∧ (∀ j : Fin m, q⁻¹ v = j.succ → p.SameCycle a j) := by
      have hqinv0 : q⁻¹ 0 = u.succ := by rw [Perm.inv_eq_iff_eq]; exact hqu.symm
      have hqinvpu : q⁻¹ (p u).succ = 0 := by rw [Perm.inv_eq_iff_eq]; exact hq0.symm
      intro v
      refine Fin.cases ?_ (fun i => ?_) v
      · intro h0 _
        rw [hqinv0]
        exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
          fun j hj => by rw [← Fin.succ_injective _ hj]; exact h0 rfl⟩
      · intro _ hs
        have hai : p.SameCycle a i := hs i rfl
        by_cases hi : i = p u
        · subst hi; rw [hqinvpu]
          exact ⟨fun _ => hai.trans ⟨-1, by simp⟩, fun j hj => absurd hj.symm (Fin.succ_ne_zero j)⟩
        · have hne' : p⁻¹ i ≠ u := fun heq => hi (by rw [← heq]; simp)
          have hqinv : q⁻¹ i.succ = (p⁻¹ i).succ := by
            rw [Perm.inv_eq_iff_eq]; rw [hqne (p⁻¹ i) hne']; simp
          rw [hqinv]
          exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
            fun j hj => by rw [← Fin.succ_injective _ hj]; exact hai.trans ⟨-1, rfl⟩⟩
    rcases h with ⟨k, hk⟩
    have hpred : ∀ n : ℤ,
        ((q ^ n) a.succ = 0 → p.SameCycle a u) ∧
        (∀ j : Fin m, (q ^ n) a.succ = j.succ → p.SameCycle a j) := by
      intro n
      induction n using Int.induction_on with
      | zero =>
        simp only [zpow_zero, Perm.coe_one, id_eq]
        exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
          fun j hj => by rw [Fin.succ_injective _ hj]⟩
      | succ n ih =>
        rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by ring, zpow_add, zpow_one, Perm.mul_apply]
        exact hinv _ ih.1 ih.2
      | pred n ih =>
        rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply]
        exact hinv_back _ ih.1 ih.2
    exact hne ((hpred k).2 b hk)
  · rintro ⟨k, hk⟩
    have hpow : ∀ n : ℤ, q.SameCycle a.succ ((p ^ n) a).succ := by
      intro n
      induction n using Int.induction_on with
      | zero => simpa using SameCycle.refl q a.succ
      | succ n ih =>
        rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by ring, zpow_add, zpow_one, Perm.mul_apply]
        exact ih.trans (hstep ((p ^ (n : ℤ)) a))
      | pred n ih =>
        rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply]
        have hs := hstep (p⁻¹ ((p ^ (-(n : ℤ))) a))
        rw [perm_apply_inv] at hs
        exact ih.trans hs.symm
    have := hpow k
    rwa [hk] at this



private lemma sameCycle_swap_zero_mul_iff {m : ℕ} (p : Perm (Fin m)) (u a b : Fin m) :
    (swap u.succ (0 : Fin (m + 1)) * ext0 p).SameCycle a.succ b.succ ↔ p.SameCycle a b := by
  have hinv_eq : (swap u.succ (0 : Fin (m + 1)) * ext0 p)⁻¹ = ext0 p⁻¹ * swap u.succ 0 := by
    rw [mul_inv_rev, swap_inv]
    congr 1
  rw [← sameCycle_inv_iff, hinv_eq, sameCycle_mul_swap_zero_iff, sameCycle_inv_iff]



private lemma fullCycleType_conj {d : ℕ} (p q : Perm (Fin d)) :
    fullCycleType (q * p * q⁻¹) = fullCycleType p := by
  simp [fullCycleType]



private lemma fullCycleType_inv {d : ℕ} (p : Perm (Fin d)) :
    fullCycleType p⁻¹ = fullCycleType p := by
  simp [fullCycleType]



private lemma realizable_cast {d d' : ℕ} (h : d = d') {a b c : Multiset ℕ}
    (hr : ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z) :
    ∃ x y z : Perm (Fin d'),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  subst h
  exact hr



private lemma transitive_iff_yz {d : ℕ} {x y z : Perm (Fin d)} (hxyz : x * y * z = 1) :
    Transitive x y z ↔ ∀ i j : Fin d, ∃ g ∈ Subgroup.closure ({y, z} : Set (Perm (Fin d))), g i = j := by
  have heq : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) =
      Subgroup.closure ({y, z} : Set (Perm (Fin d))) := by
    apply le_antisymm
    · rw [Subgroup.closure_le]
      intro u hu
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl | rfl
      · have hx : u = (y * z)⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [mul_assoc] using hxyz)
        rw [hx]
        exact Subgroup.inv_mem _ (Subgroup.mul_mem _
          (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp)))
      · exact Subgroup.subset_closure (by simp)
      · exact Subgroup.subset_closure (by simp)
    · exact Subgroup.closure_mono (by intro u hu; rcases hu with rfl | rfl <;> simp)
  change (∀ i j : Fin d, ∃ g ∈ Subgroup.closure ({x, y, z} : Set (Perm (Fin d))), g i = j) ↔ _
  rw [heq]



private lemma fullCycleType_swap_mul {d : ℕ} (p : Perm (Fin d)) {a b : Fin d}
    (hab : ¬ p.SameCycle a b) :
    fullCycleType (swap a b * p) + {oL p a, oL p b} = fullCycleType p + {oL p a + oL p b} := by
  classical
  let q := swap a b * p
  have hne : a ≠ b := fun h => hab (h ▸ SameCycle.refl p a)
  let ca := p.cycleOf a
  let cb := p.cycleOf b
  let qa := q.cycleOf a
  let r := p * ca⁻¹ * cb⁻¹
  have hca_inv : ∀ x, p.SameCycle a x → ca⁻¹ x = p⁻¹ x := by
    intro x hx
    rw [inv_eq_iff_eq]
    have h1 : p.SameCycle a (p⁻¹ x) := sameCycle_symm_apply_right.mpr hx
    rw [h1.cycleOf_apply, perm_apply_inv p]
  have hca_inv_not : ∀ x, ¬ p.SameCycle a x → ca⁻¹ x = x := by
    intro x hx
    rw [inv_eq_iff_eq]
    exact (cycleOf_apply_of_not_sameCycle hx).symm
  have hcb_inv : ∀ x, p.SameCycle b x → cb⁻¹ x = p⁻¹ x := by
    intro x hx
    rw [inv_eq_iff_eq]
    have h1 : p.SameCycle b (p⁻¹ x) := sameCycle_symm_apply_right.mpr hx
    rw [h1.cycleOf_apply, perm_apply_inv p]
  have hcb_inv_not : ∀ x, ¬ p.SameCycle b x → cb⁻¹ x = x := by
    intro x hx
    rw [inv_eq_iff_eq]
    exact (cycleOf_apply_of_not_sameCycle hx).symm
  have hdisj_ab : ca.Disjoint cb := by
    intro x
    by_cases hx : p.SameCycle a x
    · right; exact cycleOf_apply_of_not_sameCycle (fun h => hab (hx.trans h.symm))
    · left; exact cycleOf_apply_of_not_sameCycle hx
  have hr_a : ∀ x, p.SameCycle a x → r x = x := by
    intro x hx
    have hnb : ¬ p.SameCycle b x := fun h => hab (hx.trans h.symm)
    change p (ca⁻¹ (cb⁻¹ x)) = x
    rw [hcb_inv_not x hnb, hca_inv x hx, perm_apply_inv p]
  have hr_b : ∀ x, p.SameCycle b x → r x = x := by
    intro x hx
    have hna : ¬ p.SameCycle a x := fun h => hab (h.trans hx.symm)
    have hna' : ¬ p.SameCycle a (p⁻¹ x) := fun h => hna (sameCycle_symm_apply_right.mp h)
    change p (ca⁻¹ (cb⁻¹ x)) = x
    rw [hcb_inv x hx, hca_inv_not (p⁻¹ x) hna', perm_apply_inv p]
  have hdisj_ra : r.Disjoint ca := by
    intro x
    by_cases hx : p.SameCycle a x
    · exact Or.inl (hr_a x hx)
    · exact Or.inr (cycleOf_apply_of_not_sameCycle hx)
  have hdisj_rb : r.Disjoint cb := by
    intro x
    by_cases hx : p.SameCycle b x
    · exact Or.inl (hr_b x hx)
    · exact Or.inr (cycleOf_apply_of_not_sameCycle hx)
  have hp_eq : p = ca * cb * r := by
    have h1 : ca * cb = cb * ca := hdisj_ab.commute
    have h2 : r * ca = ca * r := hdisj_ra.commute
    have h3 : r * cb = cb * r := hdisj_rb.commute
    have h4 : ca * cb⁻¹ = cb⁻¹ * ca := hdisj_ab.inv_right.commute
    calc p = p * (ca⁻¹ * ca) * (cb⁻¹ * cb) := by simp
      _ = (p * ca⁻¹ * cb⁻¹) * cb * ca := by
        calc p * (ca⁻¹ * ca) * (cb⁻¹ * cb)
          = p * ca⁻¹ * (ca * cb⁻¹) * cb := by simp [mul_assoc]
          _ = p * ca⁻¹ * (cb⁻¹ * ca) * cb := by rw [h4]
          _ = (p * ca⁻¹ * cb⁻¹) * (ca * cb) := by simp [mul_assoc]
          _ = (p * ca⁻¹ * cb⁻¹) * (cb * ca) := by rw [h1]
          _ = (p * ca⁻¹ * cb⁻¹) * cb * ca := by simp [mul_assoc]
      _ = r * cb * ca := rfl
      _ = cb * r * ca := by rw [h3]
      _ = cb * (r * ca) := by rw [mul_assoc]
      _ = cb * (ca * r) := by rw [h2]
      _ = (cb * ca) * r := by rw [← mul_assoc]
      _ = (ca * cb) * r := by rw [h1]
  have horb_q : orbSet q a = orbSet p a ∪ orbSet p b := by
    ext x
    simp only [mem_orbSet, Finset.mem_union]
    exact sameCycle_swap_mul p hab x
  have hqa_ne : q a ≠ a := by
    intro h
    have hqab : q.SameCycle a b := (sameCycle_swap_mul p hab b).mpr (Or.inr (SameCycle.refl p b))
    exact hne (hqab.eq_of_left h)
  have hqa_cyc : qa.IsCycle := isCycle_cycleOf q hqa_ne
  have hqa_card : qa.support.card = oL p a + oL p b := by
    rw [← orbSet_eq_support_cycleOf hqa_ne, horb_q,
      Finset.card_union_of_disjoint (orbSet_disjoint hab)]
    rfl
  have hdisj_qar : qa.Disjoint r := by
    intro x
    by_cases hx : p.SameCycle a x ∨ p.SameCycle b x
    · rcases hx with ha | hb
      · exact Or.inr (hr_a x ha)
      · exact Or.inr (hr_b x hb)
    · left
      exact cycleOf_apply_of_not_sameCycle (fun h => hx ((sameCycle_swap_mul p hab x).mp h))
  have hq_eq : q = qa * r := by
    apply Equiv.ext
    intro x
    by_cases hx : p.SameCycle a x ∨ p.SameCycle b x
    · have hrx : r x = x := by rcases hx with ha | hb; exact hr_a x ha; exact hr_b x hb
      have hqx : q.SameCycle a x := (sameCycle_swap_mul p hab x).mpr hx
      change q x = qa (r x)
      rw [hrx, hqx.cycleOf_apply]
    · push Not at hx
      have hrx : r x = p x := by
        change p (ca⁻¹ (cb⁻¹ x)) = p x
        rw [hcb_inv_not x hx.2, hca_inv_not x hx.1]
      have hnq : ¬ q.SameCycle a (p x) := fun h => by
        rcases (sameCycle_swap_mul p hab (p x)).mp h with h1 | h2
        · exact hx.1 (sameCycle_apply_right.mp h1)
        · exact hx.2 (sameCycle_apply_right.mp h2)
      have hqapx : qa (p x) = p x := cycleOf_apply_of_not_sameCycle hnq
      have hqx : q x = p x := by
        change swap a b (p x) = p x
        apply swap_apply_of_ne_of_ne
        · intro h; exact hx.1 (sameCycle_apply_right.mp (h ▸ SameCycle.refl p a))
        · intro h; exact hx.2 (sameCycle_apply_right.mp (h ▸ SameCycle.refl p b))
      change q x = qa (r x)
      rw [hrx, hqapx, hqx]
  have hq_ct : q.cycleType = {oL p a + oL p b} + r.cycleType := by
    rw [hq_eq, hdisj_qar.cycleType_mul, hqa_cyc.cycleType, hqa_card]
  have hp_ct : p.cycleType = ca.cycleType + cb.cycleType + r.cycleType := by
    have hdisj_abr : (ca * cb).Disjoint r := hdisj_ra.symm.mul_left hdisj_rb.symm
    rw [hp_eq, hdisj_abr.cycleType_mul, hdisj_ab.cycleType_mul]
  have hunit : ∀ u : Fin d,
      (p.cycleOf u).cycleType + (if p u = u then {1} else 0) = {oL p u} ∧
      (p.cycleOf u).cycleType.sum + (if p u = u then 1 else 0) = oL p u := by
    intro u
    by_cases hu : p u = u
    · have h1 : p.cycleOf u = 1 := (cycleOf_eq_one_iff p).mpr hu
      have h2 : oL p u = 1 := (oL_eq_one_iff p u).mpr hu
      simp [hu, h1, h2]
    · have h1 : (p.cycleOf u).IsCycle := isCycle_cycleOf p hu
      have h2 : oL p u = (p.cycleOf u).support.card := oL_eq_card_cycleOf hu
      simp [hu, h1.cycleType, h2]
  have hua := hunit a
  have hub := hunit b
  have hqle := cycleType_sum_le q
  have hple := cycleType_sum_le p
  have hfix_cnt : (if p a = a then 1 else 0) + (if p b = b then 1 else 0) +
      (d - q.cycleType.sum) = d - p.cycleType.sum := by
    have h1 : q.cycleType.sum = oL p a + oL p b + r.cycleType.sum := by rw [hq_ct]; simp
    have h2 : p.cycleType.sum = ca.cycleType.sum + cb.cycleType.sum + r.cycleType.sum := by
      rw [hp_ct]; simp [add_assoc]
    have h3 : ca.cycleType.sum + (if p a = a then 1 else 0) = oL p a := hua.2
    have h4 : cb.cycleType.sum + (if p b = b then 1 else 0) = oL p b := hub.2
    omega
  have hrep : Multiset.replicate (d - p.cycleType.sum) 1 =
      (if p a = a then {1} else 0) + (if p b = b then {1} else 0) +
      Multiset.replicate (d - q.cycleType.sum) 1 := by
    rw [← hfix_cnt, Multiset.replicate_add, Multiset.replicate_add]
    congr 1; congr 1
    · split_ifs <;> simp
    · split_ifs <;> simp
  change q.cycleType + Multiset.replicate (d - q.cycleType.sum) 1 + {oL p a, oL p b} =
    p.cycleType + Multiset.replicate (d - p.cycleType.sum) 1 + {oL p a + oL p b}
  rw [hrep, hq_ct, hp_ct]
  have hpair : ({oL p a, oL p b} : Multiset ℕ) = {oL p a} + {oL p b} := rfl
  rw [hpair, ← hua.1, ← hub.1]
  simp only [ca, cb]
  abel



private lemma fullCycleType_mul_swap {d : ℕ} (p : Perm (Fin d)) {a b : Fin d}
    (hab : ¬ p.SameCycle a b) :
    fullCycleType (p * swap a b) + {oL p a, oL p b} = fullCycleType p + {oL p a + oL p b} := by
  have h : p * swap a b = p * (swap a b * p) * p⁻¹ := by group
  rw [h, fullCycleType_conj]
  exact fullCycleType_swap_mul p hab



private lemma ext0_fullCycleType {m : ℕ} (p : Perm (Fin m)) :
    fullCycleType (ext0 p) = fullCycleType p + {1} := by
  have hle := cycleType_sum_le p
  simp only [fullCycleType, ext0_cycleType]
  have hsub : m + 1 - p.cycleType.sum = (m - p.cycleType.sum) + 1 := by omega
  rw [hsub, Multiset.replicate_add, Multiset.replicate_one, add_assoc]



private lemma mul_count_fullCycleType {d : ℕ} (p : Perm (Fin d)) (m : ℕ) :
    m * (fullCycleType p).count m = (Finset.univ.filter (fun u : Fin d => oL p u = m)).card := by
  classical
  rcases m with _ | _ | m'
  · rw [zero_mul, eq_comm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u _; exact (oL_pos p u).ne'
  · change 1 * (fullCycleType p).count 1 = (Finset.univ.filter (fun u : Fin d => oL p u = 1)).card
    have hct : (fullCycleType p).count 1 = d - p.cycleType.sum := by
      simp only [fullCycleType, Multiset.count_add, Multiset.count_replicate_self]
      have h0 : p.cycleType.count 1 = 0 := Multiset.count_eq_zero.mpr (fun h => by
        have := p.two_le_of_mem_cycleType h; omega)
      omega
    rw [one_mul, hct, Perm.sum_cycleType]
    have hfilt : Finset.univ.filter (fun u : Fin d => oL p u = 1) = Finset.univ \ p.support := by
      ext u; simp [oL_eq_one_iff, Perm.mem_support]
    rw [hfilt, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  · set k := m' + 2
    have hct : (fullCycleType p).count k = (p.cycleFactorsFinset.filter (fun c => c.support.card = k)).card := by
      have hne1 : 1 ≠ k := by omega
      simp only [fullCycleType, Multiset.count_add, Multiset.count_replicate, hne1, ↓reduceIte, add_zero]
      rw [Perm.cycleType_def, multiset_count_map_eq_card_filter]
      rfl
    rw [hct]
    let S := p.cycleFactorsFinset.filter (fun c => c.support.card = k)
    have hbi : Finset.univ.filter (fun u : Fin d => oL p u = k) = S.biUnion (fun c => c.support) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, S]
      constructor
      · intro ho
        have hu_ne : p u ≠ u := fun hfix => by rw [(oL_eq_one_iff p u).mpr hfix] at ho; omega
        have hcy : p.cycleOf u ∈ p.cycleFactorsFinset :=
          p.cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_support.mpr hu_ne)
        refine ⟨p.cycleOf u, ⟨hcy, ?_⟩, ?_⟩
        · rw [← oL_eq_card_cycleOf hu_ne]; exact ho
        · rw [Perm.mem_support, Perm.cycleOf_apply_self]; exact hu_ne
      · rintro ⟨c, ⟨hc_mem, hc_card⟩, hu_in⟩
        have hcu : c u = p u := (p.mem_cycleFactorsFinset_iff.mp hc_mem).2 u hu_in
        have hu_ne : p u ≠ u := by rw [← hcu]; exact Perm.mem_support.mp hu_in
        have hc_eq : p.cycleOf u = c := by
          have h1 : p.cycleOf u ∈ p.cycleFactorsFinset :=
            p.cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_support.mpr hu_ne)
          by_contra hne
          have hd := p.cycleFactorsFinset_pairwise_disjoint h1 hc_mem hne u
          rcases hd with h0 | h0
          · rw [Perm.cycleOf_apply_self] at h0; exact hu_ne h0
          · exact Perm.mem_support.mp hu_in h0
        rw [oL_eq_card_cycleOf hu_ne, hc_eq, hc_card]
    rw [hbi, Finset.card_biUnion]
    · calc k * S.card = ∑ _c ∈ S, k := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ = ∑ c ∈ S, c.support.card := Finset.sum_congr rfl (fun c hc => (Finset.mem_filter.mp hc).2.symm)
    · intro c1 hc1 c2 hc2 hne
      have hd := p.cycleFactorsFinset_pairwise_disjoint (Finset.mem_filter.mp hc1).1 (Finset.mem_filter.mp hc2).1 hne
      exact hd.disjoint_support



private lemma exists_mem_oL_of_mem_fullCycleType {d m : ℕ} {p : Perm (Fin d)}
    (hm : m ∈ fullCycleType p) : ∃ u : Fin d, oL p u = m := by
  classical
  have hpos : 0 < (fullCycleType p).count m := Multiset.count_pos.mpr hm
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    subst hm0
    simp only [fullCycleType, Multiset.mem_add, Multiset.mem_replicate] at hm
    rcases hm with h | ⟨_, h⟩
    · have := p.two_le_of_mem_cycleType h; omega
    · omega
  have hcard : 0 < (Finset.univ.filter (fun u : Fin d => oL p u = m)).card := by
    rw [← mul_count_fullCycleType]; exact Nat.mul_pos hm_pos hpos
  rcases Finset.card_pos.mp hcard with ⟨u, hu⟩
  exact ⟨u, (Finset.mem_filter.mp hu).2⟩



private lemma lift_opW {m : ℕ} {x y z : Perm (Fin m)} (hxyz : x * y * z = 1)
    (htr : Transitive x y z) (u : Fin m) :
    let t := swap u.succ (0 : Fin (m + 1))
    let ty := swap (y u).succ (0 : Fin (m + 1))
    let x' := ext0 x * ty
    let y' := ext0 y * t
    let z' := ext0 z
    x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
    fullCycleType x' + {oL x (y u)} = fullCycleType x + {oL x (y u) + 1} ∧
    fullCycleType y' + {oL y u} = fullCycleType y + {oL y u + 1} ∧
    fullCycleType z' = fullCycleType z + {1} ∧
    oL y' 0 = oL y u + 1 ∧ oL z' 0 = 1 ∧ y'.SameCycle u.succ 0 ∧
    (∀ e : Fin m, ¬ y.SameCycle u e → oL y' e.succ = oL y e ∧ ¬ y'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, y.SameCycle u e → oL y' e.succ = oL y e + 1 ∧ y'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, oL z' e.succ = oL z e ∧ (∀ f : Fin m, z'.SameCycle e.succ f.succ ↔ z.SameCycle e f)) := by
  intro t ty x' y' z'
  have hty_conj : ext0 y * t = ty * ext0 y := by
    ext v
    refine Fin.cases ?_ (fun i => ?_) v
    · simp [t, ty, ext0_zero, ext0_succ]
    · by_cases hi : i = u
      · subst hi; simp [t, ty, ext0_zero, ext0_succ]
      · have hne1 : i.succ ≠ u.succ := fun h => hi (Fin.succ_injective _ h)
        have hne2 : (y i).succ ≠ (y u).succ := fun h => hi (y.injective (Fin.succ_injective _ h))
        simp [t, ty, ext0_succ, swap_apply_of_ne_of_ne hne1 (Fin.succ_ne_zero i),
          swap_apply_of_ne_of_ne hne2 (Fin.succ_ne_zero (y i))]
  have hmul : x' * y' * z' = 1 := by
    calc x' * y' * z' = ext0 x * ty * (ext0 y * t) * ext0 z := rfl
      _ = ext0 x * ty * (ty * ext0 y) * ext0 z := by rw [hty_conj]
      _ = ext0 x * (ty * ty) * ext0 y * ext0 z := by group
      _ = ext0 x * ext0 y * ext0 z := by simp [ty]
      _ = ext0 (x * y * z) := by rw [← ext0_mul, ← ext0_mul]
      _ = 1 := by rw [hxyz, ext0_one]
  have htr' : Transitive x' y' z' := by
    rw [transitive_iff_yz hmul]
    have htr_yz := (transitive_iff_yz hxyz).mp htr
    let G := Subgroup.closure ({y', z'} : Set (Perm (Fin (m + 1))))
    have hy' : y' ∈ G := Subgroup.subset_closure (by simp)
    have hz' : z' ∈ G := Subgroup.subset_closure (by simp)
    have h0y : y' 0 = (y u).succ := by simp [y', t, ext0_succ]
    have hstep : ∀ a : Fin m,
        (∃ g ∈ G, g a.succ = (y a).succ) ∧ (∃ g ∈ G, g a.succ = (z a).succ) := by
      intro a
      refine ⟨?_, ⟨z', hz', rfl⟩⟩
      by_cases hau : a = u
      · subst hau
        exact ⟨y' * y', G.mul_mem hy' hy', by simp [y', t, ext0_zero, ext0_succ]⟩
      · have hne : a.succ ≠ u.succ := fun h => hau (Fin.succ_injective _ h)
        exact ⟨y', hy', by simp [y', t, swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero a), ext0_succ]⟩
    have hlift : ∀ g0 ∈ Subgroup.closure ({y, z} : Set (Perm (Fin m))),
        ∀ a : Fin m, ∃ g ∈ G, g a.succ = (g0 a).succ := by
      intro g0 hg0
      induction hg0 using Subgroup.closure_induction with
      | mem s hs =>
        intro a; rcases hs with rfl | rfl
        · exact (hstep a).1
        · exact (hstep a).2
      | one => intro a; exact ⟨1, G.one_mem, rfl⟩
      | mul f1 f2 _ _ ih1 ih2 =>
        intro a
        rcases ih2 a with ⟨g2, hg2, h2⟩
        rcases ih1 (f2 a) with ⟨g1, hg1, h1⟩
        exact ⟨g1 * g2, G.mul_mem hg1 hg2, by simp [h2, h1]⟩
      | inv f _ ih =>
        intro a
        rcases ih (f⁻¹ a) with ⟨g, hg, h⟩
        refine ⟨g⁻¹, G.inv_mem hg, ?_⟩
        have h' : g (f⁻¹ a).succ = a.succ := by simpa using h
        rw [← h', perm_inv_apply g]
    have hreach0 : ∀ i : Fin m, ∃ g ∈ G, g 0 = i.succ := by
      intro i
      rcases htr_yz (y u) i with ⟨g0, hg0, hgi⟩
      rcases hlift g0 hg0 (y u) with ⟨g, hg, hgg⟩
      exact ⟨g * y', G.mul_mem hg hy', by simp [h0y, hgg, hgi]⟩
    intro i j
    have h0i : ∃ g ∈ G, g 0 = i := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 i
    have h0j : ∃ g ∈ G, g 0 = j := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 j
    rcases h0i with ⟨gi, hgi, hi⟩
    rcases h0j with ⟨gj, hgj, hj⟩
    exact ⟨gj * gi⁻¹, G.mul_mem hgj (G.inv_mem hgi), by simp [← hi, hj]⟩
  have hnx : ¬ (ext0 x).SameCycle (y u).succ 0 := ext0_not_sameCycle_zero x (y u)
  have hny : ¬ (ext0 y).SameCycle u.succ 0 := ext0_not_sameCycle_zero y u
  have hfx : fullCycleType x' + {oL x (y u)} = fullCycleType x + {oL x (y u) + 1} := by
    have h := fullCycleType_mul_swap (ext0 x) hnx
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
    have hpair : ({oL x (y u), 1} : Multiset ℕ) = {oL x (y u)} + {1} := rfl
    rw [hpair] at h
    exact add_right_cancel (b := ({1} : Multiset ℕ)) (by dsimp only [x', ty]; rw [← add_assoc, add_right_comm (fullCycleType x) {1}] at h; exact h)
  have hfy : fullCycleType y' + {oL y u} = fullCycleType y + {oL y u + 1} := by
    have h := fullCycleType_mul_swap (ext0 y) hny
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
    have hpair : ({oL y u, 1} : Multiset ℕ) = {oL y u} + {1} := rfl
    rw [hpair] at h
    exact add_right_cancel (b := ({1} : Multiset ℕ)) (by dsimp only [y', t]; rw [← add_assoc, add_right_comm (fullCycleType y) {1}] at h; exact h)
  have hfz : fullCycleType z' = fullCycleType z + {1} := ext0_fullCycleType z
  have hy_sc0 : y'.SameCycle u.succ 0 :=
    (sameCycle_mul_swap (ext0 y) hny 0).mpr (Or.inr (SameCycle.refl _ 0))
  have hoL_y0 : oL y' 0 = oL y u + 1 := by
    rw [← oL_of_sameCycle hy_sc0, oL_mul_swap_left (ext0 y) hny, ext0_oL_succ, ext0_oL_zero]
  have hoL_z0 : oL z' 0 = 1 := ext0_oL_zero z
  refine ⟨hmul, htr', hfx, hfy, hfz, hoL_y0, hoL_z0, hy_sc0, ?_, ?_, ?_⟩
  · intro e hne
    have h1 : ¬ (ext0 y).SameCycle u.succ e.succ := fun h =>
      hne ((ext0_sameCycle_succ y u e).mp h)
    have h2 : ¬ (ext0 y).SameCycle (0 : Fin (m + 1)) e.succ := fun h =>
      ext0_not_sameCycle_zero y e h.symm
    refine ⟨by rw [oL_mul_swap_other (ext0 y) h1 h2, ext0_oL_succ], fun hsc => ?_⟩
    rcases (sameCycle_mul_swap (ext0 y) hny e.succ).mp hsc with ha | hb
    · exact h1 ha
    · exact h2 hb
  · intro e hse
    have h1 : (ext0 y).SameCycle u.succ e.succ := (ext0_sameCycle_succ y u e).mpr hse
    have hsc : y'.SameCycle u.succ e.succ :=
      (sameCycle_mul_swap (ext0 y) hny e.succ).mpr (Or.inl h1)
    refine ⟨?_, hsc⟩
    rw [← oL_of_sameCycle hsc, oL_mul_swap_left (ext0 y) hny, ext0_oL_succ, ext0_oL_zero,
      oL_of_sameCycle hse]
  · intro e
    exact ⟨ext0_oL_succ z e, fun f => ext0_sameCycle_succ z e f⟩



private lemma lift_opB {m : ℕ} {x y z : Perm (Fin m)} (hxyz : x * y * z = 1)
    (htr : Transitive x y z) (u : Fin m) :
    let t := swap u.succ (0 : Fin (m + 1))
    let ty := swap (y u).succ (0 : Fin (m + 1))
    let x' := ext0 x * ty
    let y' := ext0 y
    let z' := t * ext0 z
    x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
    fullCycleType x' + {oL x (y u)} = fullCycleType x + {oL x (y u) + 1} ∧
    fullCycleType y' = fullCycleType y + {1} ∧
    fullCycleType z' + {oL z u} = fullCycleType z + {oL z u + 1} ∧
    oL y' 0 = 1 ∧ oL z' 0 = oL z u + 1 ∧ z'.SameCycle u.succ 0 ∧
    (∀ e : Fin m, ¬ z.SameCycle u e → oL z' e.succ = oL z e ∧ ¬ z'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, z.SameCycle u e → oL z' e.succ = oL z e + 1 ∧ z'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, oL y' e.succ = oL y e ∧ (∀ f : Fin m, y'.SameCycle e.succ f.succ ↔ y.SameCycle e f)) := by
  intro t ty x' y' z'
  have hty_conj : ty * ext0 y = ext0 y * t := by
    ext v
    refine Fin.cases ?_ (fun i => ?_) v
    · simp [t, ty, ext0_zero, ext0_succ]
    · by_cases hi : i = u
      · subst hi; simp [t, ty, ext0_zero, ext0_succ]
      · have hne1 : i.succ ≠ u.succ := fun h => hi (Fin.succ_injective _ h)
        have hne2 : (y i).succ ≠ (y u).succ := fun h => hi (y.injective (Fin.succ_injective _ h))
        simp [t, ty, ext0_succ, swap_apply_of_ne_of_ne hne1 (Fin.succ_ne_zero i),
          swap_apply_of_ne_of_ne hne2 (Fin.succ_ne_zero (y i))]
  have hmul : x' * y' * z' = 1 := by
    calc x' * y' * z' = ext0 x * (ty * ext0 y) * (t * ext0 z) := by simp [x', y', z', mul_assoc]
      _ = ext0 x * (ext0 y * t) * (t * ext0 z) := by rw [hty_conj]
      _ = ext0 x * ext0 y * (t * t) * ext0 z := by group
      _ = ext0 x * ext0 y * ext0 z := by simp [t]
      _ = ext0 (x * y * z) := by rw [← ext0_mul, ← ext0_mul]
      _ = 1 := by rw [hxyz, ext0_one]
  have htr' : Transitive x' y' z' := by
    rw [transitive_iff_yz hmul]
    have htr_yz := (transitive_iff_yz hxyz).mp htr
    let G := Subgroup.closure ({y', z'} : Set (Perm (Fin (m + 1))))
    have hy' : y' ∈ G := Subgroup.subset_closure (by simp)
    have hz' : z' ∈ G := Subgroup.subset_closure (by simp)
    have h0u : z' 0 = u.succ := by simp [z', t, ext0_zero]
    have hstep : ∀ a : Fin m,
        (∃ g ∈ G, g a.succ = (y a).succ) ∧ (∃ g ∈ G, g a.succ = (z a).succ) := by
      intro a
      refine ⟨⟨y', hy', rfl⟩, ?_⟩
      by_cases haz : z a = u
      · exact ⟨z' * z', G.mul_mem hz' hz', by simp [z', t, ext0_succ, ext0_zero, haz]⟩
      · have hne : (z a).succ ≠ u.succ := fun h => haz (Fin.succ_injective _ h)
        exact ⟨z', hz', by simp [z', t, ext0_succ, swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero (z a))]⟩
    have hlift : ∀ g0 ∈ Subgroup.closure ({y, z} : Set (Perm (Fin m))),
        ∀ a : Fin m, ∃ g ∈ G, g a.succ = (g0 a).succ := by
      intro g0 hg0
      induction hg0 using Subgroup.closure_induction with
      | mem s hs =>
        intro a; rcases hs with rfl | rfl
        · exact (hstep a).1
        · exact (hstep a).2
      | one => intro a; exact ⟨1, G.one_mem, rfl⟩
      | mul f1 f2 _ _ ih1 ih2 =>
        intro a
        rcases ih2 a with ⟨g2, hg2, h2⟩
        rcases ih1 (f2 a) with ⟨g1, hg1, h1⟩
        exact ⟨g1 * g2, G.mul_mem hg1 hg2, by simp [h2, h1]⟩
      | inv f _ ih =>
        intro a
        rcases ih (f⁻¹ a) with ⟨g, hg, h⟩
        refine ⟨g⁻¹, G.inv_mem hg, ?_⟩
        have h' : g (f⁻¹ a).succ = a.succ := by simpa using h
        rw [← h', perm_inv_apply g]
    have hreach0 : ∀ i : Fin m, ∃ g ∈ G, g 0 = i.succ := by
      intro i
      rcases htr_yz u i with ⟨g0, hg0, hgi⟩
      rcases hlift g0 hg0 u with ⟨g, hg, hgg⟩
      exact ⟨g * z', G.mul_mem hg hz', by simp [h0u, hgg, hgi]⟩
    intro i j
    have h0i : ∃ g ∈ G, g 0 = i := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 i
    have h0j : ∃ g ∈ G, g 0 = j := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 j
    rcases h0i with ⟨gi, hgi, hi⟩
    rcases h0j with ⟨gj, hgj, hj⟩
    exact ⟨gj * gi⁻¹, G.mul_mem hgj (G.inv_mem hgi), by simp [← hi, hj]⟩
  have hnx : ¬ (ext0 x).SameCycle (y u).succ 0 := ext0_not_sameCycle_zero x (y u)
  have hnz : ¬ (ext0 z).SameCycle u.succ 0 := ext0_not_sameCycle_zero z u
  have hfx : fullCycleType x' + {oL x (y u)} = fullCycleType x + {oL x (y u) + 1} := by
    have h := fullCycleType_mul_swap (ext0 x) hnx
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
    have hpair : ({oL x (y u), 1} : Multiset ℕ) = {oL x (y u)} + {1} := rfl
    rw [hpair] at h
    exact add_right_cancel (b := ({1} : Multiset ℕ)) (by dsimp only [x', ty]; rw [← add_assoc, add_right_comm (fullCycleType x) {1}] at h; exact h)
  have hfy : fullCycleType y' = fullCycleType y + {1} := ext0_fullCycleType y
  have hfz : fullCycleType z' + {oL z u} = fullCycleType z + {oL z u + 1} := by
    have h := fullCycleType_swap_mul (ext0 z) hnz
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
    have hpair : ({oL z u, 1} : Multiset ℕ) = {oL z u} + {1} := rfl
    rw [hpair] at h
    exact add_right_cancel (b := ({1} : Multiset ℕ)) (by dsimp only [z', t]; rw [← add_assoc, add_right_comm (fullCycleType z) {1}] at h; exact h)
  have hz_sc0 : z'.SameCycle u.succ 0 :=
    (sameCycle_swap_mul (ext0 z) hnz 0).mpr (Or.inr (SameCycle.refl _ 0))
  have hoL_y0 : oL y' 0 = 1 := ext0_oL_zero y
  have hoL_z0 : oL z' 0 = oL z u + 1 := by
    rw [← oL_of_sameCycle hz_sc0, oL_swap_mul_left (ext0 z) hnz, ext0_oL_succ, ext0_oL_zero]
  refine ⟨hmul, htr', hfx, hfy, hfz, hoL_y0, hoL_z0, hz_sc0, ?_, ?_, ?_⟩
  · intro e hne
    have h1 : ¬ (ext0 z).SameCycle u.succ e.succ := fun h =>
      hne ((ext0_sameCycle_succ z u e).mp h)
    have h2 : ¬ (ext0 z).SameCycle (0 : Fin (m + 1)) e.succ := fun h =>
      ext0_not_sameCycle_zero z e h.symm
    refine ⟨by rw [oL_swap_mul_other (ext0 z) h1 h2, ext0_oL_succ], fun hsc => ?_⟩
    rcases (sameCycle_swap_mul (ext0 z) hnz e.succ).mp hsc with ha | hb
    · exact h1 ha
    · exact h2 hb
  · intro e hse
    have h1 : (ext0 z).SameCycle u.succ e.succ := (ext0_sameCycle_succ z u e).mpr hse
    have hsc : z'.SameCycle u.succ e.succ :=
      (sameCycle_swap_mul (ext0 z) hnz e.succ).mpr (Or.inl h1)
    refine ⟨?_, hsc⟩
    rw [← oL_of_sameCycle hsc, oL_swap_mul_left (ext0 z) hnz, ext0_oL_succ, ext0_oL_zero,
      oL_of_sameCycle hse]
  · intro e
    exact ⟨ext0_oL_succ y e, fun f => ext0_sameCycle_succ y e f⟩



private lemma lift_opA {m : ℕ} {x y z : Perm (Fin m)} (hxyz : x * y * z = 1)
    (htr : Transitive x y z) (u : Fin m) :
    let t := swap u.succ (0 : Fin (m + 1))
    let x' := t * ext0 x * t
    let y' := t * ext0 y
    let z' := ext0 z * t
    x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
    fullCycleType x' = fullCycleType x + {1} ∧
    fullCycleType y' + {oL y u} = fullCycleType y + {oL y u + 1} ∧
    fullCycleType z' + {oL z u} = fullCycleType z + {oL z u + 1} ∧
    (∀ e : Fin m, ¬ y.SameCycle u e → oL y' e.succ = oL y e ∧ ¬ y'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, y.SameCycle u e → oL y' e.succ = oL y e + 1 ∧ y'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, ¬ z.SameCycle u e → oL z' e.succ = oL z e ∧ ¬ z'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, z.SameCycle u e → oL z' e.succ = oL z e + 1 ∧ z'.SameCycle u.succ e.succ) := by
  intro t x' y' z'
  have hmul : x' * y' * z' = 1 := by
    calc x' * y' * z' = t * ext0 x * (t * t) * ext0 y * ext0 z * t := by
          simp only [x', y', z', mul_assoc]
      _ = t * (ext0 x * ext0 y * ext0 z) * t := by simp [t, mul_assoc]
      _ = t * ext0 (x * y * z) * t := by rw [← ext0_mul, ← ext0_mul]
      _ = 1 := by rw [hxyz, ext0_one, mul_one]; simp [t]
  have htr' : Transitive x' y' z' := by
    rw [transitive_iff_yz hmul]
    have htr_yz := (transitive_iff_yz hxyz).mp htr
    let G := Subgroup.closure ({y', z'} : Set (Perm (Fin (m + 1))))
    have hy' : y' ∈ G := Subgroup.subset_closure (by simp)
    have hz' : z' ∈ G := Subgroup.subset_closure (by simp)
    have h0u : y' 0 = u.succ := by simp [y', t, ext0_zero]
    have hstep : ∀ a : Fin m,
        (∃ g ∈ G, g a.succ = (y a).succ) ∧ (∃ g ∈ G, g a.succ = (z a).succ) := by
      intro a
      refine ⟨?_, ?_⟩
      · by_cases hay : y a = u
        · exact ⟨y' * y', G.mul_mem hy' hy', by simp [y', t, ext0_succ, ext0_zero, hay]⟩
        · have hne : (y a).succ ≠ u.succ := fun h => hay (Fin.succ_injective _ h)
          exact ⟨y', hy', by simp [y', t, ext0_succ, swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero (y a))]⟩
      · by_cases hau : a = u
        · subst hau
          exact ⟨z' * z', G.mul_mem hz' hz', by simp [z', t, ext0_zero, ext0_succ]⟩
        · have hne : a.succ ≠ u.succ := fun h => hau (Fin.succ_injective _ h)
          exact ⟨z', hz', by simp [z', t, swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero a), ext0_succ]⟩
    have hlift : ∀ g0 ∈ Subgroup.closure ({y, z} : Set (Perm (Fin m))),
        ∀ a : Fin m, ∃ g ∈ G, g a.succ = (g0 a).succ := by
      intro g0 hg0
      induction hg0 using Subgroup.closure_induction with
      | mem s hs =>
        intro a; rcases hs with rfl | rfl
        · exact (hstep a).1
        · exact (hstep a).2
      | one => intro a; exact ⟨1, G.one_mem, rfl⟩
      | mul f1 f2 _ _ ih1 ih2 =>
        intro a
        rcases ih2 a with ⟨g2, hg2, h2⟩
        rcases ih1 (f2 a) with ⟨g1, hg1, h1⟩
        exact ⟨g1 * g2, G.mul_mem hg1 hg2, by simp [h2, h1]⟩
      | inv f _ ih =>
        intro a
        rcases ih (f⁻¹ a) with ⟨g, hg, h⟩
        refine ⟨g⁻¹, G.inv_mem hg, ?_⟩
        have h' : g (f⁻¹ a).succ = a.succ := by simpa using h
        rw [← h', perm_inv_apply g]
    have hreach0 : ∀ i : Fin m, ∃ g ∈ G, g 0 = i.succ := by
      intro i
      rcases htr_yz u i with ⟨g0, hg0, hgi⟩
      rcases hlift g0 hg0 u with ⟨g, hg, hgg⟩
      exact ⟨g * y', G.mul_mem hg hy', by simp [h0u, hgg, hgi]⟩
    intro i j
    have h0i : ∃ g ∈ G, g 0 = i := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 i
    have h0j : ∃ g ∈ G, g 0 = j := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 j
    rcases h0i with ⟨gi, hgi, hi⟩
    rcases h0j with ⟨gj, hgj, hj⟩
    exact ⟨gj * gi⁻¹, G.mul_mem hgj (G.inv_mem hgi), by simp [← hi, hj]⟩
  have hny : ¬ (ext0 y).SameCycle u.succ 0 := ext0_not_sameCycle_zero y u
  have hnz : ¬ (ext0 z).SameCycle u.succ 0 := ext0_not_sameCycle_zero z u
  have hfx : fullCycleType x' = fullCycleType x + {1} := by
    have htinv : t = t⁻¹ := by simp [t]
    rw [show x' = t * ext0 x * t⁻¹ by rw [← htinv], fullCycleType_conj, ext0_fullCycleType]
  have hfy : fullCycleType y' + {oL y u} = fullCycleType y + {oL y u + 1} := by
    have h := fullCycleType_swap_mul (ext0 y) hny
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
    have hpair : ({oL y u, 1} : Multiset ℕ) = {oL y u} + {1} := rfl
    rw [hpair] at h
    exact add_right_cancel (b := ({1} : Multiset ℕ)) (by dsimp only [y', t]; rw [← add_assoc, add_right_comm (fullCycleType y) {1}] at h; exact h)
  have hfz : fullCycleType z' + {oL z u} = fullCycleType z + {oL z u + 1} := by
    have h := fullCycleType_mul_swap (ext0 z) hnz
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
    have hpair : ({oL z u, 1} : Multiset ℕ) = {oL z u} + {1} := rfl
    rw [hpair] at h
    exact add_right_cancel (b := ({1} : Multiset ℕ)) (by dsimp only [z', t]; rw [← add_assoc, add_right_comm (fullCycleType z) {1}] at h; exact h)
  refine ⟨hmul, htr', hfx, hfy, hfz, ?_, ?_, ?_, ?_⟩
  · intro e hne
    have h1 : ¬ (ext0 y).SameCycle u.succ e.succ := fun h =>
      hne ((ext0_sameCycle_succ y u e).mp h)
    have h2 : ¬ (ext0 y).SameCycle (0 : Fin (m + 1)) e.succ := fun h =>
      ext0_not_sameCycle_zero y e h.symm
    refine ⟨by rw [oL_swap_mul_other (ext0 y) h1 h2, ext0_oL_succ], fun hsc => ?_⟩
    rcases (sameCycle_swap_mul (ext0 y) hny e.succ).mp hsc with ha | hb
    · exact h1 ha
    · exact h2 hb
  · intro e hse
    have h1 : (ext0 y).SameCycle u.succ e.succ := (ext0_sameCycle_succ y u e).mpr hse
    have hsc : y'.SameCycle u.succ e.succ :=
      (sameCycle_swap_mul (ext0 y) hny e.succ).mpr (Or.inl h1)
    refine ⟨?_, hsc⟩
    rw [← oL_of_sameCycle hsc, oL_swap_mul_left (ext0 y) hny, ext0_oL_succ, ext0_oL_zero,
      oL_of_sameCycle hse]
  · intro e hne
    have h1 : ¬ (ext0 z).SameCycle u.succ e.succ := fun h =>
      hne ((ext0_sameCycle_succ z u e).mp h)
    have h2 : ¬ (ext0 z).SameCycle (0 : Fin (m + 1)) e.succ := fun h =>
      ext0_not_sameCycle_zero z e h.symm
    refine ⟨by rw [oL_mul_swap_other (ext0 z) h1 h2, ext0_oL_succ], fun hsc => ?_⟩
    rcases (sameCycle_mul_swap (ext0 z) hnz e.succ).mp hsc with ha | hb
    · exact h1 ha
    · exact h2 hb
  · intro e hse
    have h1 : (ext0 z).SameCycle u.succ e.succ := (ext0_sameCycle_succ z u e).mpr hse
    have hsc : z'.SameCycle u.succ e.succ :=
      (sameCycle_mul_swap (ext0 z) hnz e.succ).mpr (Or.inl h1)
    refine ⟨?_, hsc⟩
    rw [← oL_of_sameCycle hsc, oL_mul_swap_left (ext0 z) hnz, ext0_oL_succ, ext0_oL_zero,
      oL_of_sameCycle hse]



private def HasMultiTree (d : ℕ) (b c : Multiset ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (g : Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    oL x g = b.card + c.card - 1 ∧
    fullCycleType x = (b.card + c.card - 1) ::ₘ Multiset.replicate (d - (b.card + c.card - 1)) 1 ∧
    fullCycleType y = b ∧ fullCycleType z = c ∧
    (∀ u : Fin d, ∃ w : Fin d, y.SameCycle u w ∧ x.SameCycle g (y w)) ∧
    (∀ u : Fin d, ∃ w : Fin d, z.SameCycle u w ∧ x.SameCycle g (y w))



private lemma multiTree_cast {d d' : ℕ} (h : d = d') {b c : Multiset ℕ}
    (ht : HasMultiTree d b c) : HasMultiTree d' b c := by
  subst h; exact ht



private lemma multiTree_symm {d : ℕ} {b c : Multiset ℕ}
    (ht : HasMultiTree d b c) : HasMultiTree d c b := by
  rcases ht with ⟨x, y, z, g, hxyz, htr, hgoL, hfx, hfy, hfz, hyf, hzf⟩
  have hxyz' : x⁻¹ * z⁻¹ * y⁻¹ = 1 := by
    calc x⁻¹ * z⁻¹ * y⁻¹ = (y * z * x)⁻¹ := by group
      _ = (x⁻¹ * (x * y * z) * x)⁻¹ := by group
      _ = 1 := by rw [hxyz]; group
  have htr' : Transitive x⁻¹ z⁻¹ y⁻¹ := by
    have hsub : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) ≤
        Subgroup.closure ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d))) := by
      rw [Subgroup.closure_le]
      intro s hs
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with hs | hs | hs <;> rw [hs]
      · exact inv_inv x ▸ Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
      · exact inv_inv y ▸ Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
      · exact inv_inv z ▸ Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
    intro i j
    rcases htr i j with ⟨p, hp, hij⟩
    exact ⟨p, hsub hp, hij⟩
  have hzi : z⁻¹ = x * y := by
    calc z⁻¹ = (x * y * z) * z⁻¹ := by rw [hxyz, one_mul]
      _ = x * y := by group
  have hface_iff : ∀ w : Fin d, x⁻¹.SameCycle g (z⁻¹ w) ↔ x.SameCycle g (y w) := by
    intro w
    rw [sameCycle_inv_iff, hzi, Perm.mul_apply]
    exact ⟨fun h => h.trans ⟨-1, by simp⟩, fun h => h.trans ⟨1, rfl⟩⟩
  have hgoL_inv : oL x⁻¹ g = oL x g := by
    simp only [oL]; congr 1; ext v; simp only [mem_orbSet]; exact sameCycle_inv_iff x g v
  refine ⟨x⁻¹, z⁻¹, y⁻¹, g, hxyz', htr', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hgoL_inv, hgoL, add_comm]
  · rw [fullCycleType_inv, hfx, add_comm]
  · rw [fullCycleType_inv, hfz]
  · rw [fullCycleType_inv, hfy]
  · intro u; rcases hzf u with ⟨w, hw1, hw2⟩
    exact ⟨w, (sameCycle_inv_iff z u w).mpr hw1, (hface_iff w).mpr hw2⟩
  · intro u; rcases hyf u with ⟨w, hw1, hw2⟩
    exact ⟨w, (sameCycle_inv_iff y u w).mpr hw1, (hface_iff w).mpr hw2⟩



private lemma multiTree_base_one : HasMultiTree 1 {1} {1} := by
  refine ⟨1, 1, 1, 0, by simp, fun i j => ⟨1, Subgroup.one_mem _, Subsingleton.elim _ _⟩,
    ?_, ?_, ?_, ?_,
    fun u => ⟨0, by rw [Subsingleton.elim u 0], by simp⟩,
    fun u => ⟨0, by rw [Subsingleton.elim u 0], by simp⟩⟩
  · simp [oL, orbSet_eq_singleton (rfl : (1 : Perm (Fin 1)) 0 = 0)]
  · simp [fullCycleType]
  · simp [fullCycleType]
  · simp [fullCycleType]



private lemma multiTree_opA_iter (r : ℕ) :
    ∀ {d k s1 s2 : ℕ} {b c : Multiset ℕ},
    k ≤ d →
    (∃ (x y z : Perm (Fin d)) (g u : Fin d),
      x * y * z = 1 ∧ Transitive x y z ∧
      oL x g = k ∧
      fullCycleType x = k ::ₘ Multiset.replicate (d - k) 1 ∧
      fullCycleType y = s1 ::ₘ b ∧ fullCycleType z = s2 ::ₘ c ∧
      oL y u = s1 ∧ oL z u = s2 ∧
      (∀ v : Fin d, ∃ w : Fin d, y.SameCycle v w ∧ x.SameCycle g (y w)) ∧
      (∀ v : Fin d, ∃ w : Fin d, z.SameCycle v w ∧ x.SameCycle g (y w))) →
    ∃ (x y z : Perm (Fin (d + r))) (g u : Fin (d + r)),
      x * y * z = 1 ∧ Transitive x y z ∧
      oL x g = k ∧
      fullCycleType x = k ::ₘ Multiset.replicate (d + r - k) 1 ∧
      fullCycleType y = (s1 + r) ::ₘ b ∧ fullCycleType z = (s2 + r) ::ₘ c ∧
      oL y u = s1 + r ∧ oL z u = s2 + r ∧
      (∀ v : Fin (d + r), ∃ w : Fin (d + r), y.SameCycle v w ∧ x.SameCycle g (y w)) ∧
      (∀ v : Fin (d + r), ∃ w : Fin (d + r), z.SameCycle v w ∧ x.SameCycle g (y w)) := by
  induction r with
  | zero => intro d k s1 s2 b c _ h; simpa using h
  | succ r ih =>
    intro d k s1 s2 b c hk h0
    rcases ih hk h0 with ⟨x, y, z, g, u, hxyz, htr, hgoL, hfx, hfy, hfz, hyu, hzu, hyf, hzf⟩
    rcases lift_opA hxyz htr u with ⟨hxyz', htr', hfx', hfy', hfz', _, hy_sc, _, hz_sc⟩
    let t := swap u.succ (0 : Fin (d + r + 1))
    let x' := t * ext0 x * t
    let y' := t * ext0 y
    let z' := ext0 z * t
    let g' := t g.succ
    have hsc_x' : ∀ a b : Fin (d + r + 1), x'.SameCycle a b ↔ (ext0 x).SameCycle (t a) (t b) := by
      intro a b
      have hconj : x' = t * ext0 x * t⁻¹ := by simp [x', t]
      rw [hconj]
      constructor
      · rintro ⟨n, hn⟩
        refine ⟨n, ?_⟩
        have h1 : (t * ext0 x * t⁻¹) ^ n = t * (ext0 x) ^ n * t⁻¹ := conj_zpow
        rw [h1, Perm.mul_apply, Perm.mul_apply] at hn
        have h2 := congrArg t hn
        have hti : t⁻¹ a = t a := by simp [t]
        rw [hti] at h2
        simpa [t] using h2
      · rintro ⟨n, hn⟩
        refine ⟨n, ?_⟩
        have h1 : (t * ext0 x * t⁻¹) ^ n = t * (ext0 x) ^ n * t⁻¹ := conj_zpow
        rw [h1, Perm.mul_apply, Perm.mul_apply]
        have hti : t⁻¹ a = t a := by simp [t]
        rw [hti, hn]; simp [t]
    have hgoL' : oL x' g' = k := by
      have hcard : (orbSet x' g').card = (orbSet (ext0 x) g.succ).card := by
        refine Finset.card_bij (fun a _ => t a) ?_ ?_ ?_
        · intro a ha; rw [mem_orbSet] at ha ⊢; rw [hsc_x'] at ha; simpa [g', t] using ha
        · intro a1 _ a2 _ h; exact t.injective h
        · intro b hb; rw [mem_orbSet] at hb
          refine ⟨t b, ?_, by simp [t]⟩
          rw [mem_orbSet, hsc_x']; simpa [g', t] using hb
      rw [oL, hcard, ← oL, ext0_oL_succ, hgoL]
    have hfx'' : fullCycleType x' = k ::ₘ Multiset.replicate (d + (r + 1) - k) 1 := by
      change fullCycleType (t * ext0 x * t) = _
      rw [hfx', hfx]
      have hrep : Multiset.replicate (d + r - k) 1 + {1} = Multiset.replicate (d + (r + 1) - k) 1 := by
        rw [add_comm, Multiset.singleton_add, ← Multiset.replicate_succ]; congr 1; omega
      rw [Multiset.cons_add, hrep]
    have hfy'' : fullCycleType y' = (s1 + (r + 1)) ::ₘ b := by
      rw [hfy, hyu] at hfy'
      have h1 : fullCycleType y' + {s1 + r} = (s1 + (r + 1)) ::ₘ b + {s1 + r} := by
        rw [hfy', show s1 + r + 1 = s1 + (r + 1) by omega]
        simp only [← Multiset.singleton_add]; abel
      exact add_right_cancel h1
    have hfz'' : fullCycleType z' = (s2 + (r + 1)) ::ₘ c := by
      rw [hfz, hzu] at hfz'
      have h1 : fullCycleType z' + {s2 + r} = (s2 + (r + 1)) ::ₘ c + {s2 + r} := by
        rw [hfz', show s2 + r + 1 = s2 + (r + 1) by omega]
        simp only [← Multiset.singleton_add]; abel
      exact add_right_cancel h1
    have hy_face_lift : ∀ e : Fin (d + r), x.SameCycle g (y e) → x'.SameCycle g' (y' e.succ) := by
      intro e he
      rw [hsc_x']
      have h1 : t g' = g.succ := by simp [g', t]
      have h2 : t (y' e.succ) = (y e).succ := by simp [y', t, ext0_succ]
      rw [h1, h2, ext0_sameCycle_iff]; exact he
    have h0_y : y'.SameCycle 0 u.succ := ⟨1, by simp [y', t, ext0_zero]⟩
    have h0_z : z'.SameCycle u.succ 0 := ⟨1, by simp [z', t, ext0_zero]⟩
    refine ⟨x', y', z', g', u.succ, hxyz', htr', hgoL', hfx'', hfy'', hfz'',
      by rw [(hy_sc u (SameCycle.refl _ _)).1, hyu]; omega,
      by rw [(hz_sc u (SameCycle.refl _ _)).1, hzu]; omega, ?_, ?_⟩
    · intro v
      refine Fin.cases ?_ (fun e => ?_) v
      · rcases hyf u with ⟨w, hw1, hw2⟩
        exact ⟨w.succ, h0_y.trans ((sameCycle_swap_zero_mul_iff y u u w).mpr hw1), hy_face_lift w hw2⟩
      · rcases hyf e with ⟨w, hw1, hw2⟩
        exact ⟨w.succ, (sameCycle_swap_zero_mul_iff y u e w).mpr hw1, hy_face_lift w hw2⟩
    · intro v
      refine Fin.cases ?_ (fun e => ?_) v
      · rcases hzf u with ⟨w, hw1, hw2⟩
        exact ⟨w.succ, h0_z.symm.trans ((sameCycle_mul_swap_zero_iff z u u w).mpr hw1), hy_face_lift w hw2⟩
      · rcases hzf e with ⟨w, hw1, hw2⟩
        exact ⟨w.succ, (sameCycle_mul_swap_zero_iff z u e w).mpr hw1, hy_face_lift w hw2⟩



private lemma multiTree_attach_white {d m y0 : ℕ} {b c : Multiset ℕ}
    (hm : 1 ≤ m) (hmy : m < y0) (hk_le : b.card + c.card ≤ d)
    (ht : HasMultiTree d b ((y0 - m) ::ₘ c)) :
    HasMultiTree (d + m) (m ::ₘ b) (y0 ::ₘ c) := by
  rcases ht with ⟨x, y, z, g, hxyz, htr, hgoL, hfx, hfy, hfz, hyf, hzf⟩
  have hmem : y0 - m ∈ fullCycleType z := by rw [hfz]; exact Multiset.mem_cons_self _ _
  rcases exists_mem_oL_of_mem_fullCycleType hmem with ⟨u0, hu0⟩
  rcases hzf u0 with ⟨u, hu_sc, hu_face⟩
  have hu_oL : oL z u = y0 - m := by rw [← oL_of_sameCycle hu_sc, hu0]
  have hxu_oL : oL x (y u) = b.card + ((y0 - m) ::ₘ c).card - 1 := by
    rw [← oL_of_sameCycle hu_face, hgoL]
  rcases lift_opB hxyz htr u with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, hy0, hz0, hz_sc0, _, _, hy_sc1⟩
  let x1 := ext0 x * swap (y u).succ (0 : Fin (d + 1))
  let y1 := ext0 y
  let z1 := swap u.succ (0 : Fin (d + 1)) * ext0 z
  let g1 : Fin (d + 1) := g.succ
  have hk_eq : b.card + ((y0 - m) ::ₘ c).card - 1 = b.card + c.card := by simp
  have hgoL1 : oL x1 g1 = b.card + c.card + 1 := by
    have hsc_gu : x1.SameCycle g1 (y u).succ := (sameCycle_mul_swap_zero_iff x (y u) g (y u)).mpr hu_face
    rw [oL_of_sameCycle hsc_gu]
    have hns : ¬ (ext0 x).SameCycle (y u).succ 0 := ext0_not_sameCycle_zero x (y u)
    have ho := oL_mul_swap_left (ext0 x) hns
    rw [ext0_oL_succ, ext0_oL_zero, hxu_oL, hk_eq] at ho; exact ho
  have hfx1' : fullCycleType x1 = (b.card + c.card + 1) ::ₘ Multiset.replicate (d + 1 - (b.card + c.card + 1)) 1 := by
    rw [hfx, hxu_oL, hk_eq] at hfx1
    have h1 : fullCycleType x1 + {b.card + c.card} =
        ((b.card + c.card + 1) ::ₘ Multiset.replicate (d + 1 - (b.card + c.card + 1)) 1) + {b.card + c.card} := by
      rw [hfx1]
      have hrep : d + 1 - (b.card + c.card + 1) = d - (b.card + c.card) := by omega
      rw [hrep]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h1
  have hfy1' : fullCycleType y1 = 1 ::ₘ b := by
    rw [hfy1, hfy, add_comm, Multiset.singleton_add]
  have hfz1' : fullCycleType z1 = (y0 - m + 1) ::ₘ c := by
    rw [hfz, hu_oL] at hfz1
    have h1 : fullCycleType z1 + {y0 - m} = (y0 - m + 1) ::ₘ c + {y0 - m} := by
      rw [hfz1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h1
  have hx1_g0 : x1.SameCycle g1 0 := by
    have hsc_gu : x1.SameCycle g1 (y u).succ := (sameCycle_mul_swap_zero_iff x (y u) g (y u)).mpr hu_face
    exact hsc_gu.trans ⟨1, by simp [x1, ext0_zero]⟩
  have hyf1 : ∀ v : Fin (d + 1), ∃ w : Fin (d + 1), y1.SameCycle v w ∧ x1.SameCycle g1 (y1 w) := by
    intro v
    refine Fin.cases ?_ (fun e => ?_) v
    · exact ⟨0, SameCycle.refl _ _, by simpa [y1, ext0_zero] using hx1_g0⟩
    · rcases hyf e with ⟨w, hw1, hw2⟩
      exact ⟨w.succ, (ext0_sameCycle_iff y e w).mpr hw1,
        by simpa [y1, ext0_succ] using (sameCycle_mul_swap_zero_iff x (y u) g (y w)).mpr hw2⟩
  have hzf1 : ∀ v : Fin (d + 1), ∃ w : Fin (d + 1), z1.SameCycle v w ∧ x1.SameCycle g1 (y1 w) := by
    intro v
    refine Fin.cases ?_ (fun e => ?_) v
    · exact ⟨0, SameCycle.refl _ _, by simpa [y1, ext0_zero] using hx1_g0⟩
    · rcases hzf e with ⟨w, hw1, hw2⟩
      exact ⟨w.succ, (sameCycle_swap_zero_mul_iff z u e w).mpr hw1,
        by simpa [y1, ext0_succ] using (sameCycle_mul_swap_zero_iff x (y u) g (y w)).mpr hw2⟩
  have hbase1 : ∃ (x1 y1 z1 : Perm (Fin (d + 1))) (g1 u1 : Fin (d + 1)),
      x1 * y1 * z1 = 1 ∧ Transitive x1 y1 z1 ∧
      oL x1 g1 = b.card + c.card + 1 ∧
      fullCycleType x1 = (b.card + c.card + 1) ::ₘ Multiset.replicate (d + 1 - (b.card + c.card + 1)) 1 ∧
      fullCycleType y1 = 1 ::ₘ b ∧ fullCycleType z1 = (y0 - m + 1) ::ₘ c ∧
      oL y1 u1 = 1 ∧ oL z1 u1 = y0 - m + 1 ∧
      (∀ v : Fin (d + 1), ∃ w : Fin (d + 1), y1.SameCycle v w ∧ x1.SameCycle g1 (y1 w)) ∧
      (∀ v : Fin (d + 1), ∃ w : Fin (d + 1), z1.SameCycle v w ∧ x1.SameCycle g1 (y1 w)) :=
    ⟨x1, y1, z1, g1, 0, hxyz1, htr1, hgoL1, hfx1', hfy1', hfz1', hy0, by rw [hz0, hu_oL], hyf1, hzf1⟩
  rcases multiTree_opA_iter (m - 1) (by omega) hbase1 with
    ⟨xf, yf, zf, gf, _, hxyzf, htrf, hgoLf, hfxf, hfyf, hfzf, _, _, hyff, hzff⟩
  have hdim : d + 1 + (m - 1) = d + m := by omega
  have h1m : 1 + (m - 1) = m := by omega
  have hy0m : y0 - m + 1 + (m - 1) = y0 := by omega
  have hcard_eq : (m ::ₘ b).card + (y0 ::ₘ c).card - 1 = b.card + c.card + 1 := by simp; omega
  rw [h1m] at hfyf; rw [hy0m] at hfzf
  exact multiTree_cast hdim ⟨xf, yf, zf, gf, hxyzf, htrf, by rw [hcard_eq]; exact hgoLf,
    by rw [hcard_eq]; exact hfxf, hfyf, hfzf, hyff, hzff⟩



private lemma multiTree_inflate {d g : ℕ} {b c : Multiset ℕ} (_hd : 1 ≤ d) (hg : 1 ≤ g)
    (ht : HasMultiTree d b c) :
    HasMultiTree (d * g) (b.map (g * ·)) (c.map (g * ·)) := by
  by_cases hg1 : g = 1
  · subst hg1; simp only [mul_one, one_mul, Multiset.map_id']; exact ht
  have hg2 : 2 ≤ g := by omega
  rcases ht with ⟨x, y, z, gf, hxyz, htr, hgoL, hfx, hfy, hfz, hyf, hzf⟩
  let z0 : Fin g := ⟨0, by omega⟩
  let glast : Fin g := ⟨g - 1, by omega⟩
  have hnot0 : ¬ (0 < z0.val) := by change ¬ (0 < 0); omega
  have hnot_glast : ¬ (glast.val + 1 < g) := by change ¬ (g - 1 + 1 < g); omega
  let Xp : Perm (Fin d × Fin g) :=
    { toFun := fun p => if p.2 = z0 then (x p.1, z0) else p
      invFun := fun p => if p.2 = z0 then (x⁻¹ p.1, z0) else p
      left_inv := fun ⟨e, k⟩ => by by_cases hk : k = z0 <;> simp [hk]
      right_inv := fun ⟨e, k⟩ => by by_cases hk : k = z0 <;> simp [hk] }
  let Yp : Perm (Fin d × Fin g) :=
    { toFun := fun p => if h : p.2.val + 1 < g then (p.1, ⟨p.2.val + 1, h⟩) else (y p.1, z0)
      invFun := fun p => if h : 0 < p.2.val then (p.1, ⟨p.2.val - 1, by omega⟩) else (y⁻¹ p.1, glast)
      left_inv := fun ⟨e, k⟩ => by
        dsimp only
        by_cases hk : k.val + 1 < g
        · rw [dif_pos hk]; dsimp only
          rw [dif_pos (Nat.add_pos_right k.val zero_lt_one)]
          exact Prod.ext rfl (Fin.ext (Nat.add_sub_cancel k.val 1))
        · have hkl : k = glast := Fin.ext (by change k.val = g - 1; omega)
          rw [dif_neg hk]; dsimp only
          rw [dif_neg hnot0, perm_inv_apply, hkl]
      right_inv := fun ⟨e, k⟩ => by
        dsimp only
        by_cases hk : 0 < k.val
        · have hlt : k.val - 1 + 1 < g := by omega
          rw [dif_pos hk]; dsimp only
          rw [dif_pos hlt]
          exact Prod.ext rfl (Fin.ext (Nat.sub_add_cancel hk))
        · have hkz : k = z0 := Fin.ext (by change k.val = 0; omega)
          rw [dif_neg hk]; dsimp only
          rw [dif_neg hnot_glast, perm_apply_inv, hkz] }
  let Zp : Perm (Fin d × Fin g) :=
    { toFun := fun p => if h : 0 < p.2.val then (p.1, ⟨p.2.val - 1, by omega⟩) else (z p.1, glast)
      invFun := fun p => if h : p.2.val + 1 < g then (p.1, ⟨p.2.val + 1, h⟩) else (z⁻¹ p.1, z0)
      left_inv := fun ⟨e, k⟩ => by
        dsimp only
        by_cases hk : 0 < k.val
        · have hlt : k.val - 1 + 1 < g := by omega
          rw [dif_pos hk]; dsimp only
          rw [dif_pos hlt]
          exact Prod.ext rfl (Fin.ext (Nat.sub_add_cancel hk))
        · have hkz : k = z0 := Fin.ext (by change k.val = 0; omega)
          rw [dif_neg hk]; dsimp only
          rw [dif_neg hnot_glast, perm_inv_apply, hkz]
      right_inv := fun ⟨e, k⟩ => by
        dsimp only
        by_cases hk : k.val + 1 < g
        · rw [dif_pos hk]; dsimp only
          rw [dif_pos (Nat.add_pos_right k.val zero_lt_one)]
          exact Prod.ext rfl (Fin.ext (Nat.add_sub_cancel k.val 1))
        · have hkl : k = glast := Fin.ext (by change k.val = g - 1; omega)
          rw [dif_neg hk]; dsimp only
          rw [dif_neg hnot0, perm_apply_inv, hkl] }
  have hXYZ : Xp * Yp * Zp = 1 := by
    apply Equiv.ext; rintro ⟨e, k⟩
    change Xp (Yp (Zp (e, k))) = (e, k)
    by_cases hk : 0 < k.val
    · have hZp_v : Zp (e, k) = (e, ⟨k.val - 1, by omega⟩) := by simp [Zp, hk]
      have hlt : k.val - 1 + 1 < g := by omega
      have hkeq : (⟨k.val - 1 + 1, hlt⟩ : Fin g) = k := Fin.ext (by change k.val - 1 + 1 = k.val; omega)
      have hYp_v : Yp (e, ⟨k.val - 1, by omega⟩) = (e, k) := by
        change (if h : k.val - 1 + 1 < g then (e, ⟨k.val - 1 + 1, h⟩) else (y e, z0)) = (e, k)
        rw [dif_pos hlt, hkeq]
      have hne0 : k ≠ z0 := fun h => by have := congrArg Fin.val h; change k.val = 0 at this; omega
      have hXp_v : Xp (e, k) = (e, k) := by simp [Xp, hne0]
      rw [hZp_v, hYp_v, hXp_v]
    · have hkz : k = z0 := Fin.ext (by change k.val = 0; omega)
      have hZp_v : Zp (e, k) = (z e, glast) := by simp [Zp, hk]
      have hYp_v : Yp (z e, glast) = (y (z e), z0) := by
        change (if h : glast.val + 1 < g then (z e, ⟨glast.val + 1, h⟩) else (y (z e), z0)) = _
        rw [dif_neg hnot_glast]
      have hXp_v : Xp (y (z e), z0) = (x (y (z e)), z0) := by simp [Xp]
      have hxyz_e : x (y (z e)) = e := by
        have := congrArg (fun p : Perm (Fin d) => p e) hxyz
        simpa [Perm.mul_apply] using this
      rw [hZp_v, hYp_v, hXp_v, hxyz_e, hkz]
  have hYp_pow : ∀ (e : Fin d) (j : ℕ) (hj : j < g), (Yp ^ j) (e, z0) = (e, ⟨j, hj⟩) := by
    intro e j
    induction j with
    | zero => intro _; simp [z0]
    | succ j ih =>
      intro hj
      rw [pow_succ', Perm.mul_apply, ih (by omega)]
      simp only [Yp, Equiv.coe_fn_mk, hj, ↓reduceDIte]
  have hYp_g : ∀ e : Fin d, (Yp ^ g) (e, z0) = (y e, z0) := by
    intro e
    have hpow : Yp ^ g = Yp * Yp ^ (g - 1) := by rw [← pow_succ', Nat.sub_add_cancel hg]
    rw [hpow, Perm.mul_apply, hYp_pow e (g - 1) (by omega)]
    have hnot : ¬ (g - 1 + 1 < g) := by omega
    simp only [Yp, Equiv.coe_fn_mk, hnot, ↓reduceDIte]
  have hYp_mg : ∀ (e : Fin d) (n : ℤ), (Yp ^ (n * (g : ℤ))) (e, z0) = ((y ^ n) e, z0) := by
    intro e n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have h1 : ((n : ℤ) + 1) * (g : ℤ) = (g : ℤ) + (n : ℤ) * (g : ℤ) := by ring
      have h2 : (n : ℤ) + 1 = 1 + (n : ℤ) := by ring
      rw [h1, zpow_add, Perm.mul_apply, ih, h2, zpow_add, zpow_one, Perm.mul_apply, zpow_natCast]
      exact hYp_g ((y ^ (n : ℤ)) e)
    | pred n ih =>
      have h1 : (-(n : ℤ) - 1) * (g : ℤ) = -(g : ℤ) + (-(n : ℤ)) * (g : ℤ) := by ring
      have h2 : -(n : ℤ) - 1 = -1 + -(n : ℤ) := by ring
      rw [h1, zpow_add, Perm.mul_apply, ih, h2, zpow_add, zpow_neg_one, Perm.mul_apply, zpow_neg]
      rw [Perm.inv_eq_iff_eq, zpow_natCast, hYp_g, perm_apply_inv]
  have hZp_pow_down : ∀ (e : Fin d) (j : ℕ), j < g → (Zp ^ j) (e, glast) = (e, ⟨g - 1 - j, by omega⟩) := by
    intro e j
    induction j with
    | zero => intro _; simp [glast]
    | succ j ih =>
      intro hj
      rw [pow_succ', Perm.mul_apply, ih (by omega)]
      have hpos : 0 < g - 1 - j := by omega
      simp only [Zp, Equiv.coe_fn_mk, hpos, ↓reduceDIte]
      exact Prod.ext rfl (Fin.ext (by change g - 1 - j - 1 = g - 1 - (j + 1); omega))
  have hZp_g : ∀ e : Fin d, (Zp ^ g) (e, z0) = (z e, z0) := by
    intro e
    have hpow : Zp ^ g = Zp ^ (g - 1) * Zp := by rw [← pow_succ, Nat.sub_add_cancel hg]
    rw [hpow, Perm.mul_apply]
    have hz_step : Zp (e, z0) = (z e, glast) := by
      simp only [Zp, Equiv.coe_fn_mk, hnot0, ↓reduceDIte]
    rw [hz_step, hZp_pow_down (z e) (g - 1) (by omega)]
    exact Prod.ext rfl (Fin.ext (by change g - 1 - (g - 1) = 0; omega))
  have hZp_mg : ∀ (e : Fin d) (n : ℤ), (Zp ^ (n * (g : ℤ))) (e, z0) = ((z ^ n) e, z0) := by
    intro e n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have h1 : ((n : ℤ) + 1) * (g : ℤ) = (g : ℤ) + (n : ℤ) * (g : ℤ) := by ring
      have h2 : (n : ℤ) + 1 = 1 + (n : ℤ) := by ring
      rw [h1, zpow_add, Perm.mul_apply, ih, h2, zpow_add, zpow_one, Perm.mul_apply, zpow_natCast]
      exact hZp_g ((z ^ (n : ℤ)) e)
    | pred n ih =>
      have h1 : (-(n : ℤ) - 1) * (g : ℤ) = -(g : ℤ) + (-(n : ℤ)) * (g : ℤ) := by ring
      have h2 : -(n : ℤ) - 1 = -1 + -(n : ℤ) := by ring
      rw [h1, zpow_add, Perm.mul_apply, ih, h2, zpow_add, zpow_neg_one, Perm.mul_apply, zpow_neg]
      rw [Perm.inv_eq_iff_eq, zpow_natCast, hZp_g, perm_apply_inv]
  have hYp_sc_k : ∀ (e : Fin d) (k : Fin g), Yp.SameCycle (e, z0) (e, k) := fun e k =>
    ⟨k.val, by simpa using hYp_pow e k.val k.isLt⟩
  have hZp_sc_k : ∀ (e : Fin d) (k : Fin g), Zp.SameCycle (e, glast) (e, k) := fun e k =>
    ⟨((g - 1 - k.val : ℕ) : ℤ), by
      rw [zpow_natCast]
      have h := hZp_pow_down e (g - 1 - k.val) (by omega)
      have heq : (⟨g - 1 - (g - 1 - k.val), by omega⟩ : Fin g) = k := Fin.ext (by change g - 1 - (g - 1 - k.val) = k.val; omega)
      simpa [heq] using h⟩
  have hYp_sc_iff : ∀ (e1 e2 : Fin d) (k1 k2 : Fin g), Yp.SameCycle (e1, k1) (e2, k2) ↔ y.SameCycle e1 e2 := by
    intro e1 e2 k1 k2
    have hred : Yp.SameCycle (e1, k1) (e2, k2) ↔ Yp.SameCycle (e1, z0) (e2, z0) :=
      ⟨fun h => (hYp_sc_k e1 k1).trans (h.trans (hYp_sc_k e2 k2).symm),
       fun h => (hYp_sc_k e1 k1).symm.trans (h.trans (hYp_sc_k e2 k2))⟩
    rw [hred]
    constructor
    · rintro ⟨m, hm⟩
      let q : ℤ := m / (g : ℤ)
      let r : ℤ := m % (g : ℤ)
      have hm_eq : m = r + q * (g : ℤ) := by
        have := Int.emod_add_mul_ediv m (g : ℤ); linarith
      have hr0 : 0 ≤ r := Int.emod_nonneg m (by positivity)
      have hrg : r < (g : ℤ) := Int.emod_lt_of_pos m (by positivity)
      rw [hm_eq, zpow_add, Perm.mul_apply, hYp_mg] at hm
      have hrn : r = (r.toNat : ℤ) := (Int.toNat_of_nonneg hr0).symm
      rw [hrn, zpow_natCast, hYp_pow ((y ^ q) e1) r.toNat (by omega)] at hm
      have h1 : (y ^ q) e1 = e2 := congrArg Prod.fst hm
      exact ⟨q, h1⟩
    · rintro ⟨n, hn⟩
      exact ⟨n * (g : ℤ), by rw [hYp_mg, hn]⟩
  have hZp_sc_iff : ∀ (e1 e2 : Fin d) (k1 k2 : Fin g), Zp.SameCycle (e1, k1) (e2, k2) ↔ z.SameCycle e1 e2 := by
    intro e1 e2 k1 k2
    have hsc0 : ∀ (e : Fin d) (k : Fin g), Zp.SameCycle (e, z0) (e, k) := fun e k =>
      (hZp_sc_k e z0).symm.trans (hZp_sc_k e k)
    have hred : Zp.SameCycle (e1, k1) (e2, k2) ↔ Zp.SameCycle (e1, z0) (e2, z0) :=
      ⟨fun h => (hsc0 e1 k1).trans (h.trans (hsc0 e2 k2).symm),
       fun h => (hsc0 e1 k1).symm.trans (h.trans (hsc0 e2 k2))⟩
    rw [hred]
    constructor
    · rintro ⟨m, hm⟩
      let q : ℤ := m / (g : ℤ)
      let r : ℤ := m % (g : ℤ)
      have hm_eq : m = r + q * (g : ℤ) := by
        have := Int.emod_add_mul_ediv m (g : ℤ); linarith
      have hr0 : 0 ≤ r := Int.emod_nonneg m (by positivity)
      have hrg : r < (g : ℤ) := Int.emod_lt_of_pos m (by positivity)
      rw [hm_eq, zpow_add, Perm.mul_apply, hZp_mg] at hm
      by_cases hr_zero : r = 0
      · rw [hr_zero, zpow_zero, Perm.coe_one, id_eq] at hm
        exact ⟨q, congrArg Prod.fst hm⟩
      · have hr1 : r = (r.toNat - 1 : ℕ) + 1 := by omega
        have hr_lt : r.toNat - 1 < g := by omega
        rw [hr1, zpow_add_one, Perm.mul_apply] at hm
        have hz_s : Zp ((z ^ q) e1, z0) = (z ((z ^ q) e1), glast) := by simp [Zp, z0]
        rw [hz_s, zpow_natCast, hZp_pow_down (z ((z ^ q) e1)) (r.toNat - 1) hr_lt] at hm
        have h2 := congrArg (fun p : Fin d × Fin g => p.2.val) hm
        simp [z0] at h2; omega
    · rintro ⟨n, hn⟩
      exact ⟨n * (g : ℤ), by rw [hZp_mg, hn]⟩
  have hXp_pow : ∀ (e : Fin d) (n : ℤ), (Xp ^ n) (e, z0) = ((x ^ n) e, z0) := by
    intro e n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by ring, zpow_add, zpow_one, Perm.mul_apply, ih,
        zpow_add, zpow_one, Perm.mul_apply]
      simp [Xp]
    | pred n ih =>
      rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply, ih,
        zpow_add, zpow_neg_one, Perm.mul_apply]
      rw [Perm.inv_eq_iff_eq]; simp [Xp]
  have hXp_sc0 : ∀ (e1 e2 : Fin d) (k : Fin g), Xp.SameCycle (e1, z0) (e2, k) ↔ k = z0 ∧ x.SameCycle e1 e2 := by
    intro e1 e2 k
    constructor
    · rintro ⟨n, hn⟩; rw [hXp_pow] at hn
      exact ⟨(congrArg Prod.snd hn).symm, ⟨n, congrArg Prod.fst hn⟩⟩
    · rintro ⟨rfl, ⟨n, hn⟩⟩; exact ⟨n, by rw [hXp_pow, hn]⟩
  have hXp_fix : ∀ (e : Fin d) (k : Fin g), k ≠ z0 → Xp (e, k) = (e, k) := fun e k hk => by simp [Xp, hk]
  let φ : Fin d × Fin g ≃ Fin (d * g) := finProdFinEquiv
  let Φ : Perm (Fin d × Fin g) ≃* Perm (Fin (d * g)) :=
    MulEquiv.mk φ.permCongr (fun a b => by apply Equiv.ext; intro u; simp [Equiv.permCongr_apply])
  have hΦ_apply : ∀ (P : Perm (Fin d × Fin g)) (u : Fin d × Fin g), Φ P (φ u) = φ (P u) := fun P u => by
    simp [Φ, Equiv.permCongr_apply]
  let X := Φ Xp
  let Y := Φ Yp
  let Z := Φ Zp
  have hXYZ' : X * Y * Z = 1 := by
    change Φ Xp * Φ Yp * Φ Zp = 1
    rw [← map_mul, ← map_mul, hXYZ, map_one]
  have htr' : Transitive X Y Z := by
    rw [transitive_iff_yz hXYZ']
    have htr_yz := (transitive_iff_yz hxyz).mp htr
    let G := Subgroup.closure ({Y, Z} : Set (Perm (Fin (d * g))))
    have hY_mem : Y ∈ G := Subgroup.subset_closure (by simp)
    have hZ_mem : Z ∈ G := Subgroup.subset_closure (by simp)
    have hlift_k : ∀ (e : Fin d) (k : Fin g), ∃ p ∈ G, p (φ (e, z0)) = φ (e, k) := fun e k =>
      ⟨Y ^ k.val, G.pow_mem hY_mem _, by
        change (Φ Yp ^ k.val) (φ (e, z0)) = φ (e, k)
        rw [← map_pow, hΦ_apply, hYp_pow e k.val k.isLt]⟩
    have hlift_yz : ∀ p0 ∈ Subgroup.closure ({y, z} : Set (Perm (Fin d))),
        ∀ e : Fin d, ∃ p ∈ G, p (φ (e, z0)) = φ (p0 e, z0) := by
      intro p0 hp0
      induction hp0 using Subgroup.closure_induction with
      | mem s hs =>
        intro e; rcases hs with rfl | rfl
        · exact ⟨Y ^ g, G.pow_mem hY_mem _, by
            change (Φ Yp ^ g) (φ (e, z0)) = _
            rw [← map_pow, hΦ_apply, hYp_g]⟩
        · exact ⟨Z ^ g, G.pow_mem hZ_mem _, by
            change (Φ Zp ^ g) (φ (e, z0)) = _
            rw [← map_pow, hΦ_apply, hZp_g]⟩
      | one => intro e; exact ⟨1, G.one_mem, rfl⟩
      | mul a b _ _ iha ihb =>
        intro e; rcases ihb e with ⟨pb, hpb, hb⟩; rcases iha (b e) with ⟨pa, hpa, ha⟩
        exact ⟨pa * pb, G.mul_mem hpa hpb, by rw [Perm.mul_apply, hb, ha]; rfl⟩
      | inv a _ iha =>
        intro e; rcases iha (a⁻¹ e) with ⟨pa, hpa, ha⟩
        refine ⟨pa⁻¹, G.inv_mem hpa, ?_⟩
        rw [Perm.inv_eq_iff_eq]; simpa using ha.symm
    intro i j
    rcases φ.surjective i with ⟨⟨ei, ki⟩, rfl⟩
    rcases φ.surjective j with ⟨⟨ej, kj⟩, rfl⟩
    rcases hlift_k ei ki with ⟨p1, hp1, h1⟩
    rcases htr_yz ei ej with ⟨p0, hp0, h0⟩
    rcases hlift_yz p0 hp0 ei with ⟨p2, hp2, h2⟩
    rcases hlift_k ej kj with ⟨p3, hp3, h3⟩
    refine ⟨p3 * p2 * p1⁻¹, G.mul_mem (G.mul_mem hp3 hp2) (G.inv_mem hp1), ?_⟩
    rw [Perm.mul_apply, Perm.mul_apply, Perm.inv_eq_iff_eq.mpr h1.symm, h2, h0, h3]
  have hsc_congr : ∀ (P : Perm (Fin d × Fin g)) (u v : Fin d × Fin g),
      (Φ P).SameCycle (φ u) (φ v) ↔ P.SameCycle u v := by
    intro P u v
    constructor
    · rintro ⟨n, hn⟩; refine ⟨n, ?_⟩
      rw [← map_zpow, hΦ_apply] at hn; exact φ.injective hn
    · rintro ⟨n, hn⟩; refine ⟨n, ?_⟩
      rw [← map_zpow, hΦ_apply, hn]
  have hoL_congr : ∀ (P : Perm (Fin d × Fin g)) (u : Fin d × Fin g),
      oL (Φ P) (φ u) = oL P u := by
    intro P u
    simp only [oL]
    refine Finset.card_bij (fun a _ => φ.symm a) ?_ ?_ ?_
    · intro a ha; rw [mem_orbSet] at ha ⊢
      have := (hsc_congr P u (φ.symm a)).mp (by simpa using ha); exact this
    · intro a1 _ a2 _ h; exact φ.symm.injective h
    · intro v hv; refine ⟨φ v, ?_, φ.symm_apply_apply v⟩
      rw [mem_orbSet, hsc_congr]; exact mem_orbSet.mp hv
  have hoL_Y : ∀ (e : Fin d) (k : Fin g), oL Yp (e, k) = g * oL y e := by
    intro e k
    have horb : orbSet Yp (e, k) = orbSet y e ×ˢ Finset.univ := by
      ext ⟨e', k'⟩; simp [mem_orbSet, hYp_sc_iff]
    rw [oL, horb, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm, ← oL]
  have hoL_Z : ∀ (e : Fin d) (k : Fin g), oL Zp (e, k) = g * oL z e := by
    intro e k
    have horb : orbSet Zp (e, k) = orbSet z e ×ˢ Finset.univ := by
      ext ⟨e', k'⟩; simp [mem_orbSet, hZp_sc_iff]
    rw [oL, horb, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm, ← oL]
  have hoL_X0 : ∀ e : Fin d, oL Xp (e, z0) = oL x e := by
    intro e
    simp only [oL]
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro ⟨e', k'⟩ h; rw [mem_orbSet, hXp_sc0] at h; exact mem_orbSet.mpr h.2
    · intro ⟨e1, k1⟩ h1 ⟨e2, k2⟩ h2 heq
      rw [mem_orbSet, hXp_sc0] at h1 h2
      exact Prod.ext heq (h1.1.trans h2.1.symm)
    · intro e' he'; exact ⟨(e', z0), mem_orbSet.mpr ((hXp_sc0 e e' z0).mpr ⟨rfl, mem_orbSet.mp he'⟩), rfl⟩
  have hoL_Xk : ∀ (e : Fin d) (k : Fin g), k ≠ z0 → oL Xp (e, k) = 1 := fun e k hk =>
    (oL_eq_one_iff Xp (e, k)).mpr (hXp_fix e k hk)
  have hmap_fct : ∀ (P : Perm (Fin d × Fin g)) (p : Perm (Fin d)),
      (∀ e k, oL P (e, k) = g * oL p e) →
      fullCycleType (Φ P) = (fullCycleType p).map (g * ·) := by
    intro P p hoL_P
    classical
    ext m
    by_cases hm0 : m = 0
    · subst hm0
      have h1 : (fullCycleType (Φ P)).count 0 = 0 := Multiset.count_eq_zero.mpr (fun h => by
        rcases exists_mem_oL_of_mem_fullCycleType h with ⟨u, hu⟩; exact (oL_pos _ u).ne' hu)
      have h2 : ((fullCycleType p).map (g * ·)).count 0 = 0 := Multiset.count_eq_zero.mpr (fun h => by
        rcases Multiset.mem_map.mp h with ⟨q, hq, h0⟩
        rcases exists_mem_oL_of_mem_fullCycleType hq with ⟨u, hu⟩
        have hq_pos : 0 < q := hu ▸ oL_pos p u
        exact (Nat.mul_pos (by omega : 0 < g) hq_pos).ne' h0)
      rw [h1, h2]
    have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    apply Nat.eq_of_mul_eq_mul_left hm_pos
    rw [mul_count_fullCycleType]
    have hcard_eq : (Finset.univ.filter (fun u : Fin (d * g) => oL (Φ P) u = m)).card =
        (Finset.univ.filter (fun u : Fin d × Fin g => g * oL p u.1 = m)).card := by
      refine Finset.card_bij (fun u _ => φ.symm u) ?_ ?_ ?_
      · intro u hu; rw [Finset.mem_filter] at hu ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have h1 := hoL_P (φ.symm u).1 (φ.symm u).2
        rw [Prod.mk.eta] at h1
        rw [← h1, ← hoL_congr, Equiv.apply_symm_apply]
        exact hu.2
      · intro u1 _ u2 _ h; exact φ.symm.injective h
      · intro v hv; rw [Finset.mem_filter] at hv
        refine ⟨φ v, ?_, φ.symm_apply_apply v⟩
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        rw [hoL_congr, hoL_P]; exact hv.2
    rw [hcard_eq]
    by_cases hdvd : g ∣ m
    · rcases hdvd with ⟨q, rfl⟩
      have hfilt : Finset.univ.filter (fun u : Fin d × Fin g => g * oL p u.1 = g * q) =
          (Finset.univ.filter (fun e : Fin d => oL p e = q)) ×ˢ Finset.univ := by
        ext ⟨e, k⟩; simp [Nat.mul_right_inj (by omega : g ≠ 0)]
      rw [hfilt, Finset.card_product, Finset.card_univ, Fintype.card_fin, ← mul_count_fullCycleType]
      have hcnt : ((fullCycleType p).map (g * ·)).count (g * q) = (fullCycleType p).count q := by
        rw [Multiset.count_map_eq_count' (fun a => g * a) (fullCycleType p)
          (fun a b h => Nat.eq_of_mul_eq_mul_left (by omega) h) q]
      rw [hcnt]; ring
    · have hemp : Finset.univ.filter (fun u : Fin d × Fin g => g * oL p u.1 = m) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro ⟨e, k⟩ _ h; exact hdvd ⟨oL p e, h.symm⟩
      have hcnt0 : ((fullCycleType p).map (g * ·)).count m = 0 := Multiset.count_eq_zero.mpr (fun h => by
        rcases Multiset.mem_map.mp h with ⟨q, _, hq⟩; exact hdvd ⟨q, hq.symm⟩)
      rw [hemp, Finset.card_empty, hcnt0, mul_zero]
  have hfx' : fullCycleType X = (b.card + c.card - 1) ::ₘ Multiset.replicate (d * g - (b.card + c.card - 1)) 1 := by
    classical
    have hX_add : fullCycleType X = fullCycleType x + Multiset.replicate (d * (g - 1)) 1 := by
      ext m
      by_cases hm0 : m = 0
      · subst hm0
        have h1 : (fullCycleType X).count 0 = 0 := Multiset.count_eq_zero.mpr (fun h => by
          rcases exists_mem_oL_of_mem_fullCycleType h with ⟨u, hu⟩; exact (oL_pos _ u).ne' hu)
        have h2 : (fullCycleType x + Multiset.replicate (d * (g - 1)) 1).count 0 = 0 := by
          simp only [Multiset.count_add, Multiset.count_replicate, one_ne_zero, ↓reduceIte, add_zero]
          exact Multiset.count_eq_zero.mpr (fun h => by
            rcases exists_mem_oL_of_mem_fullCycleType h with ⟨u, hu⟩; exact (oL_pos _ u).ne' hu)
        rw [h1, h2]
      have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
      apply Nat.eq_of_mul_eq_mul_left hm_pos
      rw [mul_count_fullCycleType, Multiset.count_add, mul_add, mul_count_fullCycleType]
      have hcard_eq : (Finset.univ.filter (fun u : Fin (d * g) => oL X u = m)).card =
          (Finset.univ.filter (fun u : Fin d × Fin g => oL Xp u = m)).card := by
        refine Finset.card_bij (fun u _ => φ.symm u) ?_ ?_ ?_
        · intro u hu; rw [Finset.mem_filter] at hu ⊢
          exact ⟨Finset.mem_univ _, by rw [← hoL_congr]; simpa using hu.2⟩
        · intro u1 _ u2 _ h; exact φ.symm.injective h
        · intro v hv; rw [Finset.mem_filter] at hv
          exact ⟨φ v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hoL_congr]; exact hv.2⟩, φ.symm_apply_apply v⟩
      rw [hcard_eq]
      by_cases hm1 : m = 1
      · subst hm1
        have hpart : Finset.univ.filter (fun u : Fin d × Fin g => oL Xp u = 1) =
            ((Finset.univ.filter (fun e : Fin d => oL x e = 1)) ×ˢ ({z0} : Finset (Fin g))) ∪
            (Finset.univ ×ˢ (Finset.univ.erase z0)) := by
          ext ⟨e, k⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_product,
            Finset.mem_singleton, Finset.mem_erase]
          by_cases hk : k = z0
          · subst hk; simp [hoL_X0]
          · simp [hk, hoL_Xk e k hk]
        rw [hpart, Finset.card_union_of_disjoint, Finset.card_product, Finset.card_product,
          Finset.card_singleton, mul_one, Finset.card_univ, Fintype.card_fin,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
          Multiset.count_replicate_self, one_mul]
        rw [Finset.disjoint_left]; intro ⟨e, k⟩ h1 h2
        simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_erase] at h1 h2
        exact h2.2.1 h1.2
      · have hfilt : Finset.univ.filter (fun u : Fin d × Fin g => oL Xp u = m) =
            (Finset.univ.filter (fun e : Fin d => oL x e = m)) ×ˢ ({z0} : Finset (Fin g)) := by
          ext ⟨e, k⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, Finset.mem_singleton]
          by_cases hk : k = z0
          · subst hk; simp [hoL_X0]
          · simp [hk, hoL_Xk e k hk, Ne.symm hm1]
        rw [hfilt, Finset.card_product, Finset.card_singleton, mul_one, Multiset.count_replicate,
          if_neg (Ne.symm hm1), mul_zero, add_zero]
    rw [hX_add, hfx, Multiset.cons_add, ← Multiset.replicate_add]
    congr 1
    have hkd : b.card + c.card - 1 ≤ d := by
      have h1 := congrArg Multiset.sum hfx
      have hsumx : (fullCycleType x).sum = d := by
        simp only [fullCycleType, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
        have := cycleType_sum_le x; omega
      rw [hsumx] at h1; simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one] at h1; omega
    have : d - (b.card + c.card - 1) + d * (g - 1) = d * g - (b.card + c.card - 1) := by
      have hdg : d + d * (g - 1) = d * g := by
        calc d + d * (g - 1) = d * 1 + d * (g - 1) := by ring
          _ = d * (1 + (g - 1)) := by rw [← Nat.mul_add]
          _ = d * g := by congr 1; omega
      omega
    rw [this]
  have hcard_map : (b.map (g * ·)).card + (c.map (g * ·)).card - 1 = b.card + c.card - 1 := by simp
  refine ⟨X, Y, Z, φ (gf, z0), hXYZ', htr', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcard_map, hoL_congr, hoL_X0, hgoL]
  · rw [hcard_map]; exact hfx'
  · rw [← hfy]; exact hmap_fct Yp y hoL_Y
  · rw [← hfz]; exact hmap_fct Zp z hoL_Z
  · intro u
    rcases φ.surjective u with ⟨⟨e, k⟩, rfl⟩
    rcases hyf e with ⟨w, hw1, hw2⟩
    refine ⟨φ (w, glast), (hsc_congr Yp _ _).mpr ((hYp_sc_iff e w k glast).mpr hw1), ?_⟩
    have hYw : Y (φ (w, glast)) = φ (y w, z0) := by
      rw [show Y = Φ Yp from rfl, hΦ_apply]
      congr 1
      change (if h : glast.val + 1 < g then (w, ⟨glast.val + 1, h⟩) else (y w, z0)) = (y w, z0)
      rw [dif_neg hnot_glast]
    rw [hYw, hsc_congr, hXp_sc0]; exact ⟨rfl, hw2⟩
  · intro u
    rcases φ.surjective u with ⟨⟨e, k⟩, rfl⟩
    rcases hzf e with ⟨w, hw1, hw2⟩
    refine ⟨φ (w, glast), (hsc_congr Zp _ _).mpr ((hZp_sc_iff e w k glast).mpr hw1), ?_⟩
    have hYw : Y (φ (w, glast)) = φ (y w, z0) := by
      rw [show Y = Φ Yp from rfl, hΦ_apply]
      congr 1
      change (if h : glast.val + 1 < g then (w, ⟨glast.val + 1, h⟩) else (y w, z0)) = (y w, z0)
      rw [dif_neg hnot_glast]
    rw [hYw, hsc_congr, hXp_sc0]; exact ⟨rfl, hw2⟩



private lemma universal_multiTree_step_ge3 {d xb yc : ℕ} {b c : Multiset ℕ}
    (hb3 : 3 ≤ b.card) (hc3 : 3 ≤ c.card)
    (hbpos : ∀ x ∈ b, 0 < x) (hcpos : ∀ x ∈ c, 0 < x)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hg1 : (b + c).gcd = 1) (hle : b.card + c.card - 1 ≤ d)
    (hxb_in : xb ∈ b) (hxb_b : ∀ y ∈ b, xb ≤ y) (hxb_c : ∀ y ∈ c, xb ≤ y)
    (hyc_in : yc ∈ c) (hxb_lt : xb < yc) :
    ∃ y ∈ c, xb < y ∧
      ((b.erase xb) + ((y - xb) ::ₘ (c.erase y))).gcd * (b.card + c.card - 2) ≤ d - xb := by
  set b_rest := b.erase xb
  have hbr_sum : b_rest.sum = d - xb := by
    have := congrArg Multiset.sum (Multiset.cons_erase hxb_in)
    rw [hbsum, Multiset.sum_cons] at this
    dsimp only [b_rest]; omega
  have hbr_card : b_rest.card = b.card - 1 := Multiset.card_erase_of_mem hxb_in
  set c1 := (yc - xb) ::ₘ (c.erase yc)
  set g1 := (b_rest + c1).gcd
  by_cases h1 : g1 * (b.card + c.card - 2) ≤ d - xb
  · exact ⟨yc, hyc_in, hxb_lt, h1⟩
  · have hxb_gap : xb ≤ d + 2 - (b.card + c.card) :=
      multiset_min_le_gap (by omega) (by omega) hbsum hcsum hle hxb_b hxb_c
    have hg1_ge2 : 2 ≤ g1 := by
      have hg1_pos : 0 < g1 := multiset_gcd_pos (by simp [c1]) (fun z hz => by
        rcases Multiset.mem_add.mp hz with h | h
        · exact hbpos z (Multiset.mem_of_mem_erase h)
        · rcases Multiset.mem_cons.mp h with rfl | h'
          · omega
          · exact hcpos z (Multiset.mem_of_mem_erase h'))
      by_contra hlt; have hg1_1 : g1 = 1 := by omega
      rw [hg1_1, one_mul] at h1; omega
    have hce_ne : c.erase yc ≠ 0 := by
      intro h0; have := congrArg Multiset.card h0; rw [Multiset.card_erase_of_mem hyc_in] at this; simp at this; omega
    rcases Multiset.exists_mem_of_ne_zero hce_ne with ⟨y2, hy2_er⟩
    have hy2_in : y2 ∈ c := Multiset.mem_of_mem_erase hy2_er
    have hg1_dvd_br : ∀ z ∈ b_rest, g1 ∣ z := fun z hz => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hz))
    have hg1_dvd_c1 : ∀ z ∈ c.erase yc, g1 ∣ z := fun z hz =>
      Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hz)))
    have hg1_dvd_sub1 : g1 ∣ yc - xb := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _)))
    have hg1_ndvd_xb : ¬ g1 ∣ xb := by
      intro hdvd
      have hdvd_yc : g1 ∣ yc := by
        have : yc = (yc - xb) + xb := by omega
        rw [this]; exact Nat.dvd_add hg1_dvd_sub1 hdvd
      have hall : ∀ z ∈ b + c, g1 ∣ z := by
        intro z hz
        rcases Multiset.mem_add.mp hz with h | h
        · by_cases hzx : z = xb; rwa [hzx]; exact hg1_dvd_br z ((Multiset.mem_erase_of_ne hzx).mpr h)
        · by_cases hzy : z = yc; rwa [hzy]; exact hg1_dvd_c1 z ((Multiset.mem_erase_of_ne hzy).mpr h)
      have h1' : g1 ∣ (b + c).gcd := Multiset.dvd_gcd.mpr hall
      rw [hg1] at h1'; have := Nat.le_of_dvd (by decide) h1'; omega
    have hxb_lt2 : xb < y2 := by
      have hle2 : xb ≤ y2 := hxb_c y2 hy2_in
      have hne2 : y2 ≠ xb := fun h => hg1_ndvd_xb (h ▸ hg1_dvd_c1 y2 hy2_er)
      omega
    set c2 := (y2 - xb) ::ₘ (c.erase y2)
    set g2 := (b_rest + c2).gcd
    by_cases h2 : g2 * (b.card + c.card - 2) ≤ d - xb
    · exact ⟨y2, hy2_in, hxb_lt2, h2⟩
    · exfalso
      have hg2_ge2 : 2 ≤ g2 := by
        have hg2_pos : 0 < g2 := multiset_gcd_pos (by simp [c2]) (fun z hz => by
          rcases Multiset.mem_add.mp hz with h | h
          · exact hbpos z (Multiset.mem_of_mem_erase h)
          · rcases Multiset.mem_cons.mp h with rfl | h'
            · omega
            · exact hcpos z (Multiset.mem_of_mem_erase h'))
        by_contra hlt; have hg2_1 : g2 = 1 := by omega
        rw [hg2_1, one_mul] at h2; omega
      have hg2_dvd_br : ∀ z ∈ b_rest, g2 ∣ z := fun z hz => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hz))
      have hg2_dvd_c2 : ∀ z ∈ c.erase y2, g2 ∣ z := fun z hz =>
        Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hz)))
      have hcop : Nat.Coprime g1 g2 := by
        rw [Nat.Coprime]
        apply Nat.eq_one_of_dvd_one
        set p := Nat.gcd g1 g2
        have hp1 : p ∣ g1 := Nat.gcd_dvd_left g1 g2
        have hp2 : p ∣ g2 := Nat.gcd_dvd_right g1 g2
        have hp_yc : p ∣ yc := dvd_trans hp2 (hg2_dvd_c2 yc (erase_mem_swap hyc_in hy2_er))
        have hp_xb : p ∣ xb := by
          have hsub : p ∣ yc - xb := dvd_trans hp1 hg1_dvd_sub1
          have : xb = yc - (yc - xb) := by omega
          rw [this]; exact Nat.dvd_sub hp_yc hsub
        have hall : ∀ z ∈ b + c, p ∣ z := by
          intro z hz
          rcases Multiset.mem_add.mp hz with h | h
          · by_cases hzx : z = xb; rwa [hzx]; exact dvd_trans hp1 (hg1_dvd_br z ((Multiset.mem_erase_of_ne hzx).mpr h))
          · by_cases hzy : z = yc; rwa [hzy]; exact dvd_trans hp1 (hg1_dvd_c1 z ((Multiset.mem_erase_of_ne hzy).mpr h))
        rw [← hg1]; exact Multiset.dvd_gcd.mpr hall
      have hbr_ge : b_rest.card * (g1 * g2) ≤ b_rest.sum := by
        apply multiset_sum_ge_mul_card
        intro z hz
        exact Nat.le_of_dvd (hbpos z (Multiset.mem_of_mem_erase hz)) (hcop.mul_dvd_of_dvd_of_dvd (hg1_dvd_br z hz) (hg2_dvd_br z hz))
      set c_rem := (c.erase yc).erase y2
      have hcr_card : c_rem.card = c.card - 2 := by
        dsimp only [c_rem]
        rw [Multiset.card_erase_of_mem hy2_er, Multiset.card_erase_of_mem hyc_in]
        simp only [Nat.pred_eq_sub_one]; omega
      have hcr_ge : c_rem.card * (g1 * g2) ≤ c_rem.sum := by
        apply multiset_sum_ge_mul_card
        intro z hz
        have hz1 : z ∈ c.erase yc := Multiset.mem_of_mem_erase hz
        have hzc : z ∈ c := Multiset.mem_of_mem_erase hz1
        have hz2 : z ∈ c.erase y2 := by
          have h1' := Multiset.cons_erase hy2_er
          have h2' := Multiset.cons_erase hyc_in
          have h3' : c = y2 ::ₘ yc ::ₘ c_rem := by
            rw [← h2', ← h1', Multiset.cons_swap]
          have h4' : c.erase y2 = yc ::ₘ c_rem := by rw [h3', Multiset.erase_cons_head]
          rw [h4']; exact Multiset.mem_cons_of_mem hz
        exact Nat.le_of_dvd (hcpos z hzc) (hcop.mul_dvd_of_dvd_of_dvd (hg1_dvd_c1 z hz1) (hg2_dvd_c2 z hz2))
      have hcr_sum_le : c_rem.sum + 2 ≤ d - xb := by
        have h1' := congrArg Multiset.sum (Multiset.cons_erase hy2_er)
        have h2' := congrArg Multiset.sum (Multiset.cons_erase hyc_in)
        rw [hcsum, Multiset.sum_cons] at h2'
        rw [Multiset.sum_cons] at h1'
        have hyc_pos := hcpos yc hyc_in
        dsimp only [c_rem]; omega
      have hsum_ineq : (b.card + c.card - 3) * (g1 * g2) + 2 ≤ 2 * (d - xb) := by
        have hA : (b.card - 1) * (g1 * g2) ≤ d - xb := by rwa [hbr_card, hbr_sum] at hbr_ge
        have hB : (c.card - 2) * (g1 * g2) + 2 ≤ d - xb := by
          rw [hcr_card] at hcr_ge; omega
        have hC : (b.card + c.card - 3) * (g1 * g2) = (b.card - 1) * (g1 * g2) + (c.card - 2) * (g1 * g2) := by
          rw [← Nat.add_mul]; congr 1; omega
        omega
      have hne_g : g1 ≠ g2 := by
        intro heq
        have : g1 ∣ Nat.gcd g1 g1 := by rw [Nat.gcd_self]
        rw [Nat.Coprime, ← heq] at hcop
        rw [hcop] at this
        have := Nat.le_of_dvd (by decide) this; omega
      set mn := min g1 g2
      have hmn_pos : 0 < mn := by omega
      have h3mn : 3 * mn ≤ g1 * g2 := by
        by_cases hle' : g1 ≤ g2
        · have hmn_eq : mn = g1 := min_eq_left hle'
          have hg2_3 : 3 ≤ g2 := by omega
          rw [hmn_eq, mul_comm 3 g1]; exact Nat.mul_le_mul_left g1 hg2_3
        · have hmn_eq : mn = g2 := min_eq_right (le_of_not_ge hle')
          have hg1_3 : 3 ≤ g1 := by omega
          rw [hmn_eq]; exact Nat.mul_le_mul_right g2 hg1_3
      have hmn_lt : d - xb < mn * (b.card + c.card - 2) := by
        by_cases hle' : g1 ≤ g2
        · have hmn_eq : mn = g1 := min_eq_left hle'
          rw [hmn_eq]; omega
        · have hmn_eq : mn = g2 := min_eq_right (le_of_not_ge hle')
          rw [hmn_eq]; omega
      have hcontra : 3 * mn * (b.card + c.card - 3) < 2 * mn * (b.card + c.card - 2) := by
        have hL : (b.card + c.card - 3) * (3 * mn) ≤ (b.card + c.card - 3) * (g1 * g2) :=
          Nat.mul_le_mul_left _ h3mn
        have hL' : 3 * mn * (b.card + c.card - 3) = (b.card + c.card - 3) * (3 * mn) := by ring
        have hR' : 2 * mn * (b.card + c.card - 2) = 2 * (mn * (b.card + c.card - 2)) := by ring
        omega
      have hcontra2 : mn * (3 * (b.card + c.card - 3)) < mn * (2 * (b.card + c.card - 2)) := by
        calc mn * (3 * (b.card + c.card - 3)) = 3 * mn * (b.card + c.card - 3) := by ring
          _ < 2 * mn * (b.card + c.card - 2) := hcontra
          _ = mn * (2 * (b.card + c.card - 2)) := by ring
      have hcontra3 : 3 * (b.card + c.card - 3) < 2 * (b.card + c.card - 2) :=
        Nat.lt_of_mul_lt_mul_left hcontra2
      omega



private lemma universal_multiTree (n : ℕ) :
    ∀ {d : ℕ} {b c : Multiset ℕ},
    b.card + c.card = n →
    b ≠ 0 → c ≠ 0 →
    (∀ x ∈ b, 0 < x) → (∀ x ∈ c, 0 < x) →
    b.sum = d → c.sum = d →
    (b + c).gcd * (b.card + c.card - 1) ≤ d →
    HasMultiTree d b c := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have h_gcd1 : ∀ {d : ℕ} {b c : Multiset ℕ},
        b.card + c.card = n →
        b ≠ 0 → c ≠ 0 →
        (∀ x ∈ b, 0 < x) → (∀ x ∈ c, 0 < x) →
        b.sum = d → c.sum = d →
        (b + c).gcd = 1 → b.card + c.card - 1 ≤ d →
        HasMultiTree d b c := by
      intro d b c hn hb0 hc0 hbpos hcpos hbsum hcsum hgcd hle
      have hb_pos_c : 1 ≤ b.card := Multiset.card_pos.mpr hb0
      have hc_pos_c : 1 ≤ c.card := Multiset.card_pos.mpr hc0
      by_cases hb1 : b.card = 1
      · rcases Multiset.card_eq_one.mp hb1 with ⟨bv, rfl⟩
        have hbv : bv = d := by simpa using hbsum
        subst bv
        have hn1 : 1 + c.card = n := by simpa using hn
        by_cases hc1 : c.card = 1
        · rcases Multiset.card_eq_one.mp hc1 with ⟨cv, rfl⟩
          have hcv : cv = d := by simpa using hcsum
          subst cv
          have hd1 : d = 1 := by
            have hdvd : d ∣ ({d} + {d} : Multiset ℕ).gcd := Multiset.dvd_gcd.mpr (fun x hx => by
              simp only [Multiset.mem_add, Multiset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> exact dvd_refl _)
            rw [hgcd] at hdvd
            have hd_pos : 0 < d := hbpos d (by simp)
            have := Nat.le_of_dvd (by decide) hdvd
            omega
          subst hd1; exact multiTree_base_one
        · rcases Multiset.exists_mem_of_ne_zero hc0 with ⟨c0, hc0_in⟩
          set c_rest := c.erase c0
          have hcr_ne : c_rest ≠ 0 := by
            intro h0; have := congrArg Multiset.card h0; rw [Multiset.card_erase_of_mem hc0_in] at this; simp at this; omega
          have hcr_pos : ∀ x ∈ c_rest, 0 < x := fun x hx => hcpos x (Multiset.mem_of_mem_erase hx)
          have hcr_sum : c_rest.sum = d - c0 := by
            have := congrArg Multiset.sum (Multiset.cons_erase hc0_in)
            rw [hcsum, Multiset.sum_cons] at this; dsimp only [c_rest]; omega
          have hc0_lt : c0 < d := by
            rcases Multiset.exists_mem_of_ne_zero hcr_ne with ⟨z, hz⟩
            have h1 := Multiset.le_sum_of_mem hz; have h2 := hcr_pos z hz; omega
          have hcr_card : c_rest.card = c.card - 1 := Multiset.card_erase_of_mem hc0_in
          have hgd' : ({d - c0} + c_rest).gcd * (({d - c0} : Multiset ℕ).card + c_rest.card - 1) ≤ d - c0 := by
            have h1 : c_rest.card * ({d - c0} + c_rest).gcd ≤ c_rest.sum :=
              multiset_sum_ge_mul_card (fun z hz => Nat.le_of_dvd (hcr_pos z hz)
                (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hz))))
            simp only [Multiset.card_singleton]; rw [hcr_sum] at h1
            have : 1 + c_rest.card - 1 = c_rest.card := by omega
            rw [this, mul_comm]; exact h1
          have hsub := ih (n - 1) (by omega) (d := d - c0) (b := {d - c0}) (c := c_rest)
            (by simp [hcr_card]; omega) (by simp) hcr_ne (by intro x hx; simp at hx; omega) hcr_pos
            (by simp) hcr_sum hgd'
          have hsub_s := multiTree_symm hsub
          have hcr_le : c_rest.card + (0 : Multiset ℕ).card ≤ d - c0 := by
            have := multiset_sum_ge_mul_card (m := 1) (s := c_rest) (fun z hz => hcr_pos z hz)
            simp [hcr_sum] at this ⊢; omega
          have hatt := multiTree_attach_white (d := d - c0) (m := c0) (y0 := d) (b := c_rest) (c := 0)
            (hcpos c0 hc0_in) hc0_lt hcr_le hsub_s
          have hres := multiTree_symm (multiTree_cast (d' := d) (by omega) hatt)
          rwa [Multiset.cons_erase hc0_in] at hres
      · by_cases hc1 : c.card = 1
        · rcases Multiset.card_eq_one.mp hc1 with ⟨cv, rfl⟩
          have hcv : cv = d := by simpa using hcsum
          subst cv
          have hn1 : b.card + 1 = n := by simpa using hn
          rcases Multiset.exists_mem_of_ne_zero hb0 with ⟨b0, hb0_in⟩
          set b_rest := b.erase b0
          have hbr_ne : b_rest ≠ 0 := by
            intro h0; have := congrArg Multiset.card h0; rw [Multiset.card_erase_of_mem hb0_in] at this; simp at this; omega
          have hbr_pos : ∀ x ∈ b_rest, 0 < x := fun x hx => hbpos x (Multiset.mem_of_mem_erase hx)
          have hbr_sum : b_rest.sum = d - b0 := by
            have := congrArg Multiset.sum (Multiset.cons_erase hb0_in)
            rw [hbsum, Multiset.sum_cons] at this; dsimp only [b_rest]; omega
          have hb0_lt : b0 < d := by
            rcases Multiset.exists_mem_of_ne_zero hbr_ne with ⟨z, hz⟩
            have h1 := Multiset.le_sum_of_mem hz; have h2 := hbr_pos z hz; omega
          have hbr_card : b_rest.card = b.card - 1 := Multiset.card_erase_of_mem hb0_in
          have hgd' : (b_rest + {d - b0}).gcd * (b_rest.card + ({d - b0} : Multiset ℕ).card - 1) ≤ d - b0 := by
            have h1 : b_rest.card * (b_rest + {d - b0}).gcd ≤ b_rest.sum :=
              multiset_sum_ge_mul_card (fun z hz => Nat.le_of_dvd (hbr_pos z hz)
                (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hz))))
            simp only [Multiset.card_singleton]; rw [hbr_sum] at h1
            have : b_rest.card + 1 - 1 = b_rest.card := by omega
            rw [this, mul_comm]; exact h1
          have hsub := ih (n - 1) (by omega) (d := d - b0) (b := b_rest) (c := {d - b0})
            (by simp [hbr_card]; omega) hbr_ne (by simp) hbr_pos (by intro x hx; simp at hx; omega)
            hbr_sum (by simp) hgd'
          have hbr_le : b_rest.card + (0 : Multiset ℕ).card ≤ d - b0 := by
            have := multiset_sum_ge_mul_card (m := 1) (s := b_rest) (fun z hz => hbr_pos z hz)
            simp [hbr_sum] at this ⊢; omega
          have hatt := multiTree_attach_white (d := d - b0) (m := b0) (y0 := d) (b := b_rest) (c := 0)
            (hbpos b0 hb0_in) hb0_lt hbr_le hsub
          have hres := multiTree_cast (d' := d) (by omega) hatt
          rwa [Multiset.cons_erase hb0_in] at hres
        · -- Both b.card >= 2 and c.card >= 2!
          have hb2 : 2 ≤ b.card := by omega
          have hc2 : 2 ≤ c.card := by omega
          have hcase_card2 : ∀ {b' c' : Multiset ℕ},
              b'.card = 2 → 2 ≤ c'.card → b'.card + c'.card = n →
              (∀ x ∈ b', 0 < x) → (∀ x ∈ c', 0 < x) →
              b'.sum = d → c'.sum = d → (b' + c').gcd = 1 → b'.card + c'.card - 1 ≤ d →
              HasMultiTree d b' c' := by
            intro b' c' hb'2 hc'2 hn' hb'pos hc'pos hb'sum hc'sum hgcd' hle'
            rcases Multiset.card_eq_two.mp hb'2 with ⟨u1, u2, rfl⟩
            have hord : ∃ b1 b2 : ℕ, ({u1, u2} : Multiset ℕ) = {b1, b2} ∧ b1 ≤ b2 := by
              by_cases h12 : u1 ≤ u2
              · exact ⟨u1, u2, rfl, h12⟩
              · exact ⟨u2, u1, Multiset.pair_comm u1 u2, by omega⟩
            rcases hord with ⟨b1, b2, hpair, hb12⟩
            rw [hpair] at hb'pos hb'sum hgcd' hle' hn' ⊢
            have hn'' : 2 + c'.card = n := by simpa using hn'
            have hle'' : 2 + c'.card - 1 ≤ d := by simpa using hle'
            have hc'_ne : c' ≠ 0 := Multiset.card_pos.mp (by omega)
            rcases multiset_max_exists hc'_ne with ⟨cmax, hcmax_in, hcmax_ge⟩
            have hb1_pos : 0 < b1 := hb'pos b1 (by simp)
            have hb2_pos : 0 < b2 := hb'pos b2 (by simp)
            have hb12_sum : b1 + b2 = d := by simpa using hb'sum
            by_cases hlt_max : b1 < cmax
            · set c_er := c'.erase cmax
              set c2 := (cmax - b1) ::ₘ c_er
              have hc2_sum : c2.sum = d - b1 := by
                have := congrArg Multiset.sum (Multiset.cons_erase hcmax_in)
                rw [hc'sum, Multiset.sum_cons] at this; simp only [c2, c_er, Multiset.sum_cons]; omega
              have hc2_pos : ∀ z ∈ c2, 0 < z := fun z hz => by
                rcases Multiset.mem_cons.mp hz with rfl | h'
                · omega
                · exact hc'pos z (Multiset.mem_of_mem_erase h')
              have hc2_card : c2.card = c'.card := by
                simp only [c2, Multiset.card_cons, c_er, Multiset.card_erase_of_mem hcmax_in, Nat.pred_eq_sub_one]; omega
              have hgd2 : ({b2} + c2).gcd * (({b2} : Multiset ℕ).card + c2.card - 1) ≤ d - b1 := by
                have h1 : c2.card * ({b2} + c2).gcd ≤ c2.sum :=
                  multiset_sum_ge_mul_card (fun z hz => Nat.le_of_dvd (hc2_pos z hz)
                    (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hz))))
                simp only [Multiset.card_singleton]; rw [hc2_sum] at h1
                have : 1 + c2.card - 1 = c2.card := by omega
                rw [this, mul_comm]; exact h1
              have hsub := ih (n - 1) (by omega) (d := d - b1) (b := {b2}) (c := c2)
                (by simp [hc2_card]; omega) (by simp) (by simp [c2])
                (fun z hz => by simp at hz; omega) hc2_pos (by simp; omega) hc2_sum hgd2
              have hle_att : ({b2} : Multiset ℕ).card + c_er.card ≤ d - b1 := by
                have h1 := multiset_sum_ge_mul_card (m := 1) (s := c2) (fun z hz => hc2_pos z hz)
                simp only [mul_one, hc2_sum, c2, Multiset.card_cons] at h1
                simp only [Multiset.card_singleton]; omega
              have hatt := multiTree_attach_white (d := d - b1) (m := b1) (y0 := cmax) (b := {b2}) (c := c_er)
                hb1_pos hlt_max hle_att hsub
              have hres := multiTree_cast (d' := d) (by omega) hatt
              have hbe : (b1 ::ₘ ({b2} : Multiset ℕ)) = {b1, b2} := rfl
              rw [hbe, Multiset.cons_erase hcmax_in] at hres; exact hres
            · -- cmax <= b1 <= b2!
              rcases multiset_min_exists hc'_ne with ⟨x, hx_in, hx_le⟩
              set c_er := c'.erase x
              have hcer_ne : c_er ≠ 0 := by
                intro h0; have := congrArg Multiset.card h0; rw [Multiset.card_erase_of_mem hx_in] at this; simp at this; omega
              have hcer_pos : ∀ z ∈ c_er, 0 < z := fun z hz => hc'pos z (Multiset.mem_of_mem_erase hz)
              have hcer_sum : c_er.sum = d - x := by
                have := congrArg Multiset.sum (Multiset.cons_erase hx_in)
                rw [hc'sum, Multiset.sum_cons] at this; dsimp only [c_er]; omega
              have hcer_card : c_er.card = c'.card - 1 := Multiset.card_erase_of_mem hx_in
              have hx_lt_b2 : x < b2 := by
                by_contra hge
                have hxe : x = b2 := by have := hx_le cmax hcmax_in; omega
                have hb1e : b1 = b2 := by have := hx_le cmax hcmax_in; omega
                have hcall : ∀ z ∈ c', z = b2 := fun z hz => by
                  have := hx_le z hz; have := hcmax_ge z hz; omega
                have hcs : c'.sum = c'.card * b2 := by
                  have h1 : c' = Multiset.replicate c'.card b2 := Multiset.eq_replicate.mpr ⟨rfl, hcall⟩
                  conv_lhs => rw [h1]; simp [smul_eq_mul]
                have hgcd_all : b2 ∣ ({b1, b2} + c').gcd := Multiset.dvd_gcd.mpr (fun z hz => by
                  rcases Multiset.mem_add.mp hz with h | h
                  · simp at h; rcases h with rfl | rfl
                    · rw [hb1e]
                    · exact dvd_refl _
                  · rw [hcall z h])
                rw [hgcd'] at hgcd_all
                have hb2_1 : b2 = 1 := by have := Nat.le_of_dvd (by decide) hgcd_all; omega
                rw [hb2_1] at hb1e hcs hb12_sum hle'; simp at hle' hcs hb12_sum; omega
              have hx_le_gap : x ≤ d + 2 - (2 + c'.card) :=
                multiset_min_le_gap (b := {b1, b2}) (c := c') (by simp) hc'2 (by simp; omega) hc'sum
                  (by simp at hle' ⊢; omega) (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> have := hx_le cmax hcmax_in <;> omega) hx_le
              have htry_b2 : (({b1, b2 - x} : Multiset ℕ) + c_er).gcd * (2 + c_er.card - 1) ≤ d - x → HasMultiTree d {b1, b2} c' := by
                intro hgd1
                have hsub := ih (n - 1) (by omega) (d := d - x) (b := {b1, b2 - x}) (c := c_er)
                  (by simp [hcer_card]; omega) (by simp) hcer_ne
                  (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> omega) hcer_pos
                  (by simp; omega) hcer_sum (by simpa using hgd1)
                have hsub_s := multiTree_symm hsub
                have hpair_sw : ({b1, b2 - x} : Multiset ℕ) = (b2 - x) ::ₘ {b1} := Multiset.pair_comm _ _
                rw [hpair_sw] at hsub_s
                have hatt := multiTree_attach_white (d := d - x) (m := x) (y0 := b2) (b := c_er) (c := {b1})
                  (hc'pos x hx_in) hx_lt_b2 (by simp [hcer_card]; omega) hsub_s
                have hres := multiTree_symm (multiTree_cast (d' := d) (by omega) hatt)
                have hbe : (b2 ::ₘ ({b1} : Multiset ℕ)) = {b1, b2} := Multiset.pair_comm _ _
                rw [hbe, Multiset.cons_erase hx_in] at hres; exact hres
              by_cases hgd1 : (({b1, b2 - x} : Multiset ℕ) + c_er).gcd * (2 + c_er.card - 1) ≤ d - x
              · exact htry_b2 hgd1
              · -- Must have 3 <= c'.card and every z in c_er equals g1, hence x < g1 <= b1 and peeling from b1 works!
                set g1 := (({b1, b2 - x} : Multiset ℕ) + c_er).gcd
                have hgd1_gt : d - x < g1 * (2 + c_er.card - 1) := Nat.lt_of_not_le hgd1
                have hg1_pos : 0 < g1 := multiset_gcd_pos (by simp) (fun z hz => by
                  rcases Multiset.mem_add.mp hz with h | h
                  · simp at h; rcases h with rfl | rfl <;> omega
                  · exact hcer_pos z h)
                have hg1_dvd_cer : ∀ z ∈ c_er, g1 ∣ z := fun z hz => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hz))
                have hg1_ge : c_er.card * g1 ≤ d - x := by
                  rw [← hcer_sum]; exact multiset_sum_ge_mul_card (fun z hz => Nat.le_of_dvd (hcer_pos z hz) (hg1_dvd_cer z hz))
                have hg1_dvd_sum : g1 ∣ d - x := by
                  have h1 : g1 ∣ b1 := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have h2 : g1 ∣ b2 - x := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have : d - x = b1 + (b2 - x) := by omega
                  rw [this]; exact Nat.dvd_add h1 h2
                have hcer_eq_g1 : d - x = c_er.card * g1 := by
                  rcases hg1_dvd_sum with ⟨q, hq⟩
                  have hq1 : c_er.card ≤ q := Nat.le_of_mul_le_mul_left (by rw [mul_comm, ← hq]; exact hg1_ge) hg1_pos
                  have hq2 : q < c_er.card + 1 := by
                    have : g1 * q < g1 * (2 + c_er.card - 1) := by rw [← hq]; exact hgd1_gt
                    have := Nat.lt_of_mul_lt_mul_left this; omega
                  have hqe : q = c_er.card := by omega
                  rw [hq, hqe, mul_comm]
                have hall_g1 : ∀ z ∈ c_er, z = g1 := by
                  intro z hz
                  have hz_ge : g1 ≤ z := Nat.le_of_dvd (hcer_pos z hz) (hg1_dvd_cer z hz)
                  by_contra hne
                  have hz_gt : g1 + 1 ≤ z := by omega
                  have hrest := multiset_sum_ge_mul_card (s := c_er.erase z) (m := g1)
                    (fun w hw => Nat.le_of_dvd (hcer_pos w (Multiset.mem_of_mem_erase hw))
                      (hg1_dvd_cer w (Multiset.mem_of_mem_erase hw)))
                  have hs := congrArg Multiset.sum (Multiset.cons_erase hz)
                  have hc' := Multiset.card_erase_of_mem hz
                  rw [hc', Nat.pred_eq_sub_one] at hrest
                  rw [hcer_sum, hcer_eq_g1, Multiset.sum_cons] at hs
                  have : c_er.card * g1 = (c_er.card - 1) * g1 + g1 := by
                    have h1 : 1 ≤ c_er.card := Multiset.card_pos.mpr hcer_ne
                    conv_lhs => rw [(by omega : c_er.card = (c_er.card - 1) + 1)]
                    rw [Nat.add_mul, one_mul]
                  omega
                have hg1_ndvd_x : ¬ g1 ∣ x := by
                  intro hdx
                  have hdb1 : g1 ∣ b1 := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have hdb2x : g1 ∣ b2 - x := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have hdb2 : g1 ∣ b2 := by
                    have : b2 = (b2 - x) + x := by omega
                    rw [this]; exact Nat.dvd_add hdb2x hdx
                  have hall : ∀ z ∈ ({b1, b2} : Multiset ℕ) + c', g1 ∣ z := by
                    intro z hz
                    rcases Multiset.mem_add.mp hz with h | h
                    · simp at h; rcases h with rfl | rfl
                      · exact hdb1
                      · exact hdb2
                    · by_cases hzx : z = x
                      · rwa [hzx]
                      · exact hg1_dvd_cer z ((Multiset.mem_erase_of_ne hzx).mpr h)
                  have h1 := Multiset.dvd_gcd.mpr hall; rw [hgcd'] at h1
                  have hg1_1 : g1 = 1 := by have := Nat.le_of_dvd (by decide) h1; omega
                  rw [hg1_1, one_mul] at hgd1_gt; omega
                have hx_lt_b1 : x < b1 := by
                  rcases Multiset.exists_mem_of_ne_zero hcer_ne with ⟨z0, hz0⟩
                  have hz0_eq : z0 = g1 := hall_g1 z0 hz0
                  have hz0_in : z0 ∈ c' := Multiset.mem_of_mem_erase hz0
                  have hle1 : x ≤ g1 := hz0_eq ▸ hx_le z0 hz0_in
                  have hne1 : x ≠ g1 := fun h => hg1_ndvd_x (h ▸ dvd_refl g1)
                  have hle2 : g1 ≤ b1 := le_trans (hz0_eq ▸ hcmax_ge z0 hz0_in) (le_of_not_gt hlt_max)
                  omega
                set g2 := (({b2, b1 - x} : Multiset ℕ) + c_er).gcd
                have hgd2 : g2 * (2 + c_er.card - 1) ≤ d - x := by
                  by_contra h2
                  have h2_gt : d - x < g2 * (2 + c_er.card - 1) := Nat.lt_of_not_le h2
                  have hg2_dvd_cer : ∀ z ∈ c_er, g2 ∣ z := fun z hz => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hz))
                  have hg2_ge : c_er.card * g2 ≤ d - x := by
                    rw [← hcer_sum]; exact multiset_sum_ge_mul_card (fun z hz => Nat.le_of_dvd (hcer_pos z hz) (hg2_dvd_cer z hz))
                  have hg2_dvd_sum : g2 ∣ d - x := by
                    have h1 : g2 ∣ b2 := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                    have h2' : g2 ∣ b1 - x := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                    have : d - x = b2 + (b1 - x) := by omega
                    rw [this]; exact Nat.dvd_add h1 h2'
                  rcases hg2_dvd_sum with ⟨q, hq⟩
                  have hg2_pos : 0 < g2 := multiset_gcd_pos (by simp) (fun z hz => by
                    rcases Multiset.mem_add.mp hz with h | h
                    · simp at h; rcases h with rfl | rfl <;> omega
                    · exact hcer_pos z h)
                  have hq1 : c_er.card ≤ q := Nat.le_of_mul_le_mul_left (by rw [mul_comm, ← hq]; exact hg2_ge) hg2_pos
                  have hq2 : q < c_er.card + 1 := by
                    have : g2 * q < g2 * (2 + c_er.card - 1) := by rw [← hq]; exact h2_gt
                    have := Nat.lt_of_mul_lt_mul_left this; omega
                  have hcer_eq_g2 : d - x = c_er.card * g2 := by rw [hq, (by omega : q = c_er.card), mul_comm]
                  have hg12 : g1 = g2 := Nat.eq_of_mul_eq_mul_left (Multiset.card_pos.mpr hcer_ne) (hcer_eq_g1.symm.trans hcer_eq_g2)
                  have hdb2 : g1 ∣ b2 := hg12 ▸ Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have hdb2x : g1 ∣ b2 - x := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have : x = b2 - (b2 - x) := by omega
                  exact hg1_ndvd_x (this ▸ Nat.dvd_sub hdb2 hdb2x)
                have hsub := ih (n - 1) (by omega) (d := d - x) (b := {b2, b1 - x}) (c := c_er)
                  (by simp [hcer_card]; omega) (by simp) hcer_ne
                  (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> omega) hcer_pos
                  (by simp; omega) hcer_sum
                  (by change g2 * (({b2, b1 - x} : Multiset ℕ).card + c_er.card - 1) ≤ d - x; simpa using hgd2)
                have hsub_s := multiTree_symm hsub
                have hpair_sw : ({b2, b1 - x} : Multiset ℕ) = (b1 - x) ::ₘ {b2} := Multiset.pair_comm _ _
                rw [hpair_sw] at hsub_s
                have hatt := multiTree_attach_white (d := d - x) (m := x) (y0 := b1) (b := c_er) (c := {b2})
                  (hc'pos x hx_in) hx_lt_b1 (by simp [hcer_card]; omega) hsub_s
                have hres := multiTree_symm (multiTree_cast (d' := d) (by omega) hatt)
                have hbe : (b1 ::ₘ ({b2} : Multiset ℕ)) = {b1, b2} := rfl
                rw [hbe, Multiset.cons_erase hx_in] at hres; exact hres
          by_cases hb2' : b.card = 2
          · exact hcase_card2 hb2' hc2 hn hbpos hcpos hbsum hcsum hgcd hle
          · by_cases hc2' : c.card = 2
            · exact multiTree_symm (hcase_card2 hc2' hb2 (by omega) hcpos hbpos hcsum hbsum
                (by rwa [add_comm]) (by omega))
            · have hb3 : 3 ≤ b.card := by omega
              have hc3 : 3 ≤ c.card := by omega
              rcases multiset_min_exists hb0 with ⟨xb, hxb_in, hxb_le⟩
              rcases multiset_min_exists hc0 with ⟨xc, hxc_in, hxc_le⟩
              rcases multiset_max_exists hc0 with ⟨yc, hyc_in, hyc_ge⟩
              rcases multiset_max_exists hb0 with ⟨yb, hyb_in, hyb_ge⟩
              have hnot_all_eq : ¬ (yc ≤ xb ∧ yb ≤ xc) := by
                rintro ⟨h1, h2⟩
                have hall : ∀ z ∈ b + c, z = xb := by
                  intro z hz
                  rcases Multiset.mem_add.mp hz with h | h
                  · have := hxb_le z h; have := hyb_ge z h; have := hxc_le yc hyc_in; omega
                  · have := hxc_le z h; have := hyc_ge z h; have := hxb_le yb hyb_in; omega
                have hgd_xb : xb ∣ (b + c).gcd := Multiset.dvd_gcd.mpr (fun z hz => by rw [hall z hz])
                rw [hgcd] at hgd_xb
                have hxb1 : xb = 1 := by
                  have := hbpos xb hxb_in; have := Nat.le_of_dvd (by decide) hgd_xb; omega
                have hbs : b.sum = b.card := by
                  have h1' : b = Multiset.replicate b.card 1 := Multiset.eq_replicate.mpr ⟨rfl, fun z hz => hxb1 ▸ hall z (Multiset.mem_add.mpr (Or.inl hz))⟩
                  conv_lhs => rw [h1']; simp
                have hcs : c.sum = c.card := by
                  have h1' : c = Multiset.replicate c.card 1 := Multiset.eq_replicate.mpr ⟨rfl, fun z hz => hxb1 ▸ hall z (Multiset.mem_add.mpr (Or.inr hz))⟩
                  conv_lhs => rw [h1']; simp
                omega
              by_cases hside : xb ≤ xc ∧ xb < yc
              · rcases universal_multiTree_step_ge3 hb3 hc3 hbpos hcpos hbsum hcsum hgcd hle
                    hxb_in hxb_le (fun z hz => le_trans hside.1 (hxc_le z hz)) hyc_in hside.2 with
                  ⟨y, hy_in, hxb_lty, hgd_next⟩
                set b_er := b.erase xb
                set c_er := c.erase y
                have hber_sum : b_er.sum = d - xb := by
                  have := congrArg Multiset.sum (Multiset.cons_erase hxb_in); rw [hbsum, Multiset.sum_cons] at this; dsimp only [b_er]; omega
                have hcer_sum : ((y - xb) ::ₘ c_er).sum = d - xb := by
                  have := congrArg Multiset.sum (Multiset.cons_erase hy_in); rw [hcsum, Multiset.sum_cons] at this
                  simp only [Multiset.sum_cons, c_er]; omega
                have hber_card : b_er.card = b.card - 1 := Multiset.card_erase_of_mem hxb_in
                have hcer_card : c_er.card = c.card - 1 := Multiset.card_erase_of_mem hy_in
                have hxb_gap : xb ≤ d + 2 - (b.card + c.card) :=
                  multiset_min_le_gap hb2 hc2 hbsum hcsum hle hxb_le (fun z hz => le_trans hside.1 (hxc_le z hz))
                have hsub := ih (n - 1) (by omega) (d := d - xb) (b := b_er) (c := (y - xb) ::ₘ c_er)
                  (by simp [hber_card, hcer_card]; omega)
                  (Multiset.card_pos.mp (by omega)) (by simp)
                  (fun z hz => hbpos z (Multiset.mem_of_mem_erase hz))
                  (fun z hz => by rcases Multiset.mem_cons.mp hz with rfl | h'; omega; exact hcpos z (Multiset.mem_of_mem_erase h'))
                  hber_sum hcer_sum (by simpa [hber_card, hcer_card, (by omega : b.card - 1 + (c.card - 1 + 1) - 1 = b.card + c.card - 2)] using hgd_next)
                have hatt := multiTree_attach_white (d := d - xb) (m := xb) (y0 := y) (b := b_er) (c := c_er)
                  (hbpos xb hxb_in) hxb_lty (by omega) hsub
                have hxb_le_d : xb ≤ d := hbsum ▸ Multiset.le_sum_of_mem hxb_in
                have hres := multiTree_cast (d' := d) (by omega) hatt
                rw [Multiset.cons_erase hxb_in, Multiset.cons_erase hy_in] at hres; exact hres
              · have hside2 : xc ≤ xb ∧ xc < yb := by
                  have h1 : xb ≤ yb := hxb_le yb hyb_in
                  have h2 : xc ≤ yc := hxc_le yc hyc_in
                  by_cases hle' : xb ≤ xc
                  · have : yc ≤ xb := by omega
                    omega
                  · omega
                rcases universal_multiTree_step_ge3 hc3 hb3 hcpos hbpos hcsum hbsum (by rwa [add_comm]) (by omega)
                    hxc_in hxc_le (fun z hz => le_trans hside2.1 (hxb_le z hz)) hyb_in hside2.2 with
                  ⟨y, hy_in, hxc_lty, hgd_next⟩
                set c_er := c.erase xc
                set b_er := b.erase y
                have hcer_sum : c_er.sum = d - xc := by
                  have := congrArg Multiset.sum (Multiset.cons_erase hxc_in); rw [hcsum, Multiset.sum_cons] at this; dsimp only [c_er]; omega
                have hber_sum : ((y - xc) ::ₘ b_er).sum = d - xc := by
                  have := congrArg Multiset.sum (Multiset.cons_erase hy_in); rw [hbsum, Multiset.sum_cons] at this
                  simp only [Multiset.sum_cons, b_er]; omega
                have hcer_card : c_er.card = c.card - 1 := Multiset.card_erase_of_mem hxc_in
                have hber_card : b_er.card = b.card - 1 := Multiset.card_erase_of_mem hy_in
                have hxc_gap : xc ≤ d + 2 - (c.card + b.card) :=
                  multiset_min_le_gap hc2 hb2 hcsum hbsum (by omega) hxc_le (fun z hz => le_trans hside2.1 (hxb_le z hz))
                have hsub := ih (n - 1) (by omega) (d := d - xc) (b := c_er) (c := (y - xc) ::ₘ b_er)
                  (by simp [hcer_card, hber_card]; omega)
                  (Multiset.card_pos.mp (by omega)) (by simp)
                  (fun z hz => hcpos z (Multiset.mem_of_mem_erase hz))
                  (fun z hz => by rcases Multiset.mem_cons.mp hz with rfl | h'; omega; exact hbpos z (Multiset.mem_of_mem_erase h'))
                  hcer_sum hber_sum (by simpa [hcer_card, hber_card, (by omega : c.card - 1 + (b.card - 1 + 1) - 1 = c.card + b.card - 2)] using hgd_next)
                have hatt := multiTree_attach_white (d := d - xc) (m := xc) (y0 := y) (b := c_er) (c := b_er)
                  (hcpos xc hxc_in) hxc_lty (by omega) hsub
                have hxc_le_d : xc ≤ d := hcsum ▸ Multiset.le_sum_of_mem hxc_in
                have hres := multiTree_symm (multiTree_cast (d' := d) (by omega) hatt)
                rw [Multiset.cons_erase hxc_in, Multiset.cons_erase hy_in] at hres; exact hres
    intro d b c hn hb0 hc0 hbpos hcpos hbsum hcsum hgd
    have hbc_ne : b + c ≠ 0 := by
      intro h; have := congrArg Multiset.card h; simp at this
      exact hb0 this.1
    have hbc_pos : ∀ x ∈ b + c, 0 < x := fun x hx => by
      rcases Multiset.mem_add.mp hx with h | h; exact hbpos x h; exact hcpos x h
    have hg_pos : 0 < (b + c).gcd := multiset_gcd_pos hbc_ne hbc_pos
    have hd_pos : 1 ≤ d := by
      rcases Multiset.exists_mem_of_ne_zero hb0 with ⟨x, hx⟩
      have h1 : x ≤ b.sum := Multiset.le_sum_of_mem hx; have := hbpos x hx; omega
    set g := (b + c).gcd
    have hgb : ∀ x ∈ b, g ∣ x := fun x hx => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hx))
    have hgc : ∀ x ∈ c, g ∣ x := fun x hx => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hx))
    have hdb := multiset_div_gcd hg_pos hgb
    have hdc := multiset_div_gcd hg_pos hgc
    have hdg : g ∣ d := by rw [← hbsum]; exact ⟨(b.map (· / g)).sum, by rw [← hdb.2, mul_comm]⟩
    set b' := b.map (· / g)
    set c' := c.map (· / g)
    set d' := d / g
    have hb'sum : b'.sum = d' := by
      apply Nat.eq_of_mul_eq_mul_right hg_pos; rw [hdb.2, hbsum, Nat.div_mul_cancel hdg]
    have hc'sum : c'.sum = d' := by
      apply Nat.eq_of_mul_eq_mul_right hg_pos; rw [hdc.2, hcsum, Nat.div_mul_cancel hdg]
    have hb'pos : ∀ y ∈ b', 0 < y := fun y hy => by
      rcases Multiset.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact Nat.div_pos (Nat.le_of_dvd (hbpos x hx) (hgb x hx)) hg_pos
    have hc'pos : ∀ y ∈ c', 0 < y := fun y hy => by
      rcases Multiset.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact Nat.div_pos (Nat.le_of_dvd (hcpos x hx) (hgc x hx)) hg_pos
    have hg'_eq1 : (b' + c').gcd = 1 := by
      apply Nat.eq_one_of_dvd_one
      have hdvd_all : ∀ x ∈ b + c, g * (b' + c').gcd ∣ x := by
        intro x hx
        have hgx : g ∣ x := Multiset.gcd_dvd hx
        have hx_in : x / g ∈ b' + c' := by
          rcases Multiset.mem_add.mp hx with h | h
          · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_map_of_mem _ h))
          · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_map_of_mem _ h))
        have h3 := Nat.mul_dvd_mul_left g (Multiset.gcd_dvd hx_in)
        rwa [Nat.mul_div_cancel' hgx] at h3
      have h5 : g * (b' + c').gcd ≤ g := Nat.le_of_dvd hg_pos (Multiset.dvd_gcd.mpr hdvd_all)
      have hpos' : 0 < (b' + c').gcd := multiset_gcd_pos (by simp [b', c', hb0]) (fun y hy => by
        rcases Multiset.mem_add.mp hy with h | h; exact hb'pos y h; exact hc'pos y h)
      have hle1 : (b' + c').gcd ≤ 1 := Nat.le_of_mul_le_mul_left (by simpa using h5 : g * (b' + c').gcd ≤ g * 1) hg_pos
      have heq1 : (b' + c').gcd = 1 := by omega
      rw [heq1]
    have hd'_pos : 1 ≤ d' := Nat.div_pos (Nat.le_of_dvd hd_pos hdg) hg_pos
    have hle' : b'.card + c'.card - 1 ≤ d' := by
      rw [Multiset.card_map, Multiset.card_map]
      have : g * (b.card + c.card - 1) ≤ g * d' := by rwa [Nat.mul_div_cancel' hdg]
      exact Nat.le_of_mul_le_mul_left this hg_pos
    have ht' := h_gcd1 (d := d') (b := b') (c := c') (by simp [b', c', hn]) (by simp [b', hb0]) (by simp [c', hc0])
      hb'pos hc'pos hb'sum hc'sum hg'_eq1 hle'
    have hinf := multiTree_inflate hd'_pos hg_pos ht'
    rw [hdb.1, hdc.1] at hinf
    exact multiTree_cast (Nat.div_mul_cancel hdg) hinf



private def permSum {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) : Perm (Fin (d₁ + d₂)) :=
  finSumFinEquiv.permCongr (Equiv.Perm.sumCongr p₁ p₂)



private lemma permSum_inl {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (i : Fin d₁) :
    permSum p₁ p₂ (finSumFinEquiv (Sum.inl i)) = finSumFinEquiv (Sum.inl (p₁ i)) := by
  simp [permSum]



private lemma permSum_inr {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (j : Fin d₂) :
    permSum p₁ p₂ (finSumFinEquiv (Sum.inr j)) = finSumFinEquiv (Sum.inr (p₂ j)) := by
  simp [permSum]



private lemma permSum_one {d₁ d₂ : ℕ} :
    permSum (1 : Perm (Fin d₁)) (1 : Perm (Fin d₂)) = 1 := by
  apply Equiv.ext; intro x
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
  cases s <;> simp [permSum]



private lemma permSum_mul {d₁ d₂ : ℕ} (p₁ q₁ : Perm (Fin d₁)) (p₂ q₂ : Perm (Fin d₂)) :
    permSum (p₁ * q₁) (p₂ * q₂) = permSum p₁ p₂ * permSum q₁ q₂ := by
  apply Equiv.ext; intro x
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
  cases s <;> simp [permSum]



private lemma permSum_inv {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) :
    (permSum p₁ p₂)⁻¹ = permSum p₁⁻¹ p₂⁻¹ :=
  (eq_inv_of_mul_eq_one_right (by rw [← permSum_mul, mul_inv_cancel, mul_inv_cancel, permSum_one])).symm



private lemma permSum_zpow_inl {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
    (k : ℤ) (i : Fin d₁) :
    (permSum p₁ p₂ ^ k) (finSumFinEquiv (Sum.inl i)) = finSumFinEquiv (Sum.inl ((p₁ ^ k) i)) := by
  induction k using Int.induction_on generalizing i with
  | zero => simp
  | succ n ih =>
    rw [zpow_add, zpow_one, Perm.mul_apply, permSum_inl, ih, zpow_add, zpow_one, Perm.mul_apply]
  | pred n ih =>
    rw [show -(n : ℤ) - 1 = -(n : ℤ) + (-1) by ring, zpow_add, zpow_neg_one, Perm.mul_apply,
      permSum_inv, permSum_inl, ih, zpow_add, zpow_neg_one, Perm.mul_apply]



private lemma permSum_zpow_inr {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
    (k : ℤ) (j : Fin d₂) :
    (permSum p₁ p₂ ^ k) (finSumFinEquiv (Sum.inr j)) = finSumFinEquiv (Sum.inr ((p₂ ^ k) j)) := by
  induction k using Int.induction_on generalizing j with
  | zero => simp
  | succ n ih =>
    rw [zpow_add, zpow_one, Perm.mul_apply, permSum_inr, ih, zpow_add, zpow_one, Perm.mul_apply]
  | pred n ih =>
    rw [show -(n : ℤ) - 1 = -(n : ℤ) + (-1) by ring, zpow_add, zpow_neg_one, Perm.mul_apply,
      permSum_inv, permSum_inr, ih, zpow_add, zpow_neg_one, Perm.mul_apply]



private lemma permSum_sameCycle_inl {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
    (a b : Fin d₁) :
    (permSum p₁ p₂).SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b)) ↔
      p₁.SameCycle a b := by
  constructor
  · rintro ⟨k, hk⟩
    rw [permSum_zpow_inl] at hk
    have := finSumFinEquiv.injective hk
    exact ⟨k, Sum.inl.inj this⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, permSum_zpow_inl p₁ p₂ k a⟩



private lemma permSum_sameCycle_inr {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
    (a b : Fin d₂) :
    (permSum p₁ p₂).SameCycle (finSumFinEquiv (Sum.inr a)) (finSumFinEquiv (Sum.inr b)) ↔
      p₂.SameCycle a b := by
  constructor
  · rintro ⟨k, hk⟩
    rw [permSum_zpow_inr] at hk
    have := finSumFinEquiv.injective hk
    exact ⟨k, Sum.inr.inj this⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, permSum_zpow_inr p₁ p₂ k a⟩



private lemma permSum_not_sameCycle_lr {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
    (a : Fin d₁) (b : Fin d₂) :
    ¬ (permSum p₁ p₂).SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inr b)) := by
  rintro ⟨k, hk⟩
  rw [permSum_zpow_inl] at hk
  have := finSumFinEquiv.injective hk
  exact Sum.inl_ne_inr this



private lemma permSum_oL_inl {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (a : Fin d₁) :
    oL (permSum p₁ p₂) (finSumFinEquiv (Sum.inl a)) = oL p₁ a := by
  classical
  have h : orbSet (permSum p₁ p₂) (finSumFinEquiv (Sum.inl a)) =
      (orbSet p₁ a).image (fun i => finSumFinEquiv (Sum.inl i)) := by
    ext x
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
    cases s with
    | inl i =>
      simp only [mem_orbSet, Finset.mem_image, permSum_sameCycle_inl]
      constructor
      · intro hi; exact ⟨i, hi, rfl⟩
      · rintro ⟨j, hj, hjeq⟩
        have := Sum.inl.inj (finSumFinEquiv.injective hjeq)
        exact this ▸ hj
    | inr j =>
      simp only [mem_orbSet, Finset.mem_image]
      constructor
      · intro hsc; exact absurd hsc (permSum_not_sameCycle_lr p₁ p₂ a j)
      · rintro ⟨_, _, heq⟩; exact absurd (finSumFinEquiv.injective heq) Sum.inl_ne_inr
  rw [oL, oL, h, Finset.card_image_of_injective]
  intro i j hij
  exact Sum.inl.inj (finSumFinEquiv.injective hij)



private lemma permSum_oL_inr {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (b : Fin d₂) :
    oL (permSum p₁ p₂) (finSumFinEquiv (Sum.inr b)) = oL p₂ b := by
  classical
  have h : orbSet (permSum p₁ p₂) (finSumFinEquiv (Sum.inr b)) =
      (orbSet p₂ b).image (fun j => finSumFinEquiv (Sum.inr j)) := by
    ext x
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
    cases s with
    | inl i =>
      simp only [mem_orbSet, Finset.mem_image]
      constructor
      · intro hsc; exact absurd hsc.symm (permSum_not_sameCycle_lr p₁ p₂ i b)
      · rintro ⟨_, _, heq⟩; exact absurd (finSumFinEquiv.injective heq) Sum.inr_ne_inl
    | inr j =>
      simp only [mem_orbSet, Finset.mem_image, permSum_sameCycle_inr]
      constructor
      · intro hj; exact ⟨j, hj, rfl⟩
      · rintro ⟨k, hk, hkeq⟩
        have := Sum.inr.inj (finSumFinEquiv.injective hkeq)
        exact this ▸ hk
  rw [oL, oL, h, Finset.card_image_of_injective]
  intro i j hij
  exact Sum.inr.inj (finSumFinEquiv.injective hij)



private lemma permSum_fullCycleType {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) :
    fullCycleType (permSum p₁ p₂) = fullCycleType p₁ + fullCycleType p₂ := by
  classical
  ext m
  by_cases hm : m = 0
  · subst hm
    have h0 : ∀ {d : ℕ} (p : Perm (Fin d)), (fullCycleType p).count 0 = 0 := fun p =>
      Multiset.count_eq_zero.mpr (fun hmem => by
        simp only [fullCycleType, Multiset.mem_add, Multiset.mem_replicate] at hmem
        rcases hmem with hct | ⟨_, h1⟩
        · have := two_le_of_mem_cycleType hct; omega
        · omega)
    rw [Multiset.count_add, h0, h0, h0]
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    apply Nat.eq_of_mul_eq_mul_left hm_pos
    rw [Multiset.count_add, mul_add, mul_count_fullCycleType, mul_count_fullCycleType, mul_count_fullCycleType]
    have hpart : (Finset.univ.filter (fun x : Fin (d₁ + d₂) => oL (permSum p₁ p₂) x = m)) =
        (Finset.univ.filter (fun i : Fin d₁ => oL p₁ i = m)).image (fun i => finSumFinEquiv (Sum.inl i)) ∪
        (Finset.univ.filter (fun j : Fin d₂ => oL p₂ j = m)).image (fun j => finSumFinEquiv (Sum.inr j)) := by
      ext x
      obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
      cases s with
      | inl i =>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_image, permSum_oL_inl]
        constructor
        · intro hi; left; exact ⟨i, hi, rfl⟩
        · rintro (⟨k, hk, hkeq⟩ | ⟨k, _, hkeq⟩)
          · have := Sum.inl.inj (finSumFinEquiv.injective hkeq); exact this ▸ hk
          · exact absurd (finSumFinEquiv.injective hkeq) Sum.inr_ne_inl
      | inr j =>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_image, permSum_oL_inr]
        constructor
        · intro hj; right; exact ⟨j, hj, rfl⟩
        · rintro (⟨k, _, hkeq⟩ | ⟨k, hk, hkeq⟩)
          · exact absurd (finSumFinEquiv.injective hkeq) Sum.inl_ne_inr
          · have := Sum.inr.inj (finSumFinEquiv.injective hkeq); exact this ▸ hk
    have hdisj : Disjoint
        ((Finset.univ.filter (fun i : Fin d₁ => oL p₁ i = m)).image (fun i => finSumFinEquiv (Sum.inl i)))
        ((Finset.univ.filter (fun j : Fin d₂ => oL p₂ j = m)).image (fun j => finSumFinEquiv (Sum.inr j))) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨j, _, heq⟩
      exact Sum.inr_ne_inl (finSumFinEquiv.injective heq)
    rw [hpart, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun a b h => Sum.inl.inj (finSumFinEquiv.injective h)),
      Finset.card_image_of_injective _ (fun a b h => Sum.inr.inj (finSumFinEquiv.injective h))]



private lemma permSum_glue_alg {d₁ d₂ : ℕ}
    {x₁ y₁ z₁ : Perm (Fin d₁)} {x₂ y₂ z₂ : Perm (Fin d₂)}
    (hxyz₁ : x₁ * y₁ * z₁ = 1) (hxyz₂ : x₂ * y₂ * z₂ = 1)
    (u₁ : Fin d₁) (u₂ : Fin d₂) :
    let i₁ := finSumFinEquiv (Sum.inl u₁)
    let i₂ := finSumFinEquiv (Sum.inr u₂)
    let j₁ := finSumFinEquiv (Sum.inl (y₁ u₁))
    let j₂ := finSumFinEquiv (Sum.inr (y₂ u₂))
    (permSum x₁ x₂ * swap j₁ j₂) * (permSum y₁ y₂ * swap i₁ i₂) * permSum z₁ z₂ = 1 := by
  intro i₁ i₂ j₁ j₂
  have hcomm : swap j₁ j₂ * permSum y₁ y₂ = permSum y₁ y₂ * swap i₁ i₂ := by
    apply Equiv.ext; intro x
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
    cases s with
    | inl a =>
      simp only [Perm.mul_apply, permSum_inl]
      by_cases ha : a = u₁
      · subst ha
        have h1 : swap i₁ i₂ (finSumFinEquiv (Sum.inl a)) = i₂ := swap_apply_left i₁ i₂
        have h2 : swap j₁ j₂ (finSumFinEquiv (Sum.inl (y₁ a))) = j₂ := swap_apply_left j₁ j₂
        rw [h1, h2]; exact (permSum_inr y₁ y₂ u₂).symm
      · have hne1 : finSumFinEquiv (Sum.inl a) ≠ i₁ := fun h => ha (Sum.inl.inj (finSumFinEquiv.injective h))
        have hne2 : finSumFinEquiv (Sum.inl a) ≠ i₂ := fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h)
        have hne3 : finSumFinEquiv (Sum.inl (y₁ a)) ≠ j₁ := fun h =>
          ha (y₁.injective (Sum.inl.inj (finSumFinEquiv.injective h)))
        have hne4 : finSumFinEquiv (Sum.inl (y₁ a)) ≠ j₂ := fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h)
        rw [swap_apply_of_ne_of_ne hne1 hne2, swap_apply_of_ne_of_ne hne3 hne4, permSum_inl]
    | inr b =>
      simp only [Perm.mul_apply, permSum_inr]
      by_cases hb : b = u₂
      · subst hb
        have h1 : swap i₁ i₂ (finSumFinEquiv (Sum.inr b)) = i₁ := swap_apply_right i₁ i₂
        have h2 : swap j₁ j₂ (finSumFinEquiv (Sum.inr (y₂ b))) = j₁ := swap_apply_right j₁ j₂
        rw [h1, h2]; exact (permSum_inl y₁ y₂ u₁).symm
      · have hne1 : finSumFinEquiv (Sum.inr b) ≠ i₁ := fun h => Sum.inr_ne_inl (finSumFinEquiv.injective h)
        have hne2 : finSumFinEquiv (Sum.inr b) ≠ i₂ := fun h => hb (Sum.inr.inj (finSumFinEquiv.injective h))
        have hne3 : finSumFinEquiv (Sum.inr (y₂ b)) ≠ j₁ := fun h => Sum.inr_ne_inl (finSumFinEquiv.injective h)
        have hne4 : finSumFinEquiv (Sum.inr (y₂ b)) ≠ j₂ := fun h =>
          hb (y₂.injective (Sum.inr.inj (finSumFinEquiv.injective h)))
        rw [swap_apply_of_ne_of_ne hne1 hne2, swap_apply_of_ne_of_ne hne3 hne4, permSum_inr]
  calc (permSum x₁ x₂ * swap j₁ j₂) * (permSum y₁ y₂ * swap i₁ i₂) * permSum z₁ z₂
      = permSum x₁ x₂ * (swap j₁ j₂ * permSum y₁ y₂) * swap i₁ i₂ * permSum z₁ z₂ := by group
    _ = permSum x₁ x₂ * (permSum y₁ y₂ * swap i₁ i₂) * swap i₁ i₂ * permSum z₁ z₂ := by rw [hcomm]
    _ = permSum x₁ x₂ * permSum y₁ y₂ * (swap i₁ i₂ * swap i₁ i₂) * permSum z₁ z₂ := by group
    _ = permSum x₁ x₂ * permSum y₁ y₂ * permSum z₁ z₂ := by rw [swap_mul_self, mul_one]
    _ = permSum (x₁ * y₁ * z₁) (x₂ * y₂ * z₂) := by rw [permSum_mul, permSum_mul]
    _ = 1 := by rw [hxyz₁, hxyz₂, permSum_one]



private lemma permSum_glue_transitive {d₁ d₂ : ℕ}
    {x₁ y₁ z₁ : Perm (Fin d₁)} {x₂ y₂ z₂ : Perm (Fin d₂)}
    (hxyz₁ : x₁ * y₁ * z₁ = 1) (hxyz₂ : x₂ * y₂ * z₂ = 1)
    (htr₁ : Transitive x₁ y₁ z₁) (htr₂ : Transitive x₂ y₂ z₂)
    (u₁ : Fin d₁) (u₂ : Fin d₂) :
    let i₁ := finSumFinEquiv (Sum.inl u₁)
    let i₂ := finSumFinEquiv (Sum.inr u₂)
    let j₁ := finSumFinEquiv (Sum.inl (y₁ u₁))
    let j₂ := finSumFinEquiv (Sum.inr (y₂ u₂))
    Transitive (permSum x₁ x₂ * swap j₁ j₂) (permSum y₁ y₂ * swap i₁ i₂) (permSum z₁ z₂) := by
  intro i₁ i₂ j₁ j₂
  have hxyz' := permSum_glue_alg hxyz₁ hxyz₂ u₁ u₂
  rw [transitive_iff_yz hxyz']
  set y' := permSum y₁ y₂ * swap i₁ i₂
  set z' := permSum z₁ z₂
  set G := Subgroup.closure ({y', z'} : Set (Perm (Fin (d₁ + d₂))))
  have hy'_mem : y' ∈ G := Subgroup.subset_closure (by simp)
  have hz'_mem : z' ∈ G := Subgroup.subset_closure (by simp)
  have hnot : ¬ (permSum y₁ y₂).SameCycle i₁ i₂ := permSum_not_sameCycle_lr y₁ y₂ u₁ u₂
  have hstep_y : ∀ a b : Fin (d₁ + d₂), (permSum y₁ y₂).SameCycle a b → ∃ g ∈ G, g a = b := by
    intro a b hab
    have hsc : y'.SameCycle a b := by
      by_cases ha1 : (permSum y₁ y₂).SameCycle i₁ a
      · have hb1 : (permSum y₁ y₂).SameCycle i₁ b := ha1.trans hab
        have h1 := (sameCycle_mul_swap (permSum y₁ y₂) hnot a).mpr (Or.inl ha1)
        have h2 := (sameCycle_mul_swap (permSum y₁ y₂) hnot b).mpr (Or.inl hb1)
        exact h1.symm.trans h2
      · by_cases ha2 : (permSum y₁ y₂).SameCycle i₂ a
        · have hb2 : (permSum y₁ y₂).SameCycle i₂ b := ha2.trans hab
          have h1 := (sameCycle_mul_swap (permSum y₁ y₂) hnot a).mpr (Or.inr ha2)
          have h2 := (sameCycle_mul_swap (permSum y₁ y₂) hnot b).mpr (Or.inr hb2)
          exact h1.symm.trans h2
        · exact (sameCycle_mul_swap_other (permSum y₁ y₂) ha1 ha2).mpr hab
    rcases hsc with ⟨k, hk⟩
    exact ⟨y' ^ k, Subgroup.zpow_mem G hy'_mem k, hk⟩
  have hreach_inl : ∀ a b : Fin d₁,
      ∃ g ∈ G, g (finSumFinEquiv (Sum.inl a)) = finSumFinEquiv (Sum.inl b) := by
    intro a b
    have h1 := (transitive_iff_yz hxyz₁).mp htr₁ a b
    rcases h1 with ⟨g₁, hg₁, rfl⟩
    induction hg₁ using Subgroup.closure_induction generalizing a with
    | mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with hxy | hxz
      · rw [hxy]; exact hstep_y _ _ ((permSum_sameCycle_inl y₁ y₂ a (y₁ a)).mpr ⟨1, by simp⟩)
      · rw [hxz]; exact ⟨z', hz'_mem, permSum_inl z₁ z₂ a⟩
    | one => exact ⟨1, Subgroup.one_mem G, rfl⟩
    | mul x₁ x₂ _ _ ih1 ih2 =>
      rcases ih2 a with ⟨g2, hg2, heq2⟩
      rcases ih1 (x₂ a) with ⟨g1, hg1, heq1⟩
      exact ⟨g1 * g2, Subgroup.mul_mem G hg1 hg2, by rw [Perm.mul_apply, heq2, heq1]; rfl⟩
    | inv x _ ih =>
      rcases ih (x⁻¹ a) with ⟨g, hg, heq⟩
      rw [perm_apply_inv] at heq
      exact ⟨g⁻¹, Subgroup.inv_mem G hg, (Perm.inv_eq_iff_eq).mpr heq.symm⟩
  have hreach_inr : ∀ a b : Fin d₂,
      ∃ g ∈ G, g (finSumFinEquiv (Sum.inr a)) = finSumFinEquiv (Sum.inr b) := by
    intro a b
    have h2 := (transitive_iff_yz hxyz₂).mp htr₂ a b
    rcases h2 with ⟨g₂, hg₂, rfl⟩
    induction hg₂ using Subgroup.closure_induction generalizing a with
    | mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with hxy | hxz
      · rw [hxy]; exact hstep_y _ _ ((permSum_sameCycle_inr y₁ y₂ a (y₂ a)).mpr ⟨1, by simp⟩)
      · rw [hxz]; exact ⟨z', hz'_mem, permSum_inr z₁ z₂ a⟩
    | one => exact ⟨1, Subgroup.one_mem G, rfl⟩
    | mul x₁ x₂ _ _ ih1 ih2 =>
      rcases ih2 a with ⟨g2, hg2, heq2⟩
      rcases ih1 (x₂ a) with ⟨g1, hg1, heq1⟩
      exact ⟨g1 * g2, Subgroup.mul_mem G hg1 hg2, by rw [Perm.mul_apply, heq2, heq1]; rfl⟩
    | inv x _ ih =>
      rcases ih (x⁻¹ a) with ⟨g, hg, heq⟩
      rw [perm_apply_inv] at heq
      exact ⟨g⁻¹, Subgroup.inv_mem G hg, (Perm.inv_eq_iff_eq).mpr heq.symm⟩
  have hbridge : ∃ g ∈ G, g i₁ = finSumFinEquiv (Sum.inr (y₂ u₂)) := by
    refine ⟨y', hy'_mem, ?_⟩
    change permSum y₁ y₂ (swap i₁ i₂ i₁) = finSumFinEquiv (Sum.inr (y₂ u₂))
    rw [swap_apply_left, permSum_inr]
  intro p q
  obtain ⟨sp, rfl⟩ := finSumFinEquiv.surjective p
  obtain ⟨sq, rfl⟩ := finSumFinEquiv.surjective q
  cases sp with
  | inl a =>
    cases sq with
    | inl b => exact hreach_inl a b
    | inr b =>
      rcases hreach_inl a u₁ with ⟨g1, hg1, heq1⟩
      rcases hbridge with ⟨gb, hgb, heqb⟩
      rcases hreach_inr (y₂ u₂) b with ⟨g2, hg2, heq2⟩
      exact ⟨g2 * gb * g1, Subgroup.mul_mem G (Subgroup.mul_mem G hg2 hgb) hg1, by
        rw [Perm.mul_apply, Perm.mul_apply, heq1, show finSumFinEquiv (Sum.inl u₁) = i₁ from rfl,
          heqb, heq2]⟩
  | inr a =>
    cases sq with
    | inr b => exact hreach_inr a b
    | inl b =>
      rcases hreach_inr a (y₂ u₂) with ⟨g1, hg1, heq1⟩
      rcases hbridge with ⟨gb, hgb, heqb⟩
      rcases hreach_inl u₁ b with ⟨g2, hg2, heq2⟩
      have hbinv : gb⁻¹ (finSumFinEquiv (Sum.inr (y₂ u₂))) = i₁ :=
        (Perm.inv_eq_iff_eq).mpr heqb.symm
      exact ⟨g2 * gb⁻¹ * g1, Subgroup.mul_mem G (Subgroup.mul_mem G hg2 (Subgroup.inv_mem G hgb)) hg1, by
        rw [Perm.mul_apply, Perm.mul_apply, heq1, hbinv,
          show i₁ = finSumFinEquiv (Sum.inl u₁) from rfl, heq2]⟩



private lemma ofFn_split_multiset {n m : ℕ} (hm : m ≤ n) (f : Fin n → ℕ) :
    (List.ofFn f : Multiset ℕ) =
    (List.ofFn (fun i : Fin m => f (Fin.castLE hm i)) : Multiset ℕ) +
    (List.ofFn (fun i : Fin (n - m) => f ⟨m + i.val, by omega⟩) : Multiset ℕ) := by
  rw [Multiset.coe_add]
  apply congrArg (fun l : List ℕ => (l : Multiset ℕ))
  apply List.ext_getElem
  · simp; omega
  · intro i hi1 hi2
    simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
    split_ifs with him
    · rfl
    · congr 1; exact Fin.ext (by dsimp; omega)



private lemma ofFn_snoc_multiset {n : ℕ} (f : Fin n → ℕ) (a : ℕ) :
    (List.ofFn (Fin.snoc f a) : Multiset ℕ) = (List.ofFn f : Multiset ℕ) + {a} := by
  have h : List.ofFn (Fin.snoc f a) = List.ofFn f ++ [a] := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
      split_ifs with hin
      · simp [Fin.snoc, hin]
      · have hi_eq : i = n := by simp at hi1; omega
        subst hi_eq; simp [Fin.snoc]
  rw [h, ← Multiset.coe_add, Multiset.coe_singleton]



private lemma ofFn_update_add_one {n : ℕ} (f : Fin n → ℕ) (i₀ : Fin n) :
    (List.ofFn (Function.update f i₀ (f i₀ + 1)) : Multiset ℕ) + {f i₀} =
    (List.ofFn f : Multiset ℕ) + {f i₀ + 1} := by
  have h1 : ∀ (L : List ℕ) (idx : ℕ) (hidx : idx < L.length),
      (L.set idx (L[idx] + 1) : Multiset ℕ) + {L[idx]} = (L : Multiset ℕ) + {L[idx] + 1} := by
    intro L
    induction L with
    | nil => intro idx hidx; simp at hidx
    | cons a t ih =>
      intro idx hidx
      cases idx with
      | zero =>
        simp only [List.set_cons_zero, List.getElem_cons_zero, multiset_coe_cons_eq]
        rw [← Multiset.singleton_add, ← Multiset.singleton_add]; abel
      | succ k =>
        simp only [List.set_cons_succ, List.getElem_cons_succ, multiset_coe_cons_eq]
        have hk : k < t.length := by simp at hidx; omega
        have hrec := ih k hk
        calc a ::ₘ (t.set k (t[k] + 1) : Multiset ℕ) + {t[k]}
            = a ::ₘ ((t.set k (t[k] + 1) : Multiset ℕ) + {t[k]}) := by rw [Multiset.cons_add]
          _ = a ::ₘ ((t : Multiset ℕ) + {t[k] + 1}) := by rw [hrec]
          _ = a ::ₘ (t : Multiset ℕ) + {t[k] + 1} := by rw [Multiset.cons_add]
  have hset : List.ofFn (Function.update f i₀ (f i₀ + 1)) =
      (List.ofFn f).set i₀.val ((List.ofFn f)[i₀.val]'(by simp) + 1) := by
    apply List.ext_getElem
    · simp
    · intro j hj1 hj2
      simp only [List.getElem_ofFn, List.getElem_set]
      split_ifs with h
      · have hj : (⟨j, by simp at hj1; omega⟩ : Fin n) = i₀ := Fin.ext h.symm
        rw [hj, Function.update_self]
      · exact Function.update_of_ne (fun heq => h (congrArg Fin.val heq).symm) _ _
  have h2 := h1 (List.ofFn f) i₀.val (by simp)
  rw [hset]
  simpa only [List.getElem_ofFn, Fin.eta] using h2



private lemma fin_update_sub_one_sum {n : ℕ} (f : Fin n → ℕ) (i₀ : Fin n) (h : 1 ≤ f i₀) :
    (∑ i, Function.update f i₀ (f i₀ - 1) i) + 1 = ∑ i, f i := by
  have h1 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₀)
  have h2 := Finset.add_sum_erase Finset.univ (Function.update f i₀ (f i₀ - 1)) (Finset.mem_univ i₀)
  have hrest : ∑ x ∈ Finset.univ.erase i₀, Function.update f i₀ (f i₀ - 1) x =
      ∑ x ∈ Finset.univ.erase i₀, f x :=
    Finset.sum_congr rfl (fun x hx => Function.update_of_ne (Finset.ne_of_mem_erase hx) _ _)
  rw [Function.update_self, hrest] at h2
  clear * - h h1 h2; omega



private lemma fin_exists_pos_of_sum_pos {n : ℕ} {f : Fin n → ℕ} (h : 1 ≤ ∑ i, f i) :
    ∃ i : Fin n, 1 ≤ f i := by
  by_contra hnone
  push Not at hnone
  have h0 : ∑ i, f i = 0 := Finset.sum_eq_zero (fun i _ => Nat.lt_one_iff.mp (hnone i))
  clear * - h h0; omega



private lemma multiset_exists_ge_two_of_card_lt_sum {M : Multiset ℕ} (h : M.card < M.sum) :
    ∃ x ∈ M, 2 ≤ x := by
  by_contra hnone
  push Not at hnone
  have hle_gen : ∀ S : Multiset ℕ, (∀ x ∈ S, x < 2) → S.sum ≤ S.card := by
    intro S
    induction S using Multiset.induction_on with
    | empty => intro _; simp
    | cons a s ih =>
      intro hlt
      have ha : a ≤ 1 := Nat.lt_succ_iff.mp (hlt a (Multiset.mem_cons_self a s))
      have hs := ih (fun x hx => hlt x (Multiset.mem_cons_of_mem hx))
      simp only [Multiset.sum_cons, Multiset.card_cons]
      clear * - ha hs; omega
  have hle := hle_gen M hnone
  clear * - h hle; omega



private def HasFacesState (r d s nb nc : ℕ) (F : Fin r → ℕ)
    (bw : Fin nb → ℕ) (bc : Fin nc → ℕ)
    (wTouch : Fin nb → Fin r → Prop) (cTouch : Fin nc → Fin r → Prop)
    (adj : Fin nb → Fin nc → Prop) (b_ext c_ext : Multiset ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (G : Fin r → Fin d) (W : Fin nb → Fin d) (C : Fin nc → Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = (List.ofFn F : Multiset ℕ) + Multiset.replicate s 1 ∧
    (∀ t, oL x (G t) = F t) ∧ (∀ t₁ t₂, t₁ ≠ t₂ → ¬ x.SameCycle (G t₁) (G t₂)) ∧
    (∀ i, oL y (W i) = bw i) ∧ (∀ i₁ i₂, i₁ ≠ i₂ → ¬ y.SameCycle (W i₁) (W i₂)) ∧
    (∀ j, oL z (C j) = bc j) ∧ (∀ j₁ j₂, j₁ ≠ j₂ → ¬ z.SameCycle (C j₁) (C j₂)) ∧
    fullCycleType y = (List.ofFn bw : Multiset ℕ) + b_ext ∧
    fullCycleType z = (List.ofFn bc : Multiset ℕ) + c_ext ∧
    (∀ i t, wTouch i t → ∃ e : Fin d, y.SameCycle (W i) e ∧ x.SameCycle (G t) (y e)) ∧
    (∀ j t, cTouch j t → ∃ e : Fin d, z.SameCycle (C j) e ∧ x.SameCycle (G t) (y e)) ∧
    (∀ i j, adj i j → ∃ e : Fin d, y.SameCycle (W i) e ∧ z.SameCycle (C j) e)



private lemma facesState_cast {r d d' s nb nc : ℕ} {F : Fin r → ℕ}
    {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
    {wTouch : Fin nb → Fin r → Prop} {cTouch : Fin nc → Fin r → Prop}
    {adj : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ}
    (hd : d = d')
    (h : HasFacesState r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext) :
    HasFacesState r d' s nb nc F bw bc wTouch cTouch adj b_ext c_ext := by
  subst hd; exact h



private lemma facesState_to_realizable {r d s nb nc : ℕ} {F : Fin r → ℕ}
    {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
    {wTouch : Fin nb → Fin r → Prop} {cTouch : Fin nc → Fin r → Prop}
    {adj : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ}
    (h : HasFacesState r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = (List.ofFn F : Multiset ℕ) + Multiset.replicate s 1 ∧
      fullCycleType y = (List.ofFn bw : Multiset ℕ) + b_ext ∧
      fullCycleType z = (List.ofFn bc : Multiset ℕ) + c_ext ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases h with ⟨x, y, z, _, _, _, hxyz, htr, hfx, _, _, _, _, _, _, hfy, hfz, _, _, _⟩
  exact ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩



private lemma facesState_weaken {r d s nb nc : ℕ} {F : Fin r → ℕ}
    {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
    {wTouch wTouch' : Fin nb → Fin r → Prop}
    {cTouch cTouch' : Fin nc → Fin r → Prop}
    {adj adj' : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ}
    (hw : ∀ i t, wTouch' i t → wTouch i t)
    (hc : ∀ j t, cTouch' j t → cTouch j t)
    (ha : ∀ i j, adj' i j → adj i j)
    (h : HasFacesState r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext) :
    HasFacesState r d s nb nc F bw bc wTouch' cTouch' adj' b_ext c_ext := by
  rcases h with ⟨x, y, z, G, W, C, hxyz, htr, hfx, hG, hGd, hW, hWd, hC, hCd, hfy, hfz, hwt, hct, hadj⟩
  exact ⟨x, y, z, G, W, C, hxyz, htr, hfx, hG, hGd, hW, hWd, hC, hCd, hfy, hfz,
    fun i t ht => hwt i t (hw i t ht),
    fun j t ht => hct j t (hc j t ht),
    fun i j hij => hadj i j (ha i j hij)⟩



private lemma facesState_congr {r d d' s nb nc : ℕ} {F F' : Fin r → ℕ}
    {bw bw' : Fin nb → ℕ} {bc bc' : Fin nc → ℕ}
    {wTouch wTouch' : Fin nb → Fin r → Prop} {cTouch cTouch' : Fin nc → Fin r → Prop}
    {adj adj' : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ}
    (hd : d = d') (hF : F = F') (hbw : bw = bw') (hbc : bc = bc')
    (hw : ∀ i t, wTouch' i t → wTouch i t)
    (hc : ∀ j t, cTouch' j t → cTouch j t)
    (ha : ∀ i j, adj' i j → adj i j)
    (h : HasFacesState r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext) :
    HasFacesState r d' s nb nc F' bw' bc' wTouch' cTouch' adj' b_ext c_ext := by
  subst hd hF hbw hbc
  exact facesState_weaken hw hc ha h



private lemma facesState_symm_bc {r d s nb nc : ℕ} {F : Fin r → ℕ}
    {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
    {wTouch : Fin nb → Fin r → Prop} {cTouch : Fin nc → Fin r → Prop}
    {adj : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ}
    (h : HasFacesState r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext) :
    HasFacesState r d s nc nb F bc bw cTouch wTouch (fun j i => adj i j) c_ext b_ext := by
  rcases h with ⟨x, y, z, G, W, C, hxyz, htr, hfx, hG, hGd, hW, hWd, hC, hCd, hfy, hfz, hwt, hct, hadj⟩
  have hxyz' : x⁻¹ * z⁻¹ * y⁻¹ = 1 := by
    calc x⁻¹ * z⁻¹ * y⁻¹ = (y * z * x)⁻¹ := by group
      _ = (x⁻¹ * (x * y * z) * x)⁻¹ := by group
      _ = 1 := by rw [hxyz]; group
  have htr' : Transitive x⁻¹ z⁻¹ y⁻¹ := by
    have hsub : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) ≤
        Subgroup.closure ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d))) := by
      rw [Subgroup.closure_le]
      intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl | rfl
      · simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : g⁻¹ ∈ ({g⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d)))))
      · simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : g⁻¹ ∈ ({x⁻¹, z⁻¹, g⁻¹} : Set (Perm (Fin d)))))
      · simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : g⁻¹ ∈ ({x⁻¹, g⁻¹, y⁻¹} : Set (Perm (Fin d)))))
    intro i j
    rcases htr i j with ⟨g, hg, hij⟩
    exact ⟨g, hsub hg, hij⟩
  have hzi : z⁻¹ = x * y := by
    calc z⁻¹ = (x * y * z) * z⁻¹ := by rw [hxyz, one_mul]
      _ = x * y := by group
  have hface_iff : ∀ t e, x⁻¹.SameCycle (G t) (z⁻¹ e) ↔ x.SameCycle (G t) (y e) := by
    intro t e
    rw [sameCycle_inv_iff, hzi, Perm.mul_apply]
    exact ⟨fun hc => hc.trans ⟨-1, by simp⟩, fun hc => hc.trans ⟨1, rfl⟩⟩
  refine ⟨x⁻¹, z⁻¹, y⁻¹, G, C, W, hxyz', htr',
    by rw [fullCycleType_inv, hfx],
    fun t => by rw [oL_inv, hG t],
    fun t₁ t₂ hne hc => hGd t₁ t₂ hne ((sameCycle_inv_iff x _ _).mp hc),
    fun j => by rw [oL_inv, hC j],
    fun j₁ j₂ hne hc => hCd j₁ j₂ hne ((sameCycle_inv_iff z _ _).mp hc),
    fun i => by rw [oL_inv, hW i],
    fun i₁ i₂ hne hc => hWd i₁ i₂ hne ((sameCycle_inv_iff y _ _).mp hc),
    by rw [fullCycleType_inv, hfz],
    by rw [fullCycleType_inv, hfy],
    ?_, ?_, ?_⟩
  · intro j t hj
    rcases hct j t hj with ⟨e, hCe, hge⟩
    exact ⟨e, (sameCycle_inv_iff z _ _).mpr hCe, (hface_iff t e).mpr hge⟩
  · intro i t hi
    rcases hwt i t hi with ⟨e, hWe, hge⟩
    exact ⟨e, (sameCycle_inv_iff y _ _).mpr hWe, (hface_iff t e).mpr hge⟩
  · intro j i hij
    rcases hadj i j hij with ⟨e, hWe, hCe⟩
    exact ⟨e, (sameCycle_inv_iff z _ _).mpr hCe, (sameCycle_inv_iff y _ _).mpr hWe⟩



private lemma facesState_trim {r d s nb₀ nc₀ nb nc : ℕ}
    (hnb : nb₀ ≤ nb) (hnc : nc₀ ≤ nc) {F : Fin r → ℕ}
    {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
    {wTouch : Fin nb → Fin r → Prop} {cTouch : Fin nc → Fin r → Prop}
    {adj : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ}
    (h : HasFacesState r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext) :
    HasFacesState r d s nb₀ nc₀ F
      (fun i => bw (Fin.castLE hnb i)) (fun j => bc (Fin.castLE hnc j))
      (fun i t => wTouch (Fin.castLE hnb i) t) (fun j t => cTouch (Fin.castLE hnc j) t)
      (fun i j => adj (Fin.castLE hnb i) (Fin.castLE hnc j))
      ((List.ofFn (fun i : Fin (nb - nb₀) => bw ⟨nb₀ + i.val, by omega⟩) : Multiset ℕ) + b_ext)
      ((List.ofFn (fun j : Fin (nc - nc₀) => bc ⟨nc₀ + j.val, by omega⟩) : Multiset ℕ) + c_ext) := by
  rcases h with ⟨x, y, z, G, W, C, hxyz, htr, hfx, hG, hGd, hW, hWd, hC, hCd, hfy, hfz, hwt, hct, hadj⟩
  refine ⟨x, y, z, G, fun i => W (Fin.castLE hnb i), fun j => C (Fin.castLE hnc j),
    hxyz, htr, hfx, hG, hGd,
    fun i => hW _, fun i₁ i₂ hne => hWd _ _ (fun heq => hne (Fin.castLE_injective hnb heq)),
    fun j => hC _, fun j₁ j₂ hne => hCd _ _ (fun heq => hne (Fin.castLE_injective hnc heq)),
    by rw [hfy, ofFn_split_multiset hnb bw, add_assoc],
    by rw [hfz, ofFn_split_multiset hnc bc, add_assoc],
    fun i t ht => hwt _ t ht, fun j t ht => hct _ t ht, fun i j hij => hadj _ _ hij⟩



private lemma facesState_add_black_leaf {r d s nb nc : ℕ} {F : Fin r → ℕ}
    {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
    {wTouch : Fin nb → Fin r → Prop} {cTouch : Fin nc → Fin r → Prop}
    {adj : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ}
    (h : HasFacesState r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext)
    (i₀ : Fin nb) (t₀ : Fin r) (hit : wTouch i₀ t₀) :
    HasFacesState r (d + 1) s nb (nc + 1)
      (Function.update F t₀ (F t₀ + 1))
      (Function.update bw i₀ (bw i₀ + 1)) (Fin.snoc bc 1)
      wTouch (Fin.snoc cTouch (fun t => t = t₀))
      (fun i j => j.lastCases (i = i₀) (fun j0 => adj i j0))
      b_ext c_ext := by
  rcases h with ⟨x, y, z, G, W, C, hxyz, htr, hfx, hG, hGd, hW, hWd, hC, hCd, hfy, hfz, hwt, hct, hadj⟩
  rcases hwt i₀ t₀ hit with ⟨u, hWu, hGu⟩
  rcases lift_opW hxyz htr u with
    ⟨hxyz', htr', hfx', hfy', hfz', _, hoLz0, _, hy_other, hy_same, hz_pres⟩
  let ty := swap (y u).succ (0 : Fin (d + 1))
  let tsw := swap u.succ (0 : Fin (d + 1))
  let x' := ext0 x * ty
  let y' := ext0 y * tsw
  let z' := ext0 z
  have hnx : ¬ (ext0 x).SameCycle (y u).succ 0 := ext0_not_sameCycle_zero x (y u)
  have hx'_same : ∀ e : Fin d, x.SameCycle (G t₀) e →
      x'.SameCycle (G t₀).succ e.succ ∧ oL x' e.succ = F t₀ + 1 := by
    intro e he
    have h1 : (ext0 x).SameCycle (y u).succ (G t₀).succ :=
      (ext0_sameCycle_succ x (y u) (G t₀)).mpr hGu.symm
    have h2 : (ext0 x).SameCycle (y u).succ e.succ :=
      (ext0_sameCycle_succ x (y u) e).mpr (hGu.symm.trans he)
    have hsc1 : x'.SameCycle (y u).succ (G t₀).succ :=
      (sameCycle_mul_swap (ext0 x) hnx (G t₀).succ).mpr (Or.inl h1)
    have hsc2 : x'.SameCycle (y u).succ e.succ :=
      (sameCycle_mul_swap (ext0 x) hnx e.succ).mpr (Or.inl h2)
    refine ⟨hsc1.symm.trans hsc2, ?_⟩
    rw [← oL_of_sameCycle hsc2, oL_mul_swap_left (ext0 x) hnx, ext0_oL_succ, ext0_oL_zero,
      ← oL_of_sameCycle hGu, hG t₀]
  have hx'_t0_0 : x'.SameCycle (G t₀).succ 0 := by
    have h1 : x'.SameCycle (y u).succ (G t₀).succ :=
      (sameCycle_mul_swap (ext0 x) hnx (G t₀).succ).mpr
        (Or.inl ((ext0_sameCycle_succ x (y u) (G t₀)).mpr hGu.symm))
    have h2 : x'.SameCycle (y u).succ 0 :=
      (sameCycle_mul_swap (ext0 x) hnx 0).mpr (Or.inr (SameCycle.refl _ 0))
    exact h1.symm.trans h2
  have hx'_other : ∀ t : Fin r, t ≠ t₀ →
      (∀ e : Fin d, x'.SameCycle (G t).succ e.succ ↔ x.SameCycle (G t) e) ∧
      oL x' (G t).succ = F t ∧ ¬ x'.SameCycle (G t₀).succ (G t).succ := by
    intro t ht
    have hne : ¬ x.SameCycle (G t₀) (G t) := hGd t₀ t ht.symm
    have ha : ¬ (ext0 x).SameCycle (y u).succ (G t).succ := fun hc =>
      hne (hGu.trans ((ext0_sameCycle_succ x (y u) (G t)).mp hc))
    have hb : ¬ (ext0 x).SameCycle (0 : Fin (d + 1)) (G t).succ := fun hc =>
      ext0_not_sameCycle_zero x (G t) hc.symm
    refine ⟨fun e => by rw [sameCycle_mul_swap_other (ext0 x) ha hb, ext0_sameCycle_succ],
      by rw [oL_mul_swap_other (ext0 x) ha hb, ext0_oL_succ, hG t], ?_⟩
    intro hsc
    have h1 : x'.SameCycle (y u).succ (G t₀).succ :=
      (sameCycle_mul_swap (ext0 x) hnx (G t₀).succ).mpr
        (Or.inl ((ext0_sameCycle_succ x (y u) (G t₀)).mpr hGu.symm))
    rcases (sameCycle_mul_swap (ext0 x) hnx (G t).succ).mp (h1.trans hsc) with hca | hcb
    · exact ha hca
    · exact hb hcb
  have hoL_xyu : oL x (y u) = F t₀ := by rw [← oL_of_sameCycle hGu, hG t₀]
  have hfx_new : fullCycleType x' =
      (List.ofFn (Function.update F t₀ (F t₀ + 1)) : Multiset ℕ) + Multiset.replicate s 1 := by
    rw [hoL_xyu, hfx] at hfx'
    have hupd := ofFn_update_add_one F t₀
    have h1 : fullCycleType x' + {F t₀} =
        ((List.ofFn (Function.update F t₀ (F t₀ + 1)) : Multiset ℕ) + Multiset.replicate s 1) + {F t₀} := by
      calc fullCycleType x' + {F t₀}
          = (List.ofFn F : Multiset ℕ) + Multiset.replicate s 1 + {F t₀ + 1} := hfx'
        _ = ((List.ofFn F : Multiset ℕ) + {F t₀ + 1}) + Multiset.replicate s 1 := by abel
        _ = ((List.ofFn (Function.update F t₀ (F t₀ + 1)) : Multiset ℕ) + {F t₀}) +
              Multiset.replicate s 1 := by rw [← hupd]
        _ = ((List.ofFn (Function.update F t₀ (F t₀ + 1)) : Multiset ℕ) +
              Multiset.replicate s 1) + {F t₀} := by abel
    exact add_right_cancel h1
  have hoL_yu : oL y u = bw i₀ := by rw [← oL_of_sameCycle hWu, hW i₀]
  have hfy_new : fullCycleType y' =
      (List.ofFn (Function.update bw i₀ (bw i₀ + 1)) : Multiset ℕ) + b_ext := by
    rw [hoL_yu, hfy] at hfy'
    have hupd := ofFn_update_add_one bw i₀
    have h1 : fullCycleType y' + {bw i₀} =
        ((List.ofFn (Function.update bw i₀ (bw i₀ + 1)) : Multiset ℕ) + b_ext) + {bw i₀} := by
      calc fullCycleType y' + {bw i₀}
          = (List.ofFn bw : Multiset ℕ) + b_ext + {bw i₀ + 1} := hfy'
        _ = ((List.ofFn bw : Multiset ℕ) + {bw i₀ + 1}) + b_ext := by abel
        _ = ((List.ofFn (Function.update bw i₀ (bw i₀ + 1)) : Multiset ℕ) + {bw i₀}) + b_ext := by
            rw [← hupd]
        _ = ((List.ofFn (Function.update bw i₀ (bw i₀ + 1)) : Multiset ℕ) + b_ext) + {bw i₀} := by abel
    exact add_right_cancel h1
  have hfz_new : fullCycleType z' = (List.ofFn (Fin.snoc bc 1) : Multiset ℕ) + c_ext := by
    rw [hfz', hfz, ofFn_snoc_multiset]; abel
  let G' : Fin r → Fin (d + 1) := fun t => (G t).succ
  let W' : Fin nb → Fin (d + 1) := fun i => (W i).succ
  let C' : Fin (nc + 1) → Fin (d + 1) := Fin.snoc (fun j => (C j).succ) 0
  have hy'_same_succ : ∀ e : Fin d, y'.SameCycle u.succ e.succ ↔ y.SameCycle u e := fun e =>
    sameCycle_mul_swap_zero_iff y u u e
  have hy'_map_succ : ∀ t : Fin r, ∀ e : Fin d,
      x.SameCycle (G t) (y e) → x'.SameCycle (G' t) (y' e.succ) := by
    intro t e hge
    by_cases heu : e = u
    · subst heu
      have ht_eq : t = t₀ := by
        by_contra hne
        exact hGd t₀ t (Ne.symm hne) (hGu.trans hge.symm)
      subst ht_eq
      have hy0 : y' e.succ = 0 := by simp [y', tsw, ext0_zero]
      rw [hy0]; exact hx'_t0_0
    · have hne : e.succ ≠ u.succ := fun hc => heu (Fin.succ_injective _ hc)
      have hye : y' e.succ = (y e).succ := by
        simp [y', tsw, swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero e), ext0_succ]
      rw [hye]
      by_cases ht : t = t₀
      · subst ht; exact (hx'_same (y e) hge).1
      · exact ((hx'_other t ht).1 (y e)).mpr hge
  refine ⟨x', y', z', G', W', C', hxyz', htr', hfx_new, ?_, ?_, ?_, ?_, ?_, ?_,
    hfy_new, hfz_new, ?_, ?_, ?_⟩
  · intro t
    by_cases ht : t = t₀
    · subst ht; simp only [G', Function.update_self]; exact (hx'_same (G t) (SameCycle.refl _ _)).2
    · simp only [G', Function.update_of_ne ht]; exact (hx'_other t ht).2.1
  · intro t₁ t₂ hne
    by_cases h1 : t₁ = t₀
    · subst h1; exact (hx'_other t₂ hne.symm).2.2
    · by_cases h2 : t₂ = t₀
      · subst h2; intro hc; exact (hx'_other t₁ h1).2.2 hc.symm
      · intro hc; exact hGd t₁ t₂ hne (((hx'_other t₁ h1).1 (G t₂)).mp hc)
  · intro i
    by_cases hi : i = i₀
    · subst hi; simp only [W', Function.update_self]
      rw [(hy_same (W i) hWu.symm).1, hW i]
    · simp only [W', Function.update_of_ne hi]
      have hns : ¬ y.SameCycle u (W i) := fun hc => hWd i₀ i (Ne.symm hi) (hWu.trans hc)
      rw [(hy_other (W i) hns).1, hW i]
  · intro i₁ i₂ hne hsc
    exact hWd i₁ i₂ hne ((sameCycle_mul_swap_zero_iff y u (W i₁) (W i₂)).mp hsc)
  · intro j
    induction j using Fin.lastCases with
    | last => simp only [C', Fin.snoc_last]; exact hoLz0
    | cast j0 => simp only [C', Fin.snoc_castSucc]; rw [(hz_pres (C j0)).1, hC j0]
  · intro j₁ j₂
    induction j₁ using Fin.lastCases with
    | last =>
      induction j₂ using Fin.lastCases with
      | last => intro hne; exact absurd rfl hne
      | cast j0 =>
        intro _ hsc; simp only [C', Fin.snoc_last, Fin.snoc_castSucc] at hsc
        exact ext0_not_sameCycle_zero z (C j0) hsc.symm
    | cast i0 =>
      induction j₂ using Fin.lastCases with
      | last =>
        intro _ hsc; simp only [C', Fin.snoc_last, Fin.snoc_castSucc] at hsc
        exact ext0_not_sameCycle_zero z (C i0) hsc
      | cast j0 =>
        intro hne hsc; simp only [C', Fin.snoc_castSucc] at hsc
        exact hCd i0 j0 (fun hc => hne (by rw [hc])) (((hz_pres (C i0)).2 (C j0)).mp hsc)
  · intro i t ht
    rcases hwt i t ht with ⟨e, hWe, hge⟩
    exact ⟨e.succ, (sameCycle_mul_swap_zero_iff y u (W i) e).mpr hWe, hy'_map_succ t e hge⟩
  · intro j t
    induction j using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last, C']
      rintro rfl
      refine ⟨0, SameCycle.refl _ _, ?_⟩
      have hy0 : y' 0 = (y u).succ := by simp [y', tsw, ext0_succ]
      rw [hy0]; exact (hx'_same (y u) hGu).1
    | cast j0 =>
      simp only [Fin.snoc_castSucc, C']
      intro hj
      rcases hct j0 t hj with ⟨e, hCe, hge⟩
      exact ⟨e.succ, ((hz_pres (C j0)).2 e).mpr hCe, hy'_map_succ t e hge⟩
  · intro i j
    induction j using Fin.lastCases with
    | last =>
      simp only [C', Fin.snoc_last, Fin.lastCases_last]
      rintro rfl
      have hsc_u0 : y'.SameCycle u.succ 0 :=
        (sameCycle_mul_swap (ext0 y) (ext0_not_sameCycle_zero y u) 0).mpr (Or.inr (SameCycle.refl _ 0))
      have hsc_Wi_u : y'.SameCycle (W i).succ u.succ :=
        (sameCycle_mul_swap_zero_iff y u (W i) u).mpr hWu
      exact ⟨0, hsc_Wi_u.trans hsc_u0, SameCycle.refl _ _⟩
    | cast j0 =>
      simp only [C', Fin.snoc_castSucc, Fin.lastCases_castSucc]
      intro hij
      rcases hadj i j0 hij with ⟨e, hWe, hCe⟩
      exact ⟨e.succ, (sameCycle_mul_swap_zero_iff y u (W i) e).mpr hWe, ((hz_pres (C j0)).2 e).mpr hCe⟩



private lemma facesState_add_white_leaf {r d s nb nc : ℕ} {F : Fin r → ℕ}
    {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
    {wTouch : Fin nb → Fin r → Prop} {cTouch : Fin nc → Fin r → Prop}
    {adj : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ}
    (h : HasFacesState r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext)
    (j₀ : Fin nc) (t₀ : Fin r) (hjt : cTouch j₀ t₀) :
    HasFacesState r (d + 1) s (nb + 1) nc
      (Function.update F t₀ (F t₀ + 1))
      (Fin.snoc bw 1) (Function.update bc j₀ (bc j₀ + 1))
      (Fin.snoc wTouch (fun t => t = t₀)) cTouch
      (fun i j => i.lastCases (j = j₀) (fun i0 => adj i0 j))
      b_ext c_ext :=
  facesState_symm_bc (facesState_add_black_leaf (facesState_symm_bc h) j₀ t₀ hjt)



private lemma facesState_add_digon {r d s nb nc : ℕ} {F : Fin r → ℕ}
    {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
    {wTouch : Fin nb → Fin r → Prop} {cTouch : Fin nc → Fin r → Prop}
    {adj : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ}
    (h : HasFacesState r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext)
    (i₀ : Fin nb) (j₀ : Fin nc) (hadj0 : adj i₀ j₀) :
    HasFacesState r (d + 1) (s + 1) nb nc F
      (Function.update bw i₀ (bw i₀ + 1)) (Function.update bc j₀ (bc j₀ + 1))
      wTouch cTouch adj b_ext c_ext := by
  rcases h with ⟨x, y, z, G, W, C, hxyz, htr, hfx, hG, hGd, hW, hWd, hC, hCd, hfy, hfz, hwt, hct, hadj⟩
  rcases hadj i₀ j₀ hadj0 with ⟨u, hWu, hCu⟩
  rcases lift_opA hxyz htr u with
    ⟨hxyz', htr', hfx', hfy', hfz', hy_other, hy_same, hz_other, hz_same⟩
  let tsw := swap u.succ (0 : Fin (d + 1))
  let x' := tsw * ext0 x * tsw
  let y' := tsw * ext0 y
  let z' := ext0 z * tsw
  have htsw_inv : tsw * tsw = 1 := swap_mul_self _ _
  have hsc_x' : ∀ a b : Fin (d + 1), x'.SameCycle a b ↔ (ext0 x).SameCycle (tsw a) (tsw b) := by
    intro a b
    have hpow : ∀ n : ℤ, x' ^ n = tsw * (ext0 x ^ n) * tsw := fun n => by
      have h1 : x' = tsw * ext0 x * tsw⁻¹ := by rw [swap_inv]
      rw [h1, conj_zpow, swap_inv]
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      have h1 := congrArg tsw hn
      rw [hpow n, Perm.mul_apply, Perm.mul_apply, swap_apply_self] at h1
      exact h1
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      rw [hpow n, Perm.mul_apply, Perm.mul_apply, hn, swap_apply_self]
  have hoL_x' : ∀ a : Fin (d + 1), oL x' a = oL (ext0 x) (tsw a) := by
    intro a
    simp only [oL]
    refine Finset.card_bij (fun v _ => tsw v) ?_ ?_ ?_
    · intro v hv; rw [mem_orbSet] at hv ⊢; exact (hsc_x' a v).mp hv
    · intro v1 _ v2 _ h; exact tsw.injective h
    · intro b hb; refine ⟨tsw b, ?_, swap_apply_self _ _ b⟩
      rw [mem_orbSet] at hb ⊢; exact (hsc_x' a (tsw b)).mpr (by simpa [tsw] using hb)
  have hfx_new : fullCycleType x' = (List.ofFn F : Multiset ℕ) + Multiset.replicate (s + 1) 1 := by
    rw [hfx', hfx, Multiset.replicate_succ]; simp only [← Multiset.singleton_add]; abel
  have hoL_yu : oL y u = bw i₀ := by rw [← oL_of_sameCycle hWu, hW i₀]
  have hfy_new : fullCycleType y' =
      (List.ofFn (Function.update bw i₀ (bw i₀ + 1)) : Multiset ℕ) + b_ext := by
    rw [hoL_yu, hfy] at hfy'
    have hupd := ofFn_update_add_one bw i₀
    have h1 : fullCycleType y' + {bw i₀} =
        ((List.ofFn (Function.update bw i₀ (bw i₀ + 1)) : Multiset ℕ) + b_ext) + {bw i₀} := by
      calc fullCycleType y' + {bw i₀}
          = (List.ofFn bw : Multiset ℕ) + b_ext + {bw i₀ + 1} := hfy'
        _ = ((List.ofFn bw : Multiset ℕ) + {bw i₀ + 1}) + b_ext := by abel
        _ = ((List.ofFn (Function.update bw i₀ (bw i₀ + 1)) : Multiset ℕ) + {bw i₀}) + b_ext := by
            rw [← hupd]
        _ = ((List.ofFn (Function.update bw i₀ (bw i₀ + 1)) : Multiset ℕ) + b_ext) + {bw i₀} := by abel
    exact add_right_cancel h1
  have hoL_zu : oL z u = bc j₀ := by rw [← oL_of_sameCycle hCu, hC j₀]
  have hfz_new : fullCycleType z' =
      (List.ofFn (Function.update bc j₀ (bc j₀ + 1)) : Multiset ℕ) + c_ext := by
    rw [hoL_zu, hfz] at hfz'
    have hupd := ofFn_update_add_one bc j₀
    have h1 : fullCycleType z' + {bc j₀} =
        ((List.ofFn (Function.update bc j₀ (bc j₀ + 1)) : Multiset ℕ) + c_ext) + {bc j₀} := by
      calc fullCycleType z' + {bc j₀}
          = (List.ofFn bc : Multiset ℕ) + c_ext + {bc j₀ + 1} := hfz'
        _ = ((List.ofFn bc : Multiset ℕ) + {bc j₀ + 1}) + c_ext := by abel
        _ = ((List.ofFn (Function.update bc j₀ (bc j₀ + 1)) : Multiset ℕ) + {bc j₀}) + c_ext := by
            rw [← hupd]
        _ = ((List.ofFn (Function.update bc j₀ (bc j₀ + 1)) : Multiset ℕ) + c_ext) + {bc j₀} := by abel
    exact add_right_cancel h1
  let G' : Fin r → Fin (d + 1) := fun t => tsw (G t).succ
  let W' : Fin nb → Fin (d + 1) := fun i => (W i).succ
  let C' : Fin nc → Fin (d + 1) := fun j => (C j).succ
  refine ⟨x', y', z', G', W', C', hxyz', htr', hfx_new, ?_, ?_, ?_, ?_, ?_, ?_,
    hfy_new, hfz_new, ?_, ?_, ?_⟩
  · intro t; rw [hoL_x', show tsw (G' t) = (G t).succ by simp [G', tsw], ext0_oL_succ, hG t]
  · intro t₁ t₂ hne hsc
    rw [hsc_x'] at hsc
    simp only [G', tsw, swap_apply_self] at hsc
    exact hGd t₁ t₂ hne ((ext0_sameCycle_succ x _ _).mp hsc)
  · intro i
    by_cases hi : i = i₀
    · subst hi; simp only [W', Function.update_self]; rw [(hy_same (W i) hWu.symm).1, hW i]
    · simp only [W', Function.update_of_ne hi]
      have hns : ¬ y.SameCycle u (W i) := fun hc => hWd i₀ i (Ne.symm hi) (hWu.trans hc)
      rw [(hy_other (W i) hns).1, hW i]
  · intro i₁ i₂ hne hsc
    exact hWd i₁ i₂ hne ((sameCycle_swap_zero_mul_iff y u (W i₁) (W i₂)).mp hsc)
  · intro j
    by_cases hj : j = j₀
    · subst hj; simp only [C', Function.update_self]; rw [(hz_same (C j) hCu.symm).1, hC j]
    · simp only [C', Function.update_of_ne hj]
      have hns : ¬ z.SameCycle u (C j) := fun hc => hCd j₀ j (Ne.symm hj) (hCu.trans hc)
      rw [(hz_other (C j) hns).1, hC j]
  · intro j₁ j₂ hne hsc
    exact hCd j₁ j₂ hne ((sameCycle_mul_swap_zero_iff z u (C j₁) (C j₂)).mp hsc)
  · intro i t ht
    rcases hwt i t ht with ⟨e, hWe, hge⟩
    refine ⟨e.succ, (sameCycle_swap_zero_mul_iff y u (W i) e).mpr hWe, ?_⟩
    rw [hsc_x']
    have hye : tsw (y' e.succ) = (y e).succ := by simp [y', tsw, ext0_succ]
    rw [hye, show tsw (G' t) = (G t).succ by simp [G', tsw]]
    exact (ext0_sameCycle_succ x _ _).mpr hge
  · intro j t ht
    rcases hct j t ht with ⟨e, hCe, hge⟩
    refine ⟨e.succ, (sameCycle_mul_swap_zero_iff z u (C j) e).mpr hCe, ?_⟩
    rw [hsc_x']
    have hye : tsw (y' e.succ) = (y e).succ := by simp [y', tsw, ext0_succ]
    rw [hye, show tsw (G' t) = (G t).succ by simp [G', tsw]]
    exact (ext0_sameCycle_succ x _ _).mpr hge
  · intro i j hij
    rcases hadj i j hij with ⟨e, hWe, hCe⟩
    exact ⟨e.succ, (sameCycle_swap_zero_mul_iff y u (W i) e).mpr hWe,
      (sameCycle_mul_swap_zero_iff z u (C j) e).mpr hCe⟩



private lemma facesState_add_digons (k : ℕ) {r d s nb nc : ℕ} {F : Fin r → ℕ}
    {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
    {wTouch : Fin nb → Fin r → Prop} {cTouch : Fin nc → Fin r → Prop}
    {adj : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ}
    (h : HasFacesState r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext)
    (i₀ : Fin nb) (j₀ : Fin nc) (hadj0 : adj i₀ j₀) :
    HasFacesState r (d + k) (s + k) nb nc F
      (Function.update bw i₀ (bw i₀ + k)) (Function.update bc j₀ (bc j₀ + k))
      wTouch cTouch adj b_ext c_ext := by
  induction k with
  | zero =>
    simpa [Function.update_eq_self] using h
  | succ k ih =>
    have h1 := facesState_add_digon ih i₀ j₀ hadj0
    have hbw : Function.update (Function.update bw i₀ (bw i₀ + k)) i₀
        (Function.update bw i₀ (bw i₀ + k) i₀ + 1) = Function.update bw i₀ (bw i₀ + (k + 1)) := by
      simp [Function.update_self, Function.update_idem, add_assoc]
    have hbc : Function.update (Function.update bc j₀ (bc j₀ + k)) j₀
        (Function.update bc j₀ (bc j₀ + k) j₀ + 1) = Function.update bc j₀ (bc j₀ + (k + 1)) := by
      simp [Function.update_self, Function.update_idem, add_assoc]
    rw [hbw, hbc] at h1
    simpa [add_assoc] using h1



private lemma facesState_attach_digon_C {r d s nb nc y : ℕ} (hy : 1 ≤ y) {F : Fin r → ℕ}
    {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
    {wTouch : Fin nb → Fin r → Prop} {cTouch : Fin nc → Fin r → Prop}
    {adj : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ}
    (h : HasFacesState r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext)
    (i₀ : Fin nb) (t₀ : Fin r) (hit : wTouch i₀ t₀) :
    HasFacesState r (d + y) (s + (y - 1)) nb nc
      (Function.update F t₀ (F t₀ + 1))
      (Function.update bw i₀ (bw i₀ + y)) bc
      wTouch cTouch adj b_ext ({y} + c_ext) := by
  have h1 := facesState_add_black_leaf h i₀ t₀ hit
  have h2 := facesState_add_digons (y - 1) h1 i₀ (Fin.last nc) (by simp)
  have h3 := facesState_trim (le_refl nb) (Nat.le_succ nc) h2
  have hlen : d + 1 + (y - 1) = d + y := by clear * - hy; omega
  have hbw_eq : (fun i => Function.update (Function.update bw i₀ (bw i₀ + 1)) i₀
      (Function.update bw i₀ (bw i₀ + 1) i₀ + (y - 1)) (Fin.castLE le_rfl i)) =
      Function.update bw i₀ (bw i₀ + y) := by
    funext i
    by_cases hi : i = i₀
    · subst hi; simp; clear * - hy; omega
    · simp [hi]
  have hbc_eq : (fun j : Fin nc => Function.update (Fin.snoc bc 1 : Fin (nc + 1) → ℕ) (Fin.last nc)
      ((Fin.snoc bc 1 : Fin (nc + 1) → ℕ) (Fin.last nc) + (y - 1)) (Fin.castLE (Nat.le_succ nc) j)) = bc := by
    funext j
    have hne : Fin.castLE (Nat.le_succ nc) j ≠ Fin.last nc := Fin.castSucc_ne_last j
    rw [Function.update_of_ne hne]
    exact Fin.snoc_castSucc _ _ j
  have hcext_eq :
      (List.ofFn (fun j : Fin (nc + 1 - nc) => Function.update (Fin.snoc bc 1 : Fin (nc + 1) → ℕ) (Fin.last nc)
        ((Fin.snoc bc 1 : Fin (nc + 1) → ℕ) (Fin.last nc) + (y - 1)) ⟨nc + j.val, by omega⟩) : Multiset ℕ) = {y} := by
    have hsub : nc + 1 - nc = 1 := by omega
    have hL : List.ofFn (fun j : Fin (nc + 1 - nc) => Function.update (Fin.snoc bc 1 : Fin (nc + 1) → ℕ) (Fin.last nc)
        ((Fin.snoc bc 1 : Fin (nc + 1) → ℕ) (Fin.last nc) + (y - 1)) ⟨nc + j.val, by omega⟩) = [y] := by
      apply List.ext_getElem
      · simp
      · intro k hk1 hk2
        have hk0 : k = 0 := by simp at hk2; omega
        subst hk0
        simp only [List.getElem_ofFn, List.getElem_cons_zero]
        have hlast : (⟨nc + 0, by omega⟩ : Fin (nc + 1)) = Fin.last nc := Fin.ext (by simp)
        rw [hlast, Function.update_self, Fin.snoc_last]; clear * - hy; omega
    rw [hL]; rfl
  have hbext_eq :
      (List.ofFn (fun i : Fin (nb - nb) => Function.update (Function.update bw i₀ (bw i₀ + 1)) i₀
        (Function.update bw i₀ (bw i₀ + 1) i₀ + (y - 1)) ⟨nb + i.val, by omega⟩) : Multiset ℕ) = 0 := by
    have : nb - nb = 0 := Nat.sub_self nb
    have hL : (List.ofFn (fun i : Fin (nb - nb) =>
        Function.update (Function.update bw i₀ (bw i₀ + 1)) i₀
          (Function.update bw i₀ (bw i₀ + 1) i₀ + (y - 1)) ⟨nb + i.val, by omega⟩)).length = 0 := by
      simp
    rw [List.eq_nil_of_length_eq_zero hL]; rfl
  have hct_eq : (fun j t => (Fin.snoc cTouch (fun t => t = t₀) : Fin (nc + 1) → Fin r → Prop)
      (Fin.castLE (Nat.le_succ nc) j) t) = cTouch := by
    funext j t; exact congrFun (Fin.snoc_castSucc _ _ j) t
  have hadj_eq : (fun i j => (Fin.castLE (Nat.le_succ nc) j).lastCases (Fin.castLE le_rfl i = i₀)
      (fun j0 => adj (Fin.castLE le_rfl i) j0)) = adj := by
    funext i j
    have hcast : Fin.castLE (Nat.le_succ nc) j = Fin.castSucc j := Fin.ext rfl
    rw [hcast, Fin.lastCases_castSucc]; rfl
  rw [hbw_eq, hbc_eq, hcext_eq, hbext_eq, zero_add, hct_eq, hadj_eq] at h3
  exact facesState_cast hlen h3



private lemma ofFn_update_add_k {n : ℕ} (f : Fin n → ℕ) (i₀ : Fin n) (k : ℕ) :
    (List.ofFn (Function.update f i₀ (f i₀ + k)) : Multiset ℕ) + {f i₀} =
    (List.ofFn f : Multiset ℕ) + {f i₀ + k} := by
  induction k with
  | zero => simp [Function.update_eq_self]
  | succ k ih =>
    have hstep := ofFn_update_add_one (Function.update f i₀ (f i₀ + k)) i₀
    simp only [Function.update_self, Function.update_idem] at hstep
    have h1 : (List.ofFn (Function.update f i₀ (f i₀ + (k + 1))) : Multiset ℕ) + {f i₀} + {f i₀ + k} =
        ((List.ofFn f : Multiset ℕ) + {f i₀ + (k + 1)}) + {f i₀ + k} := by
      calc (List.ofFn (Function.update f i₀ (f i₀ + (k + 1))) : Multiset ℕ) + {f i₀} + {f i₀ + k}
          = ((List.ofFn (Function.update f i₀ (f i₀ + k + 1)) : Multiset ℕ) + {f i₀ + k}) + {f i₀} := by
              rw [show f i₀ + (k + 1) = f i₀ + k + 1 by omega]; abel
        _ = ((List.ofFn (Function.update f i₀ (f i₀ + k)) : Multiset ℕ) + {f i₀ + k + 1}) + {f i₀} := by
              rw [hstep]
        _ = ((List.ofFn (Function.update f i₀ (f i₀ + k)) : Multiset ℕ) + {f i₀}) + {f i₀ + (k + 1)} := by
              rw [show f i₀ + k + 1 = f i₀ + (k + 1) by omega]; abel
        _ = ((List.ofFn f : Multiset ℕ) + {f i₀ + k}) + {f i₀ + (k + 1)} := by rw [ih]
        _ = ((List.ofFn f : Multiset ℕ) + {f i₀ + (k + 1)}) + {f i₀ + k} := by abel
    exact add_right_cancel h1



private lemma facesState_glue_multiTree_W {r d₁ d₂ s nb nc e k₂ : ℕ} {F : Fin r → ℕ}
    {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
    {wTouch : Fin nb → Fin r → Prop} {cTouch : Fin nc → Fin r → Prop}
    {adj : Fin nb → Fin nc → Prop} {b_ext c_ext B C : Multiset ℕ}
    (hk₂ : (e ::ₘ B).card + C.card - 1 = k₂)
    (h1 : HasFacesState r d₁ s nb nc F bw bc wTouch cTouch adj b_ext c_ext)
    (i₀ : Fin nb) (t₀ : Fin r) (hit : wTouch i₀ t₀)
    (h2 : HasMultiTree d₂ (e ::ₘ B) C) :
    HasFacesState r (d₁ + d₂) (s + (d₂ - k₂)) nb nc
      (Function.update F t₀ (F t₀ + k₂))
      (Function.update bw i₀ (bw i₀ + e)) bc
      wTouch cTouch adj (b_ext + B) (c_ext + C) := by
  rcases h1 with ⟨x₁, y₁, z₁, G, W, C₁, hxyz₁, htr₁, hfx₁, hG, hGd, hW, hWd, hC, hCd,
    hfy₁, hfz₁, hwt, hct, hadj⟩
  rcases hwt i₀ t₀ hit with ⟨u₁, hWu₁, hGu₁⟩
  rcases h2 with ⟨x₂, y₂, z₂, g₂, hxyz₂, htr₂, hgoL₂, hfx₂, hfy₂, hfz₂, hyf₂, _⟩
  rw [hk₂] at hgoL₂ hfx₂
  have he_mem : e ∈ fullCycleType y₂ := by rw [hfy₂]; exact Multiset.mem_cons_self _ _
  rcases exists_mem_oL_of_mem_fullCycleType he_mem with ⟨u₂0, hu₂0⟩
  rcases hyf₂ u₂0 with ⟨u₂, hyu₂_sc, hxu₂_sc⟩
  have hyu₂ : oL y₂ u₂ = e := by rw [← oL_of_sameCycle hyu₂_sc, hu₂0]
  have hxu₂ : oL x₂ (y₂ u₂) = k₂ := by rw [← oL_of_sameCycle hxu₂_sc, hgoL₂]
  let i₁ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl u₁)
  let i₂ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr u₂)
  let j₁ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl (y₁ u₁))
  let j₂ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr (y₂ u₂))
  let x' := permSum x₁ x₂ * swap j₁ j₂
  let y' := permSum y₁ y₂ * swap i₁ i₂
  let z' := permSum z₁ z₂
  have hxyz' : x' * y' * z' = 1 := permSum_glue_alg hxyz₁ hxyz₂ u₁ u₂
  have htr' : Transitive x' y' z' := permSum_glue_transitive hxyz₁ hxyz₂ htr₁ htr₂ u₁ u₂
  have hny : ¬ (permSum y₁ y₂).SameCycle i₁ i₂ := permSum_not_sameCycle_lr y₁ y₂ u₁ u₂
  have hnx : ¬ (permSum x₁ x₂).SameCycle j₁ j₂ := permSum_not_sameCycle_lr x₁ x₂ (y₁ u₁) (y₂ u₂)
  have hxu₁ : oL x₁ (y₁ u₁) = F t₀ := by rw [← oL_of_sameCycle hGu₁, hG t₀]
  have hyu₁ : oL y₁ u₁ = bw i₀ := by rw [← oL_of_sameCycle hWu₁, hW i₀]
  have hfx_new : fullCycleType x' =
      (List.ofFn (Function.update F t₀ (F t₀ + k₂)) : Multiset ℕ) +
      Multiset.replicate (s + (d₂ - k₂)) 1 := by
    have hm := fullCycleType_mul_swap (permSum x₁ x₂) hnx
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfx₁, hfx₂, hxu₁, hxu₂] at hm
    have hupd := ofFn_update_add_k F t₀ k₂
    have hcancel : fullCycleType x' + ({F t₀} + {k₂}) =
        ((List.ofFn (Function.update F t₀ (F t₀ + k₂)) : Multiset ℕ) +
          Multiset.replicate (s + (d₂ - k₂)) 1) + ({F t₀} + {k₂}) := by
      calc fullCycleType x' + ({F t₀} + {k₂})
          = fullCycleType x' + {F t₀, k₂} := rfl
        _ = ((List.ofFn F : Multiset ℕ) + Multiset.replicate s 1) +
            (k₂ ::ₘ Multiset.replicate (d₂ - k₂) 1) + {F t₀ + k₂} := hm
        _ = ((List.ofFn F : Multiset ℕ) + {F t₀ + k₂}) +
            (Multiset.replicate s 1 + Multiset.replicate (d₂ - k₂) 1) + {k₂} := by
              simp only [← Multiset.singleton_add]; abel
        _ = ((List.ofFn (Function.update F t₀ (F t₀ + k₂)) : Multiset ℕ) + {F t₀}) +
            Multiset.replicate (s + (d₂ - k₂)) 1 + {k₂} := by
              rw [← hupd, ← Multiset.replicate_add]
        _ = ((List.ofFn (Function.update F t₀ (F t₀ + k₂)) : Multiset ℕ) +
            Multiset.replicate (s + (d₂ - k₂)) 1) + ({F t₀} + {k₂}) := by abel
    exact add_right_cancel hcancel
  have hfy_new : fullCycleType y' =
      (List.ofFn (Function.update bw i₀ (bw i₀ + e)) : Multiset ℕ) + (b_ext + B) := by
    have hm := fullCycleType_mul_swap (permSum y₁ y₂) hny
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfy₁, hfy₂, hyu₁, hyu₂] at hm
    have hupd := ofFn_update_add_k bw i₀ e
    have hcancel : fullCycleType y' + ({bw i₀} + {e}) =
        ((List.ofFn (Function.update bw i₀ (bw i₀ + e)) : Multiset ℕ) + (b_ext + B)) + ({bw i₀} + {e}) := by
      calc fullCycleType y' + ({bw i₀} + {e})
          = fullCycleType y' + {bw i₀, e} := rfl
        _ = ((List.ofFn bw : Multiset ℕ) + b_ext) + (e ::ₘ B) + {bw i₀ + e} := hm
        _ = ((List.ofFn bw : Multiset ℕ) + {bw i₀ + e}) + (b_ext + B) + {e} := by
              simp only [← Multiset.singleton_add]; abel
        _ = ((List.ofFn (Function.update bw i₀ (bw i₀ + e)) : Multiset ℕ) + {bw i₀}) +
            (b_ext + B) + {e} := by rw [← hupd]
        _ = _ := by abel
    exact add_right_cancel hcancel
  have hfz_new : fullCycleType z' = (List.ofFn bc : Multiset ℕ) + (c_ext + C) := by
    rw [show z' = permSum z₁ z₂ from rfl, permSum_fullCycleType, hfz₁, hfz₂, add_assoc]
  have hx'_inl_iff : ∀ a b : Fin d₁,
      x'.SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b)) ↔ x₁.SameCycle a b := by
    intro a b
    by_cases ha : x₁.SameCycle (y₁ u₁) a
    · have h1 : (permSum x₁ x₂).SameCycle j₁ (finSumFinEquiv (Sum.inl a)) :=
        (permSum_sameCycle_inl x₁ x₂ (y₁ u₁) a).mpr ha
      have hsc1 : x'.SameCycle j₁ (finSumFinEquiv (Sum.inl a)) :=
        (sameCycle_mul_swap (permSum x₁ x₂) hnx _).mpr (Or.inl h1)
      constructor
      · intro hsc
        rcases (sameCycle_mul_swap (permSum x₁ x₂) hnx _).mp (hsc1.trans hsc) with hbl | hbr
        · exact ha.symm.trans ((permSum_sameCycle_inl x₁ x₂ (y₁ u₁) b).mp hbl)
        · exact absurd hbr.symm (permSum_not_sameCycle_lr x₁ x₂ b (y₂ u₂))
      · intro hab
        have h2 : (permSum x₁ x₂).SameCycle j₁ (finSumFinEquiv (Sum.inl b)) :=
          (permSum_sameCycle_inl x₁ x₂ (y₁ u₁) b).mpr (ha.trans hab)
        exact hsc1.symm.trans ((sameCycle_mul_swap (permSum x₁ x₂) hnx _).mpr (Or.inl h2))
    · have hna : ¬ (permSum x₁ x₂).SameCycle j₁ (finSumFinEquiv (Sum.inl a)) :=
        fun h => ha ((permSum_sameCycle_inl x₁ x₂ (y₁ u₁) a).mp h)
      have hnb : ¬ (permSum x₁ x₂).SameCycle j₂ (finSumFinEquiv (Sum.inl a)) :=
        fun h => permSum_not_sameCycle_lr x₁ x₂ a (y₂ u₂) h.symm
      rw [sameCycle_mul_swap_other (permSum x₁ x₂) hna hnb, permSum_sameCycle_inl]
  have hy'_inl_iff : ∀ a b : Fin d₁,
      y'.SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b)) ↔ y₁.SameCycle a b := by
    intro a b
    by_cases ha : y₁.SameCycle u₁ a
    · have h1 : (permSum y₁ y₂).SameCycle i₁ (finSumFinEquiv (Sum.inl a)) :=
        (permSum_sameCycle_inl y₁ y₂ u₁ a).mpr ha
      have hsc1 : y'.SameCycle i₁ (finSumFinEquiv (Sum.inl a)) :=
        (sameCycle_mul_swap (permSum y₁ y₂) hny _).mpr (Or.inl h1)
      constructor
      · intro hsc
        rcases (sameCycle_mul_swap (permSum y₁ y₂) hny _).mp (hsc1.trans hsc) with hbl | hbr
        · exact ha.symm.trans ((permSum_sameCycle_inl y₁ y₂ u₁ b).mp hbl)
        · exact absurd hbr.symm (permSum_not_sameCycle_lr y₁ y₂ b u₂)
      · intro hab
        have h2 : (permSum y₁ y₂).SameCycle i₁ (finSumFinEquiv (Sum.inl b)) :=
          (permSum_sameCycle_inl y₁ y₂ u₁ b).mpr (ha.trans hab)
        exact hsc1.symm.trans ((sameCycle_mul_swap (permSum y₁ y₂) hny _).mpr (Or.inl h2))
    · have hna : ¬ (permSum y₁ y₂).SameCycle i₁ (finSumFinEquiv (Sum.inl a)) :=
        fun h => ha ((permSum_sameCycle_inl y₁ y₂ u₁ a).mp h)
      have hnb : ¬ (permSum y₁ y₂).SameCycle i₂ (finSumFinEquiv (Sum.inl a)) :=
        fun h => permSum_not_sameCycle_lr y₁ y₂ a u₂ h.symm
      rw [sameCycle_mul_swap_other (permSum y₁ y₂) hna hnb, permSum_sameCycle_inl]
  let G' : Fin r → Fin (d₁ + d₂) := fun t => finSumFinEquiv (Sum.inl (G t))
  let W' : Fin nb → Fin (d₁ + d₂) := fun i => finSumFinEquiv (Sum.inl (W i))
  let C' : Fin nc → Fin (d₁ + d₂) := fun j => finSumFinEquiv (Sum.inl (C₁ j))
  have hy'_touch : ∀ t : Fin r, ∀ v : Fin d₁,
      x₁.SameCycle (G t) (y₁ v) → x'.SameCycle (G' t) (y' (finSumFinEquiv (Sum.inl v))) := by
    intro t v hv
    by_cases hvu : v = u₁
    · subst hvu
      have ht_eq : t = t₀ := by
        by_contra hne; exact hGd t₀ t (Ne.symm hne) (hGu₁.trans hv.symm)
      subst ht_eq
      have hy_val : y' (finSumFinEquiv (Sum.inl v)) = j₂ := by
        simp only [y', Perm.mul_apply, i₁, i₂, j₂, swap_apply_left, permSum_inr]
      rw [hy_val]
      have h1 : x'.SameCycle (G' t) j₁ := (hx'_inl_iff (G t) (y₁ v)).mpr hv
      have h2 : x'.SameCycle j₁ j₂ :=
        (sameCycle_mul_swap (permSum x₁ x₂) hnx j₂).mpr (Or.inr (SameCycle.refl _ _))
      exact h1.trans h2
    · have hne1 : finSumFinEquiv (Sum.inl v : Fin d₁ ⊕ Fin d₂) ≠ i₁ := fun h =>
        hvu (Sum.inl.inj (finSumFinEquiv.injective h))
      have hne2 : finSumFinEquiv (Sum.inl v : Fin d₁ ⊕ Fin d₂) ≠ i₂ := fun h =>
        Sum.inl_ne_inr (finSumFinEquiv.injective h)
      have hy_val : y' (finSumFinEquiv (Sum.inl v)) = finSumFinEquiv (Sum.inl (y₁ v)) := by
        simp only [y', Perm.mul_apply, swap_apply_of_ne_of_ne hne1 hne2, permSum_inl]
      rw [hy_val]
      exact (hx'_inl_iff (G t) (y₁ v)).mpr hv
  refine ⟨x', y', z', G', W', C', hxyz', htr', hfx_new, ?_, ?_, ?_, ?_, ?_, ?_,
    hfy_new, hfz_new, ?_, ?_, ?_⟩
  · intro t
    by_cases ht : t = t₀
    · subst ht; simp only [Function.update_self]
      have hsc : x'.SameCycle j₁ (G' t) := (hx'_inl_iff (y₁ u₁) (G t)).mpr hGu₁.symm
      rw [← oL_of_sameCycle hsc, oL_mul_swap_left (permSum x₁ x₂) hnx,
        permSum_oL_inl, permSum_oL_inr, hxu₁, hxu₂]
    · simp only [Function.update_of_ne ht]
      have hna : ¬ (permSum x₁ x₂).SameCycle j₁ (G' t) := fun h =>
        hGd t₀ t (Ne.symm ht) (hGu₁.trans ((permSum_sameCycle_inl x₁ x₂ _ _).mp h))
      have hnb : ¬ (permSum x₁ x₂).SameCycle j₂ (G' t) := fun h =>
        permSum_not_sameCycle_lr x₁ x₂ (G t) (y₂ u₂) h.symm
      rw [oL_mul_swap_other (permSum x₁ x₂) hna hnb, permSum_oL_inl, hG t]
  · intro t₁ t₂ hne hsc; exact hGd t₁ t₂ hne ((hx'_inl_iff _ _).mp hsc)
  · intro i
    by_cases hi : i = i₀
    · subst hi; simp only [Function.update_self]
      have hsc : y'.SameCycle i₁ (W' i) := (hy'_inl_iff u₁ (W i)).mpr hWu₁.symm
      rw [← oL_of_sameCycle hsc, oL_mul_swap_left (permSum y₁ y₂) hny,
        permSum_oL_inl, permSum_oL_inr, hyu₁, hyu₂]
    · simp only [Function.update_of_ne hi]
      have hna : ¬ (permSum y₁ y₂).SameCycle i₁ (W' i) := fun h =>
        hWd i₀ i (Ne.symm hi) (hWu₁.trans ((permSum_sameCycle_inl y₁ y₂ _ _).mp h))
      have hnb : ¬ (permSum y₁ y₂).SameCycle i₂ (W' i) := fun h =>
        permSum_not_sameCycle_lr y₁ y₂ (W i) u₂ h.symm
      rw [oL_mul_swap_other (permSum y₁ y₂) hna hnb, permSum_oL_inl, hW i]
  · intro i₁' i₂' hne hsc; exact hWd i₁' i₂' hne ((hy'_inl_iff _ _).mp hsc)
  · intro j; rw [show z' = permSum z₁ z₂ from rfl, permSum_oL_inl, hC j]
  · intro j₁' j₂' hne hsc
    exact hCd j₁' j₂' hne ((permSum_sameCycle_inl z₁ z₂ _ _).mp hsc)
  · intro i t ht
    rcases hwt i t ht with ⟨v, hWv, hgv⟩
    exact ⟨finSumFinEquiv (Sum.inl v), (hy'_inl_iff _ _).mpr hWv, hy'_touch t v hgv⟩
  · intro j t ht
    rcases hct j t ht with ⟨v, hCv, hgv⟩
    exact ⟨finSumFinEquiv (Sum.inl v), (permSum_sameCycle_inl z₁ z₂ _ _).mpr hCv, hy'_touch t v hgv⟩
  · intro i j hij
    rcases hadj i j hij with ⟨v, hWv, hCv⟩
    exact ⟨finSumFinEquiv (Sum.inl v), (hy'_inl_iff _ _).mpr hWv,
      (permSum_sameCycle_inl z₁ z₂ _ _).mpr hCv⟩



private lemma facesState_grow_forest_face (m : ℕ) :
    ∀ {r d s nb nc : ℕ} {F : Fin r → ℕ} {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
      {wTouch : Fin nb → Fin r → Prop} {cTouch : Fin nc → Fin r → Prop}
      {adj : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ}
      (t₀ : Fin r) (eb : Fin nb → ℕ) (ec : Fin nc → ℕ) (B_in C_in : Multiset ℕ),
      HasFacesState r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext →
      (∀ i, 0 < eb i → wTouch i t₀) →
      (∀ j, 0 < ec j → cTouch j t₀) →
      B_in.card + C_in.card = m →
      (∀ x ∈ B_in, 0 < x) → (∀ y ∈ C_in, 0 < y) →
      (∑ i, eb i) + B_in.sum = m →
      (∑ j, ec j) + C_in.sum = m →
      (0 < m → 1 ≤ (∑ i, eb i) + (∑ j, ec j)) →
      ∃ (nb' nc' : ℕ) (hnb : nb ≤ nb') (hnc : nc ≤ nc')
        (bw' : Fin nb' → ℕ) (bc' : Fin nc' → ℕ)
        (wTouch' : Fin nb' → Fin r → Prop) (cTouch' : Fin nc' → Fin r → Prop)
        (adj' : Fin nb' → Fin nc' → Prop),
        (∀ i : Fin nb, bw' (Fin.castLE hnb i) = bw i + eb i) ∧
        (∀ j : Fin nc, bc' (Fin.castLE hnc j) = bc j + ec j) ∧
        (List.ofFn bw' : Multiset ℕ) = (List.ofFn (fun i => bw i + eb i) : Multiset ℕ) + B_in ∧
        (List.ofFn bc' : Multiset ℕ) = (List.ofFn (fun j => bc j + ec j) : Multiset ℕ) + C_in ∧
        (∀ i : Fin nb, ∀ t, wTouch i t → wTouch' (Fin.castLE hnb i) t) ∧
        (∀ j : Fin nc, ∀ t, cTouch j t → cTouch' (Fin.castLE hnc j) t) ∧
        (∀ i : Fin nb', nb ≤ i.val → wTouch' i t₀) ∧
        (∀ j : Fin nc', nc ≤ j.val → cTouch' j t₀) ∧
        (∀ i : Fin nb, ∀ j : Fin nc, adj i j → adj' (Fin.castLE hnb i) (Fin.castLE hnc j)) ∧
        HasFacesState r (d + m) s nb' nc' (Function.update F t₀ (F t₀ + m))
          bw' bc' wTouch' cTouch' adj' b_ext c_ext := by
  induction m with
  | zero =>
    intro r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext t₀ eb ec B_in C_in
      hstate _ _ hcard _ _ hsb hsc _
    have hB0 : B_in = 0 := Multiset.card_eq_zero.mp (by clear * - hcard; omega)
    have hC0 : C_in = 0 := Multiset.card_eq_zero.mp (by clear * - hcard; omega)
    subst hB0 hC0
    simp only [Multiset.sum_zero, add_zero] at hsb hsc
    have heb0 : ∀ i, eb i = 0 := fun i => (Finset.sum_eq_zero_iff.mp hsb) i (Finset.mem_univ i)
    have hec0 : ∀ j, ec j = 0 := fun j => (Finset.sum_eq_zero_iff.mp hsc) j (Finset.mem_univ j)
    refine ⟨nb, nc, le_rfl, le_rfl, bw, bc, wTouch, cTouch, adj,
      fun i => by simp [heb0 i], fun j => by simp [hec0 j],
      by simp [heb0], by simp [hec0],
      fun _ _ h => h, fun _ _ h => h,
      fun i hi => absurd hi (not_le_of_gt i.isLt),
      fun j hj => absurd hj (not_le_of_gt j.isLt),
      fun _ _ h => h, by simpa [Function.update_eq_self] using hstate⟩
  | succ m ih =>
    intro r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext t₀ eb ec B_in C_in
      hstate hwt_eb hct_ec hcard hBpos hCpos hsb hsc hroot
    have hroot1 : 1 ≤ (∑ i, eb i) + (∑ j, ec j) := hroot (Nat.succ_pos m)
    have h1_mem : 1 ∈ C_in ∨ 1 ∈ B_in := by
      by_contra hnone; push Not at hnone
      have hB2 : ∀ x ∈ B_in, 2 ≤ x := fun x hx => by
        have hxp := hBpos x hx; have hx1 : x ≠ 1 := fun h => hnone.2 (h ▸ hx); clear * - hxp hx1; omega
      have hC2 : ∀ y ∈ C_in, 2 ≤ y := fun y hy => by
        have hyp := hCpos y hy; have hy1 : y ≠ 1 := fun h => hnone.1 (h ▸ hy); clear * - hyp hy1; omega
      have hBs := multiset_sum_ge_mul_card hB2
      have hCs := multiset_sum_ge_mul_card hC2
      clear * - hcard hsb hsc hroot1 hBs hCs; omega
    -- Core asymmetric step: given `1 ∈ C_in`, peel it last via `facesState_add_black_leaf`!
    have hstep_C1 : ∀ {r d s nb nc : ℕ} {F : Fin r → ℕ} {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
        {wTouch : Fin nb → Fin r → Prop} {cTouch : Fin nc → Fin r → Prop}
        {adj : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ}
        (t₀ : Fin r) (eb : Fin nb → ℕ) (ec : Fin nc → ℕ) (B_in C_in : Multiset ℕ),
        HasFacesState r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext →
        (∀ i, 0 < eb i → wTouch i t₀) → (∀ j, 0 < ec j → cTouch j t₀) →
        B_in.card + C_in.card = m + 1 →
        (∀ x ∈ B_in, 0 < x) → (∀ y ∈ C_in, 0 < y) →
        (∑ i, eb i) + B_in.sum = m + 1 → (∑ j, ec j) + C_in.sum = m + 1 →
        1 ≤ (∑ i, eb i) + (∑ j, ec j) → 1 ∈ C_in →
        ∃ (nb' nc' : ℕ) (hnb : nb ≤ nb') (hnc : nc ≤ nc')
          (bw' : Fin nb' → ℕ) (bc' : Fin nc' → ℕ)
          (wTouch' : Fin nb' → Fin r → Prop) (cTouch' : Fin nc' → Fin r → Prop)
          (adj' : Fin nb' → Fin nc' → Prop),
          (∀ i : Fin nb, bw' (Fin.castLE hnb i) = bw i + eb i) ∧
          (∀ j : Fin nc, bc' (Fin.castLE hnc j) = bc j + ec j) ∧
          (List.ofFn bw' : Multiset ℕ) = (List.ofFn (fun i => bw i + eb i) : Multiset ℕ) + B_in ∧
          (List.ofFn bc' : Multiset ℕ) = (List.ofFn (fun j => bc j + ec j) : Multiset ℕ) + C_in ∧
          (∀ i : Fin nb, ∀ t, wTouch i t → wTouch' (Fin.castLE hnb i) t) ∧
          (∀ j : Fin nc, ∀ t, cTouch j t → cTouch' (Fin.castLE hnc j) t) ∧
          (∀ i : Fin nb', nb ≤ i.val → wTouch' i t₀) ∧
          (∀ j : Fin nc', nc ≤ j.val → cTouch' j t₀) ∧
          (∀ i : Fin nb, ∀ j : Fin nc, adj i j → adj' (Fin.castLE hnb i) (Fin.castLE hnc j)) ∧
          HasFacesState r (d + (m + 1)) s nb' nc' (Function.update F t₀ (F t₀ + (m + 1)))
            bw' bc' wTouch' cTouch' adj' b_ext c_ext := by
      intro r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext t₀ eb ec B_in C_in
        hstate hwt_eb hct_ec hcard hBpos hCpos hsb hsc hroot1 h1C
      set C_in' := C_in.erase 1
      have hC_eq : C_in = 1 ::ₘ C_in' := (Multiset.cons_erase h1C).symm
      have hC_card : C_in'.card + 1 = C_in.card := by
        have := congrArg Multiset.card hC_eq; simp only [Multiset.card_cons] at this; omega
      have hC_sum : C_in'.sum + 1 = C_in.sum := by
        have := congrArg Multiset.sum hC_eq; simp only [Multiset.sum_cons] at this; omega
      have hC'_pos : ∀ y ∈ C_in', 0 < y := fun y hy => hCpos y (Multiset.mem_of_mem_erase hy)
      by_cases hm0 : m = 0
      · subst hm0
        have hB0 : B_in = 0 := Multiset.card_eq_zero.mp (by clear * - hcard hC_card; omega)
        have hC'0 : C_in' = 0 := Multiset.card_eq_zero.mp (by clear * - hcard hC_card; omega)
        have hC_sing : C_in = {1} := by rw [hC_eq, hC'0]; rfl
        have hsb1 : ∑ i, eb i = 1 := by rw [hB0, Multiset.sum_zero, add_zero] at hsb; exact hsb
        have hsc0 : ∑ j, ec j = 0 := by rw [hC_sing, Multiset.sum_singleton] at hsc; clear * - hsc; omega
        have hec0 : ∀ j, ec j = 0 := fun j => (Finset.sum_eq_zero_iff.mp hsc0) j (Finset.mem_univ j)
        rcases fin_exists_pos_of_sum_pos (by omega : 1 ≤ ∑ i, eb i) with ⟨i₀, hi₀⟩
        have hupd_sum := fin_update_sub_one_sum eb i₀ hi₀
        have hupd0 : ∀ i, Function.update eb i₀ (eb i₀ - 1) i = 0 := fun i =>
          (Finset.sum_eq_zero_iff.mp (by clear * - hsb1 hupd_sum; omega)) i (Finset.mem_univ i)
        have heb_eq : ∀ i, bw i + eb i = Function.update bw i₀ (bw i₀ + 1) i := by
          intro i
          by_cases hi : i = i₀
          · subst hi; have h1 := hupd0 i; rw [Function.update_self] at h1
            rw [Function.update_self]; clear * - hi₀ h1; omega
          · have h1 := hupd0 i; rw [Function.update_of_ne hi] at h1
            rw [Function.update_of_ne hi]; clear * - h1; omega
        have hstep := facesState_add_black_leaf hstate i₀ t₀ (hwt_eb i₀ (by omega))
        refine ⟨nb, nc + 1, le_rfl, Nat.le_succ nc,
          Function.update bw i₀ (bw i₀ + 1), Fin.snoc bc 1,
          wTouch, Fin.snoc cTouch (fun t => t = t₀),
          fun i j => j.lastCases (i = i₀) (fun j0 => adj i j0),
          fun i => (heb_eq i).symm,
          fun j => by
            have hcast : Fin.castLE (Nat.le_succ nc) j = Fin.castSucc j := Fin.ext rfl
            rw [hcast, Fin.snoc_castSucc, hec0 j, add_zero],
          by rw [hB0, add_zero]; congr 1; apply List.ext_getElem <;> simp [heb_eq],
          by rw [ofFn_snoc_multiset, hC_sing]; congr 2; apply List.ext_getElem <;> simp [hec0],
          fun _ _ h => h,
          fun j t hj => by
            have hcast : Fin.castLE (Nat.le_succ nc) j = Fin.castSucc j := Fin.ext rfl
            rw [hcast, Fin.snoc_castSucc]; exact hj,
          fun i hi => absurd hi (not_le_of_gt i.isLt),
          fun j hj => by
            have hj_eq : j = Fin.last nc := Fin.ext (by simp only [Fin.val_last]; have := j.isLt; omega)
            subst hj_eq; simp,
          fun i j hij => by
            dsimp only
            have hcast : Fin.castLE (Nat.le_succ nc) j = Fin.castSucc j := Fin.ext rfl
            rw [hcast, Fin.lastCases_castSucc]; exact hij,
          hstep⟩
      · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
        by_cases hcaseB : 1 ≤ ∑ i, eb i ∧ 2 ≤ (∑ i, eb i) + (∑ j, ec j)
        · rcases fin_exists_pos_of_sum_pos hcaseB.1 with ⟨i₀, hi₀⟩
          set eb' := Function.update eb i₀ (eb i₀ - 1)
          have hsum_eb' : (∑ i, eb' i) + 1 = ∑ i, eb i := fin_update_sub_one_sum eb i₀ hi₀
          have hwt_eb' : ∀ i, 0 < eb' i → wTouch i t₀ := fun i hi => by
            by_cases heq : i = i₀
            · subst heq; exact hwt_eb i (by omega)
            · simp only [eb', Function.update_of_ne heq] at hi; exact hwt_eb i hi
          rcases ih t₀ eb' ec B_in C_in' hstate hwt_eb' hct_ec
              (by clear * - hcard hC_card; omega) hBpos hC'_pos
              (by clear * - hsb hsum_eb'; omega) (by clear * - hsc hC_sum; omega)
              (fun _ => by clear * - hcaseB hsum_eb'; omega) with
            ⟨nb', nc', hnb, hnc, bw', bc', wTouch', cTouch', adj',
              hbw', hbc', hlistB', hlistC', hwt_p, hct_p, hwt_new, hct_new, hadj_p, hstate'⟩
          set i₁ : Fin nb' := Fin.castLE hnb i₀
          have hstep := facesState_add_black_leaf hstate' i₁ t₀
            (hwt_p i₀ t₀ (hwt_eb i₀ (by omega)))
          have hF_upd : Function.update (Function.update F t₀ (F t₀ + m)) t₀
              (Function.update F t₀ (F t₀ + m) t₀ + 1) = Function.update F t₀ (F t₀ + (m + 1)) := by
            simp [Function.update_self, Function.update_idem, add_assoc]
          rw [hF_upd] at hstep
          have hbw'_i1 : bw' i₁ = bw i₀ + (eb i₀ - 1) := by
            rw [hbw' i₀]; simp only [eb', Function.update_self]
          have hfun_eq : (fun i => bw i + eb i) =
              Function.update (fun i => bw i + eb' i) i₀ ((bw i₀ + eb' i₀) + 1) := by
            funext i
            by_cases hi : i = i₀
            · subst hi; simp only [eb', Function.update_self]; clear * - hi₀; omega
            · simp only [eb', Function.update_of_ne hi]
          refine ⟨nb', nc' + 1, hnb, Nat.le_succ_of_le hnc,
            Function.update bw' i₁ (bw' i₁ + 1), Fin.snoc bc' 1,
            wTouch', Fin.snoc cTouch' (fun t => t = t₀),
            fun i j => j.lastCases (i = i₁) (fun j0 => adj' i j0),
            ?_, ?_, ?_, ?_, hwt_p, ?_, hwt_new, ?_, ?_, facesState_cast (by omega) hstep⟩
          · intro i
            by_cases hi : i = i₀
            · subst hi; rw [Function.update_self, hbw'_i1]; clear * - hi₀; omega
            · have hne : Fin.castLE hnb i ≠ i₁ := fun hc => hi (Fin.castLE_injective hnb hc)
              rw [Function.update_of_ne hne, hbw' i]; simp only [eb', Function.update_of_ne hi]
          · intro j
            have hcast : Fin.castLE (Nat.le_succ_of_le hnc) j = Fin.castSucc (Fin.castLE hnc j) :=
              Fin.ext rfl
            rw [hcast, Fin.snoc_castSucc, hbc' j]
          · have hupd1 := ofFn_update_add_one bw' i₁
            have hupd2 := ofFn_update_add_one (fun i => bw i + eb' i) i₀
            have heq_val : bw' i₁ = bw i₀ + eb' i₀ := by
              rw [hbw'_i1]; simp only [eb', Function.update_self]
            have h1 : (List.ofFn (Function.update bw' i₁ (bw' i₁ + 1)) : Multiset ℕ) + {bw' i₁} =
                ((List.ofFn (fun i => bw i + eb i) : Multiset ℕ) + B_in) + {bw' i₁} := by
              rw [hupd1, hlistB', heq_val, hfun_eq]
              calc (List.ofFn (fun i => bw i + eb' i) : Multiset ℕ) + B_in + {bw i₀ + eb' i₀ + 1}
                  = ((List.ofFn (fun i => bw i + eb' i) : Multiset ℕ) + {bw i₀ + eb' i₀ + 1}) + B_in := by abel
                _ = ((List.ofFn (Function.update (fun i => bw i + eb' i) i₀ (bw i₀ + eb' i₀ + 1)) : Multiset ℕ) +
                    {bw i₀ + eb' i₀}) + B_in := by rw [← hupd2]
                _ = _ := by abel
            exact add_right_cancel h1
          · rw [ofFn_snoc_multiset, hlistC', hC_eq]; simp only [← Multiset.singleton_add]; abel
          · intro j t hj
            have hcast : Fin.castLE (Nat.le_succ_of_le hnc) j = Fin.castSucc (Fin.castLE hnc j) :=
              Fin.ext rfl
            rw [hcast, Fin.snoc_castSucc]; exact hct_p j t hj
          · intro j hj
            induction j using Fin.lastCases with
            | last => simp
            | cast j0 => simp only [Fin.snoc_castSucc]; exact hct_new j0 hj
          · intro i j hij
            have hcast : Fin.castLE (Nat.le_succ_of_le hnc) j = Fin.castSucc (Fin.castLE hnc j) :=
              Fin.ext rfl
            rw [hcast, Fin.lastCases_castSucc]; exact hadj_p i j hij
        · -- Subcase A: attach black leaf to an interior `x ∈ B_in` (`x ≥ 2`)!
          have hB_lt : B_in.card < B_in.sum := by
            have hsum_ec_le : ∑ j, ec j ≤ m := by
              have hC'_ge : C_in'.card ≤ C_in'.sum := by
                have := multiset_sum_ge_mul_card (m := 1) (fun y hy => hC'_pos y hy)
                simpa using this
              clear * - hcard hC_card hC_sum hsc hC'_ge; omega
            have hsum_eb_le : ∑ i, eb i ≤ 1 := by
              by_cases h0 : ∑ i, eb i = 0
              · omega
              · have : ¬ 2 ≤ (∑ i, eb i) + (∑ j, ec j) := fun h2 => hcaseB ⟨by omega, h2⟩
                clear * - this; omega
            have h1 : B_in.card ≤ m := by clear * - hcard hC_card; omega
            by_cases hC'0 : C_in'.card = 0
            · have hC'_empty : C_in' = 0 := Multiset.card_eq_zero.mp hC'0
              have hsc_eq : ∑ j, ec j = m := by
                rw [hC'_empty, Multiset.sum_zero] at hC_sum; clear * - hsc hC_sum; omega
              have heb0 : ∑ i, eb i = 0 := by
                by_contra hne
                exact hcaseB ⟨by omega, by clear * - hne hsc_eq hm_pos; omega⟩
              clear * - hsb heb0 hcard hC_card hC'0; omega
            · clear * - hcard hC_card hsb hsum_eb_le hC'0; omega
          rcases multiset_exists_ge_two_of_card_lt_sum hB_lt with ⟨x, hx_mem, hx2⟩
          set B_in' := (x - 1) ::ₘ B_in.erase x
          have hB_eq : B_in = x ::ₘ B_in.erase x := (Multiset.cons_erase hx_mem).symm
          have hB'_card : B_in'.card = B_in.card := by
            have := congrArg Multiset.card hB_eq; simp only [B_in', Multiset.card_cons] at this ⊢; omega
          have hB'_sum : B_in'.sum + 1 = B_in.sum := by
            have := congrArg Multiset.sum hB_eq; simp only [B_in', Multiset.sum_cons] at this ⊢; omega
          have hB'_pos : ∀ z ∈ B_in', 0 < z := fun z hz => by
            rcases Multiset.mem_cons.mp hz with rfl | hz'
            · omega
            · exact hBpos z (Multiset.mem_of_mem_erase hz')
          rcases ih t₀ eb ec B_in' C_in' hstate hwt_eb hct_ec
              (by clear * - hcard hB'_card hC_card; omega) hB'_pos hC'_pos
              (by clear * - hsb hB'_sum; omega) (by clear * - hsc hC_sum; omega)
              (fun _ => hroot1) with
            ⟨nb', nc', hnb, hnc, bw', bc', wTouch', cTouch', adj',
              hbw', hbc', hlistB', hlistC', hwt_p, hct_p, hwt_new, hct_new, hadj_p, hstate'⟩
          -- Find index `i₁ : Fin nb'` with `nb ≤ i₁.val` and `bw' i₁ = x - 1`!
          have hsplit_bw' := ofFn_split_multiset hnb bw'
          have hpref_eq : (List.ofFn (fun i : Fin nb => bw' (Fin.castLE hnb i)) : Multiset ℕ) =
              (List.ofFn (fun i : Fin nb => bw i + eb i) : Multiset ℕ) := by
            congr 1; apply List.ext_getElem <;> simp [hbw']
          have htail_eq :
              (List.ofFn (fun i : Fin (nb' - nb) => bw' ⟨nb + i.val, by omega⟩) : Multiset ℕ) = B_in' := by
            apply add_left_cancel (a := (List.ofFn (fun i : Fin nb => bw i + eb i) : Multiset ℕ))
            rw [← hlistB', hsplit_bw', hpref_eq]
          have hxm1_mem : x - 1 ∈ (List.ofFn (fun i : Fin (nb' - nb) => bw' ⟨nb + i.val, by omega⟩) : Multiset ℕ) := by
            rw [htail_eq]; exact Multiset.mem_cons_self _ _
          rw [Multiset.mem_coe, List.mem_ofFn] at hxm1_mem
          rcases hxm1_mem with ⟨k₁, hk₁⟩
          set i₁ : Fin nb' := ⟨nb + k₁.val, by omega⟩
          have hi₁_ge : nb ≤ i₁.val := Nat.le_add_right nb k₁.val
          have hi₁_val : bw' i₁ = x - 1 := hk₁
          have hstep := facesState_add_black_leaf hstate' i₁ t₀ (hwt_new i₁ hi₁_ge)
          have hF_upd : Function.update (Function.update F t₀ (F t₀ + m)) t₀
              (Function.update F t₀ (F t₀ + m) t₀ + 1) = Function.update F t₀ (F t₀ + (m + 1)) := by
            simp [Function.update_self, Function.update_idem, add_assoc]
          rw [hF_upd] at hstep
          refine ⟨nb', nc' + 1, hnb, Nat.le_succ_of_le hnc,
            Function.update bw' i₁ (bw' i₁ + 1), Fin.snoc bc' 1,
            wTouch', Fin.snoc cTouch' (fun t => t = t₀),
            fun i j => j.lastCases (i = i₁) (fun j0 => adj' i j0),
            ?_, ?_, ?_, ?_, hwt_p, ?_, hwt_new, ?_, ?_, facesState_cast (by omega) hstep⟩
          · intro i
            have hne : Fin.castLE hnb i ≠ i₁ := fun hc => by
              have hval := congrArg Fin.val hc; dsimp [i₁] at hval; have := i.isLt; omega
            rw [Function.update_of_ne hne, hbw' i]
          · intro j
            have hcast : Fin.castLE (Nat.le_succ_of_le hnc) j = Fin.castSucc (Fin.castLE hnc j) :=
              Fin.ext rfl
            rw [hcast, Fin.snoc_castSucc, hbc' j]
          · have hupd1 := ofFn_update_add_one bw' i₁
            have hx_add : bw' i₁ + 1 = x := by rw [hi₁_val]; omega
            have h1 : (List.ofFn (Function.update bw' i₁ (bw' i₁ + 1)) : Multiset ℕ) + {bw' i₁} =
                ((List.ofFn (fun i => bw i + eb i) : Multiset ℕ) + B_in) + {bw' i₁} := by
              rw [hupd1, hlistB', hx_add, hi₁_val]
              calc (List.ofFn (fun i => bw i + eb i) : Multiset ℕ) + B_in' + {x}
                  = (List.ofFn (fun i => bw i + eb i) : Multiset ℕ) +
                    ((x - 1) ::ₘ B_in.erase x) + {x} := rfl
                _ = (List.ofFn (fun i => bw i + eb i) : Multiset ℕ) +
                    (x ::ₘ B_in.erase x) + {x - 1} := by simp only [← Multiset.singleton_add]; abel
                _ = ((List.ofFn (fun i => bw i + eb i) : Multiset ℕ) + B_in) + {x - 1} := by rw [← hB_eq]
            exact add_right_cancel h1
          · rw [ofFn_snoc_multiset, hlistC', hC_eq]; simp only [← Multiset.singleton_add]; abel
          · intro j t hj
            have hcast : Fin.castLE (Nat.le_succ_of_le hnc) j = Fin.castSucc (Fin.castLE hnc j) :=
              Fin.ext rfl
            rw [hcast, Fin.snoc_castSucc]; exact hct_p j t hj
          · intro j hj
            induction j using Fin.lastCases with
            | last => simp
            | cast j0 => simp only [Fin.snoc_castSucc]; exact hct_new j0 hj
          · intro i j hij
            have hcast : Fin.castLE (Nat.le_succ_of_le hnc) j = Fin.castSucc (Fin.castLE hnc j) :=
              Fin.ext rfl
            rw [hcast, Fin.lastCases_castSucc]; exact hadj_p i j hij
    rcases h1_mem with h1C | h1B
    · exact hstep_C1 t₀ eb ec B_in C_in hstate hwt_eb hct_ec hcard hBpos hCpos hsb hsc hroot1 h1C
    · rcases hstep_C1 t₀ ec eb C_in B_in (facesState_symm_bc hstate) hct_ec hwt_eb
          (by rw [add_comm]; exact hcard) hCpos hBpos hsc hsb (by omega) h1B with
        ⟨nc', nb', hnc, hnb, bc', bw', cTouch', wTouch', adj',
          hbc', hbw', hlistC', hlistB', hct_p, hwt_p, hct_new, hwt_new, hadj_p, hstate'⟩
      exact ⟨nb', nc', hnb, hnc, bw', bc', wTouch', cTouch', fun i j => adj' j i,
        hbw', hbc', hlistB', hlistC', hwt_p, hct_p, hwt_new, hct_new,
        fun i j hij => hadj_p j i hij, facesState_symm_bc hstate'⟩



private lemma subdivide_edge_perm {d : ℕ} {x y z : Perm (Fin d)}
    (hxyz : x * y * z = 1) (htr : Transitive x y z)
    (u : Fin d) (hsep : ¬ x.SameCycle u (y u)) :
    let a : Fin (d + 2) := 0
    let b : Fin (d + 2) := 1
    let ι : Fin d → Fin (d + 2) := fun i => i.succ.succ
    let ext2 : Perm (Fin d) → Perm (Fin (d + 2)) := fun p => ext0 (ext0 p)
    let φ : Perm (Fin (d + 2)) := swap (ι u) a
    let x' : Perm (Fin (d + 2)) := ext2 x * swap (ι (y u)) b * swap (ι (x⁻¹ u)) a
    let y' : Perm (Fin (d + 2)) := ext2 y * swap a b
    let z' : Perm (Fin (d + 2)) := φ * ext2 z * φ * swap (ι u) b
    x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
    fullCycleType x' + {oL x u, oL x (y u)} = fullCycleType x + {oL x u + 1, oL x (y u) + 1} ∧
    fullCycleType y' = fullCycleType y + {2} ∧
    fullCycleType z' = fullCycleType z + {2} ∧
    x'.SameCycle (ι u) a ∧ x'.SameCycle (ι (y u)) b ∧ ¬ x'.SameCycle a b ∧
    (∀ v : Fin d, x.SameCycle u v → oL x' (ι v) = oL x v + 1) ∧
    (∀ v : Fin d, x.SameCycle (y u) v → oL x' (ι v) = oL x v + 1) ∧
    (∀ v : Fin d, ¬ x.SameCycle u v → ¬ x.SameCycle (y u) v → oL x' (ι v) = oL x v) ∧
    (∀ v w : Fin d, x'.SameCycle (ι v) (ι w) ↔ x.SameCycle v w) ∧
    oL y' a = 2 ∧ y'.SameCycle a b ∧ y' a = b ∧ y' b = a ∧ (∀ v : Fin d, y' (ι v) = ι (y v)) ∧
    (∀ v : Fin d, oL y' (ι v) = oL y v ∧ ¬ y'.SameCycle a (ι v)) ∧
    (∀ v w : Fin d, y'.SameCycle (ι v) (ι w) ↔ y.SameCycle v w) ∧
    oL z' b = 2 ∧ z'.SameCycle b (ι u) ∧
    (∀ v : Fin d, oL z' (φ (ι v)) = oL z v ∧ ¬ z'.SameCycle b (φ (ι v))) ∧
    (∀ v w : Fin d, z'.SameCycle (φ (ι v)) (φ (ι w)) ↔ z.SameCycle v w) := by
  intro a b ι ext2 φ x' y' z'
  have hab : a ≠ b := Fin.ne_of_val_ne (by simp [a, b])
  have ha_ne : ∀ i : Fin d, a ≠ ι i := fun i => (Fin.succ_ne_zero _).symm
  have hb_ne : ∀ i : Fin d, b ≠ ι i := fun i hc =>
    Fin.succ_ne_zero i (Fin.succ_injective _ hc.symm)
  have hι_inj : Function.Injective ι := fun i j h => Fin.succ_injective _ (Fin.succ_injective _ h)
  have hext2_a : ∀ p : Perm (Fin d), ext2 p a = a := fun p => ext0_zero _
  have hext2_b : ∀ p : Perm (Fin d), ext2 p b = b := fun p => by
    change ext0 (ext0 p) (0 : Fin (d + 1)).succ = (0 : Fin (d + 1)).succ
    rw [ext0_succ, ext0_zero]
  have hext2_ι : ∀ (p : Perm (Fin d)) (i : Fin d), ext2 p (ι i) = ι (p i) := fun p i => by
    change ext0 (ext0 p) i.succ.succ = (p i).succ.succ
    rw [ext0_succ, ext0_succ]
  have hext2_sc : ∀ (p : Perm (Fin d)) (i j : Fin d),
      (ext2 p).SameCycle (ι i) (ι j) ↔ p.SameCycle i j := fun p i j => by
    change (ext0 (ext0 p)).SameCycle i.succ.succ j.succ.succ ↔ p.SameCycle i j
    rw [ext0_sameCycle_succ, ext0_sameCycle_succ]
  have hext2_not_a : ∀ (p : Perm (Fin d)) (i : Fin d), ¬ (ext2 p).SameCycle (ι i) a := fun p i =>
    ext0_not_sameCycle_zero (ext0 p) i.succ
  have hext2_not_b : ∀ (p : Perm (Fin d)) (i : Fin d), ¬ (ext2 p).SameCycle (ι i) b := fun p i hc => by
    have h1 : (ext0 p).SameCycle i.succ 0 := (ext0_sameCycle_succ (ext0 p) i.succ 0).mp hc
    exact ext0_not_sameCycle_zero p i h1
  have hext2_not_ab : ∀ p : Perm (Fin d), ¬ (ext2 p).SameCycle a b := fun p hc =>
    ext0_not_sameCycle_zero (ext0 p) 0 hc.symm
  have hext2_oL_ι : ∀ (p : Perm (Fin d)) (i : Fin d), oL (ext2 p) (ι i) = oL p i := fun p i => by
    change oL (ext0 (ext0 p)) i.succ.succ = oL p i
    rw [ext0_oL_succ, ext0_oL_succ]
  have hext2_oL_a : ∀ p : Perm (Fin d), oL (ext2 p) a = 1 := fun p => ext0_oL_zero _
  have hext2_oL_b : ∀ p : Perm (Fin d), oL (ext2 p) b = 1 := fun p => by
    change oL (ext0 (ext0 p)) (0 : Fin (d + 1)).succ = 1
    rw [ext0_oL_succ, ext0_oL_zero]
  have hext2_fct : ∀ p : Perm (Fin d), fullCycleType (ext2 p) = fullCycleType p + {1, 1} := fun p => by
    change fullCycleType (ext0 (ext0 p)) = fullCycleType p + {1, 1}
    rw [ext0_fullCycleType, ext0_fullCycleType, add_assoc]; rfl
  have hzu_ne : z u ≠ u := by
    intro hzu
    have h1 : x (y u) = u := by
      have := congrArg (fun p : Perm (Fin d) => p u) hxyz
      simp only [Perm.mul_apply, Perm.one_apply, hzu] at this
      exact this
    exact hsep ⟨-1, by rw [zpow_neg_one]; exact x.injective (by simp [h1])⟩
  have hxu_ne_yu : x⁻¹ u ≠ y u := fun heq => hsep ⟨-1, by simpa using heq⟩
  have hxyz_inv : ∀ i : Fin d, y (z i) = x⁻¹ i := fun i => by
    have h1 := congrArg (fun p : Perm (Fin d) => p i) hxyz
    simp only [Perm.mul_apply, Perm.one_apply] at h1
    exact x.injective (by simp [h1])
  have hxyz_eq : ∀ i : Fin d, x (y (z i)) = i := fun i => by
    have h1 := congrArg (fun p : Perm (Fin d) => p i) hxyz
    simpa [Perm.mul_apply] using h1
  -- 1. Verify `x' * y' * z' = 1` pointwise!
  have hmul' : x' * y' * z' = 1 := by
    ext v
    simp only [Perm.mul_apply, Perm.one_apply]
    by_cases hva : v = a
    · subst hva
      have hz_a : z' a = ι (z u) := by
        have hne1 : a ≠ ι u := ha_ne u
        have hne2 : a ≠ b := hab
        have hne3 : ι (z u) ≠ ι u := fun h => hzu_ne (hι_inj h)
        have hne4 : ι (z u) ≠ a := (ha_ne _).symm
        simp only [z', φ, Perm.mul_apply, swap_apply_of_ne_of_ne hne1 hne2,
          swap_apply_right, hext2_ι, swap_apply_of_ne_of_ne hne3 hne4]
      have hy_zu : y' (ι (z u)) = ι (x⁻¹ u) := by
        simp only [y', Perm.mul_apply, swap_apply_of_ne_of_ne (ha_ne _).symm (hb_ne _).symm,
          hext2_ι, hxyz_inv]
      have hx_xinv : x' (ι (x⁻¹ u)) = a := by
        have hne1 : a ≠ ι (y u) := ha_ne _
        have hne2 : a ≠ b := hab
        simp only [x', Perm.mul_apply, swap_apply_left, swap_apply_of_ne_of_ne hne1 hne2, hext2_a]
      rw [hz_a, hy_zu, hx_xinv]
    · by_cases hvb : v = b
      · subst hvb
        have hz_b : z' b = ι u := by
          simp only [z', φ, Perm.mul_apply, swap_apply_right, swap_apply_left, hext2_a]
        have hy_u : y' (ι u) = ι (y u) := by
          simp only [y', Perm.mul_apply, swap_apply_of_ne_of_ne (ha_ne _).symm (hb_ne _).symm,
            hext2_ι]
        have hx_yu : x' (ι (y u)) = b := by
          have hne1 : ι (y u) ≠ ι (x⁻¹ u) := fun h => hxu_ne_yu (hι_inj h).symm
          have hne2 : ι (y u) ≠ a := (ha_ne _).symm
          simp only [x', Perm.mul_apply, swap_apply_of_ne_of_ne hne1 hne2, swap_apply_left, hext2_b]
        rw [hz_b, hy_u, hx_yu]
      · -- `v = ι i` for some `i : Fin d`
        obtain ⟨k1, rfl⟩ := Fin.exists_succ_eq.mpr hva
        have hk1_ne0 : k1 ≠ 0 := fun h => hvb (by rw [h]; rfl)
        obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hk1_ne0
        have hv_eq : i.succ.succ = ι i := rfl
        rw [hv_eq]
        by_cases hiu : i = u
        · subst i
          have hz_u : z' (ι u) = b := by
            simp only [z', φ, Perm.mul_apply, swap_apply_left,
              swap_apply_of_ne_of_ne (hb_ne u) hab.symm, hext2_b]
          have hy_b : y' b = a := by
            simp only [y', Perm.mul_apply, swap_apply_right, hext2_a]
          have hx_a : x' a = ι u := by
            have hne1 : ι (x⁻¹ u) ≠ ι (y u) := fun h => hxu_ne_yu (hι_inj h)
            have hne2 : ι (x⁻¹ u) ≠ b := (hb_ne _).symm
            simp only [x', Perm.mul_apply, swap_apply_right, swap_apply_of_ne_of_ne hne1 hne2,
              hext2_ι, perm_apply_inv]
          rw [hz_u, hy_b, hx_a]
        · by_cases hzi : z i = u
          · have hne_iu : ι i ≠ ι u := fun h => hiu (hι_inj h)
            have hz_i : z' (ι i) = a := by
              simp only [z', φ, Perm.mul_apply, swap_apply_of_ne_of_ne hne_iu (hb_ne i).symm,
                swap_apply_of_ne_of_ne hne_iu (ha_ne i).symm, hext2_ι, hzi, swap_apply_left]
            have hy_a : y' a = b := by simp only [y', Perm.mul_apply, swap_apply_left, hext2_b]
            have hx_b : x' b = ι i := by
              have hxyu : x (y u) = i := by rw [← hzi, hxyz_eq]
              simp only [x', Perm.mul_apply, swap_apply_of_ne_of_ne (hb_ne _) hab.symm,
                swap_apply_right, hext2_ι, hxyu]
            rw [hz_i, hy_a, hx_b]
          · have hne_iu : ι i ≠ ι u := fun h => hiu (hι_inj h)
            have hne_zu : ι (z i) ≠ ι u := fun h => hzi (hι_inj h)
            have hz_i : z' (ι i) = ι (z i) := by
              simp only [z', φ, Perm.mul_apply, swap_apply_of_ne_of_ne hne_iu (hb_ne i).symm,
                swap_apply_of_ne_of_ne hne_iu (ha_ne i).symm, hext2_ι,
                swap_apply_of_ne_of_ne hne_zu (ha_ne _).symm]
            have hy_zi : y' (ι (z i)) = ι (y (z i)) := by
              simp only [y', Perm.mul_apply, swap_apply_of_ne_of_ne (ha_ne _).symm (hb_ne _).symm,
                hext2_ι]
            have hne_xinv : ι (y (z i)) ≠ ι (x⁻¹ u) := fun h =>
              hiu (x⁻¹.injective (by rw [← hxyz_inv i]; exact hι_inj h))
            have hne_yu : ι (y (z i)) ≠ ι (y u) := fun h =>
              hzi (y.injective (hι_inj h))
            have hx_yzi : x' (ι (y (z i))) = ι i := by
              simp only [x', Perm.mul_apply, swap_apply_of_ne_of_ne hne_xinv (ha_ne _).symm,
                swap_apply_of_ne_of_ne hne_yu (hb_ne _).symm, hext2_ι, hxyz_eq]
            rw [hz_i, hy_zi, hx_yzi]
  -- 2. Verify `Transitive x' y' z'` via `y'` and `z'`!
  have htr' : Transitive x' y' z' := by
    rw [transitive_iff_yz hmul']
    have htr_yz := (transitive_iff_yz hxyz).mp htr
    let G := Subgroup.closure ({y', z'} : Set (Perm (Fin (d + 2))))
    have hyG : y' ∈ G := Subgroup.subset_closure (by simp)
    have hzG : z' ∈ G := Subgroup.subset_closure (by simp)
    have hy_ab : y' a = b := by simp [y', hext2_b]
    have hy_ba : y' b = a := by simp [y', hext2_a]
    have hz_bu : z' b = ι u := by simp [z', φ, hext2_a]
    have hz_ub : z' (ι u) = b := by
      simp [z', φ, swap_apply_of_ne_of_ne (hb_ne u) hab.symm, hext2_b]
    have hstep : ∀ i : Fin d,
        (∃ g ∈ G, g (ι i) = ι (y i)) ∧ (∃ g ∈ G, g (ι i) = ι (z i)) := by
      intro i
      refine ⟨⟨y', hyG, by
        simp [y', swap_apply_of_ne_of_ne (ha_ne i).symm (hb_ne i).symm, hext2_ι]⟩, ?_⟩
      by_cases hiu : i = u
      · subst i
        refine ⟨z' * y' * z', G.mul_mem (G.mul_mem hzG hyG) hzG, ?_⟩
        simp only [Perm.mul_apply, hz_ub, hy_ba]
        have hne3 : ι (z u) ≠ ι u := fun h => hzu_ne (hι_inj h)
        simp [z', φ, swap_apply_of_ne_of_ne (ha_ne u) hab, hext2_ι,
          swap_apply_of_ne_of_ne hne3 (ha_ne _).symm]
      · by_cases hzi : z i = u
        · refine ⟨z' * y' * z', G.mul_mem (G.mul_mem hzG hyG) hzG, ?_⟩
          have hne_iu : ι i ≠ ι u := fun h => hiu (hι_inj h)
          have hzi_a : z' (ι i) = a := by
            simp [z', φ, swap_apply_of_ne_of_ne hne_iu (hb_ne i).symm,
              swap_apply_of_ne_of_ne hne_iu (ha_ne i).symm, hext2_ι, hzi]
          simp only [Perm.mul_apply, hzi_a, hy_ab, hz_bu, hzi]
        · refine ⟨z', hzG, ?_⟩
          have hne_iu : ι i ≠ ι u := fun h => hiu (hι_inj h)
          have hne_zu : ι (z i) ≠ ι u := fun h => hzi (hι_inj h)
          simp [z', φ, swap_apply_of_ne_of_ne hne_iu (hb_ne i).symm,
            swap_apply_of_ne_of_ne hne_iu (ha_ne i).symm, hext2_ι,
            swap_apply_of_ne_of_ne hne_zu (ha_ne _).symm]
    have hlift : ∀ g0 ∈ Subgroup.closure ({y, z} : Set (Perm (Fin d))),
        ∀ i : Fin d, ∃ g ∈ G, g (ι i) = ι (g0 i) := by
      intro g0 hg0
      induction hg0 using Subgroup.closure_induction with
      | mem s hs =>
        intro i; rcases hs with rfl | rfl
        · exact (hstep i).1
        · exact (hstep i).2
      | one => intro i; exact ⟨1, G.one_mem, rfl⟩
      | mul f1 f2 _ _ ih1 ih2 =>
        intro i
        rcases ih2 i with ⟨g2, hg2, h2⟩
        rcases ih1 (f2 i) with ⟨g1, hg1, h1⟩
        exact ⟨g1 * g2, G.mul_mem hg1 hg2, by simp [h2, h1]⟩
      | inv f _ ih =>
        intro i
        rcases ih (f⁻¹ i) with ⟨g, hg, h⟩
        refine ⟨g⁻¹, G.inv_mem hg, ?_⟩
        have h' : g (ι (f⁻¹ i)) = ι i := by simpa using h
        rw [← h', perm_inv_apply]
    have hreach : ∀ v : Fin (d + 2), ∃ g ∈ G, g a = v := by
      intro v
      by_cases hva : v = a
      · subst hva; exact ⟨1, G.one_mem, rfl⟩
      · by_cases hvb : v = b
        · subst hvb; exact ⟨y', hyG, hy_ab⟩
        · obtain ⟨k1, rfl⟩ := Fin.exists_succ_eq.mpr hva
          have hk1_ne0 : k1 ≠ 0 := fun h => hvb (by rw [h]; rfl)
          obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hk1_ne0
          rcases htr_yz u i with ⟨g0, hg0, hgi⟩
          rcases hlift g0 hg0 u with ⟨g, hg, hgg⟩
          refine ⟨g * z' * y', G.mul_mem (G.mul_mem hg hzG) hyG, ?_⟩
          simp only [Perm.mul_apply, hy_ab, hz_bu, hgg, hgi]; rfl
    intro v1 v2
    rcases hreach v1 with ⟨g1, hg1, h1⟩
    rcases hreach v2 with ⟨g2, hg2, h2⟩
    exact ⟨g2 * g1⁻¹, G.mul_mem hg2 (G.inv_mem hg1), by simp [← h1, h2]⟩
  -- 3. Cycle structure of `x' = (ext2 x * swap (ι (y u)) b) * swap (ι (x⁻¹ u)) a`
  let x₁ := ext2 x * swap (ι (y u)) b
  have hnb1 : ¬ (ext2 x).SameCycle (ι (y u)) b := hext2_not_b x (y u)
  have hsc_xinv : x.SameCycle u (x⁻¹ u) := ⟨-1, by simp⟩
  have hx1_sc_xinv : ¬ x₁.SameCycle (ι (x⁻¹ u)) a := by
    have h1 : ¬ (ext2 x).SameCycle (ι (y u)) (ι (x⁻¹ u)) := fun h =>
      hsep (hsc_xinv.trans ((hext2_sc x (y u) (x⁻¹ u)).mp h).symm)
    have h2 : ¬ (ext2 x).SameCycle b (ι (x⁻¹ u)) := fun h => hext2_not_b x (x⁻¹ u) h.symm
    rw [sameCycle_mul_swap_other (ext2 x) h1 h2]
    exact hext2_not_a x (x⁻¹ u)
  have hoL_x1_xinv : oL x₁ (ι (x⁻¹ u)) = oL x u := by
    have h1 : ¬ (ext2 x).SameCycle (ι (y u)) (ι (x⁻¹ u)) := fun h =>
      hsep (hsc_xinv.trans ((hext2_sc x (y u) (x⁻¹ u)).mp h).symm)
    have h2 : ¬ (ext2 x).SameCycle b (ι (x⁻¹ u)) := fun h => hext2_not_b x (x⁻¹ u) h.symm
    rw [oL_mul_swap_other (ext2 x) h1 h2, hext2_oL_ι, ← oL_of_sameCycle hsc_xinv]
  have hoL_x1_a : oL x₁ a = 1 := by
    have h1 : ¬ (ext2 x).SameCycle (ι (y u)) a := hext2_not_a x (y u)
    have h2 : ¬ (ext2 x).SameCycle b a := fun h => hext2_not_ab x h.symm
    rw [oL_mul_swap_other (ext2 x) h1 h2, hext2_oL_a]
  have hfx' : fullCycleType x' + {oL x u, oL x (y u)} =
      fullCycleType x + {oL x u + 1, oL x (y u) + 1} := by
    have hm1 := fullCycleType_mul_swap (ext2 x) hnb1
    rw [hext2_fct, hext2_oL_ι, hext2_oL_b] at hm1
    have hm2 := fullCycleType_mul_swap x₁ hx1_sc_xinv
    rw [hoL_x1_xinv, hoL_x1_a] at hm2
    have hsum : fullCycleType x' + {oL x u, oL x (y u)} + ({1} + {1}) =
        (fullCycleType x + {oL x u + 1, oL x (y u) + 1}) + ({1} + {1}) := by
      have hp1 : ({oL x u, 1} : Multiset ℕ) = {oL x u} + {1} := rfl
      have hp2 : ({oL x (y u), 1} : Multiset ℕ) = {oL x (y u)} + {1} := rfl
      have hp3 : ({1, 1} : Multiset ℕ) = {1} + {1} := rfl
      have hp4 : ({oL x u, oL x (y u)} : Multiset ℕ) = {oL x u} + {oL x (y u)} := rfl
      have hp5 : ({oL x u + 1, oL x (y u) + 1} : Multiset ℕ) = {oL x u + 1} + {oL x (y u) + 1} := rfl
      rw [hp1] at hm2; rw [hp2, hp3] at hm1
      calc fullCycleType x' + {oL x u, oL x (y u)} + ({1} + {1})
          = (fullCycleType x' + ({oL x u} + {1})) + {oL x (y u)} + {1} := by rw [hp4]; abel
        _ = (fullCycleType x₁ + {oL x u + 1}) + {oL x (y u)} + {1} := by rw [hm2]
        _ = (fullCycleType x₁ + ({oL x (y u)} + {1})) + {oL x u + 1} := by abel
        _ = (fullCycleType x + ({1} + {1}) + {oL x (y u) + 1}) + {oL x u + 1} := by rw [hm1]
        _ = (fullCycleType x + {oL x u + 1, oL x (y u) + 1}) + ({1} + {1}) := by rw [hp5]; abel
    exact add_right_cancel hsum
  -- 4. Cycle structure of `y' = ext2 y * swap a b`
  have hfy' : fullCycleType y' = fullCycleType y + {2} := by
    have hm := fullCycleType_mul_swap (ext2 y) (hext2_not_ab y)
    rw [hext2_fct, hext2_oL_a, hext2_oL_b] at hm
    have hcancel : fullCycleType y' + {1, 1} = (fullCycleType y + {2}) + {1, 1} := by
      calc fullCycleType y' + {1, 1}
          = fullCycleType y + {1, 1} + {1 + 1} := hm
        _ = (fullCycleType y + {2}) + {1, 1} := by abel
    exact add_right_cancel hcancel
  -- 5. Cycle structure of `z' = (φ * ext2 z * φ) * swap (ι u) b`
  let z₀ := φ * ext2 z * φ
  have hφ_inv : φ⁻¹ = φ := swap_inv _ _
  have hφ_sc : ∀ p q : Fin (d + 2), z₀.SameCycle (φ p) (φ q) ↔ (ext2 z).SameCycle p q := by
    intro p q
    have hpow : ∀ n : ℤ, z₀ ^ n = φ * (ext2 z ^ n) * φ := fun n => by
      have h1 : z₀ = φ * ext2 z * φ⁻¹ := by rw [hφ_inv]
      rw [h1, conj_zpow, hφ_inv]
    constructor
    · rintro ⟨n, hn⟩; refine ⟨n, ?_⟩
      have h1 := congrArg φ hn
      rw [hpow n, Perm.mul_apply, Perm.mul_apply, swap_apply_self, swap_apply_self, swap_apply_self] at h1
      exact h1
    · rintro ⟨n, hn⟩; refine ⟨n, ?_⟩
      rw [hpow n, Perm.mul_apply, Perm.mul_apply, swap_apply_self, hn]
  have hφ_oL : ∀ p : Fin (d + 2), oL z₀ (φ p) = oL (ext2 z) p := by
    intro p; simp only [oL]
    refine Finset.card_bij (fun v _ => φ v) ?_ ?_ ?_
    · intro v hv; rw [mem_orbSet] at hv ⊢
      have hv' : z₀.SameCycle (φ p) (φ (φ v)) := by simpa [φ] using hv
      exact (hφ_sc p (φ v)).mp hv'
    · intro v1 _ v2 _ h; exact φ.injective h
    · intro q hq; refine ⟨φ q, ?_, swap_apply_self _ _ q⟩
      rw [mem_orbSet] at hq ⊢; exact (hφ_sc p q).mpr hq
  have hφ_b : φ b = b := swap_apply_of_ne_of_ne (hb_ne u) hab.symm
  have hz0_nb : ¬ z₀.SameCycle (ι u) b := by
    have h1 : ι u = φ a := (swap_apply_right (ι u) a).symm
    rw [h1, ← hφ_b, hφ_sc]; exact hext2_not_ab z
  have hfz' : fullCycleType z' = fullCycleType z + {2} := by
    have hm := fullCycleType_mul_swap z₀ hz0_nb
    have hz0_fct : fullCycleType z₀ = fullCycleType z + {1, 1} := by
      have h1 : z₀ = φ * ext2 z * φ⁻¹ := by rw [hφ_inv]
      rw [h1, fullCycleType_conj, hext2_fct]
    have hoL_z0_u : oL z₀ (ι u) = 1 := by
      rw [show ι u = φ a from (swap_apply_right _ _).symm, hφ_oL, hext2_oL_a]
    have hoL_z0_b : oL z₀ b = 1 := by rw [← hφ_b, hφ_oL, hext2_oL_b]
    rw [hz0_fct, hoL_z0_u, hoL_z0_b] at hm
    have hcancel : fullCycleType z' + {1, 1} = (fullCycleType z + {2}) + {1, 1} := by
      calc fullCycleType z' + {1, 1}
          = fullCycleType z + {1, 1} + {1 + 1} := hm
        _ = (fullCycleType z + {2}) + {1, 1} := by abel
    exact add_right_cancel hcancel
  -- 6. Detailed `SameCycle` and `oL` facts for `x'`, `y'`, `z'`
  have hx1_sc_ι : ∀ v w : Fin d, x₁.SameCycle (ι v) (ι w) ↔ x.SameCycle v w := by
    intro v w
    by_cases hv : x.SameCycle (y u) v
    · have h1 : x₁.SameCycle (ι (y u)) (ι v) :=
        (sameCycle_mul_swap (ext2 x) hnb1 _).mpr (Or.inl ((hext2_sc x _ _).mpr hv))
      constructor
      · intro hsc
        rcases (sameCycle_mul_swap (ext2 x) hnb1 _).mp (h1.trans hsc) with hbl | hbr
        · exact hv.symm.trans ((hext2_sc x _ _).mp hbl)
        · exact absurd hbr.symm (hext2_not_b x w)
      · intro hvw
        exact h1.symm.trans ((sameCycle_mul_swap (ext2 x) hnb1 _).mpr (Or.inl ((hext2_sc x _ _).mpr (hv.trans hvw))))
    · have hna : ¬ (ext2 x).SameCycle (ι (y u)) (ι v) := fun h => hv ((hext2_sc x _ _).mp h)
      have hnb : ¬ (ext2 x).SameCycle b (ι v) := fun h => hext2_not_b x v h.symm
      rw [sameCycle_mul_swap_other (ext2 x) hna hnb, hext2_sc]
  have hx'_sc_ι : ∀ v w : Fin d, x'.SameCycle (ι v) (ι w) ↔ x.SameCycle v w := by
    intro v w
    by_cases hv : x.SameCycle (x⁻¹ u) v
    · have h1 : x'.SameCycle (ι (x⁻¹ u)) (ι v) :=
        (sameCycle_mul_swap x₁ hx1_sc_xinv _).mpr (Or.inl ((hx1_sc_ι _ _).mpr hv))
      constructor
      · intro hsc
        rcases (sameCycle_mul_swap x₁ hx1_sc_xinv _).mp (h1.trans hsc) with hbl | hbr
        · exact hv.symm.trans ((hx1_sc_ι _ _).mp hbl)
        · have hna : ¬ (ext2 x).SameCycle (ι (y u)) a := hext2_not_a x (y u)
          have hnb : ¬ (ext2 x).SameCycle b a := fun h => hext2_not_ab x h.symm
          have h2 := (sameCycle_mul_swap_other (ext2 x) hna hnb).mp hbr
          exact absurd h2.symm (hext2_not_a x w)
      · intro hvw
        exact h1.symm.trans ((sameCycle_mul_swap x₁ hx1_sc_xinv _).mpr (Or.inl ((hx1_sc_ι _ _).mpr (hv.trans hvw))))
    · have hna : ¬ x₁.SameCycle (ι (x⁻¹ u)) (ι v) := fun h => hv ((hx1_sc_ι _ _).mp h)
      have hnb : ¬ x₁.SameCycle a (ι v) := fun h => by
        have h1 : ¬ (ext2 x).SameCycle (ι (y u)) a := hext2_not_a x (y u)
        have h2 : ¬ (ext2 x).SameCycle b a := fun hc => hext2_not_ab x hc.symm
        exact hext2_not_a x v ((sameCycle_mul_swap_other (ext2 x) h1 h2).mp h).symm
      rw [sameCycle_mul_swap_other x₁ hna hnb, hx1_sc_ι]
  have hx'_ua : x'.SameCycle (ι u) a := by
    have h1 : x'.SameCycle (ι (x⁻¹ u)) (ι u) := (hx'_sc_ι _ _).mpr ⟨1, by simp⟩
    have h2 : x'.SameCycle (ι (x⁻¹ u)) a :=
      (sameCycle_mul_swap x₁ hx1_sc_xinv a).mpr (Or.inr (SameCycle.refl _ a))
    exact h1.symm.trans h2
  have hx'_yub : x'.SameCycle (ι (y u)) b := by
    have h1 : x₁.SameCycle (ι (y u)) b :=
      (sameCycle_mul_swap (ext2 x) hnb1 b).mpr (Or.inr (SameCycle.refl _ b))
    have hna : ¬ x₁.SameCycle (ι (x⁻¹ u)) (ι (y u)) := fun h =>
      hsep (hsc_xinv.trans ((hx1_sc_ι _ _).mp h))
    have hnb : ¬ x₁.SameCycle a (ι (y u)) := fun h => by
      have h2 : ¬ (ext2 x).SameCycle (ι (y u)) a := hext2_not_a x (y u)
      have h3 : ¬ (ext2 x).SameCycle b a := fun hc => hext2_not_ab x hc.symm
      exact hext2_not_a x (y u) ((sameCycle_mul_swap_other (ext2 x) h2 h3).mp h).symm
    exact (sameCycle_mul_swap_other x₁ hna hnb).mpr h1
  have hx'_not_ab : ¬ x'.SameCycle a b := fun h =>
    hsep ((hx'_sc_ι u (y u)).mp ((hx'_ua.trans h).trans hx'_yub.symm))
  refine ⟨hmul', htr', hfx', hfy', hfz', hx'_ua, hx'_yub, hx'_not_ab, ?_, ?_, ?_, hx'_sc_ι,
    ?_, ?_, by simp [y', hext2_b], by simp [y', hext2_a],
    fun v => by simp [y', swap_apply_of_ne_of_ne (ha_ne v).symm (hb_ne v).symm, hext2_ι],
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    have hsc : x'.SameCycle (ι (x⁻¹ u)) (ι v) :=
      (hx'_sc_ι _ _).mpr (hsc_xinv.symm.trans hv)
    rw [← oL_of_sameCycle hsc, oL_mul_swap_left x₁ hx1_sc_xinv, hoL_x1_xinv, hoL_x1_a,
      oL_of_sameCycle hv]
  · intro v hv
    have hna : ¬ x₁.SameCycle (ι (x⁻¹ u)) (ι v) := fun h =>
      hsep (hsc_xinv.trans (((hx1_sc_ι _ _).mp h).trans hv.symm))
    have hnb : ¬ x₁.SameCycle a (ι v) := fun h => by
      have h1 : ¬ (ext2 x).SameCycle (ι (y u)) a := hext2_not_a x (y u)
      have h2 : ¬ (ext2 x).SameCycle b a := fun hc => hext2_not_ab x hc.symm
      exact hext2_not_a x v ((sameCycle_mul_swap_other (ext2 x) h1 h2).mp h).symm
    rw [oL_mul_swap_other x₁ hna hnb]
    have hsc1 : x₁.SameCycle (ι (y u)) (ι v) := (hx1_sc_ι _ _).mpr hv
    rw [← oL_of_sameCycle hsc1, oL_mul_swap_left (ext2 x) hnb1, hext2_oL_ι, hext2_oL_b,
      oL_of_sameCycle hv]
  · intro v hnu hnyu
    have hna : ¬ x₁.SameCycle (ι (x⁻¹ u)) (ι v) := fun h =>
      hnu (hsc_xinv.trans ((hx1_sc_ι _ _).mp h))
    have hnb : ¬ x₁.SameCycle a (ι v) := fun h => by
      have h1 : ¬ (ext2 x).SameCycle (ι (y u)) a := hext2_not_a x (y u)
      have h2 : ¬ (ext2 x).SameCycle b a := fun hc => hext2_not_ab x hc.symm
      exact hext2_not_a x v ((sameCycle_mul_swap_other (ext2 x) h1 h2).mp h).symm
    have hna2 : ¬ (ext2 x).SameCycle (ι (y u)) (ι v) := fun h => hnyu ((hext2_sc x _ _).mp h)
    have hnb2 : ¬ (ext2 x).SameCycle b (ι v) := fun h => hext2_not_b x v h.symm
    rw [oL_mul_swap_other x₁ hna hnb, oL_mul_swap_other (ext2 x) hna2 hnb2, hext2_oL_ι]
  · rw [oL_mul_swap_left (ext2 y) (hext2_not_ab y), hext2_oL_a, hext2_oL_b]
  · exact (sameCycle_mul_swap (ext2 y) (hext2_not_ab y) b).mpr (Or.inr (SameCycle.refl _ b))
  · intro v
    have hna : ¬ (ext2 y).SameCycle a (ι v) := fun h => hext2_not_a y v h.symm
    have hnb : ¬ (ext2 y).SameCycle b (ι v) := fun h => hext2_not_b y v h.symm
    refine ⟨by rw [oL_mul_swap_other (ext2 y) hna hnb, hext2_oL_ι], fun hsc => ?_⟩
    rcases (sameCycle_mul_swap (ext2 y) (hext2_not_ab y) (ι v)).mp hsc with h1 | h2
    · exact hna h1
    · exact hnb h2
  · intro v w
    have hna : ¬ (ext2 y).SameCycle a (ι v) := fun h => hext2_not_a y v h.symm
    have hnb : ¬ (ext2 y).SameCycle b (ι v) := fun h => hext2_not_b y v h.symm
    rw [sameCycle_mul_swap_other (ext2 y) hna hnb, hext2_sc]
  · have hsc : z'.SameCycle (ι u) b :=
      (sameCycle_mul_swap z₀ hz0_nb b).mpr (Or.inr (SameCycle.refl _ b))
    rw [← oL_of_sameCycle hsc, oL_mul_swap_left z₀ hz0_nb,
      show ι u = φ a from (swap_apply_right _ _).symm, ← hφ_b, hφ_oL, hφ_oL, hext2_oL_a, hext2_oL_b]
  · exact ((sameCycle_mul_swap z₀ hz0_nb b).mpr (Or.inr (SameCycle.refl _ b))).symm
  · intro v
    have hna : ¬ z₀.SameCycle (ι u) (φ (ι v)) := by
      rw [show ι u = φ a from (swap_apply_right _ _).symm, hφ_sc]
      exact fun h => hext2_not_a z v h.symm
    have hnb : ¬ z₀.SameCycle b (φ (ι v)) := by
      rw [← hφ_b, hφ_sc]; exact fun h => hext2_not_b z v h.symm
    refine ⟨by rw [oL_mul_swap_other z₀ hna hnb, hφ_oL, hext2_oL_ι], fun hsc => ?_⟩
    have hsc' : z'.SameCycle (ι u) (φ (ι v)) :=
      ((sameCycle_mul_swap z₀ hz0_nb b).mpr (Or.inr (SameCycle.refl _ b))).trans hsc
    rcases (sameCycle_mul_swap z₀ hz0_nb (φ (ι v))).mp hsc' with h1 | h2
    · exact hna h1
    · exact hnb h2
  · intro v w
    have hna : ¬ z₀.SameCycle (ι u) (φ (ι v)) := by
      rw [show ι u = φ a from (swap_apply_right _ _).symm, hφ_sc]
      exact fun h => hext2_not_a z v h.symm
    have hnb : ¬ z₀.SameCycle b (φ (ι v)) := by
      rw [← hφ_b, hφ_sc]; exact fun h => hext2_not_b z v h.symm
    rw [sameCycle_mul_swap_other z₀ hna hnb, hφ_sc, hext2_sc]



private def HasSubState (r p d nb nc : ℕ) (F : Fin r → ℕ) (bw : Fin nb → ℕ) (bc : Fin nc → ℕ)
    (wTouch : Fin nb → Fin r → Prop) (cTouch : Fin nc → Fin r → Prop)
    (adj : Fin nb → Fin nc → Prop)
    (fa fb : Fin p → Fin r) (ew : Fin p → Fin nb) (ec : Fin p → Fin nc) : Prop :=
  ∃ (x y z : Perm (Fin d)) (G : Fin r → Fin d) (W : Fin nb → Fin d) (C : Fin nc → Fin d)
    (E : Fin p → Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = (List.ofFn F : Multiset ℕ) ∧
    (∀ t, oL x (G t) = F t) ∧ (∀ t₁ t₂, t₁ ≠ t₂ → ¬ x.SameCycle (G t₁) (G t₂)) ∧
    (∀ i, oL y (W i) = bw i) ∧ (∀ i₁ i₂, i₁ ≠ i₂ → ¬ y.SameCycle (W i₁) (W i₂)) ∧
    (∀ j, oL z (C j) = bc j) ∧ (∀ j₁ j₂, j₁ ≠ j₂ → ¬ z.SameCycle (C j₁) (C j₂)) ∧
    fullCycleType y = (List.ofFn bw : Multiset ℕ) ∧
    fullCycleType z = (List.ofFn bc : Multiset ℕ) ∧
    (∀ i t, wTouch i t → ∃ e : Fin d, y.SameCycle (W i) e ∧ x.SameCycle (G t) (y e)) ∧
    (∀ j t, cTouch j t → ∃ e : Fin d, z.SameCycle (C j) e ∧ x.SameCycle (G t) (y e)) ∧
    (∀ i j, adj i j → ∃ e : Fin d, y.SameCycle (W i) e ∧ z.SameCycle (C j) e) ∧
    (∀ k₁ k₂, k₁ ≠ k₂ → E k₁ ≠ E k₂) ∧
    (∀ k, fa k ≠ fb k ∧ x.SameCycle (G (fa k)) (E k) ∧ x.SameCycle (G (fb k)) (y (E k)) ∧
      y.SameCycle (W (ew k)) (E k) ∧ z.SameCycle (C (ec k)) (E k))



private lemma subState_step {r p d nb nc : ℕ} {F : Fin r → ℕ}
    {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
    {wTouch : Fin nb → Fin r → Prop} {cTouch : Fin nc → Fin r → Prop}
    {adj : Fin nb → Fin nc → Prop}
    {fa fb : Fin p → Fin r} {ew : Fin p → Fin nb} {ec : Fin p → Fin nc}
    (h : HasSubState r p d nb nc F bw bc wTouch cTouch adj fa fb ew ec)
    (k₀ : Fin p) :
    HasSubState r p (d + 2) (nb + 1) (nc + 1)
      (Function.update (Function.update F (fa k₀) (F (fa k₀) + 1)) (fb k₀) (F (fb k₀) + 1))
      (Fin.snoc bw 2) (Fin.snoc bc 2)
      (Fin.snoc wTouch (fun t => t = fa k₀ ∨ t = fb k₀))
      (Fin.snoc cTouch (fun t => t = fa k₀ ∨ t = fb k₀))
      (fun i j =>
        i.lastCases
          (j.lastCases True (fun j0 => j0 = ec k₀))
          (fun i0 => j.lastCases (i0 = ew k₀)
            (fun j0 => adj i0 j0 ∧ ¬ (i0 = ew k₀ ∧ j0 = ec k₀))))
      fa fb
      (Function.update (fun k => Fin.castSucc (ew k)) k₀ (Fin.last nb))
      (fun k => Fin.castSucc (ec k)) := by
  rcases h with ⟨x, y, z, G, W, C, E, hxyz, htr, hfx, hG, hGd, hW, hWd, hC, hCd, hfy, hfz,
    hwt, hct, hadj, hE_inj, hE_prop⟩
  rcases hE_prop k₀ with ⟨hfab0, hGfa0, hGfb0, hW0, hC0⟩
  have hsep : ¬ x.SameCycle (E k₀) (y (E k₀)) := fun hc =>
    hGd (fa k₀) (fb k₀) hfab0 ((hGfa0.trans hc).trans hGfb0.symm)
  rcases subdivide_edge_perm hxyz htr (E k₀) hsep with
    ⟨hxyz', htr', hfx', hfy', hfz', hx'_ua, hx'_yub, hx'_nab,
      hx'_oL1, hx'_oL2, hx'_oL0, hx'_sc,
      hy'_oLa, hy'_ab, hy'_a, hy'_b, hy'_ι, hy'_oLι, hy'_sc,
      hz'_oLb, hz'_bu, hz'_oLφ, hz'_sc⟩
  let a : Fin (d + 2) := 0
  let b : Fin (d + 2) := 1
  let ι : Fin d → Fin (d + 2) := fun i => i.succ.succ
  let φ : Perm (Fin (d + 2)) := swap (ι (E k₀)) a
  let x' : Perm (Fin (d + 2)) := ext0 (ext0 x) * swap (ι (y (E k₀))) b * swap (ι (x⁻¹ (E k₀))) a
  let y' : Perm (Fin (d + 2)) := ext0 (ext0 y) * swap a b
  let z' : Perm (Fin (d + 2)) := φ * ext0 (ext0 z) * φ * swap (ι (E k₀)) b
  let G' : Fin r → Fin (d + 2) := fun t => ι (G t)
  let W' : Fin (nb + 1) → Fin (d + 2) := Fin.snoc (fun i => ι (W i)) a
  let C' : Fin (nc + 1) → Fin (d + 2) := Fin.snoc (fun j => φ (ι (C j))) b
  let E' : Fin p → Fin (d + 2) := Function.update (fun k => ι (E k)) k₀ a
  have hfx_new : fullCycleType x' =
      (List.ofFn (Function.update (Function.update F (fa k₀) (F (fa k₀) + 1))
        (fb k₀) (F (fb k₀) + 1)) : Multiset ℕ) := by
    have hoL1 : oL x (E k₀) = F (fa k₀) := by rw [← oL_of_sameCycle hGfa0, hG]
    have hoL2 : oL x (y (E k₀)) = F (fb k₀) := by rw [← oL_of_sameCycle hGfb0, hG]
    rw [hoL1, hoL2, hfx] at hfx'
    have hupd1 := ofFn_update_add_one F (fa k₀)
    have hupd2 := ofFn_update_add_one (Function.update F (fa k₀) (F (fa k₀) + 1)) (fb k₀)
    rw [Function.update_of_ne hfab0.symm] at hupd2
    have h1 : fullCycleType x' + ({F (fa k₀)} + {F (fb k₀)}) =
        (List.ofFn (Function.update (Function.update F (fa k₀) (F (fa k₀) + 1))
          (fb k₀) (F (fb k₀) + 1)) : Multiset ℕ) + ({F (fa k₀)} + {F (fb k₀)}) := by
      have hp1 : ({F (fa k₀), F (fb k₀)} : Multiset ℕ) = {F (fa k₀)} + {F (fb k₀)} := rfl
      have hp2 : ({F (fa k₀) + 1, F (fb k₀) + 1} : Multiset ℕ) = {F (fa k₀) + 1} + {F (fb k₀) + 1} := rfl
      rw [hp1, hp2] at hfx'
      calc fullCycleType x' + ({F (fa k₀)} + {F (fb k₀)})
          = (List.ofFn F : Multiset ℕ) + ({F (fa k₀) + 1} + {F (fb k₀) + 1}) := hfx'
        _ = ((List.ofFn F : Multiset ℕ) + {F (fa k₀) + 1}) + {F (fb k₀) + 1} := by abel
        _ = ((List.ofFn (Function.update F (fa k₀) (F (fa k₀) + 1)) : Multiset ℕ) + {F (fa k₀)}) +
            {F (fb k₀) + 1} := by rw [← hupd1]
        _ = ((List.ofFn (Function.update F (fa k₀) (F (fa k₀) + 1)) : Multiset ℕ) +
            {F (fb k₀) + 1}) + {F (fa k₀)} := by abel
        _ = ((List.ofFn (Function.update (Function.update F (fa k₀) (F (fa k₀) + 1))
            (fb k₀) (F (fb k₀) + 1)) : Multiset ℕ) + {F (fb k₀)}) + {F (fa k₀)} := by rw [← hupd2]
        _ = _ := by abel
    exact add_right_cancel h1
  have hfy_new : fullCycleType y' = (List.ofFn (Fin.snoc bw 2) : Multiset ℕ) := by
    rw [hfy', hfy, ofFn_snoc_multiset]
  have hfz_new : fullCycleType z' = (List.ofFn (Fin.snoc bc 2) : Multiset ℕ) := by
    rw [hfz', hfz, ofFn_snoc_multiset]
  refine ⟨x', y', z', G', W', C', E', hxyz', htr', hfx_new, ?_, ?_, ?_, ?_, ?_, ?_,
    hfy_new, hfz_new, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    by_cases htb : t = fb k₀
    · subst htb; simp only [Function.update_self]
      rw [hx'_oL2 (G (fb k₀)) hGfb0.symm, hG (fb k₀)]
    · rw [Function.update_of_ne htb]
      by_cases hta : t = fa k₀
      · subst hta; simp only [Function.update_self]
        rw [hx'_oL1 (G (fa k₀)) hGfa0.symm, hG (fa k₀)]
      · rw [Function.update_of_ne hta]
        rw [hx'_oL0 (G t) (fun hc => hGd (fa k₀) t (Ne.symm hta) (hGfa0.trans hc))
          (fun hc => hGd (fb k₀) t (Ne.symm htb) (hGfb0.trans hc)), hG t]
  · intro t₁ t₂ hne hsc; exact hGd t₁ t₂ hne ((hx'_sc _ _).mp hsc)
  · intro i
    induction i using Fin.lastCases with
    | last => simp only [W', Fin.snoc_last]; exact hy'_oLa
    | cast i0 => simp only [W', Fin.snoc_castSucc]; rw [(hy'_oLι (W i0)).1, hW i0]
  · intro i₁ i₂
    induction i₁ using Fin.lastCases with
    | last =>
      induction i₂ using Fin.lastCases with
      | last => intro hne; exact absurd rfl hne
      | cast j0 => intro _ hsc; simp only [W', Fin.snoc_last, Fin.snoc_castSucc] at hsc; exact (hy'_oLι (W j0)).2 hsc
    | cast i0 =>
      induction i₂ using Fin.lastCases with
      | last => intro _ hsc; simp only [W', Fin.snoc_last, Fin.snoc_castSucc] at hsc; exact (hy'_oLι (W i0)).2 hsc.symm
      | cast j0 =>
        intro hne hsc; simp only [W', Fin.snoc_castSucc] at hsc
        exact hWd i0 j0 (fun hc => hne (by rw [hc])) ((hy'_sc _ _).mp hsc)
  · intro j
    induction j using Fin.lastCases with
    | last => simp only [C', Fin.snoc_last]; exact hz'_oLb
    | cast j0 => simp only [C', Fin.snoc_castSucc]; rw [(hz'_oLφ (C j0)).1, hC j0]
  · intro j₁ j₂
    induction j₁ using Fin.lastCases with
    | last =>
      induction j₂ using Fin.lastCases with
      | last => intro hne; exact absurd rfl hne
      | cast j0 => intro _ hsc; simp only [C', Fin.snoc_last, Fin.snoc_castSucc] at hsc; exact (hz'_oLφ (C j0)).2 hsc
    | cast i0 =>
      induction j₂ using Fin.lastCases with
      | last => intro _ hsc; simp only [C', Fin.snoc_last, Fin.snoc_castSucc] at hsc; exact (hz'_oLφ (C i0)).2 hsc.symm
      | cast j0 =>
        intro hne hsc; simp only [C', Fin.snoc_castSucc] at hsc
        exact hCd i0 j0 (fun hc => hne (by rw [hc])) ((hz'_sc _ _).mp hsc)
  · -- `wTouch'`
    intro i t
    induction i using Fin.lastCases with
    | last =>
      simp only [W', Fin.snoc_last]
      rintro (rfl | rfl)
      · exact ⟨b, hy'_ab, by rw [hy'_b]; exact ((hx'_sc _ _).mpr hGfa0).trans hx'_ua⟩
      · exact ⟨a, SameCycle.refl _ _, by rw [hy'_a]; exact ((hx'_sc _ _).mpr hGfb0).trans hx'_yub⟩
    | cast i0 =>
      simp only [W', Fin.snoc_castSucc]
      intro hit
      rcases hwt i0 t hit with ⟨e, hWe, hge⟩
      exact ⟨ι e, (hy'_sc _ _).mpr hWe, by rw [hy'_ι]; exact (hx'_sc _ _).mpr hge⟩
  · -- `cTouch'`
    intro j t
    induction j using Fin.lastCases with
    | last =>
      simp only [C', Fin.snoc_last]
      rintro (rfl | rfl)
      · exact ⟨b, SameCycle.refl _ _, by rw [hy'_b]; exact ((hx'_sc _ _).mpr hGfa0).trans hx'_ua⟩
      · exact ⟨ι (E k₀), hz'_bu, by rw [hy'_ι]; exact (hx'_sc _ _).mpr hGfb0⟩
    | cast j0 =>
      simp only [C', Fin.snoc_castSucc]
      intro hjt
      rcases hct j0 t hjt with ⟨e, hCe, hge⟩
      by_cases he0 : e = E k₀
      · subst he0
        have ht_eq : t = fb k₀ := by
          by_contra hne; exact hGd (fb k₀) t (Ne.symm hne) (hGfb0.trans hge.symm)
        subst ht_eq
        refine ⟨a, ?_, by rw [hy'_a]; exact ((hx'_sc _ _).mpr hGfb0).trans hx'_yub⟩
        have h1 : a = φ (ι (E k₀)) := (swap_apply_left _ _).symm
        rw [h1]; exact (hz'_sc _ _).mpr hCe
      · have hφe : φ (ι e) = ι e :=
          swap_apply_of_ne_of_ne (fun hc => he0 (Fin.succ_injective _ (Fin.succ_injective _ hc)))
            (Fin.succ_ne_zero _)
        refine ⟨ι e, ?_, by rw [hy'_ι]; exact (hx'_sc _ _).mpr hge⟩
        rw [← hφe]; exact (hz'_sc _ _).mpr hCe
  · -- `adj'`
    intro i j
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => intro _; simp only [W', C', Fin.snoc_last]; exact ⟨b, hy'_ab, SameCycle.refl _ _⟩
      | cast j0 =>
        simp only [W', C', Fin.snoc_last, Fin.snoc_castSucc, Fin.lastCases_last, Fin.lastCases_castSucc]
        rintro rfl
        refine ⟨a, SameCycle.refl _ _, ?_⟩
        rw [show a = φ (ι (E k₀)) from (swap_apply_left _ _).symm]
        exact (hz'_sc _ _).mpr hC0
    | cast i0 =>
      induction j using Fin.lastCases with
      | last =>
        simp only [W', C', Fin.snoc_last, Fin.snoc_castSucc, Fin.lastCases_last, Fin.lastCases_castSucc]
        rintro rfl
        exact ⟨ι (E k₀), (hy'_sc _ _).mpr hW0, hz'_bu⟩
      | cast j0 =>
        simp only [W', C', Fin.snoc_castSucc, Fin.lastCases_castSucc]
        rintro ⟨hij, hnot⟩
        rcases hadj i0 j0 hij with ⟨e, hWe, hCe⟩
        have he0 : e ≠ E k₀ := by
          rintro rfl
          apply hnot
          refine ⟨?_, ?_⟩
          · by_contra hne; exact hWd i0 (ew k₀) hne (hWe.trans hW0.symm)
          · by_contra hne; exact hCd j0 (ec k₀) hne (hCe.trans hC0.symm)
        have hφe : φ (ι e) = ι e :=
          swap_apply_of_ne_of_ne (fun hc => he0 (Fin.succ_injective _ (Fin.succ_injective _ hc)))
            (Fin.succ_ne_zero _)
        exact ⟨ι e, (hy'_sc _ _).mpr hWe, by rw [← hφe]; exact (hz'_sc _ _).mpr hCe⟩
  · -- `E'` injective
    intro k₁ k₂ hne
    by_cases h1 : k₁ = k₀
    · subst h1; simp only [E', Function.update_self, Function.update_of_ne hne.symm]
      exact (Fin.succ_ne_zero _).symm
    · by_cases h2 : k₂ = k₀
      · subst h2; simp only [E', Function.update_self, Function.update_of_ne h1]
        exact Fin.succ_ne_zero _
      · simp only [E', Function.update_of_ne h1, Function.update_of_ne h2]
        intro hc; exact hE_inj k₁ k₂ hne (Fin.succ_injective _ (Fin.succ_injective _ hc))
  · -- `E'` properties
    intro k
    by_cases hk : k = k₀
    · subst hk
      simp only [E', W', C', Function.update_self, Fin.snoc_last, Fin.snoc_castSucc]
      refine ⟨hfab0, ((hx'_sc _ _).mpr hGfa0).trans hx'_ua,
        by rw [hy'_a]; exact ((hx'_sc _ _).mpr hGfb0).trans hx'_yub,
        SameCycle.refl _ _, ?_⟩
      rw [show a = φ (ι (E k)) from (swap_apply_left _ _).symm]
      exact (hz'_sc _ _).mpr hC0
    · simp only [E', W', C', Function.update_of_ne hk, Fin.snoc_castSucc]
      rcases hE_prop k with ⟨hfabk, hGfak, hGfbk, hWk, hCk⟩
      have he_ne : E k ≠ E k₀ := hE_inj k k₀ hk
      have hφk : φ (ι (E k)) = ι (E k) :=
        swap_apply_of_ne_of_ne (fun hc => he_ne (Fin.succ_injective _ (Fin.succ_injective _ hc)))
          (Fin.succ_ne_zero _)
      refine ⟨hfabk, (hx'_sc _ _).mpr hGfak,
        by rw [hy'_ι]; exact (hx'_sc _ _).mpr hGfbk,
        (hy'_sc _ _).mpr hWk, by rw [← hφk]; exact (hz'_sc _ _).mpr hCk⟩



private lemma subState_ThetaWB111 :
    HasSubState 3 3 3 1 1 ![1, 1, 1] ![3] ![3]
      (fun _ _ => True) (fun _ _ => True) (fun _ _ => True)
      ![0, 1, 2] ![1, 2, 0] ![0, 0, 0] ![0, 0, 0] := by
  let x : Perm (Fin 3) := 1
  let y : Perm (Fin 3) := swap 0 1 * swap 1 2
  let z : Perm (Fin 3) := y⁻¹
  have hxyz : x * y * z = 1 := by decide
  refine ⟨x, y, z, ![0, 1, 2], ![0], ![0], ![0, 1, 2], hxyz, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    have hy : y ∈ Subgroup.closure ({x, y, z} : Set (Perm (Fin 3))) :=
      Subgroup.subset_closure (by simp)
    have h0 : ∀ v : Fin 3, ∃ g ∈ Subgroup.closure ({x, y, z} : Set (Perm (Fin 3))), g 0 = v := by
      intro v; fin_cases v
      · exact ⟨1, Subgroup.one_mem _, rfl⟩
      · exact ⟨y, hy, by decide⟩
      · exact ⟨y ^ 2, Subgroup.pow_mem _ hy 2, by decide⟩
    rcases h0 i with ⟨g1, hg1, h1⟩
    rcases h0 j with ⟨g2, hg2, h2⟩
    exact ⟨g2 * g1⁻¹, Subgroup.mul_mem _ hg2 (Subgroup.inv_mem _ hg1), by simp [← h1, h2]⟩
  · decide
  · intro t; fin_cases t <;> decide
  · intro t₁ t₂ hne; fin_cases t₁ <;> fin_cases t₂ <;> first | exact absurd rfl hne | decide
  · intro i; fin_cases i; decide
  · intro i₁ i₂ hne; exact absurd (Subsingleton.elim i₁ i₂) hne
  · intro j; fin_cases j; decide
  · intro j₁ j₂ hne; exact absurd (Subsingleton.elim j₁ j₂) hne
  · decide
  · decide
  · intro i t _; fin_cases i; fin_cases t
    · exact ⟨2, ⟨2, by decide⟩, ⟨0, by decide⟩⟩
    · exact ⟨0, ⟨0, rfl⟩, ⟨0, by decide⟩⟩
    · exact ⟨1, ⟨1, by decide⟩, ⟨0, by decide⟩⟩
  · intro j t _; fin_cases j; fin_cases t
    · exact ⟨2, ⟨1, by decide⟩, ⟨0, by decide⟩⟩
    · exact ⟨0, ⟨0, rfl⟩, ⟨0, by decide⟩⟩
    · exact ⟨1, ⟨2, by decide⟩, ⟨0, by decide⟩⟩
  · intro i j _; fin_cases i; fin_cases j; exact ⟨0, ⟨0, rfl⟩, ⟨0, rfl⟩⟩
  · intro k₁ k₂ hne; fin_cases k₁ <;> fin_cases k₂ <;> first | exact absurd rfl hne | decide
  · intro k; fin_cases k
    · exact ⟨by decide, ⟨0, rfl⟩, ⟨0, by decide⟩, ⟨0, rfl⟩, ⟨0, rfl⟩⟩
    · exact ⟨by decide, ⟨0, rfl⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩⟩
    · exact ⟨by decide, ⟨0, rfl⟩, ⟨0, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩⟩



private lemma subState_iter (n : ℕ) :
    ∀ {r p d nb nc : ℕ} {F : Fin r → ℕ} {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
      {wTouch : Fin nb → Fin r → Prop} {cTouch : Fin nc → Fin r → Prop}
      {adj : Fin nb → Fin nc → Prop}
      {fa fb : Fin p → Fin r} {ew : Fin p → Fin nb} {ec : Fin p → Fin nc},
      HasSubState r p d nb nc F bw bc wTouch cTouch adj fa fb ew ec →
      ∀ (k₀ : Fin p),
      ∃ (adj' : Fin (nb + n) → Fin (nc + n) → Prop) (ew' : Fin p → Fin (nb + n)),
        (∀ i : Fin nb, ∀ j : Fin nc, adj i j → ¬ (i = ew k₀ ∧ j = ec k₀) →
          adj' (Fin.castLE (Nat.le_add_right nb n) i) (Fin.castLE (Nat.le_add_right nc n) j)) ∧
        (n = 0 → adj (ew k₀) (ec k₀) →
          adj' (Fin.castLE (Nat.le_add_right nb n) (ew k₀))
               (Fin.castLE (Nat.le_add_right nc n) (ec k₀))) ∧
        (∀ m (hm : m < n), adj' ⟨nb + m, by omega⟩ ⟨nc + m, by omega⟩) ∧
        (∀ m (hm : m + 1 < n), adj' ⟨nb + m, by omega⟩ ⟨nc + m + 1, by omega⟩) ∧
        (∀ hn : 0 < n,
          adj' (Fin.castLE (Nat.le_add_right nb n) (ew k₀)) ⟨nc, by omega⟩ ∧
          adj' ⟨nb + n - 1, by omega⟩ (Fin.castLE (Nat.le_add_right nc n) (ec k₀))) ∧
        (n = 0 → ew' k₀ = Fin.castLE (Nat.le_add_right nb n) (ew k₀)) ∧
        (∀ hn : 0 < n, ew' k₀ = ⟨nb + n - 1, by omega⟩) ∧
        (∀ k, k ≠ k₀ → ew' k = Fin.castLE (Nat.le_add_right nb n) (ew k)) ∧
        HasSubState r p (d + 2 * n) (nb + n) (nc + n)
          (Function.update (Function.update F (fa k₀) (F (fa k₀) + n)) (fb k₀) (F (fb k₀) + n))
          (fun i => if h : i.val < nb then bw ⟨i.val, h⟩ else 2)
          (fun j => if h : j.val < nc then bc ⟨j.val, h⟩ else 2)
          (fun i t => if h : i.val < nb then wTouch ⟨i.val, h⟩ t else (t = fa k₀ ∨ t = fb k₀))
          (fun j t => if h : j.val < nc then cTouch ⟨j.val, h⟩ t else (t = fa k₀ ∨ t = fb k₀))
          adj' fa fb ew' (fun k => Fin.castLE (Nat.le_add_right nc n) (ec k)) := by
  induction n with
  | zero =>
    intro r p d nb nc F bw bc wTouch cTouch adj fa fb ew ec h k₀
    refine ⟨adj, ew, fun i j hij _ => hij, fun _ h0 => h0,
      fun _ hm => absurd hm (Nat.not_lt_zero _),
      fun _ hm => absurd hm (Nat.not_lt_zero _),
      fun h0 => absurd h0 (Nat.lt_irrefl 0),
      fun _ => rfl, fun h0 => absurd h0 (Nat.lt_irrefl 0), fun _ _ => rfl, ?_⟩
    have hbw : (fun i : Fin nb => if h : i.val < nb then bw ⟨i.val, h⟩ else 2) = bw := by
      funext i; simp [i.isLt]
    have hbc : (fun j : Fin nc => if h : j.val < nc then bc ⟨j.val, h⟩ else 2) = bc := by
      funext j; simp [j.isLt]
    have hwt : (fun (i : Fin nb) t => if h : i.val < nb then wTouch ⟨i.val, h⟩ t else (t = fa k₀ ∨ t = fb k₀)) = wTouch := by
      funext i t; simp [i.isLt]
    have hct : (fun (j : Fin nc) t => if h : j.val < nc then cTouch ⟨j.val, h⟩ t else (t = fa k₀ ∨ t = fb k₀)) = cTouch := by
      funext j t; simp [j.isLt]
    simpa [Function.update_eq_self, hbw, hbc, hwt, hct] using h
  | succ n ih =>
    intro r p d nb nc F bw bc wTouch cTouch adj fa fb ew ec h k₀
    rcases ih h k₀ with ⟨adj₁, ew₁, hadj_old, hadj_0, hadj_diag, hadj_next, hadj_ends,
      hew1_0, hew1_pos, hew_ne, hst₁⟩
    have hstep := subState_step hst₁ k₀
    rcases hst₁ with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hE_prop⟩
    have hfab0 : fa k₀ ≠ fb k₀ := (hE_prop k₀).1
    have hF_eq :
        Function.update
          (Function.update
            (Function.update (Function.update F (fa k₀) (F (fa k₀) + n)) (fb k₀) (F (fb k₀) + n))
            (fa k₀)
            (Function.update (Function.update F (fa k₀) (F (fa k₀) + n)) (fb k₀) (F (fb k₀) + n) (fa k₀) + 1))
          (fb k₀)
          (Function.update (Function.update F (fa k₀) (F (fa k₀) + n)) (fb k₀) (F (fb k₀) + n) (fb k₀) + 1) =
        Function.update (Function.update F (fa k₀) (F (fa k₀) + (n + 1))) (fb k₀) (F (fb k₀) + (n + 1)) := by
      funext t
      by_cases htb : t = fb k₀
      · subst htb; simp [Function.update_self, add_assoc]
      · by_cases hta : t = fa k₀
        · subst hta; simp [Function.update_of_ne hfab0, Function.update_self, add_assoc]
        · simp [Function.update_of_ne htb, Function.update_of_ne hta]
    have hbw_eq : Fin.snoc (fun i : Fin (nb + n) => if h : i.val < nb then bw ⟨i.val, h⟩ else 2) 2 =
        (fun i : Fin (nb + (n + 1)) => if h : i.val < nb then bw ⟨i.val, h⟩ else 2) := by
      funext i
      induction i using Fin.lastCases with
      | last => simp [show ¬ (nb + n < nb) by omega]
      | cast i0 => simp [Fin.snoc_castSucc]
    have hbc_eq : Fin.snoc (fun j : Fin (nc + n) => if h : j.val < nc then bc ⟨j.val, h⟩ else 2) 2 =
        (fun j : Fin (nc + (n + 1)) => if h : j.val < nc then bc ⟨j.val, h⟩ else 2) := by
      funext j
      induction j using Fin.lastCases with
      | last => simp [show ¬ (nc + n < nc) by omega]
      | cast j0 => simp [Fin.snoc_castSucc]
    have hwt_eq : Fin.snoc (fun (i : Fin (nb + n)) t => if h : i.val < nb then wTouch ⟨i.val, h⟩ t else (t = fa k₀ ∨ t = fb k₀))
        (fun t => t = fa k₀ ∨ t = fb k₀) =
        (fun (i : Fin (nb + (n + 1))) t => if h : i.val < nb then wTouch ⟨i.val, h⟩ t else (t = fa k₀ ∨ t = fb k₀)) := by
      funext i t
      induction i using Fin.lastCases with
      | last => simp [show ¬ (nb + n < nb) by omega]
      | cast i0 => simp [Fin.snoc_castSucc]
    have hct_eq : Fin.snoc (fun (j : Fin (nc + n)) t => if h : j.val < nc then cTouch ⟨j.val, h⟩ t else (t = fa k₀ ∨ t = fb k₀))
        (fun t => t = fa k₀ ∨ t = fb k₀) =
        (fun (j : Fin (nc + (n + 1))) t => if h : j.val < nc then cTouch ⟨j.val, h⟩ t else (t = fa k₀ ∨ t = fb k₀)) := by
      funext j t
      induction j using Fin.lastCases with
      | last => simp [show ¬ (nc + n < nc) by omega]
      | cast j0 => simp [Fin.snoc_castSucc]
    have hec_eq : (fun k => Fin.castSucc (Fin.castLE (Nat.le_add_right nc n) (ec k))) =
        (fun k => Fin.castLE (Nat.le_add_right nc (n + 1)) (ec k)) := by
      funext k; exact Fin.ext rfl
    let adj₂ : Fin (nb + n + 1) → Fin (nc + n + 1) → Prop := fun i j =>
      i.lastCases
        (j.lastCases True (fun j0 => j0 = Fin.castLE (Nat.le_add_right nc n) (ec k₀)))
        (fun i0 => j.lastCases (i0 = ew₁ k₀)
          (fun j0 => adj₁ i0 j0 ∧ ¬ (i0 = ew₁ k₀ ∧ j0 = Fin.castLE (Nat.le_add_right nc n) (ec k₀))))
    let ew₂ : Fin p → Fin (nb + n + 1) :=
      Function.update (fun k => Fin.castSucc (ew₁ k)) k₀ (Fin.last (nb + n))
    rw [hF_eq, hbw_eq, hbc_eq, hwt_eq, hct_eq, hec_eq] at hstep
    have hd_eq : d + 2 * n + 2 = d + 2 * (n + 1) := by omega
    refine ⟨adj₂, ew₂, ?_, fun h0 => absurd h0 (Nat.succ_ne_zero n), ?_, ?_, ?_,
      fun h0 => absurd h0 (Nat.succ_ne_zero n),
      fun _ => by simp only [ew₂, Function.update_self]; exact Fin.ext (by simp),
      fun k hk => by simp only [ew₂, Function.update_of_ne hk, hew_ne k hk]; exact Fin.ext rfl,
      hd_eq ▸ hstep⟩
    · intro i j hij hnot
      have hcast_i : (Fin.castLE (Nat.le_add_right nb (n + 1)) i : Fin (nb + n + 1)) =
          Fin.castSucc (Fin.castLE (Nat.le_add_right nb n) i) := Fin.ext rfl
      have hcast_j : (Fin.castLE (Nat.le_add_right nc (n + 1)) j : Fin (nc + n + 1)) =
          Fin.castSucc (Fin.castLE (Nat.le_add_right nc n) j) := Fin.ext rfl
      change adj₂ _ _
      rw [hcast_i, hcast_j]
      simp only [adj₂, Fin.lastCases_castSucc]
      refine ⟨hadj_old i j hij hnot, ?_⟩
      rintro ⟨hi_eq, hj_eq⟩
      apply hnot
      refine ⟨?_, Fin.castLE_injective _ hj_eq⟩
      by_cases hn0 : n = 0
      · rw [hew1_0 hn0] at hi_eq; exact Fin.castLE_injective _ hi_eq
      · have hpos : 0 < n := Nat.pos_of_ne_zero hn0
        rw [hew1_pos hpos] at hi_eq
        have hval := congrArg Fin.val hi_eq; dsimp at hval; have := i.isLt; omega
    · intro m hm
      by_cases hmn : m = n
      · subst hmn
        have hi : (⟨nb + m, by omega⟩ : Fin (nb + m + 1)) = Fin.last (nb + m) := Fin.ext rfl
        have hj : (⟨nc + m, by omega⟩ : Fin (nc + m + 1)) = Fin.last (nc + m) := Fin.ext rfl
        change adj₂ _ _
        rw [hi, hj]; simp only [adj₂, Fin.lastCases_last]
      · have hm_lt : m < n := by omega
        have hi : (⟨nb + m, by omega⟩ : Fin (nb + n + 1)) = Fin.castSucc ⟨nb + m, by omega⟩ := Fin.ext rfl
        have hj : (⟨nc + m, by omega⟩ : Fin (nc + n + 1)) = Fin.castSucc ⟨nc + m, by omega⟩ := Fin.ext rfl
        change adj₂ _ _
        rw [hi, hj]; simp only [adj₂, Fin.lastCases_castSucc]
        refine ⟨hadj_diag m hm_lt, ?_⟩
        rintro ⟨_, hj_eq⟩
        have hval := congrArg Fin.val hj_eq; dsimp at hval; have := (ec k₀).isLt; omega
    · intro m hm
      by_cases hmn : m + 1 = n
      · have hm_lt : m < n := by omega
        have hi : (⟨nb + m, by omega⟩ : Fin (nb + n + 1)) = Fin.castSucc ⟨nb + m, by omega⟩ := Fin.ext rfl
        have hj : (⟨nc + m + 1, by omega⟩ : Fin (nc + n + 1)) = Fin.last (nc + n) := Fin.ext (by dsimp; omega)
        change adj₂ _ _
        rw [hi, hj]; simp only [adj₂, Fin.lastCases_castSucc, Fin.lastCases_last]
        rw [hew1_pos (by omega)]; exact Fin.ext (by dsimp; omega)
      · have hm_lt : m + 1 < n := by omega
        have hi : (⟨nb + m, by omega⟩ : Fin (nb + n + 1)) = Fin.castSucc ⟨nb + m, by omega⟩ := Fin.ext rfl
        have hj : (⟨nc + m + 1, by omega⟩ : Fin (nc + n + 1)) = Fin.castSucc ⟨nc + m + 1, by omega⟩ := Fin.ext rfl
        change adj₂ _ _
        rw [hi, hj]; simp only [adj₂, Fin.lastCases_castSucc]
        refine ⟨hadj_next m hm_lt, ?_⟩
        rintro ⟨_, hj_eq⟩
        have hval := congrArg Fin.val hj_eq; dsimp at hval; have := (ec k₀).isLt; omega
    · intro _
      refine ⟨?_, ?_⟩
      · by_cases hn0 : n = 0
        · subst hn0
          have hi : (Fin.castLE (Nat.le_add_right nb 1) (ew k₀) : Fin (nb + 0 + 1)) =
              Fin.castSucc (Fin.castLE (Nat.le_add_right nb 0) (ew k₀)) := Fin.ext rfl
          have hj : (⟨nc, by omega⟩ : Fin (nc + 0 + 1)) = Fin.last (nc + 0) := Fin.ext rfl
          change adj₂ _ _
          rw [hi, hj]; simp only [adj₂, Fin.lastCases_castSucc, Fin.lastCases_last]
          exact (hew1_0 rfl).symm
        · have hpos : 0 < n := Nat.pos_of_ne_zero hn0
          have hi : (Fin.castLE (Nat.le_add_right nb (n + 1)) (ew k₀) : Fin (nb + n + 1)) =
              Fin.castSucc (Fin.castLE (Nat.le_add_right nb n) (ew k₀)) := Fin.ext rfl
          have hj : (⟨nc, by omega⟩ : Fin (nc + n + 1)) = Fin.castSucc ⟨nc, by omega⟩ := Fin.ext rfl
          change adj₂ _ _
          rw [hi, hj]; simp only [adj₂, Fin.lastCases_castSucc]
          refine ⟨(hadj_ends hpos).1, ?_⟩
          rintro ⟨_, hj_eq⟩
          have hval := congrArg Fin.val hj_eq; dsimp at hval; have := (ec k₀).isLt; omega
      · have hi : (⟨nb + (n + 1) - 1, by omega⟩ : Fin (nb + n + 1)) = Fin.last (nb + n) := Fin.ext rfl
        have hj : (Fin.castLE (Nat.le_add_right nc (n + 1)) (ec k₀) : Fin (nc + n + 1)) =
            Fin.castSucc (Fin.castLE (Nat.le_add_right nc n) (ec k₀)) := Fin.ext rfl
        change adj₂ _ _
        rw [hi, hj]; simp only [adj₂, Fin.lastCases_last, Fin.lastCases_castSucc]



private lemma thetaWB_facesState_raw {l₁ l₂ l₃ M : ℕ} (hl₁ : 1 ≤ l₁) (hl₂ : 1 ≤ l₂) (hl₃ : 1 ≤ l₃)
    (hM_eq : M = 1 + (l₁ - 1) + (l₂ - 1) + (l₃ - 1)) :
    ∃ adj : Fin M → Fin M → Prop,
      (∀ i : Fin M, 1 ≤ i.val → adj i i) ∧
      ((l₁ = 1 ∨ l₂ = 1 ∨ l₃ = 1) → adj ⟨0, by omega⟩ ⟨0, by omega⟩) ∧
      (∀ _ : 2 ≤ l₁, adj ⟨0, by omega⟩ ⟨1, by omega⟩ ∧ adj ⟨l₁ - 1, by omega⟩ ⟨0, by omega⟩) ∧
      (∀ _ : 2 ≤ l₂, adj ⟨0, by omega⟩ ⟨l₁, by omega⟩ ∧ adj ⟨l₁ + l₂ - 2, by omega⟩ ⟨0, by omega⟩) ∧
      (∀ _ : 2 ≤ l₃, adj ⟨0, by omega⟩ ⟨l₁ + l₂ - 1, by omega⟩ ∧ adj ⟨M - 1, by omega⟩ ⟨0, by omega⟩) ∧
      (∀ m (hm : m + 1 < l₁ - 1), adj ⟨1 + m, by omega⟩ ⟨1 + m + 1, by omega⟩) ∧
      (∀ m (hm : m + 1 < l₂ - 1), adj ⟨l₁ + m, by omega⟩ ⟨l₁ + m + 1, by omega⟩) ∧
      (∀ m (hm : m + 1 < l₃ - 1), adj ⟨l₁ + l₂ - 1 + m, by omega⟩ ⟨l₁ + l₂ - 1 + m + 1, by omega⟩) ∧
      HasFacesState 3 (2 * M + 1) 0 M M
        ![l₁ + l₃ - 1, l₁ + l₂ - 1, l₂ + l₃ - 1]
        (fun i => if i.val = 0 then 3 else 2) (fun j => if j.val = 0 then 3 else 2)
        (fun i t => i.val = 0 ∨
          (i.val < l₁ ∧ (t.val = 0 ∨ t.val = 1)) ∨
          (l₁ ≤ i.val ∧ i.val < l₁ + l₂ - 1 ∧ (t.val = 1 ∨ t.val = 2)) ∨
          (l₁ + l₂ - 1 ≤ i.val ∧ (t.val = 2 ∨ t.val = 0)))
        (fun j t => j.val = 0 ∨
          (j.val < l₁ ∧ (t.val = 0 ∨ t.val = 1)) ∨
          (l₁ ≤ j.val ∧ j.val < l₁ + l₂ - 1 ∧ (t.val = 1 ∨ t.val = 2)) ∨
          (l₁ + l₂ - 1 ≤ j.val ∧ (t.val = 2 ∨ t.val = 0)))
        adj 0 0 := by
  subst hM_eq
  rcases subState_iter (l₁ - 1) subState_ThetaWB111 (0 : Fin 3) with
    ⟨adj1, ew1, _, _, hadj1_diag, hadj1_next, hadj1_ends, hew1_0, _, hew1_ne, hst1⟩
  rcases subState_iter (l₂ - 1) hst1 (1 : Fin 3) with
    ⟨adj2, ew2, hadj2_old, _, hadj2_diag, hadj2_next, hadj2_ends, hew2_0, _, hew2_ne, hst2⟩
  rcases subState_iter (l₃ - 1) hst2 (2 : Fin 3) with
    ⟨adj3, ew3, hadj3_old, _, hadj3_diag, hadj3_next, hadj3_ends, hew3_0, _, hew3_ne, hst3⟩
  have hew1_1 : ew1 1 = Fin.castLE (Nat.le_add_right 1 (l₁ - 1)) 0 := hew1_ne 1 (by decide)
  have hew1_2 : ew1 2 = Fin.castLE (Nat.le_add_right 1 (l₁ - 1)) 0 := hew1_ne 2 (by decide)
  have hew2_2 : ew2 2 = Fin.castLE (Nat.le_add_right _ (l₂ - 1)) (ew1 2) := hew2_ne 2 (by decide)
  have hbw : (fun i : Fin (1 + (l₁ - 1) + (l₂ - 1) + (l₃ - 1)) =>
      if h3 : i.val < 1 + (l₁ - 1) + (l₂ - 1) then
        if h2 : i.val < 1 + (l₁ - 1) then
          if h1 : i.val < 1 then (![3] : Fin 1 → ℕ) ⟨i.val, h1⟩ else 2
        else 2
      else 2) = fun i => if i.val = 0 then 3 else 2 := by
    funext i; by_cases hi : i.val = 0
    · simp [hi]
    · simp only [hi, ↓reduceIte]; split_ifs <;> first | rfl | omega
  have h1_to_3 : ∀ (i j : Fin (1 + (l₁ - 1))), adj1 i j → ¬ (i.val = 0 ∧ j.val = 0) →
      adj3 (Fin.castLE (Nat.le_add_right _ (l₃ - 1)) (Fin.castLE (Nat.le_add_right _ (l₂ - 1)) i))
           (Fin.castLE (Nat.le_add_right _ (l₃ - 1)) (Fin.castLE (Nat.le_add_right _ (l₂ - 1)) j)) := by
    intro i j hij hnot
    have h2 : adj2 (Fin.castLE (Nat.le_add_right _ (l₂ - 1)) i)
                   (Fin.castLE (Nat.le_add_right _ (l₂ - 1)) j) :=
      hadj2_old i j hij (fun ⟨hi, hj⟩ => hnot ⟨by rw [hi, hew1_1]; rfl, by rw [hj]; rfl⟩)
    exact hadj3_old _ _ h2 (fun ⟨hi, hj⟩ =>
      hnot ⟨by have h := congrArg Fin.val hi; simpa [hew2_2, hew1_2] using h,
            by have h := congrArg Fin.val hj; simpa using h⟩)
  have h2_to_3 : ∀ (i j : Fin (1 + (l₁ - 1) + (l₂ - 1))), adj2 i j → ¬ (i.val = 0 ∧ j.val = 0) →
      adj3 (Fin.castLE (Nat.le_add_right _ (l₃ - 1)) i)
           (Fin.castLE (Nat.le_add_right _ (l₃ - 1)) j) := by
    intro i j hij hnot
    exact hadj3_old i j hij (fun ⟨hi, hj⟩ =>
      hnot ⟨by rw [hi, hew2_2, hew1_2]; rfl, by rw [hj]; rfl⟩)
  let adj_full : Fin (1 + (l₁ - 1) + (l₂ - 1) + (l₃ - 1)) →
      Fin (1 + (l₁ - 1) + (l₂ - 1) + (l₃ - 1)) → Prop :=
    fun i j => adj3 i j ∨ ((l₁ = 1 ∨ l₂ = 1 ∨ l₃ = 1) ∧ i.val = 0 ∧ j.val = 0)
  have hfs_full : HasFacesState 3 (3 + 2 * (l₁ - 1) + 2 * (l₂ - 1) + 2 * (l₃ - 1)) 0
      (1 + (l₁ - 1) + (l₂ - 1) + (l₃ - 1)) (1 + (l₁ - 1) + (l₂ - 1) + (l₃ - 1))
      ![l₁ + l₃ - 1, l₁ + l₂ - 1, l₂ + l₃ - 1]
      (fun i => if i.val = 0 then 3 else 2) (fun j => if j.val = 0 then 3 else 2)
      (fun i t => i.val = 0 ∨
        (i.val < l₁ ∧ (t.val = 0 ∨ t.val = 1)) ∨
        (l₁ ≤ i.val ∧ i.val < l₁ + l₂ - 1 ∧ (t.val = 1 ∨ t.val = 2)) ∨
        (l₁ + l₂ - 1 ≤ i.val ∧ (t.val = 2 ∨ t.val = 0)))
      (fun j t => j.val = 0 ∨
        (j.val < l₁ ∧ (t.val = 0 ∨ t.val = 1)) ∨
        (l₁ ≤ j.val ∧ j.val < l₁ + l₂ - 1 ∧ (t.val = 1 ∨ t.val = 2)) ∨
        (l₁ + l₂ - 1 ≤ j.val ∧ (t.val = 2 ∨ t.val = 0)))
      adj_full 0 0 := by
    rcases hst3 with ⟨x, y, z, G, W, C, E, hxyz, htr, hfx, hG, hGd, hW, hWd, hC, hCd, hfy, hfz,
      hwt, hct, hadj, _, hE_prop⟩
    rw [hbw] at hW hC hfy hfz
    have htouch_imp : ∀ (i : Fin (1 + (l₁ - 1) + (l₂ - 1) + (l₃ - 1))) (t : Fin 3),
        (i.val = 0 ∨ (i.val < l₁ ∧ (t.val = 0 ∨ t.val = 1)) ∨
          (l₁ ≤ i.val ∧ i.val < l₁ + l₂ - 1 ∧ (t.val = 1 ∨ t.val = 2)) ∨
          (l₁ + l₂ - 1 ≤ i.val ∧ (t.val = 2 ∨ t.val = 0))) →
        (if h3 : i.val < 1 + (l₁ - 1) + (l₂ - 1) then
          if h2 : i.val < 1 + (l₁ - 1) then
            if h1 : i.val < 1 then True else (t = 0 ∨ t = 1)
          else (t = 1 ∨ t = 2)
        else (t = 2 ∨ t = 0)) := by
      intro i t ht
      by_cases h3 : i.val < 1 + (l₁ - 1) + (l₂ - 1)
      · rw [dif_pos h3]
        by_cases h2 : i.val < 1 + (l₁ - 1)
        · rw [dif_pos h2]
          by_cases h1 : i.val < 1
          · rw [dif_pos h1]; trivial
          · rw [dif_neg h1]
            rcases ht with h0 | ⟨_, h01⟩ | ⟨hge, _, _⟩ | ⟨hge, _⟩
            · omega
            · fin_cases t <;> simp at h01 ⊢
            · omega
            · omega
        · rw [dif_neg h2]
          rcases ht with h0 | ⟨hlt, _⟩ | ⟨_, _, h12⟩ | ⟨hge, _⟩
          · omega
          · omega
          · fin_cases t <;> simp at h12 ⊢
          · omega
      · rw [dif_neg h3]
        rcases ht with h0 | ⟨hlt, _⟩ | ⟨_, hlt, _⟩ | ⟨_, h20⟩
        · omega
        · omega
        · omega
        · fin_cases t <;> simp at h20 ⊢
    refine ⟨x, y, z, G, W, C, hxyz, htr,
      by rw [hfx, Multiset.replicate_zero, add_zero]; congr 2; funext t; fin_cases t <;> simp <;> omega,
      fun t => by rw [hG t]; fin_cases t <;> simp <;> omega,
      hGd, hW, hWd, hC, hCd,
      by simpa using hfy, by simpa using hfz,
      fun i t ht => hwt i t (htouch_imp i t ht),
      fun j t ht => hct j t (htouch_imp j t ht), ?_⟩
    intro i j hij
    rcases hij with h3 | ⟨hor, hi0, hj0⟩
    · exact hadj i j h3
    · have h0lt : 0 < 1 + (l₁ - 1) + (l₂ - 1) + (l₃ - 1) := by clear * -; omega
      have hi_eq : i = ⟨0, h0lt⟩ := Fin.ext hi0
      have hj_eq : j = ⟨0, h0lt⟩ := Fin.ext hj0
      subst hi_eq hj_eq
      rcases hor with hl1_1 | hl2_1 | hl3_1
      · have h0 : ew3 0 = ⟨0, h0lt⟩ := by
          rw [hew3_ne 0 (by decide), hew2_ne 0 (by decide), hew1_0 (by omega)]; rfl
        have hE0 := hE_prop 0
        rw [h0] at hE0
        exact ⟨E 0, hE0.2.2.2.1, hE0.2.2.2.2⟩
      · have h0 : ew3 1 = ⟨0, h0lt⟩ := by
          rw [hew3_ne 1 (by decide), hew2_0 (by omega), hew1_1]; rfl
        have hE1 := hE_prop 1
        rw [h0] at hE1
        exact ⟨E 1, hE1.2.2.2.1, hE1.2.2.2.2⟩
      · have h0 : ew3 2 = ⟨0, h0lt⟩ := by
          rw [hew3_0 (by omega), hew2_2, hew1_2]; rfl
        have hE2 := hE_prop 2
        rw [h0] at hE2
        exact ⟨E 2, hE2.2.2.2.1, hE2.2.2.2.2⟩
  have hd_eq : 3 + 2 * (l₁ - 1) + 2 * (l₂ - 1) + 2 * (l₃ - 1) =
      2 * (1 + (l₁ - 1) + (l₂ - 1) + (l₃ - 1)) + 1 := by omega
  have hfs_cast := facesState_cast hd_eq hfs_full
  refine ⟨adj_full, ?_, fun hor => Or.inr ⟨hor, rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, hfs_cast⟩
  · -- Diagonal `(i, i)` for `1 ≤ i.val`
    intro i hi1
    by_cases h1 : i.val < 1 + (l₁ - 1)
    · left
      have hdiag := hadj1_diag (i.val - 1) (by omega)
      have hconv := h1_to_3 ⟨1 + (i.val - 1), by omega⟩ ⟨1 + (i.val - 1), by omega⟩ hdiag (by dsimp; omega)
      have heq : Fin.castLE (Nat.le_add_right _ (l₃ - 1))
          (Fin.castLE (Nat.le_add_right _ (l₂ - 1)) ⟨1 + (i.val - 1), by omega⟩) = i :=
        Fin.ext (by dsimp; omega)
      rwa [heq] at hconv
    · by_cases h2 : i.val < 1 + (l₁ - 1) + (l₂ - 1)
      · left
        have hdiag := hadj2_diag (i.val - (1 + (l₁ - 1))) (by omega)
        have hconv := h2_to_3 ⟨1 + (l₁ - 1) + (i.val - (1 + (l₁ - 1))), by omega⟩
          ⟨1 + (l₁ - 1) + (i.val - (1 + (l₁ - 1))), by omega⟩ hdiag (by dsimp; omega)
        have heq : Fin.castLE (Nat.le_add_right _ (l₃ - 1))
            ⟨1 + (l₁ - 1) + (i.val - (1 + (l₁ - 1))), by omega⟩ = i :=
          Fin.ext (by dsimp; omega)
        rwa [heq] at hconv
      · left
        have hdiag := hadj3_diag (i.val - (1 + (l₁ - 1) + (l₂ - 1))) (by omega)
        have heq : (⟨1 + (l₁ - 1) + (l₂ - 1) + (i.val - (1 + (l₁ - 1) + (l₂ - 1))), by omega⟩ :
            Fin (1 + (l₁ - 1) + (l₂ - 1) + (l₃ - 1))) = i := Fin.ext (by dsimp; omega)
        rwa [heq] at hdiag
  · -- Path 0 endpoints (`2 ≤ l₁`)
    intro hl1_2
    rcases hadj1_ends (by omega) with ⟨hstart, hend⟩
    refine ⟨Or.inl ?_, Or.inl ?_⟩
    · have h := h1_to_3 _ _ hstart (by dsimp; omega)
      convert h using 1 <;> exact Fin.ext (by simp)
    · have h := h1_to_3 _ _ hend (by dsimp; omega)
      convert h using 1
      · exact Fin.ext (by dsimp; omega)
      · exact Fin.ext (by simp)
  · -- Path 1 endpoints (`2 ≤ l₂`)
    intro hl2_2
    rcases hadj2_ends (by omega) with ⟨hstart, hend⟩
    refine ⟨Or.inl ?_, Or.inl ?_⟩
    · have h := h2_to_3 _ _ hstart (by dsimp; omega)
      convert h using 1
      · exact Fin.ext (by simp [hew1_1])
      · exact Fin.ext (by dsimp; omega)
    · have h := h2_to_3 _ _ hend (by dsimp; omega)
      convert h using 1
      · exact Fin.ext (by dsimp; omega)
      · exact Fin.ext (by simp)
  · -- Path 2 endpoints (`2 ≤ l₃`)
    intro hl3_2
    rcases hadj3_ends (by omega) with ⟨hstart, hend⟩
    refine ⟨Or.inl ?_, Or.inl ?_⟩
    · convert hstart using 1
      · exact Fin.ext (by simp [hew2_2, hew1_2])
      · exact Fin.ext (by dsimp; omega)
    · convert hend using 1
      exact Fin.ext (by simp)
  · -- Path 0 next edges
    intro m hm; left
    have h := h1_to_3 _ _ (hadj1_next m hm) (by dsimp; omega)
    convert h using 1 <;> exact Fin.ext rfl
  · -- Path 1 next edges
    intro m hm; left
    have h := h2_to_3 _ _ (hadj2_next m hm) (by dsimp; omega)
    convert h using 1 <;> exact Fin.ext (by dsimp; omega)
  · -- Path 2 next edges
    intro m hm; left
    have h := hadj3_next m hm
    convert h using 1 <;> exact Fin.ext (by dsimp; omega)



private lemma thetaWB_facesState {l₁ l₂ l₃ : ℕ} (hl₁ : 1 ≤ l₁) (hl₂ : 1 ≤ l₂) (hl₃ : 1 ≤ l₃) :
    let M := l₁ + l₂ + l₃ - 2
    ∃ adj : Fin M → Fin M → Prop,
      (∀ i : Fin M, 1 ≤ i.val → adj i i) ∧
      ((l₁ = 1 ∨ l₂ = 1 ∨ l₃ = 1) → adj ⟨0, by omega⟩ ⟨0, by omega⟩) ∧
      (∀ _ : 2 ≤ l₁, adj ⟨0, by omega⟩ ⟨1, by omega⟩ ∧ adj ⟨l₁ - 1, by omega⟩ ⟨0, by omega⟩) ∧
      (∀ _ : 2 ≤ l₂, adj ⟨0, by omega⟩ ⟨l₁, by omega⟩ ∧ adj ⟨l₁ + l₂ - 2, by omega⟩ ⟨0, by omega⟩) ∧
      (∀ _ : 2 ≤ l₃, adj ⟨0, by omega⟩ ⟨l₁ + l₂ - 1, by omega⟩ ∧ adj ⟨M - 1, by omega⟩ ⟨0, by omega⟩) ∧
      (∀ m (hm : m + 1 < l₁ - 1), adj ⟨1 + m, by omega⟩ ⟨1 + m + 1, by omega⟩) ∧
      (∀ m (hm : m + 1 < l₂ - 1), adj ⟨l₁ + m, by omega⟩ ⟨l₁ + m + 1, by omega⟩) ∧
      (∀ m (hm : m + 1 < l₃ - 1), adj ⟨l₁ + l₂ - 1 + m, by omega⟩ ⟨l₁ + l₂ - 1 + m + 1, by omega⟩) ∧
      HasFacesState 3 (2 * M + 1) 0 M M
        ![l₁ + l₃ - 1, l₁ + l₂ - 1, l₂ + l₃ - 1]
        (fun i => if i.val = 0 then 3 else 2) (fun j => if j.val = 0 then 3 else 2)
        (fun i t => i.val = 0 ∨
          (i.val < l₁ ∧ (t.val = 0 ∨ t.val = 1)) ∨
          (l₁ ≤ i.val ∧ i.val < l₁ + l₂ - 1 ∧ (t.val = 1 ∨ t.val = 2)) ∨
          (l₁ + l₂ - 1 ≤ i.val ∧ (t.val = 2 ∨ t.val = 0)))
        (fun j t => j.val = 0 ∨
          (j.val < l₁ ∧ (t.val = 0 ∨ t.val = 1)) ∨
          (l₁ ≤ j.val ∧ j.val < l₁ + l₂ - 1 ∧ (t.val = 1 ∨ t.val = 2)) ∨
          (l₁ + l₂ - 1 ≤ j.val ∧ (t.val = 2 ∨ t.val = 0)))
        adj 0 0 :=
  thetaWB_facesState_raw hl₁ hl₂ hl₃ (by omega)



private lemma hall3_split {P1 P2 P3 S0 D0 D1 D2 : ℕ}
    (hsum : P1 + P2 + P3 + S0 = D0 + D1 + D2)
    (h1 : P1 ≤ D0 + D2) (h2 : P2 ≤ D0 + D1) (h3 : P3 ≤ D1 + D2) :
    ∃ x10 x20 x31 s0 s1 s2 : ℕ,
      x10 ≤ P1 ∧ x20 ≤ P2 ∧ x31 ≤ P3 ∧
      s0 + s1 + s2 = S0 ∧
      x10 + x20 + s0 = D0 ∧
      (P2 - x20) + x31 + s1 = D1 ∧
      (P1 - x10) + (P3 - x31) + s2 = D2 := by
  let x10 := min (min P1 D0) (D0 + D1 - P2)
  have hx10_le1 : x10 ≤ P1 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hx10_leD0 : x10 ≤ D0 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hx10_leP2 : x10 ≤ D0 + D1 - P2 := min_le_right _ _
  have hx10_ge1 : P1 ≤ D2 + x10 := by
    have : x10 = P1 ∨ x10 = D0 ∨ x10 = D0 + D1 - P2 := by
      rcases min_choice (min P1 D0) (D0 + D1 - P2) with h | h
      · rcases min_choice P1 D0 with h' | h'
        · exact Or.inl (h.trans h')
        · exact Or.inr (Or.inl (h.trans h'))
      · exact Or.inr (Or.inr h)
    clear * - this hsum h1 h2 h3; omega
  have hx10_ge2 : P1 + P3 ≤ D1 + D2 + x10 := by
    have : x10 = P1 ∨ x10 = D0 ∨ x10 = D0 + D1 - P2 := by
      rcases min_choice (min P1 D0) (D0 + D1 - P2) with h | h
      · rcases min_choice P1 D0 with h' | h'
        · exact Or.inl (h.trans h')
        · exact Or.inr (Or.inl (h.trans h'))
      · exact Or.inr (Or.inr h)
    clear * - this hsum h1 h2 h3; omega
  let x20 := min P2 (D0 - x10)
  have hx20_le2 : x20 ≤ P2 := min_le_left _ _
  have hx20_leD0 : x20 ≤ D0 - x10 := min_le_right _ _
  let x31 := P1 + P3 - D2 - x10
  have hx31_le3 : x31 ≤ P3 := by clear * - hx10_ge1; omega
  have hP2_x20 : P2 - x20 + x31 ≤ D1 := by
    have : x20 = P2 ∨ x20 = D0 - x10 := min_choice P2 (D0 - x10)
    clear * - this hsum h1 h2 h3 hx10_le1 hx10_leD0 hx10_leP2 hx10_ge1 hx10_ge2; omega
  refine ⟨x10, x20, x31,
    D0 - (x10 + x20), D1 - ((P2 - x20) + x31), D2 - ((P1 - x10) + (P3 - x31)),
    hx10_le1, hx20_le2, hx31_le3, ?_, ?_, ?_, ?_⟩
  · clear * - hsum hx10_le1 hx10_leD0 hx20_le2 hx20_leD0 hx31_le3 hP2_x20 hx10_ge1; omega
  · clear * - hx10_leD0 hx20_leD0; omega
  · clear * - hP2_x20; omega
  · clear * - hx10_le1 hx31_le3 hx10_ge1; omega



private lemma ofFn_three_add (F : Fin 3 → ℕ) (a b c : ℕ) (M : Multiset ℕ)
    (h0 : F 0 = a) (h1 : F 1 = b) (h2 : F 2 = c) :
    (List.ofFn F : Multiset ℕ) + M = a ::ₘ b ::ₘ c ::ₘ M := by
  have hL : List.ofFn F = [a, b, c] := by
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
    exact congrArg₂ List.cons h0 (congrArg₂ List.cons h1 (congrArg₂ List.cons h2 rfl))
  rw [hL, multiset_coe_cons_eq, multiset_coe_cons_eq, multiset_coe_cons_eq, Multiset.coe_nil,
    Multiset.cons_add, Multiset.cons_add, Multiset.cons_add, Multiset.zero_add]



private lemma tail_of_grow_pre {n0 n1 : ℕ} (hn : n0 ≤ n1) {f0 : Fin n0 → ℕ} {f1 : Fin n1 → ℕ}
    {M : Multiset ℕ} (hpre : ∀ i : Fin n0, f1 (Fin.castLE hn i) = f0 i)
    (hms : (List.ofFn f1 : Multiset ℕ) = (List.ofFn f0 : Multiset ℕ) + M) :
    (List.ofFn (fun i : Fin (n1 - n0) => f1 ⟨n0 + i.val, by omega⟩) : Multiset ℕ) = M := by
  have hsplit : (List.ofFn f1 : Multiset ℕ) =
      (List.ofFn (fun i : Fin n0 => f1 (Fin.castLE hn i)) : Multiset ℕ) +
      (List.ofFn (fun i : Fin (n1 - n0) => f1 ⟨n0 + i.val, by omega⟩) : Multiset ℕ) := by
    have hL : List.ofFn f1 =
        List.ofFn (fun i : Fin n0 => f1 (Fin.castLE hn i)) ++
        List.ofFn (fun i : Fin (n1 - n0) => f1 ⟨n0 + i.val, by omega⟩) := by
      apply List.ext_getElem
      · simp; omega
      · intro k hk1 hk2
        rw [List.getElem_ofFn]
        by_cases hk : k < n0
        · rw [List.getElem_append_left (by simp [hk]), List.getElem_ofFn]; rfl
        · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]
          congr 1; exact Fin.ext (by simp; omega)
    rw [hL, Multiset.coe_add]
  have hfun : (fun i : Fin n0 => f1 (Fin.castLE hn i)) = f0 := funext hpre
  rw [hfun] at hsplit
  exact add_left_cancel (hsplit.symm.trans hms)



private lemma facesState_add_digons_mat {r d s nb nc : ℕ} {F : Fin r → ℕ}
    {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
    {wTouch : Fin nb → Fin r → Prop} {cTouch : Fin nc → Fin r → Prop}
    {adj : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ}
    (h : HasFacesState r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext)
    (dg : Fin nb → Fin nc → ℕ)
    (hdg : ∀ i j, 0 < dg i j → adj i j) :
    HasFacesState r (d + ∑ i, ∑ j, dg i j) (s + ∑ i, ∑ j, dg i j) nb nc F
      (fun i => bw i + ∑ j, dg i j) (fun j => bc j + ∑ i, dg i j)
      wTouch cTouch adj b_ext c_ext := by
  suffices hgen : ∀ (n : ℕ) (dg : Fin nb → Fin nc → ℕ),
      (∑ i, ∑ j, dg i j) = n → (∀ i j, 0 < dg i j → adj i j) →
      HasFacesState r (d + n) (s + n) nb nc F
        (fun i => bw i + ∑ j, dg i j) (fun j => bc j + ∑ i, dg i j)
        wTouch cTouch adj b_ext c_ext by
    exact hgen (∑ i, ∑ j, dg i j) dg rfl hdg
  intro n
  induction n with
  | zero =>
    intro dg hsum _
    have h0 : ∀ i j, dg i j = 0 := fun i j => by
      have hi := (Finset.sum_eq_zero_iff.mp hsum) i (Finset.mem_univ i)
      exact (Finset.sum_eq_zero_iff.mp hi) j (Finset.mem_univ j)
    exact facesState_congr (by omega) rfl (by funext i; simp [h0]) (by funext j; simp [h0])
      (fun _ _ ht => ht) (fun _ _ ht => ht) (fun _ _ ha => ha) h
  | succ n ih =>
    intro dg hsum hdg'
    have hne_i : ∃ i : Fin nb, 0 < ∑ j, dg i j := by
      by_contra hall; push Not at hall
      have h0 : ∑ i, ∑ j, dg i j = 0 :=
        Finset.sum_eq_zero (fun i _ => Nat.eq_zero_of_le_zero (hall i))
      omega
    rcases hne_i with ⟨i₀, hi₀⟩
    have hne_j : ∃ j : Fin nc, 0 < dg i₀ j := by
      by_contra hall; push Not at hall
      have h0 : ∑ j, dg i₀ j = 0 :=
        Finset.sum_eq_zero (fun j _ => Nat.eq_zero_of_le_zero (hall j))
      omega
    rcases hne_j with ⟨j₀, hj₀⟩
    let dg' : Fin nb → Fin nc → ℕ := fun i j => if i = i₀ ∧ j = j₀ then dg i j - 1 else dg i j
    have hdg'_le : ∀ i j, dg' i j ≤ dg i j := fun i j => by dsimp only [dg']; split_ifs <;> omega
    have hrow : ∀ i, (∑ j, dg' i j) + (if i = i₀ then 1 else 0) = ∑ j, dg i j := fun i => by
      by_cases hi : i = i₀
      · subst hi
        have hs1 := Finset.add_sum_erase Finset.univ (fun j => dg' i j) (Finset.mem_univ j₀)
        have hs2 := Finset.add_sum_erase Finset.univ (fun j => dg i j) (Finset.mem_univ j₀)
        have her : ∑ j ∈ Finset.univ.erase j₀, dg' i j = ∑ j ∈ Finset.univ.erase j₀, dg i j :=
          Finset.sum_congr rfl (fun j hj => by simp [dg', (Finset.mem_erase.mp hj).1])
        have hv : dg' i j₀ = dg i j₀ - 1 := by simp [dg']
        simp only [↓reduceIte]; omega
      · simp only [hi, ↓reduceIte, add_zero]
        exact Finset.sum_congr rfl (fun j _ => by simp [dg', hi])
    have hcol : ∀ j, (∑ i, dg' i j) + (if j = j₀ then 1 else 0) = ∑ i, dg i j := fun j => by
      by_cases hj : j = j₀
      · subst hj
        have hs1 := Finset.add_sum_erase Finset.univ (fun i => dg' i j) (Finset.mem_univ i₀)
        have hs2 := Finset.add_sum_erase Finset.univ (fun i => dg i j) (Finset.mem_univ i₀)
        have her : ∑ i ∈ Finset.univ.erase i₀, dg' i j = ∑ i ∈ Finset.univ.erase i₀, dg i j :=
          Finset.sum_congr rfl (fun i hi => by simp [dg', (Finset.mem_erase.mp hi).1])
        have hv : dg' i₀ j = dg i₀ j - 1 := by simp [dg']
        simp only [↓reduceIte]; omega
      · simp only [hj, ↓reduceIte, add_zero]
        exact Finset.sum_congr rfl (fun i _ => by simp [dg', hj])
    have htot : ∑ i, ∑ j, dg' i j = n := by
      have h1 : (∑ i, ∑ j, dg' i j) + ∑ i : Fin nb, (if i = i₀ then 1 else 0) =
          ∑ i, ∑ j, dg i j := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun i _ => hrow i)
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h1
      omega
    have hprev := ih dg' htot (fun i j hij => hdg' i j (lt_of_lt_of_le hij (hdg'_le i j)))
    have hstep := facesState_add_digon hprev i₀ j₀ (hdg' i₀ j₀ hj₀)
    refine facesState_congr (by omega) rfl ?_ ?_ (fun _ _ ht => ht) (fun _ _ ht => ht)
      (fun _ _ ha => ha) hstep
    · funext i
      by_cases hi : i = i₀
      · subst hi; simp only [Function.update_self]; have := hrow i; simp at this; omega
      · simp only [Function.update_of_ne hi]; have := hrow i; simp [hi] at this; omega
    · funext j
      by_cases hj : j = j₀
      · subst hj; simp only [Function.update_self]; have := hcol j; simp at this; omega
      · simp only [Function.update_of_ne hj]; have := hcol j; simp [hj] at this; omega



private lemma hasMultiTree_partial_attach {y k : ℕ} (hk1 : 1 ≤ k) (hky : k + 1 < y) :
    HasMultiTree y ((k + 1) ::ₘ Multiset.replicate (y - 1 - k) 1) {y} := by
  have h1mem : 1 ∈ ((k + 1) ::ₘ Multiset.replicate (y - 1 - k) 1) + ({y} : Multiset ℕ) := by
    apply Multiset.mem_add.mpr; left
    exact Multiset.mem_cons_of_mem (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩)
  have hgcd : (((k + 1) ::ₘ Multiset.replicate (y - 1 - k) 1) + ({y} : Multiset ℕ)).gcd = 1 :=
    multiset_gcd_eq_one_of_mem_one h1mem
  refine universal_multiTree _ rfl (by simp) (by simp) ?_ ?_ ?_ (by simp) ?_
  · intro x hx
    rcases Multiset.mem_cons.mp hx with rfl | hx'
    · omega
    · rw [(Multiset.mem_replicate.mp hx').2]; omega
  · intro x hx; rw [Multiset.mem_singleton.mp hx]; omega
  · simp; omega
  · rw [hgcd]; simp; omega



private lemma facesState_partial_attach_C {r d s nb nc y k : ℕ}
    (hk1 : 1 ≤ k) (hky : k ≤ y - 1) {F : Fin r → ℕ}
    {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
    {wTouch : Fin nb → Fin r → Prop} {cTouch : Fin nc → Fin r → Prop}
    {adj : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ}
    (h : HasFacesState r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext)
    (i₀ : Fin nb) (t₀ : Fin r) (hit : wTouch i₀ t₀) :
    HasFacesState r (d + y) (s + k) nb nc
      (Function.update F t₀ (F t₀ + (y - k)))
      (Function.update bw i₀ (bw i₀ + (k + 1))) bc
      wTouch cTouch adj
      (b_ext + Multiset.replicate (y - 1 - k) 1) (c_ext + {y}) := by
  by_cases hfull : k = y - 1
  · subst hfull
    have h1 := facesState_attach_digon_C (y := y) (by omega) h i₀ t₀ hit
    have hy1 : y - (y - 1) = 1 := by omega
    have hy2 : y - 1 + 1 = y := by omega
    have hy3 : y - 1 - (y - 1) = 0 := by omega
    rw [hy1, hy2, hy3, Multiset.replicate_zero, add_zero, add_comm c_ext {y}]
    exact h1
  · have hlt : k + 1 < y := by omega
    have hmt := hasMultiTree_partial_attach hk1 hlt
    have hk2 : ((k + 1) ::ₘ Multiset.replicate (y - 1 - k) 1).card + ({y} : Multiset ℕ).card - 1 =
        y - k := by simp; omega
    have hgl := facesState_glue_multiTree_W hk2 h i₀ t₀ hit hmt
    have hs_eq : s + (y - (y - k)) = s + k := by omega
    rwa [hs_eq] at hgl



private lemma finset_subvec_sum {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℕ)
    {a : ℕ} (ha : a ≤ ∑ i ∈ S, f i) :
    ∃ g : α → ℕ, (∀ i, g i ≤ f i) ∧ (∀ i, i ∉ S → g i = 0) ∧ (∑ i ∈ S, g i) = a := by
  induction S using Finset.induction_on generalizing a with
  | empty =>
    simp at ha; subst ha
    exact ⟨fun _ => 0, fun _ => Nat.zero_le _, fun _ _ => rfl, by simp⟩
  | @insert x s hxs ih =>
    rw [Finset.sum_insert hxs] at ha
    let gx := min a (f x)
    have hrem : a - gx ≤ ∑ i ∈ s, f i := by omega
    rcases ih hrem with ⟨g', hle', hsup', hsum'⟩
    refine ⟨Function.update g' x gx, ?_, ?_, ?_⟩
    · intro i
      by_cases hi : i = x
      · subst hi; simp [gx]
      · rw [Function.update_of_ne hi]; exact hle' i
    · intro i hi
      rw [Finset.mem_insert, not_or] at hi
      rw [Function.update_of_ne hi.1]; exact hsup' i hi.2
    · rw [Finset.sum_insert hxs, Function.update_self]
      have her : ∑ i ∈ s, Function.update g' x gx i = ∑ i ∈ s, g' i :=
        Finset.sum_congr rfl (fun i hi => Function.update_of_ne (fun h => hxs (by rwa [← h])) _ _)
      rw [her, hsum']; omega



private lemma box3_pick {L0 L1 L2 U0 U1 U2 c : ℕ}
    (h0 : L0 ≤ U0) (h1 : L1 ≤ U1) (h2 : L2 ≤ U2)
    (hL : L0 + L1 + L2 ≤ c) (hU : c ≤ U0 + U1 + U2) :
    ∃ x0 x1 x2 : ℕ, L0 ≤ x0 ∧ x0 ≤ U0 ∧ L1 ≤ x1 ∧ x1 ≤ U1 ∧
      L2 ≤ x2 ∧ x2 ≤ U2 ∧ x0 + x1 + x2 = c := by
  by_cases hx0 : U0 ≤ c - L1 - L2
  · by_cases hx1 : U1 ≤ c - U0 - L2
    · exact ⟨U0, U1, c - U0 - U1, h0, le_rfl, h1, le_rfl, by omega, by omega, by omega⟩
    · exact ⟨U0, c - U0 - L2, L2, h0, le_rfl, by omega, by omega, le_rfl, h2, by omega⟩
  · exact ⟨c - L1 - L2, L1, L2, by omega, by omega, le_rfl, h1, le_rfl, h2, by omega⟩



private lemma hall3_box_exists {m0 m1 m2 S0 S1 S2 k0 k1 k2 c1 P1b P2b P3b S0b P1c P2c P3c S0c : ℕ}
    (hS0 : S0 ≤ m0) (hS1 : S1 ≤ m1) (hS2 : S2 ≤ m2)
    (hk0 : k0 ≤ S0) (hk1 : k1 ≤ S1) (hk2 : k2 ≤ S2)
    (hsum_b : P1b + P2b + P3b + S0b = k0 + k1 + k2 + c1)
    (hsum_c : P1c + P2c + P3c + S0c + c1 = (m0 - S0) + (m1 - S1) + (m2 - S2))
    (hb1 : P1b + k2 ≤ P1b + P2b + P3b + S0b)
    (hb2 : P2b + k0 ≤ P1b + P2b + P3b + S0b)
    (hb3 : P3b + k1 ≤ P1b + P2b + P3b + S0b)
    (hc1 : P1c ≤ (m0 - S0) + (m1 - S1))
    (hc2 : P2c ≤ (m1 - S1) + (m2 - S2))
    (hc3 : P3c ≤ (m2 - S2) + (m0 - S0))
    (hbc1 : P1b + P1c ≤ (m0 - (S0 - k0)) + (m1 - (S1 - k1)))
    (hbc2 : P2b + P2c ≤ (m1 - (S1 - k1)) + (m2 - (S2 - k2)))
    (hbc3 : P3b + P3c ≤ (m2 - (S2 - k2)) + (m0 - (S0 - k0))) :
    ∃ x0 x1 x2 : ℕ,
      x0 ≤ m0 - S0 ∧ x1 ≤ m1 - S1 ∧ x2 ≤ m2 - S2 ∧
      x0 + x1 + x2 = c1 ∧
      P3b ≤ (k0 + x0) + (k2 + x2) ∧
      P1b ≤ (k0 + x0) + (k1 + x1) ∧
      P2b ≤ (k1 + x1) + (k2 + x2) ∧
      P3c ≤ (m0 - S0 - x0) + (m2 - S2 - x2) ∧
      P1c ≤ (m0 - S0 - x0) + (m1 - S1 - x1) ∧
      P2c ≤ (m1 - S1 - x1) + (m2 - S2 - x2) := by
  let e0 := m0 - S0; let e1 := m1 - S1; let e2 := m2 - S2
  let L0 := e0 - (P1c + P3c + S0c)
  let L1 := e1 - (P1c + P2c + S0c)
  let L2 := e2 - (P2c + P3c + S0c)
  obtain ⟨U0, hU0_e, hU0_b, hU0_ge⟩ :
      ∃ U0, U0 ≤ e0 ∧ U0 ≤ P1b + P3b + S0b - k0 ∧ (U0 = e0 ∨ U0 = P1b + P3b + S0b - k0) :=
    ⟨min e0 (P1b + P3b + S0b - k0), Nat.min_le_left _ _, Nat.min_le_right _ _, min_choice _ _⟩
  obtain ⟨U1, hU1_e, hU1_b, hU1_ge⟩ :
      ∃ U1, U1 ≤ e1 ∧ U1 ≤ P1b + P2b + S0b - k1 ∧ (U1 = e1 ∨ U1 = P1b + P2b + S0b - k1) :=
    ⟨min e1 (P1b + P2b + S0b - k1), Nat.min_le_left _ _, Nat.min_le_right _ _, min_choice _ _⟩
  obtain ⟨U2, hU2_e, hU2_b, hU2_ge⟩ :
      ∃ U2, U2 ≤ e2 ∧ U2 ≤ P2b + P3b + S0b - k2 ∧ (U2 = e2 ∨ U2 = P2b + P3b + S0b - k2) :=
    ⟨min e2 (P2b + P3b + S0b - k2), Nat.min_le_left _ _, Nat.min_le_right _ _, min_choice _ _⟩
  have hLU0 : L0 ≤ U0 := by
    dsimp only [L0, e0] at hU0_ge ⊢
    rcases hU0_ge with rfl | rfl
    · clear * -; omega
    · clear * - hS0 hS1 hS2 hk0 hk1 hk2 hsum_b hsum_c hbc2; omega
  have hLU1 : L1 ≤ U1 := by
    dsimp only [L1, e1] at hU1_ge ⊢
    rcases hU1_ge with rfl | rfl
    · clear * -; omega
    · clear * - hS0 hS1 hS2 hk0 hk1 hk2 hsum_b hsum_c hbc3; omega
  have hLU2 : L2 ≤ U2 := by
    dsimp only [L2, e2] at hU2_ge ⊢
    rcases hU2_ge with rfl | rfl
    · clear * -; omega
    · clear * - hS0 hS1 hS2 hk0 hk1 hk2 hsum_b hsum_c hbc1; omega
  have hLsum : L0 + L1 + L2 ≤ c1 := by
    dsimp only [L0, L1, L2, e0, e1, e2]; clear * - hsum_c hc1 hc2 hc3; omega
  have hUsum : c1 ≤ U0 + U1 + U2 := by
    have h000 : c1 ≤ e0 + e1 + e2 := by
      dsimp only [e0, e1, e2]; clear * - hsum_c; omega
    have h001 : c1 ≤ e0 + e1 + (P2b + P3b + S0b - k2) := by
      dsimp only [e0, e1]; clear * - hS0 hS1 hS2 hk0 hk1 hk2 hsum_b hsum_c hc1 hbc1; omega
    have h010 : c1 ≤ e0 + (P1b + P2b + S0b - k1) + e2 := by
      dsimp only [e0, e2]; clear * - hS0 hS1 hS2 hk0 hk1 hk2 hsum_b hsum_c hc3 hbc3; omega
    have h011 : c1 ≤ e0 + (P1b + P2b + S0b - k1) + (P2b + P3b + S0b - k2) := by
      dsimp only [e0]; clear * - hS0 hS1 hS2 hk0 hk1 hk2 hsum_b hsum_c hb1 hb3; omega
    have h100 : c1 ≤ (P1b + P3b + S0b - k0) + e1 + e2 := by
      dsimp only [e1, e2]; clear * - hS0 hS1 hS2 hk0 hk1 hk2 hsum_b hsum_c hc2 hbc2; omega
    have h101 : c1 ≤ (P1b + P3b + S0b - k0) + e1 + (P2b + P3b + S0b - k2) := by
      dsimp only [e1]; clear * - hS0 hS1 hS2 hk0 hk1 hk2 hsum_b hsum_c hb1 hb2; omega
    have h110 : c1 ≤ (P1b + P3b + S0b - k0) + (P1b + P2b + S0b - k1) + e2 := by
      dsimp only [e2]; clear * - hS0 hS1 hS2 hk0 hk1 hk2 hsum_b hsum_c hb2 hb3; omega
    have h111 : c1 ≤ (P1b + P3b + S0b - k0) + (P1b + P2b + S0b - k1) + (P2b + P3b + S0b - k2) := by
      clear * - hsum_b hb1 hb2 hb3; omega
    rcases hU0_ge with rfl | rfl <;> rcases hU1_ge with rfl | rfl <;> rcases hU2_ge with rfl | rfl
    · exact h000
    · exact h001
    · exact h010
    · exact h011
    · exact h100
    · exact h101
    · exact h110
    · exact h111
  rcases box3_pick hLU0 hLU1 hLU2 hLsum hUsum with
    ⟨x0, x1, x2, hx0_l, hx0_u, hx1_l, hx1_u, hx2_l, hx2_u, hxsum⟩
  have hx0_e : x0 ≤ m0 - S0 := le_trans hx0_u hU0_e
  have hx1_e : x1 ≤ m1 - S1 := le_trans hx1_u hU1_e
  have hx2_e : x2 ≤ m2 - S2 := le_trans hx2_u hU2_e
  refine ⟨x0, x1, x2, hx0_e, hx1_e, hx2_e, hxsum, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · clear * - hx1_u hU1_b hsum_b hxsum hb3; omega
  · clear * - hx2_u hU2_b hsum_b hxsum hb1; omega
  · clear * - hx0_u hU0_b hsum_b hxsum hb2; omega
  · dsimp only [L1, e1] at hx1_l; clear * - hx1_l hsum_c hc3 hx0_e hx1_e hx2_e hxsum; omega
  · dsimp only [L2, e2] at hx2_l; clear * - hx2_l hsum_c hc1 hx0_e hx1_e hx2_e hxsum; omega
  · dsimp only [L0, e0] at hx0_l; clear * - hx0_l hsum_c hc2 hx0_e hx1_e hx2_e hxsum; omega



private lemma thetaWB_split_vec {l₁ l₂ l₃ M D0 D1 D2 : ℕ}
    (hl₁ : 1 ≤ l₁) (hl₂ : 1 ≤ l₂) (hl₃ : 1 ≤ l₃) (hM : M = l₁ + l₂ + l₃ - 2)
    (f : Fin M → ℕ)
    (htot : (∑ i : Fin M, f i) = D0 + D1 + D2)
    (h1 : (∑ i ∈ Finset.univ.filter (fun i : Fin M => l₁ + l₂ - 1 ≤ i.val), f i) ≤ D0 + D2)
    (h2 : (∑ i ∈ Finset.univ.filter (fun i : Fin M => 1 ≤ i.val ∧ i.val < l₁), f i) ≤ D0 + D1)
    (h3 : (∑ i ∈ Finset.univ.filter (fun i : Fin M => l₁ ≤ i.val ∧ i.val < l₁ + l₂ - 1), f i) ≤ D1 + D2) :
    ∃ f0 f1 f2 : Fin M → ℕ,
      (∀ i, f0 i + f1 i + f2 i = f i) ∧
      (∑ i, f0 i = D0) ∧ (∑ i, f1 i = D1) ∧ (∑ i, f2 i = D2) ∧
      (∀ i, 0 < f0 i → i.val = 0 ∨ i.val < l₁ ∨ l₁ + l₂ - 1 ≤ i.val) ∧
      (∀ i, 0 < f1 i → i.val = 0 ∨ i.val < l₁ ∨ (l₁ ≤ i.val ∧ i.val < l₁ + l₂ - 1)) ∧
      (∀ i, 0 < f2 i → i.val = 0 ∨ (l₁ ≤ i.val ∧ i.val < l₁ + l₂ - 1) ∨ l₁ + l₂ - 1 ≤ i.val) := by
  have hMpos : 0 < M := by omega
  let i0 : Fin M := ⟨0, hMpos⟩
  let S1 : Finset (Fin M) := Finset.univ.filter (fun i : Fin M => 1 ≤ i.val ∧ i.val < l₁)
  let S2 : Finset (Fin M) := Finset.univ.filter (fun i : Fin M => l₁ ≤ i.val ∧ i.val < l₁ + l₂ - 1)
  let S3 : Finset (Fin M) := Finset.univ.filter (fun i : Fin M => l₁ + l₂ - 1 ≤ i.val)
  have hpart : ∀ g : Fin M → ℕ,
      (∑ i ∈ S1, g i) + (∑ i ∈ S2, g i) + (∑ i ∈ S3, g i) + g i0 = ∑ i : Fin M, g i := fun g => by
    have hdisj12 : Disjoint S1 S2 := Finset.disjoint_filter.mpr (fun _ _ ha hb => by omega)
    have hdisj13 : Disjoint S1 S3 := Finset.disjoint_filter.mpr (fun _ _ ha hc => by omega)
    have hdisj23 : Disjoint S2 S3 := Finset.disjoint_filter.mpr (fun _ _ hb hc => by omega)
    have hdisj12_3 : Disjoint (S1 ∪ S2) S3 := Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩
    have hi0n : i0 ∉ S1 ∪ S2 ∪ S3 := by
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S1, S2, S3, i0]; omega
    have huniv : insert i0 (S1 ∪ S2 ∪ S3) = Finset.univ := by
      ext i; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true, S1, S2, S3, i0, Fin.ext_iff]; omega
    rw [← huniv, Finset.sum_insert hi0n, Finset.sum_union hdisj12_3, Finset.sum_union hdisj12]; omega
  have htot' : (∑ i ∈ S3, f i) + (∑ i ∈ S1, f i) + (∑ i ∈ S2, f i) + f i0 = D0 + D1 + D2 := by
    have := hpart f; omega
  rcases hall3_split htot' h1 h2 h3 with
    ⟨a30, a10, a21, s0, s1, s2, ha30, ha10, ha21, hss, hD0, hD1, hD2⟩
  rcases finset_subvec_sum S3 f ha30 with ⟨g30, hg30_le, _, hg30_sum⟩
  rcases finset_subvec_sum S1 f ha10 with ⟨g10, hg10_le, _, hg10_sum⟩
  rcases finset_subvec_sum S2 f ha21 with ⟨g21, hg21_le, _, hg21_sum⟩
  let f0 : Fin M → ℕ := fun i =>
    if i = i0 then s0 else if i ∈ S1 then g10 i else if i ∈ S3 then g30 i else 0
  let f1 : Fin M → ℕ := fun i =>
    if i = i0 then s1 else if i ∈ S1 then f i - g10 i else if i ∈ S2 then g21 i else 0
  let f2 : Fin M → ℕ := fun i =>
    if i = i0 then s2 else if i ∈ S2 then f i - g21 i else if i ∈ S3 then f i - g30 i else 0
  have hdisj12 : ∀ i, i ∈ S1 → i ∉ S2 := fun i h1' h2' => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S1, S2] at h1' h2'; omega
  have hdisj13 : ∀ i, i ∈ S1 → i ∉ S3 := fun i h1' h3' => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S1, S3] at h1' h3'; omega
  have hdisj23 : ∀ i, i ∈ S2 → i ∉ S3 := fun i h2' h3' => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S2, S3] at h2' h3'; omega
  have hne01 : ∀ i, i ∈ S1 → i ≠ i0 := fun i h1' h0' => by
    subst h0'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S1, i0] at h1'; omega
  have hne02 : ∀ i, i ∈ S2 → i ≠ i0 := fun i h2' h0' => by
    subst h0'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S2, i0] at h2'; omega
  have hne03 : ∀ i, i ∈ S3 → i ≠ i0 := fun i h3' h0' => by
    subst h0'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S3, i0] at h3'; omega
  refine ⟨f0, f1, f2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases h0' : i = i0
    · subst h0'; simp only [f0, f1, f2, ↓reduceIte]; exact hss
    · by_cases h1' : i ∈ S1
      · have h2' := hdisj12 i h1'; have h3' := hdisj13 i h1'
        simp only [f0, f1, f2, h0', h1', h2', h3', ↓reduceIte]; have := hg10_le i; omega
      · by_cases h2' : i ∈ S2
        · have h3' := hdisj23 i h2'
          simp only [f0, f1, f2, h0', h1', h2', h3', ↓reduceIte]; have := hg21_le i; omega
        · have h3' : i ∈ S3 := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, S1, S2, S3] at h1' h2' ⊢
            have : i.val ≠ 0 := fun hv => h0' (Fin.ext hv); omega
          simp only [f0, f1, f2, h0', h1', h2', h3', ↓reduceIte]; have := hg30_le i; omega
  · rw [← hpart f0]
    have h0_i0 : f0 i0 = s0 := by simp [f0]
    have h0_1 : ∑ i ∈ S1, f0 i = a10 := by
      rw [← hg10_sum]; exact Finset.sum_congr rfl (fun i hi => by simp [f0, hne01 i hi, hi])
    have h0_2 : ∑ i ∈ S2, f0 i = 0 := Finset.sum_eq_zero (fun i hi => by
      have h1' : i ∉ S1 := fun h => hdisj12 i h hi
      have h3' := hdisj23 i hi; simp [f0, hne02 i hi, h1', h3'])
    have h0_3 : ∑ i ∈ S3, f0 i = a30 := by
      rw [← hg30_sum]; exact Finset.sum_congr rfl (fun i hi => by
        have h1' : i ∉ S1 := fun h => hdisj13 i h hi; simp [f0, hne03 i hi, h1', hi])
    omega
  · rw [← hpart f1]
    have h1_i0 : f1 i0 = s1 := by simp [f1]
    have h1_1 : ∑ i ∈ S1, f1 i = (∑ i ∈ S1, f i) - a10 := by
      have hadd : (∑ i ∈ S1, f1 i) + ∑ i ∈ S1, g10 i = ∑ i ∈ S1, f i := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        simp only [f1, hne01 i hi, hi, ↓reduceIte]; have := hg10_le i; omega
      omega
    have h1_2 : ∑ i ∈ S2, f1 i = a21 := by
      rw [← hg21_sum]; exact Finset.sum_congr rfl (fun i hi => by
        have h1' : i ∉ S1 := fun h => hdisj12 i h hi; simp [f1, hne02 i hi, h1', hi])
    have h1_3 : ∑ i ∈ S3, f1 i = 0 := Finset.sum_eq_zero (fun i hi => by
      have h1' : i ∉ S1 := fun h => hdisj13 i h hi
      have h2' : i ∉ S2 := fun h => hdisj23 i h hi
      simp [f1, hne03 i hi, h1', h2'])
    omega
  · rw [← hpart f2]
    have h2_i0 : f2 i0 = s2 := by simp [f2]
    have h2_1 : ∑ i ∈ S1, f2 i = 0 := Finset.sum_eq_zero (fun i hi => by
      have h2' := hdisj12 i hi; have h3' := hdisj13 i hi
      simp [f2, hne01 i hi, h2', h3'])
    have h2_2 : ∑ i ∈ S2, f2 i = (∑ i ∈ S2, f i) - a21 := by
      have hadd : (∑ i ∈ S2, f2 i) + ∑ i ∈ S2, g21 i = ∑ i ∈ S2, f i := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        simp only [f2, hne02 i hi, hi, ↓reduceIte]; have := hg21_le i; omega
      omega
    have h2_3 : ∑ i ∈ S3, f2 i = (∑ i ∈ S3, f i) - a30 := by
      have hadd : (∑ i ∈ S3, f2 i) + ∑ i ∈ S3, g30 i = ∑ i ∈ S3, f i := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        have h2' : i ∉ S2 := fun h => hdisj23 i h hi
        simp only [f2, hne03 i hi, h2', hi, ↓reduceIte]; have := hg30_le i; omega
      omega
    omega
  · intro i hi
    dsimp only [f0] at hi; split_ifs at hi with h0' h1' h3'
    · left; exact congrArg Fin.val h0'
    · right; left; exact (Finset.mem_filter.mp h1').2.2
    · right; right; exact (Finset.mem_filter.mp h3').2
    · omega
  · intro i hi
    dsimp only [f1] at hi; split_ifs at hi with h0' h1' h2'
    · left; exact congrArg Fin.val h0'
    · right; left; exact (Finset.mem_filter.mp h1').2.2
    · right; right; exact (Finset.mem_filter.mp h2').2
    · omega
  · intro i hi
    dsimp only [f2] at hi; split_ifs at hi with h0' h2' h3'
    · left; exact congrArg Fin.val h0'
    · right; left; exact (Finset.mem_filter.mp h2').2
    · right; right; exact (Finset.mem_filter.mp h3').2
    · omega



private lemma fin_sum_extend_zero {M n : ℕ} (hle : M ≤ n) (f : Fin M → ℕ) :
    (∑ i : Fin n, (if hi : i.val < M then f ⟨i.val, hi⟩ else 0)) = ∑ i : Fin M, f i := by
  have hcast : ∀ g : Fin n → ℕ, ∑ i : Fin n, g i =
      ∑ i : Fin (M + (n - M)), g (Fin.cast (by omega) i) := fun g =>
    (Equiv.sum_comp (finCongr (by omega : M + (n - M) = n)) g).symm
  rw [hcast, Fin.sum_univ_add]
  have hL : ∑ i : Fin M,
      (if hi : (Fin.cast (by omega : M + (n - M) = n) (Fin.castAdd (n - M) i)).val < M then
        f ⟨(Fin.cast (by omega) (Fin.castAdd (n - M) i)).val, hi⟩ else 0) =
      ∑ i : Fin M, f i := Finset.sum_congr rfl (fun i _ => by simp [i.isLt])
  have hR : ∑ i : Fin (n - M),
      (if hi : (Fin.cast (by omega : M + (n - M) = n) (Fin.natAdd M i)).val < M then
        f ⟨(Fin.cast (by omega) (Fin.natAdd M i)).val, hi⟩ else 0) = 0 :=
    Finset.sum_eq_zero (fun i _ => by simp)
  omega



private lemma ofFn_add_extend_zero {M n : ℕ} (hle : M ≤ n) {g0 : Fin M → ℕ} {g1 : Fin n → ℕ}
    {f : Fin M → ℕ} {T : Multiset ℕ}
    (hpre : ∀ i : Fin M, g1 (Fin.castLE hle i) = g0 i)
    (hms : (List.ofFn g1 : Multiset ℕ) = (List.ofFn g0 : Multiset ℕ) + T) :
    (List.ofFn (fun i : Fin n => g1 i + if hi : i.val < M then f ⟨i.val, hi⟩ else 0) : Multiset ℕ) =
    (List.ofFn (fun i : Fin M => g0 i + f i) : Multiset ℕ) + T := by
  have ht := tail_of_grow_pre hle hpre hms
  have hsplit : (List.ofFn (fun i : Fin n => g1 i + if hi : i.val < M then f ⟨i.val, hi⟩ else 0) :
      Multiset ℕ) =
      (List.ofFn (fun i : Fin M =>
        g1 (Fin.castLE hle i) + if hi : (Fin.castLE hle i).val < M then f ⟨_, hi⟩ else 0) :
        Multiset ℕ) +
      (List.ofFn (fun i : Fin (n - M) =>
        g1 ⟨M + i.val, by omega⟩ + if hi : M + i.val < M then f ⟨_, hi⟩ else 0) : Multiset ℕ) := by
    have hlen : n = M + (n - M) := by omega
    have haux : ∀ (k : ℕ) (hk : k = M + (n - M)) (u : Fin k → ℕ),
        (List.ofFn u : Multiset ℕ) =
        (List.ofFn (fun i : Fin M => u ⟨i.val, by omega⟩) : Multiset ℕ) +
        (List.ofFn (fun i : Fin (n - M) => u ⟨M + i.val, by omega⟩) : Multiset ℕ) := by
      rintro _ rfl u; rw [List.ofFn_add, Multiset.coe_add]; rfl
    exact haux n hlen _
  rw [hsplit]
  have hL : (fun i : Fin M => g1 (Fin.castLE hle i) +
      if hi : (Fin.castLE hle i).val < M then f ⟨_, hi⟩ else 0) = fun i : Fin M => g0 i + f i := by
    funext i; rw [hpre i]; simp [i.isLt]
  have hR : (fun i : Fin (n - M) => g1 ⟨M + i.val, by omega⟩ +
      if hi : M + i.val < M then f ⟨_, hi⟩ else 0) =
      fun i : Fin (n - M) => g1 ⟨M + i.val, by omega⟩ := by
    funext i; simp
  rw [hL, hR, ht]



private lemma thetaWB_hall3_collapse {d s l₁ l₂ l₃ M F0 F1 F2 m0 m1 m2 c1 : ℕ}
    (hl₁ : 1 ≤ l₁) (hl₂ : 1 ≤ l₂) (hl₃ : 1 ≤ l₃) (hM : M = l₁ + l₂ + l₃ - 2)
    {bw bc eb ec : Fin M → ℕ} {adj : Fin M → Fin M → Prop}
    {b_ext c_ext C0 C1 C2 : Multiset ℕ}
    (h : HasFacesState 3 d s M M ![F0, F1, F2] bw bc
      (fun i t => i.val = 0 ∨
        (i.val < l₁ ∧ (t.val = 0 ∨ t.val = 1)) ∨
        (l₁ ≤ i.val ∧ i.val < l₁ + l₂ - 1 ∧ (t.val = 1 ∨ t.val = 2)) ∨
        (l₁ + l₂ - 1 ≤ i.val ∧ (t.val = 2 ∨ t.val = 0)))
      (fun j t => j.val = 0 ∨
        (j.val < l₁ ∧ (t.val = 0 ∨ t.val = 1)) ∨
        (l₁ ≤ j.val ∧ j.val < l₁ + l₂ - 1 ∧ (t.val = 1 ∨ t.val = 2)) ∨
        (l₁ + l₂ - 1 ≤ j.val ∧ (t.val = 2 ∨ t.val = 0)))
      adj b_ext c_ext)
    (hC0pos : ∀ y ∈ C0, 1 ≤ y) (hC1pos : ∀ y ∈ C1, 1 ≤ y) (hC2pos : ∀ y ∈ C2, 1 ≤ y)
    (hS0 : C0.sum ≤ m0) (hS1 : C1.sum ≤ m1) (hS2 : C2.sum ≤ m2)
    (hsum_b : (∑ i : Fin M, eb i) = C0.card + C1.card + C2.card + c1)
    (hsum_c : (∑ j : Fin M, ec j) + c1 = (m0 - C0.sum) + (m1 - C1.sum) + (m2 - C2.sum))
    (hb1 : (∑ i ∈ Finset.univ.filter (fun i : Fin M => 1 ≤ i.val ∧ i.val < l₁), eb i) + C2.card ≤
      ∑ i : Fin M, eb i)
    (hb2 : (∑ i ∈ Finset.univ.filter (fun i : Fin M => l₁ ≤ i.val ∧ i.val < l₁ + l₂ - 1), eb i) +
      C0.card ≤ ∑ i : Fin M, eb i)
    (hb3 : (∑ i ∈ Finset.univ.filter (fun i : Fin M => l₁ + l₂ - 1 ≤ i.val), eb i) + C1.card ≤
      ∑ i : Fin M, eb i)
    (hc1 : (∑ j ∈ Finset.univ.filter (fun j : Fin M => 1 ≤ j.val ∧ j.val < l₁), ec j) ≤
      (m0 - C0.sum) + (m1 - C1.sum))
    (hc2 : (∑ j ∈ Finset.univ.filter (fun j : Fin M => l₁ ≤ j.val ∧ j.val < l₁ + l₂ - 1), ec j) ≤
      (m1 - C1.sum) + (m2 - C2.sum))
    (hc3 : (∑ j ∈ Finset.univ.filter (fun j : Fin M => l₁ + l₂ - 1 ≤ j.val), ec j) ≤
      (m2 - C2.sum) + (m0 - C0.sum))
    (hbc1 : (∑ i ∈ Finset.univ.filter (fun i : Fin M => 1 ≤ i.val ∧ i.val < l₁), eb i) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin M => 1 ≤ j.val ∧ j.val < l₁), ec j) ≤
      (m0 - (C0.sum - C0.card)) + (m1 - (C1.sum - C1.card)))
    (hbc2 : (∑ i ∈ Finset.univ.filter (fun i : Fin M => l₁ ≤ i.val ∧ i.val < l₁ + l₂ - 1), eb i) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin M => l₁ ≤ j.val ∧ j.val < l₁ + l₂ - 1), ec j) ≤
      (m1 - (C1.sum - C1.card)) + (m2 - (C2.sum - C2.card)))
    (hbc3 : (∑ i ∈ Finset.univ.filter (fun i : Fin M => l₁ + l₂ - 1 ≤ i.val), eb i) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin M => l₁ + l₂ - 1 ≤ j.val), ec j) ≤
      (m2 - (C2.sum - C2.card)) + (m0 - (C0.sum - C0.card))) :
    ∃ x y z : Perm (Fin (d + m0 + m1 + m2)),
      fullCycleType x =
        (F0 + m0) ::ₘ (F1 + m1) ::ₘ (F2 + m2) ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y =
        (List.ofFn (fun i => bw i + eb i) : Multiset ℕ) +
        Multiset.replicate ((m0 - C0.card) + (m1 - C1.card) + (m2 - C2.card) - c1) 1 + b_ext ∧
      fullCycleType z =
        (List.ofFn (fun j => bc j + ec j) : Multiset ℕ) +
        (C0 + C1 + C2) + Multiset.replicate c1 1 + c_ext ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hMpos : 0 < M := by omega
  let i0 : Fin M := ⟨0, hMpos⟩
  let S1 : Finset (Fin M) := Finset.univ.filter (fun i : Fin M => 1 ≤ i.val ∧ i.val < l₁)
  let S2 : Finset (Fin M) := Finset.univ.filter (fun i : Fin M => l₁ ≤ i.val ∧ i.val < l₁ + l₂ - 1)
  let S3 : Finset (Fin M) := Finset.univ.filter (fun i : Fin M => l₁ + l₂ - 1 ≤ i.val)
  have hpart : ∀ f : Fin M → ℕ,
      (∑ i ∈ S1, f i) + (∑ i ∈ S2, f i) + (∑ i ∈ S3, f i) + f i0 = ∑ i : Fin M, f i := fun f => by
    have hdisj12 : Disjoint S1 S2 := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
    have hdisj13 : Disjoint S1 S3 := Finset.disjoint_filter.mpr (fun _ _ h1 h3 => by omega)
    have hdisj23 : Disjoint S2 S3 := Finset.disjoint_filter.mpr (fun _ _ h2 h3 => by omega)
    have hdisj12_3 : Disjoint (S1 ∪ S2) S3 := Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩
    have hi0n : i0 ∉ S1 ∪ S2 ∪ S3 := by
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S1, S2, S3, i0]; omega
    have huniv : insert i0 (S1 ∪ S2 ∪ S3) = Finset.univ := by
      ext i; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true, S1, S2, S3, i0, Fin.ext_iff]; omega
    rw [← huniv, Finset.sum_insert hi0n, Finset.sum_union hdisj12_3, Finset.sum_union hdisj12]; omega
  have hkC0 : C0.card ≤ C0.sum := by
    simpa using Multiset.card_nsmul_le_sum (s := C0) (a := 1) (fun y hy => hC0pos y hy)
  have hkC1 : C1.card ≤ C1.sum := by
    simpa using Multiset.card_nsmul_le_sum (s := C1) (a := 1) (fun y hy => hC1pos y hy)
  have hkC2 : C2.card ≤ C2.sum := by
    simpa using Multiset.card_nsmul_le_sum (s := C2) (a := 1) (fun y hy => hC2pos y hy)
  have hC0z : C0.card = 0 → C0.sum = 0 := fun h0 => by rw [Multiset.card_eq_zero.mp h0]; rfl
  have hC1z : C1.card = 0 → C1.sum = 0 := fun h0 => by rw [Multiset.card_eq_zero.mp h0]; rfl
  have hC2z : C2.card = 0 → C2.sum = 0 := fun h0 => by rw [Multiset.card_eq_zero.mp h0]; rfl
  have hpart_b := hpart eb
  have hpart_c := hpart ec
  dsimp only [S1, S2, S3] at hpart_b hpart_c
  have hsum_c' :
      (∑ j ∈ Finset.univ.filter (fun j : Fin M => 1 ≤ j.val ∧ j.val < l₁), ec j) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin M => l₁ ≤ j.val ∧ j.val < l₁ + l₂ - 1), ec j) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin M => l₁ + l₂ - 1 ≤ j.val), ec j) + ec i0 + c1 =
      (m0 - C0.sum) + (m1 - C1.sum) + (m2 - C2.sum) := by
    rw [hpart_c]; exact hsum_c
  rcases hall3_box_exists hS0 hS1 hS2 hkC0 hkC1 hkC2
      (hpart_b.trans hsum_b) hsum_c'
      (by clear * - hpart_b hb1; omega) (by clear * - hpart_b hb2; omega)
      (by clear * - hpart_b hb3; omega) hc1 hc2 hc3 hbc1 hbc2 hbc3 with
    ⟨x0, x1, x2, hx0, hx1, hx2, hxsum, hPb3, hPb1, hPb2, hPc3, hPc1, hPc2⟩
  rcases thetaWB_split_vec hl₁ hl₂ hl₃ hM eb
      (by clear * - hsum_b hxsum; omega) hPb3 hPb1 hPb2 with
    ⟨eb0, eb1, eb2, heb_add, heb0_s, heb1_s, heb2_s, heb0_t, heb1_t, heb2_t⟩
  rcases thetaWB_split_vec hl₁ hl₂ hl₃ hM ec
      (by clear * - hsum_c hx0 hx1 hx2 hxsum; omega) hPc3 hPc1 hPc2 with
    ⟨ec0, ec1, ec2, hec_add, hec0_s, hec1_s, hec2_s, hec0_t, hec1_t, hec2_t⟩
  let B0 : Multiset ℕ := Multiset.replicate (m0 - C0.card - x0) 1
  let C0' : Multiset ℕ := C0 + Multiset.replicate x0 1
  rcases facesState_grow_forest_face m0 (0 : Fin 3) eb0 ec0 B0 C0' h
      (fun i hi => by
        rcases heb0_t i hi with h0 | h1 | h3
        · exact Or.inl h0
        · exact Or.inr (Or.inl ⟨h1, Or.inl rfl⟩)
        · exact Or.inr (Or.inr (Or.inr ⟨h3, Or.inr rfl⟩)))
      (fun j hj => by
        rcases hec0_t j hj with h0 | h1 | h3
        · exact Or.inl h0
        · exact Or.inr (Or.inl ⟨h1, Or.inl rfl⟩)
        · exact Or.inr (Or.inr (Or.inr ⟨h3, Or.inr rfl⟩)))
      (by simp only [B0, C0', Multiset.card_add, Multiset.card_replicate]; clear * - hS0 hkC0 hx0; omega)
      (fun x hx => by rw [(Multiset.mem_replicate.mp hx).2]; exact Nat.zero_lt_one)
      (fun y hy => by
        rcases Multiset.mem_add.mp hy with hy0 | hy1
        · exact lt_of_lt_of_le Nat.zero_lt_one (hC0pos y hy0)
        · rw [(Multiset.mem_replicate.mp hy1).2]; exact Nat.zero_lt_one)
      (by simp only [B0, Multiset.sum_replicate, smul_eq_mul, mul_one]; clear * - heb0_s hS0 hkC0 hx0; omega)
      (by simp only [C0', Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]; clear * - hec0_s hS0 hx0; omega)
      (fun hm => by
        by_cases h0 : C0.card = 0
        · have hs0 := hC0z h0; clear * - hm heb0_s hec0_s hS0 hx0 h0 hs0; omega
        · clear * - heb0_s h0; omega) with
    ⟨nb1, nc1, hnb01, hnc01, bw1, bc1, wT1, cT1, adj1, hbw1_old, hbc1_old, hbw1_ms, hbc1_ms,
      hwT1_old, hcT1_old, _, _, _, hst1⟩
  let eb1_ext : Fin nb1 → ℕ := fun i => if hi : i.val < M then eb1 ⟨i.val, hi⟩ else 0
  let ec1_ext : Fin nc1 → ℕ := fun j => if hj : j.val < M then ec1 ⟨j.val, hj⟩ else 0
  have heb1_ext_s : ∑ i : Fin nb1, eb1_ext i = ∑ i : Fin M, eb1 i := fin_sum_extend_zero hnb01 eb1
  have hec1_ext_s : ∑ j : Fin nc1, ec1_ext j = ∑ j : Fin M, ec1 j := fin_sum_extend_zero hnc01 ec1
  let B1 : Multiset ℕ := Multiset.replicate (m1 - C1.card - x1) 1
  let C1' : Multiset ℕ := C1 + Multiset.replicate x1 1
  rcases facesState_grow_forest_face m1 (1 : Fin 3) eb1_ext ec1_ext B1 C1' hst1
      (fun i hi => by
        dsimp only [eb1_ext] at hi; split_ifs at hi with hlt
        · have htouch := hwT1_old ⟨i.val, hlt⟩ (1 : Fin 3) (by
            rcases heb1_t ⟨i.val, hlt⟩ hi with h0 | h1 | h2
            · exact Or.inl h0
            · exact Or.inr (Or.inl ⟨h1, Or.inr rfl⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨h2.1, h2.2, Or.inl rfl⟩)))
          simpa using htouch
        · exact absurd hi (Nat.not_lt_zero _))
      (fun j hj => by
        dsimp only [ec1_ext] at hj; split_ifs at hj with hlt
        · have htouch := hcT1_old ⟨j.val, hlt⟩ (1 : Fin 3) (by
            rcases hec1_t ⟨j.val, hlt⟩ hj with h0 | h1 | h2
            · exact Or.inl h0
            · exact Or.inr (Or.inl ⟨h1, Or.inr rfl⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨h2.1, h2.2, Or.inl rfl⟩)))
          simpa using htouch
        · exact absurd hj (Nat.not_lt_zero _))
      (by simp only [B1, C1', Multiset.card_add, Multiset.card_replicate]; clear * - hS1 hkC1 hx1; omega)
      (fun x hx => by rw [(Multiset.mem_replicate.mp hx).2]; exact Nat.zero_lt_one)
      (fun y hy => by
        rcases Multiset.mem_add.mp hy with hy0 | hy1
        · exact lt_of_lt_of_le Nat.zero_lt_one (hC1pos y hy0)
        · rw [(Multiset.mem_replicate.mp hy1).2]; exact Nat.zero_lt_one)
      (by rw [heb1_ext_s]; simp only [B1, Multiset.sum_replicate, smul_eq_mul, mul_one]; clear * - heb1_s hS1 hkC1 hx1; omega)
      (by rw [hec1_ext_s]; simp only [C1', Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]; clear * - hec1_s hS1 hx1; omega)
      (fun hm => by
        rw [heb1_ext_s, hec1_ext_s]
        by_cases h0 : C1.card = 0
        · have hs0 := hC1z h0; clear * - hm heb1_s hec1_s hS1 hx1 h0 hs0; omega
        · clear * - heb1_s h0; omega) with
    ⟨nb2, nc2, hnb12, hnc12, bw2, bc2, wT2, cT2, adj2, hbw2_old, hbc2_old, hbw2_ms, hbc2_ms,
      hwT2_old, hcT2_old, _, _, _, hst2⟩
  let eb2_ext : Fin nb2 → ℕ := fun i => if hi : i.val < M then eb2 ⟨i.val, hi⟩ else 0
  let ec2_ext : Fin nc2 → ℕ := fun j => if hj : j.val < M then ec2 ⟨j.val, hj⟩ else 0
  have heb2_ext_s : ∑ i : Fin nb2, eb2_ext i = ∑ i : Fin M, eb2 i :=
    fin_sum_extend_zero (le_trans hnb01 hnb12) eb2
  have hec2_ext_s : ∑ j : Fin nc2, ec2_ext j = ∑ j : Fin M, ec2 j :=
    fin_sum_extend_zero (le_trans hnc01 hnc12) ec2
  let B2 : Multiset ℕ := Multiset.replicate (m2 - C2.card - x2) 1
  let C2' : Multiset ℕ := C2 + Multiset.replicate x2 1
  rcases facesState_grow_forest_face m2 (2 : Fin 3) eb2_ext ec2_ext B2 C2' hst2
      (fun i hi => by
        dsimp only [eb2_ext] at hi; split_ifs at hi with hlt
        · have htouch := hwT2_old (Fin.castLE hnb01 ⟨i.val, hlt⟩) (2 : Fin 3)
            (hwT1_old ⟨i.val, hlt⟩ (2 : Fin 3) (by
              rcases heb2_t ⟨i.val, hlt⟩ hi with h0 | h2 | h3
              · exact Or.inl h0
              · exact Or.inr (Or.inr (Or.inl ⟨h2.1, h2.2, Or.inr rfl⟩))
              · exact Or.inr (Or.inr (Or.inr ⟨h3, Or.inl rfl⟩))))
          simpa using htouch
        · exact absurd hi (Nat.not_lt_zero _))
      (fun j hj => by
        dsimp only [ec2_ext] at hj; split_ifs at hj with hlt
        · have htouch := hcT2_old (Fin.castLE hnc01 ⟨j.val, hlt⟩) (2 : Fin 3)
            (hcT1_old ⟨j.val, hlt⟩ (2 : Fin 3) (by
              rcases hec2_t ⟨j.val, hlt⟩ hj with h0 | h2 | h3
              · exact Or.inl h0
              · exact Or.inr (Or.inr (Or.inl ⟨h2.1, h2.2, Or.inr rfl⟩))
              · exact Or.inr (Or.inr (Or.inr ⟨h3, Or.inl rfl⟩))))
          simpa using htouch
        · exact absurd hj (Nat.not_lt_zero _))
      (by simp only [B2, C2', Multiset.card_add, Multiset.card_replicate]; clear * - hS2 hkC2 hx2; omega)
      (fun x hx => by rw [(Multiset.mem_replicate.mp hx).2]; exact Nat.zero_lt_one)
      (fun y hy => by
        rcases Multiset.mem_add.mp hy with hy0 | hy1
        · exact lt_of_lt_of_le Nat.zero_lt_one (hC2pos y hy0)
        · rw [(Multiset.mem_replicate.mp hy1).2]; exact Nat.zero_lt_one)
      (by rw [heb2_ext_s]; simp only [B2, Multiset.sum_replicate, smul_eq_mul, mul_one]; clear * - heb2_s hS2 hkC2 hx2; omega)
      (by rw [hec2_ext_s]; simp only [C2', Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]; clear * - hec2_s hS2 hx2; omega)
      (fun hm => by
        rw [heb2_ext_s, hec2_ext_s]
        by_cases h0 : C2.card = 0
        · have hs0 := hC2z h0; clear * - hm heb2_s hec2_s hS2 hx2 h0 hs0; omega
        · clear * - heb2_s h0; omega) with
    ⟨nb3, nc3, _, _, bw3, bc3, _, _, _, _, _, hbw3_ms, hbc3_ms, _, _, _, _, _, hst3⟩
  rcases facesState_to_realizable hst3 with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  have hbw1_fn := ofFn_add_extend_zero hnb01 (f := eb1) hbw1_old hbw1_ms
  have hbw2_ms' : (List.ofFn bw2 : Multiset ℕ) =
      (List.ofFn (fun i : Fin M => bw i + eb0 i + eb1 i) : Multiset ℕ) + (B0 + B1) := by
    rw [hbw2_ms, hbw1_fn, add_assoc]
  have hbw2_old_M : ∀ i : Fin M, bw2 (Fin.castLE (le_trans hnb01 hnb12) i) =
      bw i + eb0 i + eb1 i := fun i => by
    have h1 := hbw2_old (Fin.castLE hnb01 i); rw [hbw1_old i] at h1; simpa [eb1_ext, i.isLt] using h1
  have hbw2_fn : (List.ofFn (fun i : Fin nb2 => bw2 i + eb2_ext i) : Multiset ℕ) =
      (List.ofFn (fun i : Fin M => bw i + eb i) : Multiset ℕ) + (B0 + B1) := by
    have h1 := ofFn_add_extend_zero (le_trans hnb01 hnb12) (f := eb2) hbw2_old_M hbw2_ms'
    have hfun : (fun i : Fin M => bw i + eb0 i + eb1 i + eb2 i) = fun i : Fin M => bw i + eb i := by
      funext i; have := heb_add i; omega
    rwa [hfun] at h1
  have hbc1_fn := ofFn_add_extend_zero hnc01 (f := ec1) hbc1_old hbc1_ms
  have hbc2_ms' : (List.ofFn bc2 : Multiset ℕ) =
      (List.ofFn (fun j : Fin M => bc j + ec0 j + ec1 j) : Multiset ℕ) + (C0' + C1') := by
    rw [hbc2_ms, hbc1_fn, add_assoc]
  have hbc2_old_M : ∀ j : Fin M, bc2 (Fin.castLE (le_trans hnc01 hnc12) j) =
      bc j + ec0 j + ec1 j := fun j => by
    have h1 := hbc2_old (Fin.castLE hnc01 j); rw [hbc1_old j] at h1; simpa [ec1_ext, j.isLt] using h1
  have hbc2_fn : (List.ofFn (fun j : Fin nc2 => bc2 j + ec2_ext j) : Multiset ℕ) =
      (List.ofFn (fun j : Fin M => bc j + ec j) : Multiset ℕ) + (C0' + C1') := by
    have h1 := ofFn_add_extend_zero (le_trans hnc01 hnc12) (f := ec2) hbc2_old_M hbc2_ms'
    have hfun : (fun j : Fin M => bc j + ec0 j + ec1 j + ec2 j) = fun j : Fin M => bc j + ec j := by
      funext j; have := hec_add j; omega
    rwa [hfun] at h1
  have hBsum : B0 + B1 + B2 =
      Multiset.replicate ((m0 - C0.card) + (m1 - C1.card) + (m2 - C2.card) - c1) 1 := by
    dsimp only [B0, B1, B2]; rw [← Multiset.replicate_add, ← Multiset.replicate_add]
    congr 1; clear * - hS0 hS1 hS2 hkC0 hkC1 hkC2 hx0 hx1 hx2 hxsum; omega
  have hCsum : C0' + C1' + C2' = (C0 + C1 + C2) + Multiset.replicate c1 1 := by
    dsimp only [C0', C1', C2']
    have hrep : Multiset.replicate x0 1 + Multiset.replicate x1 1 + Multiset.replicate x2 1 =
        Multiset.replicate c1 1 := by
      rw [← Multiset.replicate_add, ← Multiset.replicate_add, hxsum]
    calc (C0 + Multiset.replicate x0 1) + (C1 + Multiset.replicate x1 1) +
          (C2 + Multiset.replicate x2 1)
        = (C0 + C1 + C2) + (Multiset.replicate x0 1 + Multiset.replicate x1 1 +
            Multiset.replicate x2 1) := by abel
      _ = (C0 + C1 + C2) + Multiset.replicate c1 1 := by rw [hrep]
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx, ofFn_three_add _ (F0 + m0) (F1 + m1) (F2 + m2) _ (by simp) (by simp) (by simp)]
  · rw [hfy, hbw3_ms, hbw2_fn]
    calc (List.ofFn (fun i => bw i + eb i) : Multiset ℕ) + (B0 + B1) + B2 + b_ext
        = (List.ofFn (fun i => bw i + eb i) : Multiset ℕ) + (B0 + B1 + B2) + b_ext := by abel
      _ = _ := by rw [hBsum]
  · rw [hfz, hbc3_ms, hbc2_fn]
    calc (List.ofFn (fun j => bc j + ec j) : Multiset ℕ) + (C0' + C1') + C2' + c_ext
        = (List.ofFn (fun j => bc j + ec j) : Multiset ℕ) + (C0' + C1' + C2') + c_ext := by abel
      _ = (List.ofFn (fun j => bc j + ec j) : Multiset ℕ) + ((C0 + C1 + C2) +
            Multiset.replicate c1 1) + c_ext := by rw [hCsum]
      _ = _ := by abel



private lemma facesState_trim_last_W {r d s nb nc : ℕ} {F : Fin r → ℕ}
    {bw : Fin (nb + 1) → ℕ} {bc : Fin nc → ℕ}
    {wTouch : Fin (nb + 1) → Fin r → Prop} {cTouch : Fin nc → Fin r → Prop}
    {adj : Fin (nb + 1) → Fin nc → Prop} {b_ext c_ext : Multiset ℕ}
    (h : HasFacesState r d s (nb + 1) nc F bw bc wTouch cTouch adj b_ext c_ext) :
    HasFacesState r d s nb nc F
      (fun i => bw i.castSucc) bc
      (fun i t => wTouch i.castSucc t) cTouch
      (fun i j => adj i.castSucc j)
      (bw (Fin.last nb) ::ₘ b_ext) c_ext := by
  have h1 := facesState_trim (nb₀ := nb) (nc₀ := nc) (Nat.le_succ nb) le_rfl h
  have htail_b : (List.ofFn (fun i : Fin (nb + 1 - nb) => bw ⟨nb + i.val, by omega⟩) : Multiset ℕ) +
      b_ext = bw (Fin.last nb) ::ₘ b_ext := by
    have hfn : List.ofFn (fun i : Fin (nb + 1 - nb) => bw ⟨nb + i.val, by omega⟩) =
        [bw (Fin.last nb)] := by
      apply List.ext_getElem
      · simp
      · intro k hk1 hk2
        have hk0 : k = 0 := by simp at hk2; omega
        subst hk0; simp; congr 1
    rw [hfn]; rfl
  have htail_c : (List.ofFn (fun j : Fin (nc - nc) => bc ⟨nc + j.val, by omega⟩) : Multiset ℕ) +
      c_ext = c_ext := by
    have hnil : List.ofFn (fun j : Fin (nc - nc) => bc ⟨nc + j.val, by omega⟩) = [] := by
      apply List.eq_nil_of_length_eq_zero; simp
    rw [hnil]; simp
  rw [htail_b, htail_c] at h1
  exact facesState_congr rfl rfl (by funext i; rfl) (by funext j; rfl)
    (fun _ _ h' => h') (fun _ _ h' => h') (fun _ _ h' => h') h1



private lemma facesState_trim_last_C {r d s nb nc : ℕ} {F : Fin r → ℕ}
    {bw : Fin nb → ℕ} {bc : Fin (nc + 1) → ℕ}
    {wTouch : Fin nb → Fin r → Prop} {cTouch : Fin (nc + 1) → Fin r → Prop}
    {adj : Fin nb → Fin (nc + 1) → Prop} {b_ext c_ext : Multiset ℕ}
    (h : HasFacesState r d s nb (nc + 1) F bw bc wTouch cTouch adj b_ext c_ext) :
    HasFacesState r d s nb nc F
      bw (fun j => bc j.castSucc)
      wTouch (fun j t => cTouch j.castSucc t)
      (fun i j => adj i j.castSucc)
      b_ext (bc (Fin.last nc) ::ₘ c_ext) :=
  facesState_symm_bc (facesState_trim_last_W (facesState_symm_bc h))



private inductive S5Op
  | partC (y k : ℕ)
  | loop12 (wsub : List S5Op)
  | pairW (x y : ℕ) (wsub csub : List S5Op)
  | attachC (x : ℕ) (csub : List S5Op)
  | pairC (x y : ℕ) (wsub csub : List S5Op)
  | attachW (x : ℕ) (wsub : List S5Op)
  | b2c1 (wsub : List S5Op)

private noncomputable instance instDecEqS5Op : DecidableEq S5Op := Classical.decEq S5Op

private def S5Op.isW : S5Op → Bool
  | .partC _ _ => true
  | .loop12 _ => true
  | .pairW _ _ _ _ => true
  | .attachC _ _ => true
  | .pairC _ _ _ _ => false
  | .attachW _ _ => false
  | .b2c1 _ => false


mutual
  private def s5OpNodes : S5Op → ℕ
    | .partC _ _ => 1
    | .loop12 ws => 1 + s5OpsNodes ws
    | .pairW _ _ ws cs => 1 + s5OpsNodes ws + s5OpsNodes cs
    | .attachC _ cs => 1 + s5OpsNodes cs
    | .pairC _ _ ws cs => 1 + s5OpsNodes ws + s5OpsNodes cs
    | .attachW _ ws => 1 + s5OpsNodes ws
    | .b2c1 ws => 1 + s5OpsNodes ws

  private def s5OpsNodes : List S5Op → ℕ
    | [] => 0
    | op :: rest => s5OpNodes op + s5OpsNodes rest
end


mutual
  private def s5OpValid : S5Op → Prop
    | .partC y k => 1 ≤ k ∧ k ≤ y - 1
    | .loop12 ws => s5OpsValid true ws
    | .pairW x y ws cs => 2 ≤ x ∧ x < y ∧ s5OpsValid true ws ∧ s5OpsValid false cs
    | .attachC x cs => 2 ≤ x ∧ s5OpsValid false cs
    | .pairC x y ws cs => 2 ≤ y ∧ y < x ∧ s5OpsValid true ws ∧ s5OpsValid false cs
    | .attachW x ws => 2 ≤ x ∧ s5OpsValid true ws
    | .b2c1 ws => s5OpsValid true ws

  private def s5OpsValid (side : Bool) : List S5Op → Prop
    | [] => True
    | op :: rest => op.isW = side ∧ s5OpValid op ∧ s5OpsValid side rest
end


mutual
  private def s5OpDF : S5Op → ℕ
    | .partC y k => y - k
    | .loop12 ws => 3 + s5OpsDF ws
    | .pairW _ _ ws cs => 2 + s5OpsDF ws + s5OpsDF cs
    | .attachC _ cs => 1 + s5OpsDF cs
    | .pairC _ _ ws cs => 2 + s5OpsDF ws + s5OpsDF cs
    | .attachW _ ws => 1 + s5OpsDF ws
    | .b2c1 ws => 2 + s5OpsDF ws

  private def s5OpsDF : List S5Op → ℕ
    | [] => 0
    | op :: rest => s5OpDF op + s5OpsDF rest
end


mutual
  private def s5OpDS : S5Op → ℕ
    | .partC _ k => k
    | .loop12 ws => 1 + s5OpsDS ws
    | .pairW _ y ws cs => (y - 2) + s5OpsDS ws + s5OpsDS cs
    | .attachC x cs => (x - 1) + s5OpsDS cs
    | .pairC x _ ws cs => (x - 2) + s5OpsDS ws + s5OpsDS cs
    | .attachW x ws => (x - 1) + s5OpsDS ws
    | .b2c1 ws => s5OpsDS ws

  private def s5OpsDS : List S5Op → ℕ
    | [] => 0
    | op :: rest => s5OpDS op + s5OpsDS rest
end


mutual
  private def s5OpDBW : S5Op → ℕ
    | .partC _ k => k + 1
    | .loop12 _ => 1
    | .pairW x y _ _ => y - x
    | .attachC x _ => x
    | .pairC _ _ _ _ => 0
    | .attachW _ _ => 0
    | .b2c1 _ => 0

  private def s5OpsDBW : List S5Op → ℕ
    | [] => 0
    | op :: rest => s5OpDBW op + s5OpsDBW rest
end


mutual
  private def s5OpDBC : S5Op → ℕ
    | .partC _ _ => 0
    | .loop12 _ => 0
    | .pairW _ _ _ _ => 0
    | .attachC _ _ => 0
    | .pairC x y _ _ => x - y
    | .attachW x _ => x
    | .b2c1 _ => 1

  private def s5OpsDBC : List S5Op → ℕ
    | [] => 0
    | op :: rest => s5OpDBC op + s5OpsDBC rest
end


mutual
  private def s5OpDAdd : S5Op → ℕ
    | .partC y _ => y
    | .loop12 ws => 4 + s5OpsDAdd ws
    | .pairW _ y ws cs => y + s5OpsDAdd ws + s5OpsDAdd cs
    | .attachC x cs => x + s5OpsDAdd cs
    | .pairC x _ ws cs => x + s5OpsDAdd ws + s5OpsDAdd cs
    | .attachW x ws => x + s5OpsDAdd ws
    | .b2c1 ws => 2 + s5OpsDAdd ws

  private def s5OpsDAdd : List S5Op → ℕ
    | [] => 0
    | op :: rest => s5OpDAdd op + s5OpsDAdd rest
end


mutual
  private def s5OpBExt : S5Op → Multiset ℕ
    | .partC y k => Multiset.replicate (y - 1 - k) 1
    | .loop12 ws => (3 + s5OpsDBW ws) ::ₘ s5OpsBExt ws
    | .pairW x _ ws cs => (x + s5OpsDBW ws) ::ₘ (s5OpsBExt ws + s5OpsBExt cs)
    | .attachC _ cs => s5OpsBExt cs
    | .pairC x _ ws cs => (x + s5OpsDBW ws) ::ₘ (s5OpsBExt ws + s5OpsBExt cs)
    | .attachW x ws => (x + s5OpsDBW ws) ::ₘ s5OpsBExt ws
    | .b2c1 ws => (2 + s5OpsDBW ws) ::ₘ s5OpsBExt ws

  private def s5OpsBExt : List S5Op → Multiset ℕ
    | [] => 0
    | op :: rest => s5OpBExt op + s5OpsBExt rest
end


mutual
  private def s5OpCExt : S5Op → Multiset ℕ
    | .partC y _ => {y}
    | .loop12 ws => 2 ::ₘ 2 ::ₘ s5OpsCExt ws
    | .pairW _ y ws cs => (y + s5OpsDBC cs) ::ₘ (s5OpsCExt ws + s5OpsCExt cs)
    | .attachC x cs => (x + s5OpsDBC cs) ::ₘ s5OpsCExt cs
    | .pairC _ y ws cs => (y + s5OpsDBC cs) ::ₘ (s5OpsCExt ws + s5OpsCExt cs)
    | .attachW _ ws => s5OpsCExt ws
    | .b2c1 ws => 1 ::ₘ s5OpsCExt ws

  private def s5OpsCExt : List S5Op → Multiset ℕ
    | [] => 0
    | op :: rest => s5OpCExt op + s5OpsCExt rest
end


private lemma s5OpsValid_iff (side : Bool) (L : List S5Op) :
    s5OpsValid side L ↔ ∀ op ∈ L, op.isW = side ∧ s5OpValid op := by
  induction L with
  | nil => simp [s5OpsValid]
  | cons op rest ih =>
    simp only [s5OpsValid, ih, List.mem_cons]
    constructor
    · rintro ⟨hs, hv, hr⟩ q (rfl | hq)
      · exact ⟨hs, hv⟩
      · exact hr q hq
    · intro h
      exact ⟨(h op (Or.inl rfl)).1, (h op (Or.inl rfl)).2, fun q hq => h q (Or.inr hq)⟩


private lemma s5Op_dF_add_ds_and_list :
    ∀ (N : ℕ),
      (∀ op : S5Op, s5OpNodes op ≤ N → s5OpValid op → s5OpDF op + s5OpDS op = s5OpDAdd op) ∧
      (∀ (side : Bool) (L : List S5Op), s5OpsNodes L ≤ N → s5OpsValid side L →
        s5OpsDF L + s5OpsDS L = s5OpsDAdd L) := by
  intro N
  induction N with
  | zero =>
    refine ⟨fun op hn _ => ?_, fun side L hn _ => ?_⟩
    · cases op <;> simp [s5OpNodes] at hn
    · cases L with
      | nil => simp [s5OpsDF, s5OpsDS, s5OpsDAdd]
      | cons op _ => cases op <;> simp [s5OpsNodes, s5OpNodes] at hn
  | succ N ih =>
    have h1 : ∀ op : S5Op, s5OpNodes op ≤ N + 1 → s5OpValid op →
        s5OpDF op + s5OpDS op = s5OpDAdd op := by
      intro op hn hv
      cases op with
      | partC y k => simp only [s5OpDF, s5OpDS, s5OpDAdd, s5OpValid] at hv ⊢; omega
      | loop12 ws =>
        have hw := ih.2 true ws (by simp [s5OpNodes] at hn; omega) hv
        simp only [s5OpDF, s5OpDS, s5OpDAdd]; omega
      | pairW x y ws cs =>
        simp only [s5OpValid] at hv
        have hw := ih.2 true ws (by simp [s5OpNodes] at hn; omega) hv.2.2.1
        have hc := ih.2 false cs (by simp [s5OpNodes] at hn; omega) hv.2.2.2
        simp only [s5OpDF, s5OpDS, s5OpDAdd]; omega
      | attachC x cs =>
        simp only [s5OpValid] at hv
        have hc := ih.2 false cs (by simp [s5OpNodes] at hn; omega) hv.2
        simp only [s5OpDF, s5OpDS, s5OpDAdd]; omega
      | pairC x y ws cs =>
        simp only [s5OpValid] at hv
        have hw := ih.2 true ws (by simp [s5OpNodes] at hn; omega) hv.2.2.1
        have hc := ih.2 false cs (by simp [s5OpNodes] at hn; omega) hv.2.2.2
        simp only [s5OpDF, s5OpDS, s5OpDAdd]; omega
      | attachW x ws =>
        simp only [s5OpValid] at hv
        have hw := ih.2 true ws (by simp [s5OpNodes] at hn; omega) hv.2
        simp only [s5OpDF, s5OpDS, s5OpDAdd]; omega
      | b2c1 ws =>
        have hw := ih.2 true ws (by simp [s5OpNodes] at hn; omega) hv
        simp only [s5OpDF, s5OpDS, s5OpDAdd]; omega
    refine ⟨h1, ?_⟩
    intro side L
    induction L with
    | nil => intro _ _; simp [s5OpsDF, s5OpsDS, s5OpsDAdd]
    | cons op rest ihr =>
      intro hn hv
      have hop_pos : 1 ≤ s5OpNodes op := by cases op <;> simp [s5OpNodes] <;> omega
      have ho := h1 op (by simp [s5OpsNodes] at hn; omega) hv.2.1
      have hr := ihr (by simp [s5OpsNodes] at hn; omega) hv.2.2
      simp only [s5OpsDF, s5OpsDS, s5OpsDAdd]; omega


private lemma facesState_apply_s5Op_rec :
    ∀ (N : ℕ),
      (∀ (op : S5Op) {r d s nb nc : ℕ} {F : Fin r → ℕ} {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
        {wTouch : Fin nb → Fin r → Prop} {cTouch : Fin nc → Fin r → Prop}
        {adj : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ},
        s5OpNodes op ≤ N → s5OpValid op →
        HasFacesState r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext →
        (op.isW = true → ∀ (i₀ : Fin nb) (t₀ : Fin r), wTouch i₀ t₀ →
          HasFacesState r (d + s5OpDAdd op) (s + s5OpDS op) nb nc
            (Function.update F t₀ (F t₀ + s5OpDF op))
            (Function.update bw i₀ (bw i₀ + s5OpDBW op)) bc
            wTouch cTouch adj (b_ext + s5OpBExt op) (c_ext + s5OpCExt op)) ∧
        (op.isW = false → ∀ (j₀ : Fin nc) (t₀ : Fin r), cTouch j₀ t₀ →
          HasFacesState r (d + s5OpDAdd op) (s + s5OpDS op) nb nc
            (Function.update F t₀ (F t₀ + s5OpDF op))
            bw (Function.update bc j₀ (bc j₀ + s5OpDBC op))
            wTouch cTouch adj (b_ext + s5OpBExt op) (c_ext + s5OpCExt op))) ∧
      (∀ (L : List S5Op) {r d s nb nc : ℕ} {F : Fin r → ℕ} {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
        {wTouch : Fin nb → Fin r → Prop} {cTouch : Fin nc → Fin r → Prop}
        {adj : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ},
        s5OpsNodes L ≤ N →
        HasFacesState r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext →
        (s5OpsValid true L → ∀ (i₀ : Fin nb) (t₀ : Fin r), wTouch i₀ t₀ →
          HasFacesState r (d + s5OpsDAdd L) (s + s5OpsDS L) nb nc
            (Function.update F t₀ (F t₀ + s5OpsDF L))
            (Function.update bw i₀ (bw i₀ + s5OpsDBW L)) bc
            wTouch cTouch adj (b_ext + s5OpsBExt L) (c_ext + s5OpsCExt L)) ∧
        (s5OpsValid false L → ∀ (j₀ : Fin nc) (t₀ : Fin r), cTouch j₀ t₀ →
          HasFacesState r (d + s5OpsDAdd L) (s + s5OpsDS L) nb nc
            (Function.update F t₀ (F t₀ + s5OpsDF L))
            bw (Function.update bc j₀ (bc j₀ + s5OpsDBC L))
            wTouch cTouch adj (b_ext + s5OpsBExt L) (c_ext + s5OpsCExt L))) := by
  intro N
  induction N with
  | zero =>
    refine ⟨fun op _ _ _ _ _ _ _ _ _ _ _ _ _ hn => ?_, fun L _ _ _ _ _ _ _ _ _ _ _ _ _ hn h => ?_⟩
    · cases op <;> simp [s5OpNodes] at hn
    · cases L with
      | nil =>
        refine ⟨fun _ i₀ t₀ _ => ?_, fun _ j₀ t₀ _ => ?_⟩
        · simpa [s5OpsDAdd, s5OpsDS, s5OpsDF, s5OpsDBW, s5OpsBExt, s5OpsCExt] using h
        · simpa [s5OpsDAdd, s5OpsDS, s5OpsDF, s5OpsDBC, s5OpsBExt, s5OpsCExt] using h
      | cons op _ => cases op <;> simp [s5OpsNodes, s5OpNodes] at hn
  | succ N ih =>
    have hstep_op : ∀ (op : S5Op) {r d s nb nc : ℕ} {F : Fin r → ℕ} {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
        {wTouch : Fin nb → Fin r → Prop} {cTouch : Fin nc → Fin r → Prop}
        {adj : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ},
        s5OpNodes op ≤ N + 1 → s5OpValid op →
        HasFacesState r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext →
        (op.isW = true → ∀ (i₀ : Fin nb) (t₀ : Fin r), wTouch i₀ t₀ →
          HasFacesState r (d + s5OpDAdd op) (s + s5OpDS op) nb nc
            (Function.update F t₀ (F t₀ + s5OpDF op))
            (Function.update bw i₀ (bw i₀ + s5OpDBW op)) bc
            wTouch cTouch adj (b_ext + s5OpBExt op) (c_ext + s5OpCExt op)) ∧
        (op.isW = false → ∀ (j₀ : Fin nc) (t₀ : Fin r), cTouch j₀ t₀ →
          HasFacesState r (d + s5OpDAdd op) (s + s5OpDS op) nb nc
            (Function.update F t₀ (F t₀ + s5OpDF op))
            bw (Function.update bc j₀ (bc j₀ + s5OpDBC op))
            wTouch cTouch adj (b_ext + s5OpBExt op) (c_ext + s5OpCExt op)) := by
      intro op r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext hn hv h
      cases op with
      | partC y k =>
        refine ⟨fun _ i₀ t₀ hit => facesState_partial_attach_C hv.1 hv.2 h i₀ t₀ hit,
          fun hf => by simp [S5Op.isW] at hf⟩
      | loop12 ws =>
        refine ⟨fun _ i₀ t₀ hit => ?_, fun hf => by simp [S5Op.isW] at hf⟩
        have h1 := facesState_add_black_leaf h i₀ t₀ hit
        have h2 := facesState_add_white_leaf h1 (Fin.last nc) t₀ (by simp)
        have h3 := facesState_add_black_leaf h2 (Fin.last nb) t₀ (by simp)
        have h4 := facesState_add_digon h3 (Fin.last nb) (Fin.last (nc + 1)) (by simp)
        have h5 := (ih.2 ws (by simp [s5OpNodes] at hn; omega) h4).1 hv (Fin.last nb) t₀ (by simp)
        have h6 := facesState_trim_last_C h5
        have h7 := facesState_trim_last_W h6
        have h8 := facesState_trim_last_C h7
        have hbext : (3 + s5OpsDBW ws) ::ₘ (b_ext + s5OpsBExt ws) =
            b_ext + ((3 + s5OpsDBW ws) ::ₘ s5OpsBExt ws) := by rw [Multiset.add_cons]
        have hcext : (2 : ℕ) ::ₘ ((2 : ℕ) ::ₘ (c_ext + s5OpsCExt ws)) =
            c_ext + (2 ::ₘ 2 ::ₘ s5OpsCExt ws) := by simp only [Multiset.add_cons]
        have hcext_el : Function.update (Fin.snoc (α := fun _ => ℕ)
            (Function.update (Fin.snoc (α := fun _ => ℕ) bc 1) (Fin.last nc) 2) 1)
            (Fin.last (nc + 1)) 2 (Fin.last nc).castSucc = 2 := by
          rw [Function.update_of_ne (Fin.castSucc_ne_last _), Fin.snoc_castSucc, Function.update_self]
        have h3_eq : 1 + 1 + 1 + s5OpsDBW ws = 3 + s5OpsDBW ws := by omega
        have h2_eq : (1 : ℕ) + 1 = 2 := rfl
        have hs_eq : s + 1 + s5OpsDS ws = s + (1 + s5OpsDS ws) := by omega
        simp only [Fin.snoc_last, Function.update_self, h3_eq, h2_eq, hbext, hs_eq] at h8
        rw [hcext_el, hcext] at h8
        simp only [s5OpDAdd, s5OpDS, s5OpDF, s5OpDBW, s5OpBExt, s5OpCExt]
        refine facesState_congr ?_ ?_ ?_ ?_
          (fun i t ht => by simpa [Fin.snoc_castSucc] using ht)
          (fun j t ht => by simpa [Fin.snoc_castSucc] using ht)
          (fun i j hij => by simpa [Fin.castSucc_ne_last] using hij) h8
        · omega
        · funext t; by_cases ht : t = t₀ <;> simp [ht]; omega
        · funext i
          simp [Function.update_apply, Fin.castSucc_inj, Fin.snoc_castSucc]
        · funext j
          simp [Fin.snoc_castSucc]
      | pairW x y ws cs =>
        refine ⟨fun _ i₀ t₀ hit => ?_, fun hf => by simp [S5Op.isW] at hf⟩
        rcases hv with ⟨hx2, hxy, hws, hcs⟩
        have h1 := facesState_add_black_leaf h i₀ t₀ hit
        have h2 := facesState_add_digons (y - x - 1) h1 i₀ (Fin.last nc) (by simp)
        have h3 := facesState_add_white_leaf h2 (Fin.last nc) t₀ (by simp)
        have h4 := facesState_add_digons (x - 1) h3 (Fin.last nb) (Fin.last nc) (by simp)
        have h5 := (ih.2 ws (by simp [s5OpNodes] at hn; omega) h4).1 hws (Fin.last nb) t₀ (by simp)
        have h6 := (ih.2 cs (by simp [s5OpNodes] at hn; omega) h5).2 hcs (Fin.last nc) t₀ (by simp)
        have h7 := facesState_trim_last_W h6
        have h8 := facesState_trim_last_C h7
        have hbw_last : 1 + (x - 1) + s5OpsDBW ws = x + s5OpsDBW ws := by omega
        have hbc_last : 1 + (y - x - 1) + 1 + (x - 1) + s5OpsDBC cs = y + s5OpsDBC cs := by omega
        have hds_eq : s + (y - x - 1) + (x - 1) + s5OpsDS ws + s5OpsDS cs =
            s + ((y - 2) + s5OpsDS ws + s5OpsDS cs) := by omega
        have hbe : (x + s5OpsDBW ws) ::ₘ (b_ext + s5OpsBExt ws + s5OpsBExt cs) =
            b_ext + ((x + s5OpsDBW ws) ::ₘ (s5OpsBExt ws + s5OpsBExt cs)) := by
          rw [add_assoc, Multiset.add_cons]
        have hce : (y + s5OpsDBC cs) ::ₘ (c_ext + s5OpsCExt ws + s5OpsCExt cs) =
            c_ext + ((y + s5OpsDBC cs) ::ₘ (s5OpsCExt ws + s5OpsCExt cs)) := by
          rw [add_assoc, Multiset.add_cons]
        simp only [Fin.snoc_last, Function.update_self, hbw_last, hbc_last, hbe, hce, hds_eq] at h8
        simp only [s5OpDAdd, s5OpDS, s5OpDF, s5OpDBW, s5OpBExt, s5OpCExt]
        refine facesState_congr ?_ ?_ ?_ ?_
          (fun i t ht => by simpa [Fin.snoc_castSucc] using ht)
          (fun j t ht => by simpa [Fin.snoc_castSucc] using ht)
          (fun i j hij => by simpa [Fin.castSucc_ne_last] using hij) h8
        · omega
        · funext t; by_cases ht : t = t₀ <;> simp [ht]; omega
        · funext i
          have hne : i.castSucc ≠ Fin.last nb := Fin.castSucc_ne_last i
          simp only [Function.update_of_ne hne, Fin.snoc_castSucc]
          by_cases hi : i = i₀
          · subst hi; simp; omega
          · simp [hi]
        · funext j
          simp [Fin.snoc_castSucc]
      | attachC x cs =>
        refine ⟨fun _ i₀ t₀ hit => ?_, fun hf => by simp [S5Op.isW] at hf⟩
        rcases hv with ⟨hx2, hcs⟩
        have h1 := facesState_add_black_leaf h i₀ t₀ hit
        have h2 := facesState_add_digons (x - 1) h1 i₀ (Fin.last nc) (by simp)
        have h3 := (ih.2 cs (by simp [s5OpNodes] at hn; omega) h2).2 hcs (Fin.last nc) t₀ (by simp)
        have h4 := facesState_trim_last_C h3
        have hbc_last : 1 + (x - 1) + s5OpsDBC cs = x + s5OpsDBC cs := by omega
        have hce : (x + s5OpsDBC cs) ::ₘ (c_ext + s5OpsCExt cs) =
            c_ext + ((x + s5OpsDBC cs) ::ₘ s5OpsCExt cs) := by rw [Multiset.add_cons]
        have hs_eq : s + (x - 1) + s5OpsDS cs = s + ((x - 1) + s5OpsDS cs) := by omega
        simp only [Fin.snoc_last, Function.update_self, hbc_last, hce, hs_eq] at h4
        simp only [s5OpDAdd, s5OpDS, s5OpDF, s5OpDBW, s5OpBExt, s5OpCExt]
        refine facesState_congr ?_ ?_ ?_ ?_
          (fun _ _ h' => h')
          (fun j t ht => by simpa [Fin.snoc_castSucc] using ht)
          (fun i j hij => by simpa [Fin.castSucc_ne_last] using hij) h4
        · omega
        · funext t; by_cases ht : t = t₀ <;> simp [ht]; omega
        · funext i; by_cases hi : i = i₀ <;> simp [hi]; omega
        · funext j
          simp [Fin.snoc_castSucc]
      | pairC x y ws cs =>
        refine ⟨fun ht => by simp [S5Op.isW] at ht, fun _ j₀ t₀ hjt => ?_⟩
        rcases hv with ⟨hy2, hyx, hws, hcs⟩
        have h1 := facesState_add_white_leaf h j₀ t₀ hjt
        have h2 := facesState_add_digons (x - y - 1) h1 (Fin.last nb) j₀ (by simp)
        have h3 := facesState_add_black_leaf h2 (Fin.last nb) t₀ (by simp)
        have h4 := facesState_add_digons (y - 1) h3 (Fin.last nb) (Fin.last nc) (by simp)
        have h5 := (ih.2 ws (by simp [s5OpNodes] at hn; omega) h4).1 hws (Fin.last nb) t₀ (by simp)
        have h6 := (ih.2 cs (by simp [s5OpNodes] at hn; omega) h5).2 hcs (Fin.last nc) t₀ (by simp)
        have h7 := facesState_trim_last_W h6
        have h8 := facesState_trim_last_C h7
        have hbw_last : 1 + (x - y - 1) + 1 + (y - 1) + s5OpsDBW ws = x + s5OpsDBW ws := by omega
        have hbc_last : 1 + (y - 1) + s5OpsDBC cs = y + s5OpsDBC cs := by omega
        have hds_eq : s + (x - y - 1) + (y - 1) + s5OpsDS ws + s5OpsDS cs =
            s + ((x - 2) + s5OpsDS ws + s5OpsDS cs) := by omega
        have hbe : (x + s5OpsDBW ws) ::ₘ (b_ext + s5OpsBExt ws + s5OpsBExt cs) =
            b_ext + ((x + s5OpsDBW ws) ::ₘ (s5OpsBExt ws + s5OpsBExt cs)) := by
          rw [add_assoc, Multiset.add_cons]
        have hce : (y + s5OpsDBC cs) ::ₘ (c_ext + s5OpsCExt ws + s5OpsCExt cs) =
            c_ext + ((y + s5OpsDBC cs) ::ₘ (s5OpsCExt ws + s5OpsCExt cs)) := by
          rw [add_assoc, Multiset.add_cons]
        simp only [Fin.snoc_last, Function.update_self, hbw_last, hbc_last, hbe, hce, hds_eq] at h8
        simp only [s5OpDAdd, s5OpDS, s5OpDF, s5OpDBC, s5OpBExt, s5OpCExt]
        refine facesState_congr ?_ ?_ ?_ ?_
          (fun i t ht => by simpa [Fin.snoc_castSucc] using ht)
          (fun j t ht => by simpa [Fin.snoc_castSucc] using ht)
          (fun i j hij => by simpa [Fin.castSucc_ne_last] using hij) h8
        · omega
        · funext t; by_cases ht : t = t₀ <;> simp [ht]; omega
        · funext i
          simp [Fin.snoc_castSucc]
        · funext j
          have hne : j.castSucc ≠ Fin.last nc := Fin.castSucc_ne_last j
          simp only [Function.update_of_ne hne, Fin.snoc_castSucc]
          by_cases hj : j = j₀
          · subst hj; simp; omega
          · simp [hj]
      | attachW x ws =>
        refine ⟨fun ht => by simp [S5Op.isW] at ht, fun _ j₀ t₀ hjt => ?_⟩
        rcases hv with ⟨hx2, hws⟩
        have h1 := facesState_add_white_leaf h j₀ t₀ hjt
        have h2 := facesState_add_digons (x - 1) h1 (Fin.last nb) j₀ (by simp)
        have h3 := (ih.2 ws (by simp [s5OpNodes] at hn; omega) h2).1 hws (Fin.last nb) t₀ (by simp)
        have h4 := facesState_trim_last_W h3
        have hbw_last : 1 + (x - 1) + s5OpsDBW ws = x + s5OpsDBW ws := by omega
        have hbe : (x + s5OpsDBW ws) ::ₘ (b_ext + s5OpsBExt ws) =
            b_ext + ((x + s5OpsDBW ws) ::ₘ s5OpsBExt ws) := by rw [Multiset.add_cons]
        have hs_eq : s + (x - 1) + s5OpsDS ws = s + ((x - 1) + s5OpsDS ws) := by omega
        simp only [Fin.snoc_last, Function.update_self, hbw_last, hbe, hs_eq] at h4
        simp only [s5OpDAdd, s5OpDS, s5OpDF, s5OpDBC, s5OpBExt, s5OpCExt]
        refine facesState_congr ?_ ?_ ?_ ?_
          (fun i t ht => by simpa [Fin.snoc_castSucc] using ht)
          (fun _ _ h' => h')
          (fun i j hij => by simpa [Fin.castSucc_ne_last] using hij) h4
        · omega
        · funext t; by_cases ht : t = t₀ <;> simp [ht]; omega
        · funext i
          simp [Fin.snoc_castSucc]
        · funext j; by_cases hj : j = j₀ <;> simp [hj]; omega
      | b2c1 ws =>
        refine ⟨fun ht => by simp [S5Op.isW] at ht, fun _ j₀ t₀ hjt => ?_⟩
        have h1 := facesState_add_white_leaf h j₀ t₀ hjt
        have h2 := facesState_add_black_leaf h1 (Fin.last nb) t₀ (by simp)
        have h3 := (ih.2 ws (by simp [s5OpNodes] at hn; omega) h2).1 hv (Fin.last nb) t₀ (by simp)
        have h4 := facesState_trim_last_W h3
        have h5 := facesState_trim_last_C h4
        have hbe : (2 + s5OpsDBW ws) ::ₘ (b_ext + s5OpsBExt ws) =
            b_ext + ((2 + s5OpsDBW ws) ::ₘ s5OpsBExt ws) := by rw [Multiset.add_cons]
        have hce : (1 : ℕ) ::ₘ (c_ext + s5OpsCExt ws) =
            c_ext + (1 ::ₘ s5OpsCExt ws) := by rw [Multiset.add_cons]
        have h2_eq : 1 + 1 + s5OpsDBW ws = 2 + s5OpsDBW ws := by omega
        simp only [Fin.snoc_last, Function.update_self, h2_eq, hbe, hce] at h5
        simp only [s5OpDAdd, s5OpDS, s5OpDF, s5OpDBC, s5OpBExt, s5OpCExt]
        refine facesState_congr ?_ ?_ ?_ ?_
          (fun i t ht => by simpa [Fin.snoc_castSucc] using ht)
          (fun j t ht => by simpa [Fin.snoc_castSucc] using ht)
          (fun i j hij => by simpa [Fin.castSucc_ne_last] using hij) h5
        · omega
        · funext t; by_cases ht : t = t₀ <;> simp [ht]; omega
        · funext i
          simp [Fin.snoc_castSucc]
        · funext j; simp [Fin.snoc_castSucc]
    refine ⟨hstep_op, ?_⟩
    intro L
    induction L with
    | nil =>
      intro r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext _ h
      refine ⟨fun _ i₀ t₀ _ => ?_, fun _ j₀ t₀ _ => ?_⟩
      · simpa [s5OpsDAdd, s5OpsDS, s5OpsDF, s5OpsDBW, s5OpsBExt, s5OpsCExt] using h
      · simpa [s5OpsDAdd, s5OpsDS, s5OpsDF, s5OpsDBC, s5OpsBExt, s5OpsCExt] using h
    | cons op rest ihr =>
      intro r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext hn h
      refine ⟨fun hv i₀ t₀ hit => ?_, fun hv j₀ t₀ hjt => ?_⟩
      · have h1 := (hstep_op op (by simp [s5OpsNodes] at hn; omega) hv.2.1 h).1 hv.1 i₀ t₀ hit
        have h2 := (ihr (by simp [s5OpsNodes] at hn; omega) h1).1 hv.2.2 i₀ t₀ hit
        have hF : Function.update (Function.update F t₀ (F t₀ + s5OpDF op)) t₀
            (Function.update F t₀ (F t₀ + s5OpDF op) t₀ + s5OpsDF rest) =
            Function.update F t₀ (F t₀ + (s5OpDF op + s5OpsDF rest)) := by
          funext t; by_cases ht : t = t₀ <;> simp [ht]; omega
        have hbw : Function.update (Function.update bw i₀ (bw i₀ + s5OpDBW op)) i₀
            (Function.update bw i₀ (bw i₀ + s5OpDBW op) i₀ + s5OpsDBW rest) =
            Function.update bw i₀ (bw i₀ + (s5OpDBW op + s5OpsDBW rest)) := by
          funext i; by_cases hi : i = i₀ <;> simp [hi]; omega
        simp only [s5OpsDAdd, s5OpsDS, s5OpsDF, s5OpsDBW, s5OpsBExt, s5OpsCExt]
        simp only [add_assoc] at h2 ⊢
        exact facesState_congr (by omega) hF hbw rfl
          (fun _ _ h' => h') (fun _ _ h' => h') (fun _ _ h' => h') h2
      · have h1 := (hstep_op op (by simp [s5OpsNodes] at hn; omega) hv.2.1 h).2 hv.1 j₀ t₀ hjt
        have h2 := (ihr (by simp [s5OpsNodes] at hn; omega) h1).2 hv.2.2 j₀ t₀ hjt
        have hF : Function.update (Function.update F t₀ (F t₀ + s5OpDF op)) t₀
            (Function.update F t₀ (F t₀ + s5OpDF op) t₀ + s5OpsDF rest) =
            Function.update F t₀ (F t₀ + (s5OpDF op + s5OpsDF rest)) := by
          funext t; by_cases ht : t = t₀ <;> simp [ht]; omega
        have hbc : Function.update (Function.update bc j₀ (bc j₀ + s5OpDBC op)) j₀
            (Function.update bc j₀ (bc j₀ + s5OpDBC op) j₀ + s5OpsDBC rest) =
            Function.update bc j₀ (bc j₀ + (s5OpDBC op + s5OpsDBC rest)) := by
          funext j; by_cases hj : j = j₀ <;> simp [hj]; omega
        simp only [s5OpsDAdd, s5OpsDS, s5OpsDF, s5OpsDBC, s5OpsBExt, s5OpsCExt]
        simp only [add_assoc] at h2 ⊢
        exact facesState_congr (by omega) hF rfl hbc
          (fun _ _ h' => h') (fun _ _ h' => h') (fun _ _ h' => h') h2


private lemma facesState_apply_s5W_placed :
    ∀ (ops : List (S5Op × Fin 3)) {d s nb nc : ℕ} {F : Fin 3 → ℕ}
      {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
      {wTouch : Fin nb → Fin 3 → Prop} {cTouch : Fin nc → Fin 3 → Prop}
      {adj : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ} (i₀ : Fin nb),
      HasFacesState 3 d s nb nc F bw bc wTouch cTouch adj b_ext c_ext →
      (∀ p ∈ ops, p.1.isW = true ∧ s5OpValid p.1 ∧ wTouch i₀ p.2) →
      HasFacesState 3 (d + s5OpsDAdd (ops.map Prod.fst))
        (s + s5OpsDS (ops.map Prod.fst)) nb nc
        (fun t => F t + (ops.map (fun p => if p.2 = t then s5OpDF p.1 else 0)).sum)
        (Function.update bw i₀ (bw i₀ + s5OpsDBW (ops.map Prod.fst))) bc
        wTouch cTouch adj
        (b_ext + s5OpsBExt (ops.map Prod.fst))
        (c_ext + s5OpsCExt (ops.map Prod.fst))
  | [], _, _, _, _, F, bw, bc, _, _, _, _, _, i₀, h, _ => by
    simpa [s5OpsDAdd, s5OpsDS, s5OpsDBW, s5OpsBExt, s5OpsCExt] using h
  | (op, t₀) :: rest, d, s, nb, nc, F, bw, bc, wTouch, cTouch, adj, b_ext, c_ext, i₀, h, hv => by
    have hh := hv (op, t₀) (by simp)
    have h1 := ((facesState_apply_s5Op_rec (s5OpNodes op)).1 op le_rfl hh.2.1 h).1 hh.1 i₀ t₀ hh.2.2
    have h2 := facesState_apply_s5W_placed rest i₀ h1 (fun p hp => hv p (by simp [hp]))
    have hF : (fun t => Function.update F t₀ (F t₀ + s5OpDF op) t +
        (rest.map (fun p => if p.2 = t then s5OpDF p.1 else 0)).sum) =
        (fun t => F t + ((if t₀ = t then s5OpDF op else 0) +
          (rest.map (fun p => if p.2 = t then s5OpDF p.1 else 0)).sum)) := by
      funext t; by_cases ht : t = t₀
      · subst ht; simp; omega
      · have hne : t₀ ≠ t := Ne.symm ht; simp [ht, hne]
    have hbw : Function.update (Function.update bw i₀ (bw i₀ + s5OpDBW op)) i₀
        (Function.update bw i₀ (bw i₀ + s5OpDBW op) i₀ + s5OpsDBW (rest.map Prod.fst)) =
        Function.update bw i₀ (bw i₀ + (s5OpDBW op + s5OpsDBW (rest.map Prod.fst))) := by
      funext i; by_cases hi : i = i₀ <;> simp [hi]; omega
    simp only [List.map_cons, List.sum_cons, s5OpsDAdd, s5OpsDS, s5OpsDBW, s5OpsBExt, s5OpsCExt]
    simp only [add_assoc] at h2 ⊢
    exact facesState_congr (by omega) hF hbw rfl
      (fun _ _ h' => h') (fun _ _ h' => h') (fun _ _ h' => h') h2


private lemma facesState_apply_s5C_placed :
    ∀ (ops : List (S5Op × Fin 3)) {d s nb nc : ℕ} {F : Fin 3 → ℕ}
      {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
      {wTouch : Fin nb → Fin 3 → Prop} {cTouch : Fin nc → Fin 3 → Prop}
      {adj : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ} (j₀ : Fin nc),
      HasFacesState 3 d s nb nc F bw bc wTouch cTouch adj b_ext c_ext →
      (∀ p ∈ ops, p.1.isW = false ∧ s5OpValid p.1 ∧ cTouch j₀ p.2) →
      HasFacesState 3 (d + s5OpsDAdd (ops.map Prod.fst))
        (s + s5OpsDS (ops.map Prod.fst)) nb nc
        (fun t => F t + (ops.map (fun p => if p.2 = t then s5OpDF p.1 else 0)).sum)
        bw (Function.update bc j₀ (bc j₀ + s5OpsDBC (ops.map Prod.fst)))
        wTouch cTouch adj
        (b_ext + s5OpsBExt (ops.map Prod.fst))
        (c_ext + s5OpsCExt (ops.map Prod.fst))
  | [], _, _, _, _, F, bw, bc, _, _, _, _, _, j₀, h, _ => by
    simpa [s5OpsDAdd, s5OpsDS, s5OpsDBC, s5OpsBExt, s5OpsCExt] using h
  | (op, t₀) :: rest, d, s, nb, nc, F, bw, bc, wTouch, cTouch, adj, b_ext, c_ext, j₀, h, hv => by
    have hh := hv (op, t₀) (by simp)
    have h1 := ((facesState_apply_s5Op_rec (s5OpNodes op)).1 op le_rfl hh.2.1 h).2 hh.1 j₀ t₀ hh.2.2
    have h2 := facesState_apply_s5C_placed rest j₀ h1 (fun p hp => hv p (by simp [hp]))
    have hF : (fun t => Function.update F t₀ (F t₀ + s5OpDF op) t +
        (rest.map (fun p => if p.2 = t then s5OpDF p.1 else 0)).sum) =
        (fun t => F t + ((if t₀ = t then s5OpDF op else 0) +
          (rest.map (fun p => if p.2 = t then s5OpDF p.1 else 0)).sum)) := by
      funext t; by_cases ht : t = t₀
      · subst ht; simp; omega
      · have hne : t₀ ≠ t := Ne.symm ht; simp [ht, hne]
    have hbc : Function.update (Function.update bc j₀ (bc j₀ + s5OpDBC op)) j₀
        (Function.update bc j₀ (bc j₀ + s5OpDBC op) j₀ + s5OpsDBC (rest.map Prod.fst)) =
        Function.update bc j₀ (bc j₀ + (s5OpDBC op + s5OpsDBC (rest.map Prod.fst))) := by
      funext j; by_cases hj : j = j₀ <;> simp [hj]; omega
    simp only [List.map_cons, List.sum_cons, s5OpsDAdd, s5OpsDS, s5OpsDBC, s5OpsBExt, s5OpsCExt]
    simp only [add_assoc] at h2 ⊢
    exact facesState_congr (by omega) hF rfl hbc
      (fun _ _ h' => h') (fun _ _ h' => h') (fun _ _ h' => h') h2

/-! ##### Section 5.2: Stage 1 (`b_cur`-Based `attach_first`) & Branch 4 (`looped_12_pair`) -/


private structure S5Item where
  deg : ℕ
  ops : List S5Op

private noncomputable instance instDecEqS5Item : DecidableEq S5Item := Classical.decEq S5Item

private def S5Item.valid (side : Bool) (it : S5Item) : Prop :=
  2 ≤ it.deg ∧ s5OpsValid side it.ops


private def S5Item.dF (it : S5Item) : ℕ := s5OpsDF it.ops

private def S5Item.ds (it : S5Item) : ℕ := s5OpsDS it.ops

private def S5Item.dbw (it : S5Item) : ℕ := s5OpsDBW it.ops

private def S5Item.dbc (it : S5Item) : ℕ := s5OpsDBC it.ops

private def S5Item.dAdd (it : S5Item) : ℕ := s5OpsDAdd it.ops

private def S5Item.bExt (it : S5Item) : Multiset ℕ := s5OpsBExt it.ops

private def S5Item.cExt (it : S5Item) : Multiset ℕ := s5OpsCExt it.ops


private def s5ItemsDF (L : List S5Item) : ℕ := (L.map S5Item.dF).sum

private def s5ItemsDS (L : List S5Item) : ℕ := (L.map S5Item.ds).sum

private def s5ItemsBExt (L : List S5Item) : Multiset ℕ := (L.map S5Item.bExt).sum

private def s5ItemsCExt (L : List S5Item) : Multiset ℕ := (L.map S5Item.cExt).sum

private def s5ItemsWMs (L : List S5Item) : Multiset ℕ := (L.map (fun it => it.deg + it.dbw) : Multiset ℕ)

private def s5ItemsCMs (L : List S5Item) : Multiset ℕ := (L.map (fun it => it.deg + it.dbc) : Multiset ℕ)


private def s5InsertItem (x : S5Item) : List S5Item → List S5Item
  | [] => [x]
  | hd :: tl =>
    if x.deg > hd.deg ∨ (x.deg = hd.deg ∧ x.dF ≥ hd.dF) then x :: hd :: tl
    else hd :: s5InsertItem x tl


private def s5SortItems : List S5Item → List S5Item
  | [] => []
  | x :: rest => s5InsertItem x (s5SortItems rest)


private lemma s5InsertItem_props (x : S5Item) (L : List S5Item)
    (hpw : List.Pairwise (fun a b => a.deg ≥ b.deg) L) :
    (s5InsertItem x L).length = L.length + 1 ∧
    ((s5InsertItem x L : Multiset S5Item) = x ::ₘ (L : Multiset S5Item)) ∧
    List.Pairwise (fun a b => a.deg ≥ b.deg) (s5InsertItem x L) := by
  induction L with
  | nil => simp [s5InsertItem]
  | cons hd tl ih =>
    rcases ih (List.pairwise_cons.mp hpw).2 with ⟨hl, hms, hpw'⟩
    have hhd := (List.pairwise_cons.mp hpw).1
    simp only [s5InsertItem]
    split_ifs with h
    · refine ⟨by simp, by simp, List.pairwise_cons.mpr ⟨?_, hpw⟩⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hzt
      · omega
      · have := hhd z hzt; omega
    · refine ⟨by simp [hl], ?_, List.pairwise_cons.mpr ⟨?_, hpw'⟩⟩
      · simp only [← Multiset.cons_coe, hms, Multiset.cons_swap]
      · intro z hz
        have hm : z ∈ (s5InsertItem x tl : Multiset S5Item) := Multiset.mem_coe.mpr hz
        rw [hms] at hm
        rcases Multiset.mem_cons.mp hm with rfl | hzt
        · omega
        · exact hhd z (Multiset.mem_coe.mp hzt)


private lemma s5SortItems_props (L : List S5Item) :
    (s5SortItems L).length = L.length ∧
    ((s5SortItems L : Multiset S5Item) = (L : Multiset S5Item)) ∧
    List.Pairwise (fun a b => a.deg ≥ b.deg) (s5SortItems L) := by
  induction L with
  | nil => simp [s5SortItems]
  | cons x rest ih =>
    rcases ih with ⟨hl, hms, hpw⟩
    rcases s5InsertItem_props x (s5SortItems rest) hpw with ⟨hl', hms', hpw'⟩
    refine ⟨by simp [s5SortItems, hl', hl], ?_, hpw'⟩
    simp only [s5SortItems, hms', hms, Multiset.cons_coe]


private def listPopAt {α : Type*} (L : List α) (j : ℕ) : List α :=
  L.take j ++ L.drop (j + 1)


private lemma listPopAt_props {α : Type*} (L : List α) {j : ℕ} (hj : j < L.length) :
    (listPopAt L j).length = L.length - 1 ∧
    ((L[j] :: listPopAt L j : List α) : Multiset α) = (L : Multiset α) := by
  have hsplit : L = L.take j ++ L[j] :: L.drop (j + 1) := by
    have h1 : L.drop j = L[j] :: L.drop (j + 1) := List.drop_eq_getElem_cons hj
    rw [← h1, List.take_append_drop]
  refine ⟨?_, ?_⟩
  · simp [listPopAt]; omega
  · conv_rhs => rw [hsplit]
    simp only [listPopAt, ← Multiset.cons_coe, ← Multiset.coe_add, Multiset.add_cons]


private lemma list_set_pop_ms {α : Type*} (L : List α) {jh jp : ℕ} (hjh : jh < L.length)
    (hjp : jp < L.length) (hne : jp ≠ jh) (x' : α) :
    let Lrep := L.set jh x'
    let Lpop := listPopAt Lrep jp
    Lpop.length = L.length - 1 ∧
    ((L[jp]'hjp) ::ₘ (L[jh]'hjh) ::ₘ (Lpop : Multiset α)) = (x' ::ₘ (L : Multiset α)) := by
  dsimp only
  have hrep_len : (L.set jh x').length = L.length := by simp
  have hrep_jp : (L.set jh x')[jp]'(by omega) = L[jp]'hjp := List.getElem_set_ne (Ne.symm hne) (by omega)
  rcases listPopAt_props (L.set jh x') (j := jp) (by omega) with ⟨hpl, hpms⟩
  have hrep_ms : ((L[jh]'hjh) ::ₘ ((L.set jh x') : Multiset α)) = (x' ::ₘ (L : Multiset α)) := by
    have h1 : L = L.take jh ++ (L[jh]'hjh) :: L.drop (jh + 1) := by
      rw [← List.drop_eq_getElem_cons hjh, List.take_append_drop]
    have h2 : L.set jh x' = L.take jh ++ x' :: L.drop (jh + 1) := List.set_eq_take_cons_drop _ hjh
    conv_lhs => rw [h2]
    conv_rhs => rw [h1]
    simp only [← Multiset.cons_coe, ← Multiset.coe_add, Multiset.add_cons]
    exact Multiset.cons_swap _ _ _
  refine ⟨by omega, ?_⟩
  have h1 : ((L[jp]'hjp) ::ₘ (listPopAt (L.set jh x') jp : Multiset α)) =
      ((L.set jh x') : Multiset α) := by
    rw [← hrep_jp]; simpa [← Multiset.cons_coe] using hpms
  calc (L[jp]'hjp) ::ₘ (L[jh]'hjh) ::ₘ (listPopAt (L.set jh x') jp : Multiset α)
      = (L[jh]'hjh) ::ₘ (L[jp]'hjp) ::ₘ (listPopAt (L.set jh x') jp : Multiset α) := Multiset.cons_swap _ _ _
    _ = (L[jh]'hjh) ::ₘ ((L.set jh x') : Multiset α) := by rw [h1]
    _ = x' ::ₘ (L : Multiset α) := hrep_ms


private lemma list_pairwise_ge_getElem {α : Type*} {r : α → α → Prop} {L : List α}
    (hpw : List.Pairwise r L) {i j : ℕ} (hij : i < j) (hj : j < L.length) :
    r (L[i]'(by omega)) (L[j]'hj) :=
  List.pairwise_iff_getElem.mp hpw i j (by omega) hj hij


private def s5DcapInt (b_cur c_in : List S5Item) : ℕ :=
  ((b_cur.tail.zip c_in.tail).map (fun p => min (p.1.deg - 2) (p.2.deg - 2))).sum


private def s5DcapAll (b_cur c_in : List S5Item) : ℕ :=
  min ((b_cur.headD ⟨3, []⟩).deg - 3) ((c_in.headD ⟨3, []⟩).deg - 3) + s5DcapInt b_cur c_in


private def s5EndCap (b_cur c_in : List S5Item) : ℕ :=
  let eb0 := (b_cur.headD ⟨3, []⟩).deg - 3
  let ec0 := (c_in.headD ⟨3, []⟩).deg - 3
  let max_ec := ((b_cur.tail.zip c_in.tail).map (fun p => p.2.deg - p.1.deg)).foldr max 0
  let max_eb := ((b_cur.tail.zip c_in.tail).map (fun p => p.1.deg - p.2.deg)).foldr max 0
  min eb0 max_ec + min ec0 max_eb


private lemma list_sum_sub2_items (L : List S5Item) (h2 : ∀ it ∈ L, 2 ≤ it.deg) :
    (L.map (fun it => it.deg - 2)).sum + 2 * L.length = (L.map S5Item.deg).sum := by
  induction L with
  | nil => simp
  | cons u us ih =>
    have hu := h2 u (by simp); have hr := ih (fun z hz => h2 z (by simp [hz]))
    simp only [List.map_cons, List.sum_cons, List.length_cons]; omega


private lemma list_foldr_max_ge :
    ∀ (L : List ℕ), (∀ x ∈ L, x ≤ L.foldr max 0) ∧ (L = [] ∨ L.foldr max 0 ∈ L)
  | [] => ⟨by simp, Or.inl rfl⟩
  | a :: rest => by
    rcases list_foldr_max_ge rest with ⟨h1, h2⟩
    refine ⟨fun x hx => ?_, Or.inr ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hxr
      · simp
      · exact le_trans (h1 x hxr) (le_max_right _ _)
    · simp only [List.foldr_cons]
      by_cases h : a ≥ rest.foldr max 0
      · rw [max_eq_left h]; simp
      · rw [max_eq_right (le_of_not_ge h)]
        rcases h2 with rfl | hm
        · simp at h
        · exact List.mem_cons_of_mem _ hm


private lemma facesState_apply_s5W_prefix :
    ∀ (k : ℕ) {d s nb nc : ℕ} (_ : k ≤ nb) {F : Fin 3 → ℕ}
      {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
      {wTouch : Fin nb → Fin 3 → Prop} {cTouch : Fin nc → Fin 3 → Prop}
      {adj : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ}
      (wOps : Fin nb → List (S5Op × Fin 3)),
      HasFacesState 3 d s nb nc F bw bc wTouch cTouch adj b_ext c_ext →
      (∀ i : Fin nb, i.val < k → ∀ p ∈ wOps i, p.1.isW = true ∧ s5OpValid p.1 ∧ wTouch i p.2) →
      HasFacesState 3
        (d + ∑ i ∈ Finset.univ.filter (fun i : Fin nb => i.val < k), s5OpsDAdd ((wOps i).map Prod.fst))
        (s + ∑ i ∈ Finset.univ.filter (fun i : Fin nb => i.val < k), s5OpsDS ((wOps i).map Prod.fst))
        nb nc
        (fun t => F t + ∑ i ∈ Finset.univ.filter (fun i : Fin nb => i.val < k),
          ((wOps i).map (fun p => if p.2 = t then s5OpDF p.1 else 0)).sum)
        (fun i => bw i + if i.val < k then s5OpsDBW ((wOps i).map Prod.fst) else 0) bc
        wTouch cTouch adj
        (b_ext + ∑ i ∈ Finset.univ.filter (fun i : Fin nb => i.val < k), s5OpsBExt ((wOps i).map Prod.fst))
        (c_ext + ∑ i ∈ Finset.univ.filter (fun i : Fin nb => i.val < k), s5OpsCExt ((wOps i).map Prod.fst))
  | 0, _, _, nb, _, _, F, bw, bc, _, _, _, _, _, wOps, h, _ => by
    have hemp : Finset.univ.filter (fun i : Fin nb => i.val < 0) = ∅ := by ext i; simp
    simpa [hemp] using h
  | k + 1, d, s, nb, nc, hk, F, bw, bc, wTouch, cTouch, adj, b_ext, c_ext, wOps, h, hv => by
    have hprev := facesState_apply_s5W_prefix k (by omega) wOps h
      (fun i hi => hv i (by omega))
    let ik : Fin nb := ⟨k, by omega⟩
    have hstep := facesState_apply_s5W_placed (wOps ik) ik hprev (hv ik (by simp [ik]))
    have hflt : Finset.univ.filter (fun i : Fin nb => i.val < k + 1) =
        insert ik (Finset.univ.filter (fun i : Fin nb => i.val < k)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, ik]; omega
    have hnotmem : ik ∉ Finset.univ.filter (fun i : Fin nb => i.val < k) := by
      simp [ik]
    have hbw : Function.update (fun i : Fin nb => bw i + if i.val < k then s5OpsDBW ((wOps i).map Prod.fst) else 0)
        ik ((bw ik + if ik.val < k then s5OpsDBW ((wOps ik).map Prod.fst) else 0) +
          s5OpsDBW ((wOps ik).map Prod.fst)) =
        fun i : Fin nb => bw i + if i.val < k + 1 then s5OpsDBW ((wOps i).map Prod.fst) else 0 := by
      funext i
      by_cases hi : i = ik
      · subst hi; simp [ik]
      · have hne : i.val ≠ k := fun heq => hi (Fin.ext heq)
        rw [Function.update_of_ne hi]
        split_ifs <;> first | rfl | omega
    have hF : (fun t => (F t + ∑ i ∈ Finset.univ.filter (fun i : Fin nb => i.val < k),
          ((wOps i).map (fun p => if p.2 = t then s5OpDF p.1 else 0)).sum) +
          ((wOps ik).map (fun p => if p.2 = t then s5OpDF p.1 else 0)).sum) =
        (fun t => F t + ∑ i ∈ Finset.univ.filter (fun i : Fin nb => i.val < k + 1),
          ((wOps i).map (fun p => if p.2 = t then s5OpDF p.1 else 0)).sum) := by
      funext t; rw [hflt, Finset.sum_insert hnotmem]; omega
    have hs_eq : (s + ∑ i ∈ Finset.univ.filter (fun i : Fin nb => i.val < k),
        s5OpsDS ((wOps i).map Prod.fst)) + s5OpsDS ((wOps ik).map Prod.fst) =
        s + ∑ i ∈ Finset.univ.filter (fun i : Fin nb => i.val < k + 1),
        s5OpsDS ((wOps i).map Prod.fst) := by
      rw [hflt, Finset.sum_insert hnotmem]; omega
    have hb_eq : (b_ext + ∑ i ∈ Finset.univ.filter (fun i : Fin nb => i.val < k),
        s5OpsBExt ((wOps i).map Prod.fst)) + s5OpsBExt ((wOps ik).map Prod.fst) =
        b_ext + ∑ i ∈ Finset.univ.filter (fun i : Fin nb => i.val < k + 1),
        s5OpsBExt ((wOps i).map Prod.fst) := by
      rw [hflt, Finset.sum_insert hnotmem]; abel
    have hc_eq : (c_ext + ∑ i ∈ Finset.univ.filter (fun i : Fin nb => i.val < k),
        s5OpsCExt ((wOps i).map Prod.fst)) + s5OpsCExt ((wOps ik).map Prod.fst) =
        c_ext + ∑ i ∈ Finset.univ.filter (fun i : Fin nb => i.val < k + 1),
        s5OpsCExt ((wOps i).map Prod.fst) := by
      rw [hflt, Finset.sum_insert hnotmem]; abel
    rw [hs_eq, hb_eq, hc_eq] at hstep
    refine facesState_congr ?_ hF hbw rfl
      (fun _ _ h' => h') (fun _ _ h' => h') (fun _ _ h' => h') hstep
    rw [hflt, Finset.sum_insert hnotmem]; omega


private lemma facesState_apply_s5W_all {d s nb nc : ℕ} {F : Fin 3 → ℕ}
    {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
    {wTouch : Fin nb → Fin 3 → Prop} {cTouch : Fin nc → Fin 3 → Prop}
    {adj : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ}
    (wOps : Fin nb → List (S5Op × Fin 3))
    (h : HasFacesState 3 d s nb nc F bw bc wTouch cTouch adj b_ext c_ext)
    (hv : ∀ i : Fin nb, ∀ p ∈ wOps i, p.1.isW = true ∧ s5OpValid p.1 ∧ wTouch i p.2) :
    HasFacesState 3
      (d + ∑ i : Fin nb, s5OpsDAdd ((wOps i).map Prod.fst))
      (s + ∑ i : Fin nb, s5OpsDS ((wOps i).map Prod.fst))
      nb nc
      (fun t => F t + ∑ i : Fin nb, ((wOps i).map (fun p => if p.2 = t then s5OpDF p.1 else 0)).sum)
      (fun i => bw i + s5OpsDBW ((wOps i).map Prod.fst)) bc
      wTouch cTouch adj
      (b_ext + ∑ i : Fin nb, s5OpsBExt ((wOps i).map Prod.fst))
      (c_ext + ∑ i : Fin nb, s5OpsCExt ((wOps i).map Prod.fst)) := by
  have hall : Finset.univ.filter (fun i : Fin nb => i.val < nb) = Finset.univ := by
    ext i; simp
  have h1 := facesState_apply_s5W_prefix nb le_rfl wOps h (fun i _ => hv i)
  rw [hall] at h1
  exact facesState_congr rfl rfl (by funext i; simp [i.isLt]) rfl
    (fun _ _ h' => h') (fun _ _ h' => h') (fun _ _ h' => h') h1


private lemma facesState_apply_s5C_prefix :
    ∀ (k : ℕ) {d s nb nc : ℕ} (_ : k ≤ nc) {F : Fin 3 → ℕ}
      {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
      {wTouch : Fin nb → Fin 3 → Prop} {cTouch : Fin nc → Fin 3 → Prop}
      {adj : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ}
      (cOps : Fin nc → List (S5Op × Fin 3)),
      HasFacesState 3 d s nb nc F bw bc wTouch cTouch adj b_ext c_ext →
      (∀ j : Fin nc, j.val < k → ∀ p ∈ cOps j, p.1.isW = false ∧ s5OpValid p.1 ∧ cTouch j p.2) →
      HasFacesState 3
        (d + ∑ j ∈ Finset.univ.filter (fun j : Fin nc => j.val < k), s5OpsDAdd ((cOps j).map Prod.fst))
        (s + ∑ j ∈ Finset.univ.filter (fun j : Fin nc => j.val < k), s5OpsDS ((cOps j).map Prod.fst))
        nb nc
        (fun t => F t + ∑ j ∈ Finset.univ.filter (fun j : Fin nc => j.val < k),
          ((cOps j).map (fun p => if p.2 = t then s5OpDF p.1 else 0)).sum)
        bw (fun j => bc j + if j.val < k then s5OpsDBC ((cOps j).map Prod.fst) else 0)
        wTouch cTouch adj
        (b_ext + ∑ j ∈ Finset.univ.filter (fun j : Fin nc => j.val < k), s5OpsBExt ((cOps j).map Prod.fst))
        (c_ext + ∑ j ∈ Finset.univ.filter (fun j : Fin nc => j.val < k), s5OpsCExt ((cOps j).map Prod.fst))
  | 0, _, _, _, nc, _, F, bw, bc, _, _, _, _, _, cOps, h, _ => by
    have hemp : Finset.univ.filter (fun j : Fin nc => j.val < 0) = ∅ := by ext j; simp
    simpa [hemp] using h
  | k + 1, d, s, nb, nc, hk, F, bw, bc, wTouch, cTouch, adj, b_ext, c_ext, cOps, h, hv => by
    have hprev := facesState_apply_s5C_prefix k (by omega) cOps h
      (fun j hj => hv j (by omega))
    let jk : Fin nc := ⟨k, by omega⟩
    have hstep := facesState_apply_s5C_placed (cOps jk) jk hprev (hv jk (by simp [jk]))
    have hflt : Finset.univ.filter (fun j : Fin nc => j.val < k + 1) =
        insert jk (Finset.univ.filter (fun j : Fin nc => j.val < k)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, jk]; omega
    have hnotmem : jk ∉ Finset.univ.filter (fun j : Fin nc => j.val < k) := by simp [jk]
    have hbc : Function.update (fun j : Fin nc => bc j + if j.val < k then s5OpsDBC ((cOps j).map Prod.fst) else 0)
        jk ((bc jk + if jk.val < k then s5OpsDBC ((cOps jk).map Prod.fst) else 0) +
          s5OpsDBC ((cOps jk).map Prod.fst)) =
        fun j : Fin nc => bc j + if j.val < k + 1 then s5OpsDBC ((cOps j).map Prod.fst) else 0 := by
      funext j
      by_cases hj : j = jk
      · subst hj; simp [jk]
      · have hne : j.val ≠ k := fun heq => hj (Fin.ext heq)
        rw [Function.update_of_ne hj]
        split_ifs <;> first | rfl | omega
    have hF : (fun t => (F t + ∑ j ∈ Finset.univ.filter (fun j : Fin nc => j.val < k),
          ((cOps j).map (fun p => if p.2 = t then s5OpDF p.1 else 0)).sum) +
          ((cOps jk).map (fun p => if p.2 = t then s5OpDF p.1 else 0)).sum) =
        (fun t => F t + ∑ j ∈ Finset.univ.filter (fun j : Fin nc => j.val < k + 1),
          ((cOps j).map (fun p => if p.2 = t then s5OpDF p.1 else 0)).sum) := by
      funext t; rw [hflt, Finset.sum_insert hnotmem]; omega
    have hs_eq : (s + ∑ j ∈ Finset.univ.filter (fun j : Fin nc => j.val < k),
        s5OpsDS ((cOps j).map Prod.fst)) + s5OpsDS ((cOps jk).map Prod.fst) =
        s + ∑ j ∈ Finset.univ.filter (fun j : Fin nc => j.val < k + 1),
        s5OpsDS ((cOps j).map Prod.fst) := by
      rw [hflt, Finset.sum_insert hnotmem]; omega
    have hb_eq : (b_ext + ∑ j ∈ Finset.univ.filter (fun j : Fin nc => j.val < k),
        s5OpsBExt ((cOps j).map Prod.fst)) + s5OpsBExt ((cOps jk).map Prod.fst) =
        b_ext + ∑ j ∈ Finset.univ.filter (fun j : Fin nc => j.val < k + 1),
        s5OpsBExt ((cOps j).map Prod.fst) := by
      rw [hflt, Finset.sum_insert hnotmem]; abel
    have hc_eq : (c_ext + ∑ j ∈ Finset.univ.filter (fun j : Fin nc => j.val < k),
        s5OpsCExt ((cOps j).map Prod.fst)) + s5OpsCExt ((cOps jk).map Prod.fst) =
        c_ext + ∑ j ∈ Finset.univ.filter (fun j : Fin nc => j.val < k + 1),
        s5OpsCExt ((cOps j).map Prod.fst) := by
      rw [hflt, Finset.sum_insert hnotmem]; abel
    rw [hs_eq, hb_eq, hc_eq] at hstep
    refine facesState_congr ?_ hF rfl hbc
      (fun _ _ h' => h') (fun _ _ h' => h') (fun _ _ h' => h') hstep
    rw [hflt, Finset.sum_insert hnotmem]; omega


private lemma facesState_apply_s5C_all {d s nb nc : ℕ} {F : Fin 3 → ℕ}
    {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
    {wTouch : Fin nb → Fin 3 → Prop} {cTouch : Fin nc → Fin 3 → Prop}
    {adj : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ}
    (cOps : Fin nc → List (S5Op × Fin 3))
    (h : HasFacesState 3 d s nb nc F bw bc wTouch cTouch adj b_ext c_ext)
    (hv : ∀ j : Fin nc, ∀ p ∈ cOps j, p.1.isW = false ∧ s5OpValid p.1 ∧ cTouch j p.2) :
    HasFacesState 3
      (d + ∑ j : Fin nc, s5OpsDAdd ((cOps j).map Prod.fst))
      (s + ∑ j : Fin nc, s5OpsDS ((cOps j).map Prod.fst))
      nb nc
      (fun t => F t + ∑ j : Fin nc, ((cOps j).map (fun p => if p.2 = t then s5OpDF p.1 else 0)).sum)
      bw (fun j => bc j + s5OpsDBC ((cOps j).map Prod.fst))
      wTouch cTouch adj
      (b_ext + ∑ j : Fin nc, s5OpsBExt ((cOps j).map Prod.fst))
      (c_ext + ∑ j : Fin nc, s5OpsCExt ((cOps j).map Prod.fst)) := by
  have hall : Finset.univ.filter (fun j : Fin nc => j.val < nc) = Finset.univ := by
    ext j; simp
  have h1 := facesState_apply_s5C_prefix nc le_rfl cOps h (fun j _ => hv j)
  rw [hall] at h1
  exact facesState_congr rfl rfl rfl (by funext j; simp [j.isLt])
    (fun _ _ h' => h') (fun _ _ h' => h') (fun _ _ h' => h') h1


private def s5ThetaAdj (l₁ l₂ l₃ M : ℕ) (i j : Fin M) : Prop :=
  (1 ≤ i.val ∧ i = j) ∨
  ((l₁ = 1 ∨ l₂ = 1 ∨ l₃ = 1) ∧ i.val = 0 ∧ j.val = 0) ∨
  (2 ≤ l₁ ∧ ((i.val = 0 ∧ j.val = 1) ∨ (i.val = l₁ - 1 ∧ j.val = 0))) ∨
  (2 ≤ l₂ ∧ ((i.val = 0 ∧ j.val = l₁) ∨ (i.val = l₁ + l₂ - 2 ∧ j.val = 0))) ∨
  (2 ≤ l₃ ∧ ((i.val = 0 ∧ j.val = l₁ + l₂ - 1) ∨ (i.val = M - 1 ∧ j.val = 0))) ∨
  (∃ m, m + 1 < l₁ - 1 ∧ i.val = 1 + m ∧ j.val = 1 + m + 1) ∨
  (∃ m, m + 1 < l₂ - 1 ∧ i.val = l₁ + m ∧ j.val = l₁ + m + 1) ∨
  (∃ m, m + 1 < l₃ - 1 ∧ i.val = l₁ + l₂ - 1 + m ∧ j.val = l₁ + l₂ - 1 + m + 1)


private def s5ThetaTouch (l₁ l₂ : ℕ) {M : ℕ} (i : Fin M) (t : Fin 3) : Prop :=
  i.val = 0 ∨
    (i.val < l₁ ∧ (t.val = 0 ∨ t.val = 1)) ∨
    (l₁ ≤ i.val ∧ i.val < l₁ + l₂ - 1 ∧ (t.val = 1 ∨ t.val = 2)) ∨
    (l₁ + l₂ - 1 ≤ i.val ∧ (t.val = 2 ∨ t.val = 0))


private lemma s5Placed_df_sum3 (ops : List (S5Op × Fin 3)) :
    (ops.map (fun p => if p.2 = (0 : Fin 3) then s5OpDF p.1 else 0)).sum +
    (ops.map (fun p => if p.2 = (1 : Fin 3) then s5OpDF p.1 else 0)).sum +
    (ops.map (fun p => if p.2 = (2 : Fin 3) then s5OpDF p.1 else 0)).sum =
    s5OpsDF (ops.map Prod.fst) := by
  induction ops with
  | nil => simp [s5OpsDF]
  | cons p rest ih =>
    rcases p with ⟨op, t⟩
    simp only [List.map_cons, List.sum_cons, s5OpsDF]
    fin_cases t <;> simp <;> omega


private lemma s5_thetaWB_finish {d l₁ l₂ l₃ M p q t m0 m1 m2 c1 : ℕ}
    (hl₁ : 1 ≤ l₁) (hl₂ : 1 ≤ l₂) (hl₃ : 1 ≤ l₃) (hM : M = l₁ + l₂ + l₃ - 2)
    (b_fn c_fn : Fin M → S5Item)
    (hb_val : ∀ i, (b_fn i).valid true) (hc_val : ∀ j, (c_fn j).valid false)
    (dg : Fin M → Fin M → ℕ)
    (hdg : ∀ i j, 0 < dg i j → s5ThetaAdj l₁ l₂ l₃ M i j)
    (eb ec : Fin M → ℕ)
    (hbw_eq : ∀ i : Fin M, (if i.val = 0 then 3 else 2) + (∑ j, dg i j) + eb i = (b_fn i).deg)
    (hbc_eq : ∀ j : Fin M, (if j.val = 0 then 3 else 2) + (∑ i, dg i j) + ec j = (c_fn j).deg)
    (wOps cOps : Fin M → List (S5Op × Fin 3))
    (hw_ops : ∀ i, (wOps i).map Prod.fst = (b_fn i).ops)
    (hc_ops : ∀ j, (cOps j).map Prod.fst = (c_fn j).ops)
    (hw_t : ∀ i, ∀ op ∈ wOps i, s5ThetaTouch l₁ l₂ i op.2)
    (hc_t : ∀ j, ∀ op ∈ cOps j, s5ThetaTouch l₁ l₂ j op.2)
    {C0 C1 C2 : Multiset ℕ}
    (hC0pos : ∀ y ∈ C0, 1 ≤ y) (hC1pos : ∀ y ∈ C1, 1 ≤ y) (hC2pos : ∀ y ∈ C2, 1 ≤ y)
    (hS0 : C0.sum ≤ m0) (hS1 : C1.sum ≤ m1) (hS2 : C2.sum ≤ m2)
    (hF0 : (l₁ + l₃ - 1) +
      (∑ i : Fin M, ((wOps i).map (fun z => if z.2 = 0 then s5OpDF z.1 else 0)).sum) +
      (∑ j : Fin M, ((cOps j).map (fun z => if z.2 = 0 then s5OpDF z.1 else 0)).sum) + m0 = t)
    (hF1 : (l₁ + l₂ - 1) +
      (∑ i : Fin M, ((wOps i).map (fun z => if z.2 = 1 then s5OpDF z.1 else 0)).sum) +
      (∑ j : Fin M, ((cOps j).map (fun z => if z.2 = 1 then s5OpDF z.1 else 0)).sum) + m1 = p)
    (hF2 : (l₂ + l₃ - 1) +
      (∑ i : Fin M, ((wOps i).map (fun z => if z.2 = 2 then s5OpDF z.1 else 0)).sum) +
      (∑ j : Fin M, ((cOps j).map (fun z => if z.2 = 2 then s5OpDF z.1 else 0)).sum) + m2 = q)
    (hsum_b : (∑ i : Fin M, eb i) = C0.card + C1.card + C2.card + c1)
    (hsum_c : (∑ j : Fin M, ec j) + c1 = (m0 - C0.sum) + (m1 - C1.sum) + (m2 - C2.sum))
    (hb1 : (∑ i ∈ Finset.univ.filter (fun i : Fin M => 1 ≤ i.val ∧ i.val < l₁), eb i) + C2.card ≤
      ∑ i : Fin M, eb i)
    (hb2 : (∑ i ∈ Finset.univ.filter (fun i : Fin M => l₁ ≤ i.val ∧ i.val < l₁ + l₂ - 1), eb i) +
      C0.card ≤ ∑ i : Fin M, eb i)
    (hb3 : (∑ i ∈ Finset.univ.filter (fun i : Fin M => l₁ + l₂ - 1 ≤ i.val), eb i) + C1.card ≤
      ∑ i : Fin M, eb i)
    (hc1 : (∑ j ∈ Finset.univ.filter (fun j : Fin M => 1 ≤ j.val ∧ j.val < l₁), ec j) ≤
      (m0 - C0.sum) + (m1 - C1.sum))
    (hc2 : (∑ j ∈ Finset.univ.filter (fun j : Fin M => l₁ ≤ j.val ∧ j.val < l₁ + l₂ - 1), ec j) ≤
      (m1 - C1.sum) + (m2 - C2.sum))
    (hc3 : (∑ j ∈ Finset.univ.filter (fun j : Fin M => l₁ + l₂ - 1 ≤ j.val), ec j) ≤
      (m2 - C2.sum) + (m0 - C0.sum))
    (hbc1 : (∑ i ∈ Finset.univ.filter (fun i : Fin M => 1 ≤ i.val ∧ i.val < l₁), eb i) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin M => 1 ≤ j.val ∧ j.val < l₁), ec j) ≤
      (m0 - (C0.sum - C0.card)) + (m1 - (C1.sum - C1.card)))
    (hbc2 : (∑ i ∈ Finset.univ.filter (fun i : Fin M => l₁ ≤ i.val ∧ i.val < l₁ + l₂ - 1), eb i) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin M => l₁ ≤ j.val ∧ j.val < l₁ + l₂ - 1), ec j) ≤
      (m1 - (C1.sum - C1.card)) + (m2 - (C2.sum - C2.card)))
    (hbc3 : (∑ i ∈ Finset.univ.filter (fun i : Fin M => l₁ + l₂ - 1 ≤ i.val), eb i) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin M => l₁ + l₂ - 1 ≤ j.val), ec j) ≤
      (m2 - (C2.sum - C2.card)) + (m0 - (C0.sum - C0.card)))
    (hd : d = t + p + q + (∑ i, ∑ j, dg i j) +
      (∑ i : Fin M, (b_fn i).ds) + (∑ j : Fin M, (c_fn j).ds)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ
        Multiset.replicate ((∑ i, ∑ j, dg i j) +
          (∑ i : Fin M, (b_fn i).ds) + (∑ j : Fin M, (c_fn j).ds)) 1 ∧
      fullCycleType y =
        (List.ofFn (fun i : Fin M => (b_fn i).deg + (b_fn i).dbw) : Multiset ℕ) +
        Multiset.replicate ((m0 - C0.card) + (m1 - C1.card) + (m2 - C2.card) - c1) 1 +
        ((∑ i : Fin M, (b_fn i).bExt) + (∑ j : Fin M, (c_fn j).bExt)) ∧
      fullCycleType z =
        (List.ofFn (fun j : Fin M => (c_fn j).deg + (c_fn j).dbc) : Multiset ℕ) +
        (C0 + C1 + C2) + Multiset.replicate c1 1 +
        ((∑ i : Fin M, (b_fn i).cExt) + (∑ j : Fin M, (c_fn j).cExt)) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  subst hM
  rcases thetaWB_facesState hl₁ hl₂ hl₃ with
    ⟨adj, hdiag, h00, hp1, hp2, hp3, hm1, hm2, hm3, hth⟩
  have hadj_imp : ∀ i j : Fin (l₁ + l₂ + l₃ - 2), s5ThetaAdj l₁ l₂ l₃ (l₁ + l₂ + l₃ - 2) i j → adj i j := by
    intro i j h
    rcases h with ⟨hi1, rfl⟩ | ⟨hl, hi0, hj0⟩ | ⟨hl, ⟨hi, hj⟩ | ⟨hi, hj⟩⟩ |
      ⟨hl, ⟨hi, hj⟩ | ⟨hi, hj⟩⟩ | ⟨hl, ⟨hi, hj⟩ | ⟨hi, hj⟩⟩ |
      ⟨m, hm, hi, hj⟩ | ⟨m, hm, hi, hj⟩ | ⟨m, hm, hi, hj⟩
    · exact hdiag i hi1
    · convert h00 hl using 1 <;> ext <;> omega
    · convert (hp1 hl).1 using 1 <;> ext <;> omega
    · convert (hp1 hl).2 using 1 <;> ext <;> omega
    · convert (hp2 hl).1 using 1 <;> ext <;> omega
    · convert (hp2 hl).2 using 1 <;> ext <;> omega
    · convert (hp3 hl).1 using 1 <;> ext <;> omega
    · convert (hp3 hl).2 using 1 <;> ext <;> omega
    · convert hm1 m hm using 1 <;> ext <;> omega
    · convert hm2 m hm using 1 <;> ext <;> omega
    · convert hm3 m hm using 1 <;> ext <;> omega
  have h1 := facesState_add_digons_mat hth dg (fun i j hp => hadj_imp i j (hdg i j hp))
  have hw_v : ∀ i, ∀ op ∈ wOps i, op.1.isW = true ∧ s5OpValid op.1 ∧
      (i.val = 0 ∨ (i.val < l₁ ∧ (op.2.val = 0 ∨ op.2.val = 1)) ∨
        (l₁ ≤ i.val ∧ i.val < l₁ + l₂ - 1 ∧ (op.2.val = 1 ∨ op.2.val = 2)) ∨
        (l₁ + l₂ - 1 ≤ i.val ∧ (op.2.val = 2 ∨ op.2.val = 0))) := by
    intro i op hop
    have hmem : op.1 ∈ (b_fn i).ops := by
      rw [← hw_ops i]; exact List.mem_map.mpr ⟨op, hop, rfl⟩
    have hv := (s5OpsValid_iff true _).mp (hb_val i).2 op.1 hmem
    exact ⟨hv.1, hv.2, hw_t i op hop⟩
  have hc_v : ∀ j, ∀ op ∈ cOps j, op.1.isW = false ∧ s5OpValid op.1 ∧
      (j.val = 0 ∨ (j.val < l₁ ∧ (op.2.val = 0 ∨ op.2.val = 1)) ∨
        (l₁ ≤ j.val ∧ j.val < l₁ + l₂ - 1 ∧ (op.2.val = 1 ∨ op.2.val = 2)) ∨
        (l₁ + l₂ - 1 ≤ j.val ∧ (op.2.val = 2 ∨ op.2.val = 0))) := by
    intro j op hop
    have hmem : op.1 ∈ (c_fn j).ops := by
      rw [← hc_ops j]; exact List.mem_map.mpr ⟨op, hop, rfl⟩
    have hv := (s5OpsValid_iff false _).mp (hc_val j).2 op.1 hmem
    exact ⟨hv.1, hv.2, hc_t j op hop⟩
  have h2 := facesState_apply_s5W_all wOps h1 hw_v
  have h3 := facesState_apply_s5C_all cOps h2 hc_v
  let F0' := (l₁ + l₃ - 1) +
    (∑ i, ((wOps i).map (fun z => if z.2 = 0 then s5OpDF z.1 else 0)).sum) +
    (∑ j, ((cOps j).map (fun z => if z.2 = 0 then s5OpDF z.1 else 0)).sum)
  let F1' := (l₁ + l₂ - 1) +
    (∑ i, ((wOps i).map (fun z => if z.2 = 1 then s5OpDF z.1 else 0)).sum) +
    (∑ j, ((cOps j).map (fun z => if z.2 = 1 then s5OpDF z.1 else 0)).sum)
  let F2' := (l₂ + l₃ - 1) +
    (∑ i, ((wOps i).map (fun z => if z.2 = 2 then s5OpDF z.1 else 0)).sum) +
    (∑ j, ((cOps j).map (fun z => if z.2 = 2 then s5OpDF z.1 else 0)).sum)
  have hF_vec : (fun r : Fin 3 =>
      (![l₁ + l₃ - 1, l₁ + l₂ - 1, l₂ + l₃ - 1] r +
        ∑ i, ((wOps i).map (fun z => if z.2 = r then s5OpDF z.1 else 0)).sum) +
      ∑ j, ((cOps j).map (fun z => if z.2 = r then s5OpDF z.1 else 0)).sum) = ![F0', F1', F2'] := by
    funext r; fin_cases r <;> rfl
  have h3' := facesState_congr rfl hF_vec rfl rfl
    (fun _ _ h' => h') (fun _ _ h' => h') (fun _ _ h' => h') h3
  rcases thetaWB_hall3_collapse (F0 := F0') (F1 := F1') (F2 := F2') (m0 := m0) (m1 := m1) (m2 := m2)
    (c1 := c1) hl₁ hl₂ hl₃ rfl h3' hC0pos hC1pos hC2pos hS0 hS1 hS2 hsum_b hsum_c
    hb1 hb2 hb3 hc1 hc2 hc3 hbc1 hbc2 hbc3 with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  -- Compute exact `d` sum via `s5Op_dF_add_ds_and_list` and `s5Placed_df_sum3`!
  have hwd : ∀ i, s5OpsDF ((wOps i).map Prod.fst) + s5OpsDS ((wOps i).map Prod.fst) =
      s5OpsDAdd ((wOps i).map Prod.fst) := fun i => by
    rw [hw_ops i]
    exact (s5Op_dF_add_ds_and_list (s5OpsNodes (b_fn i).ops)).2 true _ le_rfl (hb_val i).2
  have hcd : ∀ j, s5OpsDF ((cOps j).map Prod.fst) + s5OpsDS ((cOps j).map Prod.fst) =
      s5OpsDAdd ((cOps j).map Prod.fst) := fun j => by
    rw [hc_ops j]
    exact (s5Op_dF_add_ds_and_list (s5OpsNodes (c_fn j).ops)).2 false _ le_rfl (hc_val j).2
  have hwf_sum : (∑ i, ((wOps i).map (fun z => if z.2 = 0 then s5OpDF z.1 else 0)).sum) +
      (∑ i, ((wOps i).map (fun z => if z.2 = 1 then s5OpDF z.1 else 0)).sum) +
      (∑ i, ((wOps i).map (fun z => if z.2 = 2 then s5OpDF z.1 else 0)).sum) =
      ∑ i, s5OpsDF ((wOps i).map Prod.fst) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => s5Placed_df_sum3 (wOps i))
  have hcf_sum : (∑ j, ((cOps j).map (fun z => if z.2 = 0 then s5OpDF z.1 else 0)).sum) +
      (∑ j, ((cOps j).map (fun z => if z.2 = 1 then s5OpDF z.1 else 0)).sum) +
      (∑ j, ((cOps j).map (fun z => if z.2 = 2 then s5OpDF z.1 else 0)).sum) =
      ∑ j, s5OpsDF ((cOps j).map Prod.fst) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => s5Placed_df_sum3 (cOps j))
  have hwd_sum : (∑ i, s5OpsDF ((wOps i).map Prod.fst)) + (∑ i, s5OpsDS ((wOps i).map Prod.fst)) =
      ∑ i, s5OpsDAdd ((wOps i).map Prod.fst) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun i _ => hwd i)
  have hcd_sum : (∑ j, s5OpsDF ((cOps j).map Prod.fst)) + (∑ j, s5OpsDS ((cOps j).map Prod.fst)) =
      ∑ j, s5OpsDAdd ((cOps j).map Prod.fst) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun j _ => hcd j)
  have hds_w : (∑ i, s5OpsDS ((wOps i).map Prod.fst)) = ∑ i, (b_fn i).ds :=
    Finset.sum_congr rfl (fun i _ => by rw [hw_ops i]; rfl)
  have hds_c : (∑ j, s5OpsDS ((cOps j).map Prod.fst)) = ∑ j, (c_fn j).ds :=
    Finset.sum_congr rfl (fun j _ => by rw [hc_ops j]; rfl)
  have hd_eq : 2 * (l₁ + l₂ + l₃ - 2) + 1 + (∑ i, ∑ j, dg i j) +
      (∑ i, s5OpsDAdd ((wOps i).map Prod.fst)) +
      (∑ j, s5OpsDAdd ((cOps j).map Prod.fst)) + m0 + m1 + m2 = d := by
    clear * - hd hF0 hF1 hF2 hwf_sum hcf_sum hwd_sum hcd_sum hds_w hds_c hl₁ hl₂ hl₃
    omega
  refine realizable_cast hd_eq ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx, hds_w, hds_c]
    have hs' : 0 + (∑ i, ∑ j, dg i j) + (∑ i, (b_fn i).ds) + (∑ j, (c_fn j).ds) =
        (∑ i, ∑ j, dg i j) + (∑ i, (b_fn i).ds) + (∑ j, (c_fn j).ds) := by omega
    rw [hs', hF0, hF1, hF2]
  · rw [hfy]
    have hbw_fn : (fun i : Fin (l₁ + l₂ + l₃ - 2) =>
        (if i.val = 0 then 3 else 2) + (∑ j, dg i j) + s5OpsDBW ((wOps i).map Prod.fst) + eb i) =
        (fun i => (b_fn i).deg + (b_fn i).dbw) := by
      funext i; rw [hw_ops i]; have := hbw_eq i; dsimp only [S5Item.dbw]; omega
    have hbext_eq : (0 : Multiset ℕ) + (∑ i, s5OpsBExt ((wOps i).map Prod.fst)) +
        (∑ j, s5OpsBExt ((cOps j).map Prod.fst)) =
        (∑ i, (b_fn i).bExt) + (∑ j, (c_fn j).bExt) := by
      rw [zero_add]
      congr 1
      · exact Finset.sum_congr rfl (fun i _ => by rw [hw_ops i]; rfl)
      · exact Finset.sum_congr rfl (fun j _ => by rw [hc_ops j]; rfl)
    rw [hbw_fn, hbext_eq]
  · rw [hfz]
    have hbc_fn : (fun j : Fin (l₁ + l₂ + l₃ - 2) =>
        (if j.val = 0 then 3 else 2) + (∑ i, dg i j) + s5OpsDBC ((cOps j).map Prod.fst) + ec j) =
        (fun j => (c_fn j).deg + (c_fn j).dbc) := by
      funext j; rw [hc_ops j]; have := hbc_eq j; dsimp only [S5Item.dbc]; omega
    have hcext_eq : (0 : Multiset ℕ) + (∑ i, s5OpsCExt ((wOps i).map Prod.fst)) +
        (∑ j, s5OpsCExt ((cOps j).map Prod.fst)) =
        (∑ i, (b_fn i).cExt) + (∑ j, (c_fn j).cExt) := by
      rw [zero_add]
      congr 1
      · exact Finset.sum_congr rfl (fun i _ => by rw [hw_ops i]; rfl)
      · exact Finset.sum_congr rfl (fun j _ => by rw [hc_ops j]; rfl)
    rw [hbc_fn, hcext_eq]


private def s5DiagPrefix : List ℕ → ℕ → List ℕ
  | [], _ => []
  | a :: rest, rem => min a rem :: s5DiagPrefix rest (rem - min a rem)


private lemma s5DiagPrefix_length : ∀ (L : List ℕ) (rem : ℕ), (s5DiagPrefix L rem).length = L.length
  | [], _ => rfl
  | _ :: rest, rem => by simp [s5DiagPrefix, s5DiagPrefix_length rest]


private lemma s5DiagPrefix_props :
    ∀ (L : List ℕ) (rem : ℕ),
      (s5DiagPrefix L rem).length = L.length ∧
      (∀ i (hi : i < L.length), (s5DiagPrefix L rem)[i]'(by rw [s5DiagPrefix_length]; exact hi) ≤ L[i]'hi) ∧
      (s5DiagPrefix L rem).sum = min rem L.sum ∧
      (L.sum ≤ rem → s5DiagPrefix L rem = L)
  | [], rem => by simp [s5DiagPrefix]
  | a :: rest, rem => by
    rcases s5DiagPrefix_props rest (rem - min a rem) with ⟨hl, hle, hsum, hfull⟩
    refine ⟨by simp [s5DiagPrefix, hl], ?_, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => simp [s5DiagPrefix]
      | succ k => simpa [s5DiagPrefix] using hle k (by simp at hi; omega)
    · simp only [s5DiagPrefix, List.sum_cons, hsum]; omega
    · intro hge
      simp only [List.sum_cons] at hge
      have hmin : min a rem = a := Nat.min_eq_left (by omega)
      rw [hmin] at hfull
      rw [s5DiagPrefix, hmin, hfull (by omega)]


private def s5DiagCaps (b_cur c_in : List S5Item) : List ℕ :=
  (b_cur.tail.zip c_in.tail).map (fun p => min (p.1.deg - 2) (p.2.deg - 2))


private lemma s5_sum_tail_deg_eq_zero :
    ∀ (m : ℕ) (La : List S5Item) (ua va : List ℕ)
      (_ : La.length = m) (_ : ua.length = m) (_ : va.length = m),
      (∀ i (hi : i < m), 2 + ua[i]'(by omega) + va[i]'(by omega) = (La[i]'(by omega)).deg) →
      2 * m + ua.sum + va.sum = (La.map S5Item.deg).sum
  | 0, La, ua, va, h1, h2, h3, _ => by
    cases La <;> cases ua <;> cases va <;> simp at h1 h2 h3 ⊢
  | m + 1, La, ua, va, h1, h2, h3, hp => by
    cases La with | nil => simp at h1 | cons b Lb =>
    cases ua with | nil => simp at h2 | cons ub ub' =>
    cases va with | nil => simp at h3 | cons vb vb' =>
    have hp0 := hp 0 (by omega); simp at hp0
    have hpr := s5_sum_tail_deg_eq_zero m Lb ub' vb' (by simp at h1; omega) (by simp at h2; omega)
      (by simp at h3; omega) (fun i hi => by simpa using hp (i + 1) (by omega))
    simp only [List.map_cons, List.sum_cons]; omega


private lemma s5_sum_tail_deg_eq :
    ∀ (n : ℕ) (L : List S5Item) (u v : List ℕ) (k x : ℕ)
      (_ : L.length = n) (_ : u.length = n) (_ : v.length = n) (_ : k < n),
      (∀ i (hi : i < n), 2 + u[i]'(by omega) + (if i = k then x else 0) + v[i]'(by omega) =
        (L[i]'(by omega)).deg) →
      2 * n + u.sum + x + v.sum = (L.map S5Item.deg).sum
  | 0, _, _, _, _, _, _, _, _, hk', _ => by omega
  | n + 1, L', u', v', k', x, hL', hu', hv', hk', hpt' => by
    cases L' with | nil => simp at hL' | cons a Lr =>
    cases u' with | nil => simp at hu' | cons ua ur =>
    cases v' with | nil => simp at hv' | cons va vr =>
    have h0 := hpt' 0 (by omega)
    simp only [List.getElem_cons_zero] at h0
    by_cases hk0 : k' = 0
    · subst hk0
      simp only [↓reduceIte] at h0
      have hr := s5_sum_tail_deg_eq_zero n Lr ur vr (by simp at hL'; omega) (by simp at hu'; omega)
        (by simp at hv'; omega)
        (fun i hi => by have := hpt' (i + 1) (by omega); simp at this; exact this)
      simp only [List.map_cons, List.sum_cons]; omega
    · simp only [if_neg (Ne.symm hk0), add_zero] at h0
      have hr := s5_sum_tail_deg_eq n Lr ur vr (k' - 1) x (by simp at hL'; omega)
        (by simp at hu'; omega) (by simp at hv'; omega) (by omega) (fun i hi => by
          have := hpt' (i + 1) (by omega)
          have hiff : (i + 1 = k') ↔ (i = k' - 1) := by omega
          simpa [hiff] using this)
      simp only [List.map_cons, List.sum_cons]; omega


private lemma s5_diag_path_ends_all {M : ℕ} (b_cur c_in : List S5Item) (sr : ℕ)
    (hM2 : 2 ≤ M) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) b_cur)
    (hb2 : ∀ it ∈ b_cur, 2 ≤ it.deg) (hb0 : 3 ≤ (b_cur[0]'(by omega)).deg)
    (hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) c_in)
    (hc2 : ∀ it ∈ c_in, 2 ≤ it.deg) (hc0 : 3 ≤ (c_in[0]'(by omega)).deg)
    (hall : sr ≤ s5DcapAll b_cur c_in) :
    ∃ (d_00 d_start d_end : ℕ) (j_start j_end : Fin (M - 1))
      (d_int eb_int ec_int : List ℕ) (eb0 ec0 : ℕ)
      (_ : d_int.length = M - 1) (_ : eb_int.length = M - 1) (_ : ec_int.length = M - 1),
      (d_00 = 0 ∨ (d_start = 0 ∧ d_end = 0)) ∧
      (sr ≤ s5DcapAll b_cur c_in → d_start = 0 ∧ d_end = 0) ∧
      (sr ≤ s5DcapInt b_cur c_in → d_00 = 0) ∧
      d_00 + d_start + d_end + d_int.sum = sr ∧
      3 + d_00 + d_start + eb0 = (b_cur[0]'(by omega)).deg ∧
      3 + d_00 + d_end + ec0 = (c_in[0]'(by omega)).deg ∧
      (∀ i (hi : i < M - 1),
        2 + d_int[i]'(by omega) + (if i = j_end.val then d_end else 0) + eb_int[i]'(by omega) =
          (b_cur[i + 1]'(by omega)).deg ∧
        2 + d_int[i]'(by omega) + (if i = j_start.val then d_start else 0) + ec_int[i]'(by omega) =
          (c_in[i + 1]'(by omega)).deg) ∧
      eb0 + eb_int.sum + (2 * M + 1) + sr = (b_cur.map S5Item.deg).sum ∧
      ec0 + ec_int.sum + (2 * M + 1) + sr = (c_in.map S5Item.deg).sum ∧
      (0 < d_start → 0 < d_end → j_start ≠ j_end) ∧
      (d_00 = 0 → ∀ i (hi : i < M - 1), eb_int[i]'(by omega) + ec_int[i]'(by omega) ≤ eb0 + ec0 + 2) := by
  have hb_cons : b_cur = (b_cur[0]'(by omega)) :: b_cur.tail := by
    cases b_cur with | nil => simp at hblen; omega | cons _ _ => rfl
  have hc_cons : c_in = (c_in[0]'(by omega)) :: c_in.tail := by
    cases c_in with | nil => simp at hclen; omega | cons _ _ => rfl
  have hhd_b : b_cur.headD ⟨3, []⟩ = b_cur[0]'(by omega) := by
    cases b_cur with | nil => simp at hblen; omega | cons _ _ => rfl
  have hhd_c : c_in.headD ⟨3, []⟩ = c_in[0]'(by omega) := by
    cases c_in with | nil => simp at hclen; omega | cons _ _ => rfl
  have hcaps_len : (s5DiagCaps b_cur c_in).length = M - 1 := by simp [s5DiagCaps, hblen, hclen]
  have hcaps_sum : (s5DiagCaps b_cur c_in).sum = s5DcapInt b_cur c_in := rfl
  have hcaps_get : ∀ i (hi : i < M - 1),
      (s5DiagCaps b_cur c_in)[i]'(by omega) =
        min ((b_cur[i + 1]'(by omega)).deg - 2) ((c_in[i + 1]'(by omega)).deg - 2) := by
    intro i hi; simp only [s5DiagCaps, List.getElem_map, List.getElem_zip, List.getElem_tail]
  let d_int := s5DiagPrefix (s5DiagCaps b_cur c_in) sr
  rcases s5DiagPrefix_props (s5DiagCaps b_cur c_in) sr with ⟨hdil0, hdile, hdisum0, _⟩
  have hdil : d_int.length = M - 1 := hdil0.trans hcaps_len
  have hdisum : d_int.sum = min sr (s5DcapInt b_cur c_in) := hdisum0.trans (by rw [hcaps_sum])
  let d_00 := sr - d_int.sum
  let eb0 := (b_cur[0]'(by omega)).deg - 3 - d_00
  let ec0 := (c_in[0]'(by omega)).deg - 3 - d_00
  let eb_int := List.ofFn (fun i : Fin (M - 1) =>
    (b_cur[i.val + 1]'(by omega)).deg - 2 - d_int[i.val]'(by omega))
  let ec_int := List.ofFn (fun i : Fin (M - 1) =>
    (c_in[i.val + 1]'(by omega)).deg - 2 - d_int[i.val]'(by omega))
  have hd00_le : d_00 ≤ min ((b_cur[0]'(by omega)).deg - 3) ((c_in[0]'(by omega)).deg - 3) := by
    simp only [s5DcapAll, hhd_b, hhd_c] at hall
    dsimp only [d_00]; rw [hdisum]; clear * - hall; omega
  have hpt : ∀ i (hi : i < M - 1),
      2 + d_int[i]'(by omega) + (if i = 0 then 0 else 0) + eb_int[i]'(by simp [eb_int]; omega) =
        (b_cur[i + 1]'(by omega)).deg ∧
      2 + d_int[i]'(by omega) + (if i = 0 then 0 else 0) + ec_int[i]'(by simp [ec_int]; omega) =
        (c_in[i + 1]'(by omega)).deg := by
    intro i hi
    have hbi2 : 2 ≤ (b_cur[i + 1]'(by omega)).deg := hb2 _ (List.getElem_mem _)
    have hci2 : 2 ≤ (c_in[i + 1]'(by omega)).deg := hc2 _ (List.getElem_mem _)
    have hdle : d_int[i]'(by omega) ≤ (s5DiagCaps b_cur c_in)[i]'(by omega) := hdile i (by omega)
    rw [hcaps_get i hi] at hdle
    simp only [eb_int, ec_int, List.getElem_ofFn, ite_self, add_zero]
    constructor <;> (clear * - hbi2 hci2 hdle; omega)
  have hbsum : eb0 + eb_int.sum + (2 * M + 1) + sr = (b_cur.map S5Item.deg).sum := by
    have ht := s5_sum_tail_deg_eq (M - 1) b_cur.tail d_int eb_int 0 0
      (by simp [hblen]) hdil (by simp [eb_int]) (by omega)
      (fun i hi => by simpa [List.getElem_tail] using (hpt i hi).1)
    have hsp : (b_cur.map S5Item.deg).sum =
        (b_cur[0]'(by omega)).deg + (b_cur.tail.map S5Item.deg).sum := by
      conv_lhs => rw [hb_cons]
      simp only [List.map_cons, List.sum_cons]
    have hds_le : d_int.sum ≤ sr := by rw [hdisum]; exact Nat.min_le_left _ _
    dsimp only [eb0, d_00] at *; clear * - ht hsp hds_le hb0 hd00_le hM2; omega
  have hcsum : ec0 + ec_int.sum + (2 * M + 1) + sr = (c_in.map S5Item.deg).sum := by
    have ht := s5_sum_tail_deg_eq (M - 1) c_in.tail d_int ec_int 0 0
      (by simp [hclen]) hdil (by simp [ec_int]) (by omega)
      (fun i hi => by simpa [List.getElem_tail] using (hpt i hi).2)
    have hsp : (c_in.map S5Item.deg).sum =
        (c_in[0]'(by omega)).deg + (c_in.tail.map S5Item.deg).sum := by
      conv_lhs => rw [hc_cons]
      simp only [List.map_cons, List.sum_cons]
    have hds_le : d_int.sum ≤ sr := by rw [hdisum]; exact Nat.min_le_left _ _
    dsimp only [ec0, d_00] at *; clear * - ht hsp hds_le hc0 hd00_le hM2; omega
  refine ⟨d_00, 0, 0, ⟨0, by omega⟩, ⟨0, by omega⟩, d_int, eb_int, ec_int, eb0, ec0,
    hdil, by simp [eb_int], by simp [ec_int], Or.inr ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩,
    fun hint => by dsimp only [d_00]; rw [hdisum, Nat.min_eq_left hint]; omega,
    by dsimp only [d_00]; rw [hdisum]; omega,
    by dsimp only [eb0]; clear * - hb0 hd00_le; omega,
    by dsimp only [ec0]; clear * - hc0 hd00_le; omega,
    fun i hi => hpt i hi, hbsum, hcsum, fun h _ => by omega, ?_⟩
  intro hd00_0 i hi
  simp only [eb_int, ec_int, List.getElem_ofFn]
  have hbi_le : (b_cur[i + 1]'(by omega)).deg ≤ (b_cur[0]'(by omega)).deg :=
    list_pairwise_ge_getElem hbpw (by omega) (by omega)
  have hci_le : (c_in[i + 1]'(by omega)).deg ≤ (c_in[0]'(by omega)).deg :=
    list_pairwise_ge_getElem hcpw (by omega) (by omega)
  dsimp only [eb0, ec0]; rw [hd00_0]; clear * - hbi_le hci_le hb0 hc0; omega


private lemma s5_diag_path_ends_over_dom {M ks ke d_start d_end : ℕ}
    (b_cur c_in : List S5Item) (hM2 : 2 ≤ M) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) b_cur)
    (hb2 : ∀ it ∈ b_cur, 2 ≤ it.deg) (hb0 : 3 ≤ (b_cur[0]'(by omega)).deg)
    (hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) c_in)
    (hc2 : ∀ it ∈ c_in, 2 ≤ it.deg) (hc0 : 3 ≤ (c_in[0]'(by omega)).deg)
    (hks : ks < M - 1) (hke : ke < M - 1)
    (hds_le : d_start ≤ (b_cur[0]'(by omega)).deg - 3 ∧
      d_start ≤ (c_in[ks + 1]'(by omega)).deg - (b_cur[ks + 1]'(by omega)).deg)
    (hde_le : d_end ≤ (c_in[0]'(by omega)).deg - 3 ∧
      d_end ≤ (b_cur[ke + 1]'(by omega)).deg - (c_in[ke + 1]'(by omega)).deg)
    (i : ℕ) (hi : i < M - 1) :
    ((b_cur[i + 1]'(by omega)).deg - 2 -
      min ((b_cur[i + 1]'(by omega)).deg - 2) ((c_in[i + 1]'(by omega)).deg - 2) -
      if i = ke then d_end else 0) +
    ((c_in[i + 1]'(by omega)).deg - 2 -
      min ((b_cur[i + 1]'(by omega)).deg - 2) ((c_in[i + 1]'(by omega)).deg - 2) -
      if i = ks then d_start else 0) ≤
    ((b_cur[0]'(by omega)).deg - 3 - d_start) + ((c_in[0]'(by omega)).deg - 3 - d_end) + 2 := by
  have hbi2 : 2 ≤ (b_cur[i + 1]'(by omega)).deg := hb2 _ (List.getElem_mem _)
  have hci2 : 2 ≤ (c_in[i + 1]'(by omega)).deg := hc2 _ (List.getElem_mem _)
  have hbi_le : (b_cur[i + 1]'(by omega)).deg ≤ (b_cur[0]'(by omega)).deg :=
    list_pairwise_ge_getElem hbpw (by omega) (by omega)
  have hci_le : (c_in[i + 1]'(by omega)).deg ≤ (c_in[0]'(by omega)).deg :=
    list_pairwise_ge_getElem hcpw (by omega) (by omega)
  have hbks2 : 2 ≤ (b_cur[ks + 1]'(by omega)).deg := hb2 _ (List.getElem_mem _)
  have hcke2 : 2 ≤ (c_in[ke + 1]'(by omega)).deg := hc2 _ (List.getElem_mem _)
  have hbke_le : (b_cur[ke + 1]'(by omega)).deg ≤ (b_cur[0]'(by omega)).deg :=
    list_pairwise_ge_getElem hbpw (by omega) (by omega)
  have hcks_le : (c_in[ks + 1]'(by omega)).deg ≤ (c_in[0]'(by omega)).deg :=
    list_pairwise_ge_getElem hcpw (by omega) (by omega)
  by_cases hbc : (c_in[i + 1]'(by omega)).deg ≤ (b_cur[i + 1]'(by omega)).deg
  · by_cases hds0 : d_start = 0
    · rw [hds0]; clear * - hbi_le hci2 hbc hb0 hc0 hde_le; omega
    · by_cases hik : i < ks
      · have hcks_le_ci : (c_in[ks + 1]'(by omega)).deg ≤ (c_in[i + 1]'(by omega)).deg :=
          list_pairwise_ge_getElem hcpw (by omega) (by omega)
        clear * - hbi_le hcks_le_ci hbks2 hbi2 hci2 hbc hb0 hc0 hds_le hde_le hds0; omega
      · have hbi_le_ks : (b_cur[i + 1]'(by omega)).deg ≤ (b_cur[ks + 1]'(by omega)).deg := by
          by_cases heq : ks = i
          · subst heq; exact le_rfl
          · exact list_pairwise_ge_getElem hbpw (by omega) (by omega)
        by_cases hde0 : d_end = 0
        · rw [hde0]; clear * - hbi_le_ks hcks_le hbi2 hci2 hbc hb0 hc0 hds_le hds0; omega
        · clear * - hbi_le_ks hcks_le hbke_le hcke2 hbi2 hci2 hbc hb0 hc0 hds_le hde_le hds0 hde0; omega
  · by_cases hde0 : d_end = 0
    · rw [hde0]; clear * - hci_le hbi2 hbc hb0 hc0 hds_le; omega
    · by_cases hki : ke < i
      · have hci_le_cke : (c_in[i + 1]'(by omega)).deg ≤ (c_in[ke + 1]'(by omega)).deg :=
          list_pairwise_ge_getElem hcpw (by omega) (by omega)
        by_cases hds0 : d_start = 0
        · rw [hds0]; clear * - hbke_le hci_le_cke hbi2 hci2 hbc hb0 hc0 hde_le hde0; omega
        · clear * - hbke_le hcks_le hci_le_cke hbks2 hbi2 hci2 hbc hb0 hc0 hds_le hde_le hds0 hde0; omega
      · have hbke_le_i : (b_cur[ke + 1]'(by omega)).deg ≤ (b_cur[i + 1]'(by omega)).deg := by
          by_cases heq : i = ke
          · subst heq; exact le_rfl
          · exact list_pairwise_ge_getElem hbpw (by omega) (by omega)
        clear * - hci_le hbke_le_i hcke2 hbi2 hci2 hbc hb0 hc0 hds_le hde_le hde0; omega


private lemma s5_diag_path_ends_over {M : ℕ} (b_cur c_in : List S5Item) (sr : ℕ)
    (hM2 : 2 ≤ M) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) b_cur)
    (hb2 : ∀ it ∈ b_cur, 2 ≤ it.deg) (hb0 : 3 ≤ (b_cur[0]'(by omega)).deg)
    (hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) c_in)
    (hc2 : ∀ it ∈ c_in, 2 ≤ it.deg) (hc0 : 3 ≤ (c_in[0]'(by omega)).deg)
    (hint_lt : s5DcapInt b_cur c_in < sr)
    (hend_le : sr ≤ s5DcapInt b_cur c_in + s5EndCap b_cur c_in) :
    ∃ (d_start d_end : ℕ) (j_start j_end : Fin (M - 1))
      (d_int eb_int ec_int : List ℕ) (eb0 ec0 : ℕ)
      (_ : d_int.length = M - 1) (_ : eb_int.length = M - 1) (_ : ec_int.length = M - 1),
      d_start + d_end + d_int.sum = sr ∧
      3 + d_start + eb0 = (b_cur[0]'(by omega)).deg ∧
      3 + d_end + ec0 = (c_in[0]'(by omega)).deg ∧
      (∀ i (hi : i < M - 1),
        2 + d_int[i]'(by omega) + (if i = j_end.val then d_end else 0) + eb_int[i]'(by omega) =
          (b_cur[i + 1]'(by omega)).deg ∧
        2 + d_int[i]'(by omega) + (if i = j_start.val then d_start else 0) + ec_int[i]'(by omega) =
          (c_in[i + 1]'(by omega)).deg) ∧
      eb0 + eb_int.sum + (2 * M + 1) + sr = (b_cur.map S5Item.deg).sum ∧
      ec0 + ec_int.sum + (2 * M + 1) + sr = (c_in.map S5Item.deg).sum ∧
      (0 < d_start → 0 < d_end → j_start ≠ j_end) ∧
      (∀ i (hi : i < M - 1), eb_int[i]'(by omega) + ec_int[i]'(by omega) ≤ eb0 + ec0 + 2) := by
  have hb_cons : b_cur = (b_cur[0]'(by omega)) :: b_cur.tail := by
    cases b_cur with | nil => simp at hblen; omega | cons _ _ => rfl
  have hc_cons : c_in = (c_in[0]'(by omega)) :: c_in.tail := by
    cases c_in with | nil => simp at hclen; omega | cons _ _ => rfl
  have hhd_b : b_cur.headD ⟨3, []⟩ = b_cur[0]'(by omega) := by
    cases b_cur with | nil => simp at hblen; omega | cons _ _ => rfl
  have hhd_c : c_in.headD ⟨3, []⟩ = c_in[0]'(by omega) := by
    cases c_in with | nil => simp at hclen; omega | cons _ _ => rfl
  have hcaps_len : (s5DiagCaps b_cur c_in).length = M - 1 := by simp [s5DiagCaps, hblen, hclen]
  have hcaps_sum : (s5DiagCaps b_cur c_in).sum = s5DcapInt b_cur c_in := rfl
  have hcaps_get : ∀ i (hi : i < M - 1),
      (s5DiagCaps b_cur c_in)[i]'(by omega) =
        min ((b_cur[i + 1]'(by omega)).deg - 2) ((c_in[i + 1]'(by omega)).deg - 2) := by
    intro i hi; simp only [s5DiagCaps, List.getElem_map, List.getElem_zip, List.getElem_tail]
  let L_ec := (b_cur.tail.zip c_in.tail).map (fun p => p.2.deg - p.1.deg)
  let L_eb := (b_cur.tail.zip c_in.tail).map (fun p => p.1.deg - p.2.deg)
  have hL_ec_ne : L_ec ≠ [] := by intro h; have := congrArg List.length h; simp [L_ec, hblen, hclen] at this; omega
  have hL_eb_ne : L_eb ≠ [] := by intro h; have := congrArg List.length h; simp [L_eb, hblen, hclen] at this; omega
  rcases List.mem_iff_getElem.mp ((list_foldr_max_ge L_ec).2.resolve_left hL_ec_ne) with ⟨ks, hks_lt, hks_eq⟩
  rcases List.mem_iff_getElem.mp ((list_foldr_max_ge L_eb).2.resolve_left hL_eb_ne) with ⟨ke, hke_lt, hke_eq⟩
  have hks_m : ks < M - 1 := by simp [L_ec, hblen, hclen] at hks_lt; omega
  have hke_m : ke < M - 1 := by simp [L_eb, hblen, hclen] at hke_lt; omega
  have hks_v : (c_in[ks + 1]'(by omega)).deg - (b_cur[ks + 1]'(by omega)).deg = L_ec.foldr max 0 := by
    simpa [L_ec, List.getElem_tail] using hks_eq
  have hke_v : (b_cur[ke + 1]'(by omega)).deg - (c_in[ke + 1]'(by omega)).deg = L_eb.foldr max 0 := by
    simpa [L_eb, List.getElem_tail] using hke_eq
  obtain ⟨d_start, d_end, hds_sum, hd_start_le, hd_end_le⟩ :
      ∃ d_start d_end : ℕ, d_start + d_end = sr - s5DcapInt b_cur c_in ∧
        (d_start ≤ (b_cur[0]'(by omega)).deg - 3 ∧
          d_start ≤ (c_in[ks + 1]'(by omega)).deg - (b_cur[ks + 1]'(by omega)).deg) ∧
        (d_end ≤ (c_in[0]'(by omega)).deg - 3 ∧
          d_end ≤ (b_cur[ke + 1]'(by omega)).deg - (c_in[ke + 1]'(by omega)).deg) := by
    simp only [s5EndCap, hhd_b, hhd_c] at hend_le
    refine ⟨min (sr - s5DcapInt b_cur c_in) (min ((b_cur[0]'(by omega)).deg - 3) (L_ec.foldr max 0)),
      (sr - s5DcapInt b_cur c_in) -
        min (sr - s5DcapInt b_cur c_in) (min ((b_cur[0]'(by omega)).deg - 3) (L_ec.foldr max 0)),
      by omega, ?_, ?_⟩
    · rw [hks_v]; clear * - ; omega
    · rw [hke_v]; clear * - hend_le; dsimp only [L_ec, L_eb]; omega
  let d_int := s5DiagCaps b_cur c_in
  have hdil : d_int.length = M - 1 := hcaps_len
  let eb0 := (b_cur[0]'(by omega)).deg - 3 - d_start
  let ec0 := (c_in[0]'(by omega)).deg - 3 - d_end
  let eb_int := List.ofFn (fun i : Fin (M - 1) =>
    (b_cur[i.val + 1]'(by omega)).deg - 2 - d_int[i.val]'(by omega) - (if i.val = ke then d_end else 0))
  let ec_int := List.ofFn (fun i : Fin (M - 1) =>
    (c_in[i.val + 1]'(by omega)).deg - 2 - d_int[i.val]'(by omega) - (if i.val = ks then d_start else 0))
  have hpt : ∀ i (hi : i < M - 1),
      2 + d_int[i]'(by omega) + (if i = ke then d_end else 0) + eb_int[i]'(by simp [eb_int]; omega) =
        (b_cur[i + 1]'(by omega)).deg ∧
      2 + d_int[i]'(by omega) + (if i = ks then d_start else 0) + ec_int[i]'(by simp [ec_int]; omega) =
        (c_in[i + 1]'(by omega)).deg := by
    intro i hi
    have hbi2 : 2 ≤ (b_cur[i + 1]'(by omega)).deg := hb2 _ (List.getElem_mem _)
    have hci2 : 2 ≤ (c_in[i + 1]'(by omega)).deg := hc2 _ (List.getElem_mem _)
    simp only [eb_int, ec_int, List.getElem_ofFn, d_int, hcaps_get i hi]
    constructor
    · split_ifs with hie
      · subst hie; clear * - hbi2 hci2 hd_end_le; omega
      · clear * - hbi2 hci2; omega
    · split_ifs with his
      · subst his; clear * - hbi2 hci2 hd_start_le; omega
      · clear * - hbi2 hci2; omega
  have hbsum : eb0 + eb_int.sum + (2 * M + 1) + sr = (b_cur.map S5Item.deg).sum := by
    have ht := s5_sum_tail_deg_eq (M - 1) b_cur.tail d_int eb_int ke d_end
      (by simp [hblen]) hdil (by simp [eb_int]) hke_m
      (fun i hi => by simpa [List.getElem_tail] using (hpt i hi).1)
    have hsp : (b_cur.map S5Item.deg).sum =
        (b_cur[0]'(by omega)).deg + (b_cur.tail.map S5Item.deg).sum := by
      conv_lhs => rw [hb_cons]
      simp only [List.map_cons, List.sum_cons]
    have hds_eq : d_int.sum = s5DcapInt b_cur c_in := hcaps_sum
    dsimp only [eb0] at *; clear * - ht hsp hds_eq hds_sum hint_lt hb0 hd_start_le hM2; omega
  have hcsum : ec0 + ec_int.sum + (2 * M + 1) + sr = (c_in.map S5Item.deg).sum := by
    have ht := s5_sum_tail_deg_eq (M - 1) c_in.tail d_int ec_int ks d_start
      (by simp [hclen]) hdil (by simp [ec_int]) hks_m
      (fun i hi => by simpa [List.getElem_tail] using (hpt i hi).2)
    have hsp : (c_in.map S5Item.deg).sum =
        (c_in[0]'(by omega)).deg + (c_in.tail.map S5Item.deg).sum := by
      conv_lhs => rw [hc_cons]
      simp only [List.map_cons, List.sum_cons]
    have hds_eq : d_int.sum = s5DcapInt b_cur c_in := hcaps_sum
    dsimp only [ec0] at *; clear * - ht hsp hds_eq hds_sum hint_lt hc0 hd_end_le hM2; omega
  refine ⟨d_start, d_end, ⟨ks, hks_m⟩, ⟨ke, hke_m⟩, d_int, eb_int, ec_int, eb0, ec0,
    hdil, by simp [eb_int], by simp [ec_int],
    by rw [hcaps_sum]; clear * - hds_sum hint_lt; omega,
    by dsimp only [eb0]; clear * - hb0 hd_start_le; omega,
    by dsimp only [ec0]; clear * - hc0 hd_end_le; omega,
    fun i hi => hpt i hi, hbsum, hcsum, ?_, ?_⟩
  · intro hds hde heq
    have hks_gt : (b_cur[ks + 1]'(by omega)).deg < (c_in[ks + 1]'(by omega)).deg := by
      clear * - hds hd_start_le; omega
    have hke_gt : (c_in[ke + 1]'(by omega)).deg < (b_cur[ke + 1]'(by omega)).deg := by
      clear * - hde hd_end_le; omega
    have hval : ks = ke := congrArg Fin.val heq
    subst hval; clear * - hks_gt hke_gt; omega
  · intro i hi
    simp only [eb_int, ec_int, List.getElem_ofFn, d_int, hcaps_get i hi]
    exact s5_diag_path_ends_over_dom b_cur c_in hM2 hblen hclen hbpw hb2 hb0 hcpw hc2 hc0
      hks_m hke_m hd_start_le hd_end_le i hi


private lemma s5_diag_zero_hub {M : ℕ} (b_cur c_in : List S5Item) (sr : ℕ)
    (hM2 : 2 ≤ M) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) b_cur)
    (hb2 : ∀ it ∈ b_cur, 2 ≤ it.deg) (hb0 : 3 ≤ (b_cur[0]'(by omega)).deg)
    (hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) c_in)
    (hc2 : ∀ it ∈ c_in, 2 ≤ it.deg) (hc0 : 3 ≤ (c_in[0]'(by omega)).deg)
    (hend_le : sr ≤ s5DcapInt b_cur c_in + s5EndCap b_cur c_in) :
    ∃ (d_start d_end : ℕ) (j_start j_end : Fin (M - 1))
      (d_int eb_int ec_int : List ℕ) (eb0 ec0 : ℕ)
      (_ : d_int.length = M - 1) (_ : eb_int.length = M - 1) (_ : ec_int.length = M - 1),
      d_start + d_end + d_int.sum = sr ∧
      3 + d_start + eb0 = (b_cur[0]'(by omega)).deg ∧
      3 + d_end + ec0 = (c_in[0]'(by omega)).deg ∧
      (∀ i (hi : i < M - 1),
        2 + d_int[i]'(by omega) + (if i = j_end.val then d_end else 0) + eb_int[i]'(by omega) =
          (b_cur[i + 1]'(by omega)).deg ∧
        2 + d_int[i]'(by omega) + (if i = j_start.val then d_start else 0) + ec_int[i]'(by omega) =
          (c_in[i + 1]'(by omega)).deg) ∧
      eb0 + eb_int.sum + (2 * M + 1) + sr = (b_cur.map S5Item.deg).sum ∧
      ec0 + ec_int.sum + (2 * M + 1) + sr = (c_in.map S5Item.deg).sum ∧
      (0 < d_start → 0 < d_end → j_start ≠ j_end) ∧
      (∀ i (hi : i < M - 1), eb_int[i]'(by omega) + ec_int[i]'(by omega) ≤ eb0 + ec0 + 2) := by
  by_cases hint : sr ≤ s5DcapInt b_cur c_in
  · have hall : sr ≤ s5DcapAll b_cur c_in := by simp only [s5DcapAll]; omega
    rcases s5_diag_path_ends_all b_cur c_in sr hM2 hblen hclen hbpw hb2 hb0 hcpw hc2 hc0 hall with
      ⟨d_00, ds, de, js, je, di, ebi, eci, eb0, ec0, hdl, hebl, hecl, _, hall_z, hint_z, hsum,
       hb0e, hc0e, hpt, hbs, hcs, hne, hdom⟩
    rcases hall_z hall with ⟨rfl, rfl⟩
    have hd00_zero : d_00 = 0 := hint_z hint
    exact ⟨0, 0, js, je, di, ebi, eci, eb0, ec0, hdl, hebl, hecl, by omega, by omega, by omega,
      hpt, hbs, hcs, hne, hdom hd00_zero⟩
  · exact s5_diag_path_ends_over b_cur c_in sr hM2 hblen hclen hbpw hb2 hb0 hcpw hc2 hc0
      (by omega) hend_le


private lemma s5_diag_path_ends {M : ℕ} (b_cur c_in : List S5Item) (sr : ℕ)
    (hM2 : 2 ≤ M) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) b_cur)
    (hb2 : ∀ it ∈ b_cur, 2 ≤ it.deg) (hb0 : 3 ≤ (b_cur[0]'(by omega)).deg)
    (hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) c_in)
    (hc2 : ∀ it ∈ c_in, 2 ≤ it.deg) (hc0 : 3 ≤ (c_in[0]'(by omega)).deg)
    (hsr : sr ≤ s5DcapAll b_cur c_in ∨ sr ≤ s5DcapInt b_cur c_in + s5EndCap b_cur c_in) :
    ∃ (d_00 d_start d_end : ℕ) (j_start j_end : Fin (M - 1))
      (d_int eb_int ec_int : List ℕ) (eb0 ec0 : ℕ)
      (_ : d_int.length = M - 1) (_ : eb_int.length = M - 1) (_ : ec_int.length = M - 1),
      (d_00 = 0 ∨ (d_start = 0 ∧ d_end = 0)) ∧
      (sr ≤ s5DcapAll b_cur c_in → d_start = 0 ∧ d_end = 0) ∧
      (sr ≤ s5DcapInt b_cur c_in → d_00 = 0) ∧
      d_00 + d_start + d_end + d_int.sum = sr ∧
      3 + d_00 + d_start + eb0 = (b_cur[0]'(by omega)).deg ∧
      3 + d_00 + d_end + ec0 = (c_in[0]'(by omega)).deg ∧
      (∀ i (hi : i < M - 1),
        2 + d_int[i]'(by omega) + (if i = j_end.val then d_end else 0) + eb_int[i]'(by omega) =
          (b_cur[i + 1]'(by omega)).deg ∧
        2 + d_int[i]'(by omega) + (if i = j_start.val then d_start else 0) + ec_int[i]'(by omega) =
          (c_in[i + 1]'(by omega)).deg) ∧
      eb0 + eb_int.sum + (2 * M + 1) + sr = (b_cur.map S5Item.deg).sum ∧
      ec0 + ec_int.sum + (2 * M + 1) + sr = (c_in.map S5Item.deg).sum ∧
      (0 < d_start → 0 < d_end → j_start ≠ j_end) ∧
      (d_00 = 0 → ∀ i (hi : i < M - 1), eb_int[i]'(by omega) + ec_int[i]'(by omega) ≤ eb0 + ec0 + 2) := by
  by_cases hall : sr ≤ s5DcapAll b_cur c_in
  · rcases s5_diag_path_ends_all b_cur c_in sr hM2 hblen hclen hbpw hb2 hb0 hcpw hc2 hc0 hall with
      ⟨d_00, ds, de, js, je, di, ebi, eci, eb0, ec0, hdl, hebl, hecl, h00, hall_z, hint_z, hsum,
       hb0e, hc0e, hpt, hbs, hcs, hne, hdom⟩
    exact ⟨d_00, ds, de, js, je, di, ebi, eci, eb0, ec0, hdl, hebl, hecl, h00, hall_z, hint_z, hsum,
      hb0e, hc0e, hpt, hbs, hcs, hne, hdom⟩
  · have hend_le : sr ≤ s5DcapInt b_cur c_in + s5EndCap b_cur c_in := hsr.resolve_left hall
    have hint_lt : s5DcapInt b_cur c_in < sr := by simp only [s5DcapAll] at hall; omega
    rcases s5_diag_path_ends_over b_cur c_in sr hM2 hblen hclen hbpw hb2 hb0 hcpw hc2 hc0
      hint_lt hend_le with
      ⟨ds, de, js, je, di, ebi, eci, eb0, ec0, hdl, hebl, hecl, hsum, hb0e, hc0e, hpt,
       hbs, hcs, hne, hdom⟩
    exact ⟨0, ds, de, js, je, di, ebi, eci, eb0, ec0, hdl, hebl, hecl, Or.inl rfl,
      fun h => (hall h).elim, fun _ => rfl, by omega, by omega, by omega, hpt, hbs, hcs, hne,
      fun _ => hdom⟩


/-! ##### Section 5.4: Universal `3A` Closer (`p + q - 1 ≤ M ∧ p + q - 1 ≤ t`) -/


private lemma facesState_3A_pair_chain :
    ∀ (L : List (S5Item × S5Item × ℕ)) {d s nb nc : ℕ} {F : Fin 3 → ℕ}
      {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
      {wTouch : Fin nb → Fin 3 → Prop} {cTouch : Fin nc → Fin 3 → Prop}
      {adj : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ}
      (eb : Fin nb → ℕ) (ec : Fin nc → ℕ) (i_seed : Fin nb),
      HasFacesState 3 d s nb nc F bw bc wTouch cTouch adj b_ext c_ext →
      (∀ i : Fin nb, wTouch i 0) → (∀ j : Fin nc, cTouch j 0) →
      1 ≤ eb i_seed →
      (∀ t ∈ L, t.1.valid true ∧ t.2.1.valid false ∧ t.2.2 + 2 ≤ t.1.deg ∧ t.2.2 + 2 ≤ t.2.1.deg) →
      ∃ (nb' nc' : ℕ) (hnb : nb ≤ nb') (hnc : nc ≤ nc')
        (bw' : Fin nb' → ℕ) (bc' : Fin nc' → ℕ)
        (wTouch' : Fin nb' → Fin 3 → Prop) (cTouch' : Fin nc' → Fin 3 → Prop)
        (adj' : Fin nb' → Fin nc' → Prop)
        (eb' : Fin nb' → ℕ) (ec' : Fin nc' → ℕ)
        (_ : nb' = nb + L.length) (_ : nc' = nc + L.length),
        (∀ i : Fin nb', wTouch' i 0) ∧ (∀ j : Fin nc', cTouch' j 0) ∧
        (∀ i : Fin nb', bw' i + eb' i =
          if hi : i.val < nb then bw ⟨i.val, hi⟩ + eb ⟨i.val, hi⟩
          else (L[i.val - nb]'(by omega)).1.deg + (L[i.val - nb]'(by omega)).1.dbw) ∧
        (List.ofFn (fun i : Fin nb' => bw' i + eb' i) : Multiset ℕ) =
          (List.ofFn (fun i : Fin nb => bw i + eb i) : Multiset ℕ) +
          (L.map (fun t => t.1.deg + t.1.dbw) : Multiset ℕ) ∧
        (List.ofFn (fun j : Fin nc' => bc' j + ec' j) : Multiset ℕ) =
          (List.ofFn (fun j : Fin nc => bc j + ec j) : Multiset ℕ) +
          (L.map (fun t => t.2.1.deg + t.2.1.dbc) : Multiset ℕ) ∧
        (∑ i : Fin nb', eb' i) = (∑ i : Fin nb, eb i) +
          (L.map (fun t => t.1.deg - 2 - t.2.2)).sum ∧
        (∑ j : Fin nc', ec' j) = (∑ j : Fin nc, ec j) +
          (L.map (fun t => t.2.1.deg - 2 - t.2.2)).sum ∧
        1 ≤ (∑ i : Fin nb', eb' i) ∧
        HasFacesState 3
          (d + 2 * L.length + (L.map (fun t => t.2.2)).sum +
            (L.map (fun t => t.1.dAdd)).sum + (L.map (fun t => t.2.1.dAdd)).sum)
          (s + (L.map (fun t => t.2.2)).sum +
            (L.map (fun t => t.1.ds)).sum + (L.map (fun t => t.2.1.ds)).sum)
          nb' nc'
          (Function.update F 0 (F 0 + 2 * L.length +
            (L.map (fun t => t.1.dF)).sum + (L.map (fun t => t.2.1.dF)).sum))
          bw' bc' wTouch' cTouch' adj'
          (b_ext + (L.map (fun t => t.1.bExt)).sum + (L.map (fun t => t.2.1.bExt)).sum)
          (c_ext + (L.map (fun t => t.1.cExt)).sum + (L.map (fun t => t.2.1.cExt)).sum)
  | [], d, s, nb, nc, F, bw, bc, wTouch, cTouch, adj, b_ext, c_ext, eb, ec, i_seed,
      h, hwt, hct, hseed, _ => by
    have hpos : 1 ≤ ∑ i : Fin nb, eb i :=
      le_trans hseed (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i_seed))
    refine ⟨nb, nc, le_rfl, le_rfl, bw, bc, wTouch, cTouch, adj, eb, ec,
      rfl, rfl, hwt, hct, fun i => by simp [i.isLt], by simp, by simp, by simp, by simp, hpos, ?_⟩
    have hF0 : Function.update F 0 (F 0 + 2 * ([] : List (S5Item × S5Item × ℕ)).length +
        (([] : List (S5Item × S5Item × ℕ)).map (fun t => t.1.dF)).sum +
        (([] : List (S5Item × S5Item × ℕ)).map (fun t => t.2.1.dF)).sum) = F := by
      funext t; by_cases ht : t = 0 <;> simp [ht]
    simpa [hF0] using h
  | (bit, cit, dg) :: rest, d, s, nb, nc, F, bw, bc, wTouch, cTouch, adj, b_ext, c_ext,
      eb, ec, i_seed, h, hwt, hct, hseed, hval => by
    have hv0 := hval (bit, cit, dg) (by simp)
    simp only at hv0
    -- Step 1: black leaf `C_new` onto `i_seed` in Face `0`
    have h1 := facesState_add_black_leaf h i_seed 0 (hwt i_seed)
    have hct1 : ∀ j : Fin (nc + 1), (Fin.snoc (α := fun _ => Fin 3 → Prop) cTouch (fun t => t = (0 : Fin 3)) j) 0 := fun j =>
      Fin.lastCases (by simp) (fun j0 => by simpa using hct j0) j
    -- Step 2: white leaf `W_new` onto `C_new` (`Fin.last nc`) in Face `0`
    have h2 := facesState_add_white_leaf h1 (Fin.last nc) 0 (by simp)
    have hwt2 : ∀ i : Fin (nb + 1), (Fin.snoc (α := fun _ => Fin 3 → Prop) wTouch (fun t => t = (0 : Fin 3)) i) 0 := fun i =>
      Fin.lastCases (by simp) (fun i0 => by simpa using hwt i0) i
    have hadj_new : (fun i : Fin (nb + 1) => fun j : Fin (nc + 1) =>
        i.lastCases (j = Fin.last nc) (fun i0 => j.lastCases (i0 = i_seed) (fun j0 => adj i0 j0)))
        (Fin.last nb) (Fin.last nc) := by simp
    -- Step 3: `dg` digons on `(W_new, C_new)`
    have h3 := facesState_add_digons dg h2 (Fin.last nb) (Fin.last nc) hadj_new
    -- Step 4: apply `bit.ops` onto `W_new` (`Fin.last nb`) on Face `0`
    have h4 := ((facesState_apply_s5Op_rec (s5OpsNodes bit.ops)).2 bit.ops le_rfl h3).1
      hv0.1.2 (Fin.last nb) 0 (by simp)
    -- Step 5: apply `cit.ops` onto `C_new` (`Fin.last nc`) on Face `0`
    have h5 := ((facesState_apply_s5Op_rec (s5OpsNodes cit.ops)).2 cit.ops le_rfl h4).2
      hv0.2.1.2 (Fin.last nc) 0 (by simp)
    let eb1 : Fin (nb + 1) → ℕ :=
      Fin.snoc (Function.update eb i_seed (eb i_seed - 1)) (bit.deg - 1 - dg)
    let ec1 : Fin (nc + 1) → ℕ :=
      Fin.snoc ec (cit.deg - 2 - dg)
    have hseed1 : 1 ≤ eb1 (Fin.last nb) := by dsimp only [eb1]; rw [Fin.snoc_last]; clear * - hv0; omega
    let bw1 : Fin (nb + 1) → ℕ :=
      Function.update (Function.update (Fin.snoc (α := fun _ => ℕ) (Function.update bw i_seed (bw i_seed + 1)) 1)
        (Fin.last nb) (Fin.snoc (α := fun _ => ℕ) (Function.update bw i_seed (bw i_seed + 1)) 1 (Fin.last nb) + dg))
        (Fin.last nb) ((Function.update (Fin.snoc (α := fun _ => ℕ) (Function.update bw i_seed (bw i_seed + 1)) 1)
          (Fin.last nb) (Fin.snoc (α := fun _ => ℕ) (Function.update bw i_seed (bw i_seed + 1)) 1 (Fin.last nb) + dg))
          (Fin.last nb) + bit.dbw)
    let bc1 : Fin (nc + 1) → ℕ :=
      Function.update (Function.update (Function.update (Fin.snoc (α := fun _ => ℕ) bc 1) (Fin.last nc)
        (Fin.snoc (α := fun _ => ℕ) bc 1 (Fin.last nc) + 1)) (Fin.last nc)
        ((Function.update (Fin.snoc (α := fun _ => ℕ) bc 1) (Fin.last nc) (Fin.snoc (α := fun _ => ℕ) bc 1 (Fin.last nc) + 1)) (Fin.last nc) + dg))
        (Fin.last nc) ((Function.update (Function.update (Fin.snoc (α := fun _ => ℕ) bc 1) (Fin.last nc)
          (Fin.snoc (α := fun _ => ℕ) bc 1 (Fin.last nc) + 1)) (Fin.last nc)
          ((Function.update (Fin.snoc (α := fun _ => ℕ) bc 1) (Fin.last nc) (Fin.snoc (α := fun _ => ℕ) bc 1 (Fin.last nc) + 1)) (Fin.last nc) + dg))
          (Fin.last nc) + cit.dbc)
    have hbw1_sum : ∀ i : Fin (nb + 1), bw1 i + eb1 i =
        Fin.snoc (α := fun _ => ℕ) (fun i0 => bw i0 + eb i0) (bit.deg + bit.dbw) i := fun i => by
      refine Fin.lastCases ?_ ?_ i
      · dsimp only [bw1, eb1]; simp only [Function.update_self, Fin.snoc_last]; clear * - hv0; omega
      · intro i0
        have hne : i0.castSucc ≠ Fin.last nb := Fin.castSucc_ne_last i0
        simp only [bw1, eb1, Function.update_of_ne hne, Fin.snoc_castSucc]
        by_cases hi : i0 = i_seed
        · subst hi; simp only [Function.update_self]; clear * - hseed; omega
        · simp [Function.update_of_ne hi]
    have hbc1_sum : ∀ j : Fin (nc + 1), bc1 j + ec1 j =
        Fin.snoc (α := fun _ => ℕ) (fun j0 => bc j0 + ec j0) (cit.deg + cit.dbc) j := fun j => by
      refine Fin.lastCases ?_ ?_ j
      · dsimp only [bc1, ec1]; simp only [Function.update_self, Fin.snoc_last]; clear * - hv0; omega
      · intro j0
        have hne : j0.castSucc ≠ Fin.last nc := Fin.castSucc_ne_last j0
        simp only [bc1, ec1, Function.update_of_ne hne, Fin.snoc_castSucc]
    have heb1_sum : (∑ i : Fin (nb + 1), eb1 i) = (∑ i : Fin nb, eb i) + (bit.deg - 2 - dg) := by
      rw [Fin.sum_univ_castSucc]
      simp only [eb1, Fin.snoc_castSucc, Fin.snoc_last]
      have hupd := Finset.add_sum_erase Finset.univ (fun i => Function.update eb i_seed (eb i_seed - 1) i)
        (Finset.mem_univ i_seed)
      have horig := Finset.add_sum_erase Finset.univ eb (Finset.mem_univ i_seed)
      have heq : ∑ i ∈ Finset.univ.erase i_seed, Function.update eb i_seed (eb i_seed - 1) i =
          ∑ i ∈ Finset.univ.erase i_seed, eb i :=
        Finset.sum_congr rfl (fun i hi => Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _)
      simp only [Function.update_self] at hupd
      omega
    have hec1_sum : (∑ j : Fin (nc + 1), ec1 j) = (∑ j : Fin nc, ec j) + (cit.deg - 2 - dg) := by
      rw [Fin.sum_univ_castSucc]; simp [ec1]
    have hF5 : Function.update (Function.update (Function.update (Function.update F 0 (F 0 + 1)) 0
        ((Function.update F 0 (F 0 + 1)) 0 + 1)) 0
        ((Function.update (Function.update F 0 (F 0 + 1)) 0 ((Function.update F 0 (F 0 + 1)) 0 + 1)) 0 + bit.dF)) 0
        ((Function.update (Function.update (Function.update F 0 (F 0 + 1)) 0
          ((Function.update F 0 (F 0 + 1)) 0 + 1)) 0
          ((Function.update (Function.update F 0 (F 0 + 1)) 0 ((Function.update F 0 (F 0 + 1)) 0 + 1)) 0 + bit.dF)) 0 + cit.dF) =
        Function.update F 0 (F 0 + 2 + bit.dF + cit.dF) := by
      funext t; by_cases ht : t = 0
      · subst ht; simp only [Function.update_self]
      · simp [ht]
    have h5' := facesState_congr rfl hF5 rfl rfl (fun _ _ h' => h') (fun _ _ h' => h') (fun _ _ h' => h') h5
    rcases facesState_3A_pair_chain rest eb1 ec1 (Fin.last nb) h5' hwt2 hct1 hseed1
      (fun t ht => hval t (by simp [ht])) with
      ⟨nb', nc', hnb1, hnc1, bw', bc', wTouch', cTouch', adj', eb', ec',
       hnb'_eq, hnc'_eq, hwt', hct', hbw'_pt, hbw'_ms, hbc'_ms, heb'_sum, hec'_sum, hpos', hst'⟩
    have hF_fin : Function.update (Function.update F 0 (F 0 + 2 + bit.dF + cit.dF)) 0
        (Function.update F 0 (F 0 + 2 + bit.dF + cit.dF) 0 + 2 * rest.length +
          (rest.map (fun t => t.1.dF)).sum + (rest.map (fun t => t.2.1.dF)).sum) =
        Function.update F 0 (F 0 + 2 * ((bit, cit, dg) :: rest).length +
          (((bit, cit, dg) :: rest).map (fun t => t.1.dF)).sum +
          (((bit, cit, dg) :: rest).map (fun t => t.2.1.dF)).sum) := by
      funext t; by_cases ht : t = 0
      · subst ht; simp only [Function.update_self, List.length_cons, List.map_cons, List.sum_cons]; omega
      · simp [ht]
    have hofFn_snoc : ∀ {n : ℕ} (f : Fin n → ℕ) (v : ℕ),
        (List.ofFn (Fin.snoc (α := fun _ => ℕ) f v) : Multiset ℕ) = (List.ofFn f : Multiset ℕ) + {v} := by
      intro n f v
      rw [List.ofFn_succ', Fin.snoc_last]
      have h1 : (fun i : Fin n => Fin.snoc (α := fun _ => ℕ) f v i.castSucc) = f := by
        funext i; simp only [Fin.snoc_castSucc]
      rw [h1]; simp [← Multiset.coe_add]
    refine ⟨nb', nc', by omega, by omega, bw', bc', wTouch', cTouch', adj', eb', ec',
      by simp [hnb'_eq]; omega, by simp [hnc'_eq]; omega, hwt', hct', ?_, ?_, ?_, ?_, ?_, hpos', ?_⟩
    · intro i
      rw [hbw'_pt i]
      split_ifs with h1 h2
      · have := hbw1_sum ⟨i.val, h1⟩
        have heq : (⟨i.val, h1⟩ : Fin (nb + 1)) = (⟨i.val, h2⟩ : Fin nb).castSucc := rfl
        rw [heq, Fin.snoc_castSucc] at this; exact this
      · have hlast : (⟨i.val, h1⟩ : Fin (nb + 1)) = Fin.last nb := by ext; simp; omega
        have := hbw1_sum ⟨i.val, h1⟩; rw [hlast, Fin.snoc_last] at this
        have h0 : i.val - nb = 0 := by omega
        simp only [h0, List.getElem_cons_zero]
        rw [hlast]; exact this
      · omega
      · have hsucc : i.val - nb = (i.val - (nb + 1)) + 1 := by omega
        simp [hsucc]
    · rw [hbw'_ms]
      change (List.ofFn (fun i : Fin (nb + 1) => bw1 i + eb1 i) : Multiset ℕ) + _ = _
      rw [show (fun i : Fin (nb + 1) => bw1 i + eb1 i) =
            Fin.snoc (α := fun _ => ℕ) (fun i0 => bw i0 + eb i0) (bit.deg + bit.dbw) from funext hbw1_sum,
          hofFn_snoc]
      simp only [List.map_cons, ← Multiset.cons_coe, ← Multiset.singleton_add]; abel
    · rw [hbc'_ms]
      change (List.ofFn (fun j : Fin (nc + 1) => bc1 j + ec1 j) : Multiset ℕ) + _ = _
      rw [show (fun j : Fin (nc + 1) => bc1 j + ec1 j) =
            Fin.snoc (α := fun _ => ℕ) (fun j0 => bc j0 + ec j0) (cit.deg + cit.dbc) from funext hbc1_sum,
          hofFn_snoc]
      simp only [List.map_cons, ← Multiset.cons_coe, ← Multiset.singleton_add]; abel
    · rw [heb'_sum, heb1_sum]; simp only [List.map_cons, List.sum_cons]; omega
    · rw [hec'_sum, hec1_sum]; simp only [List.map_cons, List.sum_cons]; omega
    · have hs_eq : ((((s + dg) + s5OpsDS bit.ops) + s5OpsDS cit.ops) + (rest.map (fun t => t.2.2)).sum +
          (rest.map (fun t => t.1.ds)).sum + (rest.map (fun t => t.2.1.ds)).sum) =
          s + (((bit, cit, dg) :: rest).map (fun t => t.2.2)).sum +
            (((bit, cit, dg) :: rest).map (fun t => t.1.ds)).sum +
            (((bit, cit, dg) :: rest).map (fun t => t.2.1.ds)).sum := by
        simp only [List.map_cons, List.sum_cons]; dsimp only [S5Item.ds]; omega
      have hb_eq : (((b_ext + s5OpsBExt bit.ops) + s5OpsBExt cit.ops) + (rest.map (fun t => t.1.bExt)).sum +
          (rest.map (fun t => t.2.1.bExt)).sum) =
          b_ext + (((bit, cit, dg) :: rest).map (fun t => t.1.bExt)).sum +
            (((bit, cit, dg) :: rest).map (fun t => t.2.1.bExt)).sum := by
        simp only [List.map_cons, List.sum_cons]; dsimp only [S5Item.bExt]; abel
      have hc_eq : (((c_ext + s5OpsCExt bit.ops) + s5OpsCExt cit.ops) + (rest.map (fun t => t.1.cExt)).sum +
          (rest.map (fun t => t.2.1.cExt)).sum) =
          c_ext + (((bit, cit, dg) :: rest).map (fun t => t.1.cExt)).sum +
            (((bit, cit, dg) :: rest).map (fun t => t.2.1.cExt)).sum := by
        simp only [List.map_cons, List.sum_cons]; dsimp only [S5Item.cExt]; abel
      rw [hs_eq, hb_eq, hc_eq] at hst'
      refine facesState_congr ?_ hF_fin rfl rfl (fun _ _ h' => h') (fun _ _ h' => h') (fun _ _ h' => h') hst'
      simp only [List.length_cons, List.map_cons, List.sum_cons]; dsimp only [S5Item.dAdd]; omega


private lemma s5_coe_ofFn_eq_sum {n : ℕ} (f : Fin n → ℕ) :
    (List.ofFn f : Multiset ℕ) = ∑ i : Fin n, ({f i} : Multiset ℕ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, Fin.sum_univ_succ, ← ih]
    simp [← Multiset.cons_coe, Multiset.singleton_add]


private lemma s5_coe_map_eq_sum {α : Type*} (L : List α) (f : α → ℕ) :
    (L.map f : Multiset ℕ) = ∑ i : Fin L.length, ({f L[i.val]} : Multiset ℕ) := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    rw [List.map_cons, ← Multiset.cons_coe, ← Multiset.singleton_add, ih]
    exact (Fin.sum_univ_succ (fun i : Fin (a :: rest).length => ({f (a :: rest)[i.val]} : Multiset ℕ))).symm


private lemma s5_list_map_sum_eq_fin_sum {α β : Type*} [AddCommMonoid β]
    (L : List α) (f : α → β) :
    (L.map f).sum = ∑ i : Fin L.length, f L[i.val] := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    rw [List.map_cons, List.sum_cons, ih]
    exact (Fin.sum_univ_succ (fun i : Fin (a :: rest).length => f (a :: rest)[i.val])).symm


private lemma s5_fin_sum_split {α : Type*} [AddCommMonoid α] {n k : ℕ} (hk : k ≤ n)
    (g : Fin n → α) :
    (∑ i : Fin k, g ⟨i.val, by omega⟩) + (∑ j : Fin (n - k), g ⟨k + j.val, by omega⟩) =
      ∑ i : Fin n, g i := by
  have h1 : (∑ i : Fin k, g ⟨i.val, by omega⟩) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), g i := by
    refine Finset.sum_bij (fun i _ => ⟨i.val, by omega⟩) ?_ ?_ ?_ ?_
    · intro i _; simp [i.isLt]
    · intro i₁ _ i₂ _ h; ext; exact congrArg (fun x : Fin n => x.val) h
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨⟨i.val, hi⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  have h2 : (∑ j : Fin (n - k), g ⟨k + j.val, by omega⟩) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i.val < k), g i := by
    refine Finset.sum_bij (fun j _ => ⟨k + j.val, by omega⟩) ?_ ?_ ?_ ?_
    · intro j _; simp
    · intro j₁ _ j₂ _ h; ext; have := congrArg (fun x : Fin n => x.val) h; simp at this; omega
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
      refine ⟨⟨i.val - k, by omega⟩, Finset.mem_univ _, ?_⟩; ext; simp; omega
    · intro _ _; rfl
  rw [h1, h2, Finset.sum_filter_add_sum_filter_not]


private lemma s5_3A_exists_perm {M M₀ d_start d_end eb0 : ℕ}
    (hM0_ge4 : 4 ≤ M₀) (hM0M : M₀ ≤ M)
    (j_start j_end : Fin (M - 1)) (eb_int : List ℕ) (hebl : eb_int.length = M - 1)
    (heb_pos : 1 ≤ eb0 + eb_int.sum)
    (hjs_ne_je : 0 < d_start → 0 < d_end → j_start ≠ j_end) :
    ∃ σ : Equiv.Perm (Fin (M - 1)),
      (0 < d_start → σ ⟨0, by omega⟩ = j_start) ∧
      (0 < d_end → σ ⟨M₀ - 2, by omega⟩ = j_end) ∧
      (1 ≤ eb0 ∨ ∃ u : Fin (M₀ - 1), 1 ≤ eb_int[(σ ⟨u.val, by omega⟩).val]'(by omega)) := by
  let i0_t : Fin (M - 1) := ⟨0, by omega⟩
  let i1_t : Fin (M - 1) := ⟨1, by omega⟩
  let i2_t : Fin (M - 1) := ⟨M₀ - 2, by omega⟩
  have hi_ne02 : i0_t ≠ i2_t := by intro h; have := congrArg Fin.val h; simp [i0_t, i2_t] at this; omega
  have hi_ne10 : i1_t ≠ i0_t := by intro h; have := congrArg Fin.val h; simp [i1_t, i0_t] at this
  have hi_ne12 : i1_t ≠ i2_t := by intro h; have := congrArg Fin.val h; simp [i1_t, i2_t] at this; omega
  have hhas_eb : 1 ≤ eb0 ∨ ∃ k : Fin (M - 1), 1 ≤ eb_int[k.val]'(by omega) := by
    by_cases h0 : 1 ≤ eb0
    · exact Or.inl h0
    · right
      by_contra hno; push Not at hno
      have hzero : eb_int.sum = 0 := List.sum_eq_zero (fun x hx => by
        rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
        have := hno ⟨i, by omega⟩; simp at this; omega)
      omega
  let σ₁ : Equiv.Perm (Fin (M - 1)) := if 0 < d_start then Equiv.swap i0_t j_start else 1
  have hσ1_0 : 0 < d_start → σ₁ i0_t = j_start := fun h => by simp [σ₁, h]
  let j_e1 : Fin (M - 1) := σ₁.symm j_end
  let σ₂ : Equiv.Perm (Fin (M - 1)) := if 0 < d_end then σ₁ * Equiv.swap i2_t j_e1 else σ₁
  have hσ2_0 : 0 < d_start → σ₂ i0_t = j_start := fun hs => by
    by_cases he : 0 < d_end
    · have hne1 : i0_t ≠ j_e1 := by
        intro heq
        have : σ₁ i0_t = j_end := by rw [heq]; exact σ₁.apply_symm_apply j_end
        exact hjs_ne_je hs he ((hσ1_0 hs).symm.trans this)
      simp only [σ₂, if_pos he, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hi_ne02 hne1]
      exact hσ1_0 hs
    · simp only [σ₂, if_neg he]; exact hσ1_0 hs
  have hσ2_2 : 0 < d_end → σ₂ i2_t = j_end := fun he => by
    simp only [σ₂, if_pos he, Equiv.Perm.mul_apply, Equiv.swap_apply_left, j_e1, Equiv.apply_symm_apply]
  rcases hhas_eb with h0 | ⟨k_eb, hk_eb⟩
  · exact ⟨σ₂, hσ2_0, hσ2_2, Or.inl h0⟩
  · let u_eb : Fin (M - 1) := σ₂.symm k_eb
    by_cases hu : u_eb.val < M₀ - 1
    · refine ⟨σ₂, hσ2_0, hσ2_2, Or.inr ⟨⟨u_eb.val, hu⟩, ?_⟩⟩
      have hval : (σ₂ ⟨u_eb.val, by omega⟩).val = k_eb.val :=
        congrArg Fin.val (by simp [u_eb])
      simp only [hval]; exact hk_eb
    · refine ⟨σ₂ * Equiv.swap i1_t u_eb, ?_, ?_, Or.inr ⟨⟨1, by omega⟩, ?_⟩⟩
      · intro hs
        have hne_u : i0_t ≠ u_eb := by intro h; have := congrArg Fin.val h; simp [i0_t] at this; omega
        rw [Equiv.Perm.mul_apply]
        have h0 : (⟨0, by omega⟩ : Fin (M - 1)) = i0_t := rfl
        rw [h0, Equiv.swap_apply_of_ne_of_ne hi_ne10.symm hne_u]
        exact hσ2_0 hs
      · intro he
        have hne_u : i2_t ≠ u_eb := by intro h; have := congrArg Fin.val h; simp [i2_t] at this; omega
        rw [Equiv.Perm.mul_apply]
        have h2 : (⟨M₀ - 2, by omega⟩ : Fin (M - 1)) = i2_t := rfl
        rw [h2, Equiv.swap_apply_of_ne_of_ne hi_ne12.symm hne_u]
        exact hσ2_2 he
      · have hval : ((σ₂ * Equiv.swap i1_t u_eb) ⟨1, by omega⟩).val = k_eb.val := by
          have h1 : (σ₂ * Equiv.swap i1_t u_eb) i1_t = k_eb := by
            simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, u_eb, Equiv.apply_symm_apply]
          exact congrArg Fin.val h1
        simp only [hval]; exact hk_eb


private def s5_3A_dg_mat {M₀ : ℕ} (d_00 d_start d_end : ℕ) (d_fn : Fin (M₀ - 1) → ℕ)
    (i j : Fin M₀) : ℕ :=
  if i.val = 0 ∧ j.val = 0 then d_00
  else if i.val = 0 ∧ j.val = 1 then d_start
  else if i.val = M₀ - 1 ∧ j.val = 0 then d_end
  else if hi : 1 ≤ i.val ∧ i = j then d_fn ⟨i.val - 1, by omega⟩
  else 0


private lemma s5_3A_dg_row {M₀ : ℕ} (hM0 : 4 ≤ M₀) (d_00 d_start d_end : ℕ)
    (d_fn : Fin (M₀ - 1) → ℕ) (i : Fin M₀) :
    (∑ j : Fin M₀, s5_3A_dg_mat d_00 d_start d_end d_fn i j) =
      if i.val = 0 then d_00 + d_start
      else if i.val = M₀ - 1 then d_end + d_fn ⟨i.val - 1, by omega⟩
      else d_fn ⟨i.val - 1, by omega⟩ := by
  by_cases hi0 : i.val = 0
  · let j0 : Fin M₀ := ⟨0, by omega⟩
    let j1 : Fin M₀ := ⟨1, by omega⟩
    have hne : j0 ≠ j1 := by intro h; have := congrArg Fin.val h; simp [j0, j1] at this
    rw [← Finset.sum_subset (Finset.subset_univ ({j0, j1} : Finset (Fin M₀)))]
    · rw [Finset.sum_pair hne]; simp [s5_3A_dg_mat, hi0, j0, j1]
    · intro j _ hj; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      have hj0 : j.val ≠ 0 := fun h => hj.1 (Fin.ext h)
      have hj1 : j.val ≠ 1 := fun h => hj.2 (Fin.ext h)
      simp [s5_3A_dg_mat, hi0, hj0, hj1]
  · by_cases hiM : i.val = M₀ - 1
    · let j0 : Fin M₀ := ⟨0, by omega⟩
      have hne : j0 ≠ i := by intro h; have := congrArg Fin.val h; simp [j0] at this; omega
      rw [← Finset.sum_subset (Finset.subset_univ ({j0, i} : Finset (Fin M₀)))]
      · rw [Finset.sum_pair hne]
        have hM1_ne0 : M₀ - 1 ≠ 0 := by omega
        have hM1_ge1 : 1 ≤ M₀ - 1 := by omega
        simp [s5_3A_dg_mat, hiM, j0, hM1_ne0, hM1_ge1]
      · intro j _ hj; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        have hj0 : j.val ≠ 0 := fun h => hj.1 (Fin.ext h)
        simp [s5_3A_dg_mat, hi0, hj0, Ne.symm hj.2]
    · rw [Finset.sum_eq_single i]
      · have hi1 : 1 ≤ i.val := by omega
        simp [s5_3A_dg_mat, hi0, hiM, hi1]
      · intro j _ hji; simp [s5_3A_dg_mat, hi0, hiM, Ne.symm hji]
      · intro h; exact (h (Finset.mem_univ _)).elim


private lemma s5_3A_dg_col {M₀ : ℕ} (hM0 : 4 ≤ M₀) (d_00 d_start d_end : ℕ)
    (d_fn : Fin (M₀ - 1) → ℕ) (j : Fin M₀) :
    (∑ i : Fin M₀, s5_3A_dg_mat d_00 d_start d_end d_fn i j) =
      if j.val = 0 then d_00 + d_end
      else if j.val = 1 then d_start + d_fn ⟨j.val - 1, by omega⟩
      else d_fn ⟨j.val - 1, by omega⟩ := by
  by_cases hj0 : j.val = 0
  · let i0 : Fin M₀ := ⟨0, by omega⟩
    let iM : Fin M₀ := ⟨M₀ - 1, by omega⟩
    have hne : i0 ≠ iM := by intro h; have := congrArg Fin.val h; simp [i0, iM] at this; omega
    rw [← Finset.sum_subset (Finset.subset_univ ({i0, iM} : Finset (Fin M₀)))]
    · rw [Finset.sum_pair hne]; simp [s5_3A_dg_mat, hj0, i0, iM]; omega
    · intro i _ hi; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      have hi0 : i.val ≠ 0 := fun h => hi.1 (Fin.ext h)
      have hiM : i.val ≠ M₀ - 1 := fun h => hi.2 (Fin.ext h)
      have hij : i ≠ j := fun h => hi0 (by rw [h]; exact hj0)
      simp [s5_3A_dg_mat, hj0, hi0, hiM, hij]
  · by_cases hj1 : j.val = 1
    · let i0 : Fin M₀ := ⟨0, by omega⟩
      have hne : i0 ≠ j := by intro h; have := congrArg Fin.val h; simp [i0] at this; omega
      rw [← Finset.sum_subset (Finset.subset_univ ({i0, j} : Finset (Fin M₀)))]
      · rw [Finset.sum_pair hne]
        simp [s5_3A_dg_mat, hj1, i0]
      · intro i _ hi; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        have hi0 : i.val ≠ 0 := fun h => hi.1 (Fin.ext h)
        simp [s5_3A_dg_mat, hj0, hi0, hi.2]
    · rw [Finset.sum_eq_single j]
      · have hj1' : 1 ≤ j.val := by omega
        simp [s5_3A_dg_mat, hj0, hj1, hj1']
      · intro i _ hij; simp [s5_3A_dg_mat, hj0, hj1, hij]
      · intro h; exact (h (Finset.mem_univ _)).elim


private lemma s5_3A_dg_tot {M₀ : ℕ} (hM0 : 4 ≤ M₀) (d_00 d_start d_end : ℕ)
    (d_fn : Fin (M₀ - 1) → ℕ) :
    (∑ i : Fin M₀, ∑ j : Fin M₀, s5_3A_dg_mat d_00 d_start d_end d_fn i j) =
      d_00 + d_start + d_end + ∑ u : Fin (M₀ - 1), d_fn u := by
  have hM0_succ : M₀ = (M₀ - 1) + 1 := by omega
  rw [← Fin.sum_congr' (fun i => ∑ j, s5_3A_dg_mat d_00 d_start d_end d_fn i j) hM0_succ.symm,
    Fin.sum_univ_succ]
  have h0 : ∑ j : Fin M₀, s5_3A_dg_mat d_00 d_start d_end d_fn (Fin.cast hM0_succ.symm 0) j =
      d_00 + d_start := by
    rw [s5_3A_dg_row hM0]; simp
  rw [h0]
  let ulast : Fin (M₀ - 1) := ⟨M₀ - 2, by omega⟩
  have hrest : (∑ u : Fin (M₀ - 1), ∑ j : Fin M₀,
      s5_3A_dg_mat d_00 d_start d_end d_fn (Fin.cast hM0_succ.symm u.succ) j) =
      d_end + ∑ u : Fin (M₀ - 1), d_fn u := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ulast),
      ← Finset.add_sum_erase Finset.univ d_fn (Finset.mem_univ ulast)]
    have hl : ∑ j : Fin M₀, s5_3A_dg_mat d_00 d_start d_end d_fn (Fin.cast hM0_succ.symm ulast.succ) j =
        d_end + d_fn ulast := by
      have h1 : M₀ - 2 + 1 = M₀ - 1 := by omega
      have hne0 : M₀ - 1 ≠ 0 := by omega
      have hsub : M₀ - 1 - 1 = M₀ - 2 := by omega
      rw [s5_3A_dg_row hM0]; simp [ulast, h1, hne0, hsub]
    have hoth : ∑ u ∈ Finset.univ.erase ulast, ∑ j : Fin M₀,
        s5_3A_dg_mat d_00 d_start d_end d_fn (Fin.cast hM0_succ.symm u.succ) j =
        ∑ u ∈ Finset.univ.erase ulast, d_fn u := by
      refine Finset.sum_congr rfl (fun u hu => ?_)
      have hne : u ≠ ulast := (Finset.mem_erase.mp hu).1
      have hlt : u.val ≠ M₀ - 2 := fun h => hne (Fin.ext h)
      have hneM : u.val + 1 ≠ M₀ - 1 := by omega
      rw [s5_3A_dg_row hM0]; simp [hneM]
    rw [hl, hoth]; omega
  rw [hrest]; omega


private lemma s5_recomb_items {α : Type*} [AddCommMonoid α] {M M₀ : ℕ}
    (hM0 : 1 ≤ M₀) (hM0M : M₀ ≤ M) (L : List S5Item) (hL : L.length = M)
    (σ : Equiv.Perm (Fin (M - 1))) (f : S5Item → α) :
    (∑ i : Fin M₀, f (if hi : i.val = 0 then L[0]'(by omega)
      else L[(σ ⟨i.val - 1, by omega⟩).val + 1]'(by omega))) +
    (∑ k : Fin (M - M₀), f (L[(σ ⟨M₀ - 1 + k.val, by omega⟩).val + 1]'(by omega))) =
    (L.map f).sum := by
  have hM0_s : M₀ = (M₀ - 1) + 1 := by omega
  have hLM : (M - 1) + 1 = L.length := by omega
  have h1 : (∑ i : Fin M₀, f (if hi : i.val = 0 then L[0]'(by omega)
      else L[(σ ⟨i.val - 1, by omega⟩).val + 1]'(by omega))) =
      f (L[0]'(by omega)) + ∑ u : Fin (M₀ - 1), f (L[(σ ⟨u.val, by omega⟩).val + 1]'(by omega)) := by
    rw [← Fin.sum_congr' _ hM0_s.symm, Fin.sum_univ_succ]
    congr 1
  have h3 : (L.map f).sum =
      f (L[0]'(by omega)) + ∑ u : Fin (M - 1), f (L[u.val + 1]'(by omega)) := by
    rw [s5_list_map_sum_eq_fin_sum, ← Fin.sum_congr' _ hLM, Fin.sum_univ_succ]
    simp only [Fin.val_cast, Fin.val_zero, Fin.val_succ]
  have hsp := s5_fin_sum_split (n := M - 1) (k := M₀ - 1) (by omega)
    (fun u : Fin (M - 1) => f (L[(σ u).val + 1]'(by omega)))
  have hperm : (∑ u : Fin (M - 1), f (L[(σ u).val + 1]'(by omega))) =
      ∑ u : Fin (M - 1), f (L[u.val + 1]'(by omega)) :=
    Equiv.sum_comp σ (fun u : Fin (M - 1) => f (L[u.val + 1]'(by omega)))
  have hnm : (M - 1) - (M₀ - 1) = M - M₀ := by omega
  rw [h1, h3, add_assoc, ← hperm, ← hsp]
  congr 1; congr 1
  exact Fintype.sum_equiv (finCongr hnm.symm) _ _ (fun _ => rfl)


private lemma s5_recomb_nat {M M₀ : ℕ} (hM0 : 1 ≤ M₀) (hM0M : M₀ ≤ M)
    (L : List ℕ) (hL : L.length = M - 1) (σ : Equiv.Perm (Fin (M - 1))) :
    (∑ u : Fin (M₀ - 1), L[(σ ⟨u.val, by omega⟩).val]'(by omega)) +
    (∑ k : Fin (M - M₀), L[(σ ⟨M₀ - 1 + k.val, by omega⟩).val]'(by omega)) = L.sum := by
  have hsp := s5_fin_sum_split (n := M - 1) (k := M₀ - 1) (by omega)
    (fun u : Fin (M - 1) => L[(σ u).val]'(by omega))
  have hperm : (∑ u : Fin (M - 1), L[(σ u).val]'(by omega)) =
      ∑ u : Fin (M - 1), L[u.val]'(by omega) :=
    Equiv.sum_comp σ (fun u : Fin (M - 1) => L[u.val]'(by omega))
  have hLsum : L.sum = ∑ u : Fin (M - 1), L[u.val]'(by omega) := by
    have h1 := s5_list_map_sum_eq_fin_sum L id
    simp only [List.map_id, id_eq] at h1
    rw [h1]; exact Fintype.sum_equiv (finCongr hL) _ _ (fun _ => rfl)
  have hnm : (M - 1) - (M₀ - 1) = M - M₀ := by omega
  rw [hLsum, ← hperm, ← hsp]
  congr 1
  exact Fintype.sum_equiv (finCongr hnm.symm) _ _ (fun _ => rfl)


private lemma s5_items_dAdd_eq (side : Bool) :
    ∀ (L : List S5Item), (∀ it ∈ L, it.valid side) →
      (L.map S5Item.dAdd).sum = s5ItemsDF L + s5ItemsDS L
  | [], _ => by simp [s5ItemsDF, s5ItemsDS]
  | a :: rest, hL => by
    have h0 : a.dF + a.ds = a.dAdd :=
      (s5Op_dF_add_ds_and_list (s5OpsNodes a.ops)).2 side _ le_rfl (hL a (by simp)).2
    have hr := s5_items_dAdd_eq side rest (fun it hit => hL it (by simp [hit]))
    simp only [s5ItemsDF, s5ItemsDS, List.map_cons, List.sum_cons] at hr ⊢; omega


private def s5CoreItem {M M₀ : ℕ} (hM0 : 1 ≤ M₀) (hM0M : M₀ ≤ M) (L : List S5Item)
    (hL : L.length = M) (σ : Equiv.Perm (Fin (M - 1))) (i : Fin M₀) : S5Item :=
  if hi : i.val = 0 then L[0]'(by omega)
  else L[(σ ⟨i.val - 1, by omega⟩).val + 1]'(by omega)


private def s5CoreNat {M M₀ : ℕ} (hM0M : M₀ ≤ M) (e0 : ℕ) (L : List ℕ)
    (hL : L.length = M - 1) (σ : Equiv.Perm (Fin (M - 1))) (i : Fin M₀) : ℕ :=
  if hi : i.val = 0 then e0
  else L[(σ ⟨i.val - 1, by omega⟩).val]'(by omega)


private lemma s5_3A_build_Lout {M M₀ d_00 d_start d_end sr : ℕ}
    (eb0 ec0 : ℕ)
    (hM0_ge4 : 4 ≤ M₀) (hM0M : M₀ ≤ M)
    (b_cur c_in : List S5Item) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hc_all : ∀ it ∈ c_in, it.valid false)
    (j_start j_end : Fin (M - 1)) (d_int eb_int ec_int : List ℕ)
    (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1)
    (hsr_sum : d_00 + d_start + d_end + d_int.sum = sr)
    (hpt : ∀ i (hi : i < M - 1),
      2 + d_int[i]'(by omega) + (if i = j_end.val then d_end else 0) + eb_int[i]'(by omega) =
        (b_cur[i + 1]'(by omega)).deg ∧
      2 + d_int[i]'(by omega) + (if i = j_start.val then d_start else 0) + ec_int[i]'(by omega) =
        (c_in[i + 1]'(by omega)).deg)
    (σ : Equiv.Perm (Fin (M - 1)))
    (hσ_s : 0 < d_start → σ ⟨0, by omega⟩ = j_start)
    (hσ_e : 0 < d_end → σ ⟨M₀ - 2, by omega⟩ = j_end) :
    ∃ L_out : List (S5Item × S5Item × ℕ),
      L_out.length = M - M₀ ∧
      (∀ x ∈ L_out,
        x.1.valid true ∧ x.2.1.valid false ∧ x.2.2 + 2 ≤ x.1.deg ∧ x.2.2 + 2 ≤ x.2.1.deg) ∧
      (∀ {α : Type} [AddCommMonoid α] (f : S5Item → α),
        (∑ i : Fin M₀, f (s5CoreItem (by omega) hM0M b_cur hblen σ i)) +
          (L_out.map (fun x => f x.1)).sum = (b_cur.map f).sum) ∧
      (∀ {α : Type} [AddCommMonoid α] (f : S5Item → α),
        (∑ j : Fin M₀, f (s5CoreItem (by omega) hM0M c_in hclen σ j)) +
          (L_out.map (fun x => f x.2.1)).sum = (c_in.map f).sum) ∧
      (∑ i : Fin M₀, s5CoreNat hM0M eb0 eb_int hebl σ i) +
        (L_out.map (fun x => x.1.deg - 2 - x.2.2)).sum = eb0 + eb_int.sum ∧
      (∑ j : Fin M₀, s5CoreNat hM0M ec0 ec_int hecl σ j) +
        (L_out.map (fun x => x.2.1.deg - 2 - x.2.2)).sum = ec0 + ec_int.sum ∧
      (d_00 + d_start + d_end + ∑ u : Fin (M₀ - 1), d_int[(σ ⟨u.val, by omega⟩).val]'(by omega)) +
        (L_out.map (fun x => x.2.2)).sum = sr := by
  let L_out : List (S5Item × S5Item × ℕ) := List.ofFn (fun k : Fin (M - M₀) =>
    let u : Fin (M - 1) := ⟨M₀ - 1 + k.val, by omega⟩
    (b_cur[(σ u).val + 1]'(by omega), c_in[(σ u).val + 1]'(by omega), d_int[(σ u).val]'(by omega)))
  have hLlen : L_out.length = M - M₀ := by simp [L_out]
  have hL_val : ∀ x ∈ L_out,
      x.1.valid true ∧ x.2.1.valid false ∧ x.2.2 + 2 ≤ x.1.deg ∧ x.2.2 + 2 ≤ x.2.1.deg := by
    intro x hx; rcases List.mem_ofFn.mp hx with ⟨k, rfl⟩
    let u : Fin (M - 1) := ⟨M₀ - 1 + k.val, by omega⟩
    have hpt_u := hpt (σ u).val (σ u).isLt
    dsimp only [u] at hpt_u
    exact ⟨hb_all _ (List.getElem_mem _), hc_all _ (List.getElem_mem _),
      by dsimp only; clear * - hpt_u; omega, by dsimp only; clear * - hpt_u; omega⟩
  have hL_eb : ∀ k : Fin (M - M₀),
      let u : Fin (M - 1) := ⟨M₀ - 1 + k.val, by omega⟩
      (b_cur[(σ u).val + 1]'(by omega)).deg - 2 - d_int[(σ u).val]'(by omega) =
        eb_int[(σ u).val]'(by omega) := fun k => by
    let u : Fin (M - 1) := ⟨M₀ - 1 + k.val, by omega⟩
    have hpt_u := (hpt (σ u).val (σ u).isLt).1
    have hu_ne : u ≠ ⟨M₀ - 2, by omega⟩ := by intro h; have := congrArg Fin.val h; simp [u] at this; omega
    have hde_if : (if (σ u).val = j_end.val then d_end else 0) = 0 := by
      by_cases hde0 : d_end = 0
      · simp [hde0]
      · have h1 := hσ_e (by omega)
        have hne : (σ u).val ≠ j_end.val := fun heq => hu_ne (σ.injective ((Fin.ext heq).trans h1.symm))
        simp [hne]
    rw [hde_if] at hpt_u; dsimp only [u] at hpt_u; clear * - hpt_u; omega
  have hL_ec : ∀ k : Fin (M - M₀),
      let u : Fin (M - 1) := ⟨M₀ - 1 + k.val, by omega⟩
      (c_in[(σ u).val + 1]'(by omega)).deg - 2 - d_int[(σ u).val]'(by omega) =
        ec_int[(σ u).val]'(by omega) := fun k => by
    let u : Fin (M - 1) := ⟨M₀ - 1 + k.val, by omega⟩
    have hpt_u := (hpt (σ u).val (σ u).isLt).2
    have hu_ne : u ≠ ⟨0, by omega⟩ := by intro h; have := congrArg Fin.val h; simp [u] at this; omega
    have hds_if : (if (σ u).val = j_start.val then d_start else 0) = 0 := by
      by_cases hds0 : d_start = 0
      · simp [hds0]
      · have h1 := hσ_s (by omega)
        have hne : (σ u).val ≠ j_start.val := fun heq => hu_ne (σ.injective ((Fin.ext heq).trans h1.symm))
        simp [hne]
    rw [hds_if] at hpt_u; dsimp only [u] at hpt_u; clear * - hpt_u; omega
  have hM0_s : M₀ = (M₀ - 1) + 1 := by omega
  refine ⟨L_out, hLlen, hL_val, ?_, ?_, ?_, ?_, ?_⟩
  · intro α _ f
    have h2 : (L_out.map (fun x => f x.1)).sum =
        ∑ k : Fin (M - M₀), f (b_cur[(σ ⟨M₀ - 1 + k.val, by omega⟩).val + 1]'(by omega)) := by
      rw [s5_list_map_sum_eq_fin_sum]
      exact Fintype.sum_equiv (finCongr hLlen) _ _ (fun k => by simp [L_out])
    rw [h2]; exact s5_recomb_items (by omega) hM0M b_cur hblen σ f
  · intro α _ f
    have h2 : (L_out.map (fun x => f x.2.1)).sum =
        ∑ k : Fin (M - M₀), f (c_in[(σ ⟨M₀ - 1 + k.val, by omega⟩).val + 1]'(by omega)) := by
      rw [s5_list_map_sum_eq_fin_sum]
      exact Fintype.sum_equiv (finCongr hLlen) _ _ (fun k => by simp [L_out])
    rw [h2]; exact s5_recomb_items (by omega) hM0M c_in hclen σ f
  · have h1 : (∑ i : Fin M₀, s5CoreNat hM0M eb0 eb_int hebl σ i) =
        eb0 + ∑ u : Fin (M₀ - 1), eb_int[(σ ⟨u.val, by omega⟩).val]'(by omega) := by
      rw [← Fin.sum_congr' _ hM0_s.symm, Fin.sum_univ_succ]
      congr 1
    have h2 : (L_out.map (fun x => x.1.deg - 2 - x.2.2)).sum =
        ∑ k : Fin (M - M₀), eb_int[(σ ⟨M₀ - 1 + k.val, by omega⟩).val]'(by omega) := by
      rw [s5_list_map_sum_eq_fin_sum]
      exact Fintype.sum_equiv (finCongr hLlen) _ _ (fun k => by simpa [L_out] using hL_eb (finCongr hLlen k))
    rw [h1, h2, add_assoc, s5_recomb_nat (by omega) hM0M eb_int hebl σ]
  · have h1 : (∑ j : Fin M₀, s5CoreNat hM0M ec0 ec_int hecl σ j) =
        ec0 + ∑ u : Fin (M₀ - 1), ec_int[(σ ⟨u.val, by omega⟩).val]'(by omega) := by
      rw [← Fin.sum_congr' _ hM0_s.symm, Fin.sum_univ_succ]
      congr 1
    have h2 : (L_out.map (fun x => x.2.1.deg - 2 - x.2.2)).sum =
        ∑ k : Fin (M - M₀), ec_int[(σ ⟨M₀ - 1 + k.val, by omega⟩).val]'(by omega) := by
      rw [s5_list_map_sum_eq_fin_sum]
      exact Fintype.sum_equiv (finCongr hLlen) _ _ (fun k => by simpa [L_out] using hL_ec (finCongr hLlen k))
    rw [h1, h2, add_assoc, s5_recomb_nat (by omega) hM0M ec_int hecl σ]
  · have h2 : (L_out.map (fun x => x.2.2)).sum =
        ∑ k : Fin (M - M₀), d_int[(σ ⟨M₀ - 1 + k.val, by omega⟩).val]'(by omega) := by
      rw [s5_list_map_sum_eq_fin_sum]
      exact Fintype.sum_equiv (finCongr hLlen) _ _ (fun k => by simp [L_out])
    rw [h2, add_assoc, s5_recomb_nat (by omega) hM0M d_int hdil σ]; exact hsr_sum


private lemma s5_3A_core_finish {d M M₀ p q t sr b₁ c₁ d_core s_core d_dg_core : ℕ}
    (hM0M : M₀ ≤ M) (hM0_def : M₀ = p + q - 1) (hp2 : 2 ≤ p) (hq3 : 3 ≤ q)
    (b_cur c_in : List S5Item) (co : List ℕ)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hc_all : ∀ it ∈ c_in, it.valid false)
    (hco_pos : ∀ y ∈ co, 2 ≤ y)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF b_cur + s5ItemsDF c_in + b₁ + c₁ + co.length)
    (hd : d = p + q + t + sr + s5ItemsDS b_cur + s5ItemsDS c_in)
    (b_core c_core : Fin M₀ → S5Item)
    (L_out : List (S5Item × S5Item × ℕ)) (hLlen : L_out.length = M - M₀)
    (hL_val : ∀ x ∈ L_out,
      x.1.valid true ∧ x.2.1.valid false ∧ x.2.2 + 2 ≤ x.1.deg ∧ x.2.2 + 2 ≤ x.2.1.deg)
    (hrecomb_b : ∀ {α : Type} [AddCommMonoid α] (f : S5Item → α),
      (∑ i : Fin M₀, f (b_core i)) + (L_out.map (fun x => f x.1)).sum = (b_cur.map f).sum)
    (hrecomb_c : ∀ {α : Type} [AddCommMonoid α] (f : S5Item → α),
      (∑ j : Fin M₀, f (c_core j)) + (L_out.map (fun x => f x.2.1)).sum = (c_in.map f).sum)
    {bw0 bc0 : Fin M₀ → ℕ} {wTouch0 cTouch0 : Fin M₀ → Fin 3 → Prop}
    {adj0 : Fin M₀ → Fin M₀ → Prop} {b_ext0 c_ext0 : Multiset ℕ} {F0 : Fin 3 → ℕ}
    (eb_core ec_core : Fin M₀ → ℕ)
    (heb_all : (∑ i : Fin M₀, eb_core i) +
      (L_out.map (fun x => x.1.deg - 2 - x.2.2)).sum = co.length + c₁)
    (hec_all : (∑ j : Fin M₀, ec_core j) +
      (L_out.map (fun x => x.2.1.deg - 2 - x.2.2)).sum + co.sum = co.length + b₁)
    (hdg_all : d_dg_core + (L_out.map (fun x => x.2.2)).sum = sr)
    (i_seed : Fin M₀) (hi_seed : 1 ≤ eb_core i_seed)
    (h3 : HasFacesState 3 d_core s_core M₀ M₀ F0 bw0 bc0 wTouch0 cTouch0 adj0 b_ext0 c_ext0)
    (hwt0 : ∀ i : Fin M₀, wTouch0 i 0) (hct0 : ∀ j : Fin M₀, cTouch0 j 0)
    (hd_core_eq : d_core = 2 * M₀ + 1 + d_dg_core +
      (∑ i : Fin M₀, (b_core i).dAdd) + (∑ j : Fin M₀, (c_core j).dAdd))
    (hs_core_eq : s_core = d_dg_core +
      (∑ i : Fin M₀, (b_core i).ds) + (∑ j : Fin M₀, (c_core j).ds))
    (hF0_0 : F0 0 = M₀ + (∑ i : Fin M₀, (b_core i).dF) + (∑ j : Fin M₀, (c_core j).dF))
    (hF0_1 : F0 1 = p) (hF0_2 : F0 2 = q)
    (hbw_core : ∀ i : Fin M₀, bw0 i + eb_core i = (b_core i).deg + (b_core i).dbw)
    (hbc_core : ∀ j : Fin M₀, bc0 j + ec_core j = (c_core j).deg + (c_core j).dbc)
    (hbext0 : b_ext0 = (∑ i : Fin M₀, (b_core i).bExt) + (∑ j : Fin M₀, (c_core j).bExt))
    (hcext0 : c_ext0 = (∑ i : Fin M₀, (b_core i).cExt) + (∑ j : Fin M₀, (c_core j).cExt)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ
        Multiset.replicate (sr + s5ItemsDS b_cur + s5ItemsDS c_in) 1 ∧
      fullCycleType y = s5ItemsWMs b_cur + s5ItemsBExt b_cur + s5ItemsBExt c_in +
        Multiset.replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs c_in + s5ItemsCExt b_cur + s5ItemsCExt c_in +
        (co : Multiset ℕ) + Multiset.replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases facesState_3A_pair_chain L_out eb_core ec_core i_seed h3 hwt0 hct0 hi_seed hL_val with
    ⟨nb1, nc1, _, _, bw1, bc1, wTouch1, cTouch1, adj1, eb1, ec1,
     _, _, hwt1, hct1, _, hbw1_ms, hbc1_ms, heb1_sum, hec1_sum, hpos1, hst1⟩
  have heb1_tot : (∑ i : Fin nb1, eb1 i) = co.length + c₁ := heb1_sum.trans heb_all
  have hec1_tot : (∑ j : Fin nc1, ec1 j) + co.sum = co.length + b₁ := by
    rw [hec1_sum]; exact hec_all
  have hdf_b := hrecomb_b S5Item.dF
  have hdf_c := hrecomb_c S5Item.dF
  have hds_b := hrecomb_b S5Item.ds
  have hds_c := hrecomb_c S5Item.ds
  have hdadd_b : (∑ i : Fin M₀, (b_core i).dAdd) +
      (L_out.map (fun x => x.1.dAdd)).sum = s5ItemsDF b_cur + s5ItemsDS b_cur :=
    (hrecomb_b S5Item.dAdd).trans (s5_items_dAdd_eq true b_cur hb_all)
  have hdadd_c : (∑ j : Fin M₀, (c_core j).dAdd) +
      (L_out.map (fun x => x.2.1.dAdd)).sum = s5ItemsDF c_in + s5ItemsDS c_in :=
    (hrecomb_c S5Item.dAdd).trans (s5_items_dAdd_eq false c_in hc_all)
  let m := b₁ + c₁ + co.length
  let B_in : Multiset ℕ := Multiset.replicate b₁ 1
  let C_in : Multiset ℕ := (co : Multiset ℕ) + Multiset.replicate c₁ 1
  have hB_card : B_in.card + C_in.card = m := by
    simp only [B_in, C_in, Multiset.card_add, Multiset.card_replicate, Multiset.coe_card, m]
    clear * - ; omega
  have hB_sum : (∑ i : Fin nb1, eb1 i) + B_in.sum = m := by
    simp only [B_in, Multiset.sum_replicate, smul_eq_mul, mul_one, m]
    clear * - heb1_tot; omega
  have hC_sum : (∑ j : Fin nc1, ec1 j) + C_in.sum = m := by
    simp only [C_in, Multiset.sum_add, Multiset.sum_coe, Multiset.sum_replicate,
      smul_eq_mul, mul_one, m]
    clear * - hec1_tot; omega
  rcases facesState_grow_forest_face m (0 : Fin 3) eb1 ec1 B_in C_in hst1
    (fun i _ => hwt1 i) (fun j _ => hct1 j) hB_card
    (fun x hx => by simp only [B_in, Multiset.mem_replicate] at hx; clear * - hx; omega)
    (fun y hy => by
      simp only [C_in, Multiset.mem_add, Multiset.mem_coe, Multiset.mem_replicate] at hy
      rcases hy with h | ⟨_, rfl⟩
      · have := hco_pos y h; clear * - this; omega
      · exact Nat.zero_lt_one)
    hB_sum hC_sum (fun _ => by clear * - hpos1; omega) with
    ⟨nb2, nc2, _, _, bw2, bc2, _, _, _, _, _, hbw2_ms, hbc2_ms, _, _, _, _, _, hst2⟩
  rcases facesState_to_realizable hst2 with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  have hdtot : (d_core + 2 * L_out.length + (L_out.map (fun x => x.2.2)).sum +
      (L_out.map (fun x => x.1.dAdd)).sum + (L_out.map (fun x => x.2.1.dAdd)).sum) + m = d := by
    rw [hd_core_eq]; dsimp only [m]
    clear * - hd hsum_f hdg_all hdadd_b hdadd_c hLlen hM0M hM0_def hp2 hq3; omega
  refine realizable_cast hdtot ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx]
    have hF_fin : Function.update (Function.update F0 0
        (F0 0 + 2 * L_out.length + (L_out.map (fun x => x.1.dF)).sum +
          (L_out.map (fun x => x.2.1.dF)).sum))
        0 ((Function.update F0 0 (F0 0 + 2 * L_out.length + (L_out.map (fun x => x.1.dF)).sum +
          (L_out.map (fun x => x.2.1.dF)).sum)) 0 + m) = ![t, p, q] := by
      funext r; fin_cases r
      · simp only [Function.update_self, Matrix.cons_val_zero, Fin.zero_eta]
        rw [hF0_0]; dsimp only [m]; dsimp only [s5ItemsDF] at hsum_f
        clear * - hsum_f hdf_b hdf_c hLlen hM0M hM0_def hp2 hq3; omega
      · change Function.update (Function.update F0 0 _) 0 _ (1 : Fin 3) = p
        rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), hF0_1]
      · change Function.update (Function.update F0 0 _) 0 _ (2 : Fin 3) = q
        rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), hF0_2]
    have hs_tot : s_core + (L_out.map (fun x => x.2.2)).sum +
        (L_out.map (fun x => x.1.ds)).sum + (L_out.map (fun x => x.2.1.ds)).sum =
        sr + s5ItemsDS b_cur + s5ItemsDS c_in := by
      rw [hs_core_eq]; dsimp only [s5ItemsDS]; clear * - hdg_all hds_b hds_c; omega
    rw [hF_fin, hs_tot]
    exact ofFn_three_add ![t, p, q] t p q _ rfl rfl rfl
  · rw [hfy, hbw2_ms, hbw1_ms]
    have hcore_ms : (List.ofFn (fun i : Fin M₀ => bw0 i + eb_core i) : Multiset ℕ) =
        ∑ i : Fin M₀, ({(b_core i).deg + (b_core i).dbw} : Multiset ℕ) := by
      rw [s5_coe_ofFn_eq_sum]; exact Finset.sum_congr rfl (fun i _ => by rw [hbw_core i])
    have hout_ms : (L_out.map (fun x => x.1.deg + x.1.dbw) : Multiset ℕ) =
        (L_out.map (fun x => ({x.1.deg + x.1.dbw} : Multiset ℕ))).sum := by
      rw [s5_coe_map_eq_sum, s5_list_map_sum_eq_fin_sum]
    have hwm_eq : (∑ i : Fin M₀, ({(b_core i).deg + (b_core i).dbw} : Multiset ℕ)) +
        (L_out.map (fun x => ({x.1.deg + x.1.dbw} : Multiset ℕ))).sum = s5ItemsWMs b_cur := by
      have h1 := hrecomb_b (fun it => ({it.deg + it.dbw} : Multiset ℕ))
      rw [h1, s5_list_map_sum_eq_fin_sum, ← s5_coe_map_eq_sum b_cur (fun it => it.deg + it.dbw)]; rfl
    have hbext_b := hrecomb_b S5Item.bExt
    have hbext_c := hrecomb_c S5Item.bExt
    have hrearr : ∀ x1 x2 y1 y2 y3 y4 z : Multiset ℕ,
        ((x1 + x2) + z) + (((y1 + y2) + y3) + y4) = (x1 + x2) + (y1 + y3) + (y2 + y4) + z :=
      fun _ _ _ _ _ _ _ => by abel
    rw [hcore_ms, hout_ms, hbext0, hrearr, hwm_eq, hbext_b, hbext_c]; rfl
  · rw [hfz, hbc2_ms, hbc1_ms]
    have hcore_ms : (List.ofFn (fun j : Fin M₀ => bc0 j + ec_core j) : Multiset ℕ) =
        ∑ j : Fin M₀, ({(c_core j).deg + (c_core j).dbc} : Multiset ℕ) := by
      rw [s5_coe_ofFn_eq_sum]; exact Finset.sum_congr rfl (fun j _ => by rw [hbc_core j])
    have hout_ms : (L_out.map (fun x => x.2.1.deg + x.2.1.dbc) : Multiset ℕ) =
        (L_out.map (fun x => ({x.2.1.deg + x.2.1.dbc} : Multiset ℕ))).sum := by
      rw [s5_coe_map_eq_sum, s5_list_map_sum_eq_fin_sum]
    have hcm_eq : (∑ j : Fin M₀, ({(c_core j).deg + (c_core j).dbc} : Multiset ℕ)) +
        (L_out.map (fun x => ({x.2.1.deg + x.2.1.dbc} : Multiset ℕ))).sum = s5ItemsCMs c_in := by
      have h1 := hrecomb_c (fun it => ({it.deg + it.dbc} : Multiset ℕ))
      rw [h1, s5_list_map_sum_eq_fin_sum, ← s5_coe_map_eq_sum c_in (fun it => it.deg + it.dbc)]; rfl
    have hcext_b := hrecomb_b S5Item.cExt
    have hcext_c := hrecomb_c S5Item.cExt
    have hrearr : ∀ x1 x2 y1 y2 y3 y4 z : Multiset ℕ,
        ((x1 + x2) + z) + (((y1 + y2) + y3) + y4) = (x1 + x2) + (y1 + y3) + (y2 + y4) + z :=
      fun _ _ _ _ _ _ _ => by abel
    rw [hcore_ms, hout_ms, hcext0, hrearr, hcm_eq, hcext_b, hcext_c]
    dsimp only [C_in]; rw [← add_assoc]; rfl


private lemma s5_3A_universal {d M p q t sr b₁ c₁ : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hq3 : 3 ≤ q) (h3A_M : p + q - 1 ≤ M) (h3A_t : p + q - 1 ≤ t)
    (b_cur c_in : List S5Item) (co : List ℕ)
    (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) b_cur)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hb0 : 3 ≤ (b_cur[0]'(by omega)).deg)
    (hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) c_in)
    (hc_all : ∀ it ∈ c_in, it.valid false) (hc0 : 3 ≤ (c_in[0]'(by omega)).deg)
    (hco_pos : ∀ y ∈ co, 2 ≤ y) (hseed_pos : 1 ≤ co.length + c₁)
    (hsum1 : (b_cur.map S5Item.deg).sum = (2 * M + 1) + sr + co.length + c₁)
    (hsum2 : (b_cur.map S5Item.deg).sum + b₁ = (c_in.map S5Item.deg).sum + co.sum + c₁)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF b_cur + s5ItemsDF c_in + b₁ + c₁ + co.length)
    (hd : d = p + q + t + sr + s5ItemsDS b_cur + s5ItemsDS c_in)
    (hsr : sr ≤ s5DcapAll b_cur c_in ∨ sr ≤ s5DcapInt b_cur c_in + s5EndCap b_cur c_in) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ
        Multiset.replicate (sr + s5ItemsDS b_cur + s5ItemsDS c_in) 1 ∧
      fullCycleType y = s5ItemsWMs b_cur + s5ItemsBExt b_cur + s5ItemsBExt c_in +
        Multiset.replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs c_in + s5ItemsCExt b_cur + s5ItemsCExt c_in +
        (co : Multiset ℕ) + Multiset.replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have _ := h3A_t
  let M₀ := p + q - 1
  have hM0_ge4 : 4 ≤ M₀ := by clear * - hp2 hq3; omega
  rcases s5_diag_path_ends b_cur c_in sr (by clear * - hM3; omega) hblen hclen hbpw
    (fun it hit => (hb_all it hit).1) hb0 hcpw (fun it hit => (hc_all it hit).1) hc0 hsr with
    ⟨d_00, d_start, d_end, j_start, j_end, d_int, eb_int, ec_int, eb0, ec0,
     hdil, hebl, hecl, _, _, _, hsr_sum, hb0_eq, hc0_eq, hpt, hbsum, hcsum, hjs_ne_je, _⟩
  have heb_tot : eb0 + eb_int.sum = co.length + c₁ := by clear * - hbsum hsum1; omega
  have hec_tot : ec0 + ec_int.sum + co.sum = co.length + b₁ := by clear * - hcsum hsum1 hsum2; omega
  rcases s5_3A_exists_perm (eb0 := eb0) hM0_ge4 h3A_M j_start j_end eb_int hebl (by clear * - heb_tot hseed_pos; omega) hjs_ne_je with
    ⟨σ, hσ_s, hσ_e, hσ_eb⟩
  rcases s5_3A_build_Lout eb0 ec0 hM0_ge4 h3A_M b_cur c_in hblen hclen hb_all hc_all j_start j_end
    d_int eb_int ec_int hdil hebl hecl hsr_sum hpt σ hσ_s hσ_e with
    ⟨L_out, hLlen, hL_val, hrecomb_b, hrecomb_c, heb_recomb, hec_recomb, hdg_recomb⟩
  let b_core : Fin M₀ → S5Item := s5CoreItem (by clear * - hM0_ge4; omega) h3A_M b_cur hblen σ
  let c_core : Fin M₀ → S5Item := s5CoreItem (by clear * - hM0_ge4; omega) h3A_M c_in hclen σ
  let eb_core : Fin M₀ → ℕ := s5CoreNat h3A_M eb0 eb_int hebl σ
  let ec_core : Fin M₀ → ℕ := s5CoreNat h3A_M ec0 ec_int hecl σ
  have hseed_core : ∃ i_seed : Fin M₀, 1 ≤ eb_core i_seed := by
    rcases hσ_eb with h0 | ⟨u, hu⟩
    · exact ⟨⟨0, by clear * - hM0_ge4; omega⟩, by simp [eb_core, s5CoreNat, h0]⟩
    · exact ⟨⟨u.val + 1, by clear * - u; omega⟩, by simpa [eb_core, s5CoreNat] using hu⟩
  rcases hseed_core with ⟨i_seed, hi_seed⟩
  have hbc_val : ∀ i : Fin M₀, (b_core i).valid true := fun i => by
    dsimp only [b_core, s5CoreItem]; split_ifs <;> exact hb_all _ (List.getElem_mem _)
  have hcc_val : ∀ j : Fin M₀, (c_core j).valid false := fun j => by
    dsimp only [c_core, s5CoreItem]; split_ifs <;> exact hc_all _ (List.getElem_mem _)
  rcases thetaWB_facesState_raw (l₁ := p) (l₂ := 1) (l₃ := q) (M := M₀)
    (by clear * - hp2; omega) le_rfl (by clear * - hq3; omega) (by clear * - hp2 hq3; omega) with
    ⟨adj, hdiag, h00, hp1, _, hp3, _, _, _, hth⟩
  have hth' : HasFacesState 3 (2 * M₀ + 1) 0 M₀ M₀ ![M₀, p, q]
      (fun i => if i.val = 0 then 3 else 2) (fun j => if j.val = 0 then 3 else 2)
      (fun i t => i.val = 0 ∨ (i.val < p ∧ (t.val = 0 ∨ t.val = 1)) ∨
        (p ≤ i.val ∧ i.val < p + 1 - 1 ∧ (t.val = 1 ∨ t.val = 2)) ∨
        (p + 1 - 1 ≤ i.val ∧ (t.val = 2 ∨ t.val = 0)))
      (fun j t => j.val = 0 ∨ (j.val < p ∧ (t.val = 0 ∨ t.val = 1)) ∨
        (p ≤ j.val ∧ j.val < p + 1 - 1 ∧ (t.val = 1 ∨ t.val = 2)) ∨
        (p + 1 - 1 ≤ j.val ∧ (t.val = 2 ∨ t.val = 0)))
      adj 0 0 := by
    have hF_eq : (![p + q - 1, p + 1 - 1, 1 + q - 1] : Fin 3 → ℕ) = ![M₀, p, q] := by
      funext r; fin_cases r <;> simp [M₀]
    exact facesState_congr rfl hF_eq rfl rfl (fun _ _ h' => h') (fun _ _ h' => h') (fun _ _ h' => h') hth
  let d_fn : Fin (M₀ - 1) → ℕ := fun u => d_int[(σ ⟨u.val, by clear * - h3A_M u; omega⟩).val]'(by clear * - hdil; omega)
  let dg_m : Fin M₀ → Fin M₀ → ℕ := s5_3A_dg_mat d_00 d_start d_end d_fn
  have hdg_adj : ∀ i j : Fin M₀, 0 < dg_m i j → adj i j := by
    intro i j hpos
    dsimp only [dg_m, s5_3A_dg_mat] at hpos
    split_ifs at hpos with h1 h2 h3 h4
    · convert h00 (Or.inr (Or.inl rfl)) using 1 <;> ext <;> simp [h1.1, h1.2]
    · convert (hp1 (by clear * - hp2; omega)).1 using 1 <;> ext <;> simp [h2.1, h2.2]
    · convert (hp3 (by clear * - hq3; omega)).2 using 1
      · ext; simp [h3.1]
      · ext; simp [h3.2]
    · rcases h4 with ⟨hi1, rfl⟩
      exact hdiag i hi1
    · clear * - hpos; omega
  have h1 := facesState_add_digons_mat hth' dg_m hdg_adj
  have htouch0 : ∀ i : Fin M₀,
      i.val = 0 ∨ (i.val < p ∧ ((0 : Fin 3).val = 0 ∨ (0 : Fin 3).val = 1)) ∨
        (p ≤ i.val ∧ i.val < p + 1 - 1 ∧ ((0 : Fin 3).val = 1 ∨ (0 : Fin 3).val = 2)) ∨
        (p + 1 - 1 ≤ i.val ∧ ((0 : Fin 3).val = 2 ∨ (0 : Fin 3).val = 0)) := fun i => by
    by_cases h0 : i.val = 0
    · exact Or.inl h0
    · by_cases hp : i.val < p
      · exact Or.inr (Or.inl ⟨hp, Or.inl rfl⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨by clear * - hp; omega, Or.inr rfl⟩))
  let wOps : Fin M₀ → List (S5Op × Fin 3) := fun i => (b_core i).ops.map (fun op => (op, (0 : Fin 3)))
  let cOps : Fin M₀ → List (S5Op × Fin 3) := fun j => (c_core j).ops.map (fun op => (op, (0 : Fin 3)))
  have h2 := facesState_apply_s5W_all wOps h1 (fun i op hop => by
    rcases List.mem_map.mp hop with ⟨o, ho, rfl⟩
    have hv := (s5OpsValid_iff true _).mp (hbc_val i).2 o ho
    exact ⟨hv.1, hv.2, htouch0 i⟩)
  have h3 := facesState_apply_s5C_all cOps h2 (fun j op hop => by
    rcases List.mem_map.mp hop with ⟨o, ho, rfl⟩
    have hv := (s5OpsValid_iff false _).mp (hcc_val j).2 o ho
    exact ⟨hv.1, hv.2, htouch0 j⟩)
  have hw_ops_eq : ∀ i : Fin M₀, (wOps i).map Prod.fst = (b_core i).ops := fun i => by
    simp [wOps, List.map_map, Function.comp_def]
  have hc_ops_eq : ∀ j : Fin M₀, (cOps j).map Prod.fst = (c_core j).ops := fun j => by
    simp [cOps, List.map_map, Function.comp_def]
  have hbw_core : ∀ i : Fin M₀,
      ((if i.val = 0 then 3 else 2) + (∑ j : Fin M₀, dg_m i j) +
        s5OpsDBW ((wOps i).map Prod.fst)) + eb_core i = (b_core i).deg + (b_core i).dbw := by
    intro i; rw [hw_ops_eq i, s5_3A_dg_row hM0_ge4]
    by_cases hi0 : i.val = 0
    · simp only [hi0, ↓reduceDIte, ↓reduceIte, b_core, eb_core, s5CoreItem, s5CoreNat, S5Item.dbw]
      clear * - hb0_eq; omega
    · let u : Fin (M - 1) := ⟨i.val - 1, by clear * - h3A_M i hi0; omega⟩
      have hpt_u := (hpt (σ u).val (σ u).isLt).1
      rw [if_neg hi0, if_neg hi0]
      have hbc_i : b_core i = b_cur[(σ u).val + 1]'(by clear * - hblen; omega) := by
        simp only [b_core, s5CoreItem, hi0, ↓reduceDIte, u]
      have heb_i : eb_core i = eb_int[(σ u).val]'(by clear * - hebl; omega) := by
        simp only [eb_core, s5CoreNat, hi0, ↓reduceDIte, u]
      rw [hbc_i, heb_i]
      by_cases hiM : i.val = M₀ - 1
      · have hu_eq : u = ⟨M₀ - 2, by clear * - hM0_ge4 h3A_M; omega⟩ := by
          ext; simp [u, hiM]; clear * - hM0_ge4; omega
        have hde_if : (if (σ u).val = j_end.val then d_end else 0) = d_end := by
          by_cases hde0 : d_end = 0
          · simp [hde0]
          · rw [hu_eq, hσ_e (by clear * - hde0; omega)]; simp
        rw [if_pos hiM]; dsimp only [d_fn, S5Item.dbw]; rw [hde_if] at hpt_u
        dsimp only [u] at hpt_u ⊢; clear * - hpt_u; omega
      · have hu_ne : u ≠ ⟨M₀ - 2, by clear * - hM0_ge4 h3A_M; omega⟩ := by
          intro h; have := congrArg Fin.val h; simp [u] at this; clear * - this hi0 hiM hM0_ge4; omega
        have hde_if : (if (σ u).val = j_end.val then d_end else 0) = 0 := by
          by_cases hde0 : d_end = 0
          · simp [hde0]
          · have h1 := hσ_e (by clear * - hde0; omega)
            have hne : (σ u).val ≠ j_end.val := fun heq => hu_ne (σ.injective ((Fin.ext heq).trans h1.symm))
            simp [hne]
        rw [if_neg hiM]; dsimp only [d_fn, S5Item.dbw]; rw [hde_if] at hpt_u
        dsimp only [u] at hpt_u ⊢; clear * - hpt_u; omega
  have hbc_core : ∀ j : Fin M₀,
      ((if j.val = 0 then 3 else 2) + (∑ i : Fin M₀, dg_m i j) +
        s5OpsDBC ((cOps j).map Prod.fst)) + ec_core j = (c_core j).deg + (c_core j).dbc := by
    intro j; rw [hc_ops_eq j, s5_3A_dg_col hM0_ge4]
    by_cases hj0 : j.val = 0
    · simp only [hj0, ↓reduceDIte, ↓reduceIte, c_core, ec_core, s5CoreItem, s5CoreNat, S5Item.dbc]
      clear * - hc0_eq; omega
    · let u : Fin (M - 1) := ⟨j.val - 1, by clear * - h3A_M j hj0; omega⟩
      have hpt_u := (hpt (σ u).val (σ u).isLt).2
      rw [if_neg hj0, if_neg hj0]
      have hcc_j : c_core j = c_in[(σ u).val + 1]'(by clear * - hclen; omega) := by
        simp only [c_core, s5CoreItem, hj0, ↓reduceDIte, u]
      have hec_j : ec_core j = ec_int[(σ u).val]'(by clear * - hecl; omega) := by
        simp only [ec_core, s5CoreNat, hj0, ↓reduceDIte, u]
      rw [hcc_j, hec_j]
      by_cases hj1 : j.val = 1
      · have hu_eq : u = ⟨0, by clear * - hM0_ge4 h3A_M; omega⟩ := by ext; simp [u, hj1]
        have hds_if : (if (σ u).val = j_start.val then d_start else 0) = d_start := by
          by_cases hds0 : d_start = 0
          · simp [hds0]
          · rw [hu_eq, hσ_s (by clear * - hds0; omega)]; simp
        rw [if_pos hj1]; dsimp only [d_fn, S5Item.dbc]; rw [hds_if] at hpt_u
        dsimp only [u] at hpt_u ⊢; clear * - hpt_u; omega
      · have hu_ne : u ≠ ⟨0, by clear * - hM0_ge4 h3A_M; omega⟩ := by
          intro h; have := congrArg Fin.val h; simp [u] at this; clear * - this hj0 hj1; omega
        have hds_if : (if (σ u).val = j_start.val then d_start else 0) = 0 := by
          by_cases hds0 : d_start = 0
          · simp [hds0]
          · have h1 := hσ_s (by clear * - hds0; omega)
            have hne : (σ u).val ≠ j_start.val := fun heq => hu_ne (σ.injective ((Fin.ext heq).trans h1.symm))
            simp [hne]
        rw [if_neg hj1]; dsimp only [d_fn, S5Item.dbc]; rw [hds_if] at hpt_u
        dsimp only [u] at hpt_u ⊢; clear * - hpt_u; omega
  have hsum_dF : ∀ (L : List S5Op) (r : Fin 3),
      ((L.map (fun op => (op, (0 : Fin 3)))).map (fun p => if p.2 = r then s5OpDF p.1 else 0)).sum =
      if r = 0 then s5OpsDF L else 0 := fun L r => by
    induction L with
    | nil => simp [s5OpsDF]
    | cons o rs ih => simp only [List.map_cons, List.sum_cons, s5OpsDF, ih]; split_ifs <;> omega
  exact s5_3A_core_finish (d_dg_core := ∑ i : Fin M₀, ∑ j : Fin M₀, dg_m i j)
    h3A_M rfl hp2 hq3 b_cur c_in co hb_all hc_all
    hco_pos hsum_f hd b_core c_core L_out hLlen hL_val hrecomb_b hrecomb_c
    eb_core ec_core (heb_recomb.trans heb_tot)
    (by rw [hec_recomb]; exact hec_tot)
    (by rw [s5_3A_dg_tot hM0_ge4]; exact hdg_recomb)
    i_seed hi_seed h3 htouch0 htouch0
    (by simp_rw [hw_ops_eq, hc_ops_eq]; rfl)
    (by simp_rw [hw_ops_eq, hc_ops_eq]; simp only [zero_add]; rfl)
    (by simp_rw [wOps, cOps, hsum_dF]; simp [S5Item.dF]; rfl)
    (by simp_rw [wOps, cOps, hsum_dF]; simp)
    (by simp_rw [wOps, cOps, hsum_dF]; simp)
    hbw_core hbc_core
    (by simp_rw [hw_ops_eq, hc_ops_eq]; simp only [zero_add]; rfl)
    (by simp_rw [hw_ops_eq, hc_ops_eq]; simp only [zero_add]; rfl)


/-! ##### Section 5.5a: Unified `t < M` Closer (Generalized Cyclic Bootstrap, Arbitrary `co`) -/


private def s5RoundRobin3 {α : Type*} : List α → List α × List α × List α
  | [] => ([], [], [])
  | a :: rest =>
    let r := s5RoundRobin3 rest
    (r.2.2, r.1, a :: r.2.1)


private lemma s5RoundRobin3_props {α : Type*} :
    ∀ (L : List α),
      let r := s5RoundRobin3 L
      r.2.1.length ≤ r.1.length ∧ r.1.length ≤ r.2.2.length ∧ r.2.2.length ≤ r.2.1.length + 1 ∧
      ((r.1 ++ r.2.1 ++ r.2.2 : List α) : Multiset α) = (L : Multiset α)
  | [] => by simp [s5RoundRobin3]
  | a :: rest => by
    rcases s5RoundRobin3_props rest with ⟨h1, h2, h3, hms⟩
    simp only [s5RoundRobin3, List.length_cons]
    refine ⟨h2, by omega, by omega, ?_⟩
    simp only [← Multiset.coe_add, ← Multiset.cons_coe] at hms ⊢
    rw [← hms]; simp only [Multiset.add_cons]; abel


private lemma s5_nodup_fin_equiv {n : ℕ} (P : List (Fin n)) (hlen : P.length = n) (hnd : P.Nodup) :
    ∃ σ : Fin n ≃ Fin n, ∀ i : Fin n, σ i = P[i.val]'(by omega) := by
  let f : Fin n → Fin n := fun i => P[i.val]'(by omega)
  have hinj : Function.Injective f := fun i j hij =>
    Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij)
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), fun _ => rfl⟩


private lemma s5_list_len_le_map_sum {α : Type*} (L : List α) (w : α → ℕ)
    (h1 : ∀ x ∈ L, 1 ≤ w x) : L.length ≤ (L.map w).sum := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    have ha := h1 a (by simp)
    have hr := ih (fun x hx => h1 x (by simp [hx]))
    simp only [List.length_cons, List.map_cons, List.sum_cons]; omega


private lemma s5_t_lt_M_partition {M : ℕ} (hM3 : 3 ≤ M) (d_start d_end : ℕ)
    (js je : Fin (M - 1)) (hne : 0 < d_start → 0 < d_end → js ≠ je) (w : Fin (M - 1) → ℕ) :
    ∃ O1 O2 O3 Z : List (Fin (M - 1)),
      (O1 ++ O2 ++ O3 ++ Z).Nodup ∧
      ((O1 ++ O2 ++ O3 ++ Z : List (Fin (M - 1))) : Multiset (Fin (M - 1))) =
        (List.finRange (M - 1) : Multiset (Fin (M - 1))) ∧
      (∀ u ∈ Z, w u = 0) ∧
      O1.length ≤ (O3.map w).sum + 1 ∧
      O2.length ≤ (O1.map w).sum + 1 ∧
      O3.length ≤ (O2.map w).sum + 1 ∧
      (0 < d_start → ∃ rest, O1 = js :: rest) ∧
      (0 < d_end → ∃ init, O2 = init ++ [je]) := by
  have _ := hM3
  let pS : Fin (M - 1) → Bool := fun u => decide (0 < d_start ∧ u = js)
  let pE : Fin (M - 1) → Bool := fun u => decide (0 < d_end ∧ u = je)
  let rest := (List.finRange (M - 1)).filter (fun u => !pS u && !pE u)
  let A := rest.filter (fun u => decide (1 ≤ w u))
  let Z := rest.filter (fun u => decide (w u = 0))
  let rr := s5RoundRobin3 A
  let A1 := rr.1; let A2 := rr.2.1; let A3 := rr.2.2
  let S1 : List (Fin (M - 1)) := if 0 < d_start then [js] else []
  let S2 : List (Fin (M - 1)) := if 0 < d_end then [je] else []
  let O1 := S1 ++ A1; let O2 := A2 ++ S2; let O3 := A3
  rcases s5RoundRobin3_props A with ⟨hA21, hA13, hA32, hAms⟩
  have hms_AZ : ((A ++ Z : List (Fin (M - 1))) : Multiset (Fin (M - 1))) = (rest : Multiset _) := by
    have hZeq : Z = rest.filter (fun u => decide (¬ 1 ≤ w u)) := by
      dsimp only [Z]; congr 1; funext u
      by_cases h : w u = 0
      · simp [h]
      · have : 1 ≤ w u := by omega
        simp [h, this]
    rw [hZeq]; simp only [A, ← Multiset.coe_add, ← Multiset.filter_coe]
    exact Multiset.filter_add_not _ _
  have hms_all : ((S1 ++ S2 ++ rest : List (Fin (M - 1))) : Multiset (Fin (M - 1))) =
      (List.finRange (M - 1) : Multiset (Fin (M - 1))) := by
    have hrest_eq : rest = (List.finRange (M - 1)).filter
        (fun u => decide (¬ (0 < d_start ∧ u = js) ∧ ¬ (0 < d_end ∧ u = je))) := by
      dsimp only [rest, pS, pE]; congr 1; funext u
      by_cases h1 : 0 < d_start ∧ u = js <;> by_cases h2 : 0 < d_end ∧ u = je <;> simp [h1, h2]
    rw [hrest_eq]
    apply Multiset.ext.mpr; intro u
    simp only [← Multiset.coe_add, Multiset.count_add, ← Multiset.filter_coe,
      Multiset.count_filter, Multiset.coe_count, List.count_finRange]
    by_cases hs : 0 < d_start ∧ u = js
    · have he : ¬ (0 < d_end ∧ u = je) := fun h => hne hs.1 h.1 (hs.2.symm.trans h.2)
      have hc1 : S1.count u = 1 := by simp [S1, hs.1, hs.2]
      have hc2 : S2.count u = 0 := by
        dsimp only [S2]; split_ifs with hd
        · simp [List.count_singleton]; intro h; exact he ⟨hd, h.symm⟩
        · simp
      rw [hc1, hc2]; simp [hs]
    · by_cases he : 0 < d_end ∧ u = je
      · have hc1 : S1.count u = 0 := by
          dsimp only [S1]; split_ifs with hd
          · simp [List.count_singleton]; intro h; exact hs ⟨hd, h.symm⟩
          · simp
        have hc2 : S2.count u = 1 := by simp [S2, he.1, he.2]
        rw [hc1, hc2]; simp [he]
      · have hc1 : S1.count u = 0 := by
          dsimp only [S1]; split_ifs with hd
          · simp [List.count_singleton]; intro h; exact hs ⟨hd, h.symm⟩
          · simp
        have hc2 : S2.count u = 0 := by
          dsimp only [S2]; split_ifs with hd
          · simp [List.count_singleton]; intro h; exact he ⟨hd, h.symm⟩
          · simp
        rw [hc1, hc2]; simp [hs, he]
  have hms_tot : ((O1 ++ O2 ++ O3 ++ Z : List (Fin (M - 1))) : Multiset (Fin (M - 1))) =
      (List.finRange (M - 1) : Multiset (Fin (M - 1))) := by
    have h1 : ((O1 ++ O2 ++ O3 ++ Z : List (Fin (M - 1))) : Multiset (Fin (M - 1))) =
        ((S1 ++ S2 : List _) : Multiset _) +
        ((A1 ++ A2 ++ A3 : List _) : Multiset _) + (Z : Multiset _) := by
      simp only [O1, O2, O3, ← Multiset.coe_add]; abel
    rw [h1, hAms, add_assoc]
    have h2 : (A : Multiset (Fin (M - 1))) + (Z : Multiset (Fin (M - 1))) =
        (rest : Multiset (Fin (M - 1))) := by
      simpa [← Multiset.coe_add] using hms_AZ
    rw [h2]; simpa only [Multiset.coe_add] using hms_all
  have hnd_tot : (O1 ++ O2 ++ O3 ++ Z).Nodup :=
    Multiset.coe_nodup.mp (by rw [hms_tot]; exact Multiset.coe_nodup.mpr (List.nodup_finRange (M - 1)))
  have hA_pos : ∀ u ∈ A, 1 ≤ w u := fun u hu => by
    have := (List.mem_filter.mp hu).2; simpa using this
  have hA1_pos : ∀ u ∈ A1, 1 ≤ w u := fun u hu => by
    have hm : u ∈ ((A1 ++ A2 ++ A3 : List _) : Multiset _) :=
      Multiset.mem_coe.mpr (by simp [hu])
    rw [hAms] at hm; exact hA_pos u (Multiset.mem_coe.mp hm)
  have hA2_pos : ∀ u ∈ A2, 1 ≤ w u := fun u hu => by
    have hm : u ∈ ((A1 ++ A2 ++ A3 : List _) : Multiset _) :=
      Multiset.mem_coe.mpr (by simp [hu])
    rw [hAms] at hm; exact hA_pos u (Multiset.mem_coe.mp hm)
  have hA3_pos : ∀ u ∈ A3, 1 ≤ w u := fun u hu => by
    have hm : u ∈ ((A1 ++ A2 ++ A3 : List _) : Multiset _) :=
      Multiset.mem_coe.mpr (by simp [hu])
    rw [hAms] at hm; exact hA_pos u (Multiset.mem_coe.mp hm)
  have hl1 := s5_list_len_le_map_sum A1 w hA1_pos
  have hl2 := s5_list_len_le_map_sum A2 w hA2_pos
  have hl3 := s5_list_len_le_map_sum A3 w hA3_pos
  have hS1_le : S1.length ≤ 1 := by dsimp only [S1]; split_ifs <;> simp
  have hS2_le : S2.length ≤ 1 := by dsimp only [S2]; split_ifs <;> simp
  refine ⟨O1, O2, O3, Z, hnd_tot, hms_tot, fun u hu => by simpa using (List.mem_filter.mp hu).2,
    ?_, ?_, ?_, ?_, ?_⟩
  · simp only [O1, O3, List.length_append]; dsimp only [A1, A3, rr] at hl3 ⊢; clear * - hS1_le hA13 hl3; omega
  · simp only [O1, O2, List.length_append, List.map_append, List.sum_append]
    dsimp only [A1, A2, rr] at hl1 ⊢; clear * - hS2_le hA21 hl1; omega
  · simp only [O2, O3, List.map_append, List.sum_append]
    dsimp only [A2, A3, rr] at hl2 ⊢; clear * - hA32 hl2; omega
  · intro hds; exact ⟨A1, by simp [O1, S1, hds]⟩
  · intro hde; exact ⟨A2, by simp [O2, S2, hde]⟩


private def s5TltMDg {M l₁ l₂ : ℕ} (d_start d_end : ℕ) (d_fn : Fin (M - 1) → ℕ)
    (i j : Fin M) : ℕ :=
  if i.val = 0 ∧ j.val = 1 then d_start
  else if i.val = l₁ + l₂ - 2 ∧ j.val = 0 then d_end
  else if h : 1 ≤ i.val ∧ i = j then d_fn ⟨i.val - 1, by omega⟩
  else 0


private lemma s5TltMDg_row {M l₁ l₂ : ℕ} (hl₁ : 2 ≤ l₁) (hl₂ : 2 ≤ l₂) (hbound : l₁ + l₂ - 2 < M)
    (d_start d_end : ℕ) (d_fn : Fin (M - 1) → ℕ) (i : Fin M) :
    (∑ j : Fin M, s5TltMDg (l₁ := l₁) (l₂ := l₂) d_start d_end d_fn i j) =
      if hi0 : i.val = 0 then d_start
      else (if i.val = l₁ + l₂ - 2 then d_end else 0) + d_fn ⟨i.val - 1, by omega⟩ := by
  by_cases hi0 : i.val = 0
  · rw [dif_pos hi0]
    have h1 : (⟨1, by omega⟩ : Fin M) ∈ Finset.univ := Finset.mem_univ _
    rw [Finset.sum_eq_single ⟨1, by omega⟩]
    · simp [s5TltMDg, hi0]
    · intro j _ hne
      have hj1 : j.val ≠ 1 := fun h => hne (Fin.ext h)
      simp [s5TltMDg, hi0, hj1]; omega
    · intro h; exact (h h1).elim
  · rw [dif_neg hi0]
    by_cases hie : i.val = l₁ + l₂ - 2
    · rw [if_pos hie]
      have h0ne : (⟨0, by omega⟩ : Fin M) ≠ i := fun h => by have := congrArg Fin.val h; simp at this; omega
      have h1 : (∑ j : Fin M, s5TltMDg (l₁ := l₁) (l₂ := l₂) d_start d_end d_fn i j) =
          s5TltMDg (l₁ := l₁) (l₂ := l₂) d_start d_end d_fn i ⟨0, by omega⟩ +
          s5TltMDg (l₁ := l₁) (l₂ := l₂) d_start d_end d_fn i i := by
        rw [← Finset.sum_pair h0ne]
        refine (Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => ?_)).symm
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        have hj0 : j.val ≠ 0 := fun h => hj.1 (Fin.ext h)
        have hji : i ≠ j := Ne.symm hj.2
        simp [s5TltMDg, hi0, hj0, hji]
      have hne0 : l₁ + l₂ - 2 ≠ 0 := by omega
      have hge1 : 1 ≤ l₁ + l₂ - 2 := by omega
      rw [h1]; simp [s5TltMDg, hie, hne0, hge1]
    · rw [if_neg hie, zero_add]
      rw [Finset.sum_eq_single i]
      · have hi1 : 1 ≤ i.val := by omega
        simp [s5TltMDg, hi0, hie, hi1]
      · intro j _ hne; have hji : i ≠ j := Ne.symm hne; simp [s5TltMDg, hi0, hie, hji]
      · intro h; exact (h (Finset.mem_univ _)).elim


private lemma s5TltMDg_col {M l₁ l₂ : ℕ} (_hl₁ : 2 ≤ l₁) (_hl₂ : 2 ≤ l₂) (hbound : l₁ + l₂ - 2 < M)
    (d_start d_end : ℕ) (d_fn : Fin (M - 1) → ℕ) (j : Fin M) :
    (∑ i : Fin M, s5TltMDg (l₁ := l₁) (l₂ := l₂) d_start d_end d_fn i j) =
      if hj0 : j.val = 0 then d_end
      else (if j.val = 1 then d_start else 0) + d_fn ⟨j.val - 1, by omega⟩ := by
  by_cases hj0 : j.val = 0
  · rw [dif_pos hj0]
    rw [Finset.sum_eq_single ⟨l₁ + l₂ - 2, by omega⟩]
    · simp [s5TltMDg, hj0]
    · intro i _ hne
      have hi1 : i.val ≠ l₁ + l₂ - 2 := fun h => hne (Fin.ext h)
      simp [s5TltMDg, hj0, hi1]; intro h1 h2; subst h2; omega
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [dif_neg hj0]
    by_cases hj1 : j.val = 1
    · rw [if_pos hj1]
      have h0ne : (⟨0, by omega⟩ : Fin M) ≠ j := fun h => by have := congrArg Fin.val h; simp at this; omega
      have h1 : (∑ i : Fin M, s5TltMDg (l₁ := l₁) (l₂ := l₂) d_start d_end d_fn i j) =
          s5TltMDg (l₁ := l₁) (l₂ := l₂) d_start d_end d_fn ⟨0, by omega⟩ j +
          s5TltMDg (l₁ := l₁) (l₂ := l₂) d_start d_end d_fn j j := by
        rw [← Finset.sum_pair (f := fun i => s5TltMDg (l₁ := l₁) (l₂ := l₂) d_start d_end d_fn i j) h0ne]
        refine (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => ?_)).symm
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        have hi0 : i.val ≠ 0 := fun h => hi.1 (Fin.ext h)
        have hij : i ≠ j := hi.2
        simp [s5TltMDg, hi0, hj0, hij]
      rw [h1]; simp [s5TltMDg, hj1]
    · rw [if_neg hj1, zero_add]
      rw [Finset.sum_eq_single j]
      · have hj1' : 1 ≤ j.val := by omega
        simp [s5TltMDg, hj0, hj1, hj1']
      · intro i _ hne; simp [s5TltMDg, hj0, hj1, hne]
      · intro h; exact (h (Finset.mem_univ _)).elim


private lemma s5TltMDg_tot {M l₁ l₂ : ℕ} (hl₁ : 2 ≤ l₁) (hl₂ : 2 ≤ l₂) (hbound : l₁ + l₂ - 2 < M)
    (d_start d_end : ℕ) (d_fn : Fin (M - 1) → ℕ) :
    (∑ i : Fin M, ∑ j : Fin M, s5TltMDg (l₁ := l₁) (l₂ := l₂) d_start d_end d_fn i j) =
      d_start + d_end + ∑ u : Fin (M - 1), d_fn u := by
  have h1 : ∀ i : Fin M, ∑ j : Fin M, s5TltMDg (l₁ := l₁) (l₂ := l₂) d_start d_end d_fn i j =
      if hi0 : i.val = 0 then d_start
      else (if i.val = l₁ + l₂ - 2 then d_end else 0) + d_fn ⟨i.val - 1, by omega⟩ :=
    s5TltMDg_row hl₁ hl₂ hbound d_start d_end d_fn
  simp_rw [h1]
  have hM1 : M = (M - 1) + 1 := by omega
  have hsplit : ∀ g : Fin M → ℕ, (∑ i : Fin M, g i) =
      g ⟨0, by omega⟩ + ∑ u : Fin (M - 1), g ⟨u.val + 1, by omega⟩ := fun g => by
    have := Fin.sum_univ_succ (fun i : Fin ((M - 1) + 1) => g ⟨i.val, by omega⟩)
    have hl : (∑ i : Fin M, g i) = ∑ i : Fin ((M - 1) + 1), g ⟨i.val, by omega⟩ :=
      Fintype.sum_equiv (finCongr hM1) _ _ (fun _ => rfl)
    rw [hl, this]; rfl
  rw [hsplit]
  simp only [↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Finset.sum_add_distrib,
    Nat.add_sub_cancel]
  have hde : (∑ u : Fin (M - 1), if u.val + 1 = l₁ + l₂ - 2 then d_end else 0) = d_end := by
    rw [Finset.sum_eq_single ⟨l₁ + l₂ - 3, by omega⟩]
    · simp; omega
    · intro u _ hne; have : u.val ≠ l₁ + l₂ - 3 := fun h => hne (Fin.ext h); split_ifs <;> omega
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hde]; simp only [Fin.eta]; omega


private lemma s5_filter_slice_sum {M a k : ℕ} (hM2 : 2 ≤ M) (ha1 : 1 ≤ a) (hak : a + k ≤ M)
    (P : List (Fin (M - 1))) (σ : Fin (M - 1) ≃ Fin (M - 1))
    (hP : P.length = k)
    (hσ : ∀ r (hr : r < k), σ ⟨a - 1 + r, by omega⟩ = P[r]'(by omega))
    (f : Fin (M - 1) → ℕ) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin M => a ≤ i.val ∧ i.val < a + k),
      f (σ ⟨i.val - 1, by omega⟩)) = (P.map f).sum := by
  have hbij : (∑ i ∈ Finset.univ.filter (fun i : Fin M => a ≤ i.val ∧ i.val < a + k),
      f (σ ⟨i.val - 1, by omega⟩)) =
      ∑ r : Fin k, f (σ ⟨a - 1 + r.val, by omega⟩) := by
    refine Finset.sum_bij (fun i hi => ⟨i.val - a, by simp at hi; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun i₁ hi₁ i₂ hi₂ heq => by
        simp at hi₁ hi₂ heq; ext; omega)
      (fun r _ => ⟨⟨a + r.val, by omega⟩, by simp, by ext; simp⟩)
      (fun i hi => by
        simp at hi; congr 2; ext; simp; omega)
  rw [hbij]
  have hof : (P.map f) = List.ofFn (fun r : Fin k => f (P[r.val]'(by omega))) := by
    apply List.ext_getElem
    · simp [hP]
    · intro r hr1 hr2; simp
  rw [hof, List.sum_ofFn]
  exact Finset.sum_congr rfl (fun r _ => by rw [hσ r.val r.isLt])


private lemma s5_co_split3 (co : List ℕ) (a0 a1 a2 : ℕ) (hle : co.length ≤ a0 + a1 + a2) :
    ∃ (C0 C1 C2 : List ℕ) (c1_0 c1_1 c1_2 : ℕ),
      C0 ++ C1 ++ C2 = co ∧
      C0.length + c1_0 = a0 ∧ C1.length + c1_1 = a1 ∧ C2.length + c1_2 = a2 := by
  let k0 := min co.length a0
  let k1 := min (co.length - k0) a1
  let C0 := co.take k0
  let C1 := (co.drop k0).take k1
  let C2 := co.drop (k0 + k1)
  have hC0l : C0.length = k0 := by simp [C0, k0]
  have hC1l : C1.length = k1 := by simp [C1, k1]
  have hC2l : C2.length = co.length - (k0 + k1) := by simp [C2]
  have hk2_le : co.length - (k0 + k1) ≤ a2 := by dsimp only [k0, k1]; omega
  refine ⟨C0, C1, C2, a0 - k0, a1 - k1, a2 - (co.length - (k0 + k1)), ?_,
    by dsimp only [k0] at hC0l ⊢; omega, by dsimp only [k1] at hC1l ⊢; omega, by omega⟩
  have h1 : C1 ++ C2 = co.drop k0 := by
    dsimp only [C1, C2]
    rw [show co.drop (k0 + k1) = (co.drop k0).drop k1 by rw [List.drop_drop]]
    exact List.take_append_drop k1 (co.drop k0)
  rw [List.append_assoc, h1]; exact List.take_append_drop k0 co


private lemma s5_list_len_le_sum_ge2 (L : List ℕ) (h2 : ∀ y ∈ L, 2 ≤ y) :
    L.length ≤ L.sum := by
  induction L with
  | nil => simp
  | cons y rest ih =>
    have hy := h2 y (by simp); have hr := ih (fun z hz => h2 z (by simp [hz]))
    simp only [List.length_cons, List.sum_cons]; omega


private lemma s5_perm_items_recombine {M : ℕ} (hM2 : 2 ≤ M) (L : List S5Item) (hL : L.length = M)
    (σ : Fin (M - 1) ≃ Fin (M - 1)) {α : Type*} [AddCommMonoid α] (g : S5Item → α) :
    (List.ofFn (fun i : Fin M => g (if _ : i.val = 0 then L[0]'(by omega)
      else L[(σ ⟨i.val - 1, by omega⟩).val + 1]'(by omega))) : Multiset α) =
      (L.map g : Multiset α) ∧
    (∑ i : Fin M, g (if _ : i.val = 0 then L[0]'(by omega)
      else L[(σ ⟨i.val - 1, by omega⟩).val + 1]'(by omega))) = (L.map g).sum := by
  let eM : Fin M ≃ Fin M :=
    { toFun := fun i => if hi : i.val = 0 then ⟨0, by omega⟩
        else ⟨(σ ⟨i.val - 1, by omega⟩).val + 1, by omega⟩
      invFun := fun i => if hi : i.val = 0 then ⟨0, by omega⟩
        else ⟨(σ.symm ⟨i.val - 1, by omega⟩).val + 1, by omega⟩
      left_inv := fun i => by by_cases hi : i.val = 0 <;> (ext; simp [hi]; try omega)
      right_inv := fun i => by by_cases hi : i.val = 0 <;> (ext; simp [hi]; try omega) }
  have h1 : (List.ofFn (fun i : Fin M => g (L[(eM i).val]'(by omega))) : Multiset α) =
      (List.ofFn (fun i : Fin M => g (L[i.val]'(by omega))) : Multiset α) := by
    have hmap : ∀ f : Fin M → α, (List.ofFn f : Multiset α) = (Finset.univ.val).map f := fun f => by
      rw [List.ofFn_eq_map, ← Multiset.map_coe]; rfl
    rw [hmap, hmap]
    have heq : (Finset.univ.val).map (fun i : Fin M => g (L[(eM i).val]'(by omega))) =
        ((Finset.univ.val).map eM).map (fun i : Fin M => g (L[i.val]'(by omega))) := by
      rw [Multiset.map_map]; rfl
    rw [heq]; congr 1
    have : (Finset.univ.val).map eM = (Finset.univ.map eM.toEmbedding).val := rfl
    rw [this]; congr 1; ext j; simp
  have h2 : List.ofFn (fun i : Fin M => g (L[i.val]'(by omega))) = L.map g := by
    apply List.ext_getElem <;> simp [hL]
  have hms : (List.ofFn (fun i : Fin M => g (if hi : i.val = 0 then L[0]'(by omega)
      else L[(σ ⟨i.val - 1, by omega⟩).val + 1]'(by omega))) : Multiset α) =
      (L.map g : Multiset α) := by
    rw [← h2, ← h1]; congr 1; apply List.ext_getElem
    · simp
    · intro k hk1 hk2; simp only [List.getElem_ofFn, eM, Equiv.coe_fn_mk]; by_cases hk0 : k = 0 <;> simp [hk0]
  refine ⟨hms, ?_⟩
  have h3 := congrArg Multiset.sum hms
  simpa [Multiset.sum_coe, List.sum_ofFn] using h3


private lemma s5_t_lt_M_pad_slices {M l₁ l₂ l₃ d_start d_end : ℕ}
    (hl1_2 : 2 ≤ l₁) (hl2_2 : 2 ≤ l₂) (hl3_2 : 2 ≤ l₃) (hl_sum : l₁ + l₂ + l₃ = M + 2)
    (js je : Fin (M - 1)) (O1 O2 O3 Z : List (Fin (M - 1)))
    (hnd_OZ : (O1 ++ O2 ++ O3 ++ Z).Nodup)
    (hOZ_len : O1.length + O2.length + O3.length + Z.length = M - 1)
    (hO1_le : O1.length ≤ l₁ - 1) (hO2_le : O2.length ≤ l₂ - 1) (hO3_le : O3.length ≤ l₃ - 1)
    (hO1s : 0 < d_start → ∃ rest, O1 = js :: rest)
    (hO2e : 0 < d_end → ∃ init, O2 = init ++ [je]) :
    ∃ (P1 P2 P3 : List (Fin (M - 1))) (σ : Fin (M - 1) ≃ Fin (M - 1))
      (_ : P1.length = l₁ - 1) (_ : P2.length = l₂ - 1) (_ : P3.length = l₃ - 1),
      (∀ r (hr : r < l₁ - 1), σ ⟨r, by omega⟩ = P1[r]'(by omega)) ∧
      (∀ r (hr : r < l₂ - 1), σ ⟨l₁ - 1 + r, by omega⟩ = P2[r]'(by omega)) ∧
      (∀ r (hr : r < l₃ - 1), σ ⟨l₁ + l₂ - 2 + r, by omega⟩ = P3[r]'(by omega)) ∧
      (0 < d_start → σ ⟨0, by omega⟩ = js) ∧
      (0 < d_end → σ ⟨l₁ + l₂ - 3, by omega⟩ = je) ∧
      (∀ g : Fin (M - 1) → ℕ, (∀ u ∈ Z, g u = 0) →
        (P1.map g).sum = (O1.map g).sum ∧ (P2.map g).sum = (O2.map g).sum ∧
        (P3.map g).sum = (O3.map g).sum) := by
  let z1 := l₁ - 1 - O1.length
  let z2 := l₂ - 1 - O2.length
  let Z1 := Z.take z1
  let Z2 := (Z.drop z1).take z2
  let Z3 := Z.drop (z1 + z2)
  have hZ_split : Z1 ++ Z2 ++ Z3 = Z := by
    have h1 : Z2 ++ Z3 = Z.drop z1 := by
      dsimp only [Z2, Z3]; rw [show Z.drop (z1 + z2) = (Z.drop z1).drop z2 by rw [List.drop_drop]]
      exact List.take_append_drop z2 (Z.drop z1)
    rw [List.append_assoc, h1]; exact List.take_append_drop z1 Z
  have hZ1l : Z1.length = z1 := by
    dsimp only [Z1, z1]; rw [List.length_take]
    clear * - hOZ_len hl_sum hO1_le hO2_le hO3_le hl1_2 hl2_2 hl3_2; omega
  have hZ2l : Z2.length = z2 := by
    dsimp only [Z2, z2]; rw [List.length_take, List.length_drop]
    clear * - hOZ_len hl_sum hO1_le hO2_le hO3_le hl1_2 hl2_2 hl3_2; omega
  have hZ3l : Z3.length = l₃ - 1 - O3.length := by
    dsimp only [Z3, z1, z2]; rw [List.length_drop]
    clear * - hOZ_len hl_sum hO1_le hO2_le hO3_le hl1_2 hl2_2 hl3_2; omega
  let P1 := O1 ++ Z1; let P2 := Z2 ++ O2; let P3 := O3 ++ Z3
  have hP1l : P1.length = l₁ - 1 := by simp [P1, hZ1l, z1]; clear * - hO1_le; omega
  have hP2l : P2.length = l₂ - 1 := by simp [P2, hZ2l, z2]; clear * - hO2_le; omega
  have hP3l : P3.length = l₃ - 1 := by simp [P3, hZ3l]; clear * - hO3_le; omega
  have hP_ms : ((P1 ++ P2 ++ P3 : List (Fin (M - 1))) : Multiset (Fin (M - 1))) =
      ((O1 ++ O2 ++ O3 ++ Z : List (Fin (M - 1))) : Multiset (Fin (M - 1))) := by
    have hZms : ((Z1 ++ Z2 ++ Z3 : List (Fin (M - 1))) : Multiset (Fin (M - 1))) =
        (Z : Multiset (Fin (M - 1))) := by rw [hZ_split]
    simp only [P1, P2, P3, ← Multiset.coe_add] at hZms ⊢; rw [← hZms]; abel
  have hP_len : (P1 ++ P2 ++ P3).length = M - 1 := by
    simp only [List.length_append, hP1l, hP2l, hP3l]; clear * - hl_sum hl1_2 hl2_2 hl3_2; omega
  have hP_nd : (P1 ++ P2 ++ P3).Nodup :=
    Multiset.coe_nodup.mp (by rw [hP_ms]; exact Multiset.coe_nodup.mpr hnd_OZ)
  rcases s5_nodup_fin_equiv (P1 ++ P2 ++ P3) hP_len hP_nd with ⟨σ, hσ⟩
  have hP_zero : ∀ g : Fin (M - 1) → ℕ, (∀ u ∈ Z, g u = 0) →
      (P1.map g).sum = (O1.map g).sum ∧ (P2.map g).sum = (O2.map g).sum ∧
      (P3.map g).sum = (O3.map g).sum := fun g hgZ => by
    have hZsub : ∀ (L : List (Fin (M - 1))), (∀ u ∈ L, u ∈ Z) → (L.map g).sum = 0 := fun L hsub =>
      List.sum_eq_zero (fun x hx => by rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩; exact hgZ u (hsub u hu))
    have hz1 := hZsub Z1 (fun u hu => by rw [← hZ_split]; simp [hu])
    have hz2 := hZsub Z2 (fun u hu => by rw [← hZ_split]; simp [hu])
    have hz3 := hZsub Z3 (fun u hu => by rw [← hZ_split]; simp [hu])
    simp [P1, P2, P3, List.map_append, List.sum_append, hz1, hz2, hz3]
  have hσ_P1 : ∀ r (hr : r < l₁ - 1), σ ⟨r, by clear * - hr hl1_2 hl2_2 hl3_2 hl_sum; omega⟩ =
      P1[r]'(by clear * - hr hP1l; omega) := fun r hr => by
    rw [hσ, List.getElem_append_left (by simp only [List.length_append, hP1l, hP2l]; clear * - hr; omega),
      List.getElem_append_left (by simp only [hP1l]; exact hr)]
  have hσ_P2 : ∀ r (hr : r < l₂ - 1), σ ⟨l₁ - 1 + r, by clear * - hr hl1_2 hl2_2 hl3_2 hl_sum; omega⟩ =
      P2[r]'(by clear * - hr hP2l; omega) := fun r hr => by
    rw [hσ, List.getElem_append_left (by simp only [List.length_append, hP1l, hP2l]; clear * - hr; omega),
      List.getElem_append_right (by simp only [hP1l]; clear * - ; omega)]
    congr 1; simp only [hP1l]; clear * - ; omega
  have hσ_P3 : ∀ r (hr : r < l₃ - 1), σ ⟨l₁ + l₂ - 2 + r, by clear * - hr hl1_2 hl2_2 hl3_2 hl_sum; omega⟩ =
      P3[r]'(by clear * - hr hP3l; omega) := fun r hr => by
    rw [hσ, List.getElem_append_right (by simp only [List.length_append, hP1l, hP2l]; clear * - hl1_2 hl2_2; omega)]
    congr 1; simp only [List.length_append, hP1l, hP2l]; clear * - hl1_2 hl2_2; omega
  refine ⟨P1, P2, P3, σ, hP1l, hP2l, hP3l, hσ_P1, hσ_P2, hσ_P3, ?_, ?_, hP_zero⟩
  · intro hds; rcases hO1s hds with ⟨rest, hO1eq⟩
    simpa [P1, hO1eq] using hσ_P1 0 (by clear * - hl1_2; omega)
  · intro hde; rcases hO2e hde with ⟨init, hO2eq⟩
    have h1 := hσ_P2 (l₂ - 2) (by clear * - hl2_2; omega)
    have hfin : (⟨l₁ - 1 + (l₂ - 2), by clear * - hl1_2 hl2_2 hl3_2 hl_sum; omega⟩ : Fin (M - 1)) =
        ⟨l₁ + l₂ - 3, by clear * - hl1_2 hl2_2 hl3_2 hl_sum; omega⟩ := by
      ext; simp; clear * - hl1_2 hl2_2; omega
    rw [hfin] at h1
    have hP2e : P2[l₂ - 2]'(by clear * - hP2l hl2_2; omega) = je := by
      have hlen_i : (Z2 ++ init).length = l₂ - 2 := by
        have := hP2l; simp only [P2, hO2eq, List.length_append, List.length_singleton] at this
        simp only [List.length_append]; clear * - this hl2_2; omega
      have hP2eq : P2 = (Z2 ++ init) ++ [je] := by simp [P2, hO2eq, List.append_assoc]
      have hget : ((Z2 ++ init) ++ [je])[l₂ - 2]'(by rw [List.length_append, hlen_i]; simp) = je := by
        rw [List.getElem_append_right (by clear * - hlen_i; omega)]
        simp [hlen_i]
      simpa [hP2eq] using hget
    exact h1.trans hP2e


private structure S5TltMSlices (M p q t b₁ c₁ eb0 ec0 d_start d_end D_hub : ℕ)
    (co : List ℕ) (f_eb f_ec f_df : Fin (M - 1) → ℕ) (js je : Fin (M - 1)) where
  l₁ : ℕ
  l₂ : ℕ
  l₃ : ℕ
  m0 : ℕ
  m1 : ℕ
  m2 : ℕ
  C0 : List ℕ
  C1 : List ℕ
  C2 : List ℕ
  P1 : List (Fin (M - 1))
  P2 : List (Fin (M - 1))
  P3 : List (Fin (M - 1))
  σ : Fin (M - 1) ≃ Fin (M - 1)
  hl1_2 : 2 ≤ l₁
  hl2_2 : 2 ≤ l₂
  hl3_2 : 2 ≤ l₃
  hl_sum : l₁ + l₂ + l₃ = M + 2
  hP1l : P1.length = l₁ - 1
  hP2l : P2.length = l₂ - 1
  hP3l : P3.length = l₃ - 1
  hσ_P1 : ∀ r (hr : r < l₁ - 1), σ ⟨r, by omega⟩ = P1[r]'(by omega)
  hσ_P2 : ∀ r (hr : r < l₂ - 1), σ ⟨l₁ - 1 + r, by omega⟩ = P2[r]'(by omega)
  hσ_P3 : ∀ r (hr : r < l₃ - 1), σ ⟨l₁ + l₂ - 2 + r, by omega⟩ = P3[r]'(by omega)
  hσ_s : 0 < d_start → σ ⟨0, by omega⟩ = js
  hσ_e : 0 < d_end → σ ⟨l₁ + l₂ - 3, by omega⟩ = je
  hC_app : C0 ++ C1 ++ C2 = co
  hS0 : C0.sum ≤ m0
  hS1 : C1.sum ≤ m1
  hS2 : C2.sum ≤ m2
  hF0_eq : (l₁ + l₃ - 1) + (D_hub + (P1.map f_df).sum) + m0 = t
  hF1_eq : (l₁ + l₂ - 1) + (P2.map f_df).sum + m1 = p
  hF2_eq : (l₂ + l₃ - 1) + (P3.map f_df).sum + m2 = q
  hsc_eq : ec0 + (∑ u : Fin (M - 1), f_ec u) + c₁ = (m0 - C0.sum) + (m1 - C1.sum) + (m2 - C2.sum)
  hb1_eq : (P1.map f_eb).sum + C2.length ≤ eb0 + (∑ u : Fin (M - 1), f_eb u)
  hb2_eq : (P2.map f_eb).sum + C0.length ≤ eb0 + (∑ u : Fin (M - 1), f_eb u)
  hb3_eq : (P3.map f_eb).sum + C1.length ≤ eb0 + (∑ u : Fin (M - 1), f_eb u)
  hc1_eq : (P1.map f_ec).sum ≤ (m0 - C0.sum) + (m1 - C1.sum)
  hc2_eq : (P2.map f_ec).sum ≤ (m1 - C1.sum) + (m2 - C2.sum)
  hc3_eq : (P3.map f_ec).sum ≤ (m2 - C2.sum) + (m0 - C0.sum)
  hbc1_eq : (P1.map f_eb).sum + (P1.map f_ec).sum ≤ (m0 - (C0.sum - C0.length)) + (m1 - (C1.sum - C1.length))
  hbc2_eq : (P2.map f_eb).sum + (P2.map f_ec).sum ≤ (m1 - (C1.sum - C1.length)) + (m2 - (C2.sum - C2.length))
  hbc3_eq : (P3.map f_eb).sum + (P3.map f_ec).sum ≤ (m2 - (C2.sum - C2.length)) + (m0 - (C0.sum - C0.length))
  hrep_b1 : (m0 - C0.length) + (m1 - C1.length) + (m2 - C2.length) - c₁ = b₁


private lemma s5_t_lt_M_build_slices_aux {M p q t b₁ c₁ eb0 ec0 d_start d_end D_hub : ℕ}
    (hM3 : 3 ≤ M) (hpq : p ≤ q) (hqt : q ≤ t) (htM : t < M)
    (co : List ℕ) (hco_pos : ∀ y ∈ co, 2 ≤ y)
    (f_eb f_ec f_df : Fin (M - 1) → ℕ)
    (heb_tot : eb0 + (∑ u : Fin (M - 1), f_eb u) = co.length + c₁)
    (hec_tot : ec0 + (∑ u : Fin (M - 1), f_ec u) + co.sum = co.length + b₁)
    (hsum_f : p + q + t = (2 * M + 1) + (D_hub + ∑ u : Fin (M - 1), f_df u) + b₁ + c₁ + co.length)
    (js je : Fin (M - 1)) (hjs_ne : 0 < d_start → 0 < d_end → js ≠ je) :
    Nonempty (S5TltMSlices M p q t b₁ c₁ eb0 ec0 d_start d_end D_hub co f_eb f_ec f_df js je) := by
  let w : Fin (M - 1) → ℕ := fun u => f_eb u + f_ec u + f_df u
  rcases s5_t_lt_M_partition hM3 d_start d_end js je hjs_ne w with
    ⟨O1, O2, O3, Z, hnd_OZ, hms_OZ, hZ0, hO1l, hO2l, hO3l, hO1s, hO2e⟩
  have hsum_part : ∀ g : Fin (M - 1) → ℕ, (∀ u ∈ Z, g u = 0) →
      (O1.map g).sum + (O2.map g).sum + (O3.map g).sum = ∑ u : Fin (M - 1), g u := fun g hgZ => by
    have h1 := congrArg (fun m => (m.map g).sum) hms_OZ
    simp only [Multiset.map_coe, Multiset.sum_coe, List.map_append, List.sum_append] at h1
    have hZsum : (Z.map g).sum = 0 := List.sum_eq_zero (fun x hx => by
      rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩; exact hgZ u hu)
    have hfr : ((List.finRange (M - 1)).map g).sum = ∑ u : Fin (M - 1), g u := by
      rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem <;> simp
    rw [hZsum, add_zero, hfr] at h1; exact h1
  have hZ_eb : ∀ u ∈ Z, f_eb u = 0 := fun u hu => by have := hZ0 u hu; dsimp only [w] at this; omega
  have hZ_ec : ∀ u ∈ Z, f_ec u = 0 := fun u hu => by have := hZ0 u hu; dsimp only [w] at this; omega
  have hZ_df : ∀ u ∈ Z, f_df u = 0 := fun u hu => by have := hZ0 u hu; dsimp only [w] at this; omega
  have hsum_eb : (O1.map f_eb).sum + (O2.map f_eb).sum + (O3.map f_eb).sum = ∑ u : Fin (M - 1), f_eb u :=
    hsum_part f_eb hZ_eb
  have hsum_ec : (O1.map f_ec).sum + (O2.map f_ec).sum + (O3.map f_ec).sum = ∑ u : Fin (M - 1), f_ec u :=
    hsum_part f_ec hZ_ec
  have hsum_df : (O1.map f_df).sum + (O2.map f_df).sum + (O3.map f_df).sum = ∑ u : Fin (M - 1), f_df u :=
    hsum_part f_df hZ_df
  rcases s5_co_split3 co (eb0 + (O1.map f_eb).sum) (O2.map f_eb).sum (O3.map f_eb).sum
    (by clear * - heb_tot hsum_eb; omega) with
    ⟨C0, C1, C2, c1_0, c1_1, c1_2, hC_app, hC0_eq, hC1_eq, hC2_eq⟩
  have hC_sum : C0.sum + C1.sum + C2.sum = co.sum := by rw [← hC_app]; simp [List.sum_append]; omega
  have hC_len : C0.length + C1.length + C2.length = co.length := by rw [← hC_app]; simp [List.length_append]; omega
  have hC0_ls := s5_list_len_le_sum_ge2 C0 (fun y hy => hco_pos y (by rw [← hC_app]; simp [hy]))
  have hC1_ls := s5_list_len_le_sum_ge2 C1 (fun y hy => hco_pos y (by rw [← hC_app]; simp [hy]))
  have hC2_ls := s5_list_len_le_sum_ge2 C2 (fun y hy => hco_pos y (by rw [← hC_app]; simp [hy]))
  let m0 := C0.sum + ec0 + (O1.map f_ec).sum + c1_0
  let m1 := C1.sum + (O2.map f_ec).sum + c1_1
  let m2 := C2.sum + (O3.map f_ec).sum + c1_2
  let B0 := D_hub + (O1.map f_df).sum + m0
  let B1 := (O2.map f_df).sum + m1
  let B2 := (O3.map f_df).sum + m2
  let l₁ := (M + 1 - q) + B2
  let l₂ := (M + 1 - t) + B0
  let l₃ := (M + 1 - p) + B1
  have hc1_sum : c1_0 + c1_1 + c1_2 = c₁ := by
    clear * - heb_tot hsum_eb hC_len hC0_eq hC1_eq hC2_eq; omega
  have hm_sum : m0 + m1 + m2 = b₁ + c₁ + co.length := by
    dsimp only [m0, m1, m2]; clear * - hC_sum hec_tot hsum_ec hc1_sum; omega
  have hB_sum : B0 + B1 + B2 = (D_hub + ∑ u : Fin (M - 1), f_df u) + b₁ + c₁ + co.length := by
    dsimp only [B0, B1, B2]; clear * - hsum_df hm_sum; omega
  have hl_sum : l₁ + l₂ + l₃ = M + 2 := by
    dsimp only [l₁, l₂, l₃]; clear * - hsum_f hB_sum hpq hqt htM; omega
  have hmap_w : ∀ L : List (Fin (M - 1)), (L.map w).sum = (L.map f_eb).sum + (L.map f_ec).sum + (L.map f_df).sum := by
    intro L; induction L with
    | nil => simp
    | cons u us ih => simp only [List.map_cons, List.sum_cons, w, ih]; omega
  have hO1_le : O1.length ≤ l₁ - 1 := by
    rw [hmap_w O3] at hO1l; dsimp only [l₁, B2, m2]
    clear * - hO1l hC2_eq hC2_ls hpq hqt htM; omega
  have hO2_le : O2.length ≤ l₂ - 1 := by
    rw [hmap_w O1] at hO2l; dsimp only [l₂, B0, m0]
    clear * - hO2l hC0_eq hC0_ls hpq hqt htM; omega
  have hO3_le : O3.length ≤ l₃ - 1 := by
    rw [hmap_w O2] at hO3l; dsimp only [l₃, B1, m1]
    clear * - hO3l hC1_eq hC1_ls hpq hqt htM; omega
  have hOZ_len : O1.length + O2.length + O3.length + Z.length = M - 1 := by
    have h1 := congrArg Multiset.card hms_OZ
    simp only [Multiset.coe_card, List.length_append, List.length_finRange] at h1; exact h1
  have hl1_2 : 2 ≤ l₁ := by dsimp only [l₁]; clear * - hpq hqt htM; omega
  have hl2_2 : 2 ≤ l₂ := by dsimp only [l₂]; clear * - hpq hqt htM; omega
  have hl3_2 : 2 ≤ l₃ := by dsimp only [l₃]; clear * - hpq hqt htM; omega
  rcases s5_t_lt_M_pad_slices hl1_2 hl2_2 hl3_2 hl_sum js je O1 O2 O3 Z hnd_OZ hOZ_len
    hO1_le hO2_le hO3_le hO1s hO2e with
    ⟨P1, P2, P3, σ, hP1l, hP2l, hP3l, hσ_P1, hσ_P2, hσ_P3, hσ_s, hσ_e, hP_zero⟩
  have hP_df := hP_zero f_df hZ_df
  have hP_eb := hP_zero f_eb hZ_eb
  have hP_ec := hP_zero f_ec hZ_ec
  exact ⟨⟨l₁, l₂, l₃, m0, m1, m2, C0, C1, C2, P1, P2, P3, σ,
    hl1_2, hl2_2, hl3_2, hl_sum, hP1l, hP2l, hP3l, hσ_P1, hσ_P2, hσ_P3, hσ_s, hσ_e, hC_app,
    by dsimp only [m0]; clear * - ; omega,
    by dsimp only [m1]; clear * - ; omega,
    by dsimp only [m2]; clear * - ; omega,
    by rw [hP_df.1]; dsimp only [l₁, l₂, l₃, B0, B1, B2] at hl_sum ⊢; clear * - hl_sum hpq hqt htM; omega,
    by rw [hP_df.2.1]; dsimp only [l₁, l₂, l₃, B0, B1, B2] at hl_sum ⊢; clear * - hl_sum hpq hqt htM; omega,
    by rw [hP_df.2.2]; dsimp only [l₁, l₂, l₃, B0, B1, B2] at hl_sum ⊢; clear * - hl_sum hpq hqt htM; omega,
    by dsimp only [m0, m1, m2]; clear * - hsum_ec hc1_sum; omega,
    by rw [hP_eb.1]; clear * - hsum_eb hC2_eq; omega,
    by rw [hP_eb.2.1]; clear * - hsum_eb hC0_eq; omega,
    by rw [hP_eb.2.2]; clear * - hsum_eb hC1_eq; omega,
    by rw [hP_ec.1]; dsimp only [m0, m1]; clear * - ; omega,
    by rw [hP_ec.2.1]; dsimp only [m1, m2]; clear * - ; omega,
    by rw [hP_ec.2.2]; dsimp only [m2, m0]; clear * - ; omega,
    by rw [hP_eb.1, hP_ec.1]; dsimp only [m0, m1]; clear * - hC0_eq hC0_ls hC1_ls; omega,
    by rw [hP_eb.2.1, hP_ec.2.1]; dsimp only [m1, m2]; clear * - hC1_eq hC1_ls hC2_ls; omega,
    by rw [hP_eb.2.2, hP_ec.2.2]; dsimp only [m2, m0]; clear * - hC2_eq hC2_ls hC0_ls; omega,
    by dsimp only [m0, m1, m2]; clear * - hC0_ls hC1_ls hC2_ls hC_sum hC_len hec_tot hsum_ec hc1_sum; omega⟩⟩


private lemma s5_t_lt_M_f_sums {M : ℕ} (hM3 : 3 ≤ M)
    (b_cur c_in : List S5Item) (eb_int ec_int : List ℕ)
    (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1) :
    (∑ u : Fin (M - 1), eb_int[u.val]'(by omega)) = eb_int.sum ∧
    (∑ u : Fin (M - 1), ec_int[u.val]'(by omega)) = ec_int.sum ∧
    ((b_cur[0]'(by omega)).dF + (c_in[0]'(by omega)).dF) +
      (∑ u : Fin (M - 1), ((b_cur[u.val + 1]'(by omega)).dF + (c_in[u.val + 1]'(by omega)).dF)) =
      s5ItemsDF b_cur + s5ItemsDF c_in := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem <;> simp [hebl]
  · rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem <;> simp [hecl]
  · have hb_cons : b_cur = (b_cur[0]'(by omega)) :: b_cur.tail := by
      cases b_cur with | nil => simp at hblen; omega | cons _ _ => rfl
    have hc_cons : c_in = (c_in[0]'(by omega)) :: c_in.tail := by
      cases c_in with | nil => simp at hclen; omega | cons _ _ => rfl
    have h1 : (∑ u : Fin (M - 1), (b_cur[u.val + 1]'(by omega)).dF) = (b_cur.tail.map S5Item.dF).sum := by
      rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem <;> simp [hblen, List.getElem_tail]
    have h2 : (∑ u : Fin (M - 1), (c_in[u.val + 1]'(by omega)).dF) = (c_in.tail.map S5Item.dF).sum := by
      rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem <;> simp [hclen, List.getElem_tail]
    have h3 : s5ItemsDF b_cur = (b_cur[0]'(by omega)).dF + (b_cur.tail.map S5Item.dF).sum := by
      dsimp only [s5ItemsDF]; conv_lhs => rw [hb_cons]
      simp only [List.map_cons, List.sum_cons]
    have h4 : s5ItemsDF c_in = (c_in[0]'(by omega)).dF + (c_in.tail.map S5Item.dF).sum := by
      dsimp only [s5ItemsDF]; conv_lhs => rw [hc_cons]
      simp only [List.map_cons, List.sum_cons]
    rw [Finset.sum_add_distrib, h1, h2, h3, h4]; omega


private def s5TltMFace (l₁ l₂ : ℕ) {M : ℕ} (i : Fin M) : Fin 3 :=
  if i.val < l₁ then (0 : Fin 3) else if i.val < l₁ + l₂ - 1 then (1 : Fin 3) else (2 : Fin 3)


private lemma s5_t_lt_M_slice_identities {M l₁ l₂ l₃ : ℕ}
    (hM3 : 3 ≤ M) (hl1_2 : 2 ≤ l₁) (hl2_2 : 2 ≤ l₂) (hl3_2 : 2 ≤ l₃) (hl_sum : l₁ + l₂ + l₃ = M + 2)
    (P1 P2 P3 : List (Fin (M - 1))) (σ : Fin (M - 1) ≃ Fin (M - 1))
    (hP1l : P1.length = l₁ - 1) (hP2l : P2.length = l₂ - 1) (hP3l : P3.length = l₃ - 1)
    (hσ_P1 : ∀ r (hr : r < l₁ - 1), σ ⟨r, by omega⟩ = P1[r]'(by omega))
    (hσ_P2 : ∀ r (hr : r < l₂ - 1), σ ⟨l₁ - 1 + r, by omega⟩ = P2[r]'(by omega))
    (hσ_P3 : ∀ r (hr : r < l₃ - 1), σ ⟨l₁ + l₂ - 2 + r, by omega⟩ = P3[r]'(by omega))
    (e0 : ℕ) (f : Fin (M - 1) → ℕ) (fn : Fin M → ℕ)
    (hfn0 : fn ⟨0, by omega⟩ = e0)
    (hfn_pos : ∀ i : Fin M, (_ : i.val ≠ 0) → fn i = f (σ ⟨i.val - 1, by omega⟩)) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin M => 1 ≤ i.val ∧ i.val < l₁), fn i) = (P1.map f).sum ∧
    (∑ i ∈ Finset.univ.filter (fun i : Fin M => l₁ ≤ i.val ∧ i.val < l₁ + l₂ - 1), fn i) = (P2.map f).sum ∧
    (∑ i ∈ Finset.univ.filter (fun i : Fin M => l₁ + l₂ - 1 ≤ i.val), fn i) = (P3.map f).sum ∧
    (∑ i : Fin M, fn i) = e0 + ∑ u : Fin (M - 1), f u := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← s5_filter_slice_sum (M := M) (a := 1) (k := l₁ - 1) (by clear * - hM3; omega) le_rfl
      (by clear * - hl1_2 hl2_2 hl3_2 hl_sum; omega) P1 σ hP1l (fun r hr => by simpa using hσ_P1 r hr) f]
    exact Finset.sum_congr (by ext i; simp; clear * - hl1_2; omega) (fun i hi => by
      simp at hi; exact hfn_pos i (by clear * - hi; omega))
  · rw [← s5_filter_slice_sum (M := M) (a := l₁) (k := l₂ - 1) (by clear * - hM3; omega) (by clear * - hl1_2; omega)
      (by clear * - hl1_2 hl2_2 hl3_2 hl_sum; omega) P2 σ hP2l (fun r hr => by simpa using hσ_P2 r hr) f]
    exact Finset.sum_congr (by ext i; simp; clear * - hl2_2; omega) (fun i hi => by
      simp at hi; exact hfn_pos i (by clear * - hi hl1_2; omega))
  · rw [← s5_filter_slice_sum (M := M) (a := l₁ + l₂ - 1) (k := l₃ - 1) (by clear * - hM3; omega)
      (by clear * - hl1_2 hl2_2; omega) (by clear * - hl1_2 hl2_2 hl3_2 hl_sum; omega) P3 σ hP3l
      (fun r hr => by
        have heq : (⟨l₁ + l₂ - 1 - 1 + r, by clear * - hr hl1_2 hl2_2 hl3_2 hl_sum; omega⟩ : Fin (M - 1)) =
            ⟨l₁ + l₂ - 2 + r, by clear * - hr hl1_2 hl2_2 hl3_2 hl_sum; omega⟩ := by
          ext; simp; clear * - hl1_2 hl2_2; omega
        rw [heq]; exact hσ_P3 r hr) f]
    exact Finset.sum_congr (by ext i; simp; clear * - hl1_2 hl2_2 hl3_2 hl_sum; omega) (fun i hi => by
      simp at hi; exact hfn_pos i (by clear * - hi hl1_2 hl2_2; omega))
  · have hM1 : M = (M - 1) + 1 := by clear * - hM3; omega
    have h1 : (∑ i : Fin M, fn i) = fn ⟨0, by clear * - hM3; omega⟩ +
        ∑ u : Fin (M - 1), fn ⟨u.val + 1, by omega⟩ := by
      have := Fin.sum_univ_succ (fun i : Fin ((M - 1) + 1) => fn ⟨i.val, by omega⟩)
      have hl : (∑ i : Fin M, fn i) = ∑ i : Fin ((M - 1) + 1), fn ⟨i.val, by omega⟩ :=
        Fintype.sum_equiv (finCongr hM1) _ _ (fun _ => rfl)
      rw [hl, this]; rfl
    rw [h1, hfn0]; congr 1
    have h2 : (∑ u : Fin (M - 1), fn ⟨u.val + 1, by omega⟩) = ∑ u : Fin (M - 1), f (σ u) :=
      Finset.sum_congr rfl (fun u _ => by
        rw [hfn_pos ⟨u.val + 1, by omega⟩ (by simp)]; congr 2)
    rw [h2]; exact Fintype.sum_equiv σ _ f (fun _ => rfl)


private lemma s5_t_lt_M_face_ops {M l₁ l₂ l₃ : ℕ}
    (hM3 : 3 ≤ M) (hl1_2 : 2 ≤ l₁) (hl2_2 : 2 ≤ l₂) (hl3_2 : 2 ≤ l₃) (hl_sum : l₁ + l₂ + l₃ = M + 2)
    (P1 P2 P3 : List (Fin (M - 1))) (σ : Fin (M - 1) ≃ Fin (M - 1))
    (hP1l : P1.length = l₁ - 1) (hP2l : P2.length = l₂ - 1) (hP3l : P3.length = l₃ - 1)
    (hσ_P1 : ∀ r (hr : r < l₁ - 1), σ ⟨r, by omega⟩ = P1[r]'(by omega))
    (hσ_P2 : ∀ r (hr : r < l₂ - 1), σ ⟨l₁ - 1 + r, by omega⟩ = P2[r]'(by omega))
    (hσ_P3 : ∀ r (hr : r < l₃ - 1), σ ⟨l₁ + l₂ - 2 + r, by omega⟩ = P3[r]'(by omega))
    (D_hub : ℕ) (f_df : Fin (M - 1) → ℕ) (g : Fin M → ℕ)
    (hg0 : g ⟨0, by omega⟩ = D_hub)
    (hg_pos : ∀ i : Fin M, (_ : i.val ≠ 0) → g i = f_df (σ ⟨i.val - 1, by omega⟩)) :
    (∑ i : Fin M, if s5TltMFace l₁ l₂ i = 0 then g i else 0) = D_hub + (P1.map f_df).sum ∧
    (∑ i : Fin M, if s5TltMFace l₁ l₂ i = 1 then g i else 0) = (P2.map f_df).sum ∧
    (∑ i : Fin M, if s5TltMFace l₁ l₂ i = 2 then g i else 0) = (P3.map f_df).sum := by
  rcases s5_t_lt_M_slice_identities hM3 hl1_2 hl2_2 hl3_2 hl_sum P1 P2 P3 σ hP1l hP2l hP3l
    hσ_P1 hσ_P2 hσ_P3 D_hub f_df g hg0 hg_pos with ⟨hs1, hs2, hs3, _⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [← hs1, ← Finset.sum_filter]
    have hflt : Finset.univ.filter (fun i : Fin M => s5TltMFace l₁ l₂ i = 0) =
        insert ⟨0, by clear * - hM3; omega⟩ (Finset.univ.filter (fun i : Fin M => 1 ≤ i.val ∧ i.val < l₁)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, s5TltMFace]
      by_cases h1' : i.val < l₁
      · simp [h1']; clear * - h1' hl1_2; omega
      · by_cases h2' : i.val < l₁ + l₂ - 1
        · simp [h1', h2']; clear * - h1' hl1_2; omega
        · simp [h1', h2']; clear * - h1' hl1_2; omega
    rw [hflt, Finset.sum_insert (by simp), hg0]
  · rw [← hs2, ← Finset.sum_filter]
    have hflt1 : Finset.univ.filter (fun i : Fin M => s5TltMFace l₁ l₂ i = 1) =
        Finset.univ.filter (fun i : Fin M => l₁ ≤ i.val ∧ i.val < l₁ + l₂ - 1) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; dsimp only [s5TltMFace]
      split_ifs with h1' h2'
      · exact ⟨fun h => absurd h (by decide), fun h => by clear * - h1' h; omega⟩
      · exact ⟨fun _ => ⟨by clear * - h1'; omega, h2'⟩, fun _ => rfl⟩
      · exact ⟨fun h => absurd h (by decide), fun h => by clear * - h2' h; omega⟩
    rw [hflt1]
  · rw [← hs3, ← Finset.sum_filter]
    have hflt2 : Finset.univ.filter (fun i : Fin M => s5TltMFace l₁ l₂ i = 2) =
        Finset.univ.filter (fun i : Fin M => l₁ + l₂ - 1 ≤ i.val) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; dsimp only [s5TltMFace]
      split_ifs with h1' h2'
      · exact ⟨fun h => absurd h (by decide), fun h => by clear * - h1' hl2_2 h; omega⟩
      · exact ⟨fun h => absurd h (by decide), fun h => by clear * - h2' h; omega⟩
      · exact ⟨fun _ => by clear * - h2'; omega, fun _ => rfl⟩
    rw [hflt2]


private def s5PermItem {M : ℕ} (hM2 : 2 ≤ M) (L : List S5Item) (hL : L.length = M)
    (σ : Fin (M - 1) ≃ Fin (M - 1)) (i : Fin M) : S5Item :=
  if _ : i.val = 0 then L[0]'(by omega)
  else L[(σ ⟨i.val - 1, by omega⟩).val + 1]'(by omega)


private def s5PermNat {M : ℕ} (hM2 : 2 ≤ M) (e0 : ℕ) (L : List ℕ) (hL : L.length = M - 1)
    (σ : Fin (M - 1) ≃ Fin (M - 1)) (i : Fin M) : ℕ :=
  if _ : i.val = 0 then e0
  else L[(σ ⟨i.val - 1, by omega⟩).val]'(by omega)


private lemma s5_t_lt_M_deg_eqs {M l₁ l₂ d_start d_end eb0 ec0 : ℕ}
    (hM3 : 3 ≤ M) (hl1_2 : 2 ≤ l₁) (hl2_2 : 2 ≤ l₂) (hbound : l₁ + l₂ - 2 < M)
    (b_cur c_in : List S5Item) (d_int eb_int ec_int : List ℕ)
    (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1)
    (js je : Fin (M - 1)) (σ : Fin (M - 1) ≃ Fin (M - 1))
    (hσ_s : 0 < d_start → σ ⟨0, by omega⟩ = js)
    (hσ_e : 0 < d_end → σ ⟨l₁ + l₂ - 3, by omega⟩ = je)
    (hb0_eq : 3 + d_start + eb0 = (b_cur[0]'(by omega)).deg)
    (hc0_eq : 3 + d_end + ec0 = (c_in[0]'(by omega)).deg)
    (hpt : ∀ i (hi : i < M - 1),
      2 + d_int[i]'(by omega) + (if i = je.val then d_end else 0) + eb_int[i]'(by omega) =
        (b_cur[i + 1]'(by omega)).deg ∧
      2 + d_int[i]'(by omega) + (if i = js.val then d_start else 0) + ec_int[i]'(by omega) =
        (c_in[i + 1]'(by omega)).deg) :
    (∀ i : Fin M, (if i.val = 0 then 3 else 2) +
      (∑ j : Fin M, s5TltMDg (l₁ := l₁) (l₂ := l₂) d_start d_end (fun u => d_int[(σ u).val]'(by omega)) i j) +
      s5PermNat (by omega) eb0 eb_int hebl σ i = (s5PermItem (by omega) b_cur hblen σ i).deg) ∧
    (∀ j : Fin M, (if j.val = 0 then 3 else 2) +
      (∑ i : Fin M, s5TltMDg (l₁ := l₁) (l₂ := l₂) d_start d_end (fun u => d_int[(σ u).val]'(by omega)) i j) +
      s5PermNat (by omega) ec0 ec_int hecl σ j = (s5PermItem (by omega) c_in hclen σ j).deg) := by
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rw [s5TltMDg_row hl1_2 hl2_2 hbound]
    by_cases hi0 : i.val = 0
    · simp only [hi0, ↓reduceDIte, ↓reduceIte, s5PermItem, s5PermNat]; exact hb0_eq
    · let u : Fin (M - 1) := ⟨i.val - 1, by omega⟩
      have hptu := (hpt (σ u).val (σ u).isLt).1
      simp only [hi0, ↓reduceDIte, ↓reduceIte, s5PermItem, s5PermNat]
      by_cases hie : i.val = l₁ + l₂ - 2
      · have hue : u = ⟨l₁ + l₂ - 3, by clear * - hl1_2 hl2_2 hbound; omega⟩ := by
          ext; simp [u, hie]; clear * - hl1_2 hl2_2; omega
        have hif : (if (σ u).val = je.val then d_end else 0) = d_end := by
          by_cases hde0 : d_end = 0
          · simp [hde0]
          · rw [hue, hσ_e (by clear * - hde0; omega)]; simp
        rw [if_pos hie]; rw [hif] at hptu; dsimp only [u] at hptu; clear * - hptu; omega
      · have hne : u ≠ ⟨l₁ + l₂ - 3, by clear * - hl1_2 hl2_2 hbound; omega⟩ := fun h => by
          have := congrArg Fin.val h; simp [u] at this; clear * - this hie hi0 hl1_2 hl2_2; omega
        have hif : (if (σ u).val = je.val then d_end else 0) = 0 := by
          by_cases hde0 : d_end = 0
          · simp [hde0]
          · have h1 := hσ_e (by clear * - hde0; omega)
            have : (σ u).val ≠ je.val := fun heq => hne (σ.injective ((Fin.ext heq).trans h1.symm))
            simp [this]
        rw [if_neg hie, zero_add]; rw [hif] at hptu; dsimp only [u] at hptu; clear * - hptu; omega
  · rw [s5TltMDg_col hl1_2 hl2_2 hbound]
    by_cases hj0 : j.val = 0
    · simp only [hj0, ↓reduceDIte, ↓reduceIte, s5PermItem, s5PermNat]; exact hc0_eq
    · let u : Fin (M - 1) := ⟨j.val - 1, by omega⟩
      have hptu := (hpt (σ u).val (σ u).isLt).2
      simp only [hj0, ↓reduceDIte, ↓reduceIte, s5PermItem, s5PermNat]
      by_cases hj1 : j.val = 1
      · have hus : u = ⟨0, by clear * - hM3; omega⟩ := by ext; simp [u, hj1]
        have hif : (if (σ u).val = js.val then d_start else 0) = d_start := by
          by_cases hds0 : d_start = 0
          · simp [hds0]
          · rw [hus, hσ_s (by clear * - hds0; omega)]; simp
        rw [if_pos hj1]; rw [hif] at hptu; dsimp only [u] at hptu; clear * - hptu; omega
      · have hne : u ≠ ⟨0, by clear * - hM3; omega⟩ := fun h => by
          have := congrArg Fin.val h; simp [u] at this; clear * - this hj0 hj1; omega
        have hif : (if (σ u).val = js.val then d_start else 0) = 0 := by
          by_cases hds0 : d_start = 0
          · simp [hds0]
          · have h1 := hσ_s (by clear * - hds0; omega)
            have : (σ u).val ≠ js.val := fun heq => hne (σ.injective ((Fin.ext heq).trans h1.symm))
            simp [this]
        rw [if_neg hj1, zero_add]; rw [hif] at hptu; dsimp only [u] at hptu; clear * - hptu; omega


private lemma s5_t_lt_M_universal {d M p q t sr b₁ c₁ : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hqt : q ≤ t) (htM : t < M)
    (b_cur c_in : List S5Item) (co : List ℕ)
    (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) b_cur)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hb0 : 3 ≤ (b_cur[0]'(by omega)).deg)
    (hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) c_in)
    (hc_all : ∀ it ∈ c_in, it.valid false) (hc0 : 3 ≤ (c_in[0]'(by omega)).deg)
    (hco_pos : ∀ y ∈ co, 2 ≤ y)
    (hsum1 : (b_cur.map S5Item.deg).sum = (2 * M + 1) + sr + co.length + c₁)
    (hsum2 : (b_cur.map S5Item.deg).sum + b₁ = (c_in.map S5Item.deg).sum + co.sum + c₁)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF b_cur + s5ItemsDF c_in + b₁ + c₁ + co.length)
    (hd : d = p + q + t + sr + s5ItemsDS b_cur + s5ItemsDS c_in)
    (hend : sr ≤ s5DcapInt b_cur c_in + s5EndCap b_cur c_in) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ
        Multiset.replicate (sr + s5ItemsDS b_cur + s5ItemsDS c_in) 1 ∧
      fullCycleType y = s5ItemsWMs b_cur + s5ItemsBExt b_cur + s5ItemsBExt c_in +
        Multiset.replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs c_in + s5ItemsCExt b_cur + s5ItemsCExt c_in +
        (co : Multiset ℕ) + Multiset.replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have _ := hp2
  have hM2 : 2 ≤ M := by clear * - hM3; omega
  rcases s5_diag_zero_hub b_cur c_in sr hM2 hblen hclen hbpw
    (fun it hit => (hb_all it hit).1) hb0 hcpw (fun it hit => (hc_all it hit).1) hc0 hend with
    ⟨d_start, d_end, js, je, d_int, eb_int, ec_int, eb0, ec0,
     hdil, hebl, hecl, hsr_sum, hb0_eq, hc0_eq, hpt, hbsum, hcsum, hjs_ne, _⟩
  have heb_tot : eb0 + eb_int.sum = co.length + c₁ := by clear * - hbsum hsum1; omega
  have hec_tot : ec0 + ec_int.sum + co.sum = co.length + b₁ := by clear * - hcsum hsum1 hsum2; omega
  let f_eb : Fin (M - 1) → ℕ := fun u => eb_int[u.val]'(by omega)
  let f_ec : Fin (M - 1) → ℕ := fun u => ec_int[u.val]'(by omega)
  let f_df : Fin (M - 1) → ℕ := fun u => (b_cur[u.val + 1]'(by omega)).dF + (c_in[u.val + 1]'(by omega)).dF
  let D_hub := (b_cur[0]'(by omega)).dF + (c_in[0]'(by omega)).dF
  rcases s5_t_lt_M_f_sums hM3 b_cur c_in eb_int ec_int hblen hclen hebl hecl with
    ⟨heb_fin, hec_fin, hdf_fin⟩
  have heb_fin' : (∑ u : Fin (M - 1), f_eb u) = eb_int.sum := heb_fin
  have hec_fin' : (∑ u : Fin (M - 1), f_ec u) = ec_int.sum := hec_fin
  have hdf_fin' : D_hub + (∑ u : Fin (M - 1), f_df u) = s5ItemsDF b_cur + s5ItemsDF c_in := hdf_fin
  rcases s5_t_lt_M_build_slices_aux (b₁ := b₁) (c₁ := c₁) (eb0 := eb0) (ec0 := ec0) (D_hub := D_hub)
    hM3 hpq hqt htM co hco_pos f_eb f_ec f_df
    (by rw [heb_fin']; exact heb_tot) (by rw [hec_fin']; exact hec_tot)
    (by rw [hdf_fin']; clear * - hsum_f; omega) js je hjs_ne with ⟨S⟩
  let b_fn : Fin M → S5Item := s5PermItem hM2 b_cur hblen S.σ
  let c_fn : Fin M → S5Item := s5PermItem hM2 c_in hclen S.σ
  let eb_fn : Fin M → ℕ := s5PermNat hM2 eb0 eb_int hebl S.σ
  let ec_fn : Fin M → ℕ := s5PermNat hM2 ec0 ec_int hecl S.σ
  let d_fn : Fin (M - 1) → ℕ := fun u => d_int[(S.σ u).val]'(by omega)
  let dg : Fin M → Fin M → ℕ := s5TltMDg (l₁ := S.l₁) (l₂ := S.l₂) d_start d_end d_fn
  let faceOf : Fin M → Fin 3 := s5TltMFace S.l₁ S.l₂
  let wOps : Fin M → List (S5Op × Fin 3) := fun i => (b_fn i).ops.map (fun op => (op, faceOf i))
  let cOps : Fin M → List (S5Op × Fin 3) := fun j => (c_fn j).ops.map (fun op => (op, faceOf j))
  have hbound : S.l₁ + S.l₂ - 2 < M := by have := S.hl1_2; have := S.hl2_2; have := S.hl3_2; have := S.hl_sum; omega
  have hM_eq : M = S.l₁ + S.l₂ + S.l₃ - 2 := by have := S.hl1_2; have := S.hl2_2; have := S.hl3_2; have := S.hl_sum; omega
  rcases s5_t_lt_M_slice_identities hM3 S.hl1_2 S.hl2_2 S.hl3_2 S.hl_sum S.P1 S.P2 S.P3 S.σ S.hP1l S.hP2l S.hP3l
    S.hσ_P1 S.hσ_P2 S.hσ_P3 eb0 f_eb eb_fn (by simp [eb_fn, s5PermNat]) (fun i hi => by simp [eb_fn, s5PermNat, f_eb, hi]) with
    ⟨hSlice_eb1, hSlice_eb2, hSlice_eb3, hsum_eb_all⟩
  rcases s5_t_lt_M_slice_identities hM3 S.hl1_2 S.hl2_2 S.hl3_2 S.hl_sum S.P1 S.P2 S.P3 S.σ S.hP1l S.hP2l S.hP3l
    S.hσ_P1 S.hσ_P2 S.hσ_P3 ec0 f_ec ec_fn (by simp [ec_fn, s5PermNat]) (fun j hj => by simp [ec_fn, s5PermNat, f_ec, hj]) with
    ⟨hSlice_ec1, hSlice_ec2, hSlice_ec3, hsum_ec_all⟩
  rcases s5_t_lt_M_deg_eqs hM3 S.hl1_2 S.hl2_2 hbound b_cur c_in d_int eb_int ec_int
    hblen hclen hdil hebl hecl js je S.σ S.hσ_s S.hσ_e hb0_eq hc0_eq hpt with ⟨hdeg_b, hdeg_c⟩
  have hdg_tot : (∑ i : Fin M, ∑ j : Fin M, dg i j) = sr := by
    rw [s5TltMDg_tot S.hl1_2 S.hl2_2 hbound]
    have hd_eq : (∑ u : Fin (M - 1), d_fn u) = d_int.sum := by
      rw [Fintype.sum_equiv S.σ _ (fun v => d_int[v.val]'(by omega)) (fun _ => rfl)]
      rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem <;> simp [hdil]
    rw [hd_eq]; exact hsr_sum
  have hOps_face : ∀ r : Fin 3,
      (∑ i : Fin M, ((wOps i).map (fun z => if z.2 = r then s5OpDF z.1 else 0)).sum) +
      (∑ j : Fin M, ((cOps j).map (fun z => if z.2 = r then s5OpDF z.1 else 0)).sum) =
      ∑ i : Fin M, if faceOf i = r then (b_fn i).dF + (c_fn i).dF else 0 := fun r => by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have haux : ∀ (L : List S5Op) (t0 : Fin 3),
        ((L.map (fun op => (op, t0))).map (fun z => if z.2 = r then s5OpDF z.1 else 0)).sum =
        if t0 = r then s5OpsDF L else 0 := fun L t0 => by
      induction L with
      | nil => simp [s5OpsDF]
      | cons op rest ih => simp only [List.map_cons, List.sum_cons, s5OpsDF, ih]; split_ifs <;> omega
    dsimp only [wOps, cOps]; rw [haux, haux]; split_ifs <;> simp [S5Item.dF]
  rcases s5_t_lt_M_face_ops hM3 S.hl1_2 S.hl2_2 S.hl3_2 S.hl_sum S.P1 S.P2 S.P3 S.σ S.hP1l S.hP2l S.hP3l
    S.hσ_P1 S.hσ_P2 S.hσ_P3 D_hub f_df (fun i => (b_fn i).dF + (c_fn i).dF)
    (by simp [D_hub, b_fn, c_fn, s5PermItem]) (fun i hi => by simp [b_fn, c_fn, s5PermItem, f_df, hi]) with
    ⟨hF0_ops, hF1_ops, hF2_ops⟩
  have hds_b : (∑ i : Fin M, (b_fn i).ds) = s5ItemsDS b_cur :=
    (s5_perm_items_recombine hM2 b_cur hblen S.σ S5Item.ds).2
  have hds_c : (∑ j : Fin M, (c_fn j).ds) = s5ItemsDS c_in :=
    (s5_perm_items_recombine hM2 c_in hclen S.σ S5Item.ds).2
  have hbext_b : (∑ i : Fin M, (b_fn i).bExt) = s5ItemsBExt b_cur :=
    (s5_perm_items_recombine hM2 b_cur hblen S.σ S5Item.bExt).2
  have hbext_c : (∑ j : Fin M, (c_fn j).bExt) = s5ItemsBExt c_in :=
    (s5_perm_items_recombine hM2 c_in hclen S.σ S5Item.bExt).2
  have hcext_b : (∑ i : Fin M, (b_fn i).cExt) = s5ItemsCExt b_cur :=
    (s5_perm_items_recombine hM2 b_cur hblen S.σ S5Item.cExt).2
  have hcext_c : (∑ j : Fin M, (c_fn j).cExt) = s5ItemsCExt c_in :=
    (s5_perm_items_recombine hM2 c_in hclen S.σ S5Item.cExt).2
  have hbw_ms : (List.ofFn (fun i : Fin M => (b_fn i).deg + (b_fn i).dbw) : Multiset ℕ) = s5ItemsWMs b_cur :=
    (s5_perm_items_recombine hM2 b_cur hblen S.σ (fun it => it.deg + it.dbw)).1
  have hbc_ms : (List.ofFn (fun j : Fin M => (c_fn j).deg + (c_fn j).dbc) : Multiset ℕ) = s5ItemsCMs c_in :=
    (s5_perm_items_recombine hM2 c_in hclen S.σ (fun it => it.deg + it.dbc)).1
  have hC_ms : (S.C0 : Multiset ℕ) + (S.C1 : Multiset ℕ) + (S.C2 : Multiset ℕ) = (co : Multiset ℕ) := by
    have h := congrArg (fun L : List ℕ => (L : Multiset ℕ)) S.hC_app
    simpa only [← Multiset.coe_add] using h
  have hC_len : S.C0.length + S.C1.length + S.C2.length = co.length := by
    have h := congrArg List.length S.hC_app
    simpa only [List.length_append] using h
  rcases s5_thetaWB_finish (d := d) (l₁ := S.l₁) (l₂ := S.l₂) (l₃ := S.l₃) (M := M) (p := p) (q := q)
    (t := t) (m0 := S.m0) (m1 := S.m1) (m2 := S.m2) (c1 := c₁)
    (by have := S.hl1_2; omega) (by have := S.hl2_2; omega) (by have := S.hl3_2; omega) hM_eq b_fn c_fn
    (fun i => by dsimp only [b_fn, s5PermItem]; split_ifs <;> exact hb_all _ (List.getElem_mem _))
    (fun j => by dsimp only [c_fn, s5PermItem]; split_ifs <;> exact hc_all _ (List.getElem_mem _))
    dg
    (fun i j hpos => by
      dsimp only [dg, s5TltMDg] at hpos; split_ifs at hpos with h1 h2 h3
      · exact Or.inr (Or.inr (Or.inl ⟨S.hl1_2, Or.inl h1⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨S.hl2_2, Or.inr h2⟩)))
      · exact Or.inl h3
      · clear * - hpos; omega)
    eb_fn ec_fn hdeg_b hdeg_c
    wOps cOps (fun i => by simp [wOps, List.map_map, Function.comp_def])
    (fun j => by simp [cOps, List.map_map, Function.comp_def])
    (fun i op hop => by
      rcases List.mem_map.mp hop with ⟨o, _, rfl⟩
      dsimp only [s5ThetaTouch, faceOf, s5TltMFace]
      by_cases hi0 : i.val = 0
      · exact Or.inl hi0
      · split_ifs with h1 h2
        · exact Or.inr (Or.inl ⟨h1, Or.inl rfl⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨by clear * - h1; omega, h2, Or.inl rfl⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨by clear * - h2; omega, Or.inl rfl⟩)))
    (fun j op hop => by
      rcases List.mem_map.mp hop with ⟨o, _, rfl⟩
      dsimp only [s5ThetaTouch, faceOf, s5TltMFace]
      by_cases hj0 : j.val = 0
      · exact Or.inl hj0
      · split_ifs with h1 h2
        · exact Or.inr (Or.inl ⟨h1, Or.inl rfl⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨by clear * - h1; omega, h2, Or.inl rfl⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨by clear * - h2; omega, Or.inl rfl⟩)))
    (C0 := (S.C0 : Multiset ℕ)) (C1 := (S.C1 : Multiset ℕ)) (C2 := (S.C2 : Multiset ℕ))
    (fun y hy => by have := hco_pos y (by rw [← S.hC_app]; simp [Multiset.mem_coe.mp hy]); clear * - this; omega)
    (fun y hy => by have := hco_pos y (by rw [← S.hC_app]; simp [Multiset.mem_coe.mp hy]); clear * - this; omega)
    (fun y hy => by have := hco_pos y (by rw [← S.hC_app]; simp [Multiset.mem_coe.mp hy]); clear * - this; omega)
    (by simpa using S.hS0) (by simpa using S.hS1) (by simpa using S.hS2)
    (by rw [add_assoc (S.l₁ + S.l₃ - 1), hOps_face 0, hF0_ops]; exact S.hF0_eq)
    (by rw [add_assoc (S.l₁ + S.l₂ - 1), hOps_face 1, hF1_ops]; exact S.hF1_eq)
    (by rw [add_assoc (S.l₂ + S.l₃ - 1), hOps_face 2, hF2_ops]; exact S.hF2_eq)
    (by rw [hsum_eb_all, heb_fin']; simp only [Multiset.coe_card]; clear * - heb_tot hC_len; omega)
    (by rw [hsum_ec_all]; simp only [Multiset.sum_coe]; exact S.hsc_eq)
    (by rw [hSlice_eb1, hsum_eb_all]; simp only [Multiset.coe_card]; exact S.hb1_eq)
    (by rw [hSlice_eb2, hsum_eb_all]; simp only [Multiset.coe_card]; exact S.hb2_eq)
    (by rw [hSlice_eb3, hsum_eb_all]; simp only [Multiset.coe_card]; exact S.hb3_eq)
    (by rw [hSlice_ec1]; simp only [Multiset.sum_coe]; exact S.hc1_eq)
    (by rw [hSlice_ec2]; simp only [Multiset.sum_coe]; exact S.hc2_eq)
    (by rw [hSlice_ec3]; simp only [Multiset.sum_coe]; exact S.hc3_eq)
    (by rw [hSlice_eb1, hSlice_ec1]; simp only [Multiset.sum_coe, Multiset.coe_card]; exact S.hbc1_eq)
    (by rw [hSlice_eb2, hSlice_ec2]; simp only [Multiset.sum_coe, Multiset.coe_card]; exact S.hbc2_eq)
    (by rw [hSlice_eb3, hSlice_ec3]; simp only [Multiset.sum_coe, Multiset.coe_card]; exact S.hbc3_eq)
    (by rw [hdg_tot, hds_b, hds_c]; clear * - hd; omega) with
    ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  rw [hdg_tot, hds_b, hds_c] at hfx
  rw [hbw_ms, hbext_b, hbext_c] at hfy
  rw [hbc_ms, hcext_b, hcext_c, hC_ms] at hfz
  simp only [Multiset.coe_card] at hfy
  rw [S.hrep_b1] at hfy
  refine ⟨x, y, z, hfx, ?_, ?_, hxyz, htr⟩
  · rw [hfy]; abel
  · rw [hfz]; abel

private lemma s5_fin_exists_max :
    ∀ (n : ℕ) (_ : 1 ≤ n) (f : Fin n → ℕ),
      ∃ j : Fin n, ∀ i : Fin n, f i ≤ f j := by
  intro n
  induction n with
  | zero => intro hn; omega
  | succ k ih =>
    intro _ f
    by_cases hk : k = 0
    · subst hk
      refine ⟨⟨0, by omega⟩, fun i => ?_⟩
      have hi0 : i = ⟨0, by omega⟩ := by ext; omega
      rw [hi0]
    · rcases ih (by omega) (fun i : Fin k => f i.castSucc) with ⟨j0, hj0⟩
      by_cases hcmp : f j0.castSucc ≤ f (Fin.last k)
      · refine ⟨Fin.last k, fun i => ?_⟩
        by_cases hil : i.val = k
        · have : i = Fin.last k := by ext; exact hil
          rw [this]
        · exact le_trans (hj0 ⟨i.val, by omega⟩) hcmp
      · refine ⟨j0.castSucc, fun i => ?_⟩
        by_cases hil : i.val = k
        · have : i = Fin.last k := by ext; exact hil
          rw [this]; omega
        · exact hj0 ⟨i.val, by omega⟩


private lemma s5_diag_dom_arith (b0 c0 bi ci di rem0 rbe rcs : ℕ)
    (ie is_ : Bool)
    (hb0 : 3 ≤ b0) (hc0 : 3 ≤ c0) (hbi : 2 ≤ bi) (hci : 2 ≤ ci)
    (hbi_le : bi ≤ b0) (hci_le : ci ≤ c0)
    (hrem0_le : rem0 ≤ min (b0 - 3) (c0 - 3))
    (hrb_le : bi - 2 - di ≤ rbe) (hrc_le : ci - 2 - di ≤ rcs)
    (hfull_or : 0 < rem0 → bi - 2 - di = 0 ∨ ci - 2 - di = 0)
    (hie : ie = true → bi - 2 - di = rbe)
    (his : is_ = true → ci - 2 - di = rcs) :
    let d_end := min rem0 rbe
    let d_start := min (rem0 - d_end) rcs
    let d_00 := rem0 - d_end - d_start
    let eb0 := b0 - 3 - d_00 - d_start
    let ec0 := c0 - 3 - d_00 - d_end
    (bi - 2 - di - (if ie = true then d_end else 0)) +
      (ci - 2 - di - (if is_ = true then d_start else 0)) ≤ eb0 + ec0 + 2 := by
  intro d_end d_start d_00 eb0 ec0
  have hrb_ub : bi - 2 - di ≤ b0 - 2 := by omega
  have hrc_ub : ci - 2 - di ≤ c0 - 2 := by omega
  by_cases hrem0 : rem0 = 0
  · have hd1 : d_end = 0 := by dsimp only [d_end]; omega
    have hd2 : d_start = 0 := by dsimp only [d_start]; omega
    have hd3 : d_00 = 0 := by dsimp only [d_00]; omega
    dsimp only [eb0, ec0]; rw [hd1, hd2, hd3]; split_ifs <;> omega
  · rcases hfull_or (by omega) with h0 | h0
    · rw [h0]; simp only [Nat.zero_sub, zero_add]
      by_cases his_t : is_ = true
      · have hreq := his his_t
        rw [if_pos his_t, hreq]
        dsimp only [eb0, ec0, d_00, d_start, d_end]
        omega
      · rw [if_neg his_t, Nat.sub_zero]
        dsimp only [eb0, ec0, d_00, d_start, d_end]
        omega
    · rw [h0]; simp only [Nat.zero_sub, add_zero]
      by_cases hie_t : ie = true
      · have hreq := hie hie_t
        rw [if_pos hie_t, hreq]
        dsimp only [eb0, ec0, d_00, d_start, d_end]
        omega
      · rw [if_neg hie_t, Nat.sub_zero]
        dsimp only [eb0, ec0, d_00, d_start, d_end]
        omega


private lemma s5_diag_all_dom_bounds {M : ℕ} (b_cur c_in : List S5Item) (sr : ℕ)
    (hM2 : 2 ≤ M) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) b_cur)
    (hb2 : ∀ it ∈ b_cur, 2 ≤ it.deg) (hb0 : 3 ≤ (b_cur[0]'(by clear * - hM2 hblen; omega)).deg)
    (hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) c_in)
    (hc2 : ∀ it ∈ c_in, 2 ≤ it.deg) (hc0 : 3 ≤ (c_in[0]'(by clear * - hM2 hclen; omega)).deg)
    (d_00 d_start d_end rem0 eb0 ec0 : ℕ) (js je : Fin (M - 1))
    (d_int eb_int ec_int : List ℕ) (hdil : d_int.length = M - 1)
    (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1)
    (rem_b rem_c : Fin (M - 1) → ℕ)
    (hrem_b_eq : ∀ i : Fin (M - 1),
      rem_b i = (b_cur[i.val + 1]'(by clear * - i hblen; omega)).deg - 2 -
        d_int[i.val]'(by clear * - i hdil; omega))
    (hrem_c_eq : ∀ i : Fin (M - 1),
      rem_c i = (c_in[i.val + 1]'(by clear * - i hclen; omega)).deg - 2 -
        d_int[i.val]'(by clear * - i hdil; omega))
    (hje_max : ∀ i : Fin (M - 1), rem_b i ≤ rem_b je)
    (hjs_max : ∀ i : Fin (M - 1), rem_c i ≤ rem_c js)
    (hrem0_le : rem0 ≤ min ((b_cur[0]'(by clear * - hM2 hblen; omega)).deg - 3)
      ((c_in[0]'(by clear * - hM2 hclen; omega)).deg - 3))
    (hd_end : d_end = min rem0 (rem_b je))
    (hd_start : d_start = min (rem0 - d_end) (rem_c js))
    (hd_00 : d_00 = rem0 - d_end - d_start)
    (heb0 : eb0 = (b_cur[0]'(by clear * - hM2 hblen; omega)).deg - 3 - d_00 - d_start)
    (hec0 : ec0 = (c_in[0]'(by clear * - hM2 hclen; omega)).deg - 3 - d_00 - d_end)
    (hrem_split : d_00 + d_start + d_end = rem0)
    (heb_get : ∀ i (hi : i < M - 1),
      eb_int[i]'(by clear * - hi hebl; omega) = rem_b ⟨i, hi⟩ - (if i = je.val then d_end else 0))
    (hec_get : ∀ i (hi : i < M - 1),
      ec_int[i]'(by clear * - hi hecl; omega) = rem_c ⟨i, hi⟩ - (if i = js.val then d_start else 0))
    (hfull_zero : ∀ i : Fin (M - 1), 0 < rem0 → rem_b i = 0 ∨ rem_c i = 0) :
    (0 < d_start → 0 < d_end → js ≠ je) ∧
    (0 < d_00 + d_start + d_end → ∀ i (hi : i < M - 1),
      eb_int[i]'(by clear * - hi hebl; omega) = 0 ∨ ec_int[i]'(by clear * - hi hecl; omega) = 0) ∧
    (0 < d_00 → ∀ i (hi : i < M - 1),
      eb_int[i]'(by clear * - hi hebl; omega) + ec_int[i]'(by clear * - hi hecl; omega) ≤ eb0 + ec0) ∧
    (∀ i (hi : i < M - 1),
      eb_int[i]'(by clear * - hi hebl; omega) + ec_int[i]'(by clear * - hi hecl; omega) ≤ eb0 + ec0 + 2) := by
  have _ := sr
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hds hde heq
    have hrem_pos : 0 < rem0 := by clear * - hd_end hde; omega
    have hrb_pos : 0 < rem_b je := by clear * - hd_end hde; omega
    have hrc_pos : 0 < rem_c js := by clear * - hd_start hds; omega
    rw [heq] at hrc_pos
    rcases hfull_zero je hrem_pos with h0 | h0 <;> (clear * - hrb_pos hrc_pos h0; omega)
  · intro hpos i hi
    have hrem_pos : 0 < rem0 := by clear * - hpos hrem_split; omega
    rw [heb_get i hi, hec_get i hi]
    rcases hfull_zero ⟨i, hi⟩ hrem_pos with h0 | h0
    · left; rw [h0]; simp
    · right; rw [h0]; simp
  · intro hd00_pos i hi
    rw [heb_get i hi, hec_get i hi]
    have hrem_pos : 0 < rem0 := by clear * - hd_00 hd_start hd_end hd00_pos; omega
    have hrb_le : rem_b ⟨i, hi⟩ ≤ rem_b je := hje_max ⟨i, hi⟩
    have hrc_le : rem_c ⟨i, hi⟩ ≤ rem_c js := hjs_max ⟨i, hi⟩
    have hde_eq : d_end = rem_b je := by clear * - hd_00 hd_start hd_end hd00_pos; omega
    have hds_eq : d_start = rem_c js := by clear * - hd_00 hd_start hd_end hd00_pos; omega
    have heb0_ge : rem_b je ≤ eb0 := by clear * - heb0 hrem_split hrem0_le hde_eq hds_eq; omega
    have hec0_ge : rem_c js ≤ ec0 := by clear * - hec0 hrem_split hrem0_le hde_eq hds_eq; omega
    rcases hfull_zero ⟨i, hi⟩ hrem_pos with h0 | h0
    · rw [h0]; simp only [Nat.zero_sub, zero_add]
      have h1 : rem_c ⟨i, hi⟩ - (if i = js.val then d_start else 0) ≤ rem_c js :=
        le_trans (Nat.sub_le _ _) hrc_le
      clear * - h1 hec0_ge; omega
    · rw [h0]; simp only [Nat.zero_sub, add_zero]
      have h1 : rem_b ⟨i, hi⟩ - (if i = je.val then d_end else 0) ≤ rem_b je :=
        le_trans (Nat.sub_le _ _) hrb_le
      clear * - h1 heb0_ge; omega
  · intro i hi
    have hib : i + 1 < b_cur.length := by clear * - hi hblen; omega
    have hic : i + 1 < c_in.length := by clear * - hi hclen; omega
    have hid : i < d_int.length := by clear * - hi hdil; omega
    rw [heb_get i hi, hec_get i hi]
    have hbi_le : (b_cur[i + 1]'hib).deg ≤ (b_cur[0]'(by clear * - hM2 hblen; omega)).deg :=
      list_pairwise_ge_getElem hbpw (Nat.succ_pos i) hib
    have hci_le : (c_in[i + 1]'hic).deg ≤ (c_in[0]'(by clear * - hM2 hclen; omega)).deg :=
      list_pairwise_ge_getElem hcpw (Nat.succ_pos i) hic
    have hbi2 : 2 ≤ (b_cur[i + 1]'hib).deg := hb2 _ (List.getElem_mem hib)
    have hci2 : 2 ≤ (c_in[i + 1]'hic).deg := hc2 _ (List.getElem_mem hic)
    have hrb_i := hrem_b_eq ⟨i, hi⟩; dsimp only at hrb_i
    have hrc_i := hrem_c_eq ⟨i, hi⟩; dsimp only at hrc_i
    have hres := s5_diag_dom_arith
      (b_cur[0]'(by clear * - hM2 hblen; omega)).deg (c_in[0]'(by clear * - hM2 hclen; omega)).deg
      (b_cur[i + 1]'hib).deg (c_in[i + 1]'hic).deg
      (d_int[i]'hid) rem0 (rem_b je) (rem_c js)
      (decide (i = je.val)) (decide (i = js.val))
      hb0 hc0 hbi2 hci2 hbi_le hci_le hrem0_le
      (hrb_i ▸ hje_max ⟨i, hi⟩) (hrc_i ▸ hjs_max ⟨i, hi⟩)
      (fun hpos => by
        rcases hfull_zero ⟨i, hi⟩ hpos with h0 | h0
        · left; rw [← hrb_i]; exact h0
        · right; rw [← hrc_i]; exact h0)
      (fun h => by
        rw [← hrb_i]; exact congrArg rem_b (Fin.ext (of_decide_eq_true h)))
      (fun h => by
        rw [← hrc_i]; exact congrArg rem_c (Fin.ext (of_decide_eq_true h)))
    dsimp only at hres
    rw [← hd_end, ← hd_start, ← hd_00, ← heb0, ← hec0, ← hrb_i, ← hrc_i] at hres
    simpa only [decide_eq_true_eq] using hres


private lemma s5_diag_all_dom {M : ℕ} (b_cur c_in : List S5Item) (sr : ℕ)
    (hM2 : 2 ≤ M) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) b_cur)
    (hb2 : ∀ it ∈ b_cur, 2 ≤ it.deg) (hb0 : 3 ≤ (b_cur[0]'(by omega)).deg)
    (hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) c_in)
    (hc2 : ∀ it ∈ c_in, 2 ≤ it.deg) (hc0 : 3 ≤ (c_in[0]'(by omega)).deg)
    (hall : sr ≤ s5DcapAll b_cur c_in) :
    ∃ (d_00 d_start d_end : ℕ) (j_start j_end : Fin (M - 1))
      (d_int eb_int ec_int : List ℕ) (eb0 ec0 : ℕ)
      (_ : d_int.length = M - 1) (_ : eb_int.length = M - 1) (_ : ec_int.length = M - 1),
      d_00 + d_start + d_end + d_int.sum = sr ∧
      3 + d_00 + d_start + eb0 = (b_cur[0]'(by omega)).deg ∧
      3 + d_00 + d_end + ec0 = (c_in[0]'(by omega)).deg ∧
      (∀ i (hi : i < M - 1),
        2 + d_int[i]'(by omega) + (if i = j_end.val then d_end else 0) + eb_int[i]'(by omega) =
          (b_cur[i + 1]'(by omega)).deg ∧
        2 + d_int[i]'(by omega) + (if i = j_start.val then d_start else 0) + ec_int[i]'(by omega) =
          (c_in[i + 1]'(by omega)).deg) ∧
      eb0 + eb_int.sum + (2 * M + 1) + sr = (b_cur.map S5Item.deg).sum ∧
      ec0 + ec_int.sum + (2 * M + 1) + sr = (c_in.map S5Item.deg).sum ∧
      (0 < d_start → 0 < d_end → j_start ≠ j_end) ∧
      (0 < d_00 + d_start + d_end → ∀ i (hi : i < M - 1),
        eb_int[i]'(by omega) = 0 ∨ ec_int[i]'(by omega) = 0) ∧
      (0 < d_00 → ∀ i (hi : i < M - 1), eb_int[i]'(by omega) + ec_int[i]'(by omega) ≤ eb0 + ec0) ∧
      (∀ i (hi : i < M - 1), eb_int[i]'(by omega) + ec_int[i]'(by omega) ≤ eb0 + ec0 + 2) := by
  have h0b : 0 < b_cur.length := by clear * - hM2 hblen; omega
  have h0c : 0 < c_in.length := by clear * - hM2 hclen; omega
  have hb_cons : b_cur = (b_cur[0]'h0b) :: b_cur.tail := by
    cases b_cur with | nil => simp at h0b | cons _ _ => rfl
  have hc_cons : c_in = (c_in[0]'h0c) :: c_in.tail := by
    cases c_in with | nil => simp at h0c | cons _ _ => rfl
  have hhd_b : b_cur.headD ⟨3, []⟩ = b_cur[0]'h0b := by
    cases b_cur with | nil => simp at h0b | cons _ _ => rfl
  have hhd_c : c_in.headD ⟨3, []⟩ = c_in[0]'h0c := by
    cases c_in with | nil => simp at h0c | cons _ _ => rfl
  have hcaps_len : (s5DiagCaps b_cur c_in).length = M - 1 := by simp [s5DiagCaps, hblen, hclen]
  have hcaps_sum : (s5DiagCaps b_cur c_in).sum = s5DcapInt b_cur c_in := rfl
  have hcaps_get : ∀ i (hi : i < M - 1),
      (s5DiagCaps b_cur c_in)[i]'(by clear * - hi hcaps_len; omega) =
        min ((b_cur[i + 1]'(by clear * - hi hblen; omega)).deg - 2)
            ((c_in[i + 1]'(by clear * - hi hclen; omega)).deg - 2) := by
    intro i hi; simp only [s5DiagCaps, List.getElem_map, List.getElem_zip, List.getElem_tail]
  obtain ⟨d_int, hd_int⟩ : ∃ l, l = s5DiagPrefix (s5DiagCaps b_cur c_in) sr := ⟨_, rfl⟩
  rcases s5DiagPrefix_props (s5DiagCaps b_cur c_in) sr with ⟨hdil0, hdile, hdisum, hdifull⟩
  rw [← hd_int] at hdil0 hdisum hdifull
  have hdil : d_int.length = M - 1 := hdil0.trans hcaps_len
  have hdile' : ∀ i (hi : i < M - 1),
      d_int[i]'(by clear * - hi hdil; omega) ≤
        (s5DiagCaps b_cur c_in)[i]'(by clear * - hi hcaps_len; omega) := by
    intro i hi
    have h := hdile i (by clear * - hi hcaps_len; omega)
    have heq : (s5DiagPrefix (s5DiagCaps b_cur c_in) sr)[i]'(by rw [s5DiagPrefix_length, hcaps_len]; exact hi) =
        d_int[i]'(by clear * - hi hdil; omega) := by subst hd_int; rfl
    rwa [heq] at h
  obtain ⟨rem_b, hrem_b⟩ : ∃ f : Fin (M - 1) → ℕ, ∀ i : Fin (M - 1),
      f i = (b_cur[i.val + 1]'(by clear * - i hblen; omega)).deg - 2 -
        d_int[i.val]'(by clear * - i hdil; omega) := ⟨_, fun _ => rfl⟩
  obtain ⟨rem_c, hrem_c⟩ : ∃ f : Fin (M - 1) → ℕ, ∀ i : Fin (M - 1),
      f i = (c_in[i.val + 1]'(by clear * - i hclen; omega)).deg - 2 -
        d_int[i.val]'(by clear * - i hdil; omega) := ⟨_, fun _ => rfl⟩
  rcases s5_fin_exists_max (M - 1) (by clear * - hM2; omega) rem_b with ⟨je, hje_max⟩
  rcases s5_fin_exists_max (M - 1) (by clear * - hM2; omega) rem_c with ⟨js, hjs_max⟩
  obtain ⟨rem0, hrem0⟩ : ∃ v, v = sr - d_int.sum := ⟨_, rfl⟩
  have hrem0_le : rem0 ≤ min ((b_cur[0]'h0b).deg - 3) ((c_in[0]'h0c).deg - 3) := by
    simp only [s5DcapAll, hhd_b, hhd_c] at hall
    rw [hrem0, hdisum, hcaps_sum]; clear * - hall; omega
  obtain ⟨d_end, hd_end⟩ : ∃ v, v = min rem0 (rem_b je) := ⟨_, rfl⟩
  obtain ⟨d_start, hd_start⟩ : ∃ v, v = min (rem0 - d_end) (rem_c js) := ⟨_, rfl⟩
  obtain ⟨d_00, hd_00⟩ : ∃ v, v = rem0 - d_end - d_start := ⟨_, rfl⟩
  obtain ⟨eb0, heb0⟩ : ∃ v, v = (b_cur[0]'h0b).deg - 3 - d_00 - d_start := ⟨_, rfl⟩
  obtain ⟨ec0, hec0⟩ : ∃ v, v = (c_in[0]'h0c).deg - 3 - d_00 - d_end := ⟨_, rfl⟩
  obtain ⟨eb_int, heb_int⟩ : ∃ l, l = List.ofFn (fun i : Fin (M - 1) =>
    rem_b i - (if i.val = je.val then d_end else 0)) := ⟨_, rfl⟩
  obtain ⟨ec_int, hec_int⟩ : ∃ l, l = List.ofFn (fun i : Fin (M - 1) =>
    rem_c i - (if i.val = js.val then d_start else 0)) := ⟨_, rfl⟩
  have hebl : eb_int.length = M - 1 := by rw [heb_int, List.length_ofFn]
  have hecl : ec_int.length = M - 1 := by rw [hec_int, List.length_ofFn]
  have heb_get : ∀ i (hi : i < M - 1),
      eb_int[i]'(by clear * - hi hebl; omega) = rem_b ⟨i, hi⟩ - (if i = je.val then d_end else 0) := by
    intro i hi; simp only [heb_int, List.getElem_ofFn]
  have hec_get : ∀ i (hi : i < M - 1),
      ec_int[i]'(by clear * - hi hecl; omega) = rem_c ⟨i, hi⟩ - (if i = js.val then d_start else 0) := by
    intro i hi; simp only [hec_int, List.getElem_ofFn]
  have hrem_split : d_00 + d_start + d_end = rem0 := by
    clear * - hd_00 hd_start hd_end; omega
  have hd_tot : d_00 + d_start + d_end + d_int.sum = sr := by
    have hle : d_int.sum ≤ sr := by rw [hdisum]; exact Nat.min_le_left _ _
    clear * - hrem_split hrem0 hle; omega
  have hb0_le : d_00 + d_start ≤ (b_cur[0]'h0b).deg - 3 := by
    clear * - hrem_split hrem0_le; omega
  have hc0_le : d_00 + d_end ≤ (c_in[0]'h0c).deg - 3 := by
    clear * - hrem_split hrem0_le; omega
  have hpt : ∀ i (hi : i < M - 1),
      2 + d_int[i]'(by clear * - hi hdil; omega) + (if i = je.val then d_end else 0) +
        eb_int[i]'(by clear * - hi hebl; omega) = (b_cur[i + 1]'(by clear * - hi hblen; omega)).deg ∧
      2 + d_int[i]'(by clear * - hi hdil; omega) + (if i = js.val then d_start else 0) +
        ec_int[i]'(by clear * - hi hecl; omega) = (c_in[i + 1]'(by clear * - hi hclen; omega)).deg := by
    intro i hi
    have hib : i + 1 < b_cur.length := by clear * - hi hblen; omega
    have hic : i + 1 < c_in.length := by clear * - hi hclen; omega
    have hbi2 : 2 ≤ (b_cur[i + 1]'hib).deg := hb2 _ (List.getElem_mem hib)
    have hci2 : 2 ≤ (c_in[i + 1]'hic).deg := hc2 _ (List.getElem_mem hic)
    have hdle := hdile' i hi
    rw [hcaps_get i hi] at hdle
    rw [heb_get i hi, hec_get i hi]
    have hrb_i := hrem_b ⟨i, hi⟩; dsimp only at hrb_i
    have hrc_i := hrem_c ⟨i, hi⟩; dsimp only at hrc_i
    constructor
    · by_cases hie : i = je.val
      · have hde_le : d_end ≤ rem_b ⟨i, hi⟩ := by
          have heq : (⟨i, hi⟩ : Fin (M - 1)) = je := Fin.ext hie
          rw [heq, hd_end]; exact Nat.min_le_right _ _
        rw [if_pos hie]; clear * - hbi2 hdle hde_le hrb_i; omega
      · rw [if_neg hie]; clear * - hbi2 hdle hrb_i; omega
    · by_cases his : i = js.val
      · have hds_le : d_start ≤ rem_c ⟨i, hi⟩ := by
          have heq : (⟨i, hi⟩ : Fin (M - 1)) = js := Fin.ext his
          rw [heq, hd_start]; exact Nat.min_le_right _ _
        rw [if_pos his]; clear * - hci2 hdle hds_le hrc_i; omega
      · rw [if_neg his]; clear * - hci2 hdle hrc_i; omega
  have hbsum : eb0 + eb_int.sum + (2 * M + 1) + sr = (b_cur.map S5Item.deg).sum := by
    have ht := s5_sum_tail_deg_eq (M - 1) b_cur.tail d_int eb_int je.val d_end
      (by simp [hblen]) hdil hebl je.isLt
      (fun i hi => by rw [List.getElem_tail]; exact (hpt i hi).1)
    have hsp : (b_cur.map S5Item.deg).sum =
        (b_cur[0]'h0b).deg + (b_cur.tail.map S5Item.deg).sum := by
      conv_lhs => rw [hb_cons]
      simp only [List.map_cons, List.sum_cons]
    clear * - ht hsp hd_tot hb0 hb0_le heb0 hM2; omega
  have hcsum : ec0 + ec_int.sum + (2 * M + 1) + sr = (c_in.map S5Item.deg).sum := by
    have ht := s5_sum_tail_deg_eq (M - 1) c_in.tail d_int ec_int js.val d_start
      (by simp [hclen]) hdil hecl js.isLt
      (fun i hi => by rw [List.getElem_tail]; exact (hpt i hi).2)
    have hsp : (c_in.map S5Item.deg).sum =
        (c_in[0]'h0c).deg + (c_in.tail.map S5Item.deg).sum := by
      conv_lhs => rw [hc_cons]
      simp only [List.map_cons, List.sum_cons]
    clear * - ht hsp hd_tot hc0 hc0_le hec0 hM2; omega
  have hfull_zero : ∀ i : Fin (M - 1), 0 < rem0 → rem_b i = 0 ∨ rem_c i = 0 := by
    intro i hpos
    have hfull : (s5DiagCaps b_cur c_in).sum ≤ sr := by
      rw [hrem0, hdisum] at hpos; clear * - hpos; omega
    have hdi_eq : d_int[i.val]'(by clear * - i hdil; omega) =
        min ((b_cur[i.val + 1]'(by clear * - i hblen; omega)).deg - 2)
            ((c_in[i.val + 1]'(by clear * - i hclen; omega)).deg - 2) := by
      have hf : d_int = s5DiagCaps b_cur c_in := hdifull hfull
      have heq : d_int[i.val]'(by clear * - i hdil; omega) =
          (s5DiagCaps b_cur c_in)[i.val]'(by clear * - i hcaps_len; omega) := by
        subst hf; rfl
      rw [heq, hcaps_get i.val i.isLt]
    have hrb_i := hrem_b i; have hrc_i := hrem_c i
    clear * - hrb_i hrc_i hdi_eq; omega
  rcases s5_diag_all_dom_bounds b_cur c_in sr hM2 hblen hclen hbpw hb2 hb0 hcpw hc2 hc0
      d_00 d_start d_end rem0 eb0 ec0 js je d_int eb_int ec_int hdil hebl hecl
      rem_b rem_c hrem_b hrem_c hje_max hjs_max hrem0_le hd_end hd_start hd_00 heb0 hec0
      hrem_split heb_get hec_get hfull_zero with ⟨hjs_ne_je, hfull_or, hdom_d00, hdom_all⟩
  exact ⟨d_00, d_start, d_end, js, je, d_int, eb_int, ec_int, eb0, ec0,
    hdil, hebl, hecl, hd_tot,
    by clear * - heb0 hb0 hb0_le; omega,
    by clear * - hec0 hc0 hc0_le; omega,
    hpt, hbsum, hcsum, hjs_ne_je, hfull_or, hdom_d00, hdom_all⟩


private lemma s5_list_move_head {α : Type*} [DecidableEq α] (P : List α) (a : α) (ha : a ∈ P) :
    ∃ Q : List α, Q.Perm P ∧ Q.length = P.length ∧ ∃ R, Q = a :: R := by
  rcases List.append_of_mem ha with ⟨l1, l2, rfl⟩
  refine ⟨a :: (l1 ++ l2), ?_, by simp; omega, l1 ++ l2, rfl⟩
  exact List.perm_middle.symm


private lemma s5_list_move_last {α : Type*} [DecidableEq α] (P : List α) (b : α) (hb : b ∈ P) :
    ∃ Q : List α, Q.Perm P ∧ Q.length = P.length ∧ ∃ R, Q = R ++ [b] := by
  rcases List.append_of_mem hb with ⟨l1, l2, rfl⟩
  refine ⟨(l1 ++ l2) ++ [b], ?_, by simp, l1 ++ l2, rfl⟩
  have h1 : (l1 ++ b :: l2).Perm (b :: (l1 ++ l2)) := List.perm_middle
  have h2 : ((l1 ++ l2) ++ [b]).Perm (b :: (l1 ++ l2)) := by
    simpa using List.perm_append_singleton b (l1 ++ l2)
  exact h2.trans h1.symm


private lemma s5_list_place_ends {α : Type*} [DecidableEq α] (P : List α) (hnd : P.Nodup)
    (js je : α) (hds : Bool) (hde : Bool) (hne : hds = true → hde = true → js ≠ je) :
    ∃ Q : List α, Q.Perm P ∧ Q.length = P.length ∧
      (hds = true → js ∈ P → ∀ h : 0 < Q.length, Q[0]'h = js) ∧
      (hde = true → je ∈ P → ∀ h : 0 < Q.length, Q[Q.length - 1]'(by omega) = je) := by
  by_cases h1 : hds = true ∧ js ∈ P
  · rcases h1 with ⟨hs_t, hjs_in⟩
    rcases s5_list_move_head P js hjs_in with ⟨Q1, hQ1p, hQ1l, R, rfl⟩
    have hnd1 : (js :: R).Nodup := hQ1p.nodup_iff.mpr hnd
    by_cases h2 : hde = true ∧ je ∈ P
    · rcases h2 with ⟨he_t, hje_in⟩
      have hne_s : js ≠ je := hne hs_t he_t
      have hje_R : je ∈ R := by
        have hmem : je ∈ js :: R := hQ1p.mem_iff.mpr hje_in
        rcases List.mem_cons.mp hmem with rfl | hR
        · exact (hne_s rfl).elim
        · exact hR
      rcases s5_list_move_last R je hje_R with ⟨R', hR'p, hR'l, R0, rfl⟩
      refine ⟨js :: (R0 ++ [je]), (hR'p.cons js).trans hQ1p, by simp at hQ1l hR'l ⊢; omega,
        fun _ _ _ => rfl, fun _ _ hpos => ?_⟩
      have heq : js :: (R0 ++ [je]) = (js :: R0) ++ [je] := rfl
      simp only [heq, List.length_append, List.length_singleton, Nat.add_sub_cancel]
      simp [List.getElem_append_right]
    · refine ⟨js :: R, hQ1p, hQ1l, fun _ _ _ => rfl, fun he hje => (h2 ⟨he, hje⟩).elim⟩
  · by_cases h2 : hde = true ∧ je ∈ P
    · rcases h2 with ⟨he_t, hje_in⟩
      rcases s5_list_move_last P je hje_in with ⟨Q1, hQ1p, hQ1l, R0, rfl⟩
      refine ⟨R0 ++ [je], hQ1p, hQ1l, fun hs hjs => (h1 ⟨hs, hjs⟩).elim, fun _ _ _ => ?_⟩
      simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel]
      simp [List.getElem_append_right]
    · exact ⟨P, List.Perm.refl _, rfl, fun hs hjs => (h1 ⟨hs, hjs⟩).elim,
        fun he hje => (h2 ⟨he, hje⟩).elim⟩


private def s5GenDgMat {M : ℕ} (d_00 d_start d_end : ℕ) (ks ke : Fin M)
    (d_fn : Fin (M - 1) → ℕ) (i j : Fin M) : ℕ :=
  if i.val = 0 ∧ j.val = 0 then d_00
  else if i.val = 0 ∧ j = ks then d_start
  else if i = ke ∧ j.val = 0 then d_end
  else if h : 1 ≤ i.val ∧ i = j then d_fn ⟨i.val - 1, by omega⟩
  else 0


private lemma s5GenDgMat_row {M : ℕ} (d_00 d_start d_end : ℕ) {ks ke : Fin M}
    (hks : 1 ≤ ks.val) (hke : 1 ≤ ke.val) (d_fn : Fin (M - 1) → ℕ) (i : Fin M) :
    (∑ j : Fin M, s5GenDgMat d_00 d_start d_end ks ke d_fn i j) =
      if _ : i.val = 0 then d_00 + d_start
      else (if i = ke then d_end else 0) + d_fn ⟨i.val - 1, by omega⟩ := by
  by_cases hi0 : i.val = 0
  · simp only [hi0, ↓reduceDIte]
    have h0_ne_ks : (⟨0, by omega⟩ : Fin M) ≠ ks := fun h => by
      have := congrArg Fin.val h; simp at this; omega
    have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
    have hsum1 := Finset.add_sum_erase Finset.univ
      (fun j => s5GenDgMat d_00 d_start d_end ks ke d_fn i j) (Finset.mem_univ (⟨0, by omega⟩ : Fin M))
    have hks_mem : ks ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin M) :=
      Finset.mem_erase.mpr ⟨h0_ne_ks.symm, Finset.mem_univ ks⟩
    have hsum2 := Finset.add_sum_erase (Finset.univ.erase (⟨0, by omega⟩ : Fin M))
      (fun j => s5GenDgMat d_00 d_start d_end ks ke d_fn i j) hks_mem
    have hrest : ∑ j ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin M)).erase ks,
        s5GenDgMat d_00 d_start d_end ks ke d_fn i j = 0 :=
      Finset.sum_eq_zero (fun j hj => by
        have hj1 := (Finset.mem_erase.mp hj).1
        have hj2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        have hjv : j.val ≠ 0 := fun h => hj2 (Fin.ext h)
        simp [s5GenDgMat, hi0, hjv, hj1])
    have hv0 : s5GenDgMat d_00 d_start d_end ks ke d_fn i ⟨0, by omega⟩ = d_00 := by
      simp [s5GenDgMat, hi0]
    have hvks : s5GenDgMat d_00 d_start d_end ks ke d_fn i ks = d_start := by
      simp [s5GenDgMat, hi0, show ks.val ≠ 0 by omega]
    rw [← hsum1, ← hsum2, hrest, hv0, hvks, add_zero]
  · simp only [hi0, ↓reduceDIte]
    have h0_ne_i : (⟨0, by omega⟩ : Fin M) ≠ i := fun h => hi0 (congrArg Fin.val h).symm
    have hsum1 := Finset.add_sum_erase Finset.univ
      (fun j => s5GenDgMat d_00 d_start d_end ks ke d_fn i j) (Finset.mem_univ (⟨0, by omega⟩ : Fin M))
    have hi_mem : i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin M) :=
      Finset.mem_erase.mpr ⟨h0_ne_i.symm, Finset.mem_univ i⟩
    have hsum2 := Finset.add_sum_erase (Finset.univ.erase (⟨0, by omega⟩ : Fin M))
      (fun j => s5GenDgMat d_00 d_start d_end ks ke d_fn i j) hi_mem
    have hrest : ∑ j ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin M)).erase i,
        s5GenDgMat d_00 d_start d_end ks ke d_fn i j = 0 :=
      Finset.sum_eq_zero (fun j hj => by
        have hj1 := (Finset.mem_erase.mp hj).1
        have hj2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        have hjv : j.val ≠ 0 := fun h => hj2 (Fin.ext h)
        simp [s5GenDgMat, hi0, hjv, Ne.symm hj1])
    have hv0 : s5GenDgMat d_00 d_start d_end ks ke d_fn i ⟨0, by omega⟩ =
        if i = ke then d_end else 0 := by
      simp [s5GenDgMat, hi0, show i ≠ ⟨0, by omega⟩ from h0_ne_i.symm]
    have hvi : s5GenDgMat d_00 d_start d_end ks ke d_fn i i = d_fn ⟨i.val - 1, by omega⟩ := by
      simp [s5GenDgMat, hi0, show 1 ≤ i.val by omega]
    rw [← hsum1, ← hsum2, hrest, hv0, hvi, add_zero]


private lemma s5GenDgMat_col {M : ℕ} (d_00 d_start d_end : ℕ) {ks ke : Fin M}
    (hks : 1 ≤ ks.val) (hke : 1 ≤ ke.val) (d_fn : Fin (M - 1) → ℕ) (j : Fin M) :
    (∑ i : Fin M, s5GenDgMat d_00 d_start d_end ks ke d_fn i j) =
      if _ : j.val = 0 then d_00 + d_end
      else (if j = ks then d_start else 0) + d_fn ⟨j.val - 1, by omega⟩ := by
  by_cases hj0 : j.val = 0
  · simp only [hj0, ↓reduceDIte]
    have h0_ne_ke : (⟨0, by omega⟩ : Fin M) ≠ ke := fun h => by
      have := congrArg Fin.val h; simp at this; omega
    have hsum1 := Finset.add_sum_erase Finset.univ
      (fun i => s5GenDgMat d_00 d_start d_end ks ke d_fn i j) (Finset.mem_univ (⟨0, by omega⟩ : Fin M))
    have hke_mem : ke ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin M) :=
      Finset.mem_erase.mpr ⟨h0_ne_ke.symm, Finset.mem_univ ke⟩
    have hsum2 := Finset.add_sum_erase (Finset.univ.erase (⟨0, by omega⟩ : Fin M))
      (fun i => s5GenDgMat d_00 d_start d_end ks ke d_fn i j) hke_mem
    have hrest : ∑ i ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin M)).erase ke,
        s5GenDgMat d_00 d_start d_end ks ke d_fn i j = 0 :=
      Finset.sum_eq_zero (fun i hi => by
        have hi1 := (Finset.mem_erase.mp hi).1
        have hi2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        have hiv : i.val ≠ 0 := fun h => hi2 (Fin.ext h)
        have hne_ij : i ≠ j := fun h => hiv (h ▸ hj0)
        simp [s5GenDgMat, hj0, hiv, hi1, hne_ij])
    have hv0 : s5GenDgMat d_00 d_start d_end ks ke d_fn ⟨0, by omega⟩ j = d_00 := by
      simp [s5GenDgMat, hj0]
    have hvke : s5GenDgMat d_00 d_start d_end ks ke d_fn ke j = d_end := by
      simp [s5GenDgMat, hj0, show ke.val ≠ 0 by omega]
    rw [← hsum1, ← hsum2, hrest, hv0, hvke, add_zero]
  · simp only [hj0, ↓reduceDIte]
    have h0_ne_j : (⟨0, by omega⟩ : Fin M) ≠ j := fun h => hj0 (congrArg Fin.val h).symm
    have hsum1 := Finset.add_sum_erase Finset.univ
      (fun i => s5GenDgMat d_00 d_start d_end ks ke d_fn i j) (Finset.mem_univ (⟨0, by omega⟩ : Fin M))
    have hj_mem : j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin M) :=
      Finset.mem_erase.mpr ⟨h0_ne_j.symm, Finset.mem_univ j⟩
    have hsum2 := Finset.add_sum_erase (Finset.univ.erase (⟨0, by omega⟩ : Fin M))
      (fun i => s5GenDgMat d_00 d_start d_end ks ke d_fn i j) hj_mem
    have hrest : ∑ i ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin M)).erase j,
        s5GenDgMat d_00 d_start d_end ks ke d_fn i j = 0 :=
      Finset.sum_eq_zero (fun i hi => by
        have hi1 := (Finset.mem_erase.mp hi).1
        have hi2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        have hiv : i.val ≠ 0 := fun h => hi2 (Fin.ext h)
        simp [s5GenDgMat, hj0, hiv, hi1])
    have hv0 : s5GenDgMat d_00 d_start d_end ks ke d_fn ⟨0, by omega⟩ j =
        if j = ks then d_start else 0 := by
      simp [s5GenDgMat, hj0]
    have hvj : s5GenDgMat d_00 d_start d_end ks ke d_fn j j = d_fn ⟨j.val - 1, by omega⟩ := by
      simp [s5GenDgMat, hj0, show 1 ≤ j.val by omega]
    rw [← hsum1, ← hsum2, hrest, hv0, hvj, add_zero]


private lemma s5GenDgMat_tot {M : ℕ} (hM2 : 2 ≤ M) (d_00 d_start d_end : ℕ) {ks ke : Fin M}
    (hks : 1 ≤ ks.val) (hke : 1 ≤ ke.val) (d_fn : Fin (M - 1) → ℕ) :
    (∑ i : Fin M, ∑ j : Fin M, s5GenDgMat d_00 d_start d_end ks ke d_fn i j) =
      d_00 + d_start + d_end + ∑ u : Fin (M - 1), d_fn u := by
  simp_rw [s5GenDgMat_row d_00 d_start d_end hks hke d_fn]
  have hM1 : M = (M - 1) + 1 := by omega
  have h1 : (∑ i : Fin M,
      if h0 : i.val = 0 then d_00 + d_start
      else (if i = ke then d_end else 0) + d_fn ⟨i.val - 1, by omega⟩) =
      (d_00 + d_start) + ∑ u : Fin (M - 1),
        ((if (⟨u.val + 1, by omega⟩ : Fin M) = ke then d_end else 0) + d_fn u) := by
    have hs := Fin.sum_univ_succ (fun i : Fin ((M - 1) + 1) =>
      if h0 : i.val = 0 then d_00 + d_start
      else (if (⟨i.val, by omega⟩ : Fin M) = ke then d_end else 0) + d_fn ⟨i.val - 1, by omega⟩)
    have hl : (∑ i : Fin M,
        if h0 : i.val = 0 then d_00 + d_start
        else (if i = ke then d_end else 0) + d_fn ⟨i.val - 1, by omega⟩) =
        ∑ i : Fin ((M - 1) + 1),
        if h0 : i.val = 0 then d_00 + d_start
        else (if (⟨i.val, by omega⟩ : Fin M) = ke then d_end else 0) + d_fn ⟨i.val - 1, by omega⟩ :=
      Fintype.sum_equiv (finCongr hM1) _ _ (fun _ => rfl)
    rw [hl, hs]
    simp only [Fin.val_zero, ↓reduceDIte, Fin.val_succ, Nat.succ_ne_zero, Nat.add_sub_cancel]
  rw [h1, Finset.sum_add_distrib]
  have hke_sum : (∑ u : Fin (M - 1),
      if (⟨u.val + 1, by omega⟩ : Fin M) = ke then d_end else 0) = d_end := by
    have hke_u : (⟨ke.val - 1, by omega⟩ : Fin (M - 1)) ∈ (Finset.univ : Finset (Fin (M - 1))) :=
      Finset.mem_univ _
    rw [Finset.sum_eq_single ⟨ke.val - 1, by omega⟩]
    · have : (⟨ke.val - 1 + 1, by omega⟩ : Fin M) = ke := Fin.ext (by simp; omega)
      simp [this]
    · intro u _ hne
      have : (⟨u.val + 1, by omega⟩ : Fin M) ≠ ke := fun h =>
        hne (Fin.ext (by have := congrArg Fin.val h; simp at this ⊢; omega))
      simp [this]
    · intro h; exact (h hke_u).elim
  rw [hke_sum]; omega


private lemma s5_hub_perm_sum {n : ℕ} (L : List ℕ) (hL : L.length = n) (σ : Fin n ≃ Fin n) :
    (∑ u : Fin n, L[(σ u).val]'(by omega)) = L.sum := by
  calc (∑ u : Fin n, L[(σ u).val]'(by omega))
      = ∑ u : Fin n, L[u.val]'(by omega) :=
          Fintype.sum_equiv σ _ (fun u => L[u.val]'(by omega)) (fun _ => rfl)
    _ = L.sum := by
          rw [← List.sum_ofFn]; congr 1
          apply List.ext_getElem (by simp [hL]); intro i hi _; simp


private lemma s5_hub_sum_0_tail {M : ℕ} (hM2 : 2 ≤ M) (v0 : ℕ) (L : List ℕ) (hL : L.length = M - 1)
    (σ : Fin (M - 1) ≃ Fin (M - 1)) :
    (∑ i : Fin M, if hi : i.val = 0 then v0 else L[(σ ⟨i.val - 1, by omega⟩).val]'(by omega)) =
      v0 + L.sum := by
  have hM1 : M = (M - 1) + 1 := by clear * - hM2; omega
  have h1 := Fintype.sum_equiv (finCongr hM1)
    (fun i : Fin M => if hi : i.val = 0 then v0 else L[(σ ⟨i.val - 1, by omega⟩).val]'(by omega))
    (fun i : Fin ((M - 1) + 1) =>
      if hi : i.val = 0 then v0 else L[(σ ⟨i.val - 1, by omega⟩).val]'(by omega))
    (fun _ => rfl)
  rw [h1, Fin.sum_univ_succ]
  simp only [Fin.val_zero, ↓reduceDIte, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    Nat.add_sub_cancel]
  rw [s5_hub_perm_sum L hL σ]


private lemma s5_hub_slice_sum {M a k : ℕ} (hM3 : 3 ≤ M) (ha1 : 1 ≤ a) (hak : a + k ≤ M)
    (eb0 ec0 : ℕ) (eb_int ec_int : List ℕ) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1)
    (σ : Fin (M - 1) ≃ Fin (M - 1)) (Q : List (Fin (M - 1))) (hQl : Q.length = k)
    (hQσ : ∀ r (hr : r < k), σ ⟨a - 1 + r, by omega⟩ = Q[r]'(by omega)) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin M => a ≤ i.val ∧ i.val < a + k),
        if hi : i.val = 0 then eb0 else eb_int[(σ ⟨i.val - 1, by omega⟩).val]'(by omega)) +
    (∑ j ∈ Finset.univ.filter (fun j : Fin M => a ≤ j.val ∧ j.val < a + k),
        if hj : j.val = 0 then ec0 else ec_int[(σ ⟨j.val - 1, by omega⟩).val]'(by omega)) =
    (Q.map (fun u => eb_int[u.val]'(by omega) + ec_int[u.val]'(by omega))).sum := by
  rw [← Finset.sum_add_distrib]
  have hcongr : (∑ i ∈ Finset.univ.filter (fun i : Fin M => a ≤ i.val ∧ i.val < a + k),
      ((if hi : i.val = 0 then eb0 else eb_int[(σ ⟨i.val - 1, by omega⟩).val]'(by omega)) +
       (if hi : i.val = 0 then ec0 else ec_int[(σ ⟨i.val - 1, by omega⟩).val]'(by omega)))) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin M => a ≤ i.val ∧ i.val < a + k),
        (fun u : Fin (M - 1) => eb_int[u.val]'(by omega) + ec_int[u.val]'(by omega))
          (σ ⟨i.val - 1, by omega⟩) :=
    Finset.sum_congr rfl (fun i hi => by
      have hia : a ≤ i.val := (Finset.mem_filter.mp hi).2.1
      have hi0 : i.val ≠ 0 := by omega
      simp [hi0])
  rw [hcongr]
  exact s5_filter_slice_sum (by clear * - hM3; omega) ha1 hak Q σ hQl hQσ
    (fun u : Fin (M - 1) => eb_int[u.val]'(by omega) + ec_int[u.val]'(by omega))


private lemma s5_originA1_hub_apply_theta_aux {d M p q t sr b₁ c₁ l₁ l₂ l₃ m0 m1 m2 : ℕ}
    (hl1 : 1 ≤ l₁) (hl2 : 1 ≤ l₂) (hl3 : 1 ≤ l₃) (hM_eq : M = l₁ + l₂ + l₃ - 2)
    (b_cur c_in : List S5Item) (b_fn c_fn : Fin M → S5Item)
    (hb_val : ∀ i, (b_fn i).valid true) (hc_val : ∀ j, (c_fn j).valid false)
    (dg : Fin M → Fin M → ℕ) (hdg_adj : ∀ i j, 0 < dg i j → s5ThetaAdj l₁ l₂ l₃ M i j)
    (eb ec : Fin M → ℕ)
    (hbw_eq : ∀ i : Fin M, (if i.val = 0 then 3 else 2) + (∑ j, dg i j) + eb i = (b_fn i).deg)
    (hbc_eq : ∀ j : Fin M, (if j.val = 0 then 3 else 2) + (∑ i, dg i j) + ec j = (c_fn j).deg)
    (wOps cOps : Fin M → List (S5Op × Fin 3))
    (hw_ops : ∀ i, (wOps i).map Prod.fst = (b_fn i).ops)
    (hc_ops : ∀ j, (cOps j).map Prod.fst = (c_fn j).ops)
    (hw_t : ∀ i, ∀ op ∈ wOps i, s5ThetaTouch l₁ l₂ i op.2)
    (hc_t : ∀ j, ∀ op ∈ cOps j, s5ThetaTouch l₁ l₂ j op.2)
    (hF0 : (l₁ + l₃ - 1) +
      (∑ i : Fin M, ((wOps i).map (fun z => if z.2 = 0 then s5OpDF z.1 else 0)).sum) +
      (∑ j : Fin M, ((cOps j).map (fun z => if z.2 = 0 then s5OpDF z.1 else 0)).sum) + m0 = t)
    (hF1 : (l₁ + l₂ - 1) +
      (∑ i : Fin M, ((wOps i).map (fun z => if z.2 = 1 then s5OpDF z.1 else 0)).sum) +
      (∑ j : Fin M, ((cOps j).map (fun z => if z.2 = 1 then s5OpDF z.1 else 0)).sum) + m1 = p)
    (hF2 : (l₂ + l₃ - 1) +
      (∑ i : Fin M, ((wOps i).map (fun z => if z.2 = 2 then s5OpDF z.1 else 0)).sum) +
      (∑ j : Fin M, ((cOps j).map (fun z => if z.2 = 2 then s5OpDF z.1 else 0)).sum) + m2 = q)
    (hE_eq : m0 + m1 + m2 = b₁ + c₁)
    (hdg_tot : (∑ i : Fin M, ∑ j : Fin M, dg i j) = sr)
    (hsum_eb : (∑ i : Fin M, eb i) = c₁)
    (hsum_ec : (∑ j : Fin M, ec j) = b₁)
    (hW1' : (∑ i ∈ Finset.univ.filter (fun i : Fin M => 1 ≤ i.val ∧ i.val < l₁), eb i) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin M => 1 ≤ j.val ∧ j.val < l₁), ec j) ≤ m0 + m1)
    (hW2' : (∑ i ∈ Finset.univ.filter (fun i : Fin M => l₁ ≤ i.val ∧ i.val < l₁ + l₂ - 1), eb i) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin M => l₁ ≤ j.val ∧ j.val < l₁ + l₂ - 1), ec j) ≤ m1 + m2)
    (hW3' : (∑ i ∈ Finset.univ.filter (fun i : Fin M => l₁ + l₂ - 1 ≤ i.val), eb i) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin M => l₁ + l₂ - 1 ≤ j.val), ec j) ≤ m2 + m0)
    (hre_b_ds : (∑ i : Fin M, (b_fn i).ds) = s5ItemsDS b_cur)
    (hre_c_ds : (∑ j : Fin M, (c_fn j).ds) = s5ItemsDS c_in)
    (hre_b_wms : (List.ofFn (fun i : Fin M => (b_fn i).deg + (b_fn i).dbw) : Multiset ℕ) = s5ItemsWMs b_cur)
    (hre_c_cms : (List.ofFn (fun j : Fin M => (c_fn j).deg + (c_fn j).dbc) : Multiset ℕ) = s5ItemsCMs c_in)
    (hre_b_bext : (∑ i : Fin M, (b_fn i).bExt) = s5ItemsBExt b_cur)
    (hre_c_bext : (∑ j : Fin M, (c_fn j).bExt) = s5ItemsBExt c_in)
    (hre_b_cext : (∑ i : Fin M, (b_fn i).cExt) = s5ItemsCExt b_cur)
    (hre_c_cext : (∑ j : Fin M, (c_fn j).cExt) = s5ItemsCExt c_in)
    (hd : d = p + q + t + sr + s5ItemsDS b_cur + s5ItemsDS c_in) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ
        Multiset.replicate (sr + s5ItemsDS b_cur + s5ItemsDS c_in) 1 ∧
      fullCycleType y = s5ItemsWMs b_cur + s5ItemsBExt b_cur + s5ItemsBExt c_in +
        Multiset.replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs c_in + s5ItemsCExt b_cur + s5ItemsCExt c_in +
        Multiset.replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hres := s5_thetaWB_finish (d := d) (l₁ := l₁) (l₂ := l₂) (l₃ := l₃) (M := M)
    (p := p) (q := q) (t := t) (m0 := m0) (m1 := m1) (m2 := m2) (c1 := c₁)
    (C0 := 0) (C1 := 0) (C2 := 0)
    hl1 hl2 hl3 hM_eq b_fn c_fn hb_val hc_val dg hdg_adj eb ec hbw_eq hbc_eq
    wOps cOps hw_ops hc_ops hw_t hc_t
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    hF0 hF1 hF2
    (by simpa using hsum_eb)
    (by simp only [Multiset.sum_zero, Nat.sub_zero, hsum_ec]; clear * - hE_eq; omega)
    (by simp only [Multiset.card_zero, add_zero]; exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
    (by simp only [Multiset.card_zero, add_zero]; exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
    (by simp only [Multiset.card_zero, add_zero]; exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
    (by simp only [Multiset.sum_zero, Nat.sub_zero]; clear * - hW1'; omega)
    (by simp only [Multiset.sum_zero, Nat.sub_zero]; clear * - hW2'; omega)
    (by simp only [Multiset.sum_zero, Nat.sub_zero]; clear * - hW3'; omega)
    (by simp only [Multiset.sum_zero, Multiset.card_zero, Nat.sub_zero]; exact hW1')
    (by simp only [Multiset.sum_zero, Multiset.card_zero, Nat.sub_zero]; exact hW2')
    (by simp only [Multiset.sum_zero, Multiset.card_zero, Nat.sub_zero]; exact hW3')
    (by rw [hdg_tot, hre_b_ds, hre_c_ds]; clear * - hd; omega)
  rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx, hdg_tot, hre_b_ds, hre_c_ds]
  · rw [hfy, hre_b_wms, hre_b_bext, hre_c_bext]
    simp only [Multiset.card_zero, Nat.sub_zero]
    have hb1_eq : m0 + m1 + m2 - c₁ = b₁ := by clear * - hE_eq; omega
    rw [hb1_eq]; abel
  · rw [hfz, hre_c_cms, hre_b_cext, hre_c_cext]
    simp only [add_zero]; abel


private lemma s5e1_s5OpsValid_iff (side : Bool) (L : List S5Op) :
    s5OpsValid side L ↔ ∀ op ∈ L, op.isW = side ∧ s5OpValid op := by
  induction L with
  | nil => simp [s5OpsValid]
  | cons op rest ih =>
    simp only [s5OpsValid, ih, List.mem_cons]
    constructor
    · rintro ⟨hs, hv, hr⟩ q (rfl | hq)
      · exact ⟨hs, hv⟩
      · exact hr q hq
    · intro h
      exact ⟨(h op (Or.inl rfl)).1, (h op (Or.inl rfl)).2, fun q hq => h q (Or.inr hq)⟩


private lemma s5e1_list_head_rel_of_pairwise {α : Type*} {r : α → α → Prop} {L : List α}
    (hpw : List.Pairwise r L) (hne : L ≠ []) {z : α} (hz : z ∈ L) :
    z = L.head hne ∨ r (L.head hne) z := by
  cases L with
  | nil => exact (hne rfl).elim
  | cons hd tl =>
    rcases List.mem_cons.mp hz with rfl | htl
    · exact Or.inl rfl
    · exact Or.inr ((List.pairwise_cons.mp hpw).1 z htl)


private lemma s5e1_list_zip_min_items_right :
    ∀ (L1 L2 : List S5Item) (hlen : L1.length = L2.length),
      (∀ i (hi : i < L1.length), (L2[i]'(by omega)).deg ≤ (L1[i]'hi).deg) →
      ((L1.zip L2).map (fun p => min (p.1.deg - 2) (p.2.deg - 2))).sum =
      (L2.map (fun it : S5Item => it.deg - 2)).sum
  | [], [], _, _ => by simp
  | a :: r1, b :: r2, hlen, hle => by
    have h0 : b.deg ≤ a.deg := hle 0 (by simp)
    have hr := s5e1_list_zip_min_items_right r1 r2 (by simp at hlen; omega)
      (fun i hi => hle (i + 1) (by simp; omega))
    simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, hr]
    rw [Nat.min_eq_right (by omega)]


private lemma s5e1_list_zip_min_items_ge_at :
    ∀ (L1 L2 : List S5Item) (j : ℕ) (hj1 : j < L1.length) (hj2 : j < L2.length),
      min ((L1[j]'hj1).deg - 2) ((L2[j]'hj2).deg - 2) ≤
      ((L1.zip L2).map (fun p => min (p.1.deg - 2) (p.2.deg - 2))).sum
  | a :: r1, b :: r2, 0, _, _ => by simp
  | a :: r1, b :: r2, j + 1, hj1, hj2 => by
    have h1 := s5e1_list_zip_min_items_ge_at r1 r2 j (by simp at hj1; omega) (by simp at hj2; omega)
    simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, List.getElem_cons_succ]; omega


private lemma s5e1_list_foldr_max_ge :
    ∀ (L : List ℕ), (∀ x ∈ L, x ≤ L.foldr max 0) ∧ (L = [] ∨ L.foldr max 0 ∈ L)
  | [] => ⟨by simp, Or.inl rfl⟩
  | a :: rest => by
    rcases s5e1_list_foldr_max_ge rest with ⟨h1, h2⟩
    refine ⟨fun x hx => ?_, Or.inr ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hxr
      · simp
      · exact le_trans (h1 x hxr) (le_max_right _ _)
    · simp only [List.foldr_cons]
      by_cases h : a ≥ rest.foldr max 0
      · rw [max_eq_left h]; simp
      · rw [max_eq_right (le_of_not_ge h)]
        rcases h2 with rfl | hm
        · simp at h
        · exact List.mem_cons_of_mem _ hm


private lemma s5e1_pk2_sub2b_bounds {M c₁ b₁ sr Y_top : ℕ}
    (b_cur c_in : List S5Item)
    (hM4 : 4 ≤ M) (_ : 1 ≤ c₁) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) c_in)
    (heq_int : ∀ j (_ : 1 ≤ j) (hjM : j < M),
      (b_cur[j]'(by omega)).deg = (c_in[j]'(by omega)).deg)
    (hx3 : 3 ≤ (c_in[M - 1]'(by omega)).deg)
    (hsr_gt : s5DcapInt b_cur c_in < sr)
    (hsum1 : (b_cur.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hsum2 : (b_cur.map S5Item.deg).sum + b₁ = (c_in.map S5Item.deg).sum + c₁)
    (hD_le : s5ItemsDF b_cur + s5ItemsDF c_in + b₁ + c₁ ≤ M - 4)
    (hsrc : sr + 3 ≤ M + c₁) (hY3 : Y_top ≤ 3 → sr + 3 ≤ M + b₁)
    (hfilt : 2 * (c_in.filter (fun it : S5Item => it.deg < Y_top)).length ≤ s5ItemsDF b_cur + s5ItemsDF c_in) :
    (c_in[M - 1]'(by omega)).deg = 3 ∧ 4 ≤ sr ∧
    7 ≤ (b_cur[0]'(by omega)).deg ∧ 7 ≤ (c_in[0]'(by omega)).deg := by
  have hall3 : ∀ j (hj : j < M), 3 ≤ (c_in[j]'(by omega)).deg := fun j hj => by
    by_cases hlast : j = M - 1
    · subst hlast; exact hx3
    · have := list_pairwise_ge_getElem hcpw (i := j) (j := M - 1) (by omega) (by omega); omega
  have hct_eq : s5DcapInt b_cur c_in = (c_in.tail.map (fun it => it.deg - 2)).sum :=
    s5e1_list_zip_min_items_right b_cur.tail c_in.tail (by simp [hblen, hclen]) (fun i hi => by
      have := heq_int (i + 1) (by omega) (by simp [hblen] at hi; omega)
      simp only [List.getElem_tail]; omega)
  have hct_ge : M - 1 ≤ (c_in.tail.map (fun it => it.deg - 2)).sum := by
    have haux : ∀ L : List S5Item, (∀ it ∈ L, 3 ≤ it.deg) →
        L.length ≤ (L.map (fun it => it.deg - 2)).sum := fun L => by
      induction L with
      | nil => intro _; simp
      | cons u us ih =>
        intro h; have := h u (by simp); have := ih (fun z hz => h z (by simp [hz]))
        simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
    have h1 := haux c_in.tail (fun it hit => by
      rcases List.mem_iff_getElem.mp hit with ⟨i, hi, rfl⟩
      simp only [List.getElem_tail]
      exact hall3 (i + 1) (by simp [hclen] at hi; omega))
    simp only [List.length_tail, hclen] at h1; exact h1
  have hY_le3 : Y_top ≤ 3 := by
    by_contra hY4
    have haux : ∀ L : List S5Item, (∀ it ∈ L, 3 ≤ it.deg) →
        2 * L.length ≤ (L.map (fun it => it.deg - 2)).sum +
          (L.filter (fun it => it.deg < Y_top)).length := fun L => by
      induction L with
      | nil => intro _; simp
      | cons u us ih =>
        intro h; have hu := h u (by simp); have hr := ih (fun z hz => h z (by simp [hz]))
        simp only [List.length_cons, List.map_cons, List.sum_cons, List.filter_cons]
        by_cases hlt : u.deg < Y_top
        · simp [hlt]; omega
        · simp [hlt]; omega
    have h1 := haux c_in.tail (fun it hit => by
      rcases List.mem_iff_getElem.mp hit with ⟨i, hi, rfl⟩
      simp only [List.getElem_tail]
      exact hall3 (i + 1) (by simp [hclen] at hi; omega))
    have hfl_le : (c_in.tail.filter (fun it => it.deg < Y_top)).length ≤
        (c_in.filter (fun it => it.deg < Y_top)).length := by
      cases c_in with
      | nil => simp
      | cons u us => simp only [List.tail_cons, List.filter_cons]; split_ifs <;> simp
    simp only [List.length_tail, hclen] at h1
    clear * - h1 hfl_le hct_eq hsr_gt hD_le hsrc hfilt hM4; omega
  have hx_eq3 : (c_in[M - 1]'(by omega)).deg = 3 := by
    by_contra hne3
    have hx4 : 4 ≤ (c_in[M - 1]'(by omega)).deg := by omega
    have haux : ∀ L : List S5Item, (∀ it ∈ L, 4 ≤ it.deg) →
        2 * L.length ≤ (L.map (fun it => it.deg - 2)).sum := fun L => by
      induction L with
      | nil => intro _; simp
      | cons u us ih =>
        intro h; have := h u (by simp); have := ih (fun z hz => h z (by simp [hz]))
        simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
    have h1 := haux c_in.tail (fun it hit => by
      rcases List.mem_iff_getElem.mp hit with ⟨i, hi, rfl⟩
      simp only [List.getElem_tail]
      by_cases hl : i + 1 = M - 1
      · simp only [hl]; exact hx4
      · have := list_pairwise_ge_getElem hcpw (i := i + 1) (j := M - 1)
          (by simp [hclen] at hi; omega) (by omega); omega)
    simp only [List.length_tail, hclen] at h1
    clear * - h1 hct_eq hsr_gt hD_le hsrc hM4; omega
  have hsr_b : sr + 3 ≤ M + b₁ := hY3 hY_le3
  have hbt_eq : (b_cur.tail.map (fun it => it.deg - 2)).sum = s5DcapInt b_cur c_in := by
    rw [hct_eq]; congr 1
    apply List.ext_getElem
    · simp [hblen, hclen]
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_tail]
      have := heq_int (i + 1) (by omega) (by simp [hblen] at hi1; omega)
      omega
  have hb_cons : b_cur = (b_cur[0]'(by omega)) :: b_cur.tail := by
    cases b_cur with | nil => simp at hblen; omega | cons _ _ => rfl
  have hc_cons : c_in = (c_in[0]'(by omega)) :: c_in.tail := by
    cases c_in with | nil => simp at hclen; omega | cons _ _ => rfl
  have hb_s2 := list_sum_sub2_items b_cur.tail (fun it hit => by
    rcases List.mem_iff_getElem.mp hit with ⟨i, hi, rfl⟩
    simp only [List.getElem_tail]
    have h1 := heq_int (i + 1) (by omega) (by simp [hblen] at hi; omega)
    have h2 := hall3 (i + 1) (by simp [hblen] at hi; omega); omega)
  have hc_s2 := list_sum_sub2_items c_in.tail (fun it hit => by
    rcases List.mem_iff_getElem.mp hit with ⟨i, hi, rfl⟩
    simp only [List.getElem_tail]
    have := hall3 (i + 1) (by simp [hclen] at hi; omega); omega)
  have hb_sum_sp : (b_cur.map S5Item.deg).sum =
      (b_cur[0]'(by omega)).deg + (b_cur.tail.map S5Item.deg).sum := by
    conv_lhs => rw [hb_cons]
    simp only [List.map_cons, List.sum_cons]
  have hc_sum_sp : (c_in.map S5Item.deg).sum =
      (c_in[0]'(by omega)).deg + (c_in.tail.map S5Item.deg).sum := by
    conv_lhs => rw [hc_cons]
    simp only [List.map_cons, List.sum_cons]
  simp only [List.length_tail, hblen, hclen] at hb_s2 hc_s2
  refine ⟨hx_eq3, ?_, ?_, ?_⟩
  · clear * - hct_eq hct_ge hsr_gt hD_le hM4; omega
  · clear * - hct_eq hct_ge hsr_gt hbt_eq hb_s2 hb_sum_sp hsum1 hsrc hM4; omega
  · clear * - hct_eq hct_ge hsr_gt hc_s2 hc_sum_sp hsum1 hsum2 hsr_b hM4; omega


private lemma s5e1_diag_path_ends_all {M : ℕ} (b_cur c_in : List S5Item) (sr : ℕ)
    (hM2 : 2 ≤ M) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) b_cur)
    (hb2 : ∀ it ∈ b_cur, 2 ≤ it.deg) (hb0 : 3 ≤ (b_cur[0]'(by omega)).deg)
    (hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) c_in)
    (hc2 : ∀ it ∈ c_in, 2 ≤ it.deg) (hc0 : 3 ≤ (c_in[0]'(by omega)).deg)
    (hall : sr ≤ s5DcapAll b_cur c_in) :
    ∃ (d_00 d_start d_end : ℕ) (j_start j_end : Fin (M - 1))
      (d_int eb_int ec_int : List ℕ) (eb0 ec0 : ℕ)
      (_ : d_int.length = M - 1) (_ : eb_int.length = M - 1) (_ : ec_int.length = M - 1),
      (d_00 = 0 ∨ (d_start = 0 ∧ d_end = 0)) ∧
      (sr ≤ s5DcapAll b_cur c_in → d_start = 0 ∧ d_end = 0) ∧
      (sr ≤ s5DcapInt b_cur c_in → d_00 = 0) ∧
      d_00 + d_start + d_end + d_int.sum = sr ∧
      3 + d_00 + d_start + eb0 = (b_cur[0]'(by omega)).deg ∧
      3 + d_00 + d_end + ec0 = (c_in[0]'(by omega)).deg ∧
      (∀ i (hi : i < M - 1),
        2 + d_int[i]'(by omega) + (if i = j_end.val then d_end else 0) + eb_int[i]'(by omega) =
          (b_cur[i + 1]'(by omega)).deg ∧
        2 + d_int[i]'(by omega) + (if i = j_start.val then d_start else 0) + ec_int[i]'(by omega) =
          (c_in[i + 1]'(by omega)).deg) ∧
      eb0 + eb_int.sum + (2 * M + 1) + sr = (b_cur.map S5Item.deg).sum ∧
      ec0 + ec_int.sum + (2 * M + 1) + sr = (c_in.map S5Item.deg).sum ∧
      (0 < d_start → 0 < d_end → j_start ≠ j_end) ∧
      (d_00 = 0 → ∀ i (hi : i < M - 1), eb_int[i]'(by omega) + ec_int[i]'(by omega) ≤ eb0 + ec0 + 2) := by
  have hb_cons : b_cur = (b_cur[0]'(by omega)) :: b_cur.tail := by
    cases b_cur with | nil => simp at hblen; omega | cons _ _ => rfl
  have hc_cons : c_in = (c_in[0]'(by omega)) :: c_in.tail := by
    cases c_in with | nil => simp at hclen; omega | cons _ _ => rfl
  have hhd_b : b_cur.headD ⟨3, []⟩ = b_cur[0]'(by omega) := by
    cases b_cur with | nil => simp at hblen; omega | cons _ _ => rfl
  have hhd_c : c_in.headD ⟨3, []⟩ = c_in[0]'(by omega) := by
    cases c_in with | nil => simp at hclen; omega | cons _ _ => rfl
  have hcaps_len : (s5DiagCaps b_cur c_in).length = M - 1 := by simp [s5DiagCaps, hblen, hclen]
  have hcaps_sum : (s5DiagCaps b_cur c_in).sum = s5DcapInt b_cur c_in := rfl
  have hcaps_get : ∀ i (hi : i < M - 1),
      (s5DiagCaps b_cur c_in)[i]'(by omega) =
        min ((b_cur[i + 1]'(by omega)).deg - 2) ((c_in[i + 1]'(by omega)).deg - 2) := by
    intro i hi; simp only [s5DiagCaps, List.getElem_map, List.getElem_zip, List.getElem_tail]
  let d_int := s5DiagPrefix (s5DiagCaps b_cur c_in) sr
  rcases s5DiagPrefix_props (s5DiagCaps b_cur c_in) sr with ⟨hdil0, hdile, hdisum0, _⟩
  have hdil : d_int.length = M - 1 := hdil0.trans hcaps_len
  have hdisum : d_int.sum = min sr (s5DcapInt b_cur c_in) := hdisum0.trans (by rw [hcaps_sum])
  let d_00 := sr - d_int.sum
  let eb0 := (b_cur[0]'(by omega)).deg - 3 - d_00
  let ec0 := (c_in[0]'(by omega)).deg - 3 - d_00
  let eb_int := List.ofFn (fun i : Fin (M - 1) =>
    (b_cur[i.val + 1]'(by omega)).deg - 2 - d_int[i.val]'(by omega))
  let ec_int := List.ofFn (fun i : Fin (M - 1) =>
    (c_in[i.val + 1]'(by omega)).deg - 2 - d_int[i.val]'(by omega))
  have hd00_le : d_00 ≤ min ((b_cur[0]'(by omega)).deg - 3) ((c_in[0]'(by omega)).deg - 3) := by
    simp only [s5DcapAll, hhd_b, hhd_c] at hall
    dsimp only [d_00]; rw [hdisum]; clear * - hall; omega
  have hpt : ∀ i (hi : i < M - 1),
      2 + d_int[i]'(by omega) + (if i = 0 then 0 else 0) + eb_int[i]'(by simp [eb_int]; omega) =
        (b_cur[i + 1]'(by omega)).deg ∧
      2 + d_int[i]'(by omega) + (if i = 0 then 0 else 0) + ec_int[i]'(by simp [ec_int]; omega) =
        (c_in[i + 1]'(by omega)).deg := by
    intro i hi
    have hbi2 : 2 ≤ (b_cur[i + 1]'(by omega)).deg := hb2 _ (List.getElem_mem _)
    have hci2 : 2 ≤ (c_in[i + 1]'(by omega)).deg := hc2 _ (List.getElem_mem _)
    have hdle : d_int[i]'(by omega) ≤ (s5DiagCaps b_cur c_in)[i]'(by omega) := hdile i (by omega)
    rw [hcaps_get i hi] at hdle
    simp only [eb_int, ec_int, List.getElem_ofFn, ite_self, add_zero]
    constructor <;> (clear * - hbi2 hci2 hdle; omega)
  have hbsum : eb0 + eb_int.sum + (2 * M + 1) + sr = (b_cur.map S5Item.deg).sum := by
    have ht := s5_sum_tail_deg_eq (M - 1) b_cur.tail d_int eb_int 0 0
      (by simp [hblen]) hdil (by simp [eb_int]) (by omega)
      (fun i hi => by simpa [List.getElem_tail] using (hpt i hi).1)
    have hsp : (b_cur.map S5Item.deg).sum =
        (b_cur[0]'(by omega)).deg + (b_cur.tail.map S5Item.deg).sum := by
      conv_lhs => rw [hb_cons]
      simp only [List.map_cons, List.sum_cons]
    have hds_le : d_int.sum ≤ sr := by rw [hdisum]; exact Nat.min_le_left _ _
    dsimp only [eb0, d_00] at *; clear * - ht hsp hds_le hb0 hd00_le hM2; omega
  have hcsum : ec0 + ec_int.sum + (2 * M + 1) + sr = (c_in.map S5Item.deg).sum := by
    have ht := s5_sum_tail_deg_eq (M - 1) c_in.tail d_int ec_int 0 0
      (by simp [hclen]) hdil (by simp [ec_int]) (by omega)
      (fun i hi => by simpa [List.getElem_tail] using (hpt i hi).2)
    have hsp : (c_in.map S5Item.deg).sum =
        (c_in[0]'(by omega)).deg + (c_in.tail.map S5Item.deg).sum := by
      conv_lhs => rw [hc_cons]
      simp only [List.map_cons, List.sum_cons]
    have hds_le : d_int.sum ≤ sr := by rw [hdisum]; exact Nat.min_le_left _ _
    dsimp only [ec0, d_00] at *; clear * - ht hsp hds_le hc0 hd00_le hM2; omega
  refine ⟨d_00, 0, 0, ⟨0, by omega⟩, ⟨0, by omega⟩, d_int, eb_int, ec_int, eb0, ec0,
    hdil, by simp [eb_int], by simp [ec_int], Or.inr ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩,
    fun hint => by dsimp only [d_00]; rw [hdisum, Nat.min_eq_left hint]; omega,
    by dsimp only [d_00]; rw [hdisum]; omega,
    by dsimp only [eb0]; clear * - hb0 hd00_le; omega,
    by dsimp only [ec0]; clear * - hc0 hd00_le; omega,
    fun i hi => hpt i hi, hbsum, hcsum, fun h _ => by omega, ?_⟩
  intro hd00_0 i hi
  simp only [eb_int, ec_int, List.getElem_ofFn]
  have hbi_le : (b_cur[i + 1]'(by omega)).deg ≤ (b_cur[0]'(by omega)).deg :=
    list_pairwise_ge_getElem hbpw (by omega) (by omega)
  have hci_le : (c_in[i + 1]'(by omega)).deg ≤ (c_in[0]'(by omega)).deg :=
    list_pairwise_ge_getElem hcpw (by omega) (by omega)
  dsimp only [eb0, ec0]; rw [hd00_0]; clear * - hbi_le hci_le hb0 hc0; omega


private lemma s5e1_diag_path_ends_over_dom {M ks ke d_start d_end : ℕ}
    (b_cur c_in : List S5Item) (hM2 : 2 ≤ M) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) b_cur)
    (hb2 : ∀ it ∈ b_cur, 2 ≤ it.deg) (hb0 : 3 ≤ (b_cur[0]'(by omega)).deg)
    (hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) c_in)
    (hc2 : ∀ it ∈ c_in, 2 ≤ it.deg) (hc0 : 3 ≤ (c_in[0]'(by omega)).deg)
    (hks : ks < M - 1) (hke : ke < M - 1)
    (hds_le : d_start ≤ (b_cur[0]'(by omega)).deg - 3 ∧
      d_start ≤ (c_in[ks + 1]'(by omega)).deg - (b_cur[ks + 1]'(by omega)).deg)
    (hde_le : d_end ≤ (c_in[0]'(by omega)).deg - 3 ∧
      d_end ≤ (b_cur[ke + 1]'(by omega)).deg - (c_in[ke + 1]'(by omega)).deg)
    (i : ℕ) (hi : i < M - 1) :
    ((b_cur[i + 1]'(by omega)).deg - 2 -
      min ((b_cur[i + 1]'(by omega)).deg - 2) ((c_in[i + 1]'(by omega)).deg - 2) -
      if i = ke then d_end else 0) +
    ((c_in[i + 1]'(by omega)).deg - 2 -
      min ((b_cur[i + 1]'(by omega)).deg - 2) ((c_in[i + 1]'(by omega)).deg - 2) -
      if i = ks then d_start else 0) ≤
    ((b_cur[0]'(by omega)).deg - 3 - d_start) + ((c_in[0]'(by omega)).deg - 3 - d_end) + 2 := by
  have hbi2 : 2 ≤ (b_cur[i + 1]'(by omega)).deg := hb2 _ (List.getElem_mem _)
  have hci2 : 2 ≤ (c_in[i + 1]'(by omega)).deg := hc2 _ (List.getElem_mem _)
  have hbi_le : (b_cur[i + 1]'(by omega)).deg ≤ (b_cur[0]'(by omega)).deg :=
    list_pairwise_ge_getElem hbpw (by omega) (by omega)
  have hci_le : (c_in[i + 1]'(by omega)).deg ≤ (c_in[0]'(by omega)).deg :=
    list_pairwise_ge_getElem hcpw (by omega) (by omega)
  have hbks2 : 2 ≤ (b_cur[ks + 1]'(by omega)).deg := hb2 _ (List.getElem_mem _)
  have hcke2 : 2 ≤ (c_in[ke + 1]'(by omega)).deg := hc2 _ (List.getElem_mem _)
  have hbke_le : (b_cur[ke + 1]'(by omega)).deg ≤ (b_cur[0]'(by omega)).deg :=
    list_pairwise_ge_getElem hbpw (by omega) (by omega)
  have hcks_le : (c_in[ks + 1]'(by omega)).deg ≤ (c_in[0]'(by omega)).deg :=
    list_pairwise_ge_getElem hcpw (by omega) (by omega)
  by_cases hbc : (c_in[i + 1]'(by omega)).deg ≤ (b_cur[i + 1]'(by omega)).deg
  · by_cases hds0 : d_start = 0
    · rw [hds0]; clear * - hbi_le hci2 hbc hb0 hc0 hde_le; omega
    · by_cases hik : i < ks
      · have hcks_le_ci : (c_in[ks + 1]'(by omega)).deg ≤ (c_in[i + 1]'(by omega)).deg :=
          list_pairwise_ge_getElem hcpw (by omega) (by omega)
        clear * - hbi_le hcks_le_ci hbks2 hbi2 hci2 hbc hb0 hc0 hds_le hde_le hds0; omega
      · have hbi_le_ks : (b_cur[i + 1]'(by omega)).deg ≤ (b_cur[ks + 1]'(by omega)).deg := by
          by_cases heq : ks = i
          · subst heq; exact le_rfl
          · exact list_pairwise_ge_getElem hbpw (by omega) (by omega)
        by_cases hde0 : d_end = 0
        · rw [hde0]; clear * - hbi_le_ks hcks_le hbi2 hci2 hbc hb0 hc0 hds_le hds0; omega
        · clear * - hbi_le_ks hcks_le hbke_le hcke2 hbi2 hci2 hbc hb0 hc0 hds_le hde_le hds0 hde0; omega
  · by_cases hde0 : d_end = 0
    · rw [hde0]; clear * - hci_le hbi2 hbc hb0 hc0 hds_le; omega
    · by_cases hki : ke < i
      · have hci_le_cke : (c_in[i + 1]'(by omega)).deg ≤ (c_in[ke + 1]'(by omega)).deg :=
          list_pairwise_ge_getElem hcpw (by omega) (by omega)
        by_cases hds0 : d_start = 0
        · rw [hds0]; clear * - hbke_le hci_le_cke hbi2 hci2 hbc hb0 hc0 hde_le hde0; omega
        · clear * - hbke_le hcks_le hci_le_cke hbks2 hbi2 hci2 hbc hb0 hc0 hds_le hde_le hds0 hde0; omega
      · have hbke_le_i : (b_cur[ke + 1]'(by omega)).deg ≤ (b_cur[i + 1]'(by omega)).deg := by
          by_cases heq : i = ke
          · subst heq; exact le_rfl
          · exact list_pairwise_ge_getElem hbpw (by omega) (by omega)
        clear * - hci_le hbke_le_i hcke2 hbi2 hci2 hbc hb0 hc0 hds_le hde_le hde0; omega


private def s5LexItems (a b : S5Item) : Prop :=
  a.deg > b.deg ∨ (a.deg = b.deg ∧ a.dF ≥ b.dF)


private lemma s5InsertItem_pairwise_lex (x : S5Item) (L : List S5Item)
    (hpw : List.Pairwise s5LexItems L) :
    List.Pairwise s5LexItems (s5InsertItem x L) := by
  induction L with
  | nil => simp [s5InsertItem]
  | cons hd tl ih =>
    have hhd := (List.pairwise_cons.mp hpw).1
    have htl := (List.pairwise_cons.mp hpw).2
    have hpw' := ih htl
    simp only [s5InsertItem]
    split_ifs with h
    · refine List.pairwise_cons.mpr ⟨?_, hpw⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hzt
      · exact h
      · have h1 := hhd z hzt
        dsimp only [s5LexItems] at h h1 ⊢
        omega
    · refine List.pairwise_cons.mpr ⟨?_, hpw'⟩
      intro z hz
      have hm : z ∈ (s5InsertItem x tl : Multiset S5Item) := Multiset.mem_coe.mpr hz
      have hpw_deg : List.Pairwise (fun a b => a.deg ≥ b.deg) tl :=
        htl.imp (fun {a b} hab => by dsimp only [s5LexItems] at hab; omega)
      rw [(s5InsertItem_props x tl hpw_deg).2.1] at hm
      rcases Multiset.mem_cons.mp hm with rfl | hzt
      · dsimp only [s5LexItems] at h ⊢; omega
      · exact hhd z (Multiset.mem_coe.mp hzt)


private lemma s5SortItems_pairwise_lex (L : List S5Item) :
    List.Pairwise s5LexItems (s5SortItems L) := by
  induction L with
  | nil => simp [s5SortItems]
  | cons x rest ih => exact s5InsertItem_pairwise_lex x (s5SortItems rest) ih


private lemma list_count_pos_le_min :
    ∀ (U V : List ℕ), U.length = V.length →
      ((U.zip V).map (fun p => if 0 < p.1 ∧ 0 < p.2 then 1 else 0)).sum ≤
        min (U.countP (fun x => decide (0 < x))) (V.countP (fun x => decide (0 < x))) := by
  intro U
  induction U with
  | nil => intro V hlen; cases V with | nil => simp | cons _ _ => simp at hlen
  | cons a U ih =>
    intro V hlen
    cases V with
    | nil => simp at hlen
    | cons b V =>
      have ih' := ih V (by simpa using hlen)
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, List.countP_cons]
      by_cases ha : 0 < a <;> by_cases hb : 0 < b <;> simp [ha, hb] <;> omega


private lemma list_count_pos_eq_min_desc :
    ∀ (U V : List ℕ), U.length = V.length →
      List.Pairwise (· ≥ ·) U → List.Pairwise (· ≥ ·) V →
      ((U.zip V).map (fun p => if 0 < p.1 ∧ 0 < p.2 then 1 else 0)).sum =
        min (U.countP (fun x => decide (0 < x))) (V.countP (fun x => decide (0 < x))) := by
  intro U
  induction U with
  | nil => intro V hlen _ _; cases V with | nil => simp | cons _ _ => simp at hlen
  | cons a U ih =>
    intro V hlen hUp hVp
    cases V with
    | nil => simp at hlen
    | cons b V =>
      have ih' := ih V (by simpa using hlen) (List.pairwise_cons.mp hUp).2 (List.pairwise_cons.mp hVp).2
      have hUz : a = 0 → U.countP (fun x => decide (0 < x)) = 0 := fun ha0 => by
        rw [List.countP_eq_zero]; intro z hz
        have hle := (List.pairwise_cons.mp hUp).1 z hz
        simp; omega
      have hVz : b = 0 → V.countP (fun x => decide (0 < x)) = 0 := fun hb0 => by
        rw [List.countP_eq_zero]; intro z hz
        have hle := (List.pairwise_cons.mp hVp).1 z hz
        simp; omega
      have hzip_z : (a = 0 ∨ b = 0) →
          ((U.zip V).map (fun p => if 0 < p.1 ∧ 0 < p.2 then 1 else 0)).sum = 0 := by
        intro h0
        have hle := list_count_pos_le_min U V (by simpa using hlen)
        rcases h0 with ha0 | hb0
        · rw [hUz ha0] at hle; omega
        · rw [hVz hb0] at hle; omega
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, List.countP_cons]
      by_cases ha : 0 < a <;> by_cases hb : 0 < b
      · simp [ha, hb, ih']; omega
      · have hb0 : b = 0 := by omega
        simp [ha, hb, hVz hb0, hzip_z (Or.inr hb0)]
      · have ha0 : a = 0 := by omega
        simp [ha, hb, hUz ha0, hzip_z (Or.inl ha0)]
      · have ha0 : a = 0 := by omega
        have hb0 : b = 0 := by omega
        simp [ha, hb, hUz ha0, hVz hb0, hzip_z (Or.inl ha0)]


private lemma list_zip_min_sub1 :
    ∀ (U V : List ℕ), U.length = V.length →
      ((U.zip V).map (fun p => min p.1 p.2)).sum =
        ((U.zip V).map (fun p => if 0 < p.1 ∧ 0 < p.2 then 1 else 0)).sum +
        (((U.map (· - 1)).zip (V.map (· - 1))).map (fun p => min p.1 p.2)).sum := by
  intro U
  induction U with
  | nil => intro V hlen; cases V with | nil => simp | cons _ _ => simp at hlen
  | cons a U ih =>
    intro V hlen
    cases V with
    | nil => simp at hlen
    | cons b V =>
      have ih' := ih V (by simpa using hlen)
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
      split_ifs <;> omega


private lemma list_sum_map_sub1_lt :
    ∀ (U : List ℕ), 0 < U.sum → (U.map (· - 1)).sum < U.sum := by
  intro U
  induction U with
  | nil => intro h; simp at h
  | cons a U ih =>
    intro h
    simp only [List.map_cons, List.sum_cons] at h ⊢
    by_cases ha : 0 < a
    · have hle : (U.map (· - 1)).sum ≤ U.sum := by
        clear * - ; induction U with | nil => simp | cons x r ihr => simp; omega
      omega
    · have hpos : 0 < U.sum := by omega
      have := ih hpos
      omega


private lemma list_zip_min_sort_le :
    ∀ (S : ℕ) (U V U' V' : List ℕ), U.sum ≤ S →
      U.Perm U' → V.Perm V' → U.length = V.length →
      List.Pairwise (· ≥ ·) U' → List.Pairwise (· ≥ ·) V' →
      ((U.zip V).map (fun p => min p.1 p.2)).sum ≤
        ((U'.zip V').map (fun p => min p.1 p.2)).sum := by
  intro S
  induction S with
  | zero =>
    intro U V U' V' hS _ _ _ _ _
    have hUz : ∀ x ∈ U, x = 0 := fun x hx => by
      have := List.le_sum_of_mem hx; omega
    have h0 : ((U.zip V).map (fun p => min p.1 p.2)).sum = 0 := by
      apply List.sum_eq_zero; intro z hz
      rcases List.mem_map.mp hz with ⟨⟨a, b⟩, hab, rfl⟩
      have ha : a = 0 := hUz a (List.of_mem_zip hab).1
      simp [ha]
    omega
  | succ S ih =>
    intro U V U' V' hS hUp hVp hlen hU'p hV'p
    by_cases hU0 : U.sum = 0
    · have hUz : ∀ x ∈ U, x = 0 := fun x hx => by
        have := List.le_sum_of_mem hx; omega
      have h0 : ((U.zip V).map (fun p => min p.1 p.2)).sum = 0 := by
        apply List.sum_eq_zero; intro z hz
        rcases List.mem_map.mp hz with ⟨⟨a, b⟩, hab, rfl⟩
        have ha : a = 0 := hUz a (List.of_mem_zip hab).1
        simp [ha]
      omega
    · have hlen' : U'.length = V'.length := by rw [← hUp.length_eq, ← hVp.length_eq, hlen]
      rw [list_zip_min_sub1 U V hlen, list_zip_min_sub1 U' V' hlen']
      have h1 := list_count_pos_le_min U V hlen
      have h2 := list_count_pos_eq_min_desc U' V' hlen' hU'p hV'p
      have hcU : U.countP (fun x => decide (0 < x)) = U'.countP (fun x => decide (0 < x)) :=
        hUp.countP_eq _
      have hcV : V.countP (fun x => decide (0 < x)) = V'.countP (fun x => decide (0 < x)) :=
        hVp.countP_eq _
      have hsub_lt := list_sum_map_sub1_lt U (by omega)
      have h3 := ih (U.map (· - 1)) (V.map (· - 1)) (U'.map (· - 1)) (V'.map (· - 1))
        (by omega) (hUp.map _) (hVp.map _) (by simp [hlen])
        (List.pairwise_map.mpr (hU'p.imp (fun {a b} h => by omega)))
        (List.pairwise_map.mpr (hV'p.imp (fun {a b} h => by omega)))
      omega


private lemma s5DcapAll_add_one_eq {M : ℕ} (b c : List S5Item) (hM1 : 1 ≤ M)
    (hb : b.length = M) (hc : c.length = M)
    (hb0 : 3 ≤ (b[0]'(by omega)).deg) (hc0 : 3 ≤ ((c)[0]'(by omega)).deg) :
    s5DcapAll b c + 1 =
      (((b.map (fun it : S5Item => it.deg - 2)).zip (c.map (fun it : S5Item => it.deg - 2))).map
        (fun p => min p.1 p.2)).sum := by
  cases b with
  | nil => simp at hb; omega
  | cons b0 btl =>
    cases c with
    | nil => simp at hc; omega
    | cons c0 ctl =>
      simp only [s5DcapAll, s5DcapInt, List.headD_cons, List.tail_cons,
        List.map_cons, List.zip_cons_cons, List.sum_cons]
      have hzip : ((btl.map (fun it => it.deg - 2)).zip (ctl.map (fun it => it.deg - 2))).map
            (fun p => min p.1 p.2) =
          (btl.zip ctl).map (fun p => min (p.1.deg - 2) (p.2.deg - 2)) := by
        clear * -
        induction btl generalizing ctl with
        | nil => simp
        | cons x xs ih =>
          cases ctl with
          | nil => simp
          | cons y ys => simp [ih ys]
      rw [hzip]
      simp only [List.getElem_cons_zero] at hb0 hc0
      omega


private lemma s5DcapAll_sort_ge {M : ℕ} (b c : List S5Item) (hM1 : 1 ≤ M)
    (hb : b.length = M) (hc : c.length = M)
    (hb0_s : 3 ≤ ((s5SortItems b)[0]'(by rw [(s5SortItems_props b).1]; omega)).deg)
    (hc0_s : 3 ≤ ((s5SortItems c)[0]'(by rw [(s5SortItems_props c).1]; omega)).deg) :
    (((b.map (fun it : S5Item => it.deg - 2)).zip (c.map (fun it : S5Item => it.deg - 2))).map
      (fun p => min p.1 p.2)).sum ≤ s5DcapAll (s5SortItems b) (s5SortItems c) + 1 := by
  have hbp := s5SortItems_props b
  have hcp := s5SortItems_props c
  rw [s5DcapAll_add_one_eq (s5SortItems b) (s5SortItems c) hM1 (by omega) (by omega) hb0_s hc0_s]
  have hUp : (b.map (fun it => it.deg - 2)).Perm ((s5SortItems b).map (fun it => it.deg - 2)) :=
    (Multiset.coe_eq_coe.mp hbp.2.1.symm).map _
  have hVp : (c.map (fun it => it.deg - 2)).Perm ((s5SortItems c).map (fun it => it.deg - 2)) :=
    (Multiset.coe_eq_coe.mp hcp.2.1.symm).map _
  exact list_zip_min_sort_le _ _ _ _ _ le_rfl hUp hVp (by simp [hb, hc])
    (List.pairwise_map.mpr (hbp.2.2.imp (fun {x y} h => by omega)))
    (List.pairwise_map.mpr (hcp.2.2.imp (fun {x y} h => by omega)))


private lemma s5e1_map_deg_sum_cons (L : List S5Item) (hpos : 0 < L.length) :
    (L.map S5Item.deg).sum = (L[0]'hpos).deg + (L.tail.map S5Item.deg).sum := by
  cases L with
  | nil => simp at hpos
  | cons a r => simp


private lemma s5e1_diag_M3_Azero (b0 b1 b2 c0 c1 c2 : S5Item) {sr b₁ c₁ d1 d2 rB1 rB2 rem : ℕ}
    (hb0_3 : 3 ≤ b0.deg) (hc0_3 : 3 ≤ c0.deg) (_hb1_2 : 2 ≤ b1.deg) (_hb2_2 : 2 ≤ b2.deg)
    (_hc1_2 : 2 ≤ c1.deg) (hc2_2 : 2 ≤ c2.deg)
    (hcpw : (c0.deg ≥ c1.deg ∧ c0.deg ≥ c2.deg) ∧ c1.deg ≥ c2.deg)
    (hsum1 : b0.deg + (b1.deg + b2.deg) = 7 + sr + c₁)
    (hsum2 : b0.deg + (b1.deg + b2.deg) + b₁ = c0.deg + (c1.deg + c2.deg) + c₁)
    (hsrb : sr ≤ b₁) (hsrc : sr ≤ c₁)
    (hb1_eq : b1.deg = 2 + d1) (hc1_eq : c1.deg = 2 + d1 + rB1)
    (hb2_eq : b2.deg = 2 + d2) (hc2_eq : c2.deg = 2 + d2 + rB2)
    (hrem : rem = sr - d1 - d2) (hd12_le : d1 + d2 ≤ sr)
    (hend : d1 + d2 + (min (b0.deg - 3) (max rB1 rB2) + min (c0.deg - 3) 0) < sr) :
    ∃ (d_00 d_start d_end : ℕ) (j_start j_end : Fin 2)
      (d_int eb_int ec_int : List ℕ) (eb0 ec0 : ℕ)
      (_ : d_int.length = 2) (_ : eb_int.length = 2) (_ : ec_int.length = 2),
      d_00 + d_start + d_end + d_int.sum = sr ∧
      3 + d_00 + d_start + eb0 = ([b0, b1, b2][0]'(by simp)).deg ∧
      3 + d_00 + d_end + ec0 = ([c0, c1, c2][0]'(by simp)).deg ∧
      (∀ i (hi : i < 2),
        2 + d_int[i]'(by omega) + (if i = j_end.val then d_end else 0) + eb_int[i]'(by omega) =
          ([b0, b1, b2][i + 1]'(by simp; omega)).deg ∧
        2 + d_int[i]'(by omega) + (if i = j_start.val then d_start else 0) + ec_int[i]'(by omega) =
          ([c0, c1, c2][i + 1]'(by simp; omega)).deg) ∧
      eb0 + eb_int.sum + 7 + sr = ([b0, b1, b2].map S5Item.deg).sum ∧
      ec0 + ec_int.sum + 7 + sr = ([c0, c1, c2].map S5Item.deg).sum ∧
      (0 < d_start → 0 < d_end → j_start ≠ j_end) ∧
      (0 < d_00 + d_start + d_end → ∀ i (hi : i < 2), eb_int[i]'(by omega) = 0 ∨ ec_int[i]'(by omega) = 0) ∧
      (0 < d_00 → ∀ i (hi : i < 2), eb_int[i]'(by omega) + ec_int[i]'(by omega) ≤ eb0 + ec0) ∧
      (∀ i (hi : i < 2), eb_int[i]'(by omega) + ec_int[i]'(by omega) ≤ eb0 + ec0 + 2) := by
  have hb0_eq : b0.deg - 3 = rem + c₁ := by clear * - hb1_eq hb2_eq hrem hd12_le hsum1 hb0_3; omega
  have hc0_eq : c0.deg - 3 + rB1 + rB2 = rem + b₁ := by
    clear * - hc1_eq hc2_eq hrem hd12_le hsum1 hsum2 hc0_3; omega
  have hmax_lt : max rB1 rB2 < rem := by clear * - hend hb0_eq hrem hd12_le; omega
  have hmin_le_b1 : min rB1 rB2 ≤ b₁ := by
    have hc2_le : c2.deg - 2 ≤ b₁ := by clear * - hsum1 hsum2 hsrb hcpw hc0_3 hc2_2; omega
    clear * - hc2_eq hc2_le; omega
  have hrem_le_sr : rem ≤ sr := by clear * - hrem; omega
  by_cases hge : rB1 ≥ rB2
  · obtain ⟨d00, hd00⟩ : ∃ x, x = rem - rB1 := ⟨_, rfl⟩
    obtain ⟨eb0, heb0⟩ : ∃ x, x = b0.deg - 3 - d00 - rB1 := ⟨_, rfl⟩
    obtain ⟨ec0, hec0⟩ : ∃ x, x = c0.deg - 3 - d00 := ⟨_, rfl⟩
    have hcore : d00 + rB1 = rem ∧ 3 + d00 + rB1 + eb0 = b0.deg ∧ 3 + d00 + ec0 = c0.deg ∧
        rB2 ≤ eb0 + ec0 := by
      clear * - hge hmax_lt hmin_le_b1 hrem_le_sr hsrc hd00 heb0 hec0 hb0_eq hc0_eq hb0_3 hc0_3; omega
    refine ⟨d00, rB1, 0, ⟨0, by decide⟩, ⟨0, by decide⟩, [d1, d2], [0, 0], [0, rB2], eb0, ec0,
      rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.sum_cons, List.sum_nil, add_zero]; clear * - hcore hrem hd12_le; omega
    · simp only [List.getElem_cons_zero]; exact hcore.2.1
    · simp only [List.getElem_cons_zero, add_zero]; exact hcore.2.2.1
    · intro i hi; interval_cases i <;>
        (simp only [List.getElem_cons_zero, List.getElem_cons_succ, ↓reduceIte, one_ne_zero, add_zero];
         clear * - hb1_eq hc1_eq hb2_eq hc2_eq; omega)
    · simp only [List.sum_cons, List.sum_nil, add_zero, List.map_cons, List.map_nil]
      clear * - hcore hb1_eq hb2_eq hrem hd12_le; omega
    · simp only [List.sum_cons, List.sum_nil, add_zero, List.map_cons, List.map_nil]
      clear * - hcore hc1_eq hc2_eq hrem hd12_le; omega
    · intro _ h; omega
    · intro _ i hi; interval_cases i <;> exact Or.inl rfl
    · intro _ i hi; interval_cases i <;>
        (simp only [List.getElem_cons_zero, List.getElem_cons_succ, zero_add]; clear * - hcore; omega)
    · intro i hi; interval_cases i <;>
        (simp only [List.getElem_cons_zero, List.getElem_cons_succ, zero_add]; clear * - hcore; omega)
  · obtain ⟨d00, hd00⟩ : ∃ x, x = rem - rB2 := ⟨_, rfl⟩
    obtain ⟨eb0, heb0⟩ : ∃ x, x = b0.deg - 3 - d00 - rB2 := ⟨_, rfl⟩
    obtain ⟨ec0, hec0⟩ : ∃ x, x = c0.deg - 3 - d00 := ⟨_, rfl⟩
    have hcore : d00 + rB2 = rem ∧ 3 + d00 + rB2 + eb0 = b0.deg ∧ 3 + d00 + ec0 = c0.deg ∧
        rB1 ≤ eb0 + ec0 := by
      clear * - hge hmax_lt hmin_le_b1 hrem_le_sr hsrc hd00 heb0 hec0 hb0_eq hc0_eq hb0_3 hc0_3; omega
    refine ⟨d00, rB2, 0, ⟨1, by decide⟩, ⟨0, by decide⟩, [d1, d2], [0, 0], [rB1, 0], eb0, ec0,
      rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.sum_cons, List.sum_nil, add_zero]; clear * - hcore hrem hd12_le; omega
    · simp only [List.getElem_cons_zero]; exact hcore.2.1
    · simp only [List.getElem_cons_zero, add_zero]; exact hcore.2.2.1
    · intro i hi; interval_cases i <;>
        (simp only [List.getElem_cons_zero, List.getElem_cons_succ, ↓reduceIte, zero_ne_one, one_ne_zero, add_zero];
         clear * - hb1_eq hc1_eq hb2_eq hc2_eq; omega)
    · simp only [List.sum_cons, List.sum_nil, add_zero, List.map_cons, List.map_nil]
      clear * - hcore hb1_eq hb2_eq hrem hd12_le; omega
    · simp only [List.sum_cons, List.sum_nil, add_zero, List.map_cons, List.map_nil]
      clear * - hcore hc1_eq hc2_eq hrem hd12_le; omega
    · intro _ h; omega
    · intro _ i hi; interval_cases i <;> exact Or.inl rfl
    · intro _ i hi; interval_cases i <;>
        (simp only [List.getElem_cons_zero, List.getElem_cons_succ, zero_add]; clear * - hcore; omega)
    · intro i hi; interval_cases i <;>
        (simp only [List.getElem_cons_zero, List.getElem_cons_succ, zero_add]; clear * - hcore; omega)


private lemma s5_diag_M3_over (b_cur c_in : List S5Item) {sr b₁ c₁ : ℕ}
    (hblen : b_cur.length = 3) (hclen : c_in.length = 3)
    (hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) b_cur)
    (hb2 : ∀ it ∈ b_cur, 2 ≤ it.deg) (hb0 : 3 ≤ (b_cur[0]'(by omega)).deg)
    (hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) c_in)
    (hc2 : ∀ it ∈ c_in, 2 ≤ it.deg) (hc0 : 3 ≤ (c_in[0]'(by omega)).deg)
    (hsum1 : (b_cur.map S5Item.deg).sum = 7 + sr + c₁)
    (hsum2 : (b_cur.map S5Item.deg).sum + b₁ = (c_in.map S5Item.deg).sum + c₁)
    (hsrb : sr ≤ b₁) (hsrc : sr ≤ c₁)
    (hall : s5DcapAll b_cur c_in < sr)
    (hend : s5DcapInt b_cur c_in + s5EndCap b_cur c_in < sr) :
    ∃ (d_00 d_start d_end : ℕ) (j_start j_end : Fin 2)
      (d_int eb_int ec_int : List ℕ) (eb0 ec0 : ℕ)
      (_ : d_int.length = 2) (_ : eb_int.length = 2) (_ : ec_int.length = 2),
      d_00 + d_start + d_end + d_int.sum = sr ∧
      3 + d_00 + d_start + eb0 = (b_cur[0]'(by omega)).deg ∧
      3 + d_00 + d_end + ec0 = (c_in[0]'(by omega)).deg ∧
      (∀ i (hi : i < 2),
        2 + d_int[i]'(by omega) + (if i = j_end.val then d_end else 0) + eb_int[i]'(by omega) =
          (b_cur[i + 1]'(by omega)).deg ∧
        2 + d_int[i]'(by omega) + (if i = j_start.val then d_start else 0) + ec_int[i]'(by omega) =
          (c_in[i + 1]'(by omega)).deg) ∧
      eb0 + eb_int.sum + 7 + sr = (b_cur.map S5Item.deg).sum ∧
      ec0 + ec_int.sum + 7 + sr = (c_in.map S5Item.deg).sum ∧
      (0 < d_start → 0 < d_end → j_start ≠ j_end) ∧
      (0 < d_00 + d_start + d_end → ∀ i (hi : i < 2), eb_int[i]'(by omega) = 0 ∨ ec_int[i]'(by omega) = 0) ∧
      (0 < d_00 → ∀ i (hi : i < 2), eb_int[i]'(by omega) + ec_int[i]'(by omega) ≤ eb0 + ec0) ∧
      (∀ i (hi : i < 2), eb_int[i]'(by omega) + ec_int[i]'(by omega) ≤ eb0 + ec0 + 2) := by
  rcases List.length_eq_three.mp hblen with ⟨b0, b1, b2, rfl⟩
  rcases List.length_eq_three.mp hclen with ⟨c0, c1, c2, rfl⟩
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at hbpw hcpw
  have hb0_3 : 3 ≤ b0.deg := hb0
  have hc0_3 : 3 ≤ c0.deg := hc0
  have hb1_2 : 2 ≤ b1.deg := hb2 b1 (by simp)
  have hb2_2 : 2 ≤ b2.deg := hb2 b2 (by simp)
  have hc1_2 : 2 ≤ c1.deg := hc2 c1 (by simp)
  have hc2_2 : 2 ≤ c2.deg := hc2 c2 (by simp)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum1 hsum2
  simp only [s5DcapAll, s5DcapInt, s5EndCap, List.headD_cons, List.tail_cons,
    List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, List.foldr_cons, List.foldr_nil, add_zero] at hall hend
  obtain ⟨d1, hd1⟩ : ∃ x, x = min (b1.deg - 2) (c1.deg - 2) := ⟨_, rfl⟩
  obtain ⟨d2, hd2⟩ : ∃ x, x = min (b2.deg - 2) (c2.deg - 2) := ⟨_, rfl⟩
  obtain ⟨rA1, hrA1⟩ : ∃ x, x = b1.deg - 2 - d1 := ⟨_, rfl⟩
  obtain ⟨rB1, hrB1⟩ : ∃ x, x = c1.deg - 2 - d1 := ⟨_, rfl⟩
  obtain ⟨rA2, hrA2⟩ : ∃ x, x = b2.deg - 2 - d2 := ⟨_, rfl⟩
  obtain ⟨rB2, hrB2⟩ : ∃ x, x = c2.deg - 2 - d2 := ⟨_, rfl⟩
  obtain ⟨rem, hrem⟩ : ∃ x, x = sr - d1 - d2 := ⟨_, rfl⟩
  have h1_lin : b1.deg = 2 + d1 + rA1 ∧ c1.deg = 2 + d1 + rB1 ∧ (rA1 = 0 ∨ rB1 = 0) ∧
      c1.deg - b1.deg = rB1 ∧ b1.deg - c1.deg = rA1 := by
    clear * - hd1 hrA1 hrB1 hb1_2 hc1_2; omega
  have h2_lin : b2.deg = 2 + d2 + rA2 ∧ c2.deg = 2 + d2 + rB2 ∧ (rA2 = 0 ∨ rB2 = 0) ∧
      c2.deg - b2.deg = rB2 ∧ b2.deg - c2.deg = rA2 := by
    clear * - hd2 hrA2 hrB2 hb2_2 hc2_2; omega
  rw [← hd1, ← hd2] at hall hend
  rw [h1_lin.2.2.2.1, h2_lin.2.2.2.1, h1_lin.2.2.2.2, h2_lin.2.2.2.2] at hend
  have hd12_le : d1 + d2 ≤ sr := by clear * - hall; omega
  have hmax0_rB : max rB1 (max rB2 0) = max rB1 rB2 := by omega
  have hmax0_rA : max rA1 (max rA2 0) = max rA1 rA2 := by omega
  rw [hmax0_rB, hmax0_rA] at hend
  by_cases hA_zero : rA1 = 0 ∧ rA2 = 0
  · exact s5e1_diag_M3_Azero b0 b1 b2 c0 c1 c2 hb0_3 hc0_3 hb1_2 hb2_2 hc1_2 hc2_2
      ⟨hcpw.1, hcpw.2.1⟩ hsum1 hsum2 hsrb hsrc (by clear * - h1_lin hA_zero; omega) h1_lin.2.1
      (by clear * - h2_lin hA_zero; omega) h2_lin.2.1 hrem hd12_le
      (by rw [hA_zero.1, hA_zero.2, max_self] at hend; exact hend)
  · by_cases hB_zero : rB1 = 0 ∧ rB2 = 0
    · have hsum1' : c0.deg + (c1.deg + c2.deg) = 7 + sr + b₁ := by clear * - hsum1 hsum2; omega
      have hsum2' : c0.deg + (c1.deg + c2.deg) + c₁ = b0.deg + (b1.deg + b2.deg) + b₁ := by clear * - hsum2; omega
      have hend' : d1 + d2 + (min (c0.deg - 3) (max rA1 rA2) + min (b0.deg - 3) 0) < sr := by
        rw [hB_zero.1, hB_zero.2, max_self] at hend; clear * - hend; omega
      rcases s5e1_diag_M3_Azero c0 c1 c2 b0 b1 b2 hc0_3 hb0_3 hc1_2 hc2_2 hb1_2 hb2_2
        ⟨hbpw.1, hbpw.2.1⟩ hsum1' hsum2' hsrc hsrb (by clear * - h1_lin hB_zero; omega) h1_lin.1
        (by clear * - h2_lin hB_zero; omega) h2_lin.1 hrem hd12_le hend' with
        ⟨d00, de, ds, je, js, di, eci, ebi, ec0, eb0, hdl, hecl, hebl, htot, hc0e, hb0e, hpt,
         hcs, hbs, hne, hfull, hdom0, hdom⟩
      exact ⟨d00, ds, de, js, je, di, ebi, eci, eb0, ec0, hdl, hebl, hecl,
        by omega, hb0e, hc0e, fun i hi => ⟨(hpt i hi).2, (hpt i hi).1⟩, hbs, hcs,
        fun h1 h2 => (hne h2 h1).symm, fun h i hi => (hfull (by omega) i hi).symm,
        fun h i hi => by have := hdom0 h i hi; omega, fun i hi => by have := hdom i hi; omega⟩
    · by_cases hA1_pos : 0 < rA1
      · have hB1_z : rB1 = 0 := by clear * - h1_lin hA1_pos; omega
        have hB2_pos : 0 < rB2 := by clear * - hB_zero hB1_z; omega
        have hA2_z : rA2 = 0 := by clear * - h2_lin hB2_pos; omega
        obtain ⟨d00, hd00⟩ : ∃ x, x = rem - rB2 - rA1 := ⟨_, rfl⟩
        obtain ⟨eb0, heb0⟩ : ∃ x, x = b0.deg - 3 - d00 - rB2 := ⟨_, rfl⟩
        obtain ⟨ec0, hec0⟩ : ∃ x, x = c0.deg - 3 - d00 - rA1 := ⟨_, rfl⟩
        have hb0_eq : b0.deg - 3 + rA1 = rem + c₁ := by
          clear * - hA2_z h1_lin h2_lin hrem hd12_le hsum1 hb0_3; omega
        have hc0_eq : c0.deg - 3 + rB2 = rem + b₁ := by
          clear * - hB1_z h1_lin h2_lin hrem hd12_le hsum1 hsum2 hc0_3; omega
        have hb0_ge_rB2 : rB2 ≤ b0.deg - 3 := by
          clear * - hA1_pos hB1_z hA2_z h1_lin h2_lin hbpw hcpw hb0_3; omega
        have hsum_lt : rB2 + rA1 < rem := by
          clear * - hend hb0_ge_rB2 hc0_eq hB1_z hA2_z hrem hd12_le; omega
        have hcore : d00 + rB2 + rA1 = rem ∧ 3 + d00 + rB2 + eb0 = b0.deg ∧ 3 + d00 + rA1 + ec0 = c0.deg := by
          clear * - hsum_lt hd00 heb0 hec0 hb0_eq hc0_eq hb0_3 hc0_3; omega
        refine ⟨d00, rB2, rA1, ⟨1, by decide⟩, ⟨0, by decide⟩, [d1, d2], [0, 0], [0, 0], eb0, ec0,
          rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [List.sum_cons, List.sum_nil, add_zero]; clear * - hcore hrem hd12_le; omega
        · simp only [List.getElem_cons_zero]; exact hcore.2.1
        · simp only [List.getElem_cons_zero]; exact hcore.2.2
        · intro i hi; interval_cases i <;>
            (simp only [List.getElem_cons_zero, List.getElem_cons_succ, add_zero, ↓reduceIte, zero_ne_one, one_ne_zero];
             clear * - h1_lin h2_lin hB1_z hA2_z; omega)
        · simp only [List.sum_cons, List.sum_nil, add_zero, List.map_cons, List.map_nil]
          clear * - hcore h1_lin h2_lin hB1_z hA2_z hrem hd12_le; omega
        · simp only [List.sum_cons, List.sum_nil, add_zero, List.map_cons, List.map_nil]
          clear * - hcore h1_lin h2_lin hB1_z hA2_z hrem hd12_le; omega
        · intro _ _ h; simp at h
        · intro _ i hi; interval_cases i <;> exact Or.inl rfl
        · intro _ i hi; interval_cases i <;> simp
        · intro i hi; interval_cases i <;> simp
      · have hA1_z : rA1 = 0 := by omega
        have hA2_pos : 0 < rA2 := by clear * - hA_zero hA1_z; omega
        have hB2_z : rB2 = 0 := by clear * - h2_lin hA2_pos; omega
        have hB1_pos : 0 < rB1 := by clear * - hB_zero hB2_z; omega
        obtain ⟨d00, hd00⟩ : ∃ x, x = rem - rB1 - rA2 := ⟨_, rfl⟩
        obtain ⟨eb0, heb0⟩ : ∃ x, x = b0.deg - 3 - d00 - rB1 := ⟨_, rfl⟩
        obtain ⟨ec0, hec0⟩ : ∃ x, x = c0.deg - 3 - d00 - rA2 := ⟨_, rfl⟩
        have hb0_eq : b0.deg - 3 + rA2 = rem + c₁ := by
          clear * - hA1_z h1_lin h2_lin hrem hd12_le hsum1 hb0_3; omega
        have hc0_eq : c0.deg - 3 + rB1 = rem + b₁ := by
          clear * - hB2_z h1_lin h2_lin hrem hd12_le hsum1 hsum2 hc0_3; omega
        have hnot_both : ¬ (b0.deg - 3 < rB1 ∧ c0.deg - 3 < rA2) := by
          clear * - hA1_z hB2_z h1_lin h2_lin hbpw hcpw hb0_3 hc0_3 hb1_2 hb2_2 hc1_2 hc2_2; omega
        have hsum_lt : rB1 + rA2 < rem := by
          clear * - hend hnot_both hb0_eq hc0_eq hA1_z hB2_z hrem hd12_le; omega
        have hcore : d00 + rB1 + rA2 = rem ∧ 3 + d00 + rB1 + eb0 = b0.deg ∧ 3 + d00 + rA2 + ec0 = c0.deg := by
          clear * - hsum_lt hd00 heb0 hec0 hb0_eq hc0_eq hb0_3 hc0_3; omega
        refine ⟨d00, rB1, rA2, ⟨0, by decide⟩, ⟨1, by decide⟩, [d1, d2], [0, 0], [0, 0], eb0, ec0,
          rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [List.sum_cons, List.sum_nil, add_zero]; clear * - hcore hrem hd12_le; omega
        · simp only [List.getElem_cons_zero]; exact hcore.2.1
        · simp only [List.getElem_cons_zero]; exact hcore.2.2
        · intro i hi; interval_cases i <;>
            (simp only [List.getElem_cons_zero, List.getElem_cons_succ, add_zero, ↓reduceIte, zero_ne_one, one_ne_zero];
             clear * - h1_lin h2_lin hA1_z hB2_z; omega)
        · simp only [List.sum_cons, List.sum_nil, add_zero, List.map_cons, List.map_nil]
          clear * - hcore h1_lin h2_lin hA1_z hB2_z hrem hd12_le; omega
        · simp only [List.sum_cons, List.sum_nil, add_zero, List.map_cons, List.map_nil]
          clear * - hcore h1_lin h2_lin hA1_z hB2_z hrem hd12_le; omega
        · intro _ _ h; simp at h
        · intro _ i hi; interval_cases i <;> exact Or.inl rfl
        · intro _ i hi; interval_cases i <;> simp
        · intro i hi; interval_cases i <;> simp


private lemma s5e1_diag_originA1_over_int {M sr b₁ c₁ : ℕ} (b_cur c_in : List S5Item)
    (hM3 : 3 ≤ M) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) b_cur)
    (hb2 : ∀ it ∈ b_cur, 2 ≤ it.deg) (hb0 : 3 ≤ (b_cur[0]'(by clear * - hblen hM3; omega)).deg)
    (hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) c_in)
    (hc2 : ∀ it ∈ c_in, 2 ≤ it.deg) (hc0 : 3 ≤ (c_in[0]'(by clear * - hclen hM3; omega)).deg)
    (hsum1 : (b_cur.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hsum2 : (b_cur.map S5Item.deg).sum + b₁ = (c_in.map S5Item.deg).sum + c₁)
    (hend : sr ≤ s5DcapInt b_cur c_in + s5EndCap b_cur c_in)
    (hint_lt : s5DcapInt b_cur c_in < sr) :
    ∃ (d_00 d_start d_end : ℕ) (j_start j_end : Fin (M - 1))
      (d_int eb_int ec_int : List ℕ) (eb0 ec0 : ℕ)
      (_ : d_int.length = M - 1) (_ : eb_int.length = M - 1) (_ : ec_int.length = M - 1),
      d_00 + d_start + d_end + d_int.sum = sr ∧
      3 + d_00 + d_start + eb0 = (b_cur[0]'(by clear * - hblen hM3; omega)).deg ∧
      3 + d_00 + d_end + ec0 = (c_in[0]'(by clear * - hclen hM3; omega)).deg ∧
      (∀ i (hi : i < M - 1),
        2 + d_int[i]'(by omega) + (if i = j_end.val then d_end else 0) + eb_int[i]'(by omega) =
          (b_cur[i + 1]'(by omega)).deg ∧
        2 + d_int[i]'(by omega) + (if i = j_start.val then d_start else 0) + ec_int[i]'(by omega) =
          (c_in[i + 1]'(by omega)).deg) ∧
      eb0 + eb_int.sum = c₁ ∧
      ec0 + ec_int.sum = b₁ ∧
      (0 < d_start → 0 < d_end → j_start ≠ j_end) ∧
      (0 < d_00 + d_start + d_end → ∀ i (hi : i < M - 1),
        eb_int[i]'(by omega) = 0 ∨ ec_int[i]'(by omega) = 0) ∧
      (0 < d_00 → ∀ i (hi : i < M - 1), eb_int[i]'(by omega) + ec_int[i]'(by omega) ≤ eb0 + ec0) ∧
      (∀ i (hi : i < M - 1), eb_int[i]'(by omega) + ec_int[i]'(by omega) ≤ eb0 + ec0 + 2) ∧
      (sr ≤ s5DcapInt b_cur c_in + s5EndCap b_cur c_in → d_00 = 0) := by
  have hM2 : 2 ≤ M := by omega
  have hhd_b : b_cur.headD ⟨3, []⟩ = b_cur[0]'(by omega) := by
    cases b_cur with | nil => simp at hblen; omega | cons _ _ => rfl
  have hhd_c : c_in.headD ⟨3, []⟩ = c_in[0]'(by omega) := by
    cases c_in with | nil => simp at hclen; omega | cons _ _ => rfl
  have hcaps_len : (s5DiagCaps b_cur c_in).length = M - 1 := by simp [s5DiagCaps, hblen, hclen]
  have hcaps_get : ∀ i (hi : i < M - 1),
      (s5DiagCaps b_cur c_in)[i]'(by omega) =
        min ((b_cur[i + 1]'(by omega)).deg - 2) ((c_in[i + 1]'(by omega)).deg - 2) := by
    intro i hi; simp only [s5DiagCaps, List.getElem_map, List.getElem_zip, List.getElem_tail]
  let L_ec := (b_cur.tail.zip c_in.tail).map (fun p => p.2.deg - p.1.deg)
  let L_eb := (b_cur.tail.zip c_in.tail).map (fun p => p.1.deg - p.2.deg)
  have hL_ec_ne : L_ec ≠ [] := by intro h; have := congrArg List.length h; simp [L_ec, hblen, hclen] at this; omega
  have hL_eb_ne : L_eb ≠ [] := by intro h; have := congrArg List.length h; simp [L_eb, hblen, hclen] at this; omega
  rcases List.mem_iff_getElem.mp ((s5e1_list_foldr_max_ge L_ec).2.resolve_left hL_ec_ne) with ⟨ks, hks_lt, hks_eq⟩
  rcases List.mem_iff_getElem.mp ((s5e1_list_foldr_max_ge L_eb).2.resolve_left hL_eb_ne) with ⟨ke, hke_lt, hke_eq⟩
  have hks_m : ks < M - 1 := by simp [L_ec, hblen, hclen] at hks_lt; omega
  have hke_m : ke < M - 1 := by simp [L_eb, hblen, hclen] at hke_lt; omega
  have hks_v : (c_in[ks + 1]'(by omega)).deg - (b_cur[ks + 1]'(by omega)).deg = L_ec.foldr max 0 := by
    simpa [L_ec, List.getElem_tail] using hks_eq
  have hke_v : (b_cur[ke + 1]'(by omega)).deg - (c_in[ke + 1]'(by omega)).deg = L_eb.foldr max 0 := by
    simpa [L_eb, List.getElem_tail] using hke_eq
  obtain ⟨ds, hds_def⟩ : ∃ x, x = min (sr - s5DcapInt b_cur c_in) (min ((b_cur[0]'(by omega)).deg - 3) (L_ec.foldr max 0)) := ⟨_, rfl⟩
  obtain ⟨de, hde_def⟩ : ∃ x, x = (sr - s5DcapInt b_cur c_in) - ds := ⟨_, rfl⟩
  have hds_le : ds ≤ (b_cur[0]'(by omega)).deg - 3 ∧
      ds ≤ (c_in[ks + 1]'(by omega)).deg - (b_cur[ks + 1]'(by omega)).deg := by
    have h1 := hds_def; rw [← hks_v] at h1; clear * - h1; omega
  have hde_le : de ≤ (c_in[0]'(by omega)).deg - 3 ∧
      de ≤ (b_cur[ke + 1]'(by omega)).deg - (c_in[ke + 1]'(by omega)).deg := by
    have h0 := hend; simp only [s5EndCap, hhd_b, hhd_c] at h0
    have h1 := hds_def
    have hks_v' : (c_in[ks + 1]'(by omega)).deg - (b_cur[ks + 1]'(by omega)).deg =
        ((b_cur.tail.zip c_in.tail).map (fun p => p.2.deg - p.1.deg)).foldr max 0 := hks_v
    have hke_v' : (b_cur[ke + 1]'(by omega)).deg - (c_in[ke + 1]'(by omega)).deg =
        ((b_cur.tail.zip c_in.tail).map (fun p => p.1.deg - p.2.deg)).foldr max 0 := hke_v
    rw [← hks_v', ← hke_v'] at h0; rw [← hks_v] at h1
    clear * - h0 h1 hde_def; omega
  have htot_sr : ds + de + s5DcapInt b_cur c_in = sr := by
    clear * - hds_def hde_def hint_lt; omega
  let d_int := s5DiagCaps b_cur c_in
  have hdil_d : d_int.length = M - 1 := hcaps_len
  obtain ⟨eb0, heb0_def⟩ : ∃ x, x = (b_cur[0]'(by omega)).deg - 3 - ds := ⟨_, rfl⟩
  obtain ⟨ec0, hec0_def⟩ : ∃ x, x = (c_in[0]'(by omega)).deg - 3 - de := ⟨_, rfl⟩
  let eb_int := List.ofFn (fun i : Fin (M - 1) =>
    (b_cur[i.val + 1]'(by clear * - hblen i; omega)).deg - 2 - d_int[i.val]'(by clear * - hdil_d i; omega) -
      (if i.val = ke then de else 0))
  let ec_int := List.ofFn (fun i : Fin (M - 1) =>
    (c_in[i.val + 1]'(by clear * - hclen i; omega)).deg - 2 - d_int[i.val]'(by clear * - hdil_d i; omega) -
      (if i.val = ks then ds else 0))
  have hebl : eb_int.length = M - 1 := by simp [eb_int]
  have hecl : ec_int.length = M - 1 := by simp [ec_int]
  have hpt : ∀ i (hi : i < M - 1),
      2 + d_int[i]'(by clear * - hdil_d hi; omega) + (if i = ke then de else 0) +
          eb_int[i]'(by clear * - hebl hi; omega) =
        (b_cur[i + 1]'(by clear * - hblen hi; omega)).deg ∧
      2 + d_int[i]'(by clear * - hdil_d hi; omega) + (if i = ks then ds else 0) +
          ec_int[i]'(by clear * - hecl hi; omega) =
        (c_in[i + 1]'(by clear * - hclen hi; omega)).deg := by
    intro i hi
    have hbi2 : 2 ≤ (b_cur[i + 1]'(by clear * - hblen hi; omega)).deg := hb2 _ (List.getElem_mem _)
    have hci2 : 2 ≤ (c_in[i + 1]'(by clear * - hclen hi; omega)).deg := hc2 _ (List.getElem_mem _)
    simp only [eb_int, ec_int, List.getElem_ofFn, d_int, hcaps_get i hi]
    constructor <;> split_ifs with h <;> (try subst h) <;> (clear * - hbi2 hci2 hds_le hde_le; omega)
  have hb0_eq : 3 + ds + eb0 = (b_cur[0]'(by clear * - hblen hM3; omega)).deg := by
    clear * - hb0 hds_le heb0_def; omega
  have hc0_eq : 3 + de + ec0 = (c_in[0]'(by clear * - hclen hM3; omega)).deg := by
    clear * - hc0 hde_le hec0_def; omega
  have hbsum : eb0 + eb_int.sum = c₁ := by
    have ht := s5_sum_tail_deg_eq (M - 1) b_cur.tail d_int eb_int ke de
      (by simp [hblen]) hdil_d hebl hke_m
      (fun i hi => by simpa [List.getElem_tail] using (hpt i hi).1)
    have hsp := s5e1_map_deg_sum_cons b_cur (by clear * - hblen hM3; omega)
    have hds_s : d_int.sum = s5DcapInt b_cur c_in := rfl
    rw [hds_s] at ht
    generalize eb_int.sum = E_b at ht ⊢
    clear * - ht hsp hb0_eq htot_sr hsum1 hM2; omega
  have hcsum : ec0 + ec_int.sum = b₁ := by
    have ht := s5_sum_tail_deg_eq (M - 1) c_in.tail d_int ec_int ks ds
      (by simp [hclen]) hdil_d hecl hks_m
      (fun i hi => by simpa [List.getElem_tail] using (hpt i hi).2)
    have hsp := s5e1_map_deg_sum_cons c_in (by clear * - hclen hM3; omega)
    have hds_s : d_int.sum = s5DcapInt b_cur c_in := rfl
    rw [hds_s] at ht
    generalize ec_int.sum = E_c at ht ⊢
    clear * - ht hsp hc0_eq htot_sr hsum1 hsum2 hM2; omega
  refine ⟨0, ds, de, ⟨ks, hks_m⟩, ⟨ke, hke_m⟩, d_int, eb_int, ec_int, eb0, ec0,
    hdil_d, hebl, hecl, by change 0 + ds + de + s5DcapInt b_cur c_in = sr; omega,
    by simpa using hb0_eq, by simpa using hc0_eq,
    hpt, hbsum, hcsum, ?_, ?_, fun h => by omega, ?_, fun _ => rfl⟩
  · intro h1 h2 heq
    have hval : ks = ke := congrArg Fin.val heq
    subst hval; clear * - h1 h2 hds_le hde_le; omega
  · intro _ i hi
    simp only [eb_int, ec_int, List.getElem_ofFn, d_int, hcaps_get i hi]
    have hbi2 : 2 ≤ (b_cur[i + 1]'(by clear * - hblen hi; omega)).deg := hb2 _ (List.getElem_mem _)
    have hci2 : 2 ≤ (c_in[i + 1]'(by clear * - hclen hi; omega)).deg := hc2 _ (List.getElem_mem _)
    by_cases hle : (b_cur[i + 1]'(by clear * - hblen hi; omega)).deg ≤ (c_in[i + 1]'(by clear * - hclen hi; omega)).deg
    · left; clear * - hle hbi2 hci2; omega
    · right; clear * - hle hbi2 hci2; omega
  · intro i hi
    simp only [eb_int, ec_int, List.getElem_ofFn, d_int, hcaps_get i hi, heb0_def, hec0_def]
    exact s5e1_diag_path_ends_over_dom b_cur c_in hM2 hblen hclen hbpw hb2 hb0 hcpw hc2 hc0
      hks_m hke_m hds_le hde_le i hi


private lemma s5_diag_originA1_dom {M sr b₁ c₁ : ℕ} (b_cur c_in : List S5Item)
    (hM3 : 3 ≤ M) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) b_cur)
    (hb2 : ∀ it ∈ b_cur, 2 ≤ it.deg) (hb0 : 3 ≤ (b_cur[0]'(by clear * - hblen hM3; omega)).deg)
    (hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) c_in)
    (hc2 : ∀ it ∈ c_in, 2 ≤ it.deg) (hc0 : 3 ≤ (c_in[0]'(by clear * - hclen hM3; omega)).deg)
    (hsum1 : (b_cur.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hsum2 : (b_cur.map S5Item.deg).sum + b₁ = (c_in.map S5Item.deg).sum + c₁)
    (hsr : sr ≤ s5DcapInt b_cur c_in + s5EndCap b_cur c_in ∨
      sr ≤ s5DcapAll b_cur c_in ∨ (M = 3 ∧ sr ≤ b₁ ∧ sr ≤ c₁)) :
    ∃ (d_00 d_start d_end : ℕ) (j_start j_end : Fin (M - 1))
      (d_int eb_int ec_int : List ℕ) (eb0 ec0 : ℕ)
      (_ : d_int.length = M - 1) (_ : eb_int.length = M - 1) (_ : ec_int.length = M - 1),
      d_00 + d_start + d_end + d_int.sum = sr ∧
      3 + d_00 + d_start + eb0 = (b_cur[0]'(by clear * - hblen hM3; omega)).deg ∧
      3 + d_00 + d_end + ec0 = (c_in[0]'(by clear * - hclen hM3; omega)).deg ∧
      (∀ i (hi : i < M - 1),
        2 + d_int[i]'(by omega) + (if i = j_end.val then d_end else 0) + eb_int[i]'(by omega) =
          (b_cur[i + 1]'(by omega)).deg ∧
        2 + d_int[i]'(by omega) + (if i = j_start.val then d_start else 0) + ec_int[i]'(by omega) =
          (c_in[i + 1]'(by omega)).deg) ∧
      eb0 + eb_int.sum = c₁ ∧
      ec0 + ec_int.sum = b₁ ∧
      (0 < d_start → 0 < d_end → j_start ≠ j_end) ∧
      (0 < d_00 + d_start + d_end → ∀ i (hi : i < M - 1),
        eb_int[i]'(by omega) = 0 ∨ ec_int[i]'(by omega) = 0) ∧
      (0 < d_00 → ∀ i (hi : i < M - 1), eb_int[i]'(by omega) + ec_int[i]'(by omega) ≤ eb0 + ec0) ∧
      (∀ i (hi : i < M - 1), eb_int[i]'(by omega) + ec_int[i]'(by omega) ≤ eb0 + ec0 + 2) ∧
      (sr ≤ s5DcapInt b_cur c_in + s5EndCap b_cur c_in → d_00 = 0) := by
  have hM2 : 2 ≤ M := by omega
  by_cases hend : sr ≤ s5DcapInt b_cur c_in + s5EndCap b_cur c_in
  · by_cases hint : sr ≤ s5DcapInt b_cur c_in
    · have hall : sr ≤ s5DcapAll b_cur c_in := by simp only [s5DcapAll]; omega
      rcases s5e1_diag_path_ends_all b_cur c_in sr hM2 hblen hclen hbpw hb2 hb0 hcpw hc2 hc0 hall with
        ⟨d_00, ds, de, js, je, di, ebi, eci, eb0, ec0, hdl, hebl, hecl, _, hall_z, hint_z, hsum,
         hb0e, hc0e, hpt, hbs, hcs, hne, hdom⟩
      rcases hall_z hall with ⟨rfl, rfl⟩
      have hd0 : d_00 = 0 := hint_z hint
      subst hd0
      exact ⟨0, 0, 0, js, je, di, ebi, eci, eb0, ec0, hdl, hebl, hecl, hsum, hb0e, hc0e, hpt,
        by omega, by omega, hne, fun h => by omega, fun h => by omega, hdom rfl, fun _ => rfl⟩
    · exact s5e1_diag_originA1_over_int b_cur c_in hM3 hblen hclen hbpw hb2 hb0 hcpw hc2 hc0
        hsum1 hsum2 hend (by omega)
  · by_cases hall : sr ≤ s5DcapAll b_cur c_in
    · rcases s5_diag_all_dom b_cur c_in sr hM2 hblen hclen hbpw hb2 hb0 hcpw hc2 hc0 hall with
        ⟨d_00, ds, de, js, je, di, ebi, eci, eb0, ec0, hdl, hebl, hecl, hd_tot, hb0e, hc0e, hpt,
         hbs, hcs, hne, hfull, hdom0, hdom⟩
      exact ⟨d_00, ds, de, js, je, di, ebi, eci, eb0, ec0, hdl, hebl, hecl, hd_tot, hb0e, hc0e, hpt,
        by omega, by omega, hne, hfull, hdom0, hdom, fun h => (hend h).elim⟩
    · rcases hsr with h1 | h2 | ⟨hM3_eq, hsrb, hsrc⟩
      · exact (hend h1).elim
      · exact (hall h2).elim
      · subst hM3_eq
        rcases s5_diag_M3_over b_cur c_in hblen hclen hbpw hb2 hb0 hcpw hc2 hc0 hsum1 hsum2
          hsrb hsrc (by omega) (by omega) with
          ⟨d_00, ds, de, js, je, di, ebi, eci, eb0, ec0, hdl, hebl, hecl, hd_tot, hb0e, hc0e, hpt,
           hbs, hcs, hne, hfull, hdom0, hdom⟩
        exact ⟨d_00, ds, de, js, je, di, ebi, eci, eb0, ec0, hdl, hebl, hecl, hd_tot, hb0e, hc0e, hpt,
          by omega, by omega, hne, hfull, hdom0, hdom, fun h => (hend h).elim⟩


private lemma s5_place_sigma_gen {M l₁ l₂ l₃ d_start d_end : ℕ}
    (hM3 : 3 ≤ M) (hl1 : 1 ≤ l₁) (hl2 : 1 ≤ l₂) (hl3 : 1 ≤ l₃)
    (hM_eq : M = l₁ + l₂ + l₃ - 2)
    (js je : Fin (M - 1)) (hjs_ne : 0 < d_start → 0 < d_end → js ≠ je)
    (P1_0 P2_0 P3_0 : List (Fin (M - 1)))
    (hP1l : P1_0.length = l₁ - 1) (hP2l : P2_0.length = l₂ - 1) (hP3l : P3_0.length = l₃ - 1)
    (hP_ms : (P1_0 : Multiset (Fin (M - 1))) + (P2_0 : Multiset (Fin (M - 1))) +
      (P3_0 : Multiset (Fin (M - 1))) = (List.finRange (M - 1) : Multiset (Fin (M - 1)))) :
    ∃ (σ : Fin (M - 1) ≃ Fin (M - 1)) (ks ke : Fin M) (P1 P2 P3 : List (Fin (M - 1)))
      (_ : P1.length = l₁ - 1) (_ : P2.length = l₂ - 1) (_ : P3.length = l₃ - 1),
      1 ≤ ks.val ∧ 1 ≤ ke.val ∧
      σ ⟨ks.val - 1, by omega⟩ = js ∧ σ ⟨ke.val - 1, by omega⟩ = je ∧
      P1.Perm P1_0 ∧ P2.Perm P2_0 ∧ P3.Perm P3_0 ∧
      (∀ r (hr : r < l₁ - 1), σ ⟨r, by omega⟩ = P1[r]'(by omega)) ∧
      (∀ r (hr : r < l₂ - 1), σ ⟨l₁ - 1 + r, by omega⟩ = P2[r]'(by omega)) ∧
      (∀ r (hr : r < l₃ - 1), σ ⟨l₁ + l₂ - 2 + r, by omega⟩ = P3[r]'(by omega)) ∧
      (0 < d_start → s5ThetaAdj l₁ l₂ l₃ M ⟨0, by omega⟩ ks) ∧
      (0 < d_end → s5ThetaAdj l₁ l₂ l₃ M ke ⟨0, by omega⟩) := by
  have hP0_perm : (P1_0 ++ P2_0 ++ P3_0).Perm (List.finRange (M - 1)) :=
    Multiset.coe_eq_coe.mp (by simpa [Multiset.coe_add] using hP_ms)
  have hP0_nd : (P1_0 ++ P2_0 ++ P3_0).Nodup := hP0_perm.nodup_iff.mpr (List.nodup_finRange _)
  have hnd1 : P1_0.Nodup := (List.nodup_append.mp (List.nodup_append.mp hP0_nd).1).1
  have hnd2 : P2_0.Nodup := (List.nodup_append.mp (List.nodup_append.mp hP0_nd).1).2.1
  have hnd3 : P3_0.Nodup := (List.nodup_append.mp hP0_nd).2.1
  have hne_b : decide (0 < d_start) = true → decide (0 < d_end) = true → js ≠ je := fun hs he =>
    hjs_ne (of_decide_eq_true hs) (of_decide_eq_true he)
  rcases s5_list_place_ends P1_0 hnd1 js je (decide (0 < d_start)) (decide (0 < d_end)) hne_b with
    ⟨P1, hP1p, hP1len, hP1_s, hP1_e⟩
  rcases s5_list_place_ends P2_0 hnd2 js je (decide (0 < d_start)) (decide (0 < d_end)) hne_b with
    ⟨P2, hP2p, hP2len, hP2_s, hP2_e⟩
  rcases s5_list_place_ends P3_0 hnd3 js je (decide (0 < d_start)) (decide (0 < d_end)) hne_b with
    ⟨P3, hP3p, hP3len, hP3_s, hP3_e⟩
  have hP1len' : P1.length = l₁ - 1 := hP1len.trans hP1l
  have hP2len' : P2.length = l₂ - 1 := hP2len.trans hP2l
  have hP3len' : P3.length = l₃ - 1 := hP3len.trans hP3l
  let P := P1 ++ P2 ++ P3
  have hP_perm : P.Perm (List.finRange (M - 1)) :=
    ((hP1p.append hP2p).append hP3p).trans hP0_perm
  have hP_len : P.length = M - 1 := by rw [hP_perm.length_eq, List.length_finRange]
  have hP_nd : P.Nodup := hP_perm.nodup_iff.mpr (List.nodup_finRange _)
  rcases s5_nodup_fin_equiv P hP_len hP_nd with ⟨σ, hσ⟩
  let ks : Fin M := ⟨(σ.symm js).val + 1, by omega⟩
  let ke : Fin M := ⟨(σ.symm je).val + 1, by omega⟩
  have hσ_ks : σ ⟨ks.val - 1, by omega⟩ = js := by
    have : (⟨ks.val - 1, by omega⟩ : Fin (M - 1)) = σ.symm js := by ext; simp [ks]
    rw [this, Equiv.apply_symm_apply]
  have hσ_ke : σ ⟨ke.val - 1, by omega⟩ = je := by
    have : (⟨ke.val - 1, by omega⟩ : Fin (M - 1)) = σ.symm je := by ext; simp [ke]
    rw [this, Equiv.apply_symm_apply]
  have hP_get1 : ∀ r (hr : r < l₁ - 1), σ ⟨r, by omega⟩ = P1[r]'(by omega) := by
    intro r hr; rw [hσ]; dsimp only [P]
    rw [List.getElem_append_left (by simp [hP1len', hP2len']; omega),
      List.getElem_append_left (by omega)]
  have hP_get2 : ∀ r (hr : r < l₂ - 1), σ ⟨l₁ - 1 + r, by omega⟩ = P2[r]'(by omega) := by
    intro r hr; rw [hσ]; dsimp only [P]
    rw [List.getElem_append_left (by simp [hP1len', hP2len']; omega),
      List.getElem_append_right (by omega)]
    congr 1; omega
  have hP_get3 : ∀ r (hr : r < l₃ - 1), σ ⟨l₁ + l₂ - 2 + r, by omega⟩ = P3[r]'(by omega) := by
    intro r hr; rw [hσ]; dsimp only [P]
    rw [List.getElem_append_right (by simp [hP1len', hP2len']; omega)]
    congr 1; simp [hP1len', hP2len']; omega
  have hjs_adj : 0 < d_start → s5ThetaAdj l₁ l₂ l₃ M ⟨0, by omega⟩ ks := by
    intro hds
    have hmem : js ∈ P1 ++ P2 ++ P3 := hP_perm.mem_iff.mpr (List.mem_finRange js)
    simp only [List.mem_append] at hmem
    rcases hmem with (h1 | h2) | h3
    · have hl1_2 : 2 ≤ l₁ := by
        have := List.length_pos_of_mem h1; omega
      have h0 := hP1_s (decide_eq_true hds) (hP1p.mem_iff.mp h1) (by omega)
      have hidx : σ ⟨0, by omega⟩ = js := by rw [hP_get1 0 (by omega)]; exact h0
      have hval : ks.val = 1 := by
        have hsy : σ.symm js = ⟨0, by omega⟩ := σ.injective (by rw [Equiv.apply_symm_apply, hidx])
        simp [ks, hsy]
      exact Or.inr (Or.inr (Or.inl ⟨hl1_2, Or.inl ⟨rfl, hval⟩⟩))
    · have hl2_2 : 2 ≤ l₂ := by
        have := List.length_pos_of_mem h2; omega
      have h0 := hP2_s (decide_eq_true hds) (hP2p.mem_iff.mp h2) (by omega)
      have hidx : σ ⟨l₁ - 1, by omega⟩ = js := by
        simpa using (hP_get2 0 (by omega)).trans h0
      have hval : ks.val = l₁ := by
        have hsy : σ.symm js = ⟨l₁ - 1, by omega⟩ := σ.injective (by rw [Equiv.apply_symm_apply, hidx])
        simp [ks, hsy]; omega
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hl2_2, Or.inl ⟨rfl, hval⟩⟩)))
    · have hl3_2 : 2 ≤ l₃ := by
        have := List.length_pos_of_mem h3; omega
      have h0 := hP3_s (decide_eq_true hds) (hP3p.mem_iff.mp h3) (by omega)
      have hidx : σ ⟨l₁ + l₂ - 2, by omega⟩ = js := by
        simpa using (hP_get3 0 (by omega)).trans h0
      have hval : ks.val = l₁ + l₂ - 1 := by
        have hsy : σ.symm js = ⟨l₁ + l₂ - 2, by omega⟩ := σ.injective (by rw [Equiv.apply_symm_apply, hidx])
        simp [ks, hsy]; omega
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hl3_2, Or.inl ⟨rfl, hval⟩⟩))))
  have hje_adj : 0 < d_end → s5ThetaAdj l₁ l₂ l₃ M ke ⟨0, by omega⟩ := by
    intro hde
    have hmem : je ∈ P1 ++ P2 ++ P3 := hP_perm.mem_iff.mpr (List.mem_finRange je)
    simp only [List.mem_append] at hmem
    rcases hmem with (h1 | h2) | h3
    · have hl1_2 : 2 ≤ l₁ := by
        have := List.length_pos_of_mem h1; omega
      have hlast := hP1_e (decide_eq_true hde) (hP1p.mem_iff.mp h1) (by omega)
      have hidx : σ ⟨l₁ - 2, by omega⟩ = je := by
        rw [hP_get1 (l₁ - 2) (by omega)]; convert hlast using 2; clear * - hP1len' hl1_2; omega
      have hval : ke.val = l₁ - 1 := by
        have hsy : σ.symm je = ⟨l₁ - 2, by omega⟩ := σ.injective (by rw [Equiv.apply_symm_apply, hidx])
        simp [ke, hsy]; omega
      exact Or.inr (Or.inr (Or.inl ⟨hl1_2, Or.inr ⟨hval, rfl⟩⟩))
    · have hl2_2 : 2 ≤ l₂ := by
        have := List.length_pos_of_mem h2; omega
      have hlast := hP2_e (decide_eq_true hde) (hP2p.mem_iff.mp h2) (by omega)
      have hidx : σ ⟨l₁ + l₂ - 3, by omega⟩ = je := by
        have hstep : l₁ - 1 + (l₂ - 2) = l₁ + l₂ - 3 := by omega
        have h1' := hP_get2 (l₂ - 2) (by omega)
        have h2' : P2[l₂ - 2]'(by omega) = je := by convert hlast using 2; clear * - hP2len' hl2_2; omega
        convert h1'.trans h2' using 2; ext; exact hstep.symm
      have hval : ke.val = l₁ + l₂ - 2 := by
        have hsy : σ.symm je = ⟨l₁ + l₂ - 3, by omega⟩ := σ.injective (by rw [Equiv.apply_symm_apply, hidx])
        simp [ke, hsy]; omega
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hl2_2, Or.inr ⟨hval, rfl⟩⟩)))
    · have hl3_2 : 2 ≤ l₃ := by
        have := List.length_pos_of_mem h3; omega
      have hlast := hP3_e (decide_eq_true hde) (hP3p.mem_iff.mp h3) (by omega)
      have hidx : σ ⟨M - 2, by omega⟩ = je := by
        have hstep : l₁ + l₂ - 2 + (l₃ - 2) = M - 2 := by omega
        have h1' := hP_get3 (l₃ - 2) (by omega)
        have h2' : P3[l₃ - 2]'(by omega) = je := by convert hlast using 2; clear * - hP3len' hl3_2; omega
        convert h1'.trans h2' using 2; ext; exact hstep.symm
      have hval : ke.val = M - 1 := by
        have hsy : σ.symm je = ⟨M - 2, by omega⟩ := σ.injective (by rw [Equiv.apply_symm_apply, hidx])
        simp [ke, hsy]; omega
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hl3_2, Or.inr ⟨hval, rfl⟩⟩))))
  exact ⟨σ, ks, ke, P1, P2, P3, hP1len', hP2len', hP3len', by simp [ks], by simp [ke], hσ_ks, hσ_ke,
    hP1p, hP2p, hP3p, hP_get1, hP_get2, hP_get3, hjs_adj, hje_adj⟩


private lemma s5_originA1_apply_theta {d M p q t sr b₁ c₁ l₁ l₂ l₃ m0 m1 m2
    d_00 d_start d_end eb0 ec0 : ℕ}
    (hM3 : 3 ≤ M) (hl1 : 1 ≤ l₁) (hl2 : 1 ≤ l₂) (hl3 : 1 ≤ l₃)
    (hM_eq : M = l₁ + l₂ + l₃ - 2) (hd00_ok : l₁ = 1 ∨ l₂ = 1 ∨ l₃ = 1 ∨ d_00 = 0)
    (b_cur c_in : List S5Item)
    (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hc_all : ∀ it ∈ c_in, it.valid false)
    (wOps0 cOps0 : List (S5Op × Fin 3))
    (hw0_map : wOps0.map Prod.fst = (b_cur[0]'(by clear * - hblen hM3; omega)).ops)
    (hc0_map : cOps0.map Prod.fst = (c_in[0]'(by clear * - hclen hM3; omega)).ops)
    (wOpsI cOpsI : Fin (M - 1) → List (S5Op × Fin 3))
    (hwI_map : ∀ u : Fin (M - 1), (wOpsI u).map Prod.fst = (b_cur[u.val + 1]'(by clear * - hblen u; omega)).ops)
    (hcI_map : ∀ u : Fin (M - 1), (cOpsI u).map Prod.fst = (c_in[u.val + 1]'(by clear * - hclen u; omega)).ops)
    (js je : Fin (M - 1)) (d_int eb_int ec_int : List ℕ)
    (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1)
    (hd_tot : d_00 + d_start + d_end + d_int.sum = sr)
    (hb0_eq : 3 + d_00 + d_start + eb0 = (b_cur[0]'(by clear * - hblen hM3; omega)).deg)
    (hc0_eq : 3 + d_00 + d_end + ec0 = (c_in[0]'(by clear * - hclen hM3; omega)).deg)
    (hpt : ∀ i (hi : i < M - 1),
      2 + d_int[i]'(by clear * - hdil hi; omega) + (if i = je.val then d_end else 0) + eb_int[i]'(by clear * - hebl hi; omega) =
        (b_cur[i + 1]'(by clear * - hblen hi; omega)).deg ∧
      2 + d_int[i]'(by clear * - hdil hi; omega) + (if i = js.val then d_start else 0) + ec_int[i]'(by clear * - hecl hi; omega) =
        (c_in[i + 1]'(by clear * - hclen hi; omega)).deg)
    (heb_tot : eb0 + eb_int.sum = c₁) (hec_tot : ec0 + ec_int.sum = b₁)
    (hjs_ne : 0 < d_start → 0 < d_end → js ≠ je)
    (P1_0 P2_0 P3_0 : List (Fin (M - 1)))
    (hP1l : P1_0.length = l₁ - 1) (hP2l : P2_0.length = l₂ - 1) (hP3l : P3_0.length = l₃ - 1)
    (hP_ms : (P1_0 : Multiset (Fin (M - 1))) + (P2_0 : Multiset (Fin (M - 1))) +
      (P3_0 : Multiset (Fin (M - 1))) = (List.finRange (M - 1) : Multiset (Fin (M - 1))))
    (hP1_t : ∀ u ∈ P1_0, (∀ p ∈ wOpsI u, p.2.val = 0 ∨ p.2.val = 1) ∧
      (∀ p ∈ cOpsI u, p.2.val = 0 ∨ p.2.val = 1))
    (hP2_t : ∀ u ∈ P2_0, (∀ p ∈ wOpsI u, p.2.val = 1 ∨ p.2.val = 2) ∧
      (∀ p ∈ cOpsI u, p.2.val = 1 ∨ p.2.val = 2))
    (hP3_t : ∀ u ∈ P3_0, (∀ p ∈ wOpsI u, p.2.val = 2 ∨ p.2.val = 0) ∧
      (∀ p ∈ cOpsI u, p.2.val = 2 ∨ p.2.val = 0))
    (hF0 : (l₁ + l₃ - 1) +
      (wOps0.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
      (cOps0.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
      (∑ u : Fin (M - 1), ((wOpsI u).map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum) +
      (∑ u : Fin (M - 1), ((cOpsI u).map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum) + m0 = t)
    (hF1 : (l₁ + l₂ - 1) +
      (wOps0.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum +
      (cOps0.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum +
      (∑ u : Fin (M - 1), ((wOpsI u).map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum) +
      (∑ u : Fin (M - 1), ((cOpsI u).map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum) + m1 = p)
    (hF2 : (l₂ + l₃ - 1) +
      (wOps0.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum +
      (cOps0.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum +
      (∑ u : Fin (M - 1), ((wOpsI u).map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum) +
      (∑ u : Fin (M - 1), ((cOpsI u).map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum) + m2 = q)
    (hE_eq : m0 + m1 + m2 = b₁ + c₁)
    (hW1 : (P1_0.map (fun u : Fin (M - 1) => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt))).sum ≤ m0 + m1)
    (hW2 : (P2_0.map (fun u : Fin (M - 1) => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt))).sum ≤ m1 + m2)
    (hW3 : (P3_0.map (fun u : Fin (M - 1) => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt))).sum ≤ m2 + m0)
    (hd : d = p + q + t + sr + s5ItemsDS b_cur + s5ItemsDS c_in) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ
        Multiset.replicate (sr + s5ItemsDS b_cur + s5ItemsDS c_in) 1 ∧
      fullCycleType y = s5ItemsWMs b_cur + s5ItemsBExt b_cur + s5ItemsBExt c_in +
        Multiset.replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs c_in + s5ItemsCExt b_cur + s5ItemsCExt c_in +
        Multiset.replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hM2 : 2 ≤ M := by clear * - hM3; omega
  rcases s5_place_sigma_gen hM3 hl1 hl2 hl3 hM_eq js je hjs_ne P1_0 P2_0 P3_0
      hP1l hP2l hP3l hP_ms with
    ⟨σ, ks, ke, P1, P2, P3, hP1len, hP2len, hP3len, hks_ge, hke_ge, hσ_ks, hσ_ke,
      hP1p, hP2p, hP3p, hP_get1, hP_get2, hP_get3, hjs_adj, hje_adj⟩
  let b_fn : Fin M → S5Item := fun i =>
    if hi : i.val = 0 then b_cur[0]'(by clear * - hblen hM3; omega)
    else b_cur[(σ ⟨i.val - 1, by clear * - hi i; omega⟩).val + 1]'(by clear * - hblen; omega)
  let c_fn : Fin M → S5Item := fun j =>
    if hj : j.val = 0 then c_in[0]'(by clear * - hclen hM3; omega)
    else c_in[(σ ⟨j.val - 1, by clear * - hj j; omega⟩).val + 1]'(by clear * - hclen; omega)
  let d_fn : Fin (M - 1) → ℕ := fun u => d_int[(σ u).val]'(by clear * - hdil; omega)
  let dg := s5GenDgMat d_00 d_start d_end ks ke d_fn
  let eb : Fin M → ℕ := fun i =>
    if hi : i.val = 0 then eb0 else eb_int[(σ ⟨i.val - 1, by clear * - hi i; omega⟩).val]'(by clear * - hebl; omega)
  let ec : Fin M → ℕ := fun j =>
    if hj : j.val = 0 then ec0 else ec_int[(σ ⟨j.val - 1, by clear * - hj j; omega⟩).val]'(by clear * - hecl; omega)
  let wOps : Fin M → List (S5Op × Fin 3) := fun i =>
    if hi : i.val = 0 then wOps0 else wOpsI (σ ⟨i.val - 1, by clear * - hi i; omega⟩)
  let cOps : Fin M → List (S5Op × Fin 3) := fun j =>
    if hj : j.val = 0 then cOps0 else cOpsI (σ ⟨j.val - 1, by clear * - hj j; omega⟩)
  have hdg_adj : ∀ i j : Fin M, 0 < dg i j → s5ThetaAdj l₁ l₂ l₃ M i j := by
    intro i j hpos; dsimp only [dg, s5GenDgMat] at hpos
    split_ifs at hpos with h1 h2 h3 h4
    · rcases hd00_ok with hl1_1 | hl2_1 | hl3_1 | h0
      · exact Or.inr (Or.inl ⟨Or.inl hl1_1, h1.1, h1.2⟩)
      · exact Or.inr (Or.inl ⟨Or.inr (Or.inl hl2_1), h1.1, h1.2⟩)
      · exact Or.inr (Or.inl ⟨Or.inr (Or.inr hl3_1), h1.1, h1.2⟩)
      · clear * - hpos h0; omega
    · have hi0 : i = ⟨0, by clear * - hM3; omega⟩ := Fin.ext h2.1
      rw [hi0, h2.2]; exact hjs_adj hpos
    · have hj0 : j = ⟨0, by clear * - hM3; omega⟩ := Fin.ext h3.2
      rw [h3.1, hj0]; exact hje_adj hpos
    · exact Or.inl h4
    · clear * - hpos; omega
  have hbw_eq : ∀ i : Fin M, (if i.val = 0 then 3 else 2) + (∑ j, dg i j) + eb i = (b_fn i).deg := by
    intro i; rw [s5GenDgMat_row d_00 d_start d_end hks_ge hke_ge d_fn i]
    by_cases hi0 : i.val = 0
    · simp only [hi0, ↓reduceDIte, ↓reduceIte, eb, b_fn]; clear * - hb0_eq; omega
    · simp only [hi0, ↓reduceDIte, ↓reduceIte, eb, b_fn, d_fn]
      have hiff : i = ke ↔ (σ ⟨i.val - 1, by clear * - hi0 i; omega⟩).val = je.val := by
        constructor
        · intro heq; subst heq; rw [hσ_ke]
        · intro hval
          have hs : σ ⟨i.val - 1, by clear * - hi0 i; omega⟩ = je := Fin.ext hval
          have h3 : i.val - 1 = (σ.symm je).val :=
            congrArg Fin.val ((σ.symm_apply_apply _).symm.trans (congrArg σ.symm hs))
          have h4 : ke.val - 1 = (σ.symm je).val :=
            congrArg Fin.val (σ.injective (hσ_ke.trans (Equiv.apply_symm_apply σ je).symm))
          exact Fin.ext (by clear * - hi0 hke_ge h3 h4; omega)
      have hpi := (hpt (σ ⟨i.val - 1, by clear * - hi0 i; omega⟩).val (σ _).isLt).1
      by_cases hike : i = ke
      · rw [if_pos hike]; rw [if_pos (hiff.mp hike)] at hpi; clear * - hpi; omega
      · rw [if_neg hike]; rw [if_neg (mt hiff.mpr hike)] at hpi; clear * - hpi; omega
  have hbc_eq : ∀ j : Fin M, (if j.val = 0 then 3 else 2) + (∑ i, dg i j) + ec j = (c_fn j).deg := by
    intro j; rw [s5GenDgMat_col d_00 d_start d_end hks_ge hke_ge d_fn j]
    by_cases hj0 : j.val = 0
    · simp only [hj0, ↓reduceDIte, ↓reduceIte, ec, c_fn]; clear * - hc0_eq; omega
    · simp only [hj0, ↓reduceDIte, ↓reduceIte, ec, c_fn, d_fn]
      have hiff : j = ks ↔ (σ ⟨j.val - 1, by clear * - hj0 j; omega⟩).val = js.val := by
        constructor
        · intro heq; subst heq; rw [hσ_ks]
        · intro hval
          have hs : σ ⟨j.val - 1, by clear * - hj0 j; omega⟩ = js := Fin.ext hval
          have h3 : j.val - 1 = (σ.symm js).val :=
            congrArg Fin.val ((σ.symm_apply_apply _).symm.trans (congrArg σ.symm hs))
          have h4 : ks.val - 1 = (σ.symm js).val :=
            congrArg Fin.val (σ.injective (hσ_ks.trans (Equiv.apply_symm_apply σ js).symm))
          exact Fin.ext (by clear * - hj0 hks_ge h3 h4; omega)
      have hpj := (hpt (σ ⟨j.val - 1, by clear * - hj0 j; omega⟩).val (σ _).isLt).2
      by_cases hjks : j = ks
      · rw [if_pos hjks]; rw [if_pos (hiff.mp hjks)] at hpj; clear * - hpj; omega
      · rw [if_neg hjks]; rw [if_neg (mt hiff.mpr hjks)] at hpj; clear * - hpj; omega
  have hsum_ops : ∀ (f0 : List (S5Op × Fin 3)) (fI : Fin (M - 1) → List (S5Op × Fin 3)) (t0 : Fin 3),
      (∑ i : Fin M, ((if hi : i.val = 0 then f0 else fI (σ ⟨i.val - 1, by clear * - hi i; omega⟩)).map
        (fun z => if z.2 = t0 then s5OpDF z.1 else 0)).sum) =
      (f0.map (fun z => if z.2 = t0 then s5OpDF z.1 else 0)).sum +
      (∑ u : Fin (M - 1), ((fI u).map (fun z => if z.2 = t0 then s5OpDF z.1 else 0)).sum) := by
    intro f0 fI t0
    have hM1 : M = (M - 1) + 1 := by clear * - hM3; omega
    have h1 := Fintype.sum_equiv (finCongr hM1)
      (fun i : Fin M => ((if hi : i.val = 0 then f0 else fI (σ ⟨i.val - 1, by clear * - hi i; omega⟩)).map
        (fun z => if z.2 = t0 then s5OpDF z.1 else 0)).sum)
      (fun i : Fin ((M - 1) + 1) => ((if hi : i.val = 0 then f0 else fI (σ ⟨i.val - 1, by clear * - hi i; omega⟩)).map
        (fun z => if z.2 = t0 then s5OpDF z.1 else 0)).sum) (fun _ => rfl)
    rw [h1, Fin.sum_univ_succ]
    simp only [Fin.val_zero, ↓reduceDIte, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      Nat.add_sub_cancel]
    congr 1
    exact Fintype.sum_equiv σ _ _ (fun _ => rfl)
  have htouch : ∀ (i : Fin M) (hi0 : i.val ≠ 0) (fI : Fin (M - 1) → List (S5Op × Fin 3)),
      (∀ u ∈ P1_0, ∀ p ∈ fI u, p.2.val = 0 ∨ p.2.val = 1) →
      (∀ u ∈ P2_0, ∀ p ∈ fI u, p.2.val = 1 ∨ p.2.val = 2) →
      (∀ u ∈ P3_0, ∀ p ∈ fI u, p.2.val = 2 ∨ p.2.val = 0) →
      ∀ p ∈ fI (σ ⟨i.val - 1, by clear * - hi0 i; omega⟩), s5ThetaTouch l₁ l₂ i p.2 := by
    intro i hi0 fI ht1 ht2 ht3 p hp
    by_cases h1 : i.val < l₁
    · have hget := hP_get1 (i.val - 1) (by clear * - hi0 h1; omega)
      have hmem : σ ⟨i.val - 1, by clear * - hi0 i; omega⟩ ∈ P1_0 := hP1p.mem_iff.mp (hget ▸ List.getElem_mem _)
      exact Or.inr (Or.inl ⟨h1, ht1 _ hmem p hp⟩)
    · by_cases h2 : i.val < l₁ + l₂ - 1
      · have hget := hP_get2 (i.val - l₁) (by clear * - h1 h2; omega)
        have hstep : (⟨l₁ - 1 + (i.val - l₁), by clear * - h1 h2 hM_eq hl1 hl2 hl3; omega⟩ : Fin (M - 1)) =
            ⟨i.val - 1, by clear * - hi0 i; omega⟩ := by
          ext; dsimp only; clear * - h1 hl1; omega
        rw [hstep] at hget
        have hmem : σ ⟨i.val - 1, by clear * - hi0 i; omega⟩ ∈ P2_0 := hP2p.mem_iff.mp (hget ▸ List.getElem_mem _)
        exact Or.inr (Or.inr (Or.inl ⟨by clear * - h1; omega, h2, ht2 _ hmem p hp⟩))
      · have hget := hP_get3 (i.val - (l₁ + l₂ - 1)) (by clear * - h2 i hM_eq hl1 hl2 hl3; omega)
        have hstep : (⟨l₁ + l₂ - 2 + (i.val - (l₁ + l₂ - 1)), by clear * - h2 i hM_eq hl1 hl2 hl3; omega⟩ : Fin (M - 1)) =
            ⟨i.val - 1, by clear * - hi0 i; omega⟩ := by ext; dsimp only; clear * - h2 hl1 hl2; omega
        rw [hstep] at hget
        have hmem : σ ⟨i.val - 1, by clear * - hi0 i; omega⟩ ∈ P3_0 := hP3p.mem_iff.mp (hget ▸ List.getElem_mem _)
        exact Or.inr (Or.inr (Or.inr ⟨by clear * - h2; omega, ht3 _ hmem p hp⟩))
  have hslice_w : ∀ (a k : ℕ) (ha1 : 1 ≤ a) (hak : a + k ≤ M)
      (Q Q0 : List (Fin (M - 1))) (hQl : Q.length = k) (hQp : Q.Perm Q0)
      (hQσ : ∀ r (hr : r < k), σ ⟨a - 1 + r, by clear * - ha1 hak hr; omega⟩ = Q[r]'(by clear * - hQl hr; omega)),
      (∑ i ∈ Finset.univ.filter (fun i : Fin M => a ≤ i.val ∧ i.val < a + k), eb i) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin M => a ≤ j.val ∧ j.val < a + k), ec j) =
      (Q0.map (fun u => eb_int[u.val]'(by clear * - hebl; omega) + ec_int[u.val]'(by clear * - hecl; omega))).sum := by
    intro a k ha1 hak Q Q0 hQl hQp hQσ
    have h1 := s5_hub_slice_sum hM3 ha1 hak eb0 ec0 eb_int ec_int hebl hecl σ Q hQl hQσ
    exact h1.trans (hQp.map _).sum_eq
  have hW1' : (∑ i ∈ Finset.univ.filter (fun i : Fin M => 1 ≤ i.val ∧ i.val < l₁), eb i) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin M => 1 ≤ j.val ∧ j.val < l₁), ec j) ≤ m0 + m1 := by
    have h1 := hslice_w 1 (l₁ - 1) le_rfl (by clear * - hM_eq hl1 hl2 hl3; omega) P1 P1_0 hP1len hP1p (fun r hr => by simpa using hP_get1 r hr)
    rw [show 1 + (l₁ - 1) = l₁ by clear * - hl1; omega] at h1; rw [h1]; exact hW1
  have hW2' : (∑ i ∈ Finset.univ.filter (fun i : Fin M => l₁ ≤ i.val ∧ i.val < l₁ + l₂ - 1), eb i) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin M => l₁ ≤ j.val ∧ j.val < l₁ + l₂ - 1), ec j) ≤ m1 + m2 := by
    have h1 := hslice_w l₁ (l₂ - 1) hl1 (by clear * - hM_eq hl1 hl2 hl3; omega) P2 P2_0 hP2len hP2p hP_get2
    rw [show l₁ + (l₂ - 1) = l₁ + l₂ - 1 by clear * - hl1 hl2; omega] at h1; rw [h1]; exact hW2
  have hW3' : (∑ i ∈ Finset.univ.filter (fun i : Fin M => l₁ + l₂ - 1 ≤ i.val), eb i) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin M => l₁ + l₂ - 1 ≤ j.val), ec j) ≤ m2 + m0 := by
    have hfilt : Finset.univ.filter (fun i : Fin M => l₁ + l₂ - 1 ≤ i.val) =
        Finset.univ.filter (fun i : Fin M => l₁ + l₂ - 1 ≤ i.val ∧ i.val < (l₁ + l₂ - 1) + (l₃ - 1)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => ⟨h, by have := i.isLt; clear * - hM_eq hl1 hl2 hl3 this; omega⟩, And.left⟩
    rw [hfilt]
    have h1 := hslice_w (l₁ + l₂ - 1) (l₃ - 1) (by clear * - hl1 hl2; omega) (by clear * - hM_eq hl1 hl2 hl3; omega) P3 P3_0 hP3len hP3p
      (fun r hr => by simpa [show l₁ + l₂ - 1 - 1 = l₁ + l₂ - 2 by clear * - hl1 hl2; omega] using hP_get3 r hr)
    rw [h1]; exact hW3
  exact s5_originA1_hub_apply_theta_aux hl1 hl2 hl3 hM_eq b_cur c_in b_fn c_fn
    (fun i => by dsimp only [b_fn]; split_ifs <;> exact hb_all _ (List.getElem_mem _))
    (fun j => by dsimp only [c_fn]; split_ifs <;> exact hc_all _ (List.getElem_mem _))
    dg hdg_adj eb ec hbw_eq hbc_eq wOps cOps
    (fun i => by dsimp only [wOps, b_fn]; split_ifs with hi0; exact hw0_map; exact hwI_map _)
    (fun j => by dsimp only [cOps, c_fn]; split_ifs with hj0; exact hc0_map; exact hcI_map _)
    (fun i op hop => by
      dsimp only [wOps] at hop; by_cases hi0 : i.val = 0
      · exact Or.inl hi0
      · rw [dif_neg hi0] at hop
        exact htouch i hi0 wOpsI (fun u hu => (hP1_t u hu).1) (fun u hu => (hP2_t u hu).1)
          (fun u hu => (hP3_t u hu).1) op hop)
    (fun j op hop => by
      dsimp only [cOps] at hop; by_cases hj0 : j.val = 0
      · exact Or.inl hj0
      · rw [dif_neg hj0] at hop
        exact htouch j hj0 cOpsI (fun u hu => (hP1_t u hu).2) (fun u hu => (hP2_t u hu).2)
          (fun u hu => (hP3_t u hu).2) op hop)
    (by dsimp only [wOps, cOps]; rw [hsum_ops wOps0 wOpsI 0, hsum_ops cOps0 cOpsI 0]; clear * - hF0; omega)
    (by dsimp only [wOps, cOps]; rw [hsum_ops wOps0 wOpsI 1, hsum_ops cOps0 cOpsI 1]; clear * - hF1; omega)
    (by dsimp only [wOps, cOps]; rw [hsum_ops wOps0 wOpsI 2, hsum_ops cOps0 cOpsI 2]; clear * - hF2; omega)
    hE_eq
    (by rw [s5GenDgMat_tot hM2 d_00 d_start d_end hks_ge hke_ge d_fn,
          show (∑ u : Fin (M - 1), d_fn u) = d_int.sum from s5_hub_perm_sum d_int hdil σ, hd_tot])
    (by dsimp only [eb]; rw [s5_hub_sum_0_tail hM2 eb0 eb_int hebl σ, heb_tot])
    (by dsimp only [ec]; rw [s5_hub_sum_0_tail hM2 ec0 ec_int hecl σ, hec_tot])
    hW1' hW2' hW3'
    (s5_perm_items_recombine hM2 b_cur hblen σ S5Item.ds).2
    (s5_perm_items_recombine hM2 c_in hclen σ S5Item.ds).2
    (s5_perm_items_recombine hM2 b_cur hblen σ (fun it => it.deg + it.dbw)).1
    (s5_perm_items_recombine hM2 c_in hclen σ (fun it => it.deg + it.dbc)).1
    (s5_perm_items_recombine hM2 b_cur hblen σ S5Item.bExt).2
    (s5_perm_items_recombine hM2 c_in hclen σ S5Item.bExt).2
    (s5_perm_items_recombine hM2 b_cur hblen σ S5Item.cExt).2
    (s5_perm_items_recombine hM2 c_in hclen σ S5Item.cExt).2
    hd


/-! ##### Section 5.5b: Origin A1 `D = 0` Generalized Finisher and `M = t` Universal Finisher -/


private def s5GreedyTakeIdx {α : Type*} (cost : α → ℕ) (cap : ℕ) :
    List α → ℕ → List α × List α
  | [], _ => ([], [])
  | x :: rest, s =>
    if s + cost x ≤ cap then
      let r := s5GreedyTakeIdx cost cap rest (s + cost x)
      (x :: r.1, r.2)
    else
      let r := s5GreedyTakeIdx cost cap rest s
      (r.1, x :: r.2)


private lemma s5GreedyTakeIdx_props {α : Type*} (cost : α → ℕ) (cap : ℕ) :
    ∀ (L : List α) (s : ℕ), s ≤ cap →
      let r := s5GreedyTakeIdx cost cap L s
      (r.1 : Multiset α) + (r.2 : Multiset α) = (L : Multiset α) ∧
      s + (r.1.map cost).sum ≤ cap ∧
      (∀ x ∈ r.2, cap < s + (r.1.map cost).sum + cost x) := by
  intro L
  induction L with
  | nil => intro s hs; simp [s5GreedyTakeIdx, hs]
  | cons a rest ih =>
    intro s hs
    simp only [s5GreedyTakeIdx]
    split_ifs with hfit
    · rcases ih (s + cost a) hfit with ⟨hms, hsum, hrej⟩
      refine ⟨?_, ?_, ?_⟩
      · simp only [← Multiset.cons_coe, Multiset.cons_add, hms]
      · simp only [List.map_cons, List.sum_cons]; omega
      · intro x hx
        have := hrej x hx
        simp only [List.map_cons, List.sum_cons]; omega
    · rcases ih s hs with ⟨hms, hsum, hrej⟩
      refine ⟨?_, hsum, ?_⟩
      · simp only [← Multiset.cons_coe, Multiset.add_cons, hms]
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · omega
        · exact hrej x hx'


private def s5InsertBy {α : Type*} (f : α → ℕ) (x : α) : List α → List α
  | [] => [x]
  | hd :: tl => if f x ≥ f hd then x :: hd :: tl else hd :: s5InsertBy f x tl


private def s5SortBy {α : Type*} (f : α → ℕ) : List α → List α
  | [] => []
  | x :: rest => s5InsertBy f x (s5SortBy f rest)


private lemma s5InsertBy_props {α : Type*} (f : α → ℕ) (x : α) (L : List α)
    (hpw : List.Pairwise (fun a b => f a ≥ f b) L) :
    ((s5InsertBy f x L : Multiset α) = x ::ₘ (L : Multiset α)) ∧
    List.Pairwise (fun a b => f a ≥ f b) (s5InsertBy f x L) := by
  induction L with
  | nil => simp [s5InsertBy]
  | cons hd tl ih =>
    rcases ih (List.pairwise_cons.mp hpw).2 with ⟨hms, hpw'⟩
    have hhd := (List.pairwise_cons.mp hpw).1
    simp only [s5InsertBy]
    split_ifs with h
    · refine ⟨by simp, List.pairwise_cons.mpr ⟨?_, hpw⟩⟩
      intro z hz; rcases List.mem_cons.mp hz with rfl | hzt
      · omega
      · have := hhd z hzt; omega
    · refine ⟨by simp only [← Multiset.cons_coe, hms, Multiset.cons_swap],
        List.pairwise_cons.mpr ⟨?_, hpw'⟩⟩
      intro z hz
      have hm : z ∈ (s5InsertBy f x tl : Multiset α) := Multiset.mem_coe.mpr hz
      rw [hms] at hm
      rcases Multiset.mem_cons.mp hm with rfl | hzt
      · omega
      · exact hhd z (Multiset.mem_coe.mp hzt)


private lemma s5SortBy_props {α : Type*} (f : α → ℕ) (L : List α) :
    ((s5SortBy f L : Multiset α) = (L : Multiset α)) ∧
    List.Pairwise (fun a b => f a ≥ f b) (s5SortBy f L) := by
  induction L with
  | nil => simp [s5SortBy]
  | cons x rest ih =>
    rcases s5InsertBy_props f x (s5SortBy f rest) ih.2 with ⟨hms, hpw⟩
    exact ⟨by simp only [s5SortBy, hms, ih.1, Multiset.cons_coe], hpw⟩


private lemma s5_originA1_Mt_even_all1 {d M sr b₁ c₁ d_start d_end eb0 ec0 : ℕ}
    (hM4 : 4 ≤ M) (hMeven : M % 2 = 0) (_hb1 : 1 ≤ b₁) (_hc1 : 1 ≤ c₁)
    (b_cur c_in : List S5Item) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hc_all : ∀ it ∈ c_in, it.valid false)
    (js je : Fin (M - 1)) (d_int eb_int ec_int : List ℕ)
    (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1)
    (hd_tot : 0 + d_start + d_end + d_int.sum = sr)
    (hb0_eq : 3 + 0 + d_start + eb0 = (b_cur[0]'(by omega)).deg)
    (hc0_eq : 3 + 0 + d_end + ec0 = (c_in[0]'(by omega)).deg)
    (hpt : ∀ i (hi : i < M - 1),
      2 + d_int[i]'(by omega) + (if i = je.val then d_end else 0) + eb_int[i]'(by omega) =
        (b_cur[i + 1]'(by omega)).deg ∧
      2 + d_int[i]'(by omega) + (if i = js.val then d_start else 0) + ec_int[i]'(by omega) =
        (c_in[i + 1]'(by omega)).deg)
    (heb_tot : eb0 + eb_int.sum = c₁) (hec_tot : ec0 + ec_int.sum = b₁)
    (hjs_ne : 0 < d_start → 0 < d_end → js ≠ je)
    (hO0 : (b_cur[0]'(by omega)).dF + (c_in[0]'(by omega)).dF = 0)
    (hW0 : eb0 + ec0 = 0)
    (hunit : ∀ u : Fin (M - 1), (b_cur[u.val + 1]'(by clear * - hblen; omega)).dF +
      (c_in[u.val + 1]'(by clear * - hclen; omega)).dF + eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt) = 1)
    (hd : d = M + M + M + sr + s5ItemsDS b_cur + s5ItemsDS c_in) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = M ::ₘ M ::ₘ M ::ₘ
        Multiset.replicate (sr + s5ItemsDS b_cur + s5ItemsDS c_in) 1 ∧
      fullCycleType y = s5ItemsWMs b_cur + s5ItemsBExt b_cur + s5ItemsBExt c_in +
        Multiset.replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs c_in + s5ItemsCExt b_cur + s5ItemsCExt c_in +
        Multiset.replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let R := List.finRange (M - 1)
  have hRlen : R.length = M - 1 := List.length_finRange
  let k := M / 2 - 1
  have hk1 : 1 ≤ k := by omega
  have hM_split : k + 1 + k = M - 1 := by omega
  let P1 := R.take k
  let u2 : Fin (M - 1) := R[k]'(by omega)
  let P3 := R.drop (k + 1)
  have hP1l : P1.length = k := by simp [P1, hRlen]; omega
  have hP3l : P3.length = k := by simp [P3, hRlen]; omega
  have hR_eq : P1 ++ [u2] ++ P3 = R := by
    have h1 : R.drop k = u2 :: P3 := List.drop_eq_getElem_cons (by omega)
    rw [List.append_assoc, List.singleton_append, ← h1, List.take_append_drop]
  have hPms : (P1 : Multiset (Fin (M - 1))) + ([u2] : Multiset (Fin (M - 1))) +
      (P3 : Multiset (Fin (M - 1))) = (R : Multiset (Fin (M - 1))) := by
    rw [Multiset.coe_add, Multiset.coe_add, hR_eq]
  have hP1_ne : P1 ≠ [] := by intro h; rw [h] at hP1l; simp at hP1l; omega
  let u1 : Fin (M - 1) := P1[0]'(by omega)
  have hu1_mem : u1 ∈ P1 := List.getElem_mem _
  have hP1_nd : (P1 ++ [u2] ++ P3).Nodup := hR_eq ▸ List.nodup_finRange _
  have hdisj12 : ∀ u ∈ P1, u ≠ u2 := fun u hu heq => by
    subst heq
    have hnd := (List.nodup_append.mp (List.nodup_append.mp hP1_nd).1).2.2
    exact hnd u2 hu u2 (by simp) rfl
  have hdisj13 : ∀ u ∈ P1, u ∉ P3 := fun u hu h3 => by
    have hnd := (List.nodup_append.mp hP1_nd).2.2
    exact hnd u (List.mem_append_left _ hu) u h3 rfl
  have hdisj23 : u2 ∉ P3 := fun h3 => by
    have hnd := (List.nodup_append.mp hP1_nd).2.2
    exact hnd u2 (List.mem_append_right _ (by simp)) u2 h3 rfl
  let faceOf : Fin (M - 1) → Fin 3 := fun u =>
    if u = u1 then 0 else if u ∈ P1 then 1 else if u = u2 then 1 else 2
  let wOpsI : Fin (M - 1) → List (S5Op × Fin 3) := fun u =>
    (b_cur[u.val + 1]'(by omega)).ops.map (fun op => (op, faceOf u))
  let cOpsI : Fin (M - 1) → List (S5Op × Fin 3) := fun u =>
    (c_in[u.val + 1]'(by omega)).ops.map (fun op => (op, faceOf u))
  have hsum_op_all : ∀ (u : Fin (M - 1)) (f : Fin 3),
      ((wOpsI u).map (fun z => if z.2 = f then s5OpDF z.1 else 0)).sum +
      ((cOpsI u).map (fun z => if z.2 = f then s5OpDF z.1 else 0)).sum =
      if faceOf u = f then (b_cur[u.val + 1]'(by omega)).dF + (c_in[u.val + 1]'(by omega)).dF else 0 := by
    intro u f
    have hmap : ∀ (L : List S5Op) (t0 : Fin 3),
        ((L.map (fun op => (op, t0))).map (fun z => if z.2 = f then s5OpDF z.1 else 0)).sum =
        if t0 = f then s5OpsDF L else 0 := by
      intro L t0; induction L with
      | nil => simp [s5OpsDF]
      | cons op r ih => simp only [List.map_cons, List.sum_cons, s5OpsDF, ih]; split_ifs <;> omega
    dsimp only [wOpsI, cOpsI, S5Item.dF]; rw [hmap, hmap]; split_ifs <;> omega
  let O : Fin (M - 1) → ℕ := fun u => (b_cur[u.val + 1]'(by omega)).dF + (c_in[u.val + 1]'(by omega)).dF
  let W : Fin (M - 1) → ℕ := fun u => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)
  have hOW1 : ∀ u : Fin (M - 1), O u + W u = 1 := fun u => by
    have := hunit u; dsimp only [O, W]; omega
  let m0 := W u1
  let m1 := ((P1.tail ++ [u2]).map W).sum
  let m2 := (P3.map W).sum
  have hP1_cons : P1 = u1 :: P1.tail := by
    have hhead : P1.head hP1_ne = u1 := List.head_eq_getElem hP1_ne
    rw [← hhead, List.cons_head_tail hP1_ne]
  have hW_tot : m0 + m1 + m2 = b₁ + c₁ := by
    have h1 : m0 + m1 + m2 = (R.map W).sum := by
      rw [← hR_eq, hP1_cons]; dsimp only [m0, m1, m2]
      simp [List.map_append, List.sum_append]; omega
    have h2 : (R.map W).sum = eb_int.sum + ec_int.sum := by
      have ha : (R.map (fun u : Fin (M - 1) => eb_int[u.val]'(by omega))).sum = eb_int.sum := by
        conv_rhs => rw [← List.ofFn_getElem (xs := eb_int)]
        congr 1; apply List.ext_getElem (by simp [hebl, R]); intro i hi _; simp [R]
      have hb : (R.map (fun u : Fin (M - 1) => ec_int[u.val]'(by omega))).sum = ec_int.sum := by
        conv_rhs => rw [← List.ofFn_getElem (xs := ec_int)]
        congr 1; apply List.ext_getElem (by simp [hecl, R]); intro i hi _; simp [R]
      have hadd : ∀ (l : List (Fin (M - 1))) (f g : Fin (M - 1) → ℕ),
          (l.map (fun u => f u + g u)).sum = (l.map f).sum + (l.map g).sum := by
        intro l f g; induction l with | nil => simp | cons a r ih => simp [ih]; omega
      rw [show (R.map W).sum = _ from hadd R _ _, ha, hb]
    rw [h1, h2]; omega
  have hsum_face : ∀ f : Fin 3,
      (∑ u : Fin (M - 1), ((wOpsI u).map (fun z => if z.2 = f then s5OpDF z.1 else 0)).sum) +
      (∑ u : Fin (M - 1), ((cOpsI u).map (fun z => if z.2 = f then s5OpDF z.1 else 0)).sum) =
      (R.map (fun u => if faceOf u = f then O u else 0)).sum := by
    intro f
    rw [← Finset.sum_add_distrib]
    have h1 : (∑ u : Fin (M - 1),
        (((wOpsI u).map (fun z => if z.2 = f then s5OpDF z.1 else 0)).sum +
         ((cOpsI u).map (fun z => if z.2 = f then s5OpDF z.1 else 0)).sum)) =
        ∑ u : Fin (M - 1), (if faceOf u = f then O u else 0) :=
      Finset.sum_congr rfl (fun u _ => hsum_op_all u f)
    rw [h1, ← List.sum_ofFn]; congr 1
    apply List.ext_getElem (by simp [R]); intro i hi _; simp [R]
  have hP1_tl_ne : ∀ u ∈ P1.tail, u ≠ u1 := fun u hu heq => by
    subst heq
    have hnd1 : P1.Nodup := (List.nodup_append.mp (List.nodup_append.mp hP1_nd).1).1
    rw [hP1_cons] at hnd1; exact (List.nodup_cons.mp hnd1).1 hu
  have hface_P1_tl : ∀ u ∈ P1.tail, faceOf u = 1 := fun u hu => by
    dsimp only [faceOf]; rw [if_neg (hP1_tl_ne u hu), if_pos (by rw [hP1_cons]; exact List.mem_cons_of_mem _ hu)]
  have hface_u2 : faceOf u2 = 1 := by
    dsimp only [faceOf]
    rw [if_neg (Ne.symm (hdisj12 u1 hu1_mem)), if_neg (fun h => hdisj12 u2 h rfl), if_pos rfl]
  have hface_P3 : ∀ u ∈ P3, faceOf u = 2 := fun u hu => by
    have h1 : u ≠ u1 := fun h => hdisj13 u1 hu1_mem (h ▸ hu)
    have h2 : u ∉ P1 := fun h => hdisj13 u h hu
    have h3 : u ≠ u2 := fun h => hdisj23 (h ▸ hu)
    simp [faceOf, h1, h2, h3]
  have hF0_op : (R.map (fun u => if faceOf u = 0 then O u else 0)).sum = O u1 := by
    rw [← hR_eq, hP1_cons]
    simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero]
    have h0 : faceOf u1 = 0 := by simp [faceOf]
    have hz1 : (P1.tail.map (fun u => if faceOf u = 0 then O u else 0)).sum = 0 :=
      List.sum_eq_zero (fun x hx => by
        rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩; rw [hface_P1_tl u hu]; simp)
    have hz3 : (P3.map (fun u => if faceOf u = 0 then O u else 0)).sum = 0 :=
      List.sum_eq_zero (fun x hx => by
        rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩; rw [hface_P3 u hu]; simp)
    rw [h0, hface_u2, hz1, hz3]; simp
  have hF1_op : (R.map (fun u => if faceOf u = 1 then O u else 0)).sum = ((P1.tail ++ [u2]).map O).sum := by
    rw [← hR_eq, hP1_cons]
    simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero]
    have h0 : faceOf u1 = 0 := by simp [faceOf]
    have hm1 : P1.tail.map (fun u => if faceOf u = 1 then O u else 0) = P1.tail.map O :=
      List.map_congr_left (fun u hu => by rw [hface_P1_tl u hu]; simp)
    have hz3 : (P3.map (fun u => if faceOf u = 1 then O u else 0)).sum = 0 :=
      List.sum_eq_zero (fun x hx => by
        rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩; rw [hface_P3 u hu]; simp)
    rw [h0, hface_u2, hm1, hz3]; simp
  have hF2_op : (R.map (fun u => if faceOf u = 2 then O u else 0)).sum = (P3.map O).sum := by
    rw [← hR_eq, hP1_cons]
    simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero]
    have h0 : faceOf u1 = 0 := by simp [faceOf]
    have hz1 : (P1.tail.map (fun u => if faceOf u = 2 then O u else 0)).sum = 0 :=
      List.sum_eq_zero (fun x hx => by
        rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩; rw [hface_P1_tl u hu]; simp)
    have hm3 : P3.map (fun u => if faceOf u = 2 then O u else 0) = P3.map O :=
      List.map_congr_left (fun u hu => by rw [hface_P3 u hu]; simp)
    rw [h0, hface_u2, hz1, hm3]; simp
  have hsum_OW : ∀ L : List (Fin (M - 1)), (L.map O).sum + (L.map W).sum = L.length := by
    intro L; induction L with
    | nil => simp
    | cons u r ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; have := hOW1 u; omega
  have hb0_ops : (b_cur[0]'(by omega)).ops = [] := by
    cases h : (b_cur[0]'(by omega)).ops with
    | nil => rfl
    | cons op r =>
      exfalso
      have hv : s5OpValid op := by
        have := (hb_all (b_cur[0]'(by omega)) (List.getElem_mem _)).2
        rw [h] at this; exact this.2.1
      have hpos : 1 ≤ s5OpDF op := by
        cases op with
        | partC y k => simp [s5OpValid] at hv; simp [s5OpDF]; omega
        | loop12 _ => simp [s5OpDF]; omega
        | pairW _ _ _ _ => simp [s5OpDF]; omega
        | attachC _ _ => simp [s5OpDF]
        | pairC _ _ _ _ => simp [s5OpDF]; omega
        | attachW _ _ => simp [s5OpDF]
        | b2c1 _ => simp [s5OpDF]; omega
      have h0 : (b_cur[0]'(by omega)).dF = 0 := by omega
      simp [S5Item.dF, h, s5OpsDF] at h0; omega
  have hc0_ops : (c_in[0]'(by omega)).ops = [] := by
    cases h : (c_in[0]'(by omega)).ops with
    | nil => rfl
    | cons op r =>
      exfalso
      have hv : s5OpValid op := by
        have := (hc_all (c_in[0]'(by omega)) (List.getElem_mem _)).2
        rw [h] at this; exact this.2.1
      have hpos : 1 ≤ s5OpDF op := by
        cases op with
        | partC y k => simp [s5OpValid] at hv; simp [s5OpDF]; omega
        | loop12 _ => simp [s5OpDF]; omega
        | pairW _ _ _ _ => simp [s5OpDF]; omega
        | attachC _ _ => simp [s5OpDF]
        | pairC _ _ _ _ => simp [s5OpDF]; omega
        | attachW _ _ => simp [s5OpDF]
        | b2c1 _ => simp [s5OpDF]; omega
      have h0 : (c_in[0]'(by omega)).dF = 0 := by omega
      simp [S5Item.dF, h, s5OpsDF] at h0; omega
  exact s5_originA1_apply_theta (l₁ := k + 1) (l₂ := 2) (l₃ := k + 1)
    (m0 := m0) (m1 := m1) (m2 := m2) (d_00 := 0)
    (by omega) (by omega) (by decide) (by omega) (by omega) (Or.inr (Or.inr (Or.inr rfl)))
    b_cur c_in hblen hclen hb_all hc_all [] [] (by simp [hb0_ops]) (by simp [hc0_ops])
    wOpsI cOpsI (fun u => by simp [wOpsI, Function.comp_def]) (fun u => by simp [cOpsI, Function.comp_def])
    js je d_int eb_int ec_int hdil hebl hecl hd_tot hb0_eq hc0_eq hpt heb_tot hec_tot hjs_ne
    P1 [u2] P3 (by omega) rfl (by omega) hPms
    (fun u hu => by
      have hval : (faceOf u).val = 0 ∨ (faceOf u).val = 1 := by
        dsimp only [faceOf]; by_cases h1 : u = u1 <;> simp [h1, hu]
      exact ⟨fun p hp => by rcases List.mem_map.mp hp with ⟨_, _, rfl⟩; exact hval,
             fun p hp => by rcases List.mem_map.mp hp with ⟨_, _, rfl⟩; exact hval⟩)
    (fun u hu => by
      simp at hu; subst hu
      constructor <;> (intro p hp; rcases List.mem_map.mp hp with ⟨_, _, rfl⟩; rw [hface_u2]; exact Or.inl rfl))
    (fun u hu => by
      constructor <;> (intro p hp; rcases List.mem_map.mp hp with ⟨_, _, rfl⟩; rw [hface_P3 u hu]; exact Or.inl rfl))
    (by simp only [List.map_nil, List.sum_nil, add_zero]
        have h1 := hsum_face 0; rw [hF0_op] at h1
        have h2 := hOW1 u1; dsimp only [m0]; omega)
    (by simp only [List.map_nil, List.sum_nil, add_zero]
        have h1 := hsum_face 1; rw [hF1_op] at h1
        have h2 := hsum_OW (P1.tail ++ [u2])
        have hlen : (P1.tail ++ [u2]).length = k := by simp [List.length_tail, hP1l]; omega
        dsimp only [m1]; omega)
    (by simp only [List.map_nil, List.sum_nil, add_zero]
        have h1 := hsum_face 2; rw [hF2_op] at h1
        have h2 := hsum_OW P3; dsimp only [m2]; omega)
    hW_tot
    (by rw [hP1_cons]; dsimp only [m0, m1]; simp [List.map_append, List.sum_append, W])
    (by dsimp only [m1]; simp [List.map_append, List.sum_append, W]; omega)
    (by dsimp only [m2]; simp [W])
    hd


private lemma s5_originA1_Mt_fit_branch {d M p q sr b₁ c₁ d_00 d_start d_end eb0 ec0 : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (_hq3 : 3 ≤ q)
    (b_cur c_in : List S5Item) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hc_all : ∀ it ∈ c_in, it.valid false)
    (js je : Fin (M - 1)) (d_int eb_int ec_int : List ℕ)
    (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1)
    (hd_tot : d_00 + d_start + d_end + d_int.sum = sr)
    (hb0_eq : 3 + d_00 + d_start + eb0 = (b_cur[0]'(by clear * - hblen hM3; omega)).deg)
    (hc0_eq : 3 + d_00 + d_end + ec0 = (c_in[0]'(by clear * - hclen hM3; omega)).deg)
    (hpt : ∀ i (hi : i < M - 1),
      2 + d_int[i]'(by omega) + (if i = je.val then d_end else 0) + eb_int[i]'(by omega) =
        (b_cur[i + 1]'(by omega)).deg ∧
      2 + d_int[i]'(by omega) + (if i = js.val then d_start else 0) + ec_int[i]'(by omega) =
        (c_in[i + 1]'(by omega)).deg)
    (heb_tot : eb0 + eb_int.sum = c₁) (hec_tot : ec0 + ec_int.sum = b₁)
    (hjs_ne : 0 < d_start → 0 < d_end → js ≠ je)
    (hsum_f : p + q + M = (2 * M + 1) + s5ItemsDF b_cur + s5ItemsDF c_in + b₁ + c₁)
    (hW_split : (eb0 + ec0) + ((List.finRange (M - 1)).map (fun u : Fin (M - 1) =>
      eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt))).sum = b₁ + c₁)
    (P1_nt P3_nt cl : List (Fin (M - 1)))
    (hpart : (P1_nt : Multiset (Fin (M - 1))) + (P3_nt : Multiset (Fin (M - 1))) +
      (cl : Multiset (Fin (M - 1))) = (List.finRange (M - 1) : Multiset (Fin (M - 1))))
    (hcl_z : ∀ u ∈ cl, (b_cur[u.val + 1]'(by clear * - hblen; omega)).dF + (c_in[u.val + 1]'(by clear * - hclen; omega)).dF +
      (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) = 0)
    (hP1_le : (P1_nt.map (fun u : Fin (M - 1) => 1 + ((b_cur[u.val + 1]'(by clear * - hblen; omega)).dF +
      (c_in[u.val + 1]'(by clear * - hclen; omega)).dF) + (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)))).sum ≤ p - 1)
    (hP13_sum : (P1_nt.map (fun u : Fin (M - 1) => 1 + ((b_cur[u.val + 1]'(by clear * - hblen; omega)).dF +
      (c_in[u.val + 1]'(by clear * - hclen; omega)).dF) + (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)))).sum +
      (P3_nt.map (fun u : Fin (M - 1) => 1 + ((b_cur[u.val + 1]'(by clear * - hblen; omega)).dF +
      (c_in[u.val + 1]'(by clear * - hclen; omega)).dF) + (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)))).sum =
      (P1_nt.length + P3_nt.length) +
      (s5ItemsDF b_cur + s5ItemsDF c_in - ((b_cur[0]'(by clear * - hblen hM3; omega)).dF + (c_in[0]'(by clear * - hclen hM3; omega)).dF)) +
      (b₁ + c₁ - (eb0 + ec0)))
    (hO0_le : (b_cur[0]'(by clear * - hblen hM3; omega)).dF + (c_in[0]'(by clear * - hclen hM3; omega)).dF ≤ s5ItemsDF b_cur + s5ItemsDF c_in)
    (hW0_le : eb0 + ec0 ≤ b₁ + c₁)
    (hfit_all : p - 1 ≤ (P1_nt.map (fun u : Fin (M - 1) => 1 + ((b_cur[u.val + 1]'(by clear * - hblen; omega)).dF +
      (c_in[u.val + 1]'(by clear * - hclen; omega)).dF) + (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)))).sum +
      (eb0 + ec0) + cl.length)
    (hd : d = p + q + M + sr + s5ItemsDS b_cur + s5ItemsDS c_in) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = M ::ₘ p ::ₘ q ::ₘ
        Multiset.replicate (sr + s5ItemsDS b_cur + s5ItemsDS c_in) 1 ∧
      fullCycleType y = s5ItemsWMs b_cur + s5ItemsBExt b_cur + s5ItemsBExt c_in +
        Multiset.replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs c_in + s5ItemsCExt b_cur + s5ItemsCExt c_in +
        Multiset.replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let O : Fin (M - 1) → ℕ := fun u => (b_cur[u.val + 1]'(by omega)).dF + (c_in[u.val + 1]'(by omega)).dF
  let W : Fin (M - 1) → ℕ := fun u => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)
  let cost : Fin (M - 1) → ℕ := fun u => 1 + O u + W u
  change (eb0 + ec0) + ((List.finRange (M - 1)).map W).sum = b₁ + c₁ at hW_split
  change (P1_nt.map cost).sum ≤ p - 1 at hP1_le
  change (P1_nt.map cost).sum + (P3_nt.map cost).sum = _ at hP13_sum
  change p - 1 ≤ (P1_nt.map cost).sum + (eb0 + ec0) + cl.length at hfit_all
  let n1 := min cl.length ((p - 1) - (P1_nt.map cost).sum)
  let cl1 := cl.take n1
  let cl3 := cl.drop n1
  let P1 := P1_nt ++ cl1
  let P3 := P3_nt ++ cl3
  have hPms : (P1 : Multiset (Fin (M - 1))) + (P3 : Multiset (Fin (M - 1))) =
      (List.finRange (M - 1) : Multiset (Fin (M - 1))) := by
    have hcl_sp : (cl1 : Multiset (Fin (M - 1))) + (cl3 : Multiset (Fin (M - 1))) =
        (cl : Multiset (Fin (M - 1))) := by
      rw [Multiset.coe_add, List.take_append_drop]
    dsimp only [P1, P3]
    rw [← Multiset.coe_add, ← Multiset.coe_add]
    calc (P1_nt : Multiset (Fin (M - 1))) + (cl1 : Multiset (Fin (M - 1))) +
          ((P3_nt : Multiset (Fin (M - 1))) + (cl3 : Multiset (Fin (M - 1))))
        = (P1_nt : Multiset (Fin (M - 1))) + (P3_nt : Multiset (Fin (M - 1))) +
          ((cl1 : Multiset (Fin (M - 1))) + (cl3 : Multiset (Fin (M - 1)))) := by abel
      _ = (List.finRange (M - 1) : Multiset (Fin (M - 1))) := by rw [hcl_sp]; exact hpart
  have hP1_nd : (P1 ++ P3).Nodup :=
    (Multiset.coe_eq_coe.mp ((Multiset.coe_add P1 P3).symm.trans hPms)).nodup_iff.mpr (List.nodup_finRange _)
  have hdisj : ∀ u ∈ P1, u ∉ P3 := fun u hu h3 => (List.nodup_append.mp hP1_nd).2.2 u hu u h3 rfl
  let wOps0 := (b_cur[0]'(by omega)).ops.map (fun op => (op, (2 : Fin 3)))
  let cOps0 := (c_in[0]'(by omega)).ops.map (fun op => (op, (2 : Fin 3)))
  let wOpsI : Fin (M - 1) → List (S5Op × Fin 3) := fun u =>
    (b_cur[u.val + 1]'(by omega)).ops.map (fun op => (op, if u ∈ P1 then (1 : Fin 3) else 2))
  let cOpsI : Fin (M - 1) → List (S5Op × Fin 3) := fun u =>
    (c_in[u.val + 1]'(by omega)).ops.map (fun op => (op, if u ∈ P1 then (1 : Fin 3) else 2))
  have hmap_op : ∀ (L : List S5Op) (t0 f : Fin 3),
      ((L.map (fun op => (op, t0))).map (fun z => if z.2 = f then s5OpDF z.1 else 0)).sum =
      if t0 = f then s5OpsDF L else 0 := by
    intro L t0 f; induction L with
    | nil => simp [s5OpsDF]
    | cons op r ih => simp only [List.map_cons, List.sum_cons, s5OpsDF, ih]; split_ifs <;> omega
  have hP1_len_eq : P1.length = P1_nt.length + n1 := by simp [P1, cl1, List.length_take]; omega
  have hP3_len_eq : P3.length = P3_nt.length + (cl.length - n1) := by simp [P3, cl3, List.length_drop]
  have hcl_z_fn : ∀ L : List (Fin (M - 1)), (∀ u ∈ L, u ∈ cl) → (L.map O).sum = 0 ∧ (L.map W).sum = 0 := by
    intro L hL; constructor <;>
      (apply List.sum_eq_zero; intro x hx; rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
       have := hcl_z u (hL u hu); dsimp only [O, W]; clear * - this; omega)
  have hcl1_z := hcl_z_fn cl1 (fun u hu => List.mem_of_mem_take hu)
  have hcl3_z := hcl_z_fn cl3 (fun u hu => List.mem_of_mem_drop hu)
  have hcost_eq : ∀ L : List (Fin (M - 1)), (L.map cost).sum = L.length + (L.map O).sum + (L.map W).sum := by
    intro L; induction L with | nil => simp | cons a r ih => simp [cost, ih]; omega
  have hcost_P1 := hcost_eq P1_nt
  have hcost_P3 := hcost_eq P3_nt
  have hP1_O : (P1.map O).sum = (P1_nt.map O).sum := by simp [P1, hcl1_z.1]
  have hP1_W : (P1.map W).sum = (P1_nt.map W).sum := by simp [P1, hcl1_z.2]
  have hP3_O : (P3.map O).sum = (P3_nt.map O).sum := by simp [P3, hcl3_z.1]
  have hP3_W : (P3.map W).sum = (P3_nt.map W).sum := by simp [P3, hcl3_z.2]
  let m1 := (p - 1) - P1.length - (P1.map O).sum
  let m2 := (b₁ + c₁) - m1
  have hP13_len : P1.length + P3.length = M - 1 := by
    have := congrArg Multiset.card hPms; simp at this; clear * - this; omega
  have hF_sum_I : ∀ f : Fin 3,
      (∑ u : Fin (M - 1), ((wOpsI u).map (fun z => if z.2 = f then s5OpDF z.1 else 0)).sum) +
      (∑ u : Fin (M - 1), ((cOpsI u).map (fun z => if z.2 = f then s5OpDF z.1 else 0)).sum) =
      ((P1 ++ P3).map (fun u => if (if u ∈ P1 then (1 : Fin 3) else 2) = f then O u else 0)).sum := by
    intro f; rw [← Finset.sum_add_distrib]
    have h1 : (∑ u : Fin (M - 1),
        (((wOpsI u).map (fun z => if z.2 = f then s5OpDF z.1 else 0)).sum +
         ((cOpsI u).map (fun z => if z.2 = f then s5OpDF z.1 else 0)).sum)) =
        ∑ u : Fin (M - 1), (if (if u ∈ P1 then (1 : Fin 3) else 2) = f then O u else 0) :=
      Finset.sum_congr rfl (fun u _ => by
        dsimp only [wOpsI, cOpsI, O, S5Item.dF]; rw [hmap_op, hmap_op]; split_ifs <;> omega)
    rw [h1, ← List.sum_ofFn]
    have hperm : (List.finRange (M - 1)).Perm (P1 ++ P3) :=
      Multiset.coe_eq_coe.mp (hPms.symm.trans (Multiset.coe_add P1 P3))
    have hof : List.ofFn (fun u : Fin (M - 1) =>
        if (if u ∈ P1 then (1 : Fin 3) else 2) = f then O u else 0) =
        (List.finRange (M - 1)).map (fun u => if (if u ∈ P1 then (1 : Fin 3) else 2) = f then O u else 0) := by
      apply List.ext_getElem (by simp); intro i hi _; simp
    rw [hof]; exact (hperm.map _).sum_eq
  have hP13_W : (P1_nt.map W).sum + (P3_nt.map W).sum = b₁ + c₁ - (eb0 + ec0) := by
    have h1 := congrArg (fun m : Multiset (Fin (M - 1)) => (m.map W).sum) hpart
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_coe, Multiset.sum_coe] at h1
    have hclw : (cl.map W).sum = 0 := (hcl_z_fn cl (fun _ h => h)).2
    clear * - h1 hclw hW_split hW0_le; omega
  have hP1W_le : (P1_nt.map W).sum ≤ b₁ + c₁ - (eb0 + ec0) := by clear * - hP13_W; omega
  exact s5_originA1_apply_theta (l₁ := P1.length + 1) (l₂ := 1) (l₃ := P3.length + 1)
    (m0 := 0) (m1 := m1) (m2 := m2)
    hM3 (by omega) le_rfl (by omega) (by clear * - hP13_len hM3; omega) (Or.inr (Or.inl rfl))
    b_cur c_in hblen hclen hb_all hc_all wOps0 cOps0
    (by simp [wOps0, Function.comp_def]) (by simp [cOps0, Function.comp_def])
    wOpsI cOpsI (fun u => by simp [wOpsI, Function.comp_def]) (fun u => by simp [cOpsI, Function.comp_def])
    js je d_int eb_int ec_int hdil hebl hecl hd_tot hb0_eq hc0_eq hpt heb_tot hec_tot hjs_ne
    P1 [] P3 (by omega) rfl (by omega) (by simpa using hPms)
    (fun u hu => by constructor <;> (intro p hp; rcases List.mem_map.mp hp with ⟨_, _, rfl⟩; simp [hu]))
    (fun _ h => (List.not_mem_nil h).elim)
    (fun u hu => by
      have hnu : u ∉ P1 := fun h1 => hdisj u h1 hu
      constructor <;> (intro p hp; rcases List.mem_map.mp hp with ⟨_, _, rfl⟩; simp [hnu]))
    (by have h0 := hF_sum_I 0
        have hz : ((P1 ++ P3).map (fun u => if (if u ∈ P1 then (1 : Fin 3) else 2) = (0 : Fin 3) then O u else 0)).sum = 0 :=
          List.sum_eq_zero (fun x hx => by rcases List.mem_map.mp hx with ⟨u, _, rfl⟩; split_ifs <;> simp_all)
        rw [hz] at h0; dsimp only [wOps0, cOps0]; rw [hmap_op, hmap_op]; simp
        clear * - h0 hP13_len hM3; omega)
    (by have h1 := hF_sum_I 1
        have hm1 : ((P1 ++ P3).map (fun u => if (if u ∈ P1 then (1 : Fin 3) else 2) = (1 : Fin 3) then O u else 0)).sum =
            (P1.map O).sum := by
          rw [List.map_append, List.sum_append]
          have ha : P1.map (fun u => if (if u ∈ P1 then (1 : Fin 3) else 2) = (1 : Fin 3) then O u else 0) = P1.map O :=
            List.map_congr_left (fun u hu => by simp [hu])
          have hb : (P3.map (fun u => if (if u ∈ P1 then (1 : Fin 3) else 2) = (1 : Fin 3) then O u else 0)).sum = 0 :=
            List.sum_eq_zero (fun x hx => by
              rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩; have hnu : u ∉ P1 := fun h => hdisj u h hu; simp [hnu])
          rw [ha, hb, add_zero]
        rw [hm1] at h1; dsimp only [wOps0, cOps0]; rw [hmap_op, hmap_op]
        simp only [show ((2 : Fin 3) = (1 : Fin 3)) = False from by decide, ↓reduceIte, add_zero]
        dsimp only [m1, n1] at *; clear * - h1 hP1_len_eq hP1_O hcost_P1 hP1_le hp2; omega)
    (by have h2 := hF_sum_I 2
        have hm2 : ((P1 ++ P3).map (fun u => if (if u ∈ P1 then (1 : Fin 3) else 2) = (2 : Fin 3) then O u else 0)).sum =
            (P3.map O).sum := by
          rw [List.map_append, List.sum_append]
          have ha : (P1.map (fun u => if (if u ∈ P1 then (1 : Fin 3) else 2) = (2 : Fin 3) then O u else 0)).sum = 0 :=
            List.sum_eq_zero (fun x hx => by rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩; simp [hu])
          have hb : P3.map (fun u => if (if u ∈ P1 then (1 : Fin 3) else 2) = (2 : Fin 3) then O u else 0) = P3.map O :=
            List.map_congr_left (fun u hu => by have hnu : u ∉ P1 := fun h => hdisj u h hu; simp [hnu])
          rw [ha, hb, zero_add]
        rw [hm2] at h2; dsimp only [wOps0, cOps0]; rw [hmap_op, hmap_op]; simp only [↓reduceIte]
        change (1 + (P3.length + 1) - 1) + (b_cur[0]'(by omega)).dF + (c_in[0]'(by omega)).dF +
          (∑ u : Fin (M - 1), _) + (∑ u : Fin (M - 1), _) + m2 = q
        dsimp only [m2, m1, n1] at *
        clear * - h2 hP1_len_eq hP3_len_eq hP13_len hP1_O hP3_O hcost_P1 hcost_P3 hP1_le hP13_sum
          hO0_le hW0_le hfit_all hsum_f hp2 _hq3 hM3 hP13_W hP1W_le; omega)
    (by dsimp only [m2, m1, n1] at *
        clear * - hP1_len_eq hP1_O hcost_P1 hP1_le hfit_all hW0_le hP1W_le; omega)
    (by dsimp only [m1, n1] at *
        change (P1.map W).sum ≤ 0 + _
        rw [hP1_W, hP1_O]; clear * - hP1_len_eq hcost_P1 hP1_le; omega)
    (by simp)
    (by dsimp only [m2, m1, n1] at *
        change (P3.map W).sum ≤ _ + 0
        rw [hP3_W]
        clear * - hP1_len_eq hP3_len_eq hP13_len hP1_O hP3_O hcost_P1 hcost_P3 hP1_le hP13_sum
          hO0_le hW0_le hfit_all hsum_f hp2 _hq3 hM3 hP13_W hP1W_le; omega)
    hd


private lemma s5e1_listPopAt_getElem {α : Type*} (L : List α) {j i : ℕ}
    (hj : j < L.length) (hi : i < (listPopAt L j).length) :
    (listPopAt L j)[i]'hi = if i < j then L[i]'(by
      have := (listPopAt_props L hj).1; omega) else L[i + 1]'(by
      have := (listPopAt_props L hj).1; omega) := by
  have h1 : (listPopAt L j)[i]'hi = (L.take j ++ L.drop (j + 1))[i]'(by
      simpa [listPopAt] using hi) := rfl
  rw [h1]
  by_cases hlt : i < j
  · rw [if_pos hlt, List.getElem_append_left (by simp; omega), List.getElem_take]
  · rw [if_neg hlt, List.getElem_append_right (by simp; omega), List.getElem_drop]
    congr 1; simp; omega


private lemma s5e1_itemsDF_split {M : ℕ} (L : List S5Item) (hL : L.length = M) (hM1 : 1 ≤ M) :
    (L[0]'(by omega)).dF +
    ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => (L[u.val + 1]'(by omega)).dF)).sum =
    s5ItemsDF L := by
  rcases List.exists_cons_of_ne_nil (show L ≠ [] by intro h; rw [h] at hL; simp at hL; omega) with ⟨a, tl, rfl⟩
  simp only [s5ItemsDF, List.map_cons, List.sum_cons, List.getElem_cons_zero]
  congr 1; conv_rhs => rw [← List.ofFn_getElem (xs := tl.map S5Item.dF)]
  congr 1; apply List.ext_getElem (by simp at hL ⊢; omega)
  intro i hi _; simp [List.getElem_cons_succ]


private lemma s5_originA1_Mt_finish {d M p q sr b₁ c₁ : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqM : q ≤ M)
    (hMpq : M ≤ p + q - 2) (hb1 : 1 ≤ b₁)
    (b_cur c_in : List S5Item)
    (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hc1 : 1 ≤ c₁ ∨ 0 < (b_cur[0]'(by clear * - hblen hM3; omega)).dF + (c_in[0]'(by clear * - hclen hM3; omega)).dF)
    (hbpw_lex : List.Pairwise s5LexItems b_cur) (hcpw_lex : List.Pairwise s5LexItems c_in)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hb0 : 3 ≤ (b_cur[0]'(by clear * - hblen hM3; omega)).deg)
    (hc_all : ∀ it ∈ c_in, it.valid false) (hc0 : 3 ≤ (c_in[0]'(by clear * - hclen hM3; omega)).deg)
    (hnot33 : s5ItemsDF b_cur + s5ItemsDF c_in = 0 →
      ¬ ((b_cur[0]'(by clear * - hblen hM3; omega)).deg = 3 ∧ (c_in[0]'(by clear * - hclen hM3; omega)).deg = 3))
    (hsum1 : (b_cur.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hsum2 : (b_cur.map S5Item.deg).sum + b₁ = (c_in.map S5Item.deg).sum + c₁)
    (hsum_f : p + q + M = (2 * M + 1) + s5ItemsDF b_cur + s5ItemsDF c_in + b₁ + c₁)
    (hd : d = p + q + M + sr + s5ItemsDS b_cur + s5ItemsDS c_in)
    (hsr : sr ≤ s5DcapInt b_cur c_in + s5EndCap b_cur c_in ∨
      sr ≤ s5DcapAll b_cur c_in ∨ (M = 3 ∧ sr ≤ b₁ ∧ sr ≤ c₁)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = M ::ₘ p ::ₘ q ::ₘ
        Multiset.replicate (sr + s5ItemsDS b_cur + s5ItemsDS c_in) 1 ∧
      fullCycleType y = s5ItemsWMs b_cur + s5ItemsBExt b_cur + s5ItemsBExt c_in +
        Multiset.replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs c_in + s5ItemsCExt b_cur + s5ItemsCExt c_in +
        Multiset.replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) b_cur :=
    hbpw_lex.imp (fun {a b} h => by dsimp only [s5LexItems] at h; omega)
  have hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) c_in :=
    hcpw_lex.imp (fun {a b} h => by dsimp only [s5LexItems] at h; omega)
  rcases s5_diag_originA1_dom b_cur c_in hM3 hblen hclen hbpw
      (fun it hit => (hb_all it hit).1) hb0 hcpw (fun it hit => (hc_all it hit).1) hc0
      hsum1 hsum2 hsr with
    ⟨d_00, d_start, d_end, js, je, d_int, eb_int, ec_int, eb0, ec0,
      hdil, hebl, hecl, hd_tot, hb0_eq, hc0_eq, hpt, heb_tot, hec_tot,
      hjs_ne, hfull_or, hdom_d00, hdom_all, _⟩
  let D := s5ItemsDF b_cur + s5ItemsDF c_in
  let E := b₁ + c₁
  let O0 := (b_cur[0]'(by omega)).dF + (c_in[0]'(by omega)).dF
  let W0 := eb0 + ec0
  let O : Fin (M - 1) → ℕ := fun u => (b_cur[u.val + 1]'(by omega)).dF + (c_in[u.val + 1]'(by omega)).dF
  let W : Fin (M - 1) → ℕ := fun u => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)
  let cost : Fin (M - 1) → ℕ := fun u => 1 + O u + W u
  have hD_split : O0 + ((List.finRange (M - 1)).map O).sum = D := by
    have hb_sp := s5e1_itemsDF_split b_cur hblen (by clear * - hM3; omega)
    have hc_sp := s5e1_itemsDF_split c_in hclen (by clear * - hM3; omega)
    have hadd : ∀ (l : List (Fin (M - 1))) (f g : Fin (M - 1) → ℕ),
        (l.map (fun u => f u + g u)).sum = (l.map f).sum + (l.map g).sum := by
      intro l f g; induction l with | nil => simp | cons a r ih => simp [ih]; omega
    rw [show ((List.finRange (M - 1)).map O).sum = _ from hadd _ _ _]
    dsimp only [O0, D]; clear * - hb_sp hc_sp; omega
  have hW_split : W0 + ((List.finRange (M - 1)).map W).sum = E := by
    have h1 : ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => eb_int[u.val]'(by omega))).sum = eb_int.sum := by
      conv_rhs => rw [← List.ofFn_getElem (xs := eb_int)]
      congr 1; apply List.ext_getElem (by simp [hebl]); intro i hi _; simp
    have h2 : ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => ec_int[u.val]'(by omega))).sum = ec_int.sum := by
      conv_rhs => rw [← List.ofFn_getElem (xs := ec_int)]
      congr 1; apply List.ext_getElem (by simp [hecl]); intro i hi _; simp
    have hadd : ∀ (l : List (Fin (M - 1))) (f g : Fin (M - 1) → ℕ),
        (l.map (fun u => f u + g u)).sum = (l.map f).sum + (l.map g).sum := by
      intro l f g; induction l with | nil => simp | cons a r ih => simp [ih]; omega
    rw [show ((List.finRange (M - 1)).map W).sum = _ from hadd _ _ _, h1, h2]
    dsimp only [W0, E]; clear * - heb_tot hec_tot; omega
  have hDE_le_p : D + E + 1 ≤ p := by clear * - hsum_f hqM; dsimp only [D, E]; omega
  have hcost_le_A : ∀ u : Fin (M - 1), cost u ≤ p - 1 := by
    intro u
    have hOu_le : O u ≤ D - O0 := by
      have := List.le_sum_of_mem (List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩ : O u ∈ (List.finRange (M - 1)).map O)
      clear * - this hD_split; omega
    have hWu_le : W u ≤ E - W0 := by
      have := List.le_sum_of_mem (List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩ : W u ∈ (List.finRange (M - 1)).map W)
      clear * - this hW_split; omega
    by_cases hpos : 0 < O0 + W0
    · dsimp only [cost]; clear * - hOu_le hWu_le hD_split hW_split hDE_le_p hpos; omega
    · have hO0_z : O0 = 0 := by clear * - hpos; omega
      have hW0_z : W0 = 0 := by clear * - hpos; omega
      have hc1' : 1 ≤ c₁ := hc1.resolve_right (by dsimp only [O0] at hO0_z; clear * - hO0_z; omega)
      by_cases hWu_eq : W u = E
      · have heb_le : eb_int[u.val]'(hebl.symm ▸ u.isLt) ≤ eb_int.sum := List.le_sum_of_mem (List.getElem_mem _)
        have hec_le : ec_int[u.val]'(hecl.symm ▸ u.isLt) ≤ ec_int.sum := List.le_sum_of_mem (List.getElem_mem _)
        have heb_u : eb_int[u.val]'(hebl.symm ▸ u.isLt) = c₁ := by dsimp only [W, E, W0] at *; clear * - hWu_eq heb_le hec_le heb_tot hec_tot hW0_z; omega
        have hec_u : ec_int[u.val]'(hecl.symm ▸ u.isLt) = b₁ := by dsimp only [W, E, W0] at *; clear * - hWu_eq heb_le hec_le heb_tot hec_tot hW0_z; omega
        have hd_zero : d_00 + d_start + d_end = 0 := by
          by_contra hp; rcases hfull_or (by clear * - hp; omega) u.val u.isLt with h | h <;> (clear * - h heb_u hec_u hb1 hc1'; omega)
        have hb0_3 : (b_cur[0]'(by clear * - hblen hM3; omega)).deg = 3 := by dsimp only [W0] at hW0_z; clear * - hb0_eq hd_zero hW0_z; omega
        have hc0_3 : (c_in[0]'(by clear * - hclen hM3; omega)).deg = 3 := by dsimp only [W0] at hW0_z; clear * - hc0_eq hd_zero hW0_z; omega
        have hbu_le3 : (b_cur[u.val + 1]'(by clear * - hblen; omega)).deg ≤ 3 := by
          have := list_pairwise_ge_getElem hbpw (i := 0) (j := u.val + 1) (Nat.zero_lt_succ _) (by clear * - hblen; omega); clear * - this hb0_3; omega
        have hcu_le3 : (c_in[u.val + 1]'(by clear * - hclen; omega)).deg ≤ 3 := by
          have := list_pairwise_ge_getElem hcpw (i := 0) (j := u.val + 1) (Nat.zero_lt_succ _) (by clear * - hclen; omega); clear * - this hc0_3; omega
        have hpt_u := hpt u.val u.isLt
        have hbu_3 : (b_cur[u.val + 1]'(by clear * - hblen; omega)).deg = 3 := by clear * - hbu_le3 hpt_u heb_u hc1'; omega
        have hcu_3 : (c_in[u.val + 1]'(by clear * - hclen; omega)).deg = 3 := by clear * - hcu_le3 hpt_u hec_u hb1; omega
        have hblex := List.pairwise_iff_getElem.mp hbpw_lex 0 (u.val + 1) (by clear * - hblen hM3; omega) (by clear * - hblen; omega) (Nat.zero_lt_succ _)
        have hclex := List.pairwise_iff_getElem.mp hcpw_lex 0 (u.val + 1) (by clear * - hclen hM3; omega) (by clear * - hclen; omega) (Nat.zero_lt_succ _)
        have hOu_z : O u = 0 := by
          dsimp only [s5LexItems] at hblex hclex; dsimp only [O, O0] at hO0_z ⊢
          clear * - hblex hclex hb0_3 hc0_3 hbu_3 hcu_3 hO0_z; omega
        have hD_pos : 0 < D := by
          by_contra hD0; exact hnot33 (by dsimp only [D] at hD0; clear * - hD0; omega) ⟨hb0_3, hc0_3⟩
        dsimp only [cost]; clear * - hOu_z hWu_le hDE_le_p hD_pos; omega
      · dsimp only [cost]; clear * - hOu_le hWu_le hWu_eq hDE_le_p; omega
  let nt_raw := (List.finRange (M - 1)).filter (fun u => decide (0 < O u + W u))
  let cl := (List.finRange (M - 1)).filter (fun u => decide (O u + W u = 0))
  have hpart_nt_cl : (nt_raw : Multiset (Fin (M - 1))) + (cl : Multiset (Fin (M - 1))) =
      (List.finRange (M - 1) : Multiset (Fin (M - 1))) := by
    have h1 := Multiset.filter_add_not (fun u : Fin (M - 1) => 0 < O u + W u)
      (List.finRange (M - 1) : Multiset (Fin (M - 1)))
    have hcl_eq : (cl : Multiset (Fin (M - 1))) =
        Multiset.filter (fun u => ¬ 0 < O u + W u) (List.finRange (M - 1) : Multiset (Fin (M - 1))) := by
      rw [Multiset.filter_coe]; congr 1
      exact List.filter_congr (fun u _ => by simp)
    have hnt_eq : (nt_raw : Multiset (Fin (M - 1))) =
        Multiset.filter (fun u => 0 < O u + W u) (List.finRange (M - 1) : Multiset (Fin (M - 1))) :=
      (Multiset.filter_coe _ _).symm
    rw [hnt_eq, hcl_eq]; exact h1
  let nt := s5SortBy cost nt_raw
  rcases s5SortBy_props cost nt_raw with ⟨hnt_ms, hnt_pw⟩
  change (nt : Multiset (Fin (M - 1))) = (nt_raw : Multiset (Fin (M - 1))) at hnt_ms
  change List.Pairwise (fun a b => cost a ≥ cost b) nt at hnt_pw
  let res := s5GreedyTakeIdx cost (p - 1) nt 0
  let P1_nt := res.1
  let P3_nt := res.2
  rcases s5GreedyTakeIdx_props cost (p - 1) nt 0 (Nat.zero_le _) with ⟨hP_nt_ms, hP1_le, hP3_rej⟩
  simp only [Nat.zero_add] at hP1_le hP3_rej
  change (P1_nt : Multiset (Fin (M - 1))) + (P3_nt : Multiset (Fin (M - 1))) = (nt : Multiset (Fin (M - 1))) at hP_nt_ms
  change (P1_nt.map cost).sum ≤ p - 1 at hP1_le
  change ∀ x ∈ P3_nt, p - 1 < (P1_nt.map cost).sum + cost x at hP3_rej
  have hnt_sum : (nt.map cost).sum = nt.length + (D - O0) + (E - W0) := by
    have hcl_z : (cl.map (fun u => O u + W u)).sum = 0 := List.sum_eq_zero (fun x hx => by
      rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
      have := (List.mem_filter.mp hu).2; simp at this; omega)
    have htot_ow : ((List.finRange (M - 1)).map (fun u => O u + W u)).sum = (D - O0) + (E - W0) := by
      have hadd : ∀ (l : List (Fin (M - 1))) (f g : Fin (M - 1) → ℕ),
          (l.map (fun u => f u + g u)).sum = (l.map f).sum + (l.map g).sum := by
        intro l f g; induction l with | nil => simp | cons a r ih => simp [ih]; omega
      rw [hadd]; clear * - hD_split hW_split; omega
    have hnt_ow : (nt.map (fun u => O u + W u)).sum = (D - O0) + (E - W0) := by
      have h1 := congrArg (fun m : Multiset (Fin (M - 1)) => (m.map (fun u => O u + W u)).sum) hpart_nt_cl
      simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_coe, Multiset.sum_coe] at h1
      have h2 := congrArg (fun m : Multiset (Fin (M - 1)) => (m.map (fun u => O u + W u)).sum) hnt_ms
      simp only [Multiset.map_coe, Multiset.sum_coe] at h2
      rw [h2]; clear * - h1 hcl_z htot_ow; omega
    have hcost_eq : ∀ L : List (Fin (M - 1)), (L.map cost).sum = L.length + (L.map (fun u => O u + W u)).sum := by
      intro L; induction L with | nil => simp | cons a r ih => simp [cost, ih]; omega
    rw [hcost_eq nt, hnt_ow, add_assoc]
  have hcl_len : nt.length + cl.length = M - 1 := by
    have h1 := congrArg Multiset.card hpart_nt_cl
    have h2 := congrArg Multiset.card hnt_ms
    simp at h1 h2; clear * - h1 h2; omega
  have hP13_len : P1_nt.length + P3_nt.length = nt.length := by
    have := congrArg Multiset.card hP_nt_ms; simp at this; exact this
  have hP13_sum : (P1_nt.map cost).sum + (P3_nt.map cost).sum = (nt.map cost).sum := by
    have h1 := congrArg (fun m : Multiset (Fin (M - 1)) => (m.map cost).sum) hP_nt_ms
    simpa [Multiset.map_add, Multiset.sum_add] using h1
  by_cases hfit_all : p - 1 ≤ (P1_nt.map cost).sum + W0 + cl.length
  · exact s5_originA1_Mt_fit_branch hM3 hp2 hq3 b_cur c_in hblen hclen hb_all hc_all
      js je d_int eb_int ec_int hdil hebl hecl hd_tot hb0_eq hc0_eq hpt heb_tot hec_tot hjs_ne
      hsum_f hW_split P1_nt P3_nt cl (by rw [hP_nt_ms, hnt_ms]; exact hpart_nt_cl)
      (fun u hu => by have := (List.mem_filter.mp hu).2; simp at this; dsimp only [O, W] at this; omega)
      hP1_le (by rw [hP13_sum, hnt_sum, hP13_len])
      (by clear * - hD_split; omega) (by clear * - hW_split; omega) hfit_all hd
  · have hP3_ne : P3_nt ≠ [] := by
      intro hnil
      have h1 : (P1_nt.map cost).sum = (nt.map cost).sum := by rw [← hP13_sum, hnil]; simp
      clear * - hfit_all h1 hnt_sum hcl_len hDE_le_p hD_split hW_split hsum_f hpq hqM hM3; omega
    rcases List.exists_cons_of_ne_nil hP3_ne with ⟨v, v_rest, hP3_eq⟩
    have hv_mem : v ∈ P3_nt := by rw [hP3_eq]; simp
    have hv_rej : p - 1 < (P1_nt.map cost).sum + cost v := hP3_rej v hv_mem
    have hP1_ne : P1_nt ≠ [] := by
      intro hnil; rw [hnil] at hv_rej; simp at hv_rej
      have := hcost_le_A v; clear * - this hv_rej; omega
    rcases List.exists_cons_of_ne_nil hP1_ne with ⟨u0, u0_rest, hP1_eq⟩
    have hcost_u0_ge_v : cost v ≤ cost u0 := by
      have hnt_ne : nt ≠ [] := fun h => by rw [h] at hP_nt_ms; simp [hP1_eq] at hP_nt_ms
      rcases List.exists_cons_of_ne_nil hnt_ne with ⟨h0, htl, hnt_eq⟩
      have hh0_fit : 0 + cost h0 ≤ p - 1 := by simp [hcost_le_A h0]
      have hP1_head : u0 = h0 := by
        dsimp only [P1_nt, res] at hP1_eq
        rw [hnt_eq] at hP1_eq; simp only [s5GreedyTakeIdx, hh0_fit, ↓reduceIte] at hP1_eq
        exact (List.cons.inj hP1_eq).1.symm
      subst hP1_head
      have hv_in_nt : v ∈ nt := Multiset.mem_coe.mp (by rw [← hP_nt_ms]; simp [hv_mem])
      rw [hnt_eq] at hv_in_nt hnt_pw
      rcases List.mem_cons.mp hv_in_nt with rfl | hvt
      · exact le_rfl
      · exact (List.pairwise_cons.mp hnt_pw).1 v hvt
    have hcv_ge : W0 + cl.length + 2 ≤ cost v := by clear * - hfit_all hv_rej; omega
    have hnt_ge_2v : 2 * cost v + (nt.length - 2) * 2 ≤ (nt.map cost).sum := by
      have hnt_ge2 : ∀ u ∈ nt, 2 ≤ cost u := fun u hu => by
        have hm : u ∈ nt_raw := Multiset.mem_coe.mp (hnt_ms ▸ Multiset.mem_coe.mpr hu)
        have hpos := (List.mem_filter.mp hm).2; simp at hpos; dsimp only [cost]; clear * - hpos; omega
      have hP1_ge : cost v + (P1_nt.length - 1) * 2 ≤ (P1_nt.map cost).sum := by
        rw [hP1_eq]; simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_sub_cancel]
        have hrest : u0_rest.length * 2 ≤ (u0_rest.map cost).sum := by
          have := list_length_mul_le_sum (L := u0_rest.map cost) (a := 2) (fun x hx => by
            rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
            exact hnt_ge2 u (Multiset.mem_coe.mp (by rw [← hP_nt_ms]; simp [hP1_eq, hu])))
          simpa using this
        clear * - hcost_u0_ge_v hrest; omega
      have hP3_ge : cost v + (P3_nt.length - 1) * 2 ≤ (P3_nt.map cost).sum := by
        rw [hP3_eq]; simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_sub_cancel]
        have hrest : v_rest.length * 2 ≤ (v_rest.map cost).sum := by
          have := list_length_mul_le_sum (L := v_rest.map cost) (a := 2) (fun x hx => by
            rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
            exact hnt_ge2 u (Multiset.mem_coe.mp (by rw [← hP_nt_ms]; simp [hP3_eq, hu])))
          simpa using this
        clear * - hrest; omega
      have hP1_pos : 1 ≤ P1_nt.length := by rw [hP1_eq]; simp
      have hP3_pos : 1 ≤ P3_nt.length := by rw [hP3_eq]; simp
      clear * - hP1_ge hP3_ge hP13_sum hP13_len hP1_pos hP3_pos; omega
    have hall_z : O0 = 0 ∧ W0 = 0 ∧ cl.length = 0 ∧ cost v = 2 ∧ D + E = M - 1 ∧ p = M ∧ q = M := by
      have hDE_le_M : D + E ≤ M - 1 := by clear * - hDE_le_p hpq hqM; omega
      have hnt2 : 2 ≤ nt.length := by
        have h1 : 1 ≤ P1_nt.length := by rw [hP1_eq]; simp
        have h2 : 1 ≤ P3_nt.length := by rw [hP3_eq]; simp
        clear * - hP13_len h1 h2; omega
      have hsum_f' : p + q + M = 2 * M + 1 + D + E := by dsimp only [D, E]; clear * - hsum_f; omega
      clear * - hnt_ge_2v hnt_sum hcl_len hcv_ge hDE_le_M hnt2 hD_split hW_split hsum_f' hpq hqM hM3; omega
    rcases hall_z with ⟨hO0_z, hW0_z, hcl_z, hcv_2, hDE_M, hp_M, hq_M⟩
    have hc1' : 1 ≤ c₁ := hc1.resolve_right (by dsimp only [O0] at hO0_z; clear * - hO0_z; omega)
    have hd00_z : d_00 = 0 := by
      by_contra hpos
      have hWz : ∀ i (hi : i < M - 1), eb_int[i]'(by omega) + ec_int[i]'(by omega) = 0 := fun i hi => by
        have := hdom_d00 (by clear * - hpos; omega) i hi; dsimp only [W0] at hW0_z; clear * - this hW0_z; omega
      have hsum_z : ((List.finRange (M - 1)).map W).sum = 0 := List.sum_eq_zero (fun x hx => by
        rcases List.mem_map.mp hx with ⟨u, _, rfl⟩; exact hWz u.val u.isLt)
      rw [hW0_z, hsum_z] at hW_split; dsimp only [E] at hW_split; clear * - hW_split hb1 hc1'; omega
    have hunit : ∀ u : Fin (M - 1), O u + W u = 1 := by
      have hge1 : ∀ u : Fin (M - 1), 1 ≤ O u + W u := fun u => by
        by_contra h0
        have hu_cl : u ∈ cl := List.mem_filter.mpr ⟨List.mem_finRange u, by simp; clear * - h0; omega⟩
        have := List.length_pos_of_mem hu_cl; clear * - this hcl_z; omega
      have hsum_ow : ((List.finRange (M - 1)).map (fun u => O u + W u)).sum = M - 1 := by
        have hadd : ∀ (l : List (Fin (M - 1))) (f g : Fin (M - 1) → ℕ),
            (l.map (fun u => f u + g u)).sum = (l.map f).sum + (l.map g).sum := by
          intro l f g; induction l with | nil => simp | cons a r ih => simp [ih]; omega
        rw [hadd]; clear * - hD_split hW_split hO0_z hW0_z hDE_M; omega
      intro u
      have hsum_ge : ∀ (L : List (Fin (M - 1))), (∀ x ∈ L, 1 ≤ O x + W x) →
          (L.map (fun x => O x + W x)).sum = L.length → ∀ x ∈ L, O x + W x = 1 := by
        intro L; induction L with
        | nil => intro _ _ _ h; simp at h
        | cons a r ih =>
          intro hge hsm x hx
          have h1 := hge a (by simp)
          have h2 : r.length ≤ (r.map (fun y => O y + W y)).sum := by
            have := list_length_mul_le_sum (L := r.map (fun y => O y + W y)) (a := 1) (fun z hz => by
              rcases List.mem_map.mp hz with ⟨y, hy, rfl⟩; exact hge y (by simp [hy]))
            simpa using this
          simp only [List.map_cons, List.sum_cons, List.length_cons] at hsm
          rcases List.mem_cons.mp hx with rfl | hxr
          · clear * - h1 h2 hsm; omega
          · exact ih (fun y hy => hge y (by simp [hy])) (by clear * - h1 h2 hsm; omega) x hxr
      exact hsum_ge (List.finRange (M - 1)) (fun x _ => hge1 x) (by simpa using hsum_ow) u (List.mem_finRange u)
    have hMeven : M % 2 = 0 := by
      have hP1_even : (P1_nt.map cost).sum = 2 * P1_nt.length := by
        have h2 : ∀ u ∈ P1_nt, cost u = 2 := fun u _ => by have := hunit u; dsimp only [cost]; clear * - this; omega
        have haux : ∀ L : List (Fin (M - 1)), (∀ u ∈ L, cost u = 2) → (L.map cost).sum = 2 * L.length := by
          intro L; induction L with
          | nil => intro _; simp
          | cons a r ih => intro hL; simp [hL a (by simp), ih (fun u hu => hL u (by simp [hu]))]; omega
        exact haux P1_nt h2
      clear * - hfit_all hv_rej hW0_z hcl_z hcv_2 hP1_even hp_M; omega
    have hM4 : 4 ≤ M := by clear * - hM3 hMeven; omega
    subst hp_M; subst hq_M; subst hd00_z
    exact s5_originA1_Mt_even_all1 hM4 hMeven hb1 hc1' b_cur c_in hblen hclen hb_all hc_all
      js je d_int eb_int ec_int hdil hebl hecl hd_tot hb0_eq hc0_eq hpt heb_tot hec_tot hjs_ne
      hO0_z hW0_z (fun u => by have := hunit u; dsimp only [O, W] at this; clear * - this; omega) hd



/-! ##### Section 5.5c: Supermodular `pk` Steps, `s5_pk_phase2_all`, `s5_pk_phase1_b4`, `s5_pk_phase1_clean` -/


private lemma list_zip_min_pop_at {M j : ℕ} (b c : List S5Item) (b0' c0' : S5Item)
    (hblen : b.length = M) (hclen : c.length = M) (hj1 : 1 ≤ j) (hjM : j < M) :
    (((b.map (fun it : S5Item => it.deg - 2)).zip (c.map (fun it : S5Item => it.deg - 2))).map
      (fun p => min p.1 p.2)).sum ≤
    ((((listPopAt (b.set 0 b0') j).map (fun it : S5Item => it.deg - 2)).zip
      ((listPopAt (c.set 0 c0') j).map (fun it : S5Item => it.deg - 2))).map
      (fun p => min p.1 p.2)).sum +
      ((b[0]'(by omega)).deg - b0'.deg) + (((c)[0]'(by omega)).deg - c0'.deg) +
      min ((b[j]'(by omega)).deg - 2) (((c)[j]'(by omega)).deg - 2) := by
  let f : Fin M → ℕ := fun i => min ((b[i.val]'(by omega)).deg - 2) (((c)[i.val]'(by omega)).deg - 2)
  let b1 := listPopAt (b.set 0 b0') j
  let c1 := listPopAt (c.set 0 c0') j
  have hb1l : b1.length = M - 1 := by
    have := (listPopAt_props (b.set 0 b0') (j := j) (by simp [hblen]; omega)).1
    simp [hblen] at this; exact this
  have hc1l : c1.length = M - 1 := by
    have := (listPopAt_props (c.set 0 c0') (j := j) (by simp [hclen]; omega)).1
    simp [hclen] at this; exact this
  let g : Fin (M - 1) → ℕ := fun i => min ((b1[i.val]'(by omega)).deg - 2) ((c1[i.val]'(by omega)).deg - 2)
  have hLHS : (((b.map (fun it => it.deg - 2)).zip (c.map (fun it => it.deg - 2))).map
      (fun p => min p.1 p.2)).sum = ∑ i : Fin M, f i := by
    rw [← List.sum_ofFn]; congr 1
    apply List.ext_getElem (by simp [hblen, hclen])
    intro i hi _; simp [f]
  have hRHS : (((b1.map (fun it => it.deg - 2)).zip (c1.map (fun it => it.deg - 2))).map
      (fun p => min p.1 p.2)).sum = ∑ i : Fin (M - 1), g i := by
    rw [← List.sum_ofFn]; congr 1
    apply List.ext_getElem (by simp [hb1l, hc1l])
    intro i hi _; simp [g]
  rw [hLHS, hRHS]
  have hb1_get : ∀ i (hi : i < M - 1),
      b1[i]'(by omega) = if i = 0 then b0' else if i < j then b[i]'(by omega) else b[i + 1]'(by omega) := by
    intro i hi
    have h1 := s5e1_listPopAt_getElem (b.set 0 b0') (j := j) (i := i) (by simp [hblen]; omega)
      (by change i < b1.length; omega)
    change b1[i]'(by omega) = _ at h1; rw [h1]
    by_cases hlt : i < j
    · rw [if_pos hlt]
      by_cases hi0 : i = 0
      · subst hi0; rw [List.getElem_set_self]; simp
      · rw [List.getElem_set_ne (Ne.symm hi0)]; simp [hi0, hlt]
    · rw [if_neg hlt, List.getElem_set_ne (by omega)]
      simp [show i ≠ 0 by omega, hlt]
  have hc1_get : ∀ i (hi : i < M - 1),
      c1[i]'(by omega) = if i = 0 then c0' else if i < j then (c)[i]'(by omega) else (c)[i + 1]'(by omega) := by
    intro i hi
    have h1 := s5e1_listPopAt_getElem (c.set 0 c0') (j := j) (i := i) (by simp [hclen]; omega)
      (by change i < c1.length; omega)
    change c1[i]'(by omega) = _ at h1; rw [h1]
    by_cases hlt : i < j
    · rw [if_pos hlt]
      by_cases hi0 : i = 0
      · subst hi0; rw [List.getElem_set_self]; simp
      · rw [List.getElem_set_ne (Ne.symm hi0)]; simp [hi0, hlt]
    · rw [if_neg hlt, List.getElem_set_ne (by omega)]
      simp [show i ≠ 0 by omega, hlt]
  let emb : Fin (M - 1) ↪ Fin M :=
    ⟨fun i => if i.val < j then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩, by
      intro x y hxy; ext
      by_cases hx : x.val < j <;> by_cases hy : y.val < j <;> simp [hx, hy, Fin.ext_iff] at hxy ⊢ <;> omega⟩
  have hemb : ∀ i : Fin (M - 1), emb i = if i.val < j then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩ :=
    fun _ => rfl
  have hdisj : (⟨j, hjM⟩ : Fin M) ∉ Finset.univ.map emb := by
    simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists]
    intro x hx; rw [hemb] at hx
    split_ifs at hx <;> simp [Fin.ext_iff] at hx <;> omega
  have hcard : (insert (⟨j, hjM⟩ : Fin M) (Finset.univ.map emb)).card = M := by
    rw [Finset.card_insert_of_notMem hdisj, Finset.card_map, Finset.card_univ, Fintype.card_fin]; omega
  have huniv : Finset.univ = insert (⟨j, hjM⟩ : Fin M) (Finset.univ.map emb) :=
    (Finset.eq_univ_of_card _ (by simpa [Fintype.card_fin] using hcard)).symm
  have hsum_f : ∑ i : Fin M, f i = f ⟨j, hjM⟩ + ∑ i : Fin (M - 1), f (emb i) := by
    conv_lhs => rw [huniv]
    rw [Finset.sum_insert hdisj, Finset.sum_map]
  rw [hsum_f]
  have h0_mem : (⟨0, by omega⟩ : Fin (M - 1)) ∈ (Finset.univ : Finset (Fin (M - 1))) := Finset.mem_univ _
  rw [← Finset.add_sum_erase _ _ h0_mem, ← Finset.add_sum_erase _ g h0_mem]
  have hrest_eq : ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin (M - 1)), f (emb i) =
      ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin (M - 1)), g i := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi0 : i.val ≠ 0 := fun h => (Finset.ne_of_mem_erase hi) (Fin.ext h)
    rw [hemb]; dsimp only [f, g]
    rw [hb1_get i.val i.isLt, hc1_get i.val i.isLt]
    by_cases hlt : i.val < j <;> simp [hi0, hlt]
  rw [hrest_eq]
  have h0_le : f (emb ⟨0, by omega⟩) ≤ g ⟨0, by omega⟩ +
      ((b[0]'(by omega)).deg - b0'.deg) + (((c)[0]'(by omega)).deg - c0'.deg) := by
    have hlt0 : (0 : ℕ) < j := by omega
    rw [hemb]; dsimp only [f, g]
    rw [hb1_get 0 (by omega), hc1_get 0 (by omega)]
    simp only [hlt0, ↓reduceIte]
    omega
  dsimp only [f] at h0_le ⊢
  clear * - h0_le; omega


private lemma s5DcapAll_pop_step {M j sr delta : ℕ} (b c : List S5Item) (b0' c0' : S5Item)
    (hM2 : 2 ≤ M) (hblen : b.length = M) (hclen : c.length = M)
    (hb0 : 3 ≤ (b[0]'(by omega)).deg) (hc0 : 3 ≤ ((c)[0]'(by omega)).deg)
    (hj1 : 1 ≤ j) (hjM : j < M)
    (hb0_s : 3 ≤ ((s5SortItems (listPopAt (b.set 0 b0') j))[0]'(by
      rw [(s5SortItems_props _).1, (listPopAt_props _ (j := j) (by simp [hblen]; omega)).1]; simp [hblen]; omega)).deg)
    (hc0_s : 3 ≤ ((s5SortItems (listPopAt (c.set 0 c0') j))[0]'(by
      rw [(s5SortItems_props _).1, (listPopAt_props _ (j := j) (by simp [hclen]; omega)).1]; simp [hclen]; omega)).deg)
    (hall : sr ≤ s5DcapAll b c)
    (hdrop : ((b[0]'(by omega)).deg - b0'.deg) + (((c)[0]'(by omega)).deg - c0'.deg) +
      min ((b[j]'(by omega)).deg - 2) (((c)[j]'(by omega)).deg - 2) ≤ delta) :
    sr - delta ≤ s5DcapAll (s5SortItems (listPopAt (b.set 0 b0') j))
      (s5SortItems (listPopAt (c.set 0 c0') j)) := by
  have h1 := s5DcapAll_add_one_eq b c (by omega) hblen hclen hb0 hc0
  have h2 := list_zip_min_pop_at b c b0' c0' hblen hclen hj1 hjM
  have hb1l : (listPopAt (b.set 0 b0') j).length = M - 1 := by
    have := (listPopAt_props (b.set 0 b0') (j := j) (by simp [hblen]; omega)).1; simp [hblen] at this; exact this
  have hc1l : (listPopAt (c.set 0 c0') j).length = M - 1 := by
    have := (listPopAt_props (c.set 0 c0') (j := j) (by simp [hclen]; omega)).1; simp [hclen] at this; exact this
  have h3 := s5DcapAll_sort_ge (listPopAt (b.set 0 b0') j) (listPopAt (c.set 0 c0') j)
    (by omega) hb1l hc1l hb0_s hc0_s
  clear * - h1 h2 h3 hall hdrop; omega


private lemma s5_pk_step_pairW_lex {M c₁ b₁ sr Y_top jb jc : ℕ}
    (b_cur c_in : List S5Item)
    (hM2 : 2 ≤ M) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hc_all : ∀ it ∈ c_in, it.valid false)
    (hjb1 : 1 ≤ jb) (hjbM : jb < M) (hjcM : jc < M)
    (hc_keep3 : ∃ k, ∃ hkM : k < M, k ≠ jc ∧ 3 ≤ (c_in[k]'(by omega)).deg)
    (hlt : (b_cur[jb]'(by omega)).deg < (c_in[jc]'(by omega)).deg)
    (he : (c_in[jc]'(by omega)).deg - (b_cur[jb]'(by omega)).deg ≤ (b_cur[0]'(by omega)).deg - 3)
    (hsr_ge : (c_in[jc]'(by omega)).deg - 2 ≤ sr)
    (hsum1 : (b_cur.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hsum2 : (b_cur.map S5Item.deg).sum + b₁ = (c_in.map S5Item.deg).sum + c₁)
    (hsrc : sr + 3 ≤ M + c₁) (hY3 : Y_top ≤ 3 → sr + 3 ≤ M + b₁)
    (hfilt : 2 * (c_in.filter (fun it : S5Item => it.deg < Y_top)).length ≤ s5ItemsDF b_cur + s5ItemsDF c_in) :
    let it0 := b_cur[0]'(by omega)
    let itj := b_cur[jb]'(by omega)
    let cj := c_in[jc]'(by omega)
    let op : S5Op := S5Op.pairW itj.deg cj.deg itj.ops cj.ops
    let it0' : S5Item := ⟨it0.deg - (cj.deg - itj.deg), op :: it0.ops⟩
    ∃ (b_next c_next : List S5Item),
      b_next.length = M - 1 ∧ c_next.length = M - 1 ∧
      List.Pairwise s5LexItems b_next ∧
      (∀ it ∈ b_next, it.valid true) ∧ (∀ hne : b_next ≠ [], 3 ≤ (b_next.head hne).deg) ∧
      List.Pairwise s5LexItems c_next ∧
      (∀ it ∈ c_next, it.valid false) ∧ (∀ hne : c_next ≠ [], 3 ≤ (c_next.head hne).deg) ∧
      (itj ::ₘ it0 ::ₘ (b_next : Multiset S5Item)) = (it0' ::ₘ (b_cur : Multiset S5Item)) ∧
      (cj ::ₘ (c_next : Multiset S5Item)) = (c_in : Multiset S5Item) ∧
      (b_next.map S5Item.deg).sum = (2 * (M - 1) + 1) + (sr - (cj.deg - 2)) + c₁ ∧
      (b_next.map S5Item.deg).sum + b₁ = (c_next.map S5Item.deg).sum + c₁ ∧
      s5ItemsWMs b_next + s5ItemsBExt b_next + s5ItemsBExt c_next =
        s5ItemsWMs b_cur + s5ItemsBExt b_cur + s5ItemsBExt c_in ∧
      s5ItemsCMs c_next + s5ItemsCExt b_next + s5ItemsCExt c_next =
        s5ItemsCMs c_in + s5ItemsCExt b_cur + s5ItemsCExt c_in ∧
      (sr - (cj.deg - 2)) + s5ItemsDS b_next + s5ItemsDS c_next =
        sr + s5ItemsDS b_cur + s5ItemsDS c_in ∧
      (2 * (M - 1) + 1) + s5ItemsDF b_next + s5ItemsDF c_next =
        (2 * M + 1) + s5ItemsDF b_cur + s5ItemsDF c_in ∧
      (sr - (cj.deg - 2)) + 3 ≤ (M - 1) + c₁ ∧
      (Y_top ≤ 3 → (sr - (cj.deg - 2)) + 3 ≤ (M - 1) + b₁) ∧
      (sr + 3 ≤ M + b₁ → (sr - (cj.deg - 2)) + 3 ≤ (M - 1) + b₁) ∧
      2 * (c_next.filter (fun it : S5Item => it.deg < Y_top)).length ≤ s5ItemsDF b_next + s5ItemsDF c_next ∧
      (jb = jc → 3 ≤ (b_cur[0]'(by omega)).deg → 3 ≤ (c_in[0]'(by omega)).deg →
        sr ≤ s5DcapAll b_cur c_in → sr - (cj.deg - 2) ≤ s5DcapAll b_next c_next) := by
  intro it0 itj cj op it0'
  have hx2 : 2 ≤ itj.deg := (hb_all itj (List.getElem_mem _)).1
  have hy3 : 3 ≤ cj.deg := by dsimp only [itj, cj] at hx2 ⊢; omega
  have hit0'_val : it0'.valid true :=
    ⟨by dsimp only [it0', it0, itj, cj]; omega, rfl,
      ⟨hx2, hlt, (hb_all itj (List.getElem_mem _)).2, (hc_all cj (List.getElem_mem _)).2⟩,
      (hb_all it0 (List.getElem_mem _)).2⟩
  rcases list_set_pop_ms b_cur (jh := 0) (jp := jb) (by omega) (by omega) (by omega) it0' with
    ⟨hbpl, hbpms⟩
  let b_next := s5SortItems (listPopAt (b_cur.set 0 it0') jb)
  rcases s5SortItems_props (listPopAt (b_cur.set 0 it0') jb) with ⟨hbnl, hbnms, hbnpw⟩
  have hbnlex := s5SortItems_pairwise_lex (listPopAt (b_cur.set 0 it0') jb)
  change b_next.length = _ at hbnl
  have hbn_eq : (itj ::ₘ it0 ::ₘ (b_next : Multiset S5Item)) = (it0' ::ₘ (b_cur : Multiset S5Item)) := by
    rw [hbnms]; exact hbpms
  rcases listPopAt_props c_in (j := jc) (by omega) with ⟨hcpl, hcpms⟩
  let c_next := s5SortItems (listPopAt c_in jc)
  rcases s5SortItems_props (listPopAt c_in jc) with ⟨hcnl, hcnms, hcnpw⟩
  have hcnlex := s5SortItems_pairwise_lex (listPopAt c_in jc)
  change c_next.length = _ at hcnl
  have hcn_eq : (cj ::ₘ (c_next : Multiset S5Item)) = (c_in : Multiset S5Item) := by
    rw [hcnms]; simpa [← Multiset.cons_coe] using hcpms
  have hbn_all : ∀ it ∈ b_next, it.valid true := fun it hit => by
    have hm : it ∈ (itj ::ₘ it0 ::ₘ (b_next : Multiset S5Item)) := by simp [hit]
    rw [hbn_eq] at hm
    rcases Multiset.mem_cons.mp hm with rfl | hcur
    · exact hit0'_val
    · exact hb_all it (Multiset.mem_coe.mp hcur)
  have hcn_all : ∀ it ∈ c_next, it.valid false := fun it hit => by
    have hm : it ∈ (cj ::ₘ (c_next : Multiset S5Item)) := by simp [hit]
    rw [hcn_eq] at hm; exact hc_all it (Multiset.mem_coe.mp hm)
  have hit0'_in : it0' ∈ b_next := by
    have h1 : it0' ∈ listPopAt (b_cur.set 0 it0') jb := by
      dsimp only [listPopAt]; apply List.mem_append_left
      exact List.mem_iff_getElem.mpr ⟨0, by simp; omega, by rw [List.getElem_take, List.getElem_set_self]⟩
    exact Multiset.mem_coe.mp (by rw [hbnms]; exact Multiset.mem_coe.mpr h1)
  rcases hc_keep3 with ⟨kc, hkcM, hkc_ne, hkc3⟩
  have hck_in : (c_in[kc]'(by omega)) ∈ c_next := by
    have h1 : c_in[kc]'(by omega) ∈ listPopAt c_in jc := by
      dsimp only [listPopAt]
      by_cases hlt_k : kc < jc
      · apply List.mem_append_left
        exact List.mem_iff_getElem.mpr ⟨kc, by simp [hclen]; omega, by simp⟩
      · apply List.mem_append_right
        exact List.mem_iff_getElem.mpr ⟨kc - (jc + 1), by simp [hclen]; omega,
          by simp only [List.getElem_drop]; congr 1; omega⟩
    exact Multiset.mem_coe.mp (by rw [hcnms]; exact Multiset.mem_coe.mpr h1)
  have hbn_hd : ∀ hne : b_next ≠ [], 3 ≤ (b_next.head hne).deg := fun hne => by
    have hge : (b_next.head hne).deg ≥ it0'.deg := by
      rcases s5e1_list_head_rel_of_pairwise hbnpw hne hit0'_in with heq | hrel
      · rw [heq]
      · exact hrel
    dsimp only [it0', it0, itj, cj] at hge; omega
  have hcn_hd : ∀ hne : c_next ≠ [], 3 ≤ (c_next.head hne).deg := fun hne => by
    have hge : (c_next.head hne).deg ≥ (c_in[kc]'(by omega)).deg := by
      rcases s5e1_list_head_rel_of_pairwise hcnpw hne hck_in with heq | hrel
      · rw [heq]
      · exact hrel
    omega
  have hb_dsum : (b_next.map S5Item.deg).sum + cj.deg = (b_cur.map S5Item.deg).sum := by
    have h1 := congrArg (fun m => (m.map S5Item.deg).sum) hbn_eq
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe, it0'] at h1
    dsimp only [it0, itj, cj] at h1 ⊢; omega
  have hc_dsum : (c_next.map S5Item.deg).sum + cj.deg = (c_in.map S5Item.deg).sum := by
    have h1 := congrArg (fun m => (m.map S5Item.deg).sum) hcn_eq
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h1
    dsimp only [cj] at h1 ⊢; omega
  have hdF_b := congrArg (fun m => (m.map S5Item.dF).sum) hbn_eq
  have hdF_c := congrArg (fun m => (m.map S5Item.dF).sum) hcn_eq
  simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at hdF_b hdF_c
  have hit0'_dF : it0'.dF = 2 + itj.dF + cj.dF + it0.dF := by
    simp only [it0', op, S5Item.dF, s5OpsDF, s5OpDF]
  have hds_b := congrArg (fun m => (m.map S5Item.ds).sum) hbn_eq
  have hds_c := congrArg (fun m => (m.map S5Item.ds).sum) hcn_eq
  simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at hds_b hds_c
  have hit0'_ds : it0'.ds = (cj.deg - 2) + itj.ds + cj.ds + it0.ds := by
    simp only [it0', op, S5Item.ds, s5OpsDS, s5OpDS]
  have hsr_ge' : cj.deg - 2 ≤ sr := hsr_ge
  refine ⟨b_next, c_next, by omega, by omega, hbnlex, hbn_all, hbn_hd, hcnlex, hcn_all, hcn_hd,
    hbn_eq, hcn_eq,
    by clear * - hb_dsum hsum1 hsr_ge' hy3 hM2; omega,
    by clear * - hb_dsum hc_dsum hsum2; omega, ?_, ?_,
    by dsimp only [s5ItemsDS]; clear * - hds_b hds_c hit0'_ds hsr_ge'; omega,
    by dsimp only [s5ItemsDF]; clear * - hdF_b hdF_c hit0'_dF hM2; omega,
    by clear * - hsrc hsr_ge' hy3 hM2; omega,
    fun h => by have := hY3 h; clear * - this hsr_ge' hy3 hM2; omega,
    fun h => by clear * - h hsr_ge' hy3 hM2; omega, ?_, ?_⟩
  · have h1 := congrArg (fun m => m.map (fun it => it.deg + it.dbw)) hbn_eq
    have h2 := congrArg (fun m => (m.map S5Item.bExt).sum) hbn_eq
    have h3 := congrArg (fun m => (m.map S5Item.bExt).sum) hcn_eq
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h1 h2 h3
    have h0eq : it0'.deg + it0'.dbw = it0.deg + it0.dbw := by
      simp only [it0', op, S5Item.dbw, s5OpsDBW, s5OpDBW]; dsimp only [it0, itj, cj]; omega
    rw [h0eq] at h1
    have h1' : s5ItemsWMs b_next + {itj.deg + itj.dbw} = s5ItemsWMs b_cur := by
      have h1s := h1; rw [Multiset.cons_swap] at h1s
      have h1c := (Multiset.cons_inj_right (it0.deg + it0.dbw)).mp h1s
      dsimp only [s5ItemsWMs]; rw [add_comm, Multiset.singleton_add]; exact h1c
    have hb'_eq : it0'.bExt = (itj.deg + itj.dbw) ::ₘ (itj.bExt + cj.bExt) + it0.bExt := by
      simp only [it0', op, S5Item.bExt, S5Item.dbw, s5OpsBExt, s5OpBExt]
    rw [hb'_eq, ← Multiset.singleton_add] at h2
    have h23 : (itj.bExt + it0.bExt + cj.bExt) + (s5ItemsBExt b_next + s5ItemsBExt c_next) =
        (itj.bExt + it0.bExt + cj.bExt) + (s5ItemsBExt b_cur + s5ItemsBExt c_in + {itj.deg + itj.dbw}) := by
      dsimp only [s5ItemsBExt] at *
      calc (itj.bExt + it0.bExt + cj.bExt) + ((b_next.map S5Item.bExt).sum + (c_next.map S5Item.bExt).sum)
          = (itj.bExt + (it0.bExt + (b_next.map S5Item.bExt).sum)) + (cj.bExt + (c_next.map S5Item.bExt).sum) := by abel
        _ = (({itj.deg + itj.dbw} + (itj.bExt + cj.bExt) + it0.bExt) + (b_cur.map S5Item.bExt).sum) +
            (c_in.map S5Item.bExt).sum := by rw [h2, h3]
        _ = (itj.bExt + it0.bExt + cj.bExt) + ((b_cur.map S5Item.bExt).sum + (c_in.map S5Item.bExt).sum +
            {itj.deg + itj.dbw}) := by abel
    have h23' := add_left_cancel h23
    calc s5ItemsWMs b_next + s5ItemsBExt b_next + s5ItemsBExt c_next
        = s5ItemsWMs b_next + (s5ItemsBExt b_next + s5ItemsBExt c_next) := add_assoc _ _ _
      _ = s5ItemsWMs b_next + (s5ItemsBExt b_cur + s5ItemsBExt c_in + {itj.deg + itj.dbw}) := by rw [h23']
      _ = (s5ItemsWMs b_next + {itj.deg + itj.dbw}) + s5ItemsBExt b_cur + s5ItemsBExt c_in := by abel
      _ = s5ItemsWMs b_cur + s5ItemsBExt b_cur + s5ItemsBExt c_in := by rw [h1']
  · have h1 := congrArg (fun m => m.map (fun it => it.deg + it.dbc)) hcn_eq
    have h2 := congrArg (fun m => (m.map S5Item.cExt).sum) hbn_eq
    have h3 := congrArg (fun m => (m.map S5Item.cExt).sum) hcn_eq
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h1 h2 h3
    have hc'_eq : it0'.cExt = (cj.deg + cj.dbc) ::ₘ (itj.cExt + cj.cExt) + it0.cExt := by
      simp only [it0', op, S5Item.cExt, S5Item.dbc, s5OpsCExt, s5OpCExt]
    rw [hc'_eq, ← Multiset.singleton_add] at h2
    have h23 : (itj.cExt + it0.cExt + cj.cExt) + (s5ItemsCExt b_next + s5ItemsCExt c_next) =
        (itj.cExt + it0.cExt + cj.cExt) + (s5ItemsCExt b_cur + s5ItemsCExt c_in + {cj.deg + cj.dbc}) := by
      dsimp only [s5ItemsCExt] at *
      calc (itj.cExt + it0.cExt + cj.cExt) + ((b_next.map S5Item.cExt).sum + (c_next.map S5Item.cExt).sum)
          = (itj.cExt + (it0.cExt + (b_next.map S5Item.cExt).sum)) + (cj.cExt + (c_next.map S5Item.cExt).sum) := by abel
        _ = (({cj.deg + cj.dbc} + (itj.cExt + cj.cExt) + it0.cExt) + (b_cur.map S5Item.cExt).sum) +
            (c_in.map S5Item.cExt).sum := by rw [h2, h3]
        _ = (itj.cExt + it0.cExt + cj.cExt) + ((b_cur.map S5Item.cExt).sum + (c_in.map S5Item.cExt).sum +
            {cj.deg + cj.dbc}) := by abel
    have h23' := add_left_cancel h23
    have h1' : s5ItemsCMs c_next + {cj.deg + cj.dbc} = s5ItemsCMs c_in := by
      dsimp only [s5ItemsCMs]; rw [add_comm, Multiset.singleton_add]; exact h1
    calc s5ItemsCMs c_next + s5ItemsCExt b_next + s5ItemsCExt c_next
        = s5ItemsCMs c_next + (s5ItemsCExt b_next + s5ItemsCExt c_next) := add_assoc _ _ _
      _ = s5ItemsCMs c_next + (s5ItemsCExt b_cur + s5ItemsCExt c_in + {cj.deg + cj.dbc}) := by rw [h23']
      _ = (s5ItemsCMs c_next + {cj.deg + cj.dbc}) + s5ItemsCExt b_cur + s5ItemsCExt c_in := by abel
      _ = s5ItemsCMs c_in + s5ItemsCExt b_cur + s5ItemsCExt c_in := by rw [h1']
  · have hcf : (c_next.filter (fun it => it.deg < Y_top)).length ≤
        (c_in.filter (fun it => it.deg < Y_top)).length := by
      have h1 := congrArg (fun m => (m.filter (fun it : S5Item => decide (it.deg < Y_top))).card) hcn_eq
      simp only [Multiset.filter_cons, Multiset.filter_coe] at h1
      split_ifs at h1 <;> simp at h1 <;> omega
    dsimp only [s5ItemsDF] at hfilt ⊢; clear * - hcf hfilt hdF_b hdF_c hit0'_dF; omega
  · intro heqj hb0_3 hc0_3 hall
    subst heqj
    have hset_c : c_in.set 0 (c_in[0]'(by omega)) = c_in := List.set_getElem_self (by omega)
    have hbn0 : 3 ≤ (b_next[0]'(by omega)).deg := by
      have hne : b_next ≠ [] := by intro h; rw [h] at hbnl; simp at hbnl; omega
      simpa [List.head_eq_getElem hne] using hbn_hd hne
    have hcn0 : 3 ≤ (c_next[0]'(by omega)).deg := by
      have hne : c_next ≠ [] := by intro h; rw [h] at hcnl; simp at hcnl; omega
      simpa [List.head_eq_getElem hne] using hcn_hd hne
    have hstep := s5DcapAll_pop_step (delta := cj.deg - 2) b_cur c_in it0' (c_in[0]'(by omega)) hM2 hblen hclen hb0_3 hc0_3
      hjb1 hjbM (by simpa [b_next] using hbn0) (by simpa [c_next, hset_c] using hcn0) hall
      (by dsimp only [it0', it0, itj, cj] at hx2 ⊢; clear * - hlt he hx2; omega)
    simpa [b_next, c_next, hset_c] using hstep


private lemma s5_pk_step_pairC_lex {M c₁ b₁ sr Y_top jb jc : ℕ}
    (b_cur c_in : List S5Item)
    (hM2 : 2 ≤ M) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hc_all : ∀ it ∈ c_in, it.valid false)
    (hjbM : jb < M) (hjc1 : 1 ≤ jc) (hjcM : jc < M)
    (hb_keep3 : ∃ k, ∃ hkM : k < M, k ≠ jb ∧ 3 ≤ (b_cur[k]'(by omega)).deg)
    (hlt : (c_in[jc]'(by omega)).deg < (b_cur[jb]'(by omega)).deg)
    (he : (b_cur[jb]'(by omega)).deg - (c_in[jc]'(by omega)).deg ≤ (c_in[0]'(by omega)).deg - 3)
    (hsr_ge : (b_cur[jb]'(by omega)).deg - 2 ≤ sr)
    (hsum1 : (b_cur.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hsum2 : (b_cur.map S5Item.deg).sum + b₁ = (c_in.map S5Item.deg).sum + c₁)
    (hsrc : sr + 3 ≤ M + c₁) (hY3 : Y_top ≤ 3 → sr + 3 ≤ M + b₁)
    (hfilt : 2 * (c_in.filter (fun it : S5Item => it.deg < Y_top)).length ≤ s5ItemsDF b_cur + s5ItemsDF c_in) :
    let c0 := c_in[0]'(by omega)
    let itj := b_cur[jb]'(by omega)
    let cj := c_in[jc]'(by omega)
    let op : S5Op := S5Op.pairC itj.deg cj.deg itj.ops cj.ops
    let c0' : S5Item := ⟨c0.deg - (itj.deg - cj.deg), op :: c0.ops⟩
    ∃ (b_next c_next : List S5Item),
      b_next.length = M - 1 ∧ c_next.length = M - 1 ∧
      List.Pairwise s5LexItems b_next ∧
      (∀ it ∈ b_next, it.valid true) ∧ (∀ hne : b_next ≠ [], 3 ≤ (b_next.head hne).deg) ∧
      List.Pairwise s5LexItems c_next ∧
      (∀ it ∈ c_next, it.valid false) ∧ (∀ hne : c_next ≠ [], 3 ≤ (c_next.head hne).deg) ∧
      (itj ::ₘ (b_next : Multiset S5Item)) = (b_cur : Multiset S5Item) ∧
      (cj ::ₘ c0 ::ₘ (c_next : Multiset S5Item)) = (c0' ::ₘ (c_in : Multiset S5Item)) ∧
      (b_next.map S5Item.deg).sum = (2 * (M - 1) + 1) + (sr - (itj.deg - 2)) + c₁ ∧
      (b_next.map S5Item.deg).sum + b₁ = (c_next.map S5Item.deg).sum + c₁ ∧
      s5ItemsWMs b_next + s5ItemsBExt b_next + s5ItemsBExt c_next =
        s5ItemsWMs b_cur + s5ItemsBExt b_cur + s5ItemsBExt c_in ∧
      s5ItemsCMs c_next + s5ItemsCExt b_next + s5ItemsCExt c_next =
        s5ItemsCMs c_in + s5ItemsCExt b_cur + s5ItemsCExt c_in ∧
      (sr - (itj.deg - 2)) + s5ItemsDS b_next + s5ItemsDS c_next =
        sr + s5ItemsDS b_cur + s5ItemsDS c_in ∧
      (2 * (M - 1) + 1) + s5ItemsDF b_next + s5ItemsDF c_next =
        (2 * M + 1) + s5ItemsDF b_cur + s5ItemsDF c_in ∧
      (sr - (itj.deg - 2)) + 3 ≤ (M - 1) + c₁ ∧
      (Y_top ≤ 3 → (sr - (itj.deg - 2)) + 3 ≤ (M - 1) + b₁) ∧
      (sr + 3 ≤ M + b₁ → (sr - (itj.deg - 2)) + 3 ≤ (M - 1) + b₁) ∧
      2 * (c_next.filter (fun it : S5Item => it.deg < Y_top)).length ≤ s5ItemsDF b_next + s5ItemsDF c_next ∧
      (jb = jc → 3 ≤ (b_cur[0]'(by omega)).deg → 3 ≤ (c_in[0]'(by omega)).deg →
        sr ≤ s5DcapAll b_cur c_in → sr - (itj.deg - 2) ≤ s5DcapAll b_next c_next) := by
  intro c0 itj cj op c0'
  have hy2 : 2 ≤ cj.deg := (hc_all cj (List.getElem_mem _)).1
  have hx3 : 3 ≤ itj.deg := by dsimp only [itj, cj] at hy2 ⊢; omega
  have hc0'_val : c0'.valid false :=
    ⟨by dsimp only [c0', c0, itj, cj]; omega, rfl,
      ⟨hy2, hlt, (hb_all itj (List.getElem_mem _)).2, (hc_all cj (List.getElem_mem _)).2⟩,
      (hc_all c0 (List.getElem_mem _)).2⟩
  rcases listPopAt_props b_cur (j := jb) (by omega) with ⟨hbpl, hbpms⟩
  let b_next := s5SortItems (listPopAt b_cur jb)
  rcases s5SortItems_props (listPopAt b_cur jb) with ⟨hbnl, hbnms, hbnpw⟩
  have hbnlex := s5SortItems_pairwise_lex (listPopAt b_cur jb)
  change b_next.length = _ at hbnl
  have hbn_eq : (itj ::ₘ (b_next : Multiset S5Item)) = (b_cur : Multiset S5Item) := by
    rw [hbnms]; simpa [← Multiset.cons_coe] using hbpms
  rcases list_set_pop_ms c_in (jh := 0) (jp := jc) (by omega) (by omega) (by omega) c0' with
    ⟨hcpl, hcpms⟩
  let c_next := s5SortItems (listPopAt (c_in.set 0 c0') jc)
  rcases s5SortItems_props (listPopAt (c_in.set 0 c0') jc) with ⟨hcnl, hcnms, hcnpw⟩
  have hcnlex := s5SortItems_pairwise_lex (listPopAt (c_in.set 0 c0') jc)
  change c_next.length = _ at hcnl
  have hcn_eq : (cj ::ₘ c0 ::ₘ (c_next : Multiset S5Item)) = (c0' ::ₘ (c_in : Multiset S5Item)) := by
    rw [hcnms]; exact hcpms
  have hbn_all : ∀ it ∈ b_next, it.valid true := fun it hit => by
    have hm : it ∈ (itj ::ₘ (b_next : Multiset S5Item)) := by simp [hit]
    rw [hbn_eq] at hm; exact hb_all it (Multiset.mem_coe.mp hm)
  have hcn_all : ∀ it ∈ c_next, it.valid false := fun it hit => by
    have hm : it ∈ (cj ::ₘ c0 ::ₘ (c_next : Multiset S5Item)) := by simp [hit]
    rw [hcn_eq] at hm
    rcases Multiset.mem_cons.mp hm with rfl | hcur
    · exact hc0'_val
    · exact hc_all it (Multiset.mem_coe.mp hcur)
  rcases hb_keep3 with ⟨kb, hkbM, hkb_ne, hkb3⟩
  have hbk_in : (b_cur[kb]'(by omega)) ∈ b_next := by
    have h1 : b_cur[kb]'(by omega) ∈ listPopAt b_cur jb := by
      dsimp only [listPopAt]
      by_cases hlt_k : kb < jb
      · apply List.mem_append_left
        exact List.mem_iff_getElem.mpr ⟨kb, by simp [hblen]; omega, by simp⟩
      · apply List.mem_append_right
        exact List.mem_iff_getElem.mpr ⟨kb - (jb + 1), by simp [hblen]; omega,
          by simp only [List.getElem_drop]; congr 1; omega⟩
    exact Multiset.mem_coe.mp (by rw [hbnms]; exact Multiset.mem_coe.mpr h1)
  have hc0'_in : c0' ∈ c_next := by
    have h1 : c0' ∈ listPopAt (c_in.set 0 c0') jc := by
      dsimp only [listPopAt]; apply List.mem_append_left
      exact List.mem_iff_getElem.mpr ⟨0, by simp; omega, by rw [List.getElem_take, List.getElem_set_self]⟩
    exact Multiset.mem_coe.mp (by rw [hcnms]; exact Multiset.mem_coe.mpr h1)
  have hbn_hd : ∀ hne : b_next ≠ [], 3 ≤ (b_next.head hne).deg := fun hne => by
    have hge : (b_next.head hne).deg ≥ (b_cur[kb]'(by omega)).deg := by
      rcases s5e1_list_head_rel_of_pairwise hbnpw hne hbk_in with heq | hrel
      · rw [heq]
      · exact hrel
    omega
  have hcn_hd : ∀ hne : c_next ≠ [], 3 ≤ (c_next.head hne).deg := fun hne => by
    have hge : (c_next.head hne).deg ≥ c0'.deg := by
      rcases s5e1_list_head_rel_of_pairwise hcnpw hne hc0'_in with heq | hrel
      · rw [heq]
      · exact hrel
    dsimp only [c0', c0, itj, cj] at hge; omega
  have hb_dsum : (b_next.map S5Item.deg).sum + itj.deg = (b_cur.map S5Item.deg).sum := by
    have h1 := congrArg (fun m => (m.map S5Item.deg).sum) hbn_eq
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h1
    dsimp only [itj] at h1 ⊢; omega
  have hc_dsum : (c_next.map S5Item.deg).sum + itj.deg = (c_in.map S5Item.deg).sum := by
    have h1 := congrArg (fun m => (m.map S5Item.deg).sum) hcn_eq
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe, c0'] at h1
    dsimp only [c0, itj, cj] at h1 ⊢; omega
  have hdF_b := congrArg (fun m => (m.map S5Item.dF).sum) hbn_eq
  have hdF_c := congrArg (fun m => (m.map S5Item.dF).sum) hcn_eq
  simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at hdF_b hdF_c
  have hc0'_dF : c0'.dF = 2 + itj.dF + cj.dF + c0.dF := by
    simp only [c0', op, S5Item.dF, s5OpsDF, s5OpDF]
  have hds_b := congrArg (fun m => (m.map S5Item.ds).sum) hbn_eq
  have hds_c := congrArg (fun m => (m.map S5Item.ds).sum) hcn_eq
  simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at hds_b hds_c
  have hc0'_ds : c0'.ds = (itj.deg - 2) + itj.ds + cj.ds + c0.ds := by
    simp only [c0', op, S5Item.ds, s5OpsDS, s5OpDS]
  have hsr_ge' : itj.deg - 2 ≤ sr := hsr_ge
  refine ⟨b_next, c_next, by omega, by omega, hbnlex, hbn_all, hbn_hd, hcnlex, hcn_all, hcn_hd,
    hbn_eq, hcn_eq,
    by clear * - hb_dsum hsum1 hsr_ge' hx3 hM2; omega,
    by clear * - hb_dsum hc_dsum hsum2; omega, ?_, ?_,
    by dsimp only [s5ItemsDS]; clear * - hds_b hds_c hc0'_ds hsr_ge'; omega,
    by dsimp only [s5ItemsDF]; clear * - hdF_b hdF_c hc0'_dF hM2; omega,
    by clear * - hsrc hsr_ge' hx3 hM2; omega,
    fun h => by have := hY3 h; clear * - this hsr_ge' hx3 hM2; omega,
    fun h => by clear * - h hsr_ge' hx3 hM2; omega, ?_, ?_⟩
  · have h1 := congrArg (fun m => m.map (fun it => it.deg + it.dbw)) hbn_eq
    have h2 := congrArg (fun m => (m.map S5Item.bExt).sum) hbn_eq
    have h3 := congrArg (fun m => (m.map S5Item.bExt).sum) hcn_eq
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h1 h2 h3
    have hb'_eq : c0'.bExt = (itj.deg + itj.dbw) ::ₘ (itj.bExt + cj.bExt) + c0.bExt := by
      simp only [c0', op, S5Item.bExt, S5Item.dbw, s5OpsBExt, s5OpBExt]
    rw [hb'_eq, ← Multiset.singleton_add] at h3
    have h23 : (itj.bExt + cj.bExt + c0.bExt) + (s5ItemsBExt b_next + s5ItemsBExt c_next) =
        (itj.bExt + cj.bExt + c0.bExt) + (s5ItemsBExt b_cur + s5ItemsBExt c_in + {itj.deg + itj.dbw}) := by
      dsimp only [s5ItemsBExt] at *
      calc (itj.bExt + cj.bExt + c0.bExt) + ((b_next.map S5Item.bExt).sum + (c_next.map S5Item.bExt).sum)
          = (itj.bExt + (b_next.map S5Item.bExt).sum) + (cj.bExt + (c0.bExt + (c_next.map S5Item.bExt).sum)) := by abel
        _ = (b_cur.map S5Item.bExt).sum + (({itj.deg + itj.dbw} + (itj.bExt + cj.bExt) + c0.bExt) +
            (c_in.map S5Item.bExt).sum) := by rw [h2, h3]
        _ = (itj.bExt + cj.bExt + c0.bExt) + ((b_cur.map S5Item.bExt).sum + (c_in.map S5Item.bExt).sum +
            {itj.deg + itj.dbw}) := by abel
    have h23' := add_left_cancel h23
    have h1' : s5ItemsWMs b_next + {itj.deg + itj.dbw} = s5ItemsWMs b_cur := by
      dsimp only [s5ItemsWMs]; rw [add_comm, Multiset.singleton_add]; exact h1
    calc s5ItemsWMs b_next + s5ItemsBExt b_next + s5ItemsBExt c_next
        = s5ItemsWMs b_next + (s5ItemsBExt b_next + s5ItemsBExt c_next) := add_assoc _ _ _
      _ = s5ItemsWMs b_next + (s5ItemsBExt b_cur + s5ItemsBExt c_in + {itj.deg + itj.dbw}) := by rw [h23']
      _ = (s5ItemsWMs b_next + {itj.deg + itj.dbw}) + s5ItemsBExt b_cur + s5ItemsBExt c_in := by abel
      _ = s5ItemsWMs b_cur + s5ItemsBExt b_cur + s5ItemsBExt c_in := by rw [h1']
  · have h1 := congrArg (fun m => m.map (fun it => it.deg + it.dbc)) hcn_eq
    have h2 := congrArg (fun m => (m.map S5Item.cExt).sum) hbn_eq
    have h3 := congrArg (fun m => (m.map S5Item.cExt).sum) hcn_eq
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h1 h2 h3
    have h0eq : c0'.deg + c0'.dbc = c0.deg + c0.dbc := by
      simp only [c0', op, S5Item.dbc, s5OpsDBC, s5OpDBC]; dsimp only [c0, itj, cj]; omega
    rw [h0eq] at h1
    have h1' : s5ItemsCMs c_next + {cj.deg + cj.dbc} = s5ItemsCMs c_in := by
      have h1s := h1; rw [Multiset.cons_swap] at h1s
      have h1c := (Multiset.cons_inj_right (c0.deg + c0.dbc)).mp h1s
      dsimp only [s5ItemsCMs]; rw [add_comm, Multiset.singleton_add]; exact h1c
    have hc'_eq : c0'.cExt = (cj.deg + cj.dbc) ::ₘ (itj.cExt + cj.cExt) + c0.cExt := by
      simp only [c0', op, S5Item.cExt, S5Item.dbc, s5OpsCExt, s5OpCExt]
    rw [hc'_eq, ← Multiset.singleton_add] at h3
    have h23 : (itj.cExt + cj.cExt + c0.cExt) + (s5ItemsCExt b_next + s5ItemsCExt c_next) =
        (itj.cExt + cj.cExt + c0.cExt) + (s5ItemsCExt b_cur + s5ItemsCExt c_in + {cj.deg + cj.dbc}) := by
      dsimp only [s5ItemsCExt] at *
      calc (itj.cExt + cj.cExt + c0.cExt) + ((b_next.map S5Item.cExt).sum + (c_next.map S5Item.cExt).sum)
          = (itj.cExt + (b_next.map S5Item.cExt).sum) + (cj.cExt + (c0.cExt + (c_next.map S5Item.cExt).sum)) := by abel
        _ = (b_cur.map S5Item.cExt).sum + (({cj.deg + cj.dbc} + (itj.cExt + cj.cExt) + c0.cExt) +
            (c_in.map S5Item.cExt).sum) := by rw [h2, h3]
        _ = (itj.cExt + cj.cExt + c0.cExt) + ((b_cur.map S5Item.cExt).sum + (c_in.map S5Item.cExt).sum +
            {cj.deg + cj.dbc}) := by abel
    have h23' := add_left_cancel h23
    calc s5ItemsCMs c_next + s5ItemsCExt b_next + s5ItemsCExt c_next
        = s5ItemsCMs c_next + (s5ItemsCExt b_next + s5ItemsCExt c_next) := add_assoc _ _ _
      _ = s5ItemsCMs c_next + (s5ItemsCExt b_cur + s5ItemsCExt c_in + {cj.deg + cj.dbc}) := by rw [h23']
      _ = (s5ItemsCMs c_next + {cj.deg + cj.dbc}) + s5ItemsCExt b_cur + s5ItemsCExt c_in := by abel
      _ = s5ItemsCMs c_in + s5ItemsCExt b_cur + s5ItemsCExt c_in := by rw [h1']
  · have hcf : (c_next.filter (fun it => it.deg < Y_top)).length ≤
        (c_in.filter (fun it => it.deg < Y_top)).length + 1 := by
      have h1 := congrArg (fun m => (m.filter (fun it : S5Item => decide (it.deg < Y_top))).card) hcn_eq
      simp only [Multiset.filter_cons, Multiset.filter_coe] at h1
      split_ifs at h1 <;> simp at h1 <;> omega
    dsimp only [s5ItemsDF] at hfilt ⊢; clear * - hcf hfilt hdF_b hdF_c hc0'_dF; omega
  · intro heqj hb0_3 hc0_3 hall
    subst heqj
    have hset_b : b_cur.set 0 (b_cur[0]'(by omega)) = b_cur := List.set_getElem_self (by omega)
    have hbn0 : 3 ≤ (b_next[0]'(by omega)).deg := by
      have hne : b_next ≠ [] := by intro h; rw [h] at hbnl; simp at hbnl; omega
      simpa [List.head_eq_getElem hne] using hbn_hd hne
    have hcn0 : 3 ≤ (c_next[0]'(by omega)).deg := by
      have hne : c_next ≠ [] := by intro h; rw [h] at hcnl; simp at hcnl; omega
      simpa [List.head_eq_getElem hne] using hcn_hd hne
    have hstep := s5DcapAll_pop_step (delta := itj.deg - 2) b_cur c_in (b_cur[0]'(by omega)) c0' hM2 hblen hclen hb0_3 hc0_3
      hjc1 hjcM (by simpa [b_next, hset_b] using hbn0) (by simpa [c_next] using hcn0) hall
      (by dsimp only [c0', c0, itj, cj] at hy2 ⊢; clear * - hlt he hy2; omega)
    simpa [b_next, c_next, hset_b] using hstep


private lemma s5_pk_step_pairXX_lex {M c₁ b₁ sr Y_top x : ℕ}
    (b_cur c_in : List S5Item)
    (hM4 : 4 ≤ M) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hc_all : ∀ it ∈ c_in, it.valid false)
    (hbx : (b_cur[M - 1]'(by omega)).deg = x) (hcx : (c_in[M - 1]'(by omega)).deg = x)
    (hx2 : 2 ≤ x)
    (hb0_sub : 3 ≤ (b_cur[0]'(by omega)).deg - x)
    (hc0_sub : 2 ≤ (c_in[0]'(by omega)).deg - x)
    (hc_keep3 : 3 ≤ (c_in[0]'(by omega)).deg - x ∨ 3 ≤ (c_in[1]'(by omega)).deg)
    (hsr_ge : 2 * (x - 1) ≤ sr)
    (hsum1 : (b_cur.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hsum2 : (b_cur.map S5Item.deg).sum + b₁ = (c_in.map S5Item.deg).sum + c₁)
    (hsrc : sr + 3 ≤ M + c₁) (hY3 : Y_top ≤ 3 → sr + 3 ≤ M + b₁)
    (hfilt : 2 * (c_in.filter (fun it : S5Item => it.deg < Y_top)).length ≤ s5ItemsDF b_cur + s5ItemsDF c_in) :
    ∃ (b_next c_next : List S5Item),
      b_next.length = M - 1 ∧ c_next.length = M - 1 ∧
      List.Pairwise s5LexItems b_next ∧
      (∀ it ∈ b_next, it.valid true) ∧ (∀ hne : b_next ≠ [], 3 ≤ (b_next.head hne).deg) ∧
      List.Pairwise s5LexItems c_next ∧
      (∀ it ∈ c_next, it.valid false) ∧ (∀ hne : c_next ≠ [], 3 ≤ (c_next.head hne).deg) ∧
      (b_next.map S5Item.deg).sum = (2 * (M - 1) + 1) + (sr - 2 * (x - 1)) + c₁ ∧
      (b_next.map S5Item.deg).sum + b₁ = (c_next.map S5Item.deg).sum + c₁ ∧
      s5ItemsWMs b_next + s5ItemsBExt b_next + s5ItemsBExt c_next =
        s5ItemsWMs b_cur + s5ItemsBExt b_cur + s5ItemsBExt c_in ∧
      s5ItemsCMs c_next + s5ItemsCExt b_next + s5ItemsCExt c_next =
        s5ItemsCMs c_in + s5ItemsCExt b_cur + s5ItemsCExt c_in ∧
      (sr - 2 * (x - 1)) + s5ItemsDS b_next + s5ItemsDS c_next =
        sr + s5ItemsDS b_cur + s5ItemsDS c_in ∧
      (2 * (M - 1) + 1) + s5ItemsDF b_next + s5ItemsDF c_next =
        (2 * M + 1) + s5ItemsDF b_cur + s5ItemsDF c_in ∧
      (sr - 2 * (x - 1)) + 3 ≤ (M - 1) + c₁ ∧
      (Y_top ≤ 3 → (sr - 2 * (x - 1)) + 3 ≤ (M - 1) + b₁) ∧
      2 * (c_next.filter (fun it : S5Item => it.deg < Y_top)).length ≤ s5ItemsDF b_next + s5ItemsDF c_next ∧
      (3 ≤ (b_cur[0]'(by omega)).deg → 3 ≤ (c_in[0]'(by omega)).deg →
        sr ≤ s5DcapAll b_cur c_in → sr - 2 * (x - 1) ≤ s5DcapAll b_next c_next) := by
  let b0 := b_cur[0]'(by omega); let blast := b_cur[M - 1]'(by omega)
  let c0 := c_in[0]'(by omega); let clast := c_in[M - 1]'(by omega)
  let opW : S5Op := S5Op.attachC x clast.ops
  let opC : S5Op := S5Op.attachW x blast.ops
  let b0' : S5Item := ⟨b0.deg - x, opW :: b0.ops⟩
  let c0' : S5Item := ⟨c0.deg - x, opC :: c0.ops⟩
  have hb0'_val : b0'.valid true :=
    ⟨by dsimp only [b0', b0]; omega, rfl, ⟨hx2, (hc_all clast (List.getElem_mem _)).2⟩, (hb_all b0 (List.getElem_mem _)).2⟩
  have hc0'_val : c0'.valid false :=
    ⟨by dsimp only [c0', c0]; omega, rfl, ⟨hx2, (hb_all blast (List.getElem_mem _)).2⟩, (hc_all c0 (List.getElem_mem _)).2⟩
  rcases list_set_pop_ms b_cur (jh := 0) (jp := M - 1) (by omega) (by omega) (by omega) b0' with ⟨hbpl, hbpms⟩
  let b_next := s5SortItems (listPopAt (b_cur.set 0 b0') (M - 1))
  rcases s5SortItems_props (listPopAt (b_cur.set 0 b0') (M - 1)) with ⟨hbnl, hbnms, hbnpw⟩
  have hbnlex := s5SortItems_pairwise_lex (listPopAt (b_cur.set 0 b0') (M - 1))
  change b_next.length = _ at hbnl
  have hbn_eq : (blast ::ₘ b0 ::ₘ (b_next : Multiset S5Item)) = (b0' ::ₘ (b_cur : Multiset S5Item)) := by
    rw [hbnms]; exact hbpms
  rcases list_set_pop_ms c_in (jh := 0) (jp := M - 1) (by omega) (by omega) (by omega) c0' with ⟨hcpl, hcpms⟩
  let c_next := s5SortItems (listPopAt (c_in.set 0 c0') (M - 1))
  rcases s5SortItems_props (listPopAt (c_in.set 0 c0') (M - 1)) with ⟨hcnl, hcnms, hcnpw⟩
  have hcnlex := s5SortItems_pairwise_lex (listPopAt (c_in.set 0 c0') (M - 1))
  change c_next.length = _ at hcnl
  have hcn_eq : (clast ::ₘ c0 ::ₘ (c_next : Multiset S5Item)) = (c0' ::ₘ (c_in : Multiset S5Item)) := by
    rw [hcnms]; exact hcpms
  have hbn_all : ∀ it ∈ b_next, it.valid true := fun it hit => by
    have hm : it ∈ (blast ::ₘ b0 ::ₘ (b_next : Multiset S5Item)) := by simp [hit]
    rw [hbn_eq] at hm; rcases Multiset.mem_cons.mp hm with rfl | hcur; exact hb0'_val; exact hb_all it (Multiset.mem_coe.mp hcur)
  have hcn_all : ∀ it ∈ c_next, it.valid false := fun it hit => by
    have hm : it ∈ (clast ::ₘ c0 ::ₘ (c_next : Multiset S5Item)) := by simp [hit]
    rw [hcn_eq] at hm; rcases Multiset.mem_cons.mp hm with rfl | hcur; exact hc0'_val; exact hc_all it (Multiset.mem_coe.mp hcur)
  have hb0'_in : b0' ∈ b_next := by
    have h1 : b0' ∈ listPopAt (b_cur.set 0 b0') (M - 1) := by
      dsimp only [listPopAt]; apply List.mem_append_left
      exact List.mem_iff_getElem.mpr ⟨0, by simp; omega, by rw [List.getElem_take, List.getElem_set_self]⟩
    exact Multiset.mem_coe.mp (by rw [hbnms]; exact Multiset.mem_coe.mpr h1)
  have hc0'_in : c0' ∈ c_next := by
    have h1 : c0' ∈ listPopAt (c_in.set 0 c0') (M - 1) := by
      dsimp only [listPopAt]; apply List.mem_append_left
      exact List.mem_iff_getElem.mpr ⟨0, by simp; omega, by rw [List.getElem_take, List.getElem_set_self]⟩
    exact Multiset.mem_coe.mp (by rw [hcnms]; exact Multiset.mem_coe.mpr h1)
  have hc1_in : (c_in[1]'(by omega)) ∈ c_next := by
    have h1 : c_in[1]'(by omega) ∈ listPopAt (c_in.set 0 c0') (M - 1) := by
      dsimp only [listPopAt]; apply List.mem_append_left
      exact List.mem_iff_getElem.mpr ⟨1, by simp [hclen]; omega,
        by rw [List.getElem_take, List.getElem_set_ne (by omega)]⟩
    exact Multiset.mem_coe.mp (by rw [hcnms]; exact Multiset.mem_coe.mpr h1)
  have hbn_hd : ∀ hne : b_next ≠ [], 3 ≤ (b_next.head hne).deg := fun hne => by
    have hge : (b_next.head hne).deg ≥ b0'.deg := by
      rcases s5e1_list_head_rel_of_pairwise hbnpw hne hb0'_in with heq | hrel; rw [heq]; exact hrel
    dsimp only [b0', b0] at hge; omega
  have hcn_hd : ∀ hne : c_next ≠ [], 3 ≤ (c_next.head hne).deg := fun hne => by
    rcases hc_keep3 with h03 | h13
    · have hge : (c_next.head hne).deg ≥ c0'.deg := by
        rcases s5e1_list_head_rel_of_pairwise hcnpw hne hc0'_in with heq | hrel; rw [heq]; exact hrel
      dsimp only [c0', c0] at hge; omega
    · have hge : (c_next.head hne).deg ≥ (c_in[1]'(by omega)).deg := by
        rcases s5e1_list_head_rel_of_pairwise hcnpw hne hc1_in with heq | hrel; rw [heq]; exact hrel
      omega
  have hb_dsum : (b_next.map S5Item.deg).sum + 2 * x = (b_cur.map S5Item.deg).sum := by
    have h1 := congrArg (fun m => (m.map S5Item.deg).sum) hbn_eq
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe, b0'] at h1
    dsimp only [b0, blast] at h1; clear * - h1 hbx hb0_sub; omega
  have hc_dsum : (c_next.map S5Item.deg).sum + 2 * x = (c_in.map S5Item.deg).sum := by
    have h1 := congrArg (fun m => (m.map S5Item.deg).sum) hcn_eq
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe, c0'] at h1
    dsimp only [c0, clast] at h1; clear * - h1 hcx hc0_sub; omega
  have hdF_b := congrArg (fun m => (m.map S5Item.dF).sum) hbn_eq
  have hdF_c := congrArg (fun m => (m.map S5Item.dF).sum) hcn_eq
  simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at hdF_b hdF_c
  have hb0'_dF : b0'.dF = 1 + clast.dF + b0.dF := by simp only [b0', opW, S5Item.dF, s5OpsDF, s5OpDF]
  have hc0'_dF : c0'.dF = 1 + blast.dF + c0.dF := by simp only [c0', opC, S5Item.dF, s5OpsDF, s5OpDF]
  have hds_b := congrArg (fun m => (m.map S5Item.ds).sum) hbn_eq
  have hds_c := congrArg (fun m => (m.map S5Item.ds).sum) hcn_eq
  simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at hds_b hds_c
  have hb0'_ds : b0'.ds = (x - 1) + clast.ds + b0.ds := by simp only [b0', opW, S5Item.ds, s5OpsDS, s5OpDS]
  have hc0'_ds : c0'.ds = (x - 1) + blast.ds + c0.ds := by simp only [c0', opC, S5Item.ds, s5OpsDS, s5OpDS]
  refine ⟨b_next, c_next, by omega, by omega, hbnlex, hbn_all, hbn_hd, hcnlex, hcn_all, hcn_hd,
    by clear * - hb_dsum hsum1 hsr_ge hx2 hM4; omega,
    by clear * - hb_dsum hc_dsum hsum2; omega, ?_, ?_,
    by dsimp only [s5ItemsDS]; clear * - hds_b hds_c hb0'_ds hc0'_ds hsr_ge hx2; omega,
    by dsimp only [s5ItemsDF]; clear * - hdF_b hdF_c hb0'_dF hc0'_dF hM4; omega,
    by clear * - hsrc hx2 hM4; omega,
    fun h => by have := hY3 h; clear * - this hx2 hM4; omega, ?_, ?_⟩
  · have h1 := congrArg (fun m => m.map (fun it => it.deg + it.dbw)) hbn_eq
    have h2 := congrArg (fun m => (m.map S5Item.bExt).sum) hbn_eq
    have h3 := congrArg (fun m => (m.map S5Item.bExt).sum) hcn_eq
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h1 h2 h3
    have h0eq : b0'.deg + b0'.dbw = b0.deg + b0.dbw := by
      simp only [b0', opW, S5Item.dbw, s5OpsDBW, s5OpDBW]; dsimp only [b0]; omega
    rw [h0eq] at h1
    have h1' : s5ItemsWMs b_next + {blast.deg + blast.dbw} = s5ItemsWMs b_cur := by
      have h1s := h1; rw [Multiset.cons_swap] at h1s
      have h1c := (Multiset.cons_inj_right (b0.deg + b0.dbw)).mp h1s
      dsimp only [s5ItemsWMs]; rw [add_comm, Multiset.singleton_add]; exact h1c
    have hb'_eq : b0'.bExt = clast.bExt + b0.bExt := by simp only [b0', opW, S5Item.bExt, s5OpsBExt, s5OpBExt]
    have hc'_eq : c0'.bExt = (blast.deg + blast.dbw) ::ₘ blast.bExt + c0.bExt := by
      simp only [c0', opC, S5Item.bExt, S5Item.dbw, s5OpsBExt, s5OpBExt, blast, hbx]
    rw [hb'_eq] at h2; rw [hc'_eq, ← Multiset.singleton_add] at h3
    have h23 : (blast.bExt + b0.bExt + clast.bExt + c0.bExt) + (s5ItemsBExt b_next + s5ItemsBExt c_next) =
        (blast.bExt + b0.bExt + clast.bExt + c0.bExt) + (s5ItemsBExt b_cur + s5ItemsBExt c_in + {blast.deg + blast.dbw}) := by
      dsimp only [s5ItemsBExt] at *
      calc (blast.bExt + b0.bExt + clast.bExt + c0.bExt) + ((b_next.map S5Item.bExt).sum + (c_next.map S5Item.bExt).sum)
          = (blast.bExt + (b0.bExt + (b_next.map S5Item.bExt).sum)) + (clast.bExt + (c0.bExt + (c_next.map S5Item.bExt).sum)) := by abel
        _ = (clast.bExt + b0.bExt + (b_cur.map S5Item.bExt).sum) + (({blast.deg + blast.dbw} + blast.bExt + c0.bExt) + (c_in.map S5Item.bExt).sum) := by rw [h2, h3]
        _ = (blast.bExt + b0.bExt + clast.bExt + c0.bExt) + ((b_cur.map S5Item.bExt).sum + (c_in.map S5Item.bExt).sum + {blast.deg + blast.dbw}) := by abel
    have h23' := add_left_cancel h23
    calc s5ItemsWMs b_next + s5ItemsBExt b_next + s5ItemsBExt c_next
        = s5ItemsWMs b_next + (s5ItemsBExt b_next + s5ItemsBExt c_next) := add_assoc _ _ _
      _ = s5ItemsWMs b_next + (s5ItemsBExt b_cur + s5ItemsBExt c_in + {blast.deg + blast.dbw}) := by rw [h23']
      _ = (s5ItemsWMs b_next + {blast.deg + blast.dbw}) + s5ItemsBExt b_cur + s5ItemsBExt c_in := by abel
      _ = s5ItemsWMs b_cur + s5ItemsBExt b_cur + s5ItemsBExt c_in := by rw [h1']
  · have h1 := congrArg (fun m => m.map (fun it => it.deg + it.dbc)) hcn_eq
    have h2 := congrArg (fun m => (m.map S5Item.cExt).sum) hbn_eq
    have h3 := congrArg (fun m => (m.map S5Item.cExt).sum) hcn_eq
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h1 h2 h3
    have h0eq : c0'.deg + c0'.dbc = c0.deg + c0.dbc := by
      simp only [c0', opC, S5Item.dbc, s5OpsDBC, s5OpDBC]; dsimp only [c0]; omega
    rw [h0eq] at h1
    have h1' : s5ItemsCMs c_next + {clast.deg + clast.dbc} = s5ItemsCMs c_in := by
      have h1s := h1; rw [Multiset.cons_swap] at h1s
      have h1c := (Multiset.cons_inj_right (c0.deg + c0.dbc)).mp h1s
      dsimp only [s5ItemsCMs]; rw [add_comm, Multiset.singleton_add]; exact h1c
    have hb'_eq : b0'.cExt = (clast.deg + clast.dbc) ::ₘ clast.cExt + b0.cExt := by
      simp only [b0', opW, S5Item.cExt, S5Item.dbc, s5OpsCExt, s5OpCExt, clast, hcx]
    have hc'_eq : c0'.cExt = blast.cExt + c0.cExt := by simp only [c0', opC, S5Item.cExt, s5OpsCExt, s5OpCExt]
    rw [hb'_eq, ← Multiset.singleton_add] at h2; rw [hc'_eq] at h3
    have h23 : (blast.cExt + b0.cExt + clast.cExt + c0.cExt) + (s5ItemsCExt b_next + s5ItemsCExt c_next) =
        (blast.cExt + b0.cExt + clast.cExt + c0.cExt) + (s5ItemsCExt b_cur + s5ItemsCExt c_in + {clast.deg + clast.dbc}) := by
      dsimp only [s5ItemsCExt] at *
      calc (blast.cExt + b0.cExt + clast.cExt + c0.cExt) + ((b_next.map S5Item.cExt).sum + (c_next.map S5Item.cExt).sum)
          = (blast.cExt + (b0.cExt + (b_next.map S5Item.cExt).sum)) + (clast.cExt + (c0.cExt + (c_next.map S5Item.cExt).sum)) := by abel
        _ = (({clast.deg + clast.dbc} + clast.cExt + b0.cExt) + (b_cur.map S5Item.cExt).sum) + (blast.cExt + c0.cExt + (c_in.map S5Item.cExt).sum) := by rw [h2, h3]
        _ = (blast.cExt + b0.cExt + clast.cExt + c0.cExt) + ((b_cur.map S5Item.cExt).sum + (c_in.map S5Item.cExt).sum + {clast.deg + clast.dbc}) := by abel
    have h23' := add_left_cancel h23
    calc s5ItemsCMs c_next + s5ItemsCExt b_next + s5ItemsCExt c_next
        = s5ItemsCMs c_next + (s5ItemsCExt b_next + s5ItemsCExt c_next) := add_assoc _ _ _
      _ = s5ItemsCMs c_next + (s5ItemsCExt b_cur + s5ItemsCExt c_in + {clast.deg + clast.dbc}) := by rw [h23']
      _ = (s5ItemsCMs c_next + {clast.deg + clast.dbc}) + s5ItemsCExt b_cur + s5ItemsCExt c_in := by abel
      _ = s5ItemsCMs c_in + s5ItemsCExt b_cur + s5ItemsCExt c_in := by rw [h1']
  · have hcf : (c_next.filter (fun it => it.deg < Y_top)).length ≤
        (c_in.filter (fun it => it.deg < Y_top)).length + 1 := by
      have h1 := congrArg (fun m => (m.filter (fun it : S5Item => decide (it.deg < Y_top))).card) hcn_eq
      simp only [Multiset.filter_cons, Multiset.filter_coe] at h1
      split_ifs at h1 <;> simp at h1 <;> omega
    dsimp only [s5ItemsDF] at hfilt ⊢; clear * - hcf hfilt hdF_b hdF_c hb0'_dF hc0'_dF; omega
  · intro hb0_3 hc0_3 hall
    have hbn0 : 3 ≤ (b_next[0]'(by omega)).deg := by
      have hne : b_next ≠ [] := by intro h; rw [h] at hbnl; simp at hbnl; omega
      simpa [List.head_eq_getElem hne] using hbn_hd hne
    have hcn0 : 3 ≤ (c_next[0]'(by omega)).deg := by
      have hne : c_next ≠ [] := by intro h; rw [h] at hcnl; simp at hcnl; omega
      simpa [List.head_eq_getElem hne] using hcn_hd hne
    -- Drop in min(b0-2, c0-2) is x and index M-1 drops x-2, total at most 2*(x-1).
    have h1 := s5DcapAll_add_one_eq b_cur c_in (by omega) hblen hclen hb0_3 hc0_3
    let b1 := listPopAt (b_cur.set 0 b0') (M - 1)
    let c1 := listPopAt (c_in.set 0 c0') (M - 1)
    have hb1l : b1.length = M - 1 := by
      have := (listPopAt_props (b_cur.set 0 b0') (j := M - 1) (by simp [hblen]; omega)).1; simp [hblen] at this; exact this
    have hc1l : c1.length = M - 1 := by
      have := (listPopAt_props (c_in.set 0 c0') (j := M - 1) (by simp [hclen]; omega)).1; simp [hclen] at this; exact this
    have h3 := s5DcapAll_sort_ge b1 c1
      (by omega) hb1l hc1l (by simpa [b_next] using hbn0) (by simpa [c_next] using hcn0)
    have htight : (((b_cur.map (fun it => it.deg - 2)).zip (c_in.map (fun it => it.deg - 2))).map
        (fun p => min p.1 p.2)).sum ≤
        (((b1.map (fun it => it.deg - 2)).zip
          (c1.map (fun it => it.deg - 2))).map
          (fun p => min p.1 p.2)).sum + 2 * (x - 1) := by
      let f : Fin M → ℕ := fun i => min ((b_cur[i.val]'(by omega)).deg - 2) ((c_in[i.val]'(by omega)).deg - 2)
      let g : Fin (M - 1) → ℕ := fun i => min ((b1[i.val]'(by omega)).deg - 2) ((c1[i.val]'(by omega)).deg - 2)
      have hL : (((b_cur.map (fun it => it.deg - 2)).zip (c_in.map (fun it => it.deg - 2))).map (fun p => min p.1 p.2)).sum =
          ∑ i : Fin M, f i := by rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hblen, hclen]); intro i hi _; simp [f]
      have hR : (((b1.map (fun it => it.deg - 2)).zip (c1.map (fun it => it.deg - 2))).map (fun p => min p.1 p.2)).sum =
          ∑ i : Fin (M - 1), g i := by rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hb1l, hc1l]); intro i hi _; simp [g]
      rw [hL, hR]
      have hM_eq : M = (M - 1) + 1 := by omega
      have hsp := Fintype.sum_equiv (finCongr hM_eq) f (fun i => f ⟨i.val, by omega⟩) (fun _ => rfl)
      rw [hsp, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc]
      have h0_mem : (⟨0, by omega⟩ : Fin (M - 1)) ∈ (Finset.univ : Finset (Fin (M - 1))) := Finset.mem_univ _
      rw [← Finset.add_sum_erase _ _ h0_mem, ← Finset.add_sum_erase _ g h0_mem]
      have hmid : ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin (M - 1)), f ⟨i.val, by omega⟩ =
          ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin (M - 1)), g i := by
        refine Finset.sum_congr rfl (fun i hi => ?_)
        have hi0 : i.val ≠ 0 := fun h => (Finset.ne_of_mem_erase hi) (Fin.ext h)
        have hlt : i.val < M - 1 := i.isLt
        have hb1i : b1[i.val]'(by omega) = b_cur[i.val]'(by omega) := by
          have h1 := s5e1_listPopAt_getElem (b_cur.set 0 b0') (j := M - 1) (i := i.val) (by simp [hblen]; omega) (by omega)
          change b1[i.val]'(by omega) = _ at h1; rw [h1, if_pos hlt, List.getElem_set_ne (Ne.symm hi0)]
        have hc1i : c1[i.val]'(by omega) = c_in[i.val]'(by omega) := by
          have h1 := s5e1_listPopAt_getElem (c_in.set 0 c0') (j := M - 1) (i := i.val) (by simp [hclen]; omega) (by omega)
          change c1[i.val]'(by omega) = _ at h1; rw [h1, if_pos hlt, List.getElem_set_ne (Ne.symm hi0)]
        dsimp only [f, g]; rw [hb1i, hc1i]
      rw [hmid]
      have hb10 : b1[0]'(by omega) = b0' := by
        have h1 := s5e1_listPopAt_getElem (b_cur.set 0 b0') (j := M - 1) (i := 0) (by simp [hblen]; omega) (by omega)
        change b1[0]'(by omega) = _ at h1; rw [h1, if_pos (by omega), List.getElem_set_self]
      have hc10 : c1[0]'(by omega) = c0' := by
        have h1 := s5e1_listPopAt_getElem (c_in.set 0 c0') (j := M - 1) (i := 0) (by simp [hclen]; omega) (by omega)
        change c1[0]'(by omega) = _ at h1; rw [h1, if_pos (by omega), List.getElem_set_self]
      have hlast : f ⟨M - 1, by omega⟩ = x - 2 := by dsimp only [f]; rw [hbx, hcx]; omega
      have h0le : f ⟨0, by omega⟩ ≤ g ⟨0, by omega⟩ + x := by
        dsimp only [f, g]; rw [hb10, hc10]; dsimp only [b0', c0', b0, c0]; clear * - hb0_sub hc0_sub; omega
      have hfin_last : f ⟨(Fin.last (M - 1)).val, by omega⟩ = x - 2 := by simpa using hlast
      rw [hfin_last]; dsimp only; clear * - h0le hx2; omega
    change _ ≤ s5DcapAll b_next c_next + 1 at h3
    clear * - h1 h3 htight hall; omega


private lemma s5_pk_step_b2c1_lex {M c₁ b₁ : ℕ}
    (b_cur c_in : List S5Item)
    (hM4 : 4 ≤ M) (hc1 : 1 ≤ c₁) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) c_in)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hc_all : ∀ it ∈ c_in, it.valid false)
    (hb_last : (b_cur[M - 1]'(by omega)).deg = 2) (hc_last : (c_in[M - 1]'(by omega)).deg = 2)
    (hc1_eq2 : (c_in[1]'(by omega)).deg = 2)
    (hb0_ge5 : 5 ≤ (b_cur[0]'(by omega)).deg) (hc0_ge4 : 4 ≤ (c_in[0]'(by omega)).deg)
    (hsum1 : (b_cur.map S5Item.deg).sum = (2 * M + 1) + 1 + c₁)
    (hsum2 : (b_cur.map S5Item.deg).sum + b₁ = (c_in.map S5Item.deg).sum + c₁) :
    ∃ (b_next c_next : List S5Item) (_ : b_next.length = M - 1) (_ : c_next.length = M - 1),
      List.Pairwise s5LexItems b_next ∧
      (∀ it ∈ b_next, it.valid true) ∧ (∀ hne : b_next ≠ [], 3 ≤ (b_next.head hne).deg) ∧
      List.Pairwise s5LexItems c_next ∧
      (∀ it ∈ c_next, it.valid false) ∧ (∀ hne : c_next ≠ [], 3 ≤ (c_next.head hne).deg) ∧
      0 < (c_next[0]'(by omega)).dF ∧
      (b_next.map S5Item.deg).sum = (2 * (M - 1) + 1) + 0 + (c₁ - 1) ∧
      (b_next.map S5Item.deg).sum + b₁ = (c_next.map S5Item.deg).sum + (c₁ - 1) ∧
      s5ItemsWMs b_next + s5ItemsBExt b_next + s5ItemsBExt c_next =
        s5ItemsWMs b_cur + s5ItemsBExt b_cur + s5ItemsBExt c_in ∧
      s5ItemsCMs c_next + s5ItemsCExt b_next + s5ItemsCExt c_next + Multiset.replicate (c₁ - 1) 1 =
        s5ItemsCMs c_in + s5ItemsCExt b_cur + s5ItemsCExt c_in + Multiset.replicate c₁ 1 ∧
      0 + s5ItemsDS b_next + s5ItemsDS c_next = 1 + s5ItemsDS b_cur + s5ItemsDS c_in ∧
      (2 * (M - 1) + 1) + s5ItemsDF b_next + s5ItemsDF c_next + (c₁ - 1) =
        (2 * M + 1) + s5ItemsDF b_cur + s5ItemsDF c_in + c₁ := by
  let b0 := b_cur[0]'(by omega); let blast := b_cur[M - 1]'(by omega)
  let c0 := c_in[0]'(by omega); let clast := c_in[M - 1]'(by omega)
  let opW : S5Op := S5Op.attachC 2 clast.ops
  let opC : S5Op := S5Op.b2c1 blast.ops
  let b0' : S5Item := ⟨b0.deg - 2, opW :: b0.ops⟩
  let c0' : S5Item := ⟨c0.deg - 1, opC :: c0.ops⟩
  have hb0'_val : b0'.valid true :=
    ⟨by dsimp only [b0', b0]; omega, rfl, ⟨le_rfl, (hc_all clast (List.getElem_mem _)).2⟩, (hb_all b0 (List.getElem_mem _)).2⟩
  have hc0'_val : c0'.valid false :=
    ⟨by dsimp only [c0', c0]; omega, rfl, (hb_all blast (List.getElem_mem _)).2, (hc_all c0 (List.getElem_mem _)).2⟩
  rcases list_set_pop_ms b_cur (jh := 0) (jp := M - 1) (by omega) (by omega) (by omega) b0' with ⟨hbpl, hbpms⟩
  let b_next := s5SortItems (listPopAt (b_cur.set 0 b0') (M - 1))
  rcases s5SortItems_props (listPopAt (b_cur.set 0 b0') (M - 1)) with ⟨hbnl, hbnms, hbnpw⟩
  have hbnlex := s5SortItems_pairwise_lex (listPopAt (b_cur.set 0 b0') (M - 1))
  change b_next.length = _ at hbnl
  have hbn_eq : (blast ::ₘ b0 ::ₘ (b_next : Multiset S5Item)) = (b0' ::ₘ (b_cur : Multiset S5Item)) := by
    rw [hbnms]; exact hbpms
  rcases list_set_pop_ms c_in (jh := 0) (jp := M - 1) (by omega) (by omega) (by omega) c0' with ⟨hcpl, hcpms⟩
  let c_next := s5SortItems (listPopAt (c_in.set 0 c0') (M - 1))
  rcases s5SortItems_props (listPopAt (c_in.set 0 c0') (M - 1)) with ⟨hcnl, hcnms, hcnpw⟩
  have hcnlex := s5SortItems_pairwise_lex (listPopAt (c_in.set 0 c0') (M - 1))
  change c_next.length = _ at hcnl
  have hcn_eq : (clast ::ₘ c0 ::ₘ (c_next : Multiset S5Item)) = (c0' ::ₘ (c_in : Multiset S5Item)) := by
    rw [hcnms]; exact hcpms
  have hbn_all : ∀ it ∈ b_next, it.valid true := fun it hit => by
    have hm : it ∈ (blast ::ₘ b0 ::ₘ (b_next : Multiset S5Item)) := by simp [hit]
    rw [hbn_eq] at hm; rcases Multiset.mem_cons.mp hm with rfl | hcur; exact hb0'_val; exact hb_all it (Multiset.mem_coe.mp hcur)
  have hcn_all : ∀ it ∈ c_next, it.valid false := fun it hit => by
    have hm : it ∈ (clast ::ₘ c0 ::ₘ (c_next : Multiset S5Item)) := by simp [hit]
    rw [hcn_eq] at hm; rcases Multiset.mem_cons.mp hm with rfl | hcur; exact hc0'_val; exact hc_all it (Multiset.mem_coe.mp hcur)
  have hb0'_in : b0' ∈ b_next := by
    have h1 : b0' ∈ listPopAt (b_cur.set 0 b0') (M - 1) := by
      dsimp only [listPopAt]; apply List.mem_append_left
      exact List.mem_iff_getElem.mpr ⟨0, by simp; omega, by rw [List.getElem_take, List.getElem_set_self]⟩
    exact Multiset.mem_coe.mp (by rw [hbnms]; exact Multiset.mem_coe.mpr h1)
  have hc0'_in : c0' ∈ c_next := by
    have h1 : c0' ∈ listPopAt (c_in.set 0 c0') (M - 1) := by
      dsimp only [listPopAt]; apply List.mem_append_left
      exact List.mem_iff_getElem.mpr ⟨0, by simp; omega, by rw [List.getElem_take, List.getElem_set_self]⟩
    exact Multiset.mem_coe.mp (by rw [hcnms]; exact Multiset.mem_coe.mpr h1)
  have hbn_hd : ∀ hne : b_next ≠ [], 3 ≤ (b_next.head hne).deg := fun hne => by
    have hge : (b_next.head hne).deg ≥ b0'.deg := by
      rcases s5e1_list_head_rel_of_pairwise hbnpw hne hb0'_in with heq | hrel; rw [heq]; exact hrel
    dsimp only [b0', b0] at hge; omega
  have hcn_hd : ∀ hne : c_next ≠ [], 3 ≤ (c_next.head hne).deg := fun hne => by
    have hge : (c_next.head hne).deg ≥ c0'.deg := by
      rcases s5e1_list_head_rel_of_pairwise hcnpw hne hc0'_in with heq | hrel; rw [heq]; exact hrel
    dsimp only [c0', c0] at hge; omega
  have hcn0_df : 0 < (c_next[0]'(by omega)).dF := by
    have hmem : (c_next[0]'(by omega)) ∈ listPopAt (c_in.set 0 c0') (M - 1) :=
      Multiset.mem_coe.mp (by rw [← hcnms]; exact Multiset.mem_coe.mpr (List.getElem_mem _))
    rcases List.mem_iff_getElem.mp hmem with ⟨i, hi, heq⟩
    have hi_lt : i < M - 1 := by
      have := (listPopAt_props (c_in.set 0 c0') (j := M - 1) (by simp [hclen]; omega)).1
      simp [hclen] at this; omega
    have hdeg3 : 3 ≤ (c_next[0]'(by omega)).deg := by
      have hne : c_next ≠ [] := by intro h; rw [h] at hcnl; simp at hcnl; omega
      simpa [List.head_eq_getElem hne] using hcn_hd hne
    by_cases hi0 : i = 0
    · subst hi0
      have hget : (listPopAt (c_in.set 0 c0') (M - 1))[0]'hi = c0' := by
        rw [s5e1_listPopAt_getElem (c_in.set 0 c0') (j := M - 1) (i := 0) (by simp [hclen]; omega) hi,
          if_pos (by omega), List.getElem_set_self]
      rw [← heq, hget]; simp only [c0', opC, S5Item.dF, s5OpsDF, s5OpDF]; omega
    · exfalso
      have hget : (listPopAt (c_in.set 0 c0') (M - 1))[i]'hi = c_in[i]'(by omega) := by
        rw [s5e1_listPopAt_getElem (c_in.set 0 c0') (j := M - 1) (i := i) (by simp [hclen]; omega) hi,
          if_pos hi_lt, List.getElem_set_ne (Ne.symm hi0)]
      rw [hget] at heq; rw [← heq] at hdeg3
      have hle2 : (c_in[i]'(by omega)).deg ≤ 2 := by
        by_cases hi1 : i = 1
        · subst hi1; omega
        · have := list_pairwise_ge_getElem hcpw (i := 1) (j := i) (by omega) (by omega); omega
      omega
  have hb_dsum : (b_next.map S5Item.deg).sum + 4 = (b_cur.map S5Item.deg).sum := by
    have h1 := congrArg (fun m => (m.map S5Item.deg).sum) hbn_eq
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe, b0'] at h1
    dsimp only [b0, blast] at h1; clear * - h1 hb_last hb0_ge5; omega
  have hc_dsum : (c_next.map S5Item.deg).sum + 3 = (c_in.map S5Item.deg).sum := by
    have h1 := congrArg (fun m => (m.map S5Item.deg).sum) hcn_eq
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe, c0'] at h1
    dsimp only [c0, clast] at h1; clear * - h1 hc_last hc0_ge4; omega
  have hdF_b := congrArg (fun m => (m.map S5Item.dF).sum) hbn_eq
  have hdF_c := congrArg (fun m => (m.map S5Item.dF).sum) hcn_eq
  simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at hdF_b hdF_c
  have hb0'_dF : b0'.dF = 1 + clast.dF + b0.dF := by simp only [b0', opW, S5Item.dF, s5OpsDF, s5OpDF]
  have hc0'_dF : c0'.dF = 2 + blast.dF + c0.dF := by simp only [c0', opC, S5Item.dF, s5OpsDF, s5OpDF]
  have hds_b := congrArg (fun m => (m.map S5Item.ds).sum) hbn_eq
  have hds_c := congrArg (fun m => (m.map S5Item.ds).sum) hcn_eq
  simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at hds_b hds_c
  have hb0'_ds : b0'.ds = 1 + clast.ds + b0.ds := by simp only [b0', opW, S5Item.ds, s5OpsDS, s5OpDS]
  have hc0'_ds : c0'.ds = blast.ds + c0.ds := by simp only [c0', opC, S5Item.ds, s5OpsDS, s5OpDS]
  refine ⟨b_next, c_next, by omega, by omega, hbnlex, hbn_all, hbn_hd, hcnlex, hcn_all, hcn_hd, hcn0_df,
    by clear * - hb_dsum hsum1 hM4 hc1; omega,
    by clear * - hb_dsum hc_dsum hsum2 hc1; omega, ?_, ?_,
    by dsimp only [s5ItemsDS]; clear * - hds_b hds_c hb0'_ds hc0'_ds; omega,
    by dsimp only [s5ItemsDF]; clear * - hdF_b hdF_c hb0'_dF hc0'_dF hM4 hc1; omega⟩
  · have h1 := congrArg (fun m => m.map (fun it => it.deg + it.dbw)) hbn_eq
    have h2 := congrArg (fun m => (m.map S5Item.bExt).sum) hbn_eq
    have h3 := congrArg (fun m => (m.map S5Item.bExt).sum) hcn_eq
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h1 h2 h3
    have h0eq : b0'.deg + b0'.dbw = b0.deg + b0.dbw := by
      simp only [b0', opW, S5Item.dbw, s5OpsDBW, s5OpDBW]; dsimp only [b0]; omega
    rw [h0eq] at h1
    have h1' : s5ItemsWMs b_next + {blast.deg + blast.dbw} = s5ItemsWMs b_cur := by
      have h1s := h1; rw [Multiset.cons_swap] at h1s
      have h1c := (Multiset.cons_inj_right (b0.deg + b0.dbw)).mp h1s
      dsimp only [s5ItemsWMs]; rw [add_comm, Multiset.singleton_add]; exact h1c
    have hb'_eq : b0'.bExt = clast.bExt + b0.bExt := by simp only [b0', opW, S5Item.bExt, s5OpsBExt, s5OpBExt]
    have hc'_eq : c0'.bExt = (blast.deg + blast.dbw) ::ₘ blast.bExt + c0.bExt := by
      simp only [c0', opC, S5Item.bExt, S5Item.dbw, s5OpsBExt, s5OpBExt, blast, hb_last]
    rw [hb'_eq] at h2; rw [hc'_eq, ← Multiset.singleton_add] at h3
    have h23 : (blast.bExt + b0.bExt + clast.bExt + c0.bExt) + (s5ItemsBExt b_next + s5ItemsBExt c_next) =
        (blast.bExt + b0.bExt + clast.bExt + c0.bExt) + (s5ItemsBExt b_cur + s5ItemsBExt c_in + {blast.deg + blast.dbw}) := by
      dsimp only [s5ItemsBExt] at *
      calc (blast.bExt + b0.bExt + clast.bExt + c0.bExt) + ((b_next.map S5Item.bExt).sum + (c_next.map S5Item.bExt).sum)
          = (blast.bExt + (b0.bExt + (b_next.map S5Item.bExt).sum)) + (clast.bExt + (c0.bExt + (c_next.map S5Item.bExt).sum)) := by abel
        _ = (clast.bExt + b0.bExt + (b_cur.map S5Item.bExt).sum) + (({blast.deg + blast.dbw} + blast.bExt + c0.bExt) + (c_in.map S5Item.bExt).sum) := by rw [h2, h3]
        _ = (blast.bExt + b0.bExt + clast.bExt + c0.bExt) + ((b_cur.map S5Item.bExt).sum + (c_in.map S5Item.bExt).sum + {blast.deg + blast.dbw}) := by abel
    have h23' := add_left_cancel h23
    calc s5ItemsWMs b_next + s5ItemsBExt b_next + s5ItemsBExt c_next
        = s5ItemsWMs b_next + (s5ItemsBExt b_next + s5ItemsBExt c_next) := add_assoc _ _ _
      _ = s5ItemsWMs b_next + (s5ItemsBExt b_cur + s5ItemsBExt c_in + {blast.deg + blast.dbw}) := by rw [h23']
      _ = (s5ItemsWMs b_next + {blast.deg + blast.dbw}) + s5ItemsBExt b_cur + s5ItemsBExt c_in := by abel
      _ = s5ItemsWMs b_cur + s5ItemsBExt b_cur + s5ItemsBExt c_in := by rw [h1']
  · have h1 := congrArg (fun m => m.map (fun it => it.deg + it.dbc)) hcn_eq
    have h2 := congrArg (fun m => (m.map S5Item.cExt).sum) hbn_eq
    have h3 := congrArg (fun m => (m.map S5Item.cExt).sum) hcn_eq
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h1 h2 h3
    have h0eq : c0'.deg + c0'.dbc = c0.deg + c0.dbc := by
      simp only [c0', opC, S5Item.dbc, s5OpsDBC, s5OpDBC]; dsimp only [c0]; omega
    rw [h0eq] at h1
    have h1' : s5ItemsCMs c_next + {clast.deg + clast.dbc} = s5ItemsCMs c_in := by
      have h1s := h1; rw [Multiset.cons_swap] at h1s
      have h1c := (Multiset.cons_inj_right (c0.deg + c0.dbc)).mp h1s
      dsimp only [s5ItemsCMs]; rw [add_comm, Multiset.singleton_add]; exact h1c
    have hb'_eq : b0'.cExt = (clast.deg + clast.dbc) ::ₘ clast.cExt + b0.cExt := by
      simp only [b0', opW, S5Item.cExt, S5Item.dbc, s5OpsCExt, s5OpCExt, clast, hc_last]
    have hc'_eq : c0'.cExt = (1 : ℕ) ::ₘ blast.cExt + c0.cExt := by
      simp only [c0', opC, S5Item.cExt, s5OpsCExt, s5OpCExt]
    rw [hb'_eq, ← Multiset.singleton_add] at h2; rw [hc'_eq, ← Multiset.singleton_add] at h3
    have h23 : (blast.cExt + b0.cExt + clast.cExt + c0.cExt) + (s5ItemsCExt b_next + s5ItemsCExt c_next) =
        (blast.cExt + b0.cExt + clast.cExt + c0.cExt) + (s5ItemsCExt b_cur + s5ItemsCExt c_in + {clast.deg + clast.dbc} + {1}) := by
      dsimp only [s5ItemsCExt] at *
      calc (blast.cExt + b0.cExt + clast.cExt + c0.cExt) + ((b_next.map S5Item.cExt).sum + (c_next.map S5Item.cExt).sum)
          = (blast.cExt + (b0.cExt + (b_next.map S5Item.cExt).sum)) + (clast.cExt + (c0.cExt + (c_next.map S5Item.cExt).sum)) := by abel
        _ = (({clast.deg + clast.dbc} + clast.cExt + b0.cExt) + (b_cur.map S5Item.cExt).sum) +
            (({1} + blast.cExt + c0.cExt) + (c_in.map S5Item.cExt).sum) := by rw [h2, h3]
        _ = (blast.cExt + b0.cExt + clast.cExt + c0.cExt) + ((b_cur.map S5Item.cExt).sum + (c_in.map S5Item.cExt).sum +
            {clast.deg + clast.dbc} + {1}) := by abel
    have h23' := add_left_cancel h23
    have hrep : ({1} : Multiset ℕ) + Multiset.replicate (c₁ - 1) 1 = Multiset.replicate c₁ 1 := by
      have hc1e : c₁ = (c₁ - 1) + 1 := by omega
      conv_rhs => rw [hc1e, Multiset.replicate_succ]
      exact Multiset.singleton_add _ _
    calc s5ItemsCMs c_next + s5ItemsCExt b_next + s5ItemsCExt c_next + Multiset.replicate (c₁ - 1) 1
        = s5ItemsCMs c_next + (s5ItemsCExt b_next + s5ItemsCExt c_next) + Multiset.replicate (c₁ - 1) 1 := by abel
      _ = s5ItemsCMs c_next + (s5ItemsCExt b_cur + s5ItemsCExt c_in + {clast.deg + clast.dbc} + {1}) + Multiset.replicate (c₁ - 1) 1 := by rw [h23']
      _ = (s5ItemsCMs c_next + {clast.deg + clast.dbc}) + s5ItemsCExt b_cur + s5ItemsCExt c_in + ({1} + Multiset.replicate (c₁ - 1) 1) := by abel
      _ = s5ItemsCMs c_in + s5ItemsCExt b_cur + s5ItemsCExt c_in + Multiset.replicate c₁ 1 := by rw [h1', hrep]


private lemma s5_pk_phase2_all :
    ∀ (M : ℕ) {p q t c₁ b₁ Y_top : ℕ} (b_cur c_in : List S5Item) (sr : ℕ)
      (_ : 3 ≤ M) (_ : 3 ≤ t), p ≤ q → q ≤ t → t < M → 1 ≤ c₁ → b_cur.length = M → c_in.length = M →
      List.Pairwise s5LexItems b_cur →
      (∀ it ∈ b_cur, it.valid true) → (∀ hne : b_cur ≠ [], 3 ≤ (b_cur.head hne).deg) →
      List.Pairwise s5LexItems c_in →
      (∀ it ∈ c_in, it.valid false) → (∀ hne : c_in ≠ [], 3 ≤ (c_in.head hne).deg) →
      sr ≤ s5DcapAll b_cur c_in →
      (b_cur.map S5Item.deg).sum = (2 * M + 1) + sr + c₁ →
      (b_cur.map S5Item.deg).sum + b₁ = (c_in.map S5Item.deg).sum + c₁ →
      p + q + t = (2 * M + 1) + s5ItemsDF b_cur + s5ItemsDF c_in + b₁ + c₁ →
      sr + 3 ≤ M + c₁ → (Y_top ≤ 3 → sr + 3 ≤ M + b₁) →
      2 * (c_in.filter (fun it : S5Item => it.deg < Y_top)).length ≤ s5ItemsDF b_cur + s5ItemsDF c_in →
      ∃ (b_fin c_fin : List S5Item) (sr_fin c₁_fin : ℕ)
        (_ : t ≤ b_fin.length) (_ : c_fin.length = b_fin.length), b_fin.length ≤ M ∧
        (1 ≤ c₁_fin ∨ (sr_fin = 0 ∧ 0 < (b_fin[0]'(by omega)).dF + (c_fin[0]'(by omega)).dF)) ∧
        List.Pairwise s5LexItems b_fin ∧
        (∀ it ∈ b_fin, it.valid true) ∧ (∀ hne : b_fin ≠ [], 3 ≤ (b_fin.head hne).deg) ∧
        List.Pairwise s5LexItems c_fin ∧
        (∀ it ∈ c_fin, it.valid false) ∧ (∀ hne : c_fin ≠ [], 3 ≤ (c_fin.head hne).deg) ∧
        sr_fin ≤ s5DcapAll b_fin c_fin ∧
        (b_fin.map S5Item.deg).sum = (2 * b_fin.length + 1) + sr_fin + c₁_fin ∧
        (b_fin.map S5Item.deg).sum + b₁ = (c_fin.map S5Item.deg).sum + c₁_fin ∧
        p + q + t = (2 * b_fin.length + 1) + s5ItemsDF b_fin + s5ItemsDF c_fin + b₁ + c₁_fin ∧
        s5ItemsWMs b_fin + s5ItemsBExt b_fin + s5ItemsBExt c_fin =
          s5ItemsWMs b_cur + s5ItemsBExt b_cur + s5ItemsBExt c_in ∧
        s5ItemsCMs c_fin + s5ItemsCExt b_fin + s5ItemsCExt c_fin + Multiset.replicate c₁_fin 1 =
          s5ItemsCMs c_in + s5ItemsCExt b_cur + s5ItemsCExt c_in + Multiset.replicate c₁ 1 ∧
        sr_fin + s5ItemsDS b_fin + s5ItemsDS c_fin = sr + s5ItemsDS b_cur + s5ItemsDS c_in ∧
        (b_fin.length = t ∨ sr_fin ≤ s5DcapInt b_fin c_fin + s5EndCap b_fin c_fin) := by
  intro M
  induction M with
  | zero => intro _ _ _ _ _ _ _ _ _ hM3; omega
  | succ M ih =>
    intro p q t c₁ b₁ Y_top b_cur c_in sr hM3 ht3 hpq hqt htM hc1 hblen hclen
      hbpw_lex hb_all hb0 hcpw_lex hc_all hc0 hall hsum1 hsum2 hsum_f hsrc hY3 hfilt
    by_cases hstop : sr ≤ s5DcapInt b_cur c_in + s5EndCap b_cur c_in
    · exact ⟨b_cur, c_in, sr, c₁, by omega, by omega, by omega, Or.inl hc1,
        hbpw_lex, hb_all, hb0, hcpw_lex, hc_all, hc0, hall,
        by simpa [hblen] using hsum1, hsum2, by simpa [hblen] using hsum_f,
        rfl, rfl, rfl, Or.inr hstop⟩
    · have hM4 : 4 ≤ M + 1 := by omega
      have hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) b_cur :=
        hbpw_lex.imp (fun {a b} h => by dsimp only [s5LexItems] at h; omega)
      have hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) c_in :=
        hcpw_lex.imp (fun {a b} h => by dsimp only [s5LexItems] at h; omega)
      have hb0_3 : 3 ≤ (b_cur[0]'(by omega)).deg := by
        have := hb0 (by intro h; rw [h] at hblen; simp at hblen)
        cases b_cur with | nil => simp at hblen | cons _ _ => exact this
      have hc0_3 : 3 ≤ (c_in[0]'(by omega)).deg := by
        have := hc0 (by intro h; rw [h] at hclen; simp at hclen)
        cases c_in with | nil => simp at hclen | cons _ _ => exact this
      have hhd_b : b_cur.headD ⟨3, []⟩ = b_cur[0]'(by omega) := by
        cases b_cur with | nil => simp at hblen | cons _ _ => rfl
      have hhd_c : c_in.headD ⟨3, []⟩ = c_in[0]'(by omega) := by
        cases c_in with | nil => simp at hclen | cons _ _ => rfl
      have hstep :
          (∃ (bn cn : List S5Item) (sr' : ℕ),
            bn.length = M ∧ cn.length = M ∧
            List.Pairwise s5LexItems bn ∧ (∀ it ∈ bn, it.valid true) ∧ (∀ hne : bn ≠ [], 3 ≤ (bn.head hne).deg) ∧
            List.Pairwise s5LexItems cn ∧ (∀ it ∈ cn, it.valid false) ∧ (∀ hne : cn ≠ [], 3 ≤ (cn.head hne).deg) ∧
            sr' ≤ s5DcapAll bn cn ∧
            (bn.map S5Item.deg).sum = (2 * M + 1) + sr' + c₁ ∧
            (bn.map S5Item.deg).sum + b₁ = (cn.map S5Item.deg).sum + c₁ ∧
            s5ItemsWMs bn + s5ItemsBExt bn + s5ItemsBExt cn = s5ItemsWMs b_cur + s5ItemsBExt b_cur + s5ItemsBExt c_in ∧
            s5ItemsCMs cn + s5ItemsCExt bn + s5ItemsCExt cn = s5ItemsCMs c_in + s5ItemsCExt b_cur + s5ItemsCExt c_in ∧
            sr' + s5ItemsDS bn + s5ItemsDS cn = sr + s5ItemsDS b_cur + s5ItemsDS c_in ∧
            s5ItemsDF bn + s5ItemsDF cn = s5ItemsDF b_cur + s5ItemsDF c_in + 2 ∧
            sr' + 3 ≤ M + c₁ ∧ (Y_top ≤ 3 → sr' + 3 ≤ M + b₁) ∧
            2 * (cn.filter (fun it => it.deg < Y_top)).length ≤ s5ItemsDF bn + s5ItemsDF cn) ∨
          (∃ (bn cn : List S5Item) (_ : bn.length = M) (_ : cn.length = M),
            List.Pairwise s5LexItems bn ∧ (∀ it ∈ bn, it.valid true) ∧ (∀ hne : bn ≠ [], 3 ≤ (bn.head hne).deg) ∧
            List.Pairwise s5LexItems cn ∧ (∀ it ∈ cn, it.valid false) ∧ (∀ hne : cn ≠ [], 3 ≤ (cn.head hne).deg) ∧
            0 < (cn[0]'(by omega)).dF ∧
            (bn.map S5Item.deg).sum = (2 * M + 1) + 0 + (c₁ - 1) ∧
            (bn.map S5Item.deg).sum + b₁ = (cn.map S5Item.deg).sum + (c₁ - 1) ∧
            s5ItemsWMs bn + s5ItemsBExt bn + s5ItemsBExt cn = s5ItemsWMs b_cur + s5ItemsBExt b_cur + s5ItemsBExt c_in ∧
            s5ItemsCMs cn + s5ItemsCExt bn + s5ItemsCExt cn + Multiset.replicate (c₁ - 1) 1 =
              s5ItemsCMs c_in + s5ItemsCExt b_cur + s5ItemsCExt c_in + Multiset.replicate c₁ 1 ∧
            0 + s5ItemsDS bn + s5ItemsDS cn = sr + s5ItemsDS b_cur + s5ItemsDS c_in ∧
            s5ItemsDF bn + s5ItemsDF cn = s5ItemsDF b_cur + s5ItemsDF c_in + 3) := by
        by_cases hdiff : ∃ j, 1 ≤ j ∧ ∃ hjM : j < M + 1,
            (b_cur[j]'(by omega)).deg ≠ (c_in[j]'(by omega)).deg
        · left
          rcases hdiff with ⟨j, hj1, hjM, hne⟩
          have hidx : j - 1 < (b_cur.tail.zip c_in.tail).length := by simp [hblen, hclen]; omega
          have hget : (b_cur.tail.zip c_in.tail)[j - 1]'hidx = (b_cur[j]'(by omega), c_in[j]'(by omega)) := by
            simp only [List.getElem_zip, List.getElem_tail]; congr 1 <;> congr 1 <;> omega
          have hmem : (b_cur[j]'(by omega), c_in[j]'(by omega)) ∈ b_cur.tail.zip c_in.tail := by
            rw [← hget]; exact List.getElem_mem _
          have hmin_le : min ((b_cur[j]'(by omega)).deg - 2) ((c_in[j]'(by omega)).deg - 2) ≤ s5DcapInt b_cur c_in := by
            have h1 := s5e1_list_zip_min_items_ge_at b_cur.tail c_in.tail (j - 1) (by simp [hblen]; omega) (by simp [hclen]; omega)
            simp only [List.getElem_tail] at h1
            have hj_eq : j - 1 + 1 = j := by omega
            simpa [s5DcapInt, hj_eq] using h1
          have hsub_ec : (c_in[j]'(by omega)).deg - (b_cur[j]'(by omega)).deg ≤
              ((b_cur.tail.zip c_in.tail).map (fun p => p.2.deg - p.1.deg)).foldr max 0 :=
            (s5e1_list_foldr_max_ge _).1 _ (List.mem_map.mpr ⟨_, hmem, rfl⟩)
          have hsub_eb : (b_cur[j]'(by omega)).deg - (c_in[j]'(by omega)).deg ≤
              ((b_cur.tail.zip c_in.tail).map (fun p => p.1.deg - p.2.deg)).foldr max 0 :=
            (s5e1_list_foldr_max_ge _).1 _ (List.mem_map.mpr ⟨_, hmem, rfl⟩)
          have hall' := hall; have hstop' := hstop
          simp only [s5DcapAll, hhd_b, hhd_c] at hall'
          simp only [s5EndCap, hhd_b, hhd_c] at hstop'
          by_cases hlt : (b_cur[j]'(by omega)).deg < (c_in[j]'(by omega)).deg
          · have hbj2 : 2 ≤ (b_cur[j]'(by omega)).deg := (hb_all _ (List.getElem_mem _)).1
            have he : (c_in[j]'(by omega)).deg - (b_cur[j]'(by omega)).deg ≤ (b_cur[0]'(by omega)).deg - 3 := by
              clear * - hall' hstop' hsub_ec; omega
            have hsr_ge : (c_in[j]'(by omega)).deg - 2 ≤ sr := by
              clear * - hstop' hmin_le hsub_ec he hlt hbj2; omega
            rcases s5_pk_step_pairW_lex (jb := j) (jc := j) b_cur c_in (by omega) hblen hclen hb_all hc_all
              hj1 hjM hjM ⟨0, by omega, by omega, hc0_3⟩ hlt he hsr_ge hsum1 hsum2 hsrc hY3 hfilt with
              ⟨bn, cn, hbnl, hcnl, hbnlex, hbn_all, hbn_hd, hcnlex, hcn_all, hcn_hd, _, _, hs1', hs2',
               hwms, hcms, hds', hdF', hsrc', hY3', _, hfilt', hall_p⟩
            exact ⟨bn, cn, sr - ((c_in[j]'(by omega)).deg - 2), by omega, by omega, hbnlex, hbn_all, hbn_hd,
              hcnlex, hcn_all, hcn_hd, hall_p rfl hb0_3 hc0_3 hall, by simpa using hs1', hs2', hwms, hcms, hds',
              by clear * - hdF' hM4; omega, by simpa using hsrc', fun h => by simpa using hY3' h, hfilt'⟩
          · have hlt_c : (c_in[j]'(by omega)).deg < (b_cur[j]'(by omega)).deg := by omega
            have hcj2 : 2 ≤ (c_in[j]'(by omega)).deg := (hc_all _ (List.getElem_mem _)).1
            have he : (b_cur[j]'(by omega)).deg - (c_in[j]'(by omega)).deg ≤ (c_in[0]'(by omega)).deg - 3 := by
              clear * - hall' hstop' hsub_eb; omega
            have hsr_ge : (b_cur[j]'(by omega)).deg - 2 ≤ sr := by
              clear * - hstop' hmin_le hsub_eb he hlt_c hcj2; omega
            rcases s5_pk_step_pairC_lex (jb := j) (jc := j) b_cur c_in (by omega) hblen hclen hb_all hc_all
              hjM hj1 hjM ⟨0, by omega, by omega, hb0_3⟩ hlt_c he hsr_ge hsum1 hsum2 hsrc hY3 hfilt with
              ⟨bn, cn, hbnl, hcnl, hbnlex, hbn_all, hbn_hd, hcnlex, hcn_all, hcn_hd, _, _, hs1', hs2',
               hwms, hcms, hds', hdF', hsrc', hY3', _, hfilt', hall_p⟩
            exact ⟨bn, cn, sr - ((b_cur[j]'(by omega)).deg - 2), by omega, by omega, hbnlex, hbn_all, hbn_hd,
              hcnlex, hcn_all, hcn_hd, hall_p rfl hb0_3 hc0_3 hall, by simpa using hs1', hs2', hwms, hcms, hds',
              by clear * - hdF' hM4; omega, by simpa using hsrc', fun h => by simpa using hY3' h, hfilt'⟩
        · push Not at hdiff
          have hsr_gt : s5DcapInt b_cur c_in < sr := by omega
          have hct_eq : s5DcapInt b_cur c_in = (c_in.tail.map (fun it => it.deg - 2)).sum :=
            s5e1_list_zip_min_items_right b_cur.tail c_in.tail (by simp [hblen, hclen]) (fun i hi => by
              have := hdiff (i + 1) (by omega) (by simp [hblen] at hi; omega)
              simp only [List.getElem_tail]; omega)
          have hbt_eq : (b_cur.tail.map (fun it => it.deg - 2)).sum = s5DcapInt b_cur c_in := by
            rw [hct_eq]; congr 1; apply List.ext_getElem (by simp [hblen, hclen])
            intro i hi1 _; simp only [List.getElem_map, List.getElem_tail]
            have := hdiff (i + 1) (by omega) (by simp [hblen] at hi1; omega); omega
          have hb_cons : b_cur = (b_cur[0]'(by omega)) :: b_cur.tail := by
            cases b_cur with | nil => simp at hblen | cons _ _ => rfl
          have hc_cons : c_in = (c_in[0]'(by omega)) :: c_in.tail := by
            cases c_in with | nil => simp at hclen | cons _ _ => rfl
          have hb_s2 := list_sum_sub2_items b_cur.tail (fun it hit => (hb_all it (by rw [hb_cons]; exact List.mem_cons_of_mem _ hit)).1)
          have hc_s2 := list_sum_sub2_items c_in.tail (fun it hit => (hc_all it (by rw [hc_cons]; exact List.mem_cons_of_mem _ hit)).1)
          have hb_sp : (b_cur.map S5Item.deg).sum = (b_cur[0]'(by omega)).deg + (b_cur.tail.map S5Item.deg).sum :=
            s5e1_map_deg_sum_cons b_cur (by clear * - hblen; omega)
          have hc_sp : (c_in.map S5Item.deg).sum = (c_in[0]'(by omega)).deg + (c_in.tail.map S5Item.deg).sum :=
            s5e1_map_deg_sum_cons c_in (by clear * - hclen; omega)
          simp only [List.length_tail, hblen, hclen] at hb_s2 hc_s2
          have hb0_ge5 : 5 ≤ (b_cur[0]'(by omega)).deg := by clear * - hbt_eq hb_s2 hb_sp hsum1 hsr_gt hc1; omega
          have hc0_ge4 : 4 ≤ (c_in[0]'(by omega)).deg := by clear * - hct_eq hc_s2 hc_sp hsum1 hsum2 hsr_gt; omega
          let x := (c_in[M]'(by omega)).deg
          have hx2 : 2 ≤ x := (hc_all _ (List.getElem_mem _)).1
          have hbx : (b_cur[M]'(by omega)).deg = x := hdiff M (by clear * - hM4; omega) (Nat.lt_succ_self M)
          by_cases hx_eq2 : x = 2
          · by_cases hpair2 : 3 ≤ (c_in[1]'(by clear * - hclen hM4; omega)).deg ∨ (2 ≤ sr ∧ 5 ≤ (c_in[0]'(by clear * - hclen; omega)).deg)
            · left
              have hsr2 : 2 * (2 - 1) ≤ sr := by
                rcases hpair2 with hc13 | ⟨hs2, _⟩
                · have h1 := s5e1_list_zip_min_items_ge_at b_cur.tail c_in.tail 0 (by simp [hblen]; clear * - hM4; omega) (by simp [hclen]; clear * - hM4; omega)
                  simp only [List.getElem_tail] at h1
                  have heq1 := hdiff 1 le_rfl (by clear * - hM4; omega)
                  change min ((b_cur[1]'(by clear * - hblen hM4; omega)).deg - 2) ((c_in[1]'(by clear * - hclen hM4; omega)).deg - 2) ≤ s5DcapInt b_cur c_in at h1
                  clear * - h1 heq1 hc13 hsr_gt; omega
                · clear * - hs2; omega
              have hbx2 : (b_cur[(M + 1) - 1]'(by clear * - hblen; omega)).deg = 2 := hbx.trans hx_eq2
              have hcx2 : (c_in[(M + 1) - 1]'(by clear * - hclen; omega)).deg = 2 := hx_eq2
              rcases s5_pk_step_pairXX_lex (x := 2) b_cur c_in hM4 hblen hclen hb_all hc_all
                hbx2 hcx2 le_rfl (by clear * - hb0_ge5; omega) (by clear * - hc0_ge4; omega)
                (by rcases hpair2 with hc13 | ⟨_, hc05⟩; exact Or.inr hc13; exact Or.inl (by clear * - hc05; omega))
                hsr2 hsum1 hsum2 hsrc hY3 hfilt with
                ⟨bn, cn, hbnl, hcnl, hbnlex, hbn_all, hbn_hd, hcnlex, hcn_all, hcn_hd, hs1', hs2',
                 hwms, hcms, hds', hdF', hsrc', hY3', hfilt', hall_p⟩
              rw [Nat.add_sub_cancel] at hbnl hcnl hs1' hsrc'
              exact ⟨bn, cn, sr - 2 * (2 - 1), hbnl, hcnl, hbnlex, hbn_all, hbn_hd,
                hcnlex, hcn_all, hcn_hd, hall_p hb0_3 hc0_3 hall, hs1', hs2', hwms, hcms, hds',
                by clear * - hdF' hM4; omega, hsrc', fun h => by have := hY3' h; rw [Nat.add_sub_cancel] at this; exact this, hfilt'⟩
            · right
              have hc1_eq2 : (c_in[1]'(by clear * - hclen hM4; omega)).deg = 2 := by
                have := (hc_all (c_in[1]'(by clear * - hclen hM4; omega)) (List.getElem_mem _)).1
                clear * - this hpair2; omega
              have hct_zero : s5DcapInt b_cur c_in = 0 := by
                rw [hct_eq]
                exact List.sum_eq_zero (fun z hz => by
                  rcases List.mem_map.mp hz with ⟨it, hit, rfl⟩
                  rcases List.mem_iff_getElem.mp hit with ⟨i, hi, rfl⟩
                  simp only [List.getElem_tail]
                  have hge2 : 2 ≤ (c_in[i + 1]'(by simp [hclen] at hi; omega)).deg := (hc_all _ (List.getElem_mem _)).1
                  by_cases hi0 : i = 0
                  · subst hi0; simp [hc1_eq2]
                  · have := list_pairwise_ge_getElem hcpw (i := 1) (j := i + 1) (by omega) (by simp [hclen] at hi; omega)
                    clear * - this hc1_eq2 hge2; omega)
              have hsr_eq1 : sr = 1 := by clear * - hpair2 hct_zero hc_s2 hc_sp hsum1 hsum2 hsr_gt hct_eq; omega
              subst hsr_eq1
              have hbx2 : (b_cur[(M + 1) - 1]'(by clear * - hblen; omega)).deg = 2 := hbx.trans hx_eq2
              have hcx2 : (c_in[(M + 1) - 1]'(by clear * - hclen; omega)).deg = 2 := hx_eq2
              rcases s5_pk_step_b2c1_lex b_cur c_in hM4 hc1 hblen hclen hcpw hb_all hc_all
                hbx2 hcx2 hc1_eq2 hb0_ge5 hc0_ge4 hsum1 hsum2 with
                ⟨bn, cn, hbnl, hcnl, hbnlex, hbn_all, hbn_hd, hcnlex, hcn_all, hcn_hd, hcn0_df, hs1', hs2',
                 hwms, hcms, hds', hdF'⟩
              rw [Nat.add_sub_cancel] at hbnl hcnl hs1'
              exact ⟨bn, cn, hbnl, hcnl, hbnlex, hbn_all, hbn_hd, hcnlex, hcn_all, hcn_hd,
                hcn0_df, hs1', hs2', hwms, hcms, hds', by clear * - hdF' hM4 hc1; omega⟩
          · left
            have hD_le : s5ItemsDF b_cur + s5ItemsDF c_in + b₁ + c₁ ≤ (M + 1) - 4 := by
              clear * - hsum_f hpq hqt htM hM4; omega
            rcases s5e1_pk2_sub2b_bounds b_cur c_in hM4 hc1 hblen hclen hcpw hdiff
              (by rw [show (c_in[(M + 1) - 1]'(by omega)).deg = x by dsimp only [x]; congr 2]
                  clear * - hx2 hx_eq2; omega)
              hsr_gt hsum1 hsum2 hD_le hsrc hY3 hfilt with ⟨hx3, hsr4, hb07, hc07⟩
            have hbx3 : (b_cur[(M + 1) - 1]'(by clear * - hblen; omega)).deg = 3 := hbx.trans hx3
            have hcx3 : (c_in[(M + 1) - 1]'(by clear * - hclen; omega)).deg = 3 := hx3
            rcases s5_pk_step_pairXX_lex (x := 3) b_cur c_in hM4 hblen hclen hb_all hc_all
              hbx3 hcx3 (by omega) (by clear * - hb07; omega) (by clear * - hc07; omega) (Or.inl (by clear * - hc07; omega))
              (by clear * - hsr4; omega) hsum1 hsum2 hsrc hY3 hfilt with
              ⟨bn, cn, hbnl, hcnl, hbnlex, hbn_all, hbn_hd, hcnlex, hcn_all, hcn_hd, hs1', hs2',
               hwms, hcms, hds', hdF', hsrc', hY3', hfilt', hall_p⟩
            rw [Nat.add_sub_cancel] at hbnl hcnl hs1' hsrc'
            exact ⟨bn, cn, sr - 2 * (3 - 1), hbnl, hcnl, hbnlex, hbn_all, hbn_hd,
              hcnlex, hcn_all, hcn_hd, hall_p hb0_3 hc0_3 hall, hs1', hs2', hwms, hcms, hds',
              by clear * - hdF' hM4; omega, hsrc', fun h => by have := hY3' h; rw [Nat.add_sub_cancel] at this; exact this, hfilt'⟩
      rcases hstep with
        ⟨bn, cn, sr', hbnl, hcnl, hbnlex, hbn_all, hbn_hd, hcnlex, hcn_all, hcn_hd, hall',
         hs1', hs2', hwms, hcms, hds', hdF', hsrc', hY3', hfilt'⟩ |
        ⟨bn, cn, hbnl, hcnl, hbnlex, hbn_all, hbn_hd, hcnlex, hcn_all, hcn_hd, hcn0_df,
         hs1', hs2', hwms, hcms, hds', hdF'⟩
      · by_cases hMt' : M = t
        · exact ⟨bn, cn, sr', c₁, by omega, by omega, by omega, Or.inl hc1,
            hbnlex, hbn_all, hbn_hd, hcnlex, hcn_all, hcn_hd, hall',
            by simpa [hbnl] using hs1', hs2', by clear * - hsum_f hdF' hbnl; omega,
            hwms, by rw [hcms], hds', Or.inl (by omega)⟩
        · rcases ih bn cn sr' (by omega) ht3 hpq hqt (by omega) hc1 hbnl hcnl
            hbnlex hbn_all hbn_hd hcnlex hcn_all hcn_hd hall' hs1' hs2'
            (by clear * - hsum_f hdF'; omega) hsrc' hY3' hfilt' with
            ⟨bf, cf, srf, c1f, htl, hcfl, hbl, hc1f, hbflex, hbf_all, hbf_hd, hcflex, hcf_all, hcf_hd,
             hallf, hs1f, hs2f, hsf, hwmsf, hcmsf, hdsf, hexit⟩
          exact ⟨bf, cf, srf, c1f, htl, hcfl, by omega, hc1f, hbflex, hbf_all, hbf_hd, hcflex, hcf_all, hcf_hd,
            hallf, hs1f, hs2f, hsf, hwmsf.trans hwms,
            by rw [hcmsf, hcms],
            hdsf.trans hds', hexit⟩
      · exact ⟨bn, cn, 0, c₁ - 1, by omega, by omega, by omega,
          Or.inr ⟨rfl, by omega⟩, hbnlex, hbn_all, hbn_hd, hcnlex, hcn_all, hcn_hd,
          Nat.zero_le _, by simpa [hbnl] using hs1', hs2',
          by clear * - hsum_f hdF' hc1 hbnl; omega, hwms, hcms, hds',
          Or.inr (Nat.zero_le _)⟩


private lemma s5_op_df_ge1 (side : Bool) (it : S5Item) (hv : it.valid side) :
    ∀ op ∈ it.ops, 1 ≤ s5OpDF op := by
  intro op hop
  have hopv := ((s5e1_s5OpsValid_iff side it.ops).mp hv.2 op hop).2
  cases op with
  | partC y k => simp [s5OpValid] at hopv; simp [s5OpDF]; omega
  | loop12 _ => simp [s5OpDF]; omega
  | pairW _ _ _ _ => simp [s5OpDF]; omega
  | attachC _ _ => simp [s5OpDF]
  | pairC _ _ _ _ => simp [s5OpDF]; omega
  | attachW _ _ => simp [s5OpDF]
  | b2c1 _ => simp [s5OpDF]; omega


private lemma s5_lt0 {M n : ℕ} (h1 : n = M) (h2 : 3 ≤ M) : 0 < n := by omega


private def s5ItemU1 (it : S5Item) : ℕ :=
  (it.ops.filter (fun op => decide (s5OpDF op = 1))).length


private abbrev S5Item.u1 (it : S5Item) : ℕ := s5ItemU1 it


private lemma s5_originA_hi_regime_close {d M p q t sr b₁ c₁ : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hhi : ¬ (M + 1 ≤ t ∧ M ≤ p + q - 2)) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
    (bf cf : List S5Item) (hbfl : bf.length = M) (hcfl : cf.length = M)
    (hbflex : List.Pairwise s5LexItems bf) (hcflex : List.Pairwise s5LexItems cf)
    (hbf_all : ∀ it ∈ bf, it.valid true) (hbf0 : 3 ≤ (bf[0]'(s5_lt0 hbfl hM3)).deg)
    (hcf_all : ∀ it ∈ cf, it.valid false) (hcf0 : 3 ≤ (cf[0]'(s5_lt0 hcfl hM3)).deg)
    (hnot33_D0 : s5ItemsDF bf + s5ItemsDF cf = 0 →
      ¬ ((bf[0]'(s5_lt0 hbfl hM3)).deg = 3 ∧ (cf[0]'(s5_lt0 hcfl hM3)).deg = 3))
    (hsum1 : (bf.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hsum2 : (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF bf + s5ItemsDF cf + b₁ + c₁)
    (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
    (hsr : sr ≤ s5DcapAll bf cf ∨ M = 3)
    (hd : d = p + q + t + sr + s5ItemsDS bf + s5ItemsDS cf) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ
        Multiset.replicate (sr + s5ItemsDS bf + s5ItemsDS cf) 1 ∧
      fullCycleType y = s5ItemsWMs bf + s5ItemsBExt bf + s5ItemsBExt cf +
        Multiset.replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs cf + s5ItemsCExt bf + s5ItemsCExt cf +
        Multiset.replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) bf :=
    hbflex.imp (fun {a b} h => by dsimp only [s5LexItems] at h; clear * - h; omega)
  have hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) cf :=
    hcflex.imp (fun {a b} h => by dsimp only [s5LexItems] at h; clear * - h; omega)
  by_cases h3A : p + q - 1 ≤ M ∧ p + q - 1 ≤ t
  · have hM4 : 4 ≤ M := by clear * - hp2 hq3 h3A; omega
    have hsr_all : sr ≤ s5DcapAll bf cf := hsr.resolve_right (by clear * - hM4; omega)
    rcases s5_3A_universal (d := d) hM3 hp2 hq3 h3A.1 h3A.2 bf cf [] hbfl hcfl
        hbpw hbf_all hbf0 hcpw hcf_all hcf0 (fun _ h => by simp at h) (by simp; exact hc1)
        (by simpa using hsum1) (by simpa using hsum2) (by simpa using hsum_f) hd (Or.inl hsr_all) with
      ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
    exact ⟨x, y, z, hx, hy, by simpa only [Multiset.coe_nil, add_zero] using hz, hxyz, htr⟩
  · by_cases htM : t < M
    · have hM4 : 4 ≤ M := by clear * - hq3 hqt htM; omega
      have hsr_all : sr ≤ s5DcapAll bf cf := hsr.resolve_right (by clear * - hM4; omega)
      have hcf_lt2 : 2 * (cf.filter (fun it : S5Item => it.deg < 2)).length ≤ s5ItemsDF bf + s5ItemsDF cf := by
        have hnil : cf.filter (fun it : S5Item => decide (it.deg < 2)) = [] :=
          List.filter_eq_nil_iff.mpr (fun it hit => by have := (hcf_all it hit).1; simp; clear * - this; omega)
        rw [hnil]; simp
      rcases s5_pk_phase2_all M (Y_top := 2) bf cf sr hM3 (by clear * - hq3 hqt; omega) hpq hqt htM hc1 hbfl hcfl
          hbflex hbf_all (fun hne => by rw [List.head_eq_getElem hne]; exact hbf0)
          hcflex hcf_all (fun hne => by rw [List.head_eq_getElem hne]; exact hcf0)
          hsr_all hsum1 hsum2 hsum_f hsrc (fun _ => hsrb) hcf_lt2 with
        ⟨bf', cf', sr', c₁', ht_le, hcf'_len, hbf'_le, hc1'_or, hbf'_lex, hbf'_all, hbf'_0,
         hcf'_lex, hcf'_all, hcf'_0, hsr'_all, hs1', hs2', hsum_f', hwms', hcms', hds', hexit⟩
      have hbf'_3 : 3 ≤ bf'.length := by clear * - hq3 hqt ht_le; omega
      have hbf'_ne : bf' ≠ [] := by intro h; rw [h] at hbf'_3; simp at hbf'_3
      have hcf'_ne : cf' ≠ [] := by intro h; rw [h, List.length_nil] at hcf'_len; clear * - hcf'_len hbf'_3; omega
      have hbf'0_g : 3 ≤ (bf'[0]'(by clear * - hbf'_3; omega)).deg := by
        rw [← List.head_eq_getElem hbf'_ne]; exact hbf'_0 hbf'_ne
      have hcf'0_g : 3 ≤ (cf'[0]'(by clear * - hbf'_3 hcf'_len; omega)).deg := by
        rw [← List.head_eq_getElem hcf'_ne]; exact hcf'_0 hcf'_ne
      have hd' : d = p + q + t + sr' + s5ItemsDS bf' + s5ItemsDS cf' := by clear * - hd hds'; omega
      by_cases hbt : bf'.length = t
      · have hMpq_t : t ≤ p + q - 2 := by rw [hbt] at hsum_f'; clear * - hsum_f' hb1; omega
        have hD_pos : s5ItemsDF bf' + s5ItemsDF cf' ≠ 0 := by
          intro hD0
          have hop_pos : ∀ op : S5Op, s5OpValid op → 1 ≤ s5OpDF op := fun op hv => by
            cases op <;> simp only [s5OpValid, s5OpDF] at hv ⊢ <;> omega
          have hops_nil : ∀ (side : Bool) (ops : List S5Op), s5OpsValid side ops → s5OpsDF ops = 0 → ops = [] :=
            fun side ops hv h0 => by
              cases ops with
              | nil => rfl
              | cons op r =>
                simp only [s5OpsValid, s5OpsDF] at hv h0
                have := hop_pos op hv.2.1; clear * - this h0; omega
          have hb_bext0 : s5ItemsBExt bf' = 0 := List.sum_eq_zero (fun m hm => by
            rcases List.mem_map.mp hm with ⟨it, hit', rfl⟩
            have hdf0 : it.dF = 0 := by
              have hle := List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) hit')
              dsimp only [s5ItemsDF] at hD0; clear * - hle hD0; omega
            have hnil := hops_nil true it.ops (hbf'_all it hit').2 hdf0
            simp only [S5Item.bExt, hnil, s5OpsBExt])
          have hc_bext0 : s5ItemsBExt cf' = 0 := List.sum_eq_zero (fun m hm => by
            rcases List.mem_map.mp hm with ⟨it, hit', rfl⟩
            have hdf0 : it.dF = 0 := by
              have hle := List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) hit')
              dsimp only [s5ItemsDF] at hD0; clear * - hle hD0; omega
            have hnil := hops_nil false it.ops (hcf'_all it hit').2 hdf0
            simp only [S5Item.bExt, hnil, s5OpsBExt])
          have hcard := congrArg Multiset.card hwms'
          simp only [hb_bext0, hc_bext0, add_zero, Multiset.card_add, s5ItemsWMs, Multiset.coe_card, List.length_map] at hcard
          rw [hbfl, hbt] at hcard; clear * - hcard htM; omega
        have hcf'_t : cf'.length = t := hcf'_len.trans hbt
        rcases s5_originA1_Mt_finish (d := d) (by clear * - hq3 hqt; omega) hp2 hpq hq3 hqt hMpq_t hb1
            bf' cf' hbt hcf'_t (hc1'_or.imp id And.right) hbf'_lex hcf'_lex hbf'_all hbf'0_g hcf'_all hcf'0_g
            (fun h0 => absurd h0 hD_pos) (by rw [← hbt]; exact hs1') hs2'
            (by rw [hbt] at hsum_f'; exact hsum_f') hd' (Or.inr (Or.inl hsr'_all)) with
          ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
        exact ⟨x, y, z, by rw [hx, hds'], by rw [hy, hwms'], by rw [hz, hcms'], hxyz, htr⟩
      · have hend' : sr' ≤ s5DcapInt bf' cf' + s5EndCap bf' cf' := hexit.resolve_left hbt
        have hbpw' : List.Pairwise (fun a b => a.deg ≥ b.deg) bf' :=
          hbf'_lex.imp (fun {a b} h => by dsimp only [s5LexItems] at h; clear * - h; omega)
        have hcpw' : List.Pairwise (fun a b => a.deg ≥ b.deg) cf' :=
          hcf'_lex.imp (fun {a b} h => by dsimp only [s5LexItems] at h; clear * - h; omega)
        rcases s5_t_lt_M_universal (d := d) hbf'_3 hp2 hpq hqt (by clear * - ht_le hbt; omega)
            bf' cf' [] rfl hcf'_len hbpw' hbf'_all hbf'0_g hcpw' hcf'_all hcf'0_g
            (fun _ h => by simp at h) (by simpa using hs1') (by simpa using hs2')
            (by simpa using hsum_f') hd' hend' with
          ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
        simp only [Multiset.coe_nil, add_zero] at hz
        exact ⟨x, y, z, by rw [hx, hds'], by rw [hy, hwms'], by rw [hz, hcms'], hxyz, htr⟩
    · have hMt : M = t := by
        by_contra hne
        have hMt1 : M + 1 ≤ t := by clear * - htM hne; omega
        have hMpq : M ≤ p + q - 2 := by
          by_contra hgt; apply h3A; refine ⟨by clear * - hgt; omega, by clear * - hgt hMt1; omega⟩
        exact hhi ⟨hMt1, hMpq⟩
      have hMpq : M ≤ p + q - 2 := by
        by_contra hgt; apply h3A; refine ⟨by clear * - hgt; omega, by clear * - hgt hMt; omega⟩
      subst hMt
      exact s5_originA1_Mt_finish hM3 hp2 hpq hq3 hqt hMpq hb1 bf cf hbfl hcfl (Or.inl hc1)
        hbflex hcflex hbf_all hbf0 hcf_all hcf0 hnot33_D0 hsum1 hsum2 hsum_f hd
        (hsr.elim (fun h => Or.inr (Or.inl h)) (fun h3 => Or.inr (Or.inr ⟨h3, by clear * - hsrb h3; omega, by clear * - hsrc h3; omega⟩)))



private lemma prod6_ext {α β γ δ ε ζ : Type*} {a₁ a₂ : α} {b₁ b₂ : β} {c₁ c₂ : γ}
    {d₁ d₂ : δ} {e₁ e₂ : ε} {f₁ f₂ : ζ}
    (h1 : a₁ = a₂) (h2 : b₁ = b₂) (h3 : c₁ = c₂) (h4 : d₁ = d₂) (h5 : e₁ = e₂) (h6 : f₁ = f₂) :
    (a₁, b₁, c₁, d₁, e₁, f₁) = (a₂, b₂, c₂, d₂, e₂, f₂) := by
  subst h1 h2 h3 h4 h5 h6; rfl

private def s5EvStep (st : List (Bool × ℕ × ℕ × ℕ × Multiset ℕ × Multiset ℕ)) (c : Bool × ℕ × ℕ) : List (Bool × ℕ × ℕ × ℕ × Multiset ℕ × Multiset ℕ) :=
  match c, st with
  | (b, 0, 0), _ => (b, 0, 0, 0, 0, 0) :: st
  | (b, x, y), (sc, f2, s2, w2, b2, e2) :: (sw, f1, s1, w1, b1, e1) :: (s, f, d, w, be, ce) :: tl =>
    let (u, v, f0) := if b then (x, y, f1) else (y, x, f2); let a := if u = 0 then 1 else 2
    if s = b ∧ sw = true ∧ sc = false ∧ (u = 0 ∧ 2 ≤ v ∧ f0 = 0 ∨ 2 ≤ u ∧ u < v) then
      (s, f + a + f1 + f2, d + (v - a) + s1 + s2, w + (v - u),
       be + (if x = 0 then 0 else {x + w1}) + b1 + b2, ce + (if y = 0 then 0 else {y + w2}) + e1 + e2) :: tl else []
  | _, _ => []

private def s5DecStep (st : List (Bool × List S5Op)) (c : Bool × ℕ × ℕ) : List (Bool × List S5Op) :=
  match c, st with
  | (b, 0, 0), _ => (b, []) :: st
  | (b, x, y), (sc, cs) :: (sw, ws) :: (s, cur) :: tl =>
    let (u, v, f0) := if b then (x, y, s5OpsDF ws) else (y, x, s5OpsDF cs)
    if s = b ∧ sw = true ∧ sc = false ∧ (u = 0 ∧ 2 ≤ v ∧ f0 = 0 ∨ 2 ≤ u ∧ u < v) then
      let op := if b then (if x = 0 then S5Op.attachC y cs else S5Op.pairW x y ws cs)
                else (if y = 0 then S5Op.attachW x ws else S5Op.pairC x y ws cs)
      (s, op :: cur) :: tl else []
  | _, _ => []

private def s5FrameEval (p : Bool × List S5Op) : Bool × ℕ × ℕ × ℕ × Multiset ℕ × Multiset ℕ :=
  (p.1, s5OpsDF p.2, s5OpsDS p.2, if p.1 then s5OpsDBW p.2 else s5OpsDBC p.2, s5OpsBExt p.2, s5OpsCExt p.2)

private lemma s5Ops_eq_nil_of_df_zero {sd : Bool} {ops : List S5Op} (hv : s5OpsValid sd ops) (h0 : s5OpsDF ops = 0) :
    ops = [] := by
  cases ops with
  | nil => rfl
  | cons op tl =>
    have hge := s5_op_df_ge1 sd ⟨2, op :: tl⟩ ⟨le_rfl, hv⟩ op List.mem_cons_self
    simp only [s5OpsDF] at h0; clear * - hge h0; omega

private lemma s5DecStep_lockstep (st : List (Bool × List S5Op)) (c : Bool × ℕ × ℕ)
    (hv : ∀ p ∈ st, s5OpsValid p.1 p.2) :
    s5EvStep (st.map s5FrameEval) c = (s5DecStep st c).map s5FrameEval ∧
    (∀ p ∈ s5DecStep st c, s5OpsValid p.1 p.2) := by
  rcases c with ⟨b, x, y⟩
  by_cases hxy0 : x = 0 ∧ y = 0
  · rcases hxy0 with ⟨rfl, rfl⟩
    refine ⟨by simp [s5EvStep, s5DecStep, s5FrameEval, s5OpsDF, s5OpsDS, s5OpsDBW, s5OpsDBC, s5OpsBExt, s5OpsCExt],
      fun p hp => by simp only [s5DecStep, List.mem_cons] at hp; rcases hp with rfl | htl; exact trivial; exact hv p htl⟩
  · cases st with
    | nil =>
      cases x <;> cases y <;> simp [s5EvStep, s5DecStep] at hxy0 ⊢
    | cons p2 st1 =>
      cases st1 with
      | nil =>
        cases x <;> cases y <;> simp [s5EvStep, s5DecStep] at hxy0 ⊢
      | cons p1 st2 =>
        cases st2 with
        | nil =>
          cases x <;> cases y <;> simp [s5EvStep, s5DecStep] at hxy0 ⊢
        | cons p0 tl =>
          rcases p2 with ⟨sc, cs⟩; rcases p1 with ⟨sw, ws⟩; rcases p0 with ⟨s, cur⟩
          have hv_cs : s5OpsValid sc cs := hv (sc, cs) (by simp)
          have hv_ws : s5OpsValid sw ws := hv (sw, ws) (by simp)
          have hv_cur : s5OpsValid s cur := hv (s, cur) (by simp)
          have hv_tl : ∀ p ∈ tl, s5OpsValid p.1 p.2 := fun p hp => hv p (by simp [hp])
          have hstep_ev : s5EvStep ((sc, cs) :: (sw, ws) :: (s, cur) :: tl |>.map s5FrameEval) (b, x, y) =
              let (u, v, f0) := if b then (x, y, s5OpsDF ws) else (y, x, s5OpsDF cs)
              let a := if u = 0 then 1 else 2
              if s = b ∧ sw = true ∧ sc = false ∧ (u = 0 ∧ 2 ≤ v ∧ f0 = 0 ∨ 2 ≤ u ∧ u < v) then
                (s, s5OpsDF cur + a + s5OpsDF ws + s5OpsDF cs,
                 s5OpsDS cur + (v - a) + s5OpsDS ws + s5OpsDS cs,
                 (if s then s5OpsDBW cur else s5OpsDBC cur) + (v - u),
                 s5OpsBExt cur + (if x = 0 then 0 else {x + if sw then s5OpsDBW ws else s5OpsDBC ws}) + s5OpsBExt ws + s5OpsBExt cs,
                 s5OpsCExt cur + (if y = 0 then 0 else {y + if sc then s5OpsDBW cs else s5OpsDBC cs}) + s5OpsCExt ws + s5OpsCExt cs) :: tl.map s5FrameEval
              else [] := by
            cases x <;> cases y
            · exact (hxy0 ⟨rfl, rfl⟩).elim
            · rfl
            · rfl
            · rfl
          have hstep_dec : s5DecStep ((sc, cs) :: (sw, ws) :: (s, cur) :: tl) (b, x, y) =
              let (u, v, f0) := if b then (x, y, s5OpsDF ws) else (y, x, s5OpsDF cs)
              if s = b ∧ sw = true ∧ sc = false ∧ (u = 0 ∧ 2 ≤ v ∧ f0 = 0 ∨ 2 ≤ u ∧ u < v) then
                let op := if b then (if x = 0 then S5Op.attachC y cs else S5Op.pairW x y ws cs)
                          else (if y = 0 then S5Op.attachW x ws else S5Op.pairC x y ws cs)
                (s, op :: cur) :: tl
              else [] := by
            cases x <;> cases y
            · exact (hxy0 ⟨rfl, rfl⟩).elim
            · rfl
            · rfl
            · rfl
          rw [hstep_ev, hstep_dec]
          cases b
          · by_cases hcond : s = false ∧ sw = true ∧ sc = false ∧ (y = 0 ∧ 2 ≤ x ∧ s5OpsDF cs = 0 ∨ 2 ≤ y ∧ y < x)
            · simp only [Bool.false_eq_true, ↓reduceIte, if_pos hcond]
              rcases hcond with ⟨rfl, rfl, rfl, h1 | h2⟩
              · rcases h1 with ⟨rfl, hx2, hcs0⟩
                have hcs_nil : cs = [] := s5Ops_eq_nil_of_df_zero hv_cs hcs0
                subst hcs_nil
                have hx0 : x ≠ 0 := by omega
                refine ⟨?_, ?_⟩
                · simp only [List.map_cons, s5FrameEval, ↓reduceIte, Bool.false_eq_true, if_neg hx0, Nat.sub_zero,
                    s5OpsDF, s5OpDF, s5OpsDS, s5OpDS, s5OpsDBC, s5OpDBC, s5OpsBExt, s5OpBExt, s5OpsCExt, s5OpCExt, add_zero]
                  refine congrArg (· :: tl.map s5FrameEval) ?_
                  refine prod6_ext rfl (by omega) (by omega) (by omega) ?_ (add_comm _ _)
                  rw [← Multiset.singleton_add]; ac_rfl
                · intro p hp; simp only [List.mem_cons] at hp
                  rcases hp with rfl | htl
                  · exact ⟨rfl, ⟨hx2, hv_ws⟩, hv_cur⟩
                  · exact hv_tl p htl
              · rcases h2 with ⟨hy2, hyx⟩
                have hx0 : x ≠ 0 := by omega
                have hy0 : y ≠ 0 := by omega
                refine ⟨?_, ?_⟩
                · simp only [List.map_cons, s5FrameEval, ↓reduceIte, Bool.false_eq_true, if_neg hx0, if_neg hy0,
                    s5OpsDF, s5OpDF, s5OpsDS, s5OpDS, s5OpsDBC, s5OpDBC, s5OpsBExt, s5OpBExt, s5OpsCExt, s5OpCExt]
                  refine congrArg (· :: tl.map s5FrameEval) ?_
                  refine prod6_ext rfl (by omega) (by omega) (by omega) ?_ ?_
                  · rw [← Multiset.singleton_add]; ac_rfl
                  · rw [← Multiset.singleton_add]; ac_rfl
                · intro p hp; simp only [List.mem_cons, if_neg hy0] at hp
                  rcases hp with rfl | htl
                  · exact ⟨rfl, ⟨hy2, hyx, hv_ws, hv_cs⟩, hv_cur⟩
                  · exact hv_tl p htl
            · simp only [Bool.false_eq_true, ↓reduceIte, if_neg hcond]
              exact ⟨rfl, fun _ h => by simp at h⟩
          · by_cases hcond : s = true ∧ sw = true ∧ sc = false ∧ (x = 0 ∧ 2 ≤ y ∧ s5OpsDF ws = 0 ∨ 2 ≤ x ∧ x < y)
            · simp only [↓reduceIte, if_pos hcond]
              rcases hcond with ⟨rfl, rfl, rfl, h1 | h2⟩
              · rcases h1 with ⟨rfl, hy2, hws0⟩
                have hws_nil : ws = [] := s5Ops_eq_nil_of_df_zero hv_ws hws0
                subst hws_nil
                have hy0 : y ≠ 0 := by omega
                refine ⟨?_, ?_⟩
                · simp only [List.map_cons, s5FrameEval, ↓reduceIte, Bool.false_eq_true, if_neg hy0, Nat.sub_zero,
                    s5OpsDF, s5OpDF, s5OpsDS, s5OpDS, s5OpsDBW, s5OpDBW, s5OpsBExt, s5OpBExt, s5OpsCExt, s5OpCExt, add_zero]
                  refine congrArg (· :: tl.map s5FrameEval) ?_
                  refine prod6_ext rfl (by omega) (by omega) (by omega) (add_comm _ _) ?_
                  rw [← Multiset.singleton_add]; ac_rfl
                · intro p hp; simp only [List.mem_cons] at hp
                  rcases hp with rfl | htl
                  · exact ⟨rfl, ⟨hy2, hv_cs⟩, hv_cur⟩
                  · exact hv_tl p htl
              · rcases h2 with ⟨hx2, hxy⟩
                have hx0 : x ≠ 0 := by omega
                have hy0 : y ≠ 0 := by omega
                refine ⟨?_, ?_⟩
                · simp only [List.map_cons, s5FrameEval, ↓reduceIte, Bool.false_eq_true, if_neg hx0, if_neg hy0,
                    s5OpsDF, s5OpDF, s5OpsDS, s5OpDS, s5OpsDBW, s5OpDBW, s5OpsBExt, s5OpBExt, s5OpsCExt, s5OpCExt]
                  refine congrArg (· :: tl.map s5FrameEval) ?_
                  refine prod6_ext rfl (by omega) (by omega) (by omega) ?_ ?_
                  · rw [← Multiset.singleton_add]; ac_rfl
                  · rw [← Multiset.singleton_add]; ac_rfl
                · intro p hp; simp only [List.mem_cons, if_neg hx0] at hp
                  rcases hp with rfl | htl
                  · exact ⟨rfl, ⟨hx2, hxy, hv_ws, hv_cs⟩, hv_cur⟩
                  · exact hv_tl p htl
            · simp only [↓reduceIte, if_neg hcond]
              exact ⟨rfl, fun _ h => by simp at h⟩

private lemma s5Dec_foldl_lockstep (L : List (Bool × ℕ × ℕ)) (st : List (Bool × List S5Op))
    (hv : ∀ p ∈ st, s5OpsValid p.1 p.2) :
    L.foldl s5EvStep (st.map s5FrameEval) = (L.foldl s5DecStep st).map s5FrameEval ∧
    (∀ p ∈ L.foldl s5DecStep st, s5OpsValid p.1 p.2) := by
  induction L generalizing st with
  | nil => exact ⟨rfl, hv⟩
  | cons c tl ih =>
    rcases s5DecStep_lockstep st c hv with ⟨h1, h2⟩
    simp only [List.foldl_cons, h1]
    exact ih (s5DecStep st c) h2

private def s5DecodeOps (L : List (Bool × ℕ × ℕ)) : List S5Op :=
  ((L.foldl s5DecStep []).headD (false, [])).2

private lemma s5DecodeOps_props (L : List (Bool × ℕ × ℕ)) (sd : Bool)
    (hlen : (L.foldl s5EvStep []).length = 1)
    (hsd : ((L.foldl s5EvStep []).headD (false, 0, 0, 0, 0, 0)).1 = sd) :
    let ops := s5DecodeOps L
    let g := (L.foldl s5EvStep []).headD (false, 0, 0, 0, 0, 0)
    s5OpsValid sd ops ∧
    s5OpsDF ops = g.2.1 ∧
    s5OpsDS ops = g.2.2.1 ∧
    (if sd then s5OpsDBW ops else s5OpsDBC ops) = g.2.2.2.1 ∧
    s5OpsBExt ops = g.2.2.2.2.1 ∧
    s5OpsCExt ops = g.2.2.2.2.2 := by
  rcases s5Dec_foldl_lockstep L [] (fun _ h => by simp at h) with ⟨heq, hv⟩
  simp only [List.map_nil] at heq
  rw [heq] at hlen hsd ⊢
  cases hst : L.foldl s5DecStep [] with
  | nil => rw [hst] at hlen; simp at hlen
  | cons p tl =>
    rw [hst] at hlen hsd hv
    cases tl with
    | cons _ _ => simp at hlen
    | nil =>
      rcases p with ⟨s, ops⟩
      simp only [List.map_cons, List.map_nil, List.headD_cons, s5FrameEval] at hsd ⊢
      subst hsd
      have hvo : s5OpsValid s ops := hv (s, ops) (by simp)
      exact ⟨by simpa [s5DecodeOps, hst] using hvo,
        by simp [s5DecodeOps, hst], by simp [s5DecodeOps, hst],
        by simp [s5DecodeOps, hst], by simp [s5DecodeOps, hst], by simp [s5DecodeOps, hst]⟩


private lemma fin_sum_eq_list_map_sum {α β : Type*} [AddCommMonoid β] {M : ℕ} (f : Fin M → α) (g : α → β) :
    (∑ i : Fin M, g (f i)) = ((List.ofFn f).map g).sum := by
  rw [List.map_ofFn, List.sum_ofFn]; rfl

private theorem main_proof : OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro n p q t sr b₁ c₁ D E
  dsimp only
  let P_H1 (f : List (Bool × ℕ × ℕ × ℕ × Multiset ℕ × Multiset ℕ) → Bool × ℕ × ℕ → List (Bool × ℕ × ℕ × ℕ × Multiset ℕ × Multiset ℕ)) : Prop :=
    let M := n + 3; let S := Multiset ℕ
    let ev := List.foldl f []
    let g s i := (ev (E s i)).headD (false, 0, 0, 0, 0, 0)
    let ds := ∑ s, ∑ i, (g s i).2.2.1; let df := ∑ s, ∑ i, (g s i).2.1
    2 ≤ p → p ≤ q → 3 ≤ q → q ≤ t → ¬(M + 1 ≤ t ∧ M ≤ p + q - 2) → 1 ≤ b₁ → 1 ≤ c₁ →
    (∀ s i, 2 ≤ D s i ∧ (ev (E s i)).length = 1 ∧ (g s i).1 = s) →
    (∀ s (i j : Fin M), i < j → D s i > D s j ∨ D s i = D s j ∧ (g s i).2.1 ≥ (g s j).2.1) →
    (∀ s, 3 ≤ D s 0) → (df = 0 → ¬(D true 0 = 3 ∧ D false 0 = 3)) →
    (∑ i, D true i) = 2 * M + 1 + sr + c₁ → (∑ i, D true i) + b₁ = (∑ i, D false i) + c₁ →
    p + q + t = 2 * M + 1 + df + b₁ + c₁ → sr + 3 ≤ M + c₁ → sr + 3 ≤ M + b₁ →
    (sr ≤ (∑ i, min (D true i - 2) (D false i - 2)) - 1 ∨ M = 3) →
    ∃ x y z : Perm (Fin (p + q + t + sr + ds)),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ replicate (sr + ds) 1 ∧
      fullCycleType y = (List.ofFn (fun i => D true i + (g true i).2.2.2.1) : S) + (∑ s, ∑ i, (g s i).2.2.2.2.1) + replicate b₁ 1 ∧
      fullCycleType z = (List.ofFn (fun i => D false i + (g false i).2.2.2.1) : S) + (∑ s, ∑ i, (g s i).2.2.2.2.2) + replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z
  suffices hmain : P_H1 s5EvStep by
    have htr : ∀ f, s5EvStep = f → P_H1 s5EvStep → P_H1 f := fun f hf => by subst hf; exact id
    refine htr _ ?_ hmain
    funext st c
    rcases c with ⟨b, _ | x, _ | y⟩ <;>
    rcases st with _ | ⟨⟨_, _, _, _, _, _⟩, _ | ⟨⟨_, _, _, _, _, _⟩, _ | ⟨⟨_, _, _, _, _, _⟩, tl⟩⟩⟩ <;>
    rfl
  dsimp only [P_H1]
  intro hp2 hpq hq3 hqt hhi hb1 hc1 hDE hlex hD0 hn33 hs1 hs2 hsumf hsrc hsrb hsr
  have hdec : ∀ s i,
      let ops := s5DecodeOps (E s i)
      let g := ((E s i).foldl s5EvStep []).headD (false, 0, 0, 0, 0, 0)
      s5OpsValid s ops ∧ s5OpsDF ops = g.2.1 ∧ s5OpsDS ops = g.2.2.1 ∧
      (if s then s5OpsDBW ops else s5OpsDBC ops) = g.2.2.2.1 ∧
      s5OpsBExt ops = g.2.2.2.2.1 ∧ s5OpsCExt ops = g.2.2.2.2.2 := fun s i =>
    s5DecodeOps_props (E s i) s (hDE s i).2.1 (hDE s i).2.2
  let bi (i : Fin (n + 3)) : S5Item := ⟨D true i, s5DecodeOps (E true i)⟩
  let ci (i : Fin (n + 3)) : S5Item := ⟨D false i, s5DecodeOps (E false i)⟩
  let bf : List S5Item := List.ofFn bi
  let cf : List S5Item := List.ofFn ci
  have hbfl : bf.length = n + 3 := List.length_ofFn
  have hcfl : cf.length = n + 3 := List.length_ofFn
  have hM3 : 3 ≤ n + 3 := by omega
  have hbf_all : ∀ it ∈ bf, it.valid true := fun it hit => by
    rcases List.mem_ofFn.mp hit with ⟨i, rfl⟩
    exact ⟨(hDE true i).1, (hdec true i).1⟩
  have hcf_all : ∀ it ∈ cf, it.valid false := fun it hit => by
    rcases List.mem_ofFn.mp hit with ⟨i, rfl⟩
    exact ⟨(hDE false i).1, (hdec false i).1⟩
  have hbflex : List.Pairwise s5LexItems bf := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [bf, List.getElem_ofFn, s5LexItems, bi, S5Item.dF]
    rw [(hdec true ⟨i, by clear * - hi hbfl; omega⟩).2.1, (hdec true ⟨j, by clear * - hj hbfl; omega⟩).2.1]
    exact hlex true ⟨i, by clear * - hi hbfl; omega⟩ ⟨j, by clear * - hj hbfl; omega⟩ hij
  have hcflex : List.Pairwise s5LexItems cf := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [cf, List.getElem_ofFn, s5LexItems, ci, S5Item.dF]
    rw [(hdec false ⟨i, by clear * - hi hcfl; omega⟩).2.1, (hdec false ⟨j, by clear * - hj hcfl; omega⟩).2.1]
    exact hlex false ⟨i, by clear * - hi hcfl; omega⟩ ⟨j, by clear * - hj hcfl; omega⟩ hij
  have hbf0 : 3 ≤ (bf[0]'(s5_lt0 hbfl hM3)).deg := by simp only [bf, List.getElem_ofFn, bi]; exact hD0 true
  have hcf0 : 3 ≤ (cf[0]'(s5_lt0 hcfl hM3)).deg := by simp only [cf, List.getElem_ofFn, ci]; exact hD0 false
  have hdf_eq : s5ItemsDF bf + s5ItemsDF cf = ∑ s : Bool, ∑ i : Fin (n + 3), ((E s i).foldl s5EvStep [] |>.headD (false, 0, 0, 0, 0, 0)).2.1 := by
    rw [Fintype.sum_bool, s5ItemsDF, s5ItemsDF, ← fin_sum_eq_list_map_sum bi S5Item.dF, ← fin_sum_eq_list_map_sum ci S5Item.dF]
    congr 1
    · exact Finset.sum_congr rfl (fun i _ => (hdec true i).2.1)
    · exact Finset.sum_congr rfl (fun i _ => (hdec false i).2.1)
  have hds_eq : s5ItemsDS bf + s5ItemsDS cf = ∑ s : Bool, ∑ i : Fin (n + 3), ((E s i).foldl s5EvStep [] |>.headD (false, 0, 0, 0, 0, 0)).2.2.1 := by
    rw [Fintype.sum_bool, s5ItemsDS, s5ItemsDS, ← fin_sum_eq_list_map_sum bi S5Item.ds, ← fin_sum_eq_list_map_sum ci S5Item.ds]
    congr 1
    · exact Finset.sum_congr rfl (fun i _ => (hdec true i).2.2.1)
    · exact Finset.sum_congr rfl (fun i _ => (hdec false i).2.2.1)
  have hsb_eq : (bf.map S5Item.deg).sum = ∑ i : Fin (n + 3), D true i := by
    rw [← fin_sum_eq_list_map_sum bi S5Item.deg]
  have hsc_eq : (cf.map S5Item.deg).sum = ∑ i : Fin (n + 3), D false i := by
    rw [← fin_sum_eq_list_map_sum ci S5Item.deg]
  have hdc_eq : s5DcapAll bf cf = (∑ i : Fin (n + 3), min (D true i - 2) (D false i - 2)) - 1 := by
    have h1 := s5DcapAll_add_one_eq bf cf (by clear * - hM3; omega) hbfl hcfl hbf0 hcf0
    have h2 : (((bf.map (fun it => it.deg - 2)).zip (cf.map (fun it => it.deg - 2))).map (fun p => min p.1 p.2)).sum =
        ∑ i : Fin (n + 3), min (D true i - 2) (D false i - 2) := by
      rw [← List.sum_ofFn]; congr 1
      apply List.ext_getElem (by simp [hbfl, hcfl]); intro i hi _
      simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn, bf, cf, bi, ci]
    rw [h2] at h1; clear * - h1; omega
  have hres := s5_originA_hi_regime_close (d := p + q + t + sr + ∑ s : Bool, ∑ i : Fin (n + 3), ((E s i).foldl s5EvStep [] |>.headD (false, 0, 0, 0, 0, 0)).2.2.1)
    hM3 hp2 hpq hq3 hqt hhi hb1 hc1 bf cf hbfl hcfl hbflex hcflex hbf_all hbf0 hcf_all hcf0
    (by rw [hdf_eq]; simp only [bf, cf, List.getElem_ofFn, bi, ci]; exact hn33)
    (by rw [hsb_eq]; exact hs1) (by rw [hsb_eq, hsc_eq]; exact hs2)
    (by clear * - hdf_eq hsumf; omega) hsrc hsrb (by rw [hdc_eq]; exact hsr)
    (by clear * - hds_eq; omega)
  have hwms_eq : s5ItemsWMs bf = (List.ofFn (fun i : Fin (n + 3) => D true i + ((E true i).foldl s5EvStep [] |>.headD (false, 0, 0, 0, 0, 0)).2.2.2.1) : Multiset ℕ) := by
    dsimp only [s5ItemsWMs, bf]; rw [List.map_ofFn]; congr 1; apply List.ext_getElem (by simp); intro i hi _
    simp only [List.getElem_ofFn, Function.comp_def, bi, S5Item.dbw]
    have h := (hdec true ⟨i, by clear * - hi; simp only [List.length_ofFn] at hi; exact hi⟩).2.2.2.1
    simp only [ite_true] at h; rw [h]
  have hcms_eq : s5ItemsCMs cf = (List.ofFn (fun i : Fin (n + 3) => D false i + ((E false i).foldl s5EvStep [] |>.headD (false, 0, 0, 0, 0, 0)).2.2.2.1) : Multiset ℕ) := by
    dsimp only [s5ItemsCMs, cf]; rw [List.map_ofFn]; congr 1; apply List.ext_getElem (by simp); intro i hi _
    simp only [List.getElem_ofFn, Function.comp_def, ci, S5Item.dbc]
    have h := (hdec false ⟨i, by clear * - hi; simp only [List.length_ofFn] at hi; exact hi⟩).2.2.2.1
    simp only [Bool.false_eq_true, ite_false] at h; rw [h]
  have hbext_eq : s5ItemsBExt bf + s5ItemsBExt cf = ∑ s : Bool, ∑ i : Fin (n + 3), ((E s i).foldl s5EvStep [] |>.headD (false, 0, 0, 0, 0, 0)).2.2.2.2.1 := by
    rw [Fintype.sum_bool, s5ItemsBExt, s5ItemsBExt, ← fin_sum_eq_list_map_sum bi S5Item.bExt, ← fin_sum_eq_list_map_sum ci S5Item.bExt]
    congr 1
    · exact Finset.sum_congr rfl (fun i _ => (hdec true i).2.2.2.2.1)
    · exact Finset.sum_congr rfl (fun i _ => (hdec false i).2.2.2.2.1)
  have hcext_eq : s5ItemsCExt bf + s5ItemsCExt cf = ∑ s : Bool, ∑ i : Fin (n + 3), ((E s i).foldl s5EvStep [] |>.headD (false, 0, 0, 0, 0, 0)).2.2.2.2.2 := by
    rw [Fintype.sum_bool, s5ItemsCExt, s5ItemsCExt, ← fin_sum_eq_list_map_sum bi S5Item.cExt, ← fin_sum_eq_list_map_sum ci S5Item.cExt]
    congr 1
    · exact Finset.sum_congr rfl (fun i _ => (hdec true i).2.2.2.2.2)
    · exact Finset.sum_congr rfl (fun i _ => (hdec false i).2.2.2.2.2)
  rcases hres with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hx, add_assoc sr, hds_eq]
  · rw [hy, hwms_eq, add_assoc _ (s5ItemsBExt bf), hbext_eq]
  · rw [hz, hcms_eq, add_assoc _ (s5ItemsCExt bf), hcext_eq]

end OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1.H1 :=
  OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1.main_proof
