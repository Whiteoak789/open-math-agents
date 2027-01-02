import OMAReductions.R_oeis_a211165_R2_H1_R1_H2_R1

open OMA.S_oeis_a211165

def reach : List ℕ → ℕ
  | [] => 1
  | d :: ds =>
    let r := reach ds
    r ||| (r <<< d)

def divList (m : ℕ) : List ℕ :=
  (List.range (m + 1)).filter fun d => decide (0 < d ∧ d ∣ m)

def practicalB (m : ℕ) : Bool :=
  decide (0 < m) &&
    (List.range ((divList m).sum + 1)).all fun k =>
      decide ((reach (divList m)).testBit k = true)

lemma reach_iff (ds : List ℕ) (k : ℕ) :
    (reach ds).testBit k = true ↔ ∃ t : List ℕ, List.Sublist t ds ∧ t.sum = k := by
  induction ds generalizing k with
  | nil =>
    simp only [reach]
    constructor
    · intro h
      have hk : k = 0 := (Nat.testBit_one_eq_true_iff_self_eq_zero).1 h
      subst hk
      exact ⟨[], List.Sublist.slnil, rfl⟩
    · rintro ⟨t, ht, hs⟩
      have ht' : t = [] := by simpa using ht
      subst ht'
      simp at hs
      subst hs
      simp
  | cons d ds ih =>
    simp only [reach, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
      decide_eq_true_eq]
    constructor
    · rintro (h | ⟨hle, hbit⟩)
      · obtain ⟨t, ht, hs⟩ := (ih k).1 h
        exact ⟨t, List.Sublist.cons d ht, hs⟩
      · obtain ⟨t, ht, hs⟩ := (ih (k - d)).1 hbit
        refine ⟨d :: t, List.Sublist.cons_cons d ht, ?_⟩
        simp [List.sum_cons, hs, Nat.add_sub_cancel' hle]
    · rintro ⟨t, ht, hs⟩
      cases t with
      | nil =>
        left
        have htd : List.Sublist [] ds := by
          cases ht with
          | cons _ h => exact h
        exact (ih k).2 ⟨[], htd, by simpa using hs⟩
      | cons a t =>
        cases ht with
        | cons _ h =>
          left
          exact (ih k).2 ⟨a :: t, h, hs⟩
        | cons_cons _ h =>
          right
          have hsum : d + t.sum = k := by simpa [List.sum_cons] using hs
          have hle : d ≤ k := by omega
          refine ⟨hle, (ih (k - d)).2 ⟨t, h, ?_⟩⟩
          omega

lemma divList_nodup (m : ℕ) : (divList m).Nodup :=
  (List.nodup_range (n := m + 1)).filter _

lemma mem_divList {m d : ℕ} : d ∈ divList m ↔ d ∈ m.divisors := by
  simp only [divList, List.mem_filter, List.mem_range, decide_eq_true_eq, Nat.mem_divisors]
  constructor
  · rintro ⟨hlt, hpos, hdvd⟩
    refine ⟨hdvd, ?_⟩
    intro hm
    subst hm
    omega
  · rintro ⟨hdvd, hm⟩
    have hle : d ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hdvd
    have hd0 : d ≠ 0 := by
      intro hz
      subst hz
      exact hm (Nat.eq_zero_of_zero_dvd hdvd)
    exact ⟨by omega, Nat.pos_of_ne_zero hd0, hdvd⟩

lemma sum_divList (m : ℕ) : (divList m).sum = ∑ d ∈ m.divisors, d := by
  have h := List.sum_toFinset (f := fun d : ℕ => d) (divList_nodup m)
  have hfin : (divList m).toFinset = m.divisors := by
    ext d
    simp [List.mem_toFinset, mem_divList]
  rw [← hfin]
  have h' : ∑ d ∈ (divList m).toFinset, d = (divList m).sum := by
    simpa [List.map_id] using h
  exact h'.symm

lemma practical_of_B {m : ℕ} (h : practicalB m = true) : Practical m := by
  rw [practicalB, Bool.and_eq_true] at h
  rcases h with ⟨hm, hall⟩
  rw [decide_eq_true_eq] at hm
  rw [List.all_eq_true] at hall
  refine ⟨hm, ?_⟩
  intro k hk
  have hklt : k < (divList m).sum + 1 := by
    rw [sum_divList]
    omega
  have hbit := hall k (List.mem_range.mpr hklt)
  rw [decide_eq_true_eq] at hbit
  obtain ⟨t, hsub, hsum⟩ := (reach_iff (divList m) k).1 hbit
  have htnd : t.Nodup := (divList_nodup m).sublist hsub
  have hs : t.toFinset ⊆ m.divisors := by
    intro d hd
    have hmem : d ∈ t := by simpa [List.mem_toFinset] using hd
    have hmeml : d ∈ divList m := List.Sublist.subset hsub hmem
    simpa [mem_divList] using hmeml
  have hsumf := List.sum_toFinset (f := fun d : ℕ => d) htnd
  have hsumk : ∑ d ∈ t.toFinset, d = k := by
    simpa [hsum, List.map_id] using hsumf
  exact ⟨t.toFinset, hs, hsumk⟩

def table : List (ℕ × ℕ × ℕ) := [
  (3, 269, 34),
  (5, 269, 34),
  (7, 269, 34),
  (19, 149, 144),
  (3, 311, 0),
  (3, 311, 2),
  (3, 281, 34),
  (5, 281, 34),
  (3, 311, 8),
  (5, 311, 8),
  (3, 179, 144),
  (5, 179, 144),
  (7, 179, 144),
  (17, 281, 34),
  (19, 281, 34),
  (17, 311, 8),
  (3, 191, 144),
  (5, 191, 144),
  (7, 191, 144),
  (3, 197, 144),
  (5, 197, 144),
  (3, 311, 34),
  (3, 347, 0),
  (3, 347, 2),
  (5, 347, 2),
  (7, 347, 2),
  (3, 347, 8),
  (5, 347, 8),
  (7, 347, 8),
  (17, 347, 0),
  (17, 347, 2),
  (19, 347, 2),
  (29, 197, 144),
  (17, 347, 8),
  (3, 227, 144),
  (5, 227, 144),
  (7, 227, 144),
  (31, 347, 2),
  (41, 197, 144),
  (3, 347, 34),
  (3, 239, 144),
  (5, 239, 144),
  (7, 239, 144),
  (79, 311, 2),
  (79, 281, 34),
  (41, 347, 8),
  (17, 347, 34),
  (17, 239, 144),
  (19, 239, 144),
  (89, 281, 34),
  (271, 101, 34),
  (89, 311, 8),
  (29, 347, 34),
  (29, 239, 144),
  (31, 239, 144),
  (3, 269, 144),
  (5, 269, 144),
  (7, 269, 144),
  (3, 419, 0),
  (3, 419, 2),
  (5, 419, 2),
  (3, 281, 144),
  (3, 419, 8),
  (5, 419, 8),
  (3, 431, 0),
  (3, 431, 2),
  (5, 431, 2),
  (7, 431, 2),
  (3, 431, 8),
  (5, 431, 8),
  (7, 431, 8),
  (17, 431, 0),
  (17, 431, 2),
  (19, 431, 2),
  (29, 281, 144),
  (3, 419, 34),
  (3, 311, 144),
  (5, 311, 144),
  (7, 311, 144),
  (3, 461, 0),
  (3, 461, 2),
  (3, 431, 34),
  (5, 431, 34),
  (3, 461, 8),
  (5, 461, 8),
  (7, 461, 8),
  (17, 461, 0),
  (17, 461, 2),
  (17, 431, 34),
  (19, 431, 34),
  (17, 461, 8),
  (19, 461, 8),
  (29, 461, 0),
  (29, 461, 2),
  (3, 347, 144),
  (5, 347, 144),
  (3, 461, 34),
  (5, 461, 34),
  (7, 461, 34),
  (41, 461, 2),
  (41, 431, 34),
  (17, 347, 144),
  (19, 347, 144),
  (17, 461, 34),
  (19, 461, 34),
  (89, 419, 8),
  (79, 431, 8),
  (29, 347, 144),
  (31, 347, 144),
  (3, 521, 0),
  (3, 521, 2),
  (5, 521, 2),
  (7, 521, 2),
  (3, 521, 8),
  (5, 521, 8),
  (7, 521, 8),
  (17, 521, 0),
  (17, 521, 2),
  (19, 521, 2),
  (79, 431, 34),
  (17, 521, 8),
  (19, 521, 8),
  (29, 521, 0),
  (29, 521, 2),
  (31, 521, 2),
  (449, 107, 0),
  (3, 521, 34),
  (5, 521, 34),
  (7, 521, 34),
  (41, 521, 2),
  (3, 419, 144),
  (5, 419, 144),
  (7, 419, 144),
  (3, 569, 0),
  (3, 569, 2),
  (5, 569, 2),
  (3, 431, 144),
  (3, 569, 8),
  (5, 569, 8),
  (7, 569, 8),
  (17, 569, 0),
  (17, 569, 2),
  (19, 569, 2),
  (17, 431, 144),
  (17, 569, 8),
  (19, 569, 8),
  (29, 569, 0),
  (29, 569, 2),
  (3, 599, 0),
  (3, 599, 2),
  (3, 569, 34),
  (3, 461, 144),
  (3, 599, 8)
]

def row (n : ℕ) : ℕ × ℕ × ℕ :=
  (table[(n - 306) / 2]?).getD (0, 0, 0)

def arith (n p q f : ℕ) : Bool :=
  decide (p + q + f = n ∧ p.Prime ∧ q.Prime ∧ (q + 2).Prime ∧
    (f = 0 ∨ f = 2 ∨ f = 8 ∨ f = 34 ∨ f = 144))

def hit (n : ℕ) : Bool :=
  let p := (row n).1
  let q := (row n).2.1
  let f := (row n).2.2
  arith n p q f && practicalB (p - 1) && practicalB (p + 1)

set_option maxHeartbeats 40000000 in
theorem goods : ((List.range 153).all fun i => hit (306 + 2 * i)) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a211165_R2_H1_R1_H2_R1.H1 := by
  intro n hlo hhi he
  have hidx : (n - 306) / 2 < 153 := by omega
  have hmemi : (n - 306) / 2 ∈ List.range 153 := List.mem_range.mpr hidx
  have hg := goods
  rw [List.all_eq_true] at hg
  have hb := hg ((n - 306) / 2) hmemi
  have hn : 306 + 2 * ((n - 306) / 2) = n := by
    have he' : n % 2 = 0 := by
      simpa [Nat.even_iff] using he
    omega
  rw [hn] at hb
  unfold hit row at hb
  rw [Bool.and_eq_true] at hb
  rcases hb with ⟨h12, hp2⟩
  rw [Bool.and_eq_true] at h12
  rcases h12 with ⟨ha, hp1⟩
  unfold arith at ha
  rw [decide_eq_true_eq] at ha
  rcases ha with ⟨hsum, hp, hq, hq2, hf⟩
  set p := ((table[(n - 306) / 2]?).getD (0, 0, 0)).1 with hpdef
  set q := ((table[(n - 306) / 2]?).getD (0, 0, 0)).2.1 with hqdef
  set f := ((table[(n - 306) / 2]?).getD (0, 0, 0)).2.2 with hfdef
  have hP1 : Practical (p - 1) := practical_of_B hp1
  have hP2 : Practical (p + 1) := practical_of_B hp2
  have hfex : ∃ j, Nat.fib j = f := by
    rcases hf with h0 | h2 | h8 | h34 | h144
    · refine ⟨0, ?_⟩
      rw [h0]
      decide
    · refine ⟨3, ?_⟩
      rw [h2]
      decide
    · refine ⟨6, ?_⟩
      rw [h8]
      decide
    · refine ⟨9, ?_⟩
      rw [h34]
      decide
    · refine ⟨12, ?_⟩
      rw [h144]
      decide
  unfold a
  have hmem : (p, q, f) ∈ {t : ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2} := by
    simp only [Set.mem_ofPred_eq, P]
    exact ⟨hsum, hp, hP1, hP2, hq, hq2, hfex⟩
  have hfin : Set.Finite {t : ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2} := by
    refine Set.Finite.subset (Set.finite_Iic (n, n, n)) ?_
    intro t ht
    simp only [Set.mem_ofPred_eq, P, Set.mem_Iic] at ht ⊢
    rcases ht with ⟨hsum', _, _, _, _, _, _⟩
    obtain ⟨p', q', f'⟩ := t
    simp only [Prod.mk_le_mk] at *
    omega
  exact (Set.ncard_pos hfin).2 ⟨(p, q, f), hmem⟩
