import OMAReductions.R_g_mms_universal_constant_R1_H2_R1_H3_R1

-- Proof of g-mms-universal-constant.R1.H2.R1.H3.R1.H1
-- Elementary pure-Nat proof: pick-order NIDO lifting + 4-item initial bags + bag-filling.
-- With m = n^n, D = 100 * m, T = 315 * m: 28 * D = 2800 * m < 2835 * m = 9 * T,
-- and any pool item has value <= 78 * m so every filled bag has value < 393 * m < 4 * D.

open Finset

namespace OMA.P_g_mms_universal_constant_R1_H2_R1_H3_R1_H1

private lemma four_mul_le_pow_self {n : ℕ} (hn : 5 ≤ n) : 4 * n ≤ n ^ n := by
  have h1 : 4 * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
  have h2 : n * n = n ^ 2 := (sq n).symm
  have h3 : n ^ 2 ≤ n ^ n := Nat.pow_le_pow_right (by omega) (by omega)
  omega

private lemma exists_antitone_equiv {G : Type*} [Fintype G] {m : ℕ}
    (hm : Fintype.card G = m) (w : G → ℕ) :
    ∃ π : Fin m ≃ G, Antitone (fun r : Fin m => w (π r)) := by
  let e : Fin m ≃ G := (Fintype.equivFinOfCardEq hm).symm
  let f : Fin m → ℕᵒᵈ := fun r => OrderDual.toDual (w (e r))
  let σ : Equiv.Perm (Fin m) := Tuple.sort f
  refine ⟨σ.trans e, ?_⟩
  intro r₁ r₂ hle
  have h := Tuple.monotone_sort f hle
  exact OrderDual.toDual_le_toDual.mp h

private lemma pick_order_step {n m k : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    (hm : Fintype.card G = m) (W : Fin n → G → ℕ) (π : Fin n → Fin m ≃ G)
    (hanti : ∀ i, Antitone (fun r : Fin m => W i (π i r)))
    (a_ord : Fin m → Fin n) (hk : k < m)
    (avail : Finset G) (alloc : Fin n → Finset G)
    (hcard : avail.card = m - k)
    (hdisj : ∀ i j, i ≠ j → Disjoint (alloc i) (alloc j))
    (havail : ∀ i, Disjoint avail (alloc i))
    (hval : ∀ i, ∑ r ∈ univ.filter (fun r : Fin m => r.val < k ∧ a_ord r = i),
      W i (π i r) ≤ ∑ p ∈ alloc i, W i p) :
    ∃ (avail' : Finset G) (alloc' : Fin n → Finset G),
      avail'.card = m - (k + 1) ∧
      (∀ i j, i ≠ j → Disjoint (alloc' i) (alloc' j)) ∧
      (∀ i, Disjoint avail' (alloc' i)) ∧
      (∀ i, ∑ r ∈ univ.filter (fun r : Fin m => r.val < k + 1 ∧ a_ord r = i),
        W i (π i r) ≤ ∑ p ∈ alloc' i, W i p) := by
  classical
  let rk : Fin m := ⟨k, hk⟩
  let i₀ : Fin n := a_ord rk
  have hne : avail.Nonempty := card_pos.mp (by omega)
  obtain ⟨g, hg_mem, hg_max⟩ := exists_max_image avail (W i₀) hne
  have hg_ge : W i₀ (π i₀ rk) ≤ W i₀ g := by
    let S_top : Finset G := (Iic rk).image (π i₀)
    have hS_card : S_top.card = k + 1 := by
      rw [card_image_of_injective _ (π i₀).injective, Fin.card_Iic]
    have hcomp_card : (univ \ avail).card = k := by
      have htot : (univ \ avail).card + avail.card = m := by
        rw [add_comm, ← card_union_of_disjoint disjoint_sdiff, union_sdiff_of_subset (subset_univ avail),
          card_univ, hm]
      omega
    have hex : ∃ x ∈ S_top, x ∈ avail := by
      by_contra h
      push Not at h
      have hsub : S_top ⊆ univ \ avail := fun x hx =>
        mem_sdiff.mpr ⟨mem_univ x, h x hx⟩
      have hle := card_le_card hsub
      omega
    obtain ⟨x, hx_top, hx_avail⟩ := hex
    obtain ⟨r, hr_le, rfl⟩ := mem_image.mp hx_top
    have h1 : W i₀ (π i₀ rk) ≤ W i₀ (π i₀ r) := hanti i₀ (mem_Iic.mp hr_le)
    have h2 : W i₀ (π i₀ r) ≤ W i₀ g := hg_max _ hx_avail
    exact h1.trans h2
  refine ⟨avail.erase g, fun j => if j = i₀ then insert g (alloc j) else alloc j, ?_, ?_, ?_, ?_⟩
  · rw [card_erase_of_mem hg_mem, hcard]; omega
  · intro i j hij
    by_cases hi : i = i₀
    · have hj : j ≠ i₀ := by intro h; exact hij (hi.trans h.symm)
      simp only [hi, hj, ↓reduceIte, disjoint_insert_left]
      exact ⟨disjoint_left.mp (havail j) hg_mem, hdisj i₀ j (by rwa [← hi])⟩
    · by_cases hj : j = i₀
      · simp only [hi, hj, ↓reduceIte, disjoint_insert_right]
        exact ⟨disjoint_left.mp (havail i) hg_mem, hdisj i i₀ (by rwa [← hj])⟩
      · simp only [hi, hj, ↓reduceIte]
        exact hdisj i j hij
  · intro j
    by_cases hj : j = i₀
    · simp only [hj, ↓reduceIte, disjoint_insert_right]
      exact ⟨notMem_erase g avail, (havail i₀).mono_left (erase_subset g avail)⟩
    · simp only [hj, ↓reduceIte]
      exact (havail j).mono_left (erase_subset g avail)
  · intro i
    by_cases hi : i = i₀
    · rw [hi]
      simp only [↓reduceIte]
      have hfilt : univ.filter (fun r : Fin m => r.val < k + 1 ∧ a_ord r = i₀) =
          insert rk (univ.filter (fun r : Fin m => r.val < k ∧ a_ord r = i₀)) := by
        ext r
        simp only [mem_filter, mem_univ, true_and, mem_insert]
        constructor
        · intro ⟨hr, ha⟩
          by_cases heq : r.val = k
          · left; exact Fin.ext heq
          · right; exact ⟨by omega, ha⟩
        · intro h
          rcases h with rfl | ⟨hr, ha⟩
          · exact ⟨by dsimp [rk]; omega, rfl⟩
          · exact ⟨by omega, ha⟩
      have hrk_nmem : rk ∉ univ.filter (fun r : Fin m => r.val < k ∧ a_ord r = i₀) := by
        simp [rk]
      have hg_nmem : g ∉ alloc i₀ := disjoint_left.mp (havail i₀) hg_mem
      rw [hfilt, sum_insert hrk_nmem, sum_insert hg_nmem]
      exact Nat.add_le_add hg_ge (hval i₀)
    · simp only [hi, ↓reduceIte]
      have hfilt : univ.filter (fun r : Fin m => r.val < k + 1 ∧ a_ord r = i) =
          univ.filter (fun r : Fin m => r.val < k ∧ a_ord r = i) := by
        ext r
        simp only [mem_filter, mem_univ, true_and]
        constructor
        · intro ⟨hr, ha⟩
          refine ⟨?_, ha⟩
          by_contra hge
          have heq : r = rk := Fin.ext (by dsimp [rk]; omega)
          rw [heq] at ha
          exact hi ha.symm
        · intro ⟨hr, ha⟩
          exact ⟨by omega, ha⟩
      rw [hfilt]
      exact hval i

private lemma pick_order_lift {n m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    (hn : 0 < n) (hm : Fintype.card G = m) (W : Fin n → G → ℕ)
    (π : Fin n → Fin m ≃ G)
    (hanti : ∀ i, Antitone (fun r : Fin m => W i (π i r)))
    (a_ord : Fin m → Fin n) :
    ∃ a : G → Fin n,
      ∀ i, ∑ r ∈ univ.filter (fun r : Fin m => a_ord r = i), W i (π i r) ≤
        ∑ p ∈ univ.filter (fun p : G => a p = i), W i p := by
  classical
  have hind : ∀ k ≤ m, ∃ (avail : Finset G) (alloc : Fin n → Finset G),
      avail.card = m - k ∧
      (∀ i j, i ≠ j → Disjoint (alloc i) (alloc j)) ∧
      (∀ i, Disjoint avail (alloc i)) ∧
      (∀ i, ∑ r ∈ univ.filter (fun r : Fin m => r.val < k ∧ a_ord r = i),
        W i (π i r) ≤ ∑ p ∈ alloc i, W i p) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨univ, fun _ => ∅, ?_, ?_, ?_, ?_⟩
      · simp [hm]
      · intro i j _; simp
      · intro i; simp
      · intro i; simp
    | succ k ih =>
      intro hk
      obtain ⟨avail, alloc, hcard, hdisj, havail, hval⟩ := ih (by omega)
      exact pick_order_step hm W π hanti a_ord (by omega) avail alloc hcard hdisj havail hval
  obtain ⟨_, alloc, _, hdisj, _, hval⟩ := hind m le_rfl
  let a : G → Fin n := fun p =>
    if h : ∃ i, p ∈ alloc i then Classical.choose h else ⟨0, hn⟩
  refine ⟨a, fun i => ?_⟩
  have h1 : univ.filter (fun r : Fin m => r.val < m ∧ a_ord r = i) =
      univ.filter (fun r : Fin m => a_ord r = i) := by
    ext r; simp
  have hsub : alloc i ⊆ univ.filter (fun p : G => a p = i) := by
    intro p hp
    refine mem_filter.mpr ⟨mem_univ p, ?_⟩
    have hex : ∃ j, p ∈ alloc j := ⟨i, hp⟩
    have hc : p ∈ alloc (Classical.choose hex) := Classical.choose_spec hex
    have heq : Classical.choose hex = i := by
      by_contra hne
      exact disjoint_left.mp (hdisj _ _ hne) hc hp
    simp [a, hex, heq]
  have h2 : ∑ p ∈ alloc i, W i p ≤ ∑ p ∈ univ.filter (fun p : G => a p = i), W i p :=
    sum_le_sum_of_subset hsub
  rw [← h1]
  exact (hval i).trans h2

private def initBag {n m : ℕ} (h4n : 4 * n ≤ m) (j : Fin n) : Finset (Fin m) :=
  {⟨4 * j.val, by omega⟩, ⟨4 * j.val + 1, by omega⟩,
   ⟨4 * j.val + 2, by omega⟩, ⟨4 * j.val + 3, by omega⟩}

private lemma initBag_card {n m : ℕ} (h4n : 4 * n ≤ m) (j : Fin n) :
    (initBag h4n j).card = 4 := by
  unfold initBag
  have h01 : (⟨4 * j.val, by omega⟩ : Fin m) ≠ ⟨4 * j.val + 1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp only at this; omega
  have h02 : (⟨4 * j.val, by omega⟩ : Fin m) ≠ ⟨4 * j.val + 2, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp only at this; omega
  have h03 : (⟨4 * j.val, by omega⟩ : Fin m) ≠ ⟨4 * j.val + 3, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp only at this; omega
  have h12 : (⟨4 * j.val + 1, by omega⟩ : Fin m) ≠ ⟨4 * j.val + 2, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp only at this; omega
  have h13 : (⟨4 * j.val + 1, by omega⟩ : Fin m) ≠ ⟨4 * j.val + 3, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp only at this; omega
  have h23 : (⟨4 * j.val + 2, by omega⟩ : Fin m) ≠ ⟨4 * j.val + 3, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp only at this; omega
  simp [h01, h02, h03, h12, h13, h23]

private lemma initBag_lt {n m : ℕ} (h4n : 4 * n ≤ m) (j : Fin n) {x : Fin m}
    (hx : x ∈ initBag h4n j) : x.val < 4 * n := by
  unfold initBag at hx
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> dsimp only <;> omega

private lemma initBag_disjoint {n m : ℕ} (h4n : 4 * n ≤ m) {j₁ j₂ : Fin n} (hne : j₁ ≠ j₂) :
    Disjoint (initBag h4n j₁) (initBag h4n j₂) := by
  rw [disjoint_left]
  intro x h1 h2
  have hv : j₁.val ≠ j₂.val := fun h => hne (Fin.ext h)
  unfold initBag at h1 h2
  simp only [mem_insert, mem_singleton] at h1 h2
  rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with heq | heq | heq | heq <;>
    (have := congrArg Fin.val heq; dsimp only at this; omega)

private lemma initBag_sum_le {n m D : ℕ} (h4n : 4 * n ≤ m) (v : Fin m → ℕ)
    (hlt : ∀ x, v x < D) (j : Fin n) :
    ∑ x ∈ initBag h4n j, v x ≤ 4 * D := by
  calc ∑ x ∈ initBag h4n j, v x
      ≤ ∑ _x ∈ initBag h4n j, D := sum_le_sum fun x _ => (hlt x).le
    _ = (initBag h4n j).card * D := by simp
    _ = 4 * D := by rw [initBag_card]

private lemma pool0_disjoint_initBag {n m : ℕ} (h4n : 4 * n ≤ m) (j : Fin n) :
    Disjoint (univ.filter (fun x : Fin m => 4 * n ≤ x.val)) (initBag h4n j) := by
  rw [disjoint_left]
  intro x hx hbj
  have h1 : 4 * n ≤ x.val := (mem_filter.mp hx).2
  have h2 : x.val < 4 * n := initBag_lt h4n j hbj
  omega

private lemma pool0_union_initBags_sum {n m : ℕ} (h4n : 4 * n ≤ m) (v : Fin m → ℕ) :
    (∑ x ∈ univ.filter (fun x : Fin m => 4 * n ≤ x.val), v x) +
      (∑ j : Fin n, ∑ x ∈ initBag h4n j, v x) = ∑ x : Fin m, v x := by
  have hdisj : ((univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint (initBag h4n) :=
    fun _ _ _ _ hne => initBag_disjoint h4n hne
  have hbi : ∑ j : Fin n, ∑ x ∈ initBag h4n j, v x = ∑ x ∈ univ.biUnion (initBag h4n), v x :=
    (sum_biUnion hdisj).symm
  have hcomp : univ.biUnion (initBag h4n) = univ.filter (fun x : Fin m => x.val < 4 * n) := by
    ext x
    simp only [mem_biUnion, mem_univ, true_and, mem_filter]
    constructor
    · rintro ⟨j, hj⟩; exact initBag_lt h4n j hj
    · intro hx
      let j : Fin n := ⟨x.val / 4, by omega⟩
      refine ⟨j, ?_⟩
      unfold initBag
      simp only [mem_insert, mem_singleton]
      have hmod : x.val % 4 = 0 ∨ x.val % 4 = 1 ∨ x.val % 4 = 2 ∨ x.val % 4 = 3 := by omega
      rcases hmod with h | h | h | h
      · left; exact Fin.ext (by dsimp [j]; omega)
      · right; left; exact Fin.ext (by dsimp [j]; omega)
      · right; right; left; exact Fin.ext (by dsimp [j]; omega)
      · right; right; right; exact Fin.ext (by dsimp [j]; omega)
  rw [hbi, hcomp, add_comm]
  have hsplit := sum_filter_add_sum_filter_not (univ : Finset (Fin m)) (fun x => x.val < 4 * n) v
  convert hsplit using 2
  congr 1
  ext x
  simp [not_lt]

private lemma phase_a_run {n m D T : ℕ} (h4n : 4 * n ≤ m) (W : Fin n → Fin m → ℕ)
    (hD : ∀ i x, W i x < D) :
    ∀ (r : ℕ) (A J : Finset (Fin n)) (X : Fin n → Finset (Fin m)),
      A.card ≤ r →
      A.card = J.card →
      (∀ i ∉ A, ∀ i' ∉ A, i ≠ i' → Disjoint (X i) (X i')) →
      (∀ i ∉ A, ∀ j ∈ J, Disjoint (X i) (initBag h4n j)) →
      (∀ i ∉ A, Disjoint (X i) (univ.filter (fun x : Fin m => 4 * n ≤ x.val))) →
      (∀ i ∉ A, T ≤ ∑ x ∈ X i, W i x) →
      (∀ k ∈ A, 4 * A.card * D ≤
        (∑ x ∈ univ.filter (fun x : Fin m => 4 * n ≤ x.val), W k x) +
        (∑ j ∈ J, ∑ x ∈ initBag h4n j, W k x) + m) →
      ∃ (A' J' : Finset (Fin n)) (X' : Fin n → Finset (Fin m)),
        A'.card = J'.card ∧
        (∀ i ∉ A', ∀ i' ∉ A', i ≠ i' → Disjoint (X' i) (X' i')) ∧
        (∀ i ∉ A', ∀ j ∈ J', Disjoint (X' i) (initBag h4n j)) ∧
        (∀ i ∉ A', Disjoint (X' i) (univ.filter (fun x : Fin m => 4 * n ≤ x.val))) ∧
        (∀ i ∉ A', T ≤ ∑ x ∈ X' i, W i x) ∧
        (∀ k ∈ A', ∀ j ∈ J', ∑ x ∈ initBag h4n j, W k x < T) ∧
        (∀ k ∈ A', 4 * A'.card * D ≤
          (∑ x ∈ univ.filter (fun x : Fin m => 4 * n ≤ x.val), W k x) +
          (∑ j ∈ J', ∑ x ∈ initBag h4n j, W k x) + m) := by
  intro r
  induction r with
  | zero =>
    intro A J X hle hcard hdd hdj hdp hval hsum
    refine ⟨A, J, X, hcard, hdd, hdj, hdp, hval, ?_, hsum⟩
    intro k hk
    have hemp : A = ∅ := card_eq_zero.mp (by omega)
    rw [hemp] at hk; simp at hk
  | succ r ih =>
    intro A J X hle hcard hdd hdj hdp hval hsum
    by_cases hex : ∃ i ∈ A, ∃ j ∈ J, T ≤ ∑ x ∈ initBag h4n j, W i x
    · obtain ⟨i₀, hi₀, j₀, hj₀, hge⟩ := hex
      let A1 := A.erase i₀
      let J1 := J.erase j₀
      let X1 : Fin n → Finset (Fin m) := fun i => if i = i₀ then initBag h4n j₀ else X i
      have hA1_card : A1.card = A.card - 1 := card_erase_of_mem hi₀
      have hJ1_card : J1.card = J.card - 1 := card_erase_of_mem hj₀
      have hApos : 1 ≤ A.card := card_pos.mpr ⟨i₀, hi₀⟩
      apply ih A1 J1 X1 (by omega) (by omega)
      · intro i hi i' hi' hne
        by_cases h1 : i = i₀
        · subst h1
          have h2 : i' ≠ i := hne.symm
          have hni' : i' ∉ A := fun h => hi' (mem_erase.mpr ⟨h2, h⟩)
          simp only [X1, if_pos rfl, if_neg h2]
          exact (hdj i' hni' j₀ hj₀).symm
        · by_cases h2 : i' = i₀
          · subst h2
            have hni : i ∉ A := fun h => hi (mem_erase.mpr ⟨h1, h⟩)
            simp only [X1, if_neg h1, if_pos rfl]
            exact hdj i hni j₀ hj₀
          · have hni : i ∉ A := fun h => hi (mem_erase.mpr ⟨h1, h⟩)
            have hni' : i' ∉ A := fun h => hi' (mem_erase.mpr ⟨h2, h⟩)
            simp only [X1, if_neg h1, if_neg h2]
            exact hdd i hni i' hni' hne
      · intro i hi j hj
        have hne_j : j ≠ j₀ := (mem_erase.mp hj).1
        have hjJ : j ∈ J := (mem_erase.mp hj).2
        by_cases h1 : i = i₀
        · subst h1; simp only [X1, if_pos rfl]; exact initBag_disjoint h4n hne_j.symm
        · have hni : i ∉ A := fun h => hi (mem_erase.mpr ⟨h1, h⟩)
          simp only [X1, if_neg h1]; exact hdj i hni j hjJ
      · intro i hi
        by_cases h1 : i = i₀
        · subst h1; simp only [X1, if_pos rfl]; exact (pool0_disjoint_initBag h4n j₀).symm
        · have hni : i ∉ A := fun h => hi (mem_erase.mpr ⟨h1, h⟩)
          simp only [X1, if_neg h1]; exact hdp i hni
      · intro i hi
        by_cases h1 : i = i₀
        · subst h1; simp only [X1, if_pos rfl]; exact hge
        · have hni : i ∉ A := fun h => hi (mem_erase.mpr ⟨h1, h⟩)
          simp only [X1, if_neg h1]; exact hval i hni
      · intro k hk
        have hkA : k ∈ A := (mem_erase.mp hk).2
        have hsk := hsum k hkA
        have hsplit : ∑ j ∈ J, ∑ x ∈ initBag h4n j, W k x =
            (∑ x ∈ initBag h4n j₀, W k x) + (∑ j ∈ J1, ∑ x ∈ initBag h4n j, W k x) :=
          (add_sum_erase J (fun j => ∑ x ∈ initBag h4n j, W k x) hj₀).symm
        have hbj := initBag_sum_le h4n (W k) (hD k) j₀
        have hmul : 4 * A1.card * D + 4 * D = 4 * A.card * D := by
          rw [hA1_card]
          have : A.card = (A.card - 1) + 1 := by omega
          nth_rw 2 [this]
          ring
        rw [hsplit] at hsk
        omega
    · push Not at hex
      exact ⟨A, J, X, hcard, hdd, hdj, hdp, hval, hex, hsum⟩

private lemma phase_b_run {n m : ℕ} (h4n : 4 * n ≤ m) (W : Fin n → Fin m → ℕ)
    (hanti : ∀ i, Antitone (W i)) :
    let D := 100 * m
    let T := 315 * m
    ∀ (r : ℕ) (A J : Finset (Fin n)) (pool : Finset (Fin m)) (X : Fin n → Finset (Fin m)),
      A.card ≤ r →
      A.card = J.card →
      pool ⊆ univ.filter (fun x : Fin m => 4 * n ≤ x.val) →
      (∀ i ∉ A, ∀ i' ∉ A, i ≠ i' → Disjoint (X i) (X i')) →
      (∀ i ∉ A, ∀ j ∈ J, Disjoint (X i) (initBag h4n j)) →
      (∀ i ∉ A, Disjoint (X i) pool) →
      (∀ i ∉ A, T ≤ ∑ x ∈ X i, W i x) →
      (∀ k ∈ A, ∀ j ∈ J, ∑ x ∈ initBag h4n j, W k x < T) →
      (∀ k ∈ A, 4 * A.card * D ≤
        (∑ x ∈ pool, W k x) + (∑ j ∈ J, ∑ x ∈ initBag h4n j, W k x) + m) →
      ∃ Y : Fin n → Finset (Fin m),
        (∀ i i', i ≠ i' → Disjoint (Y i) (Y i')) ∧
        (∀ i, T ≤ ∑ x ∈ Y i, W i x) := by
  intro D T r
  induction r with
  | zero =>
    intro A J pool X hle _ _ hdd _ _ hval _ _
    have hemp : A = ∅ := card_eq_zero.mp (by omega)
    exact ⟨X, fun i i' hne => hdd i (by simp [hemp]) i' (by simp [hemp]) hne,
      fun i => hval i (by simp [hemp])⟩
  | succ r ih =>
    intro A J pool X hle hcard hpool hdd hdj hdp hval hlt hsum
    by_cases hA : A.Nonempty
    · obtain ⟨k₀, hk₀⟩ := hA
      have hJne : J.Nonempty := card_pos.mp (by have := card_pos.mpr ⟨k₀, hk₀⟩; omega)
      obtain ⟨j₀, hj₀⟩ := hJne
      have hdisj_b0_pool : Disjoint (initBag h4n j₀) pool :=
        ((pool0_disjoint_initBag h4n j₀).mono_left hpool).symm
      -- Every item in pool is <= 79 * m for every k ∈ A (since 4 * 79 = 316 > 315)
      have hitem : ∀ k ∈ A, ∀ g ∈ pool, W k g ≤ 79 * m := by
        intro k hk g hg
        have hg_ge : 4 * n ≤ g.val := (mem_filter.mp (hpool hg)).2
        have h4 : 4 * W k g ≤ ∑ x ∈ initBag h4n j₀, W k x := by
          calc 4 * W k g
              = (initBag h4n j₀).card * W k g := by rw [initBag_card]
            _ = ∑ _x ∈ initBag h4n j₀, W k g := by simp
            _ ≤ ∑ x ∈ initBag h4n j₀, W k x := sum_le_sum fun x hx =>
                hanti k (show x ≤ g from by
                  have hxl := initBag_lt h4n j₀ hx
                  change x.val ≤ g.val; omega)
        have hb := hlt k hk j₀ hj₀
        change ∑ x ∈ initBag h4n j₀, W k x < 315 * m at hb
        omega
      -- B_0 j_0 ∪ pool is feasible for k_0
      have hfeas : ∃ i ∈ A, T ≤ ∑ x ∈ initBag h4n j₀ ∪ pool, W i x := by
        refine ⟨k₀, hk₀, ?_⟩
        rw [sum_union hdisj_b0_pool]
        have hsk := hsum k₀ hk₀
        have hsplit : ∑ j ∈ J, ∑ x ∈ initBag h4n j, W k₀ x =
            (∑ x ∈ initBag h4n j₀, W k₀ x) + (∑ j ∈ J.erase j₀, ∑ x ∈ initBag h4n j, W k₀ x) :=
          (add_sum_erase J (fun j => ∑ x ∈ initBag h4n j, W k₀ x) hj₀).symm
        have hrest : ∑ j ∈ J.erase j₀, ∑ x ∈ initBag h4n j, W k₀ x ≤ (J.erase j₀).card * (4 * D) := by
          calc ∑ j ∈ J.erase j₀, ∑ x ∈ initBag h4n j, W k₀ x
              ≤ ∑ _j ∈ J.erase j₀, (4 * D) := sum_le_sum fun j hj => by
                have := hlt k₀ hk₀ j (mem_erase.mp hj).2
                change ∑ x ∈ initBag h4n j, W k₀ x < 315 * m at this
                dsimp only [D]; omega
            _ = (J.erase j₀).card * (4 * D) := by simp
        have hJecard : (J.erase j₀).card = A.card - 1 := by
          rw [card_erase_of_mem hj₀, hcard]
        have hApos : 1 ≤ A.card := card_pos.mpr ⟨k₀, hk₀⟩
        have hmul : (A.card - 1) * (4 * D) + 4 * D = 4 * A.card * D := by
          have : A.card = (A.card - 1) + 1 := by omega
          nth_rw 2 [this]
          ring
        rw [hsplit] at hsk
        rw [hJecard] at hrest
        dsimp only [D, T] at hsk hrest hmul ⊢
        omega
      -- Pick minimum-cardinality subset Q ⊆ pool achieving T for some i* ∈ A
      let good : Finset (Finset (Fin m)) :=
        pool.powerset.filter (fun Q => ∃ i ∈ A, T ≤ ∑ x ∈ initBag h4n j₀ ∪ Q, W i x)
      have hgood_ne : good.Nonempty := ⟨pool, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, hfeas⟩⟩
      obtain ⟨Q, hQ_mem, hQ_min⟩ := exists_min_image good Finset.card hgood_ne
      have hQ_sub : Q ⊆ pool := mem_powerset.mp (mem_filter.mp hQ_mem).1
      obtain ⟨istar, histar, hQ_ge⟩ := (mem_filter.mp hQ_mem).2
      have hdisj_b0_Q : Disjoint (initBag h4n j₀) Q := hdisj_b0_pool.mono_right hQ_sub
      have hQ_ne : Q.Nonempty := by
        by_contra h
        rw [not_nonempty_iff_eq_empty] at h
        rw [h, union_empty] at hQ_ge
        exact (hlt istar histar j₀ hj₀).not_ge hQ_ge
      obtain ⟨gstar, hgstar⟩ := hQ_ne
      -- By minimality of Q, B_0 j_0 ∪ Q has value < 4 * D for every k ∈ A
      have hQ_ub : ∀ k ∈ A, ∑ x ∈ initBag h4n j₀ ∪ Q, W k x ≤ 4 * D := by
        intro k hk
        have hlt_er : ∑ x ∈ initBag h4n j₀ ∪ Q.erase gstar, W k x < T := by
          by_contra hge
          push Not at hge
          have hmem_er : Q.erase gstar ∈ good :=
            mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset gstar Q).trans hQ_sub), ⟨k, hk, hge⟩⟩
          have hle_c := hQ_min _ hmem_er
          have hlt_c := card_erase_lt_of_mem hgstar
          omega
        have hg_in_pool : gstar ∈ pool := hQ_sub hgstar
        have hgw := hitem k hk gstar hg_in_pool
        have hdisj_er : Disjoint (initBag h4n j₀) (Q.erase gstar) :=
          hdisj_b0_Q.mono_right (erase_subset gstar Q)
        rw [sum_union hdisj_b0_Q]
        rw [sum_union hdisj_er] at hlt_er
        have hqsplit : ∑ x ∈ Q, W k x = W k gstar + ∑ x ∈ Q.erase gstar, W k x :=
          (add_sum_erase Q (W k) hgstar).symm
        rw [hqsplit]
        dsimp only [D, T] at hlt_er ⊢
        omega
      let A1 := A.erase istar
      let J1 := J.erase j₀
      let pool1 := pool \ Q
      let X1 : Fin n → Finset (Fin m) := fun i => if i = istar then initBag h4n j₀ ∪ Q else X i
      have hA1_card : A1.card = A.card - 1 := card_erase_of_mem histar
      have hJ1_card : J1.card = J.card - 1 := card_erase_of_mem hj₀
      have hApos : 1 ≤ A.card := card_pos.mpr ⟨istar, histar⟩
      apply ih A1 J1 pool1 X1 (by omega) (by omega) (sdiff_subset.trans hpool)
      · intro i hi i' hi' hne
        by_cases h1 : i = istar
        · subst h1
          have h2 : i' ≠ i := hne.symm
          have hni' : i' ∉ A := fun h => hi' (mem_erase.mpr ⟨h2, h⟩)
          simp only [X1, if_pos rfl, if_neg h2, disjoint_union_left]
          exact ⟨(hdj i' hni' j₀ hj₀).symm, ((hdp i' hni').mono_right hQ_sub).symm⟩
        · by_cases h2 : i' = istar
          · subst h2
            have hni : i ∉ A := fun h => hi (mem_erase.mpr ⟨h1, h⟩)
            simp only [X1, if_neg h1, if_pos rfl, disjoint_union_right]
            exact ⟨hdj i hni j₀ hj₀, (hdp i hni).mono_right hQ_sub⟩
          · have hni : i ∉ A := fun h => hi (mem_erase.mpr ⟨h1, h⟩)
            have hni' : i' ∉ A := fun h => hi' (mem_erase.mpr ⟨h2, h⟩)
            simp only [X1, if_neg h1, if_neg h2]
            exact hdd i hni i' hni' hne
      · intro i hi j hj
        have hne_j : j ≠ j₀ := (mem_erase.mp hj).1
        have hjJ : j ∈ J := (mem_erase.mp hj).2
        by_cases h1 : i = istar
        · subst h1
          simp only [X1, if_pos rfl, disjoint_union_left]
          exact ⟨initBag_disjoint h4n hne_j.symm,
            ((pool0_disjoint_initBag h4n j).mono_left (hQ_sub.trans hpool))⟩
        · have hni : i ∉ A := fun h => hi (mem_erase.mpr ⟨h1, h⟩)
          simp only [X1, if_neg h1]
          exact hdj i hni j hjJ
      · intro i hi
        by_cases h1 : i = istar
        · subst h1
          simp only [X1, if_pos rfl, disjoint_union_left]
          exact ⟨hdisj_b0_pool.mono_right sdiff_subset, disjoint_sdiff⟩
        · have hni : i ∉ A := fun h => hi (mem_erase.mpr ⟨h1, h⟩)
          simp only [X1, if_neg h1]
          exact (hdp i hni).mono_right sdiff_subset
      · intro i hi
        by_cases h1 : i = istar
        · subst h1; simp only [X1, if_pos rfl]; exact hQ_ge
        · have hni : i ∉ A := fun h => hi (mem_erase.mpr ⟨h1, h⟩)
          simp only [X1, if_neg h1]; exact hval i hni
      · intro k hk j hj
        exact hlt k (mem_erase.mp hk).2 j (mem_erase.mp hj).2
      · intro k hk
        have hkA : k ∈ A := (mem_erase.mp hk).2
        have hsk := hsum k hkA
        have hub := hQ_ub k hkA
        rw [sum_union hdisj_b0_Q] at hub
        have hpsplit : ∑ x ∈ pool, W k x = (∑ x ∈ pool1, W k x) + (∑ x ∈ Q, W k x) := by
          dsimp only [pool1]
          rw [add_comm, ← sum_union disjoint_sdiff, union_sdiff_of_subset hQ_sub]
        have hjsplit : ∑ j ∈ J, ∑ x ∈ initBag h4n j, W k x =
            (∑ x ∈ initBag h4n j₀, W k x) + (∑ j ∈ J1, ∑ x ∈ initBag h4n j, W k x) :=
          (add_sum_erase J (fun j => ∑ x ∈ initBag h4n j, W k x) hj₀).symm
        have hmul : 4 * A1.card * D + 4 * D = 4 * A.card * D := by
          rw [hA1_card]
          have : A.card = (A.card - 1) + 1 := by omega
          nth_rw 2 [this]
          ring
        rw [hpsplit, hjsplit] at hsk
        omega
    · have hemp : A = ∅ := not_nonempty_iff_eq_empty.mp hA
      exact ⟨X, fun i i' hne => hdd i (by simp [hemp]) i' (by simp [hemp]) hne,
        fun i => hval i (by simp [hemp])⟩

end OMA.P_g_mms_universal_constant_R1_H2_R1_H3_R1_H1

theorem OMA.solution : OMA.R_g_mms_universal_constant_R1_H2_R1_H3_R1.H1 := by
  intro n hn
  let G := Fin n → Fin n
  let m : ℕ := n ^ n
  have hm_card : Fintype.card G = m := by simp [G, m]
  have hm_pos : 0 < m := pow_pos (by omega) n
  have h4n : 4 * n ≤ m := OMA.P_g_mms_universal_constant_R1_H2_R1_H3_R1_H1.four_mul_le_pow_self hn
  let D : ℕ := 100 * m
  let T : ℕ := 315 * m
  refine ⟨D, by dsimp [D]; omega, ?_⟩
  intro W hbounds hlt
  classical
  -- Sort each agent's valuations in descending order
  have hsort : ∀ i : Fin n, ∃ π : Fin m ≃ G, Antitone (fun r : Fin m => W i (π r)) :=
    fun i => OMA.P_g_mms_universal_constant_R1_H2_R1_H3_R1_H1.exists_antitone_equiv hm_card (W i)
  choose π hanti using hsort
  let W_ord : Fin n → Fin m → ℕ := fun i r => W i (π i r)
  have hord_lt : ∀ i r, W_ord i r < D := fun i r => hlt i (π i r)
  have hsum_all : ∀ i : Fin n, 4 * n * D ≤ (∑ r : Fin m, W_ord i r) + m := by
    intro i
    have hcomp : ∑ r : Fin m, W_ord i r = ∑ p : G, W i p :=
      Equiv.sum_comp (π i) (W i)
    rw [hcomp]
    have h1 : ∑ k : Fin n, 4 * D ≤
        ∑ k : Fin n, ((∑ p ∈ univ.filter (fun p : G => p i = k), W i p) +
          (univ.filter (fun p : G => p i = k)).card) :=
      sum_le_sum fun k _ => (hbounds i k).2
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h1
    have hfw : ∑ k : Fin n, ∑ p ∈ univ.filter (fun p : G => p i = k), W i p = ∑ p : G, W i p :=
      sum_fiberwise univ (fun p : G => p i) (W i)
    have hfc : ∑ k : Fin n, (univ.filter (fun p : G => p i = k)).card = m := by
      have : ∀ k : Fin n, (univ.filter (fun p : G => p i = k)).card =
          ∑ p ∈ univ.filter (fun p : G => p i = k), (1 : ℕ) := by
        intro k; simp
      simp_rw [this]
      rw [sum_fiberwise univ (fun p : G => p i) (fun _ => (1 : ℕ))]
      simp [hm_card]
    rw [hfw, hfc] at h1
    linarith
  -- Phase A: greedily assign initial 4-item bags reaching threshold T
  let pool0 : Finset (Fin m) := univ.filter (fun x : Fin m => 4 * n ≤ x.val)
  obtain ⟨A, J, X, hAJ, hdd, hdj, hdp, hval, hlt_bag, hsumA⟩ :=
    OMA.P_g_mms_universal_constant_R1_H2_R1_H3_R1_H1.phase_a_run h4n W_ord hord_lt
      n univ univ (fun _ => ∅) (by simp) rfl
      (by intro i hi; simp at hi)
      (by intro i hi; simp at hi)
      (by intro i hi; simp at hi)
      (by intro i hi; simp at hi)
      (by
        intro k _
        have heq := OMA.P_g_mms_universal_constant_R1_H2_R1_H3_R1_H1.pool0_union_initBags_sum h4n (W_ord k)
        simpa [pool0, heq] using hsum_all k)
  -- Phase B: fill remaining bags from pool0
  obtain ⟨Y, hY_disj, hY_val⟩ :=
    OMA.P_g_mms_universal_constant_R1_H2_R1_H3_R1_H1.phase_b_run h4n W_ord hanti
      A.card A J pool0 X le_rfl hAJ Subset.rfl hdd hdj hdp hval hlt_bag hsumA
  -- Convert Y to a_ord : Fin m → Fin n
  let a_ord : Fin m → Fin n := fun r =>
    if h : ∃ i, r ∈ Y i then Classical.choose h else ⟨0, by omega⟩
  have hord_val : ∀ i : Fin n, T ≤ ∑ r ∈ univ.filter (fun r : Fin m => a_ord r = i), W_ord i r := by
    intro i
    have hsub : Y i ⊆ univ.filter (fun r : Fin m => a_ord r = i) := by
      intro r hr
      refine mem_filter.mpr ⟨mem_univ r, ?_⟩
      have hex : ∃ j, r ∈ Y j := ⟨i, hr⟩
      have hc : r ∈ Y (Classical.choose hex) := Classical.choose_spec hex
      have heq : Classical.choose hex = i := by
        by_contra hne
        exact disjoint_left.mp (hY_disj _ _ hne) hc hr
      simp [a_ord, hex, heq]
    exact (hY_val i).trans (sum_le_sum_of_subset hsub)
  -- Lift back to G via pick order
  obtain ⟨a, ha⟩ := OMA.P_g_mms_universal_constant_R1_H2_R1_H3_R1_H1.pick_order_lift
    (by omega) hm_card W π hanti a_ord
  refine ⟨a, fun i => ?_⟩
  have h1 := (hord_val i).trans (ha i)
  calc 28 * D = 2800 * m := by dsimp [D]; ring
    _ < 9 * (315 * m) := by omega
    _ ≤ 9 * ∑ p ∈ univ.filter (fun p => a p = i), W i p :=
        Nat.mul_le_mul_left 9 (h1.trans_eq (sum_congr (by ext p; simp) (fun _ _ => rfl)))
