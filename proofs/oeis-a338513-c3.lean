import OMAStatements.S_oeis_a338513_c3

/-!
Disproof of the Bauer et al. limiting-ratio conjectures for OEIS A338513

We prove `OMA.S_oeis_a338513_c3.main`: both limiting-ratio conjectures of
Bauer, Lesniak, Nevo, and Schmeichel (2020) fail for all three notions of
spurious graphical `n`-sequences (`a`, `aOneTough`, and `aHamiltonian`).

Proof overview:
1. Hierarchy: Every Hamiltonian graph on `n ≥ 1` vertices is 1-tough, and
   no spanning subgraph of a Chvátal extremal graph `C_{n,i}` (`1 ≤ i < n / 2`)
   is 1-tough. Hence `aHamiltonian n ≤ aOneTough n ≤ a n` for all `n`.
2. Chvátal's theorem: Every realization of a Chvátal-satisfying graphical
   `m`-sequence (`m ≥ 3`) is Hamiltonian.
3. Padding injection (`b m ≤ aHamiltonian (m + 10)` for `m ≥ 4`): Given any
   Chvátal-satisfying graphical `m`-sequence `s`, define the `(m + 10)`-sequence
   `(3, 3, 3, 3, s_1 + 6, ..., s_m + 6, m + 6, m + 6, m + 6, m + 6, m + 9, m + 9)`.
   It is graphical, fails Chvátal's condition at `i = 3`, and every realization
   forces a unique decomposition around a realization of `s` (hence is
   Hamiltonian by Chvátal's theorem).
4. Disproof of `lim f(n) / b(n) = 0`: From `1 ≤ b m ≤ 4^m` and
   `b m ≤ f (m + 10)`, `f n / b n → 0` would force `b (N + 10*k) ≥ 4^(11*k)`,
   contradicting `b (N + 10*k) ≤ 4^(N + 10*k)`.
5. Disproof of `lim f(n) / f(n - 1) = 3`: Using a 6-block family of length
   `60 * k` and unordered Erdős-Gallai sufficiency (adapted from
   `proofs/mo-426935.lean`), we prove `b (60 * k) ≥ (10 / (17 * (17*k+1)^6)) *
   (17^17 / (10^10 * 7^7))^(6*k)`, which exceeds `(3.1)^(60 * k)` for large `k`,
   contradicting `f n / f (n - 1) → 3`.
-/

namespace OMA.P_oeis_a338513_c3

open Classical Finset
open OMA.S_oeis_a338513_c3

/-! Section 1: Graph edge operations and unordered Erdős-Gallai sufficiency -/

private def addEdge {n : ℕ} (H : SimpleGraph (Fin n)) (u v : Fin n) (huv : u ≠ v) :
    SimpleGraph (Fin n) where
  Adj a b := H.Adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u)
  symm := ⟨by
    intro a b h
    rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (H.symm.symm _ _ h)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  loopless := ⟨by
    intro a h
    rcases h with h | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact H.loopless.irrefl a h
    · exact huv h
    · exact huv h.symm⟩

private def delEdge {n : ℕ} (H : SimpleGraph (Fin n)) (u v : Fin n) :
    SimpleGraph (Fin n) where
  Adj a b := H.Adj a b ∧ ¬ ((a = u ∧ b = v) ∨ (a = v ∧ b = u))
  symm := ⟨by
    intro a b ⟨h, hne⟩
    refine ⟨H.symm.symm _ _ h, ?_⟩
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hne (Or.inr ⟨rfl, rfl⟩)
    · exact hne (Or.inl ⟨rfl, rfl⟩)⟩
  loopless := ⟨by
    intro a ⟨h, _⟩
    exact H.loopless.irrefl a h⟩

private lemma le_addEdge {n : ℕ} (H : SimpleGraph (Fin n)) (u v : Fin n) (huv : u ≠ v) :
    H ≤ addEdge H u v huv := fun _ _ h => Or.inl h

private lemma neighborFinset_addEdge {n : ℕ} (H : SimpleGraph (Fin n)) {u v : Fin n}
    (huv : u ≠ v) (hn : ¬ H.Adj u v) (x : Fin n) :
    (addEdge H u v huv).neighborFinset x =
      if x = u then insert v (H.neighborFinset u)
      else if x = v then insert u (H.neighborFinset v)
      else H.neighborFinset x := by
  ext y
  split_ifs with hxu hxv
  · subst hxu
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert]
    change (H.Adj x y ∨ (x = x ∧ y = v) ∨ (x = v ∧ y = x)) ↔ y = v ∨ H.Adj x y
    constructor
    · rintro (h | ⟨_, rfl⟩ | ⟨h1, _⟩)
      · exact Or.inr h
      · exact Or.inl rfl
      · exact absurd h1 huv
    · rintro (rfl | h)
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inl h
  · subst hxv
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert]
    change (H.Adj x y ∨ (x = u ∧ y = x) ∨ (x = x ∧ y = u)) ↔ y = u ∨ H.Adj x y
    constructor
    · rintro (h | ⟨h1, _⟩ | ⟨_, rfl⟩)
      · exact Or.inr h
      · exact absurd h1.symm huv
      · exact Or.inl rfl
    · rintro (rfl | h)
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · exact Or.inl h
  · simp only [SimpleGraph.mem_neighborFinset]
    change (H.Adj x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u)) ↔ H.Adj x y
    constructor
    · rintro (h | ⟨h1, _⟩ | ⟨h1, _⟩)
      · exact h
      · exact absurd h1 hxu
      · exact absurd h1 hxv
    · exact Or.inl

private lemma degree_addEdge {n : ℕ} (H : SimpleGraph (Fin n)) {u v : Fin n}
    (huv : u ≠ v) (hn : ¬ H.Adj u v) (x : Fin n) :
    (addEdge H u v huv).degree x =
      H.degree x + (if x = u ∨ x = v then 1 else 0) := by
  simp only [SimpleGraph.degree, neighborFinset_addEdge H huv hn]
  by_cases hxu : x = u
  · subst hxu
    have hv : v ∉ H.neighborFinset x := by simpa using hn
    simp [Finset.card_insert_of_notMem hv]
  · by_cases hxv : x = v
    · subst hxv
      have hu : u ∉ H.neighborFinset x := by simpa [SimpleGraph.adj_comm] using hn
      simp [hxu, Finset.card_insert_of_notMem hu]
    · simp [hxu, hxv]

private lemma neighborFinset_delEdge {n : ℕ} (H : SimpleGraph (Fin n)) {u v : Fin n}
    (hadj : H.Adj u v) (x : Fin n) :
    (delEdge H u v).neighborFinset x =
      if x = u then (H.neighborFinset u).erase v
      else if x = v then (H.neighborFinset v).erase u
      else H.neighborFinset x := by
  have huv : u ≠ v := H.ne_of_adj hadj
  ext y
  split_ifs with hxu hxv
  · subst hxu
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase]
    change (H.Adj x y ∧ ¬ ((x = x ∧ y = v) ∨ (x = v ∧ y = x))) ↔ y ≠ v ∧ H.Adj x y
    constructor
    · rintro ⟨h, hne⟩
      exact ⟨fun hy => hne (Or.inl ⟨rfl, hy⟩), h⟩
    · rintro ⟨hy, h⟩
      refine ⟨h, ?_⟩
      rintro (⟨_, rfl⟩ | ⟨h1, _⟩)
      · exact hy rfl
      · exact huv h1
  · subst hxv
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase]
    change (H.Adj x y ∧ ¬ ((x = u ∧ y = x) ∨ (x = x ∧ y = u))) ↔ y ≠ u ∧ H.Adj x y
    constructor
    · rintro ⟨h, hne⟩
      exact ⟨fun hy => hne (Or.inr ⟨rfl, hy⟩), h⟩
    · rintro ⟨hy, h⟩
      refine ⟨h, ?_⟩
      rintro (⟨h1, _⟩ | ⟨_, rfl⟩)
      · exact huv h1.symm
      · exact hy rfl
  · simp only [SimpleGraph.mem_neighborFinset]
    change (H.Adj x y ∧ ¬ ((x = u ∧ y = v) ∨ (x = v ∧ y = u))) ↔ H.Adj x y
    constructor
    · exact And.left
    · intro h
      refine ⟨h, ?_⟩
      rintro (⟨h1, _⟩ | ⟨h1, _⟩)
      · exact hxu h1
      · exact hxv h1

private lemma degree_delEdge {n : ℕ} (H : SimpleGraph (Fin n)) {u v : Fin n}
    (hadj : H.Adj u v) (x : Fin n) :
    (delEdge H u v).degree x =
      H.degree x - (if x = u ∨ x = v then 1 else 0) := by
  simp only [SimpleGraph.degree, neighborFinset_delEdge H hadj]
  by_cases hxu : x = u
  · subst hxu
    have hv : v ∈ H.neighborFinset x := by simpa using hadj
    simp [Finset.card_erase_of_mem hv]
  · by_cases hxv : x = v
    · subst hxv
      have hu : u ∈ H.neighborFinset x := by simpa [SimpleGraph.adj_comm] using hadj
      simp [hxu, Finset.card_erase_of_mem hu]
    · simp [hxu, hxv]

private def Capacity {n : ℕ} (d : Fin n → ℕ) : Prop :=
  ∀ A : Finset (Fin n), ∑ i ∈ A, d i ≤
    A.card * (A.card - 1) + ∑ i ∈ Aᶜ, min A.card (d i)

private def cut {n : ℕ} (x y : Fin n) (d : Fin n → ℕ) (i : Fin n) : ℕ :=
  d i - if i = x ∨ i = y then 1 else 0

private lemma drop_two {n : ℕ} {x y : Fin n} (xy : x ≠ y) {d : Fin n → ℕ}
    (px : 0 < d x) (py : 0 < d y) :
    (∑ i, cut x y d i) + 2 = ∑ i, d i := by
  have exact_drop (i : Fin n) : d i = cut x y d i +
      (if i = x then 1 else 0) + (if i = y then 1 else 0) := by
    by_cases ex : i = x
    · subst i
      simp [cut, xy, Nat.sub_add_cancel px]
    by_cases ey : i = y
    · subst i
      simp [cut, xy.symm, Nat.sub_add_cancel py]
    simp [cut, ex, ey]
  conv_rhs => arg 2; ext i; rw [exact_drop i]
  simp [sum_add_distrib, add_assoc]

private lemma reduce_capacity {n : ℕ} {x y : Fin n} (xy : x ≠ y) {d : Fin n → ℕ}
    (even : Even (∑ i, d i)) (cap : Capacity d)
    (mx : ∀ i, d i ≤ d x) (py : 0 < d y) :
    Capacity (cut x y d) := by
  let f := cut x y d
  intro A
  let k := A.card
  change (∑ i ∈ A, f i) ≤ k * (k - 1) + ∑ i ∈ Aᶜ, min k (f i)
  have total : (∑ i ∈ A, f i) + (∑ i ∈ Aᶜ, f i) + 2 =
      (∑ i ∈ A, d i) + ∑ i ∈ Aᶜ, d i := by
    rw [sum_add_sum_compl, sum_add_sum_compl]
    exact drop_two xy (py.trans_le (mx y)) py
  have le (i : Fin n) : f i ≤ d i := Nat.sub_le _ _
  have tail := sum_le_sum (s := Aᶜ) fun i _ =>
    show (min k (d i)) + f i ≤ min k (f i) + d i by have := le i; omega
  rw [sum_add_distrib, sum_add_distrib] at tail
  have orig : (∑ i ∈ A, d i) ≤ k * (k - 1) + ∑ i ∈ Aᶜ, min k (d i) := cap A
  by_cases hit : x ∈ A ∨ y ∈ A
  · have dec : (∑ i ∈ A, f i) < ∑ i ∈ A, d i := by
      apply sum_lt_sum (fun i _ => le i)
      have px := py.trans_le (mx y)
      rcases hit with hx | hy
      · exact ⟨x, hx, by simp [f, cut]; omega⟩
      · exact ⟨y, hy, by simp [f, cut]; omega⟩
    omega
  push Not at hit
  obtain ⟨hx, hy⟩ := hit
  have sa : (∑ i ∈ A, f i) = ∑ i ∈ A, d i := by
    apply sum_congr rfl
    intro i hi
    simp [f, cut, show i ≠ x from fun h => hx (h ▸ hi), show i ≠ y from fun h => hy (h ▸ hi)]
  have maxsum : (∑ i ∈ A, d i) ≤ k * d x := by
    simpa [k] using sum_le_sum (s := A) (fun i _ => mx i)
  have xc : x ∈ Aᶜ := mem_compl.mpr hx
  have yc : y ∈ Aᶜ := mem_compl.mpr hy
  by_cases big : d x ≤ k
  · have tt : (∑ i ∈ Aᶜ, min k (f i)) = ∑ i ∈ Aᶜ, f i :=
      sum_congr rfl fun i _ => min_eq_right ((le i).trans ((mx i).trans big))
    rw [tt]
    have extra : d x + d y ≤ ∑ i ∈ Aᶜ, d i := by
      have h := sum_le_sum_of_subset (show ({x, y} : Finset _) ⊆ Aᶜ from by
        intro i hi
        simp only [mem_insert, mem_singleton] at hi
        rcases hi with rfl | rfl
        · exact xc
        · exact yc) (f := d)
      simpa [xy] using h
    have E : Even ((∑ i ∈ A, d i) + ∑ i ∈ Aᶜ, d i) := by rwa [sum_add_sum_compl]
    have Ep : Even (k * (k - 1)) := by
      rcases Nat.even_or_odd k with h | h
      · exact h.mul_right _
      · obtain ⟨j, hj⟩ := h
        exact (show Even (k - 1) from ⟨j, by omega⟩).mul_left _
    obtain ⟨w, hw⟩ := E
    obtain ⟨v, hv⟩ := Ep
    have small : (∑ i ∈ A, d i) ≤ k * (k - 1) + d x := by
      have h := Nat.mul_le_mul_left (k - 1) big
      have p : k = k - 1 + 1 := by have := mx y; omega
      nlinarith only [maxsum, h, congrArg (fun z => z * d x) p]
    omega
  have tx : min k (f x) = k := by simp [f, cut]; omega
  let T := Aᶜ.erase x
  have yt : y ∈ T := mem_erase.mpr ⟨xy.symm, yc⟩
  have part (g : Fin n → ℕ) : (∑ i ∈ Aᶜ, g i) = (∑ i ∈ T, g i) + g x :=
    (sum_erase_add _ _ xc).symm
  rw [part, tx]
  rw [part, min_eq_left (by omega : k ≤ d x)] at orig
  by_cases hi : k < d y
  · have eq : (∑ i ∈ T, min k (f i)) = ∑ i ∈ T, min k (d i) := by
      refine sum_congr rfl fun i _ => ?_
      by_cases hx' : i = x
      · subst i; omega
      by_cases hy' : i = y
      · subst i; simp [f, cut]; omega
      simp [f, cut, hx', hy']
    omega
  have better := cap (insert x A)
  rw [sum_insert hx, card_insert_of_notMem hx, show (insert x A)ᶜ = T by ext i; simp [T]] at better
  change d x + (∑ i ∈ A, d i) ≤ (k + 1) * (k + 1 - 1) + ∑ i ∈ T, min (k + 1) (d i) at better
  rw [Nat.add_sub_cancel] at better
  have scaled : k * (∑ i ∈ T, min (k + 1) (d i)) < (k + 1) * ∑ i ∈ T, min k (d i) := by
    rw [mul_sum, mul_sum]
    apply sum_lt_sum
    · intro i _
      by_cases low : d i ≤ k
      · rw [min_eq_right (by omega : d i ≤ k + 1), min_eq_right low]
        exact Nat.mul_le_mul_right _ (by omega)
      · rw [min_eq_left (by omega : k + 1 ≤ d i), min_eq_left (by omega : k ≤ d i), mul_comm]
    · refine ⟨y, yt, ?_⟩
      rw [min_eq_right (by omega : d y ≤ k + 1), min_eq_right (by omega : d y ≤ k)]
      exact Nat.mul_lt_mul_of_pos_right (by omega) py
  have strict : (∑ i ∈ A, d i) < k * (k - 1) + ((∑ i ∈ T, min k (d i)) + k) := by
    by_contra! h
    have kk : k * (k - 1) + k = k * k := by rw [← Nat.mul_succ]; congr 1; omega
    have h' : k * k + (∑ i ∈ T, min k (d i)) ≤ ∑ i ∈ A, d i := by omega
    nlinarith only [maxsum, scaled, Nat.mul_le_mul_left k better, Nat.mul_le_mul_left (k + 1) h']
  have bound : (∑ i ∈ T, min k (d i)) ≤ (∑ i ∈ T, min k (f i)) + 1 := by
    have h := sum_le_sum (s := T) (f := fun i => min k (d i))
      (g := fun i => min k (f i) + if i = y then 1 else 0) (by
        intro i hi'
        have ne := (mem_erase.mp hi').1
        by_cases eq : i = y
        · subst i; simp [f, cut]; omega
        simp [f, cut, eq, ne])
    simpa [sum_add_distrib, yt] using h
  omega

private lemma support_bound {n : ℕ} (d : Fin n → ℕ) (cap : Capacity d) (x : Fin n) :
    d x ≤ (({x}ᶜ : Finset (Fin n)).filter (fun i => 0 < d i)).card := by
  have h := cap {x}
  have he (i : Fin n) : min 1 (d i) = if 0 < d i then 1 else 0 := by split <;> omega
  rw [card_filter]
  simpa only [sum_singleton, card_singleton, Nat.sub_self, mul_zero, zero_add, he] using h

private lemma restore {n : ℕ} {x y : Fin n} (xy : x ≠ y) {d : Fin n → ℕ}
    (cap : Capacity d) (p : 0 < d x) (py : 0 < d y)
    (mn : ∀ i, 0 < d i → d y ≤ d i)
    (H : SimpleGraph (Fin n)) (hh : ∀ i, H.degree i = cut x y d i) :
    ∃ J : SimpleGraph (Fin n), ∀ i, J.degree i = d i := by
  by_cases e : H.Adj x y
  case neg =>
    refine ⟨addEdge H x y xy, fun i => ?_⟩
    rw [degree_addEdge H xy e, hh]
    unfold cut
    split
    · rename_i h
      rcases h with rfl | rfl <;> omega
    · simp
  obtain ⟨z, zx, pz, nxz⟩ : ∃ z, z ≠ x ∧ 0 < d z ∧ ¬ H.Adj x z := by
    by_contra! no
    have hle : ({x}ᶜ : Finset (Fin n)).filter (fun i => 0 < d i) ⊆ H.neighborFinset x := by
      intro i hi
      simp only [mem_filter, mem_compl, mem_singleton] at hi
      exact (H.mem_neighborFinset _ _).mpr (no i hi.1 hi.2)
    have := (support_bound d cap x).trans (card_le_card hle)
    rw [SimpleGraph.card_neighborFinset_eq_degree, hh] at this
    simp [cut] at this
    omega
  have zy : z ≠ y := fun he => nxz (he ▸ e)
  have hx : x ∈ H.neighborFinset y := (H.mem_neighborFinset _ _).mpr e.symm
  obtain ⟨w, zw, wy, nyw⟩ : ∃ w, H.Adj z w ∧ w ≠ y ∧ ¬ H.Adj y w := by
    by_contra! no
    have sub : H.neighborFinset z ⊆ insert y ((H.neighborFinset y).erase x) := by
      intro i hi
      have hzi := (H.mem_neighborFinset _ _).mp hi
      by_cases hi' : i = y
      · exact mem_insert.mpr (Or.inl hi')
      exact mem_insert.mpr (Or.inr (mem_erase.mpr
        ⟨fun he => nxz (he ▸ hzi.symm), (H.mem_neighborFinset _ _).mpr (no i hzi hi')⟩))
    have hle := (card_le_card sub).trans (card_insert_le _ _)
    rw [card_erase_add_one hx, SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.card_neighborFinset_eq_degree, hh, hh] at hle
    simp only [cut, zx, zy, false_or, or_true, if_false, if_true, Nat.sub_zero] at hle
    have := mn z pz
    omega
  have wx : w ≠ x := fun he => nxz (he ▸ zw.symm)
  let D := delEdge H z w
  have dx : ¬ D.Adj x z := fun h => nxz h.1
  let P := addEdge D x z zx.symm
  have dy : ¬ P.Adj y w := by
    rintro (h | ⟨h, _⟩ | ⟨h, _⟩)
    · exact nyw h.1
    · exact xy h.symm
    · exact zy h.symm
  have pw : 0 < d w := by
    have h : 0 < (H.neighborFinset w).card :=
      card_pos.mpr ⟨z, (H.mem_neighborFinset _ _).mpr zw.symm⟩
    rw [SimpleGraph.card_neighborFinset_eq_degree, hh] at h
    simpa [cut, wx, wy] using h
  refine ⟨addEdge P y w wy.symm, fun i => ?_⟩
  rw [degree_addEdge P wy.symm dy, degree_addEdge D zx.symm dx, degree_delEdge H zw, hh]
  unfold cut
  by_cases ix : i = x
  · subst i; simp [xy, zx.symm, wx.symm, Nat.sub_add_cancel p]
  by_cases iy : i = y
  · subst i; simp [xy.symm, zy.symm, wy.symm, Nat.sub_add_cancel py]
  by_cases iz : i = z
  · subst i; simp [zx, zy, zw.ne, Nat.sub_add_cancel pz]
  by_cases iw : i = w
  · subst i; simp [wx, wy, zw.ne.symm, Nat.sub_add_cancel pw]
  simp [ix, iy, iz, iw]

private theorem erdos_gallai {n : ℕ} (d : Fin n → ℕ) (even : Even (∑ i, d i)) (cap : Capacity d) :
    ∃ H : SimpleGraph (Fin n), ∀ i, H.degree i = d i := by
  generalize hsize : (∑ i, d i) = t
  induction t using Nat.strong_induction_on generalizing d with
  | h t ih =>
    by_cases zero : ∀ i, d i = 0
    · exact ⟨⊥, fun i => by simp [zero i]⟩
    push Not at zero
    obtain ⟨a, ha⟩ := zero
    obtain ⟨x, _, mx⟩ := exists_max_image univ d ⟨a, mem_univ _⟩
    have maxd (i : Fin n) : d i ≤ d x := mx i (mem_univ i)
    have px : 0 < d x := (Nat.pos_of_ne_zero ha).trans_le (maxd a)
    obtain ⟨y, hy, my⟩ := exists_min_image _ d (card_pos.mp (px.trans_le (support_bound d cap x)))
    simp only [mem_filter, mem_compl, mem_singleton] at hy
    have xy : x ≠ y := Ne.symm hy.1
    have py := hy.2
    have miny (i : Fin n) (hi : 0 < d i) : d y ≤ d i := by
      by_cases he : i = x
      · exact he.symm ▸ maxd y
      exact my i (by simp [he, hi])
    have total := drop_two xy px py
    have small : (∑ i, cut x y d i) < t := by omega
    have even' : Even (∑ i, cut x y d i) := by
      obtain ⟨s, hs⟩ := even
      exact ⟨s - 1, by omega⟩
    obtain ⟨H, hH⟩ := ih _ small _ even' (reduce_capacity xy even cap maxd py) rfl
    exact restore xy cap px py miny H hH

/-! Section 2: Hamiltonian cycles from cyclic bijections, and the hierarchy -/

private lemma isHamiltonian_of_iso {α β : Type*} {dα : DecidableEq α} {dβ : DecidableEq β}
    [Fintype α] [Fintype β] {G : SimpleGraph α} {H : SimpleGraph β}
    (e : G ≃g H) (hG : @SimpleGraph.IsHamiltonian α dα _ G) :
    @SimpleGraph.IsHamiltonian β dβ _ H := by
  intro hβ
  have hα : Fintype.card α ≠ 1 := by rwa [Fintype.card_congr e.toEquiv]
  obtain ⟨a, p, hp⟩ := hG hα
  have hpm : @SimpleGraph.Walk.IsHamiltonianCycle _ dβ _ _ (p.map e.toHom) := by
    have h1 := hp.map (f := e.toHom) e.bijective
    convert h1
  exact ⟨e a, p.map e.toHom, hpm⟩

private def permGraph {n : ℕ} (G : SimpleGraph (Fin n)) (σ : Equiv.Perm (Fin n)) :
    SimpleGraph (Fin n) :=
  G.comap σ

private def permIso {n : ℕ} (G : SimpleGraph (Fin n)) (σ : Equiv.Perm (Fin n)) :
    permGraph G σ ≃g G where
  toEquiv := σ
  map_rel_iff' := Iff.rfl

private lemma permGraph_degree {n : ℕ} (G : SimpleGraph (Fin n)) (σ : Equiv.Perm (Fin n))
    (i : Fin n) : (permGraph G σ).degree i = G.degree (σ i) :=
  ((permIso G σ).degree_eq i).symm

private def walkFrom {n : ℕ} {G : SimpleGraph (Fin n)} (f : Fin n → Fin n)
    (hadj : ∀ j : ℕ, (hj : j + 1 < n) → G.Adj (f ⟨j, by omega⟩) (f ⟨j + 1, hj⟩)) :
    ∀ (r : ℕ) (hr : r < n), G.Walk (f ⟨n - 1 - r, by omega⟩) (f ⟨n - 1, by omega⟩)
  | 0, _ => SimpleGraph.Walk.nil
  | r + 1, hr =>
    SimpleGraph.Walk.cons
      (by
        have h := hadj (n - 1 - (r + 1)) (by omega)
        have h1 : (⟨n - 1 - (r + 1) + 1, by omega⟩ : Fin n) = ⟨n - 1 - r, by omega⟩ := by
          ext; dsimp; omega
        rwa [h1] at h)
      (walkFrom f hadj r (by omega))

private lemma walkFrom_length {n : ℕ} {G : SimpleGraph (Fin n)} (f : Fin n → Fin n)
    (hadj : ∀ j : ℕ, (hj : j + 1 < n) → G.Adj (f ⟨j, by omega⟩) (f ⟨j + 1, hj⟩))
    (r : ℕ) (hr : r < n) : (walkFrom f hadj r hr).length = r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp [walkFrom, ih (by omega)]

private lemma mem_walkFrom_support {n : ℕ} {G : SimpleGraph (Fin n)} (f : Fin n → Fin n)
    (hadj : ∀ j : ℕ, (hj : j + 1 < n) → G.Adj (f ⟨j, by omega⟩) (f ⟨j + 1, hj⟩))
    (r : ℕ) (hr : r < n) (x : Fin n) :
    x ∈ (walkFrom f hadj r hr).support ↔
      ∃ k : Fin n, n - 1 - r ≤ k.val ∧ x = f k := by
  induction r with
  | zero =>
    simp only [walkFrom, SimpleGraph.Walk.support_nil, List.mem_singleton]
    constructor
    · intro hx
      exact ⟨⟨n - 1, by omega⟩, by dsimp; omega, hx⟩
    · rintro ⟨k, hk, rfl⟩
      have hkl := k.isLt
      congr 1; ext; dsimp; omega
  | succ r ih =>
    simp only [walkFrom, SimpleGraph.Walk.support_cons, List.mem_cons, ih (by omega)]
    constructor
    · rintro (rfl | ⟨k, hk, rfl⟩)
      · exact ⟨⟨n - 1 - (r + 1), by omega⟩, by dsimp; omega, rfl⟩
      · exact ⟨k, by omega, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      by_cases hkeq : k.val = n - 1 - (r + 1)
      · left; congr 1; ext; exact hkeq
      · right; exact ⟨k, by omega, rfl⟩

private lemma walkFrom_isPath {n : ℕ} {G : SimpleGraph (Fin n)} (f : Fin n → Fin n)
    (hinj : Function.Injective f)
    (hadj : ∀ j : ℕ, (hj : j + 1 < n) → G.Adj (f ⟨j, by omega⟩) (f ⟨j + 1, hj⟩))
    (r : ℕ) (hr : r < n) : (walkFrom f hadj r hr).IsPath := by
  induction r with
  | zero => exact SimpleGraph.Walk.IsPath.nil
  | succ r ih =>
    refine SimpleGraph.Walk.IsPath.cons (ih (by omega)) ?_
    rw [mem_walkFrom_support]
    rintro ⟨k, hk, hfeq⟩
    have hv := congrArg Fin.val (hinj hfeq)
    dsimp at hv
    omega

private lemma isHamiltonian_of_cycle_equiv {n : ℕ} (hn : 3 ≤ n) {G : SimpleGraph (Fin n)}
    (f : Fin n ≃ Fin n)
    (hadj : ∀ j : ℕ, (hj : j + 1 < n) → G.Adj (f ⟨j, by omega⟩) (f ⟨j + 1, hj⟩))
    (hclose : G.Adj (f ⟨n - 1, by omega⟩) (f ⟨0, by omega⟩)) :
    G.IsHamiltonian := by
  intro _
  let p := walkFrom f hadj (n - 2) (by omega)
  have h1eq : (⟨n - 1 - (n - 2), by omega⟩ : Fin n) = ⟨1, by omega⟩ := by ext; dsimp; omega
  have h01 : G.Adj (f ⟨0, by omega⟩) (f ⟨n - 1 - (n - 2), by omega⟩) := by
    rw [h1eq]; exact hadj 0 (by omega)
  let q : G.Walk (f ⟨0, by omega⟩) (f ⟨n - 1, by omega⟩) := SimpleGraph.Walk.cons h01 p
  let cyc : G.Walk (f ⟨n - 1, by omega⟩) (f ⟨n - 1, by omega⟩) := SimpleGraph.Walk.cons hclose q
  refine ⟨f ⟨n - 1, by omega⟩, cyc, ?_⟩
  rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq]
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.Walk.cons_isCycle_iff]
    refine ⟨?_, ?_⟩
    · refine SimpleGraph.Walk.IsPath.cons (walkFrom_isPath f f.injective hadj (n - 2) (by omega)) ?_
      rw [mem_walkFrom_support]
      rintro ⟨k, hk, hfeq⟩
      have hv := congrArg Fin.val (f.injective hfeq)
      dsimp at hv; omega
    · intro hmem
      simp only [q, SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem
      rcases hmem with heq | htail
      · rw [h1eq, Sym2.eq_iff] at heq
        rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · have hv := congrArg Fin.val (f.injective h1); simp at hv; omega
        · have hv := congrArg Fin.val (f.injective h1); simp at hv; omega
      · have h0in : f ⟨0, by omega⟩ ∈ p.support :=
          SimpleGraph.Walk.snd_mem_support_of_mem_edges p htail
        rw [mem_walkFrom_support] at h0in
        rcases h0in with ⟨k, hk, hfeq⟩
        have hv := congrArg Fin.val (f.injective hfeq)
        dsimp at hv; omega
  · simp [cyc, q, p, walkFrom_length, Fintype.card_fin]
    omega

private lemma exists_cycle_equiv_of_isHamiltonian {n : ℕ} (hn : 2 ≤ n)
    {G : SimpleGraph (Fin n)} (hH : G.IsHamiltonian) (v : Fin n) :
    ∃ f : Fin n ≃ Fin n, f ⟨0, by omega⟩ = v ∧
      (∀ j : ℕ, (hj : j + 1 < n) → G.Adj (f ⟨j, by omega⟩) (f ⟨j + 1, hj⟩)) ∧
      G.Adj (f ⟨n - 1, by omega⟩) (f ⟨0, by omega⟩) := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨p, hp⟩ := hH.exists_isHamiltonianCycle v
  have hplen : p.length = n := by simpa [Fintype.card_fin] using hp.length_eq
  let g : Fin n → Fin n := fun j => p.getVert j.val
  have hg_inj : Function.Injective g := by
    intro a b hab
    dsimp [g] at hab
    have hp_nil : ¬ p.Nil := hp.toIsCycle.not_nil
    have hp_nodup : p.support.tail.Nodup := hp.toIsCycle.support_nodup
    cases p with
    | nil => exact absurd SimpleGraph.Walk.Nil.nil hp_nil
    | @cons _ w _ hadj q =>
      have hq_nodup : q.support.Nodup := by simpa [SimpleGraph.Walk.support_cons] using hp_nodup
      have hqlen : q.length = n - 1 := by
        simp only [SimpleGraph.Walk.length_cons] at hplen; omega
      have hqsupp_len : q.support.length = n := by
        rw [SimpleGraph.Walk.length_support, hqlen]; omega
      let idx : Fin n → ℕ := fun x => if x.val = 0 then n - 1 else x.val - 1
      have hidx_lt : ∀ x : Fin n, idx x < q.support.length := fun x => by
        rw [hqsupp_len]; dsimp [idx]; have := x.isLt; split_ifs <;> omega
      have hget : ∀ x : Fin n, (SimpleGraph.Walk.cons hadj q).getVert x.val =
          q.support[idx x]'(hidx_lt x) := by
        intro x
        have hxL := x.isLt
        by_cases hx0 : x.val = 0
        · simp only [idx, hx0, ↓reduceIte, SimpleGraph.Walk.getVert_zero]
          have hqlast : q.getVert (n - 1) = v := by
            rw [← hqlen, SimpleGraph.Walk.getVert_length]
          exact hqlast.symm.trans (SimpleGraph.Walk.getVert_eq_support_getElem q (by omega))
        · simp only [idx, hx0, ↓reduceIte]
          rw [SimpleGraph.Walk.getVert_cons _ _ hx0, SimpleGraph.Walk.getVert_eq_support_getElem q (by omega)]
      rw [hget a, hget b] at hab
      have hidx_eq : idx a = idx b :=
        (List.Nodup.getElem_inj_iff hq_nodup).mp hab
      have haL := a.isLt; have hbL := b.isLt
      dsimp only [idx] at hidx_eq
      ext
      by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0 <;>
        simp only [ha0, hb0, ↓reduceIte] at hidx_eq <;> omega
  have hg_bij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, rfl⟩
  refine ⟨Equiv.ofBijective g hg_bij, ?_, ?_, ?_⟩
  · change p.getVert 0 = v
    exact SimpleGraph.Walk.getVert_zero p
  · intro j hj
    change G.Adj (p.getVert j) (p.getVert (j + 1))
    exact p.adj_getVert_succ (by omega)
  · change G.Adj (p.getVert (n - 1)) (p.getVert 0)
    have hlast : p.getVert n = v := by
      have h := SimpleGraph.Walk.getVert_length p
      rwa [hplen] at h
    have hzero : p.getVert 0 = v := SimpleGraph.Walk.getVert_zero p
    have hadj_last := p.adj_getVert_succ (i := n - 1) (by omega)
    have hstep_eq : p.getVert (n - 1 + 1) = p.getVert 0 := by
      rw [show n - 1 + 1 = n by omega, hlast, hzero]
    rwa [hstep_eq] at hadj_last

private lemma isOneTough_of_isHamiltonian {n : ℕ} {G : SimpleGraph (Fin n)}
    (hH : G.IsHamiltonian) : IsOneTough G := by
  refine ⟨hH.connected, fun S hS => ?_⟩
  by_cases hn : n ≤ 1
  · have hEmpty : IsEmpty {v : Fin n | v ∉ S} := by
      refine ⟨fun ⟨v, hv⟩ => ?_⟩
      obtain ⟨s, hs⟩ := hS
      have hvs : v = s := by ext; have := v.isLt; have := s.isLt; omega
      exact hv (hvs ▸ hs)
    have hEmptyC : IsEmpty (G.induce {v : Fin n | v ∉ S}).ConnectedComponent :=
      ⟨fun c => c.nonempty_supp.elim fun x _ => hEmpty.false x⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]
    exact Nat.zero_le _
  have hn2 : 2 ≤ n := by omega
  obtain ⟨s₀, hs₀⟩ := hS
  obtain ⟨f, hf0, hadj, _⟩ := exists_cycle_equiv_of_isHamiltonian hn2 hH s₀
  let H := G.induce {v : Fin n | v ∉ S}
  have hpred : ∀ c : H.ConnectedComponent,
      ∃ k : ℕ, ∃ hk : k < n, ∃ hmem : f ⟨k, hk⟩ ∉ S,
        H.connectedComponentMk ⟨f ⟨k, hk⟩, hmem⟩ = c := by
    intro c
    obtain ⟨⟨x, hx⟩, hxc⟩ := c.exists_rep
    have hmem : f ⟨(f.symm x).val, (f.symm x).isLt⟩ ∉ S := by
      simpa using hx
    refine ⟨(f.symm x).val, (f.symm x).isLt, hmem, ?_⟩
    rw [← hxc]
    congr 1
    ext
    simp
  let minIdx (c : H.ConnectedComponent) : ℕ := Nat.find (hpred c)
  have hmin_spec (c : H.ConnectedComponent) :
      ∃ hk : minIdx c < n, ∃ hmem : f ⟨minIdx c, hk⟩ ∉ S,
        H.connectedComponentMk ⟨f ⟨minIdx c, hk⟩, hmem⟩ = c :=
    Nat.find_spec (hpred c)
  have hmin_pos (c : H.ConnectedComponent) : 1 ≤ minIdx c := by
    obtain ⟨hk, hmem, _⟩ := hmin_spec c
    by_contra h0
    have hz : minIdx c = 0 := by omega
    have : f ⟨minIdx c, hk⟩ = s₀ := by
      have h1 : (⟨minIdx c, hk⟩ : Fin n) = ⟨0, by omega⟩ := by ext; exact hz
      rw [h1, hf0]
    exact hmem (this ▸ hs₀)
  have hprev_mem (c : H.ConnectedComponent) :
      f ⟨minIdx c - 1, by obtain ⟨hk, _, _⟩ := hmin_spec c; omega⟩ ∈ S := by
    obtain ⟨hk, hmem, hmk⟩ := hmin_spec c
    have hpos := hmin_pos c
    by_contra hnot
    have hadj' : G.Adj (f ⟨minIdx c - 1, by omega⟩) (f ⟨minIdx c, hk⟩) := by
      have h := hadj (minIdx c - 1) (by omega)
      have h1 : (⟨minIdx c - 1 + 1, by omega⟩ : Fin n) = ⟨minIdx c, hk⟩ := by
        ext; dsimp; omega
      rwa [h1] at h
    have hHadj : H.Adj ⟨f ⟨minIdx c - 1, by omega⟩, hnot⟩ ⟨f ⟨minIdx c, hk⟩, hmem⟩ := hadj'
    have hmk' : H.connectedComponentMk ⟨f ⟨minIdx c - 1, by omega⟩, hnot⟩ = c :=
      (SimpleGraph.ConnectedComponent.eq.mpr hHadj.reachable).trans hmk
    have hle : minIdx c ≤ minIdx c - 1 :=
      Nat.find_min' (hpred c) ⟨by omega, hnot, hmk'⟩
    omega
  let φ : H.ConnectedComponent → S := fun c =>
    ⟨f ⟨minIdx c - 1, by obtain ⟨hk, _, _⟩ := hmin_spec c; omega⟩, hprev_mem c⟩
  have hφ_inj : Function.Injective φ := by
    intro c₁ c₂ heq
    have hf_eq : f ⟨minIdx c₁ - 1, by obtain ⟨hk, _, _⟩ := hmin_spec c₁; omega⟩ =
        f ⟨minIdx c₂ - 1, by obtain ⟨hk, _, _⟩ := hmin_spec c₂; omega⟩ :=
      congrArg Subtype.val heq
    have hv := congrArg Fin.val (f.injective hf_eq)
    dsimp at hv
    have hp1 := hmin_pos c₁
    have hp2 := hmin_pos c₂
    have hm_eq : minIdx c₁ = minIdx c₂ := by omega
    obtain ⟨hk1, hmem1, hmk1⟩ := hmin_spec c₁
    obtain ⟨hk2, hmem2, hmk2⟩ := hmin_spec c₂
    rw [← hmk1, ← hmk2]
    apply congrArg H.connectedComponentMk
    apply Subtype.ext
    exact congrArg f (Fin.ext hm_eq)
  calc
    Nat.card H.ConnectedComponent ≤ Nat.card S := Nat.card_le_card_of_injective φ hφ_inj
    _ = S.card := by simp

private lemma not_le_chvatalGraph_of_isOneTough {n i : ℕ} (hi1 : 1 ≤ i) (hi2 : 2 * i < n)
    {G : SimpleGraph (Fin n)} (hT : IsOneTough G) (hle : G ≤ chvatalGraph n i) : False := by
  let S : Finset (Fin n) := Finset.univ.filter (fun v : Fin n => n - i ≤ v.val)
  have hScard : S.card = i := by
    have hbij : S.card = (Finset.univ : Finset (Fin i)).card := by
      refine Finset.card_bij (fun (v : Fin n) hv => ⟨v.val - (n - i), by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        have := v.isLt; omega⟩) ?_ ?_ ?_
      · intro v _; exact Finset.mem_univ _
      · intro v₁ hv₁ v₂ hv₂ h
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
        have hv := Fin.mk.inj h
        ext; omega
      · intro k _
        have hk := k.isLt
        refine ⟨⟨n - i + k.val, by omega⟩, ?_, ?_⟩
        · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · ext; dsimp; omega
    simpa [Fintype.card_fin] using hbij
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hbound := hT.2 S hSne
  rw [hScard] at hbound
  let H := G.induce {v : Fin n | v ∉ S}
  let ψ : Fin (i + 1) → H.ConnectedComponent := fun k =>
    H.connectedComponentMk ⟨⟨k.val, by have := k.isLt; omega⟩, by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le]; dsimp; have := k.isLt; omega⟩
  have hψ_inj : Function.Injective ψ := by
    intro k₁ k₂ heq
    have hk1 := k₁.isLt
    have hk2 := k₂.isLt
    have hreach : H.Reachable
        ⟨⟨k₁.val, by omega⟩, by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le]; dsimp; omega⟩
        ⟨⟨k₂.val, by omega⟩, by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le]; dsimp; omega⟩ :=
      SimpleGraph.ConnectedComponent.eq.mp heq
    have hiso : ∀ x y : {v : Fin n | v ∉ S}, x.1.val < i → H.Reachable x y → x = y := by
      intro x y hx hr
      obtain ⟨w⟩ := hr
      cases w with
      | nil => rfl
      | @cons _ z _ hadj _ =>
        have hchv : (chvatalGraph n i).Adj x.1 z.1 := hle hadj
        have hz : z.1.val < n - i := by
          have hz' := z.2
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hz'
          exact hz'
        exact absurd ⟨hx, hz⟩ hchv.2.1
    by_cases h1 : k₁.val < i
    · have hxy := hiso _ _ h1 hreach
      ext
      exact congrArg (fun p : {v : Fin n | v ∉ S} => p.1.val) hxy
    · by_cases h2 : k₂.val < i
      · have hxy := hiso _ _ h2 hreach.symm
        ext
        exact (congrArg (fun p : {v : Fin n | v ∉ S} => p.1.val) hxy).symm
      · ext; omega
  have hcard_ge : i + 1 ≤ Nat.card H.ConnectedComponent := by
    have := Nat.card_le_card_of_injective ψ hψ_inj
    simpa [Nat.card_fin] using this
  dsimp only [H] at hcard_ge
  omega

private lemma finite_isGraphical (n : ℕ) :
    ({ d : Fin n → ℕ | IsGraphical d }).Finite := by
  have hsub : { d : Fin n → ℕ | IsGraphical d } ⊆
      Set.pi Set.univ (fun _ : Fin n => Set.Iio n) := by
    intro d ⟨_, G, σ, hσ⟩ i _
    rw [Set.mem_Iio, ← hσ i]
    exact (G.degree_lt_card_verts (σ i)).trans_eq (Fintype.card_fin n)
  exact (Set.Finite.pi fun _ => Set.finite_lt_nat n).subset hsub

private lemma aHamiltonian_le_aOneTough (n : ℕ) : aHamiltonian n ≤ aOneTough n := by
  refine Set.ncard_le_ncard ?_ ((finite_isGraphical n).subset fun _ h => h.1)
  intro d ⟨hG, hNC, hHam⟩
  exact ⟨hG, hNC, fun G hR => isOneTough_of_isHamiltonian (hHam G hR)⟩

private lemma aOneTough_le_a (n : ℕ) : aOneTough n ≤ a n := by
  refine Set.ncard_le_ncard ?_ ((finite_isGraphical n).subset fun _ h => h.1)
  intro d ⟨hG, hNC, hT⟩
  exact ⟨hG, hNC, fun i hi1 hi2 G hR hle => not_le_chvatalGraph_of_isOneTough hi1 hi2 (hT G hR) hle⟩

/-! Section 3: Chvátal's theorem -/

private lemma completeGraph_isHamiltonian {n : ℕ} (hn : 3 ≤ n) :
    (⊤ : SimpleGraph (Fin n)).IsHamiltonian := by
  refine isHamiltonian_of_cycle_equiv hn (Equiv.refl (Fin n)) ?_ ?_
  · intro j hj
    change (⟨j, by omega⟩ : Fin n) ≠ ⟨j + 1, hj⟩
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  · change (⟨n - 1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩
    intro h; have := congrArg Fin.val h; dsimp at this; omega

private lemma exists_hamiltonianPath_of_addEdge {n : ℕ} (hn : 3 ≤ n)
    {H : SimpleGraph (Fin n)} {u v : Fin n} (huv : u ≠ v)
    (hnotH : ¬ H.IsHamiltonian) (hH' : (addEdge H u v huv).IsHamiltonian) :
    ∃ f : Fin n ≃ Fin n, f ⟨0, by omega⟩ = u ∧ f ⟨n - 1, by omega⟩ = v ∧
      ∀ j : ℕ, (hj : j + 1 < n) → H.Adj (f ⟨j, by omega⟩) (f ⟨j + 1, hj⟩) := by
  obtain ⟨g, _, hgad, hgcl⟩ := exists_cycle_equiv_of_isHamiltonian (by omega) hH' u
  have huses : (∃ j : ℕ, ∃ hj : j + 1 < n, ¬ H.Adj (g ⟨j, by omega⟩) (g ⟨j + 1, hj⟩)) ∨
      ¬ H.Adj (g ⟨n - 1, by omega⟩) (g ⟨0, by omega⟩) := by
    by_contra hall
    push Not at hall
    exact hnotH (isHamiltonian_of_cycle_equiv hn g hall.1 hall.2)
  have hex_step : ∃ k : Fin n,
      (g k = u ∧ g ⟨(k.val + 1) % n, Nat.mod_lt _ (by omega)⟩ = v) ∨
      (g k = v ∧ g ⟨(k.val + 1) % n, Nat.mod_lt _ (by omega)⟩ = u) := by
    rcases huses with ⟨j, hj, hna⟩ | hna
    · have h1 := hgad j hj
      have hmod : (⟨(j + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨j + 1, hj⟩ := by
        ext; dsimp; exact Nat.mod_eq_of_lt hj
      rcases h1 with h | h | h
      · exact absurd h hna
      · exact ⟨⟨j, by omega⟩, Or.inl (by simpa [hmod] using h)⟩
      · exact ⟨⟨j, by omega⟩, Or.inr (by simpa [hmod] using h)⟩
    · have hmod : (⟨(n - 1 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨0, by omega⟩ := by
        ext; dsimp; rw [show n - 1 + 1 = n by omega, Nat.mod_self]
      rcases hgcl with h | h | h
      · exact absurd h hna
      · exact ⟨⟨n - 1, by omega⟩, Or.inl (by simpa [hmod] using h)⟩
      · exact ⟨⟨n - 1, by omega⟩, Or.inr (by simpa [hmod] using h)⟩
  obtain ⟨k, hstep⟩ := hex_step
  have hg_cyc : ∀ t : Fin n, (addEdge H u v huv).Adj (g t)
      (g ⟨(t.val + 1) % n, Nat.mod_lt _ (by omega)⟩) := by
    intro t
    have htL := t.isLt
    by_cases ht : t.val + 1 < n
    · have hmod : (⟨(t.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨t.val + 1, ht⟩ := by
        ext; dsimp; exact Nat.mod_eq_of_lt ht
      rw [hmod]
      exact hgad t.val ht
    · have hteq : t.val = n - 1 := by omega
      have hmod : (⟨(t.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨0, by omega⟩ := by
        ext; dsimp; rw [hteq, show n - 1 + 1 = n by omega, Nat.mod_self]
      have ht1 : t = ⟨n - 1, by omega⟩ := by ext; exact hteq
      have hres := hgcl
      rw [← hmod, ← ht1] at hres
      exact hres
  rcases hstep with ⟨hku, hkv⟩ | ⟨hkv, hku⟩
  · let rot : Fin n ≃ Fin n :=
      { toFun := fun j => ⟨(k.val + n - j.val) % n, Nat.mod_lt _ (by omega)⟩
        invFun := fun i => ⟨(k.val + n - i.val) % n, Nat.mod_lt _ (by omega)⟩
        left_inv := fun j => by
          ext; dsimp
          have hkL := k.isLt; have hjL := j.isLt
          by_cases hj : j.val ≤ k.val
          · have h1 : (k.val + n - j.val) % n = k.val - j.val := by
              rw [show k.val + n - j.val = (k.val - j.val) + n by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
            rw [h1, show k.val + n - (k.val - j.val) = j.val + n by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt hjL]
          · have h1 : (k.val + n - j.val) % n = k.val + n - j.val := Nat.mod_eq_of_lt (by omega)
            rw [h1, show k.val + n - (k.val + n - j.val) = j.val by omega, Nat.mod_eq_of_lt hjL]
        right_inv := fun i => by
          ext; dsimp
          have hkL := k.isLt; have hiL := i.isLt
          by_cases hi : i.val ≤ k.val
          · have h1 : (k.val + n - i.val) % n = k.val - i.val := by
              rw [show k.val + n - i.val = (k.val - i.val) + n by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
            rw [h1, show k.val + n - (k.val - i.val) = i.val + n by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt hiL]
          · have h1 : (k.val + n - i.val) % n = k.val + n - i.val := Nat.mod_eq_of_lt (by omega)
            rw [h1, show k.val + n - (k.val + n - i.val) = i.val by omega, Nat.mod_eq_of_lt hiL] }
    let f : Fin n ≃ Fin n := rot.trans g
    have hf0 : f ⟨0, by omega⟩ = u := by
      change g ⟨(k.val + n - 0) % n, _⟩ = u
      have : (⟨(k.val + n - 0) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = k := by
        ext; dsimp; rw [Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
      rw [this, hku]
    have hfn : f ⟨n - 1, by omega⟩ = v := by
      change g ⟨(k.val + n - (n - 1)) % n, _⟩ = v
      have : (⟨(k.val + n - (n - 1)) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
          ⟨(k.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
        ext; dsimp; congr 1; omega
      rw [this, hkv]
    refine ⟨f, hf0, hfn, fun j hj => ?_⟩
    have hnext : (⟨((rot ⟨j + 1, hj⟩).val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
        rot ⟨j, by omega⟩ := by
      ext; dsimp [rot]
      have h1 : (k.val + n - (j + 1)) % n + 1 ≡ k.val + n - j [MOD n] := by
        calc
          (k.val + n - (j + 1)) % n + 1 ≡ (k.val + n - (j + 1)) + 1 [MOD n] :=
            (Nat.mod_modEq _ _).add_right 1
          _ = k.val + n - j := by omega
      exact h1
    have hadj' : (addEdge H u v huv).Adj (f ⟨j + 1, hj⟩) (f ⟨j, by omega⟩) := by
      have h := hg_cyc (rot ⟨j + 1, hj⟩)
      rw [hnext] at h
      exact h
    rcases hadj'.symm with h | ⟨hu1, hv1⟩ | ⟨hv1, hu1⟩
    · exact h
    · have h1 := congrArg Fin.val (f.injective (hu1.trans hf0.symm))
      have h2 := congrArg Fin.val (f.injective (hv1.trans hfn.symm))
      dsimp at h1 h2; omega
    · have h1 := congrArg Fin.val (f.injective (hv1.trans hfn.symm))
      dsimp at h1; omega
  · let rot : Fin n ≃ Fin n :=
      { toFun := fun j => ⟨(k.val + 1 + j.val) % n, Nat.mod_lt _ (by omega)⟩
        invFun := fun i => ⟨(i.val + n - (k.val + 1) % n) % n, Nat.mod_lt _ (by omega)⟩
        left_inv := fun j => by
          ext; dsimp
          have hk1 : (k.val + 1) % n < n := Nat.mod_lt _ (by omega)
          have hjL := j.isLt
          have h1 : (k.val + 1 + j.val) % n = ((k.val + 1) % n + j.val) % n := by
            have := ((Nat.mod_modEq (k.val + 1) n).add_right j.val).symm
            exact this
          rw [h1]
          by_cases hlt : (k.val + 1) % n + j.val < n
          · rw [Nat.mod_eq_of_lt hlt, show (k.val + 1) % n + j.val + n - (k.val + 1) % n =
              j.val + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hjL]
          · have h2 : ((k.val + 1) % n + j.val) % n = (k.val + 1) % n + j.val - n := by
              have hsub : (k.val + 1) % n + j.val = ((k.val + 1) % n + j.val - n) + n := by omega
              conv_lhs => rw [hsub]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [h2, show (k.val + 1) % n + j.val - n + n - (k.val + 1) % n = j.val by omega,
              Nat.mod_eq_of_lt hjL]
        right_inv := fun i => by
          ext; dsimp
          have hk1 : (k.val + 1) % n < n := Nat.mod_lt _ (by omega)
          have hiL := i.isLt
          have h1 : (k.val + 1 + (i.val + n - (k.val + 1) % n) % n) % n =
              ((k.val + 1) % n + (i.val + n - (k.val + 1) % n)) % n :=
            (Nat.mod_modEq (k.val + 1) n).symm.add (Nat.mod_modEq (i.val + n - (k.val + 1) % n) n)
          rw [h1, show (k.val + 1) % n + (i.val + n - (k.val + 1) % n) = i.val + n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hiL] }
    let f : Fin n ≃ Fin n := rot.trans g
    have hf0 : f ⟨0, by omega⟩ = u := by
      change g ⟨(k.val + 1 + 0) % n, _⟩ = u
      have : (⟨(k.val + 1 + 0) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
          ⟨(k.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := by ext; dsimp
      rw [this, hku]
    have hfn : f ⟨n - 1, by omega⟩ = v := by
      change g ⟨(k.val + 1 + (n - 1)) % n, _⟩ = v
      have : (⟨(k.val + 1 + (n - 1)) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = k := by
        ext; dsimp; rw [show k.val + 1 + (n - 1) = k.val + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt k.isLt]
      rw [this, hkv]
    refine ⟨f, hf0, hfn, fun j hj => ?_⟩
    have hnext : (⟨((rot ⟨j, by omega⟩).val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
        rot ⟨j + 1, hj⟩ := by
      ext; dsimp [rot]
      have h1 : (k.val + 1 + j) % n + 1 ≡ k.val + 1 + (j + 1) [MOD n] := by
        calc
          (k.val + 1 + j) % n + 1 ≡ (k.val + 1 + j) + 1 [MOD n] := (Nat.mod_modEq _ _).add_right 1
          _ = k.val + 1 + (j + 1) := by omega
      exact h1
    have hadj' : (addEdge H u v huv).Adj (f ⟨j, by omega⟩) (f ⟨j + 1, hj⟩) := by
      have h := hg_cyc (rot ⟨j, by omega⟩)
      rw [hnext] at h
      exact h
    rcases hadj' with h | ⟨hu1, hv1⟩ | ⟨hv1, hu1⟩
    · exact h
    · have h1 := congrArg Fin.val (f.injective (hu1.trans hf0.symm))
      have h2 := congrArg Fin.val (f.injective (hv1.trans hfn.symm))
      dsimp at h1 h2; omega
    · have h1 := congrArg Fin.val (f.injective (hv1.trans hfn.symm))
      dsimp at h1; omega

private theorem chvatal_hamiltonian_of_le {n : ℕ} (hn : 3 ≤ n) (d : Fin n → ℕ)
    (hd : Monotone d) (hchv : SatisfiesChvatal d)
    (G : SimpleGraph (Fin n)) (hdeg : ∀ i : Fin n, d i ≤ G.degree i) :
    G.IsHamiltonian := by
  by_contra hnotG
  let S : Finset (SimpleGraph (Fin n)) :=
    Finset.univ.filter (fun H => G ≤ H ∧ ¬ H.IsHamiltonian)
  have hGS : G ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hnotG⟩
  obtain ⟨H, hHS, hHmax⟩ := Finset.exists_max_image S (fun H => H.edgeFinset.card) ⟨G, hGS⟩
  have hGH : G ≤ H := (Finset.mem_filter.mp hHS).2.1
  have hnotH : ¬ H.IsHamiltonian := (Finset.mem_filter.mp hHS).2.2
  have hdegH : ∀ i : Fin n, d i ≤ H.degree i := fun i =>
    (hdeg i).trans (Finset.card_le_card fun x hx => by
      simp only [SimpleGraph.mem_neighborFinset] at hx ⊢; exact hGH hx)
  let NE : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun p => p.1 ≠ p.2 ∧ ¬ H.Adj p.1 p.2)
  have hNE : NE.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have htop : H = ⊤ := by
      ext u v
      simp only [SimpleGraph.top_adj]
      constructor
      · exact H.ne_of_adj
      · intro huv
        by_contra hna
        have : (u, v) ∈ NE := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hna⟩
        rw [hemp] at this
        exact Finset.notMem_empty _ this
    exact hnotH (htop ▸ completeGraph_isHamiltonian hn)
  obtain ⟨⟨u₀, v₀⟩, hNE0, hmax_pair⟩ :=
    Finset.exists_max_image NE (fun p => H.degree p.1 + H.degree p.2) hNE
  have huv0 : u₀ ≠ v₀ := (Finset.mem_filter.mp hNE0).2.1
  have hna0 : ¬ H.Adj u₀ v₀ := (Finset.mem_filter.mp hNE0).2.2
  obtain ⟨u, v, huv, hna, hduv, hmax_ne⟩ :
      ∃ u v : Fin n, u ≠ v ∧ ¬ H.Adj u v ∧ H.degree u ≤ H.degree v ∧
        ∀ x y : Fin n, x ≠ y → ¬ H.Adj x y → H.degree x + H.degree y ≤ H.degree u + H.degree v := by
    by_cases hle : H.degree u₀ ≤ H.degree v₀
    · refine ⟨u₀, v₀, huv0, hna0, hle, fun x y hxy hna' => ?_⟩
      exact hmax_pair (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy, hna'⟩)
    · refine ⟨v₀, u₀, huv0.symm, fun h => hna0 h.symm, by omega, fun x y hxy hna' => ?_⟩
      have := hmax_pair (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy, hna'⟩)
      dsimp at this; omega
  let H' := addEdge H u v huv
  have hH'_ham : H'.IsHamiltonian := by
    by_contra hnotH'
    have hH'S : H' ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hGH.trans (le_addEdge H u v huv), hnotH'⟩
    have hcard_le := hHmax H' hH'S
    have hss : H.edgeFinset ⊂ H'.edgeFinset := by
      rw [Finset.ssubset_iff_of_subset (SimpleGraph.edgeFinset_mono (le_addEdge H u v huv))]
      refine ⟨s(u, v), ?_, ?_⟩
      · rw [SimpleGraph.mem_edgeFinset]; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · rw [SimpleGraph.mem_edgeFinset]; exact hna
    have hlt := Finset.card_lt_card hss
    omega
  obtain ⟨f, hf0, hfn, hfp⟩ := exists_hamiltonianPath_of_addEdge hn huv hnotH hH'_ham
  let A : Finset (Fin (n - 1)) :=
    Finset.univ.filter (fun j => H.Adj u (f ⟨j.val + 1, by omega⟩))
  let B : Finset (Fin (n - 1)) :=
    Finset.univ.filter (fun j => H.Adj v (f ⟨j.val, by omega⟩))
  have hAcard : A.card = H.degree u := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun j _ => f ⟨j.val + 1, by omega⟩) ?_ ?_ ?_
    · intro j hj
      rw [SimpleGraph.mem_neighborFinset]
      exact (Finset.mem_filter.mp hj).2
    · intro j₁ _ j₂ _ h
      have hv := congrArg Fin.val (f.injective h)
      dsimp at hv; ext; omega
    · intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      have hne0 : (f.symm w).val ≠ 0 := by
        intro h0
        have : f ⟨0, by omega⟩ = w := by
          have : f.symm w = ⟨0, by omega⟩ := by ext; exact h0
          rw [← this, Equiv.apply_symm_apply]
        rw [hf0] at this
        exact H.ne_of_adj hw this
      have hfwL := (f.symm w).isLt
      refine ⟨⟨(f.symm w).val - 1, by omega⟩, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hidx : (⟨(f.symm w).val - 1 + 1, by omega⟩ : Fin n) = f.symm w := by
          ext; dsimp; omega
        rwa [hidx, Equiv.apply_symm_apply]
      · have hidx : (⟨(f.symm w).val - 1 + 1, by omega⟩ : Fin n) = f.symm w := by
          ext; dsimp; omega
        rw [hidx, Equiv.apply_symm_apply]
  have hBcard : B.card = H.degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun j _ => f ⟨j.val, by omega⟩) ?_ ?_ ?_
    · intro j hj
      rw [SimpleGraph.mem_neighborFinset]
      exact (Finset.mem_filter.mp hj).2
    · intro j₁ _ j₂ _ h
      have hv := congrArg Fin.val (f.injective h)
      dsimp at hv; ext; omega
    · intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      have hnen : (f.symm w).val ≠ n - 1 := by
        intro h0
        have : f ⟨n - 1, by omega⟩ = w := by
          have : f.symm w = ⟨n - 1, by omega⟩ := by ext; exact h0
          rw [← this, Equiv.apply_symm_apply]
        rw [hfn] at this
        exact H.ne_of_adj hw this
      have hfwL := (f.symm w).isLt
      refine ⟨⟨(f.symm w).val, by omega⟩, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hidx : (⟨(f.symm w).val, by omega⟩ : Fin n) = f.symm w := by ext; rfl
        rwa [hidx, Equiv.apply_symm_apply]
      · have hidx : (⟨(f.symm w).val, by omega⟩ : Fin n) = f.symm w := by ext; rfl
        rw [hidx, Equiv.apply_symm_apply]
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro j hjA hjB
    have hjL := j.isLt
    have hu_adj : H.Adj (f ⟨0, by omega⟩) (f ⟨j.val + 1, by omega⟩) := by
      rw [hf0]; exact (Finset.mem_filter.mp hjA).2
    have hv_adj : H.Adj (f ⟨n - 1, by omega⟩) (f ⟨j.val, by omega⟩) := by
      rw [hfn]; exact (Finset.mem_filter.mp hjB).2
    let revTail : Fin n ≃ Fin n :=
      { toFun := fun t => if h : t.val ≤ j.val then t else ⟨n - 1 - (t.val - (j.val + 1)), by omega⟩
        invFun := fun t => if h : t.val ≤ j.val then t else ⟨n - 1 - (t.val - (j.val + 1)), by omega⟩
        left_inv := fun t => by
          have htL := t.isLt
          by_cases ht : t.val ≤ j.val
          · simp [ht]
          · simp only [ht, ↓reduceDIte]
            have h2 : ¬ (n - 1 - (t.val - (j.val + 1)) ≤ j.val) := by omega
            simp only [h2, ↓reduceDIte]
            ext; dsimp; omega
        right_inv := fun t => by
          have htL := t.isLt
          by_cases ht : t.val ≤ j.val
          · simp [ht]
          · simp only [ht, ↓reduceDIte]
            have h2 : ¬ (n - 1 - (t.val - (j.val + 1)) ≤ j.val) := by omega
            simp only [h2, ↓reduceDIte]
            ext; dsimp; omega }
    let g : Fin n ≃ Fin n := revTail.trans f
    have hg_ham : H.IsHamiltonian := by
      refine isHamiltonian_of_cycle_equiv hn g ?_ ?_
      · intro t ht
        change H.Adj (f (revTail ⟨t, by omega⟩)) (f (revTail ⟨t + 1, ht⟩))
        by_cases ht1 : t + 1 ≤ j.val
        · have ht0 : t ≤ j.val := by omega
          simp only [revTail, Equiv.coe_fn_mk, ht0, ht1, ↓reduceDIte]
          exact hfp t ht
        · by_cases ht0 : t ≤ j.val
          · have hteq : t = j.val := by omega
            simp only [revTail, Equiv.coe_fn_mk, ht0, ht1, ↓reduceDIte]
            have h1 : (⟨t, by omega⟩ : Fin n) = ⟨j.val, by omega⟩ := by ext; exact hteq
            have h2 : (⟨n - 1 - (t + 1 - (j.val + 1)), by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := by
              ext; dsimp; omega
            rw [h1, h2]
            exact hv_adj.symm
          · simp only [revTail, Equiv.coe_fn_mk, ht0, ht1, ↓reduceDIte]
            have hstep := hfp (n - 1 - (t + 1 - (j.val + 1))) (by omega)
            have h1 : (⟨n - 1 - (t + 1 - (j.val + 1)) + 1, by omega⟩ : Fin n) =
                ⟨n - 1 - (t - (j.val + 1)), by omega⟩ := by ext; dsimp; omega
            rw [h1] at hstep
            exact hstep.symm
      · change H.Adj (f (revTail ⟨n - 1, by omega⟩)) (f (revTail ⟨0, by omega⟩))
        have h1 : ¬ (n - 1 ≤ j.val) := by omega
        have h2 : (0 : ℕ) ≤ j.val := Nat.zero_le _
        simp only [revTail, Equiv.coe_fn_mk, h1, h2, ↓reduceDIte]
        have h3 : (⟨n - 1 - (n - 1 - (j.val + 1)), by omega⟩ : Fin n) = ⟨j.val + 1, by omega⟩ := by
          ext; dsimp; omega
        rw [h3]
        exact hu_adj.symm
    exact hnotH hg_ham
  have hsum_le : H.degree u + H.degree v ≤ n - 1 := by
    have hcard := Finset.card_union_of_disjoint hAB
    have hle := Finset.card_le_univ (A ∪ B)
    rw [Fintype.card_fin] at hle
    omega
  set i := H.degree u
  have hi_half : 2 * i < n := by omega
  by_cases hi0 : i = 0
  · have hd0 : d ⟨0, by omega⟩ ≤ 1 := by
      have : d ⟨0, by omega⟩ ≤ d u := hd (show (⟨0, by omega⟩ : Fin n) ≤ u from Nat.zero_le _)
      have := hdegH u
      omega
    have hchv1 := hchv 1 le_rfl (by omega) hd0
    have htop_deg : H.degree ⟨n - 1, by omega⟩ ≥ n - 1 := by
      have hle1 : d ⟨n - 1 - 1, by omega⟩ ≤ d ⟨n - 1, by omega⟩ :=
        hd (show (⟨n - 1 - 1, by omega⟩ : Fin n) ≤ ⟨n - 1, by omega⟩ by change n - 1 - 1 ≤ n - 1; omega)
      have hle2 := hdegH ⟨n - 1, by omega⟩
      omega
    have hne_u : (⟨n - 1, by omega⟩ : Fin n) ≠ u := by
      intro h; rw [h] at htop_deg; omega
    have hall_adj : H.neighborFinset ⟨n - 1, by omega⟩ = ({⟨n - 1, by omega⟩}ᶜ : Finset (Fin n)) := by
      apply Finset.eq_of_subset_of_card_le
      · intro w hw
        rw [Finset.mem_compl, Finset.mem_singleton]
        exact (H.ne_of_adj ((H.mem_neighborFinset _ _).mp hw)).symm
      · rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_compl,
          Finset.card_singleton, Fintype.card_fin]
        exact htop_deg
    have hu_adj : H.Adj ⟨n - 1, by omega⟩ u := by
      rw [← SimpleGraph.mem_neighborFinset, hall_adj, Finset.mem_compl, Finset.mem_singleton]
      exact hne_u.symm
    have : 0 < H.degree u := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨⟨n - 1, by omega⟩, (H.mem_neighborFinset _ _).mpr hu_adj.symm⟩
    omega
  have hi1 : 1 ≤ i := by omega
  let lowSet : Finset (Fin n) := A.image (fun j => f ⟨j.val, by omega⟩)
  have hlow_card : lowSet.card = i := by
    rw [Finset.card_image_of_injective]
    · exact hAcard
    · intro j₁ j₂ h
      have hv := congrArg Fin.val (f.injective h)
      dsimp at hv; ext; exact hv
  have hlow_deg : ∀ x ∈ lowSet, d x ≤ i := by
    intro x hx
    obtain ⟨j, hjA, rfl⟩ := Finset.mem_image.mp hx
    have hjL := j.isLt
    have hjnotB : j ∉ B := Finset.disjoint_left.mp hAB hjA
    have hnav : ¬ H.Adj (f ⟨j.val, by omega⟩) v := by
      intro hadj
      exact hjnotB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.symm⟩)
    have hnev : f ⟨j.val, by omega⟩ ≠ v := by
      intro heq
      have hv := congrArg Fin.val (f.injective (heq.trans hfn.symm))
      dsimp at hv; omega
    have hle := hmax_ne (f ⟨j.val, by omega⟩) v hnev hnav
    have := hdegH (f ⟨j.val, by omega⟩)
    omega
  have hdi : d ⟨i - 1, by omega⟩ ≤ i := by
    by_contra hgt
    push Not at hgt
    have hsub : lowSet ⊆ Finset.univ.filter (fun x : Fin n => x.val < i - 1) := by
      intro x hx
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      by_contra hge
      have hdx : d ⟨i - 1, by omega⟩ ≤ d x := hd (show (⟨i - 1, by omega⟩ : Fin n) ≤ x by
        change i - 1 ≤ x.val; omega)
      have := hlow_deg x hx
      omega
    have hfc : (Finset.univ.filter (fun x : Fin n => x.val < i - 1)).card = i - 1 := by
      have hbij : (Finset.univ.filter (fun x : Fin n => x.val < i - 1)).card =
          (Finset.univ : Finset (Fin (i - 1))).card := by
        refine Finset.card_bij (fun x hx => ⟨x.val, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro x₁ _ x₂ _ h; ext; exact Fin.mk.inj h
        · intro k _
          have hk := k.isLt
          exact ⟨⟨k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, by ext; rfl⟩
      simpa [Fintype.card_fin] using hbij
    have hcle := Finset.card_le_card hsub
    omega
  have hdn : d ⟨n - i - 1, by omega⟩ ≥ n - i := hchv i hi1 hi_half hdi
  let highSet : Finset (Fin n) := Finset.univ.filter (fun x : Fin n => n - i - 1 ≤ x.val)
  have hhigh_card : highSet.card = i + 1 := by
    have hbij : highSet.card = (Finset.univ : Finset (Fin (i + 1))).card := by
      refine Finset.card_bij (fun x hx => ⟨x.val - (n - i - 1), by
        have := (Finset.mem_filter.mp hx).2; have := x.isLt; omega⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro x₁ hx₁ x₂ hx₂ h
        have h1 := (Finset.mem_filter.mp hx₁).2
        have h2 := (Finset.mem_filter.mp hx₂).2
        have hv := Fin.mk.inj h; ext; omega
      · intro k _
        have hk := k.isLt
        refine ⟨⟨n - i - 1 + k.val, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by ext; dsimp; omega⟩
    simpa [Fintype.card_fin] using hbij
  have hhigh_deg : ∀ x ∈ highSet, n - i ≤ H.degree x := by
    intro x hx
    have h1 : d ⟨n - i - 1, by omega⟩ ≤ d x :=
      hd (show (⟨n - i - 1, by omega⟩ : Fin n) ≤ x from (Finset.mem_filter.mp hx).2)
    have h2 := hdegH x
    omega
  have hnot_sub : ¬ (highSet ⊆ H.neighborFinset u) := by
    intro hsub
    have := Finset.card_le_card hsub
    rw [hhigh_card, SimpleGraph.card_neighborFinset_eq_degree] at this
    omega
  obtain ⟨w, hw_high, hw_notadj⟩ := Finset.not_subset.mp hnot_sub
  have hw_deg : n - i ≤ H.degree w := hhigh_deg w hw_high
  have huw : u ≠ w := by
    intro h; rw [← h] at hw_deg; omega
  have hnauw : ¬ H.Adj u w := by
    simpa [SimpleGraph.mem_neighborFinset] using hw_notadj
  have hle_max := hmax_ne u w huw hnauw
  omega

private theorem chvatal_hamiltonian {n : ℕ} (hn : 3 ≤ n) (d : Fin n → ℕ)
    (hd : Monotone d) (hchv : SatisfiesChvatal d)
    (G : SimpleGraph (Fin n)) (hR : IsRealization d G) :
    G.IsHamiltonian := by
  obtain ⟨σ, hσ⟩ := hR
  have hH : (permGraph G σ).IsHamiltonian :=
    chvatal_hamiltonian_of_le hn d hd hchv (permGraph G σ)
      (fun i => by rw [permGraph_degree, hσ])
  exact isHamiltonian_of_iso (permIso G σ) hH

/-! Section 4: The padding injection `b m ≤ aHamiltonian (m + 10)` -/

private lemma chvatal_min_degree_ge_two {m : ℕ} (hm : 4 ≤ m) (d : Fin m → ℕ)
    (hG : IsGraphical d) (hchv : SatisfiesChvatal d) :
    2 ≤ d ⟨0, by omega⟩ := by
  obtain ⟨hd, G, σ, hσ⟩ := hG
  by_contra hlt
  have hd0 : d ⟨0, by omega⟩ ≤ 1 := by omega
  have hchv1 := hchv 1 le_rfl (by omega) hd0
  let u₁ := σ ⟨m - 2, by omega⟩
  let u₂ := σ ⟨m - 1, by omega⟩
  have hu12 : u₁ ≠ u₂ := by
    intro h
    have hv := congrArg Fin.val (σ.injective h)
    dsimp at hv; omega
  have hdeg1 : G.degree u₁ = m - 1 := by
    have h1 : G.degree u₁ < m := (G.degree_lt_card_verts u₁).trans_eq (Fintype.card_fin m)
    have h2 : (⟨m - 1 - 1, by omega⟩ : Fin m) = ⟨m - 2, by omega⟩ := by ext; dsimp; omega
    have h3 : d ⟨m - 2, by omega⟩ ≥ m - 1 := h2 ▸ hchv1
    have h4 : G.degree u₁ = d ⟨m - 2, by omega⟩ := hσ ⟨m - 2, by omega⟩
    omega
  have hdeg2 : G.degree u₂ = m - 1 := by
    have h1 : G.degree u₂ < m := (G.degree_lt_card_verts u₂).trans_eq (Fintype.card_fin m)
    have h2 : d ⟨m - 1 - 1, by omega⟩ ≤ d ⟨m - 1, by omega⟩ :=
      hd (show (⟨m - 1 - 1, by omega⟩ : Fin m) ≤ ⟨m - 1, by omega⟩ by change m - 1 - 1 ≤ m - 1; omega)
    have h4 : G.degree u₂ = d ⟨m - 1, by omega⟩ := hσ ⟨m - 1, by omega⟩
    omega
  let v₀ := σ ⟨0, by omega⟩
  have hv0_ne1 : v₀ ≠ u₁ := by
    intro h; have hv := congrArg Fin.val (σ.injective h); dsimp at hv; omega
  have hv0_ne2 : v₀ ≠ u₂ := by
    intro h; have hv := congrArg Fin.val (σ.injective h); dsimp at hv; omega
  have huniv : ∀ u : Fin m, G.degree u = m - 1 → ∀ x : Fin m, x ≠ u → G.Adj u x := by
    intro u hdu x hxu
    have hsub : G.neighborFinset u ⊆ ({u}ᶜ : Finset (Fin m)) := by
      intro w hw
      rw [Finset.mem_compl, Finset.mem_singleton]
      exact (G.ne_of_adj ((G.mem_neighborFinset _ _).mp hw)).symm
    have heq := Finset.eq_of_subset_of_card_le hsub (by
      rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_compl, Finset.card_singleton,
        Fintype.card_fin]
      exact hdu.ge)
    have hxmem : x ∈ G.neighborFinset u := by
      rw [heq, Finset.mem_compl, Finset.mem_singleton]; exact hxu
    exact (G.mem_neighborFinset _ _).mp hxmem
  have hadj1 : G.Adj v₀ u₁ := (huniv u₁ hdeg1 v₀ hv0_ne1).symm
  have hadj2 : G.Adj v₀ u₂ := (huniv u₂ hdeg2 v₀ hv0_ne2).symm
  have hsub2 : ({u₁, u₂} : Finset (Fin m)) ⊆ G.neighborFinset v₀ := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact (G.mem_neighborFinset _ _).mpr hadj1
    · exact (G.mem_neighborFinset _ _).mpr hadj2
  have h2le : 2 ≤ G.degree v₀ := by
    have := Finset.card_le_card hsub2
    rwa [Finset.card_pair hu12, SimpleGraph.card_neighborFinset_eq_degree] at this
  have h0eq : G.degree v₀ = d ⟨0, by omega⟩ := hσ ⟨0, by omega⟩
  omega

private def liftSeq {m : ℕ} (s : Fin m → ℕ) : Fin (m + 10) → ℕ := fun k =>
  if h1 : k.val < 4 then 3
  else if h2 : k.val < m + 4 then s ⟨k.val - 4, by omega⟩ + 6
  else if h3 : k.val < m + 8 then m + 6
  else m + 9

private lemma liftSeq_injective (m : ℕ) : Function.Injective (@liftSeq m) := by
  intro s₁ s₂ heq
  funext j
  have h := congrFun heq ⟨j.val + 4, by have := j.isLt; omega⟩
  simp only [liftSeq, show ¬ (j.val + 4 < 4) by omega, show j.val + 4 < m + 4 by have := j.isLt; omega,
    ↓reduceDIte] at h
  have hidx : (⟨j.val + 4 - 4, by have := j.isLt; omega⟩ : Fin m) = j := by ext; dsimp; omega
  rw [hidx] at h
  omega

private lemma liftSeq_monotone {m : ℕ} (hm : 4 ≤ m) (s : Fin m → ℕ)
    (hG : IsGraphical s) (hchv : SatisfiesChvatal s) :
    Monotone (liftSeq s) := by
  have hs0 : 2 ≤ s ⟨0, by omega⟩ := chvatal_min_degree_ge_two hm s hG hchv
  have hsm : ∀ j : Fin m, s j ≤ m - 1 := by
    obtain ⟨_, G, σ, hσ⟩ := hG
    intro j
    have := (G.degree_lt_card_verts (σ j)).trans_eq (Fintype.card_fin m)
    rw [hσ] at this; omega
  intro i j hij
  have hijv : i.val ≤ j.val := hij
  simp only [liftSeq]
  by_cases hi1 : i.val < 4
  · simp only [hi1, ↓reduceDIte]
    by_cases hj1 : j.val < 4
    · simp only [hj1, ↓reduceDIte]; exact le_rfl
    · by_cases hj2 : j.val < m + 4
      · simp only [hj1, hj2, ↓reduceDIte]
        have := hG.1 (show (⟨0, by omega⟩ : Fin m) ≤ ⟨j.val - 4, by omega⟩ by change 0 ≤ j.val - 4; omega)
        omega
      · by_cases hj3 : j.val < m + 8
        · simp only [hj1, hj2, hj3, ↓reduceDIte]; omega
        · simp only [hj1, hj2, hj3, ↓reduceDIte]; omega
  · by_cases hi2 : i.val < m + 4
    · have hj1 : ¬ (j.val < 4) := by omega
      simp only [hi1, hi2, hj1, ↓reduceDIte]
      by_cases hj2 : j.val < m + 4
      · simp only [hj2, ↓reduceDIte]
        have := hG.1 (show (⟨i.val - 4, by omega⟩ : Fin m) ≤ ⟨j.val - 4, by omega⟩ by
          change i.val - 4 ≤ j.val - 4; omega)
        omega
      · by_cases hj3 : j.val < m + 8
        · simp only [hj2, hj3, ↓reduceDIte]; have := hsm ⟨i.val - 4, by omega⟩; omega
        · simp only [hj2, hj3, ↓reduceDIte]; have := hsm ⟨i.val - 4, by omega⟩; omega
    · by_cases hi3 : i.val < m + 8
      · have hj1 : ¬ (j.val < 4) := by omega
        have hj2 : ¬ (j.val < m + 4) := by omega
        simp only [hi1, hi2, hi3, hj1, hj2, ↓reduceDIte]
        by_cases hj3 : j.val < m + 8
        · simp only [hj3, ↓reduceDIte]; exact le_rfl
        · simp only [hj3, ↓reduceDIte]; omega
      · have hj1 : ¬ (j.val < 4) := by omega
        have hj2 : ¬ (j.val < m + 4) := by omega
        have hj3 : ¬ (j.val < m + 8) := by omega
        simp only [hi1, hi2, hi3, hj1, hj2, hj3, ↓reduceDIte]
        exact le_rfl

private def liftGraph {m : ℕ} (H : SimpleGraph (Fin m)) : SimpleGraph (Fin (m + 10)) where
  Adj u v :=
    u ≠ v ∧ (
      (m + 8 ≤ u.val ∨ m + 8 ≤ v.val) ∨
      (m + 4 ≤ u.val ∧ u.val < m + 8 ∧ 4 ≤ v.val) ∨
      (m + 4 ≤ v.val ∧ v.val < m + 8 ∧ 4 ≤ u.val) ∨
      (u.val < 4 ∧ v.val = u.val + m + 4) ∨
      (v.val < 4 ∧ u.val = v.val + m + 4) ∨
      (∃ (hu1 : 4 ≤ u.val) (hu2 : u.val < m + 4) (hv1 : 4 ≤ v.val) (hv2 : v.val < m + 4),
        H.Adj ⟨u.val - 4, by omega⟩ ⟨v.val - 4, by omega⟩)
    )
  symm := ⟨by
    intro u v ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    rcases h with (h | h) | h | h | h | h | ⟨hu1, hu2, hv1, hv2, hadj⟩
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hv1, hv2, hu1, hu2, hadj.symm⟩))))⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

private lemma liftGraph_degree {m : ℕ} (H : SimpleGraph (Fin m)) (s : Fin m → ℕ)
    (hs : ∀ j : Fin m, H.degree j = s j) (k : Fin (m + 10)) :
    (liftGraph H).degree k = liftSeq s k := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  simp only [liftSeq]
  by_cases hk1 : k.val < 4
  · simp only [hk1, ↓reduceDIte]
    have hset : (liftGraph H).neighborFinset k =
        {⟨k.val + m + 4, by omega⟩, ⟨m + 8, by omega⟩, ⟨m + 9, by omega⟩} := by
      ext v
      have hvL := v.isLt
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      change (liftGraph H).Adj k v ↔ _
      dsimp only [liftGraph]
      constructor
      · rintro ⟨hne, h⟩
        rcases h with (h | h) | h | h | ⟨_, hv⟩ | ⟨hv, _⟩ | ⟨hu1, _⟩
        · omega
        · by_cases hv8 : v.val = m + 8
          · right; left; ext; exact hv8
          · right; right; ext; dsimp; omega
        · omega
        · omega
        · left; ext; exact hv
        · omega
        · omega
      · rintro (rfl | rfl | rfl)
        · refine ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega,
            Or.inr (Or.inr (Or.inr (Or.inl ⟨hk1, rfl⟩)))⟩
        · refine ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega,
            Or.inl (Or.inr (by dsimp; omega))⟩
        · refine ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega,
            Or.inl (Or.inr (by dsimp; omega))⟩
    rw [hset]
    have h12 : (⟨k.val + m + 4, by omega⟩ : Fin (m + 10)) ≠ ⟨m + 8, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have h13 : (⟨k.val + m + 4, by omega⟩ : Fin (m + 10)) ≠ ⟨m + 9, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have h23 : (⟨m + 8, by omega⟩ : Fin (m + 10)) ≠ ⟨m + 9, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
  · by_cases hk2 : k.val < m + 4
    · simp only [hk1, hk2, ↓reduceDIte]
      let Hpart : Finset (Fin (m + 10)) :=
        (H.neighborFinset ⟨k.val - 4, by omega⟩).image (fun j => ⟨j.val + 4, by have := j.isLt; omega⟩)
      let CUpart : Finset (Fin (m + 10)) :=
        Finset.univ.filter (fun v : Fin (m + 10) => m + 4 ≤ v.val)
      have hset : (liftGraph H).neighborFinset k = Hpart ∪ CUpart := by
        ext v
        have hvL := v.isLt
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_image,
          Finset.mem_filter, Finset.mem_univ, true_and, Hpart, CUpart]
        change (liftGraph H).Adj k v ↔ _
        dsimp only [liftGraph]
        constructor
        · rintro ⟨hne, h⟩
          rcases h with (h | h) | h | h | h | h | ⟨hu1, hu2, hv1, hv2, hadj⟩
          · omega
          · right; omega
          · omega
          · right; omega
          · omega
          · omega
          · left
            refine ⟨⟨v.val - 4, by omega⟩, hadj, ?_⟩
            ext; dsimp; omega
        · rintro (⟨j, hj, rfl⟩ | hv)
          · have hjL := j.isLt
            refine ⟨by intro h; have := congrArg Fin.val h; dsimp at this
                       exact H.ne_of_adj hj (by ext; dsimp; omega),
              Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, hk2, by dsimp; omega, by dsimp; omega, ?_⟩))))⟩
            have hidx : (⟨j.val + 4 - 4, by omega⟩ : Fin m) = j := by ext; dsimp; omega
            rwa [hidx]
          · refine ⟨by intro h; have := congrArg Fin.val h; omega, ?_⟩
            by_cases hv8 : m + 8 ≤ v.val
            · exact Or.inl (Or.inr hv8)
            · exact Or.inr (Or.inr (Or.inl ⟨hv, by omega, by omega⟩))
      have hdisj : Disjoint Hpart CUpart := by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv1
        have h1 : m + 4 ≤ j.val + 4 := (Finset.mem_filter.mp hv2).2
        have := j.isLt; omega
      have hHcard : Hpart.card = s ⟨k.val - 4, by omega⟩ := by
        rw [Finset.card_image_of_injective _ (fun a b h => by
          have := congrArg Fin.val h; dsimp at this; ext; omega),
          SimpleGraph.card_neighborFinset_eq_degree, hs]
      have hCUcard : CUpart.card = 6 := by
        have hbij : CUpart.card = (Finset.univ : Finset (Fin 6)).card := by
          refine Finset.card_bij (fun v hv => ⟨v.val - (m + 4), by
            have := (Finset.mem_filter.mp hv).2; have := v.isLt; omega⟩) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro v₁ hv₁ v₂ hv₂ h
            have h1 := (Finset.mem_filter.mp hv₁).2
            have h2 := (Finset.mem_filter.mp hv₂).2
            have hv := Fin.mk.inj h; ext; omega
          · intro j _
            have hj := j.isLt
            exact ⟨⟨m + 4 + j.val, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by ext; dsimp; omega⟩
        simpa [Fintype.card_fin] using hbij
      rw [hset, Finset.card_union_of_disjoint hdisj, hHcard, hCUcard]
    · by_cases hk3 : k.val < m + 8
      · simp only [hk1, hk2, hk3, ↓reduceDIte]
        let rest : Finset (Fin (m + 10)) :=
          (Finset.univ.filter (fun v : Fin (m + 10) => 4 ≤ v.val)).erase k
        let a_match : Fin (m + 10) := ⟨k.val - (m + 4), by omega⟩
        have hset : (liftGraph H).neighborFinset k = insert a_match rest := by
          ext v
          have hvL := v.isLt
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_erase,
            Finset.mem_filter, Finset.mem_univ, true_and, rest, a_match]
          change (liftGraph H).Adj k v ↔ _
          dsimp only [liftGraph]
          constructor
          · rintro ⟨hne, h⟩
            rcases h with (h | h) | h | h | h | ⟨hv, hkeq⟩ | ⟨_, hu2, _⟩
            · omega
            · right; exact ⟨hne.symm, by omega⟩
            · right; exact ⟨hne.symm, h.2.2⟩
            · right; exact ⟨hne.symm, by omega⟩
            · omega
            · left; ext; dsimp; omega
            · omega
          · rintro (rfl | ⟨hne, hv4⟩)
            · refine ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega,
                Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩))))⟩
            · exact ⟨hne.symm, Or.inr (Or.inl ⟨by omega, hk3, hv4⟩)⟩
        have ha_not : a_match ∉ rest := by
          simp only [rest, a_match, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
          rintro ⟨_, h⟩; omega
        have hk_mem : k ∈ Finset.univ.filter (fun v : Fin (m + 10) => 4 ≤ v.val) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        have hfilt_card : (Finset.univ.filter (fun v : Fin (m + 10) => 4 ≤ v.val)).card = m + 6 := by
          have hbij : (Finset.univ.filter (fun v : Fin (m + 10) => 4 ≤ v.val)).card =
              (Finset.univ : Finset (Fin (m + 6))).card := by
            refine Finset.card_bij (fun v hv => ⟨v.val - 4, by
              have := (Finset.mem_filter.mp hv).2; have := v.isLt; omega⟩) ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro v₁ hv₁ v₂ hv₂ h
              have h1 := (Finset.mem_filter.mp hv₁).2
              have h2 := (Finset.mem_filter.mp hv₂).2
              have hv := Fin.mk.inj h; ext; omega
            · intro j _
              have hj := j.isLt
              exact ⟨⟨j.val + 4, by omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by ext; dsimp; omega⟩
          simpa [Fintype.card_fin] using hbij
        rw [hset, Finset.card_insert_of_notMem ha_not, Finset.card_erase_of_mem hk_mem, hfilt_card]
        omega
      · simp only [hk1, hk2, hk3, ↓reduceDIte]
        have hset : (liftGraph H).neighborFinset k = ({k}ᶜ : Finset (Fin (m + 10))) := by
          ext v
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_compl, Finset.mem_singleton]
          dsimp only [liftGraph]
          constructor
          · exact fun h => h.1.symm
          · intro hne
            exact ⟨Ne.symm hne, Or.inl (Or.inl (by omega))⟩
        rw [hset, Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
        omega

private lemma liftSeq_not_chvatal {m : ℕ} (hm : 4 ≤ m) (s : Fin m → ℕ) :
    ¬ SatisfiesChvatal (liftSeq s) := by
  intro hchv
  have h := hchv 3 (by omega) (by omega) (by
    simp only [liftSeq, show (3 - 1 : ℕ) < 4 by omega, ↓reduceDIte]
    omega)
  simp only [liftSeq, show ¬ (m + 10 - 3 - 1 < 4) by omega,
    show ¬ (m + 10 - 3 - 1 < m + 4) by omega,
    show m + 10 - 3 - 1 < m + 8 by omega, ↓reduceDIte] at h
  omega

private def liftCycFun {m : ℕ} (matchA : Fin 4 → Fin (m + 10)) (p : Fin m ≃ Fin m)
    (t : Fin (m + 10)) : Fin (m + 10) :=
  if h0 : t.val = 0 then ⟨m + 8, by omega⟩
  else if h1 : t.val = 1 then matchA 0
  else if h2 : t.val = 2 then ⟨m + 4, by omega⟩
  else if h3 : t.val < m + 3 then ⟨(p ⟨t.val - 3, by omega⟩).val + 4, by have := (p ⟨t.val - 3, by omega⟩).isLt; omega⟩
  else if h4 : t.val = m + 3 then ⟨m + 5, by omega⟩
  else if h5 : t.val = m + 4 then matchA 1
  else if h6 : t.val = m + 5 then ⟨m + 9, by omega⟩
  else if h7 : t.val = m + 6 then matchA 2
  else if h8 : t.val = m + 7 then ⟨m + 6, by omega⟩
  else if h9 : t.val = m + 8 then ⟨m + 7, by omega⟩
  else matchA 3

private lemma liftCycFun_eq_of_val {m : ℕ} (hm : 4 ≤ m)
    (matchA : Fin 4 → Fin (m + 10)) (p : Fin m ≃ Fin m) :
    (liftCycFun matchA p ⟨0, by omega⟩ = ⟨m + 8, by omega⟩) ∧
    (liftCycFun matchA p ⟨1, by omega⟩ = matchA 0) ∧
    (liftCycFun matchA p ⟨2, by omega⟩ = ⟨m + 4, by omega⟩) ∧
    (∀ j : ℕ, (hj1 : 3 ≤ j) → (hj2 : j < m + 3) →
      liftCycFun matchA p ⟨j, by omega⟩ = ⟨(p ⟨j - 3, by omega⟩).val + 4, by have := (p ⟨j - 3, by omega⟩).isLt; omega⟩) ∧
    (liftCycFun matchA p ⟨m + 3, by omega⟩ = ⟨m + 5, by omega⟩) ∧
    (liftCycFun matchA p ⟨m + 4, by omega⟩ = matchA 1) ∧
    (liftCycFun matchA p ⟨m + 5, by omega⟩ = ⟨m + 9, by omega⟩) ∧
    (liftCycFun matchA p ⟨m + 6, by omega⟩ = matchA 2) ∧
    (liftCycFun matchA p ⟨m + 7, by omega⟩ = ⟨m + 6, by omega⟩) ∧
    (liftCycFun matchA p ⟨m + 8, by omega⟩ = ⟨m + 7, by omega⟩) ∧
    (liftCycFun matchA p ⟨m + 9, by omega⟩ = matchA 3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold liftCycFun; dsimp only; rw [dif_pos rfl]
  · unfold liftCycFun; dsimp only; rw [dif_neg (by omega), dif_pos rfl]
  · unfold liftCycFun; dsimp only; rw [dif_neg (by omega), dif_neg (by omega), dif_pos rfl]
  · intro j hj1 hj2
    unfold liftCycFun; dsimp only
    rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos hj2]
  · unfold liftCycFun; dsimp only
    rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos rfl]
  · unfold liftCycFun; dsimp only
    rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
      dif_neg (by omega), dif_pos rfl]
  · unfold liftCycFun; dsimp only
    rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
      dif_neg (by omega), dif_neg (by omega), dif_pos rfl]
  · unfold liftCycFun; dsimp only
    rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
      dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos rfl]
  · unfold liftCycFun; dsimp only
    rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
      dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos rfl]
  · unfold liftCycFun; dsimp only
    rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
      dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
      dif_neg (by omega), dif_pos rfl]
  · unfold liftCycFun; dsimp only
    rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
      dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
      dif_neg (by omega), dif_neg (by omega)]

private lemma liftCycFun_injective {m : ℕ} (hm : 4 ≤ m)
    (matchA : Fin 4 → Fin (m + 10)) (hma_lt : ∀ r : Fin 4, (matchA r).val < 4)
    (hma_inj : Function.Injective matchA) (p : Fin m ≃ Fin m) :
    Function.Injective (liftCycFun matchA p) := by
  have heqs := liftCycFun_eq_of_val hm matchA p
  have hma0 := hma_lt 0; have hma1 := hma_lt 1; have hma2 := hma_lt 2; have hma3 := hma_lt 3
  -- Classify every t : Fin (m + 10) into its exact value
  have hclass : ∀ t : Fin (m + 10),
      (t.val = 0 ∧ liftCycFun matchA p t = ⟨m + 8, by omega⟩) ∨
      (t.val = 1 ∧ liftCycFun matchA p t = matchA 0) ∨
      (t.val = 2 ∧ liftCycFun matchA p t = ⟨m + 4, by omega⟩) ∨
      (∃ ht : 3 ≤ t.val ∧ t.val < m + 3,
        liftCycFun matchA p t = ⟨(p ⟨t.val - 3, by omega⟩).val + 4, by have := (p ⟨t.val - 3, by omega⟩).isLt; omega⟩) ∨
      (t.val = m + 3 ∧ liftCycFun matchA p t = ⟨m + 5, by omega⟩) ∨
      (t.val = m + 4 ∧ liftCycFun matchA p t = matchA 1) ∨
      (t.val = m + 5 ∧ liftCycFun matchA p t = ⟨m + 9, by omega⟩) ∨
      (t.val = m + 6 ∧ liftCycFun matchA p t = matchA 2) ∨
      (t.val = m + 7 ∧ liftCycFun matchA p t = ⟨m + 6, by omega⟩) ∨
      (t.val = m + 8 ∧ liftCycFun matchA p t = ⟨m + 7, by omega⟩) ∨
      (t.val = m + 9 ∧ liftCycFun matchA p t = matchA 3) := by
    intro t
    have htL := t.isLt
    by_cases h0 : t.val = 0
    · left; refine ⟨h0, ?_⟩; rw [show t = ⟨0, by omega⟩ by ext; exact h0]; exact heqs.1
    by_cases h1 : t.val = 1
    · right; left; refine ⟨h1, ?_⟩; rw [show t = ⟨1, by omega⟩ by ext; exact h1]; exact heqs.2.1
    by_cases h2 : t.val = 2
    · right; right; left; refine ⟨h2, ?_⟩; rw [show t = ⟨2, by omega⟩ by ext; exact h2]; exact heqs.2.2.1
    by_cases h3 : t.val < m + 3
    · right; right; right; left
      refine ⟨⟨by omega, h3⟩, ?_⟩
      exact heqs.2.2.2.1 t.val (by omega) h3
    by_cases h4 : t.val = m + 3
    · right; right; right; right; left; refine ⟨h4, ?_⟩
      rw [show t = ⟨m + 3, by omega⟩ by ext; exact h4]; exact heqs.2.2.2.2.1
    by_cases h5 : t.val = m + 4
    · right; right; right; right; right; left; refine ⟨h5, ?_⟩
      rw [show t = ⟨m + 4, by omega⟩ by ext; exact h5]; exact heqs.2.2.2.2.2.1
    by_cases h6 : t.val = m + 5
    · right; right; right; right; right; right; left; refine ⟨h6, ?_⟩
      rw [show t = ⟨m + 5, by omega⟩ by ext; exact h6]; exact heqs.2.2.2.2.2.2.1
    by_cases h7 : t.val = m + 6
    · right; right; right; right; right; right; right; left; refine ⟨h7, ?_⟩
      rw [show t = ⟨m + 6, by omega⟩ by ext; exact h7]; exact heqs.2.2.2.2.2.2.2.1
    by_cases h8 : t.val = m + 7
    · right; right; right; right; right; right; right; right; left; refine ⟨h8, ?_⟩
      rw [show t = ⟨m + 7, by omega⟩ by ext; exact h8]; exact heqs.2.2.2.2.2.2.2.2.1
    by_cases h9 : t.val = m + 8
    · right; right; right; right; right; right; right; right; right; left; refine ⟨h9, ?_⟩
      rw [show t = ⟨m + 8, by omega⟩ by ext; exact h9]; exact heqs.2.2.2.2.2.2.2.2.2.1
    · right; right; right; right; right; right; right; right; right; right; refine ⟨by omega, ?_⟩
      rw [show t = ⟨m + 9, by omega⟩ by ext; dsimp; omega]; exact heqs.2.2.2.2.2.2.2.2.2.2
  -- Extract the 3 disjoint region lemmas cleanly without split_ifs
  have hregA : ∀ t, (liftCycFun matchA p t).val < 4 →
      (t.val = 1 ∧ liftCycFun matchA p t = matchA 0) ∨
      (t.val = m + 4 ∧ liftCycFun matchA p t = matchA 1) ∨
      (t.val = m + 6 ∧ liftCycFun matchA p t = matchA 2) ∨
      (t.val = m + 9 ∧ liftCycFun matchA p t = matchA 3) := by
    intro t ht
    rcases hclass t with ⟨_, h⟩ | h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | h | ⟨_, h⟩ | h | ⟨_, h⟩ | ⟨_, h⟩ | h
    all_goals try (rw [h] at ht; dsimp at ht; omega)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  have hregH : ∀ t, 4 ≤ (liftCycFun matchA p t).val → (liftCycFun matchA p t).val < m + 4 →
      ∃ ht : 3 ≤ t.val ∧ t.val < m + 3, (liftCycFun matchA p t).val = (p ⟨t.val - 3, by omega⟩).val + 4 := by
    intro t ht1 ht2
    rcases hclass t with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨ht, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
    · rw [h] at ht2; dsimp at ht2; omega
    · rw [h] at ht1; omega
    · rw [h] at ht2; dsimp at ht2; omega
    · exact ⟨ht, by rw [h]⟩
    · rw [h] at ht2; dsimp at ht2; omega
    · rw [h] at ht1; omega
    · rw [h] at ht2; dsimp at ht2; omega
    · rw [h] at ht1; omega
    · rw [h] at ht2; dsimp at ht2; omega
    · rw [h] at ht2; dsimp at ht2; omega
    · rw [h] at ht1; omega
  have hregCU : ∀ t, m + 4 ≤ (liftCycFun matchA p t).val →
      (t.val = 2 ∧ (liftCycFun matchA p t).val = m + 4) ∨
      (t.val = m + 3 ∧ (liftCycFun matchA p t).val = m + 5) ∨
      (t.val = m + 7 ∧ (liftCycFun matchA p t).val = m + 6) ∨
      (t.val = m + 8 ∧ (liftCycFun matchA p t).val = m + 7) ∨
      (t.val = 0 ∧ (liftCycFun matchA p t).val = m + 8) ∨
      (t.val = m + 5 ∧ (liftCycFun matchA p t).val = m + 9) := by
    intro t ht
    rcases hclass t with ⟨h0, h⟩ | ⟨_, h⟩ | ⟨h2, h⟩ | ⟨_, h⟩ | ⟨h4, h⟩ | ⟨_, h⟩ | ⟨h6, h⟩ | ⟨_, h⟩ | ⟨h8, h⟩ | ⟨h9, h⟩ | ⟨_, h⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, by rw [h]⟩))))
    · rw [h] at ht; omega
    · exact Or.inl ⟨h2, by rw [h]⟩
    · rw [h] at ht; have := (p ⟨t.val - 3, by omega⟩).isLt; dsimp at ht; omega
    · exact Or.inr (Or.inl ⟨h4, by rw [h]⟩)
    · rw [h] at ht; omega
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h6, by rw [h]⟩))))
    · rw [h] at ht; omega
    · exact Or.inr (Or.inr (Or.inl ⟨h8, by rw [h]⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h9, by rw [h]⟩)))
    · rw [h] at ht; omega
  intro t₁ t₂ heq
  have hval := congrArg Fin.val heq
  by_cases hA : (liftCycFun matchA p t₁).val < 4
  · have h1 := hregA t₁ hA
    have h2 := hregA t₂ (hval ▸ hA)
    rcases h1 with ⟨ht1, hc1⟩ | ⟨ht1, hc1⟩ | ⟨ht1, hc1⟩ | ⟨ht1, hc1⟩ <;>
      rcases h2 with ⟨ht2, hc2⟩ | ⟨ht2, hc2⟩ | ⟨ht2, hc2⟩ | ⟨ht2, hc2⟩ <;>
      first
      | (ext; omega)
      | (have h := hma_inj (hc1.symm.trans (heq.trans hc2)); simp at h)
  · by_cases hH : (liftCycFun matchA p t₁).val < m + 4
    · obtain ⟨⟨ha1, hb1⟩, hp1⟩ := hregH t₁ (by omega) hH
      obtain ⟨⟨ha2, hb2⟩, hp2⟩ := hregH t₂ (by omega) (hval ▸ hH)
      have hpeq : p ⟨t₁.val - 3, by omega⟩ = p ⟨t₂.val - 3, by omega⟩ := by ext; omega
      have hv := congrArg Fin.val (p.injective hpeq)
      dsimp at hv; ext; omega
    · have h1 := hregCU t₁ (by omega)
      have h2 := hregCU t₂ (by omega)
      rcases h1 with ⟨ht1, hv1⟩ | ⟨ht1, hv1⟩ | ⟨ht1, hv1⟩ | ⟨ht1, hv1⟩ | ⟨ht1, hv1⟩ | ⟨ht1, hv1⟩ <;>
        rcases h2 with ⟨ht2, hv2⟩ | ⟨ht2, hv2⟩ | ⟨ht2, hv2⟩ | ⟨ht2, hv2⟩ | ⟨ht2, hv2⟩ | ⟨ht2, hv2⟩ <;>
        (ext; omega)

private lemma liftSeq_forcibly_hamiltonian {m : ℕ} (hm : 4 ≤ m) (s : Fin m → ℕ)
    (hG : IsGraphical s) (hchv : SatisfiesChvatal s)
    (G : SimpleGraph (Fin (m + 10))) (hR : IsRealization (liftSeq s) G) :
    G.IsHamiltonian := by
  obtain ⟨σ, hσ⟩ := hR
  suffices hrel : (permGraph G σ).IsHamiltonian from isHamiltonian_of_iso (permIso G σ) hrel
  set Γ := permGraph G σ
  have hdeg : ∀ k : Fin (m + 10), Γ.degree k = liftSeq s k := fun k => by
    rw [permGraph_degree, hσ]
  let A : Finset (Fin (m + 10)) := Finset.univ.filter (fun k => k.val < 4)
  let Hset : Finset (Fin (m + 10)) := Finset.univ.filter (fun k => 4 ≤ k.val ∧ k.val < m + 4)
  let C : Finset (Fin (m + 10)) := Finset.univ.filter (fun k => m + 4 ≤ k.val ∧ k.val < m + 8)
  let U : Finset (Fin (m + 10)) := Finset.univ.filter (fun k => m + 8 ≤ k.val)
  have hU_adj : ∀ u ∈ U, ∀ x : Fin (m + 10), x ≠ u → Γ.Adj u x := by
    intro u hu x hxu
    have hdu : Γ.degree u = m + 9 := by
      have hu8 := (Finset.mem_filter.mp hu).2
      rw [hdeg u]; simp only [liftSeq, show ¬ u.val < 4 by omega,
        show ¬ u.val < m + 4 by omega, show ¬ u.val < m + 8 by omega, ↓reduceDIte]
    have hsub : Γ.neighborFinset u ⊆ ({u}ᶜ : Finset (Fin (m + 10))) := by
      intro w hw
      rw [Finset.mem_compl, Finset.mem_singleton]
      exact (Γ.ne_of_adj ((Γ.mem_neighborFinset _ _).mp hw)).symm
    have heq := Finset.eq_of_subset_of_card_le hsub (by
      rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_compl, Finset.card_singleton,
        Fintype.card_fin]
      omega)
    have hxmem : x ∈ Γ.neighborFinset u := by
      rw [heq, Finset.mem_compl, Finset.mem_singleton]; exact hxu
    exact (Γ.mem_neighborFinset _ _).mp hxmem
  have hAcard : A.card = 4 := by
    have hbij : A.card = (Finset.univ : Finset (Fin 4)).card :=
      Finset.card_bij (fun k hk => ⟨k.val, (Finset.mem_filter.mp hk).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => by ext; exact Fin.mk.inj h)
        (fun j _ => ⟨⟨j.val, by have := j.isLt; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, by ext; rfl⟩)
    simpa [Fintype.card_fin] using hbij
  have hCcard : C.card = 4 := by
    have hbij : C.card = (Finset.univ : Finset (Fin 4)).card :=
      Finset.card_bij (fun k hk => ⟨k.val - (m + 4), by have := (Finset.mem_filter.mp hk).2; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun k₁ hk₁ k₂ hk₂ h => by
          have h1 := (Finset.mem_filter.mp hk₁).2
          have h2 := (Finset.mem_filter.mp hk₂).2
          have hv := Fin.mk.inj h; ext; omega)
        (fun j _ => ⟨⟨m + 4 + j.val, by have := j.isLt; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; have := j.isLt; omega⟩, by ext; dsimp; omega⟩)
    simpa [Fintype.card_fin] using hbij
  have hUcard : U.card = 2 := by
    have hbij : U.card = (Finset.univ : Finset (Fin 2)).card :=
      Finset.card_bij (fun k hk => ⟨k.val - (m + 8), by have := (Finset.mem_filter.mp hk).2; have := k.isLt; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun k₁ hk₁ k₂ hk₂ h => by
          have h1 := (Finset.mem_filter.mp hk₁).2
          have h2 := (Finset.mem_filter.mp hk₂).2
          have hv := Fin.mk.inj h; ext; omega)
        (fun j _ => ⟨⟨m + 8 + j.val, by have := j.isLt; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; have := j.isLt; omega⟩, by ext; dsimp; omega⟩)
    simpa [Fintype.card_fin] using hbij
  have hC_ge1 : ∀ c ∈ C, 1 ≤ (Γ.neighborFinset c ∩ A).card := by
    intro c hc
    have hcf := (Finset.mem_filter.mp hc).2
    have hdc : Γ.degree c = m + 6 := by
      rw [hdeg c]; simp only [liftSeq, show ¬ c.val < 4 by omega,
        show ¬ c.val < m + 4 by omega, hcf.2, ↓reduceDIte]
    have hsub : Γ.neighborFinset c ⊆ (Γ.neighborFinset c ∩ A) ∪ (Aᶜ.erase c) := by
      intro x hx
      by_cases hxA : x ∈ A
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, hxA⟩)
      · refine Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨?_, Finset.mem_compl.mpr hxA⟩)
        exact (Γ.ne_of_adj ((Γ.mem_neighborFinset _ _).mp hx)).symm
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [SimpleGraph.card_neighborFinset_eq_degree, hdc] at hle
    have hcAc : c ∈ Aᶜ := by
      rw [Finset.mem_compl]; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hcard_er : (Aᶜ.erase c).card = m + 5 := by
      rw [Finset.card_erase_of_mem hcAc, Finset.card_compl, hAcard, Fintype.card_fin]; omega
    omega
  have hA_le1 : ∀ a ∈ A, (Γ.neighborFinset a \ U).card = 1 := by
    intro a ha
    have haf := (Finset.mem_filter.mp ha).2
    have hda : Γ.degree a = 3 := by
      rw [hdeg a]; simp only [liftSeq, haf, ↓reduceDIte]
    have hUsub : U ⊆ Γ.neighborFinset a := by
      intro u hu
      have huf := (Finset.mem_filter.mp hu).2
      exact (Γ.mem_neighborFinset _ _).mpr (hU_adj u hu a (by
        intro h; have := congrArg Fin.val h; omega)).symm
    rw [Finset.card_sdiff_of_subset hUsub, SimpleGraph.card_neighborFinset_eq_degree, hda, hUcard]
  have hA_C_le1 : ∀ a ∈ A, (Γ.neighborFinset a ∩ C).card ≤ 1 := by
    intro a ha
    have hsub : Γ.neighborFinset a ∩ C ⊆ Γ.neighborFinset a \ U := by
      intro x hx
      rw [Finset.mem_inter] at hx
      rw [Finset.mem_sdiff]
      refine ⟨hx.1, ?_⟩
      have hxf := (Finset.mem_filter.mp hx.2).2
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    exact (Finset.card_le_card hsub).trans (hA_le1 a ha).le
  have hdouble : ∑ c ∈ C, (Γ.neighborFinset c ∩ A).card =
      ∑ a ∈ A, (Γ.neighborFinset a ∩ C).card := by
    simp_rw [Finset.card_eq_sum_ones]
    have h1 : ∀ c ∈ C, ∑ _x ∈ Γ.neighborFinset c ∩ A, (1 : ℕ) =
        ∑ a ∈ A, if Γ.Adj c a then 1 else 0 := by
      intro c _
      rw [← Finset.sum_filter]
      congr 1; ext a; simp [SimpleGraph.mem_neighborFinset, and_comm]
    have h2 : ∀ a ∈ A, ∑ _x ∈ Γ.neighborFinset a ∩ C, (1 : ℕ) =
        ∑ c ∈ C, if Γ.Adj c a then 1 else 0 := by
      intro a _
      rw [← Finset.sum_filter]
      congr 1; ext c; simp [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm, and_comm]
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_comm]
  have hsum_ge : 4 ≤ ∑ c ∈ C, (Γ.neighborFinset c ∩ A).card := by
    calc
      4 = ∑ _c ∈ C, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one, hCcard]
      _ ≤ ∑ c ∈ C, (Γ.neighborFinset c ∩ A).card := Finset.sum_le_sum hC_ge1
  have hsum_le : ∑ a ∈ A, (Γ.neighborFinset a ∩ C).card ≤ 4 := by
    calc
      ∑ a ∈ A, (Γ.neighborFinset a ∩ C).card ≤ ∑ _a ∈ A, 1 := Finset.sum_le_sum hA_C_le1
      _ = 4 := by rw [Finset.sum_const, smul_eq_mul, mul_one, hAcard]
  have hC_eq1 : ∀ c ∈ C, (Γ.neighborFinset c ∩ A).card = 1 := by
    intro c hc
    by_contra hne
    have hgt : 2 ≤ (Γ.neighborFinset c ∩ A).card := by have := hC_ge1 c hc; omega
    have hlt : ∑ x ∈ C, (1 : ℕ) < ∑ x ∈ C, (Γ.neighborFinset x ∩ A).card :=
      Finset.sum_lt_sum hC_ge1 ⟨c, hc, by omega⟩
    rw [Finset.sum_const, smul_eq_mul, mul_one, hCcard] at hlt
    omega
  have hA_C_eq1 : ∀ a ∈ A, (Γ.neighborFinset a ∩ C).card = 1 := by
    intro a ha
    by_contra hne
    have hlt0 : (Γ.neighborFinset a ∩ C).card < 1 := by have := hA_C_le1 a ha; omega
    have hlt : ∑ x ∈ A, (Γ.neighborFinset x ∩ C).card < ∑ x ∈ A, (1 : ℕ) :=
      Finset.sum_lt_sum hA_C_le1 ⟨a, ha, hlt0⟩
    rw [Finset.sum_const, smul_eq_mul, mul_one, hAcard] at hlt
    omega
  have hC_all : ∀ c ∈ C, ∀ x : Fin (m + 10), 4 ≤ x.val → x ≠ c → Γ.Adj c x := by
    intro c hc x hx4 hxc
    have hcf := (Finset.mem_filter.mp hc).2
    have hdc : Γ.degree c = m + 6 := by
      rw [hdeg c]; simp only [liftSeq, show ¬ c.val < 4 by omega,
        show ¬ c.val < m + 4 by omega, hcf.2, ↓reduceDIte]
    have hsub : Γ.neighborFinset c \ A ⊆ Aᶜ.erase c := by
      intro w hw
      rw [Finset.mem_sdiff] at hw
      exact Finset.mem_erase.mpr ⟨(Γ.ne_of_adj ((Γ.mem_neighborFinset _ _).mp hw.1)).symm,
        Finset.mem_compl.mpr hw.2⟩
    have hcAc : c ∈ Aᶜ := by
      rw [Finset.mem_compl]; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hcard_er : (Aᶜ.erase c).card = m + 5 := by
      rw [Finset.card_erase_of_mem hcAc, Finset.card_compl, hAcard, Fintype.card_fin]; omega
    have hcard_sd : (Γ.neighborFinset c \ A).card = m + 5 := by
      have h1 := Finset.card_sdiff_add_card_inter (Γ.neighborFinset c) A
      rw [SimpleGraph.card_neighborFinset_eq_degree, hdc, hC_eq1 c hc] at h1
      omega
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hxmem : x ∈ Γ.neighborFinset c \ A := by
      rw [heq]
      refine Finset.mem_erase.mpr ⟨hxc, Finset.mem_compl.mpr ?_⟩
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    exact (Γ.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp hxmem).1
  have hA_no_H : ∀ a ∈ A, ∀ x ∈ Hset, ¬ Γ.Adj a x := by
    intro a ha x hx hadj
    have hsub : Γ.neighborFinset a ∩ C ⊆ Γ.neighborFinset a \ U := by
      intro w hw
      rw [Finset.mem_inter] at hw
      rw [Finset.mem_sdiff]
      refine ⟨hw.1, ?_⟩
      have hwf := (Finset.mem_filter.mp hw.2).2
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hA_le1 a ha, hA_C_eq1 a ha])
    have hx_in : x ∈ Γ.neighborFinset a \ U := by
      rw [Finset.mem_sdiff]
      refine ⟨(Γ.mem_neighborFinset _ _).mpr hadj, ?_⟩
      have hxf := (Finset.mem_filter.mp hx).2
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [← heq, Finset.mem_inter] at hx_in
    have hxf := (Finset.mem_filter.mp hx).2
    have hxc := (Finset.mem_filter.mp hx_in.2).2
    omega
  have hc_mem (r : Fin 4) : (⟨m + 4 + r.val, by have := r.isLt; omega⟩ : Fin (m + 10)) ∈ C :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; have := r.isLt; omega⟩
  have hex_a (r : Fin 4) :
      ∃ a : Fin (m + 10), a ∈ A ∧ Γ.Adj ⟨m + 4 + r.val, by have := r.isLt; omega⟩ a := by
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < (Γ.neighborFinset ⟨m + 4 + r.val, by have := r.isLt; omega⟩ ∩ A).card by
      rw [hC_eq1 _ (hc_mem r)]; omega)
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at ha
    exact ⟨a, ha.2, ha.1⟩
  choose matchA hmatchA_mem hmatchA_adj using hex_a
  have hmatchA_inj : Function.Injective matchA := by
    intro r₁ r₂ heq
    by_contra hne
    have hr1 := r₁.isLt; have hr2 := r₂.isLt
    have hc12 : (⟨m + 4 + r₁.val, by omega⟩ : Fin (m + 10)) ≠ ⟨m + 4 + r₂.val, by omega⟩ := by
      intro h; have hv := congrArg Fin.val h; dsimp at hv; exact hne (by ext; omega)
    have hsub : ({⟨m + 4 + r₁.val, by omega⟩, ⟨m + 4 + r₂.val, by omega⟩} : Finset (Fin (m + 10))) ⊆
        Γ.neighborFinset (matchA r₁) ∩ C := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨(Γ.mem_neighborFinset _ _).mpr (hmatchA_adj r₁).symm, hc_mem r₁⟩
      · exact Finset.mem_inter.mpr ⟨(Γ.mem_neighborFinset _ _).mpr (heq ▸ (hmatchA_adj r₂).symm), hc_mem r₂⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_pair hc12, hA_C_eq1 _ (hmatchA_mem r₁)] at this
    omega
  let ΓH : SimpleGraph (Fin m) :=
    { Adj := fun i j => Γ.Adj ⟨i.val + 4, by have := i.isLt; omega⟩ ⟨j.val + 4, by have := j.isLt; omega⟩
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun i h => Γ.loopless.irrefl _ h⟩ }
  have hΓH_deg : ∀ j : Fin m, ΓH.degree j = s j := by
    intro j
    have hjL := j.isLt
    let v : Fin (m + 10) := ⟨j.val + 4, by omega⟩
    have hvH : v ∈ Hset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [v]; omega⟩
    let CU : Finset (Fin (m + 10)) := Finset.univ.filter (fun x => m + 4 ≤ x.val)
    let Hin : Finset (Fin (m + 10)) := (ΓH.neighborFinset j).image (fun i => ⟨i.val + 4, by have := i.isLt; omega⟩)
    have hset : Γ.neighborFinset v = Hin ∪ CU := by
      ext x
      have hxL := x.isLt
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and, Hin, CU]
      constructor
      · intro hadj
        by_cases hx1 : x.val < 4
        · exact absurd hadj.symm (hA_no_H x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1⟩) v hvH)
        · by_cases hx2 : x.val < m + 4
          · left
            refine ⟨⟨x.val - 4, by omega⟩, ?_, by ext; dsimp; omega⟩
            change Γ.Adj ⟨j.val + 4, by omega⟩ ⟨x.val - 4 + 4, by omega⟩
            have hx_eq : (⟨x.val - 4 + 4, by omega⟩ : Fin (m + 10)) = x := by ext; dsimp; omega
            rw [hx_eq]; exact hadj
          · right; omega
      · rintro (⟨i, hi, rfl⟩ | hx)
        · exact hi
        · by_cases hx8 : m + 8 ≤ x.val
          · exact (hU_adj x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx8⟩) v (by
              intro h; have := congrArg Fin.val h; dsimp [v] at this; omega)).symm
          · exact (hC_all x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, by omega⟩) v
              (by dsimp [v]; omega) (by intro h; have := congrArg Fin.val h; dsimp [v] at this; omega)).symm
    have hdisj : Disjoint Hin CU := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx1
      have h1 : m + 4 ≤ i.val + 4 := (Finset.mem_filter.mp hx2).2
      have := i.isLt; omega
    have hHcard : Hin.card = ΓH.degree j := by
      rw [Finset.card_image_of_injective _ (fun a b h => by
        have := congrArg Fin.val h; dsimp at this; ext; omega),
        SimpleGraph.card_neighborFinset_eq_degree]
    have hCUcard : CU.card = 6 := by
      have hbij : CU.card = (Finset.univ : Finset (Fin 6)).card :=
        Finset.card_bij (fun x hx => ⟨x.val - (m + 4), by have := (Finset.mem_filter.mp hx).2; have := x.isLt; omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun x₁ hx₁ x₂ hx₂ h => by
            have h1 := (Finset.mem_filter.mp hx₁).2
            have h2 := (Finset.mem_filter.mp hx₂).2
            have hv := Fin.mk.inj h; ext; omega)
          (fun r _ => ⟨⟨m + 4 + r.val, by have := r.isLt; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by ext; dsimp; omega⟩)
      simpa [Fintype.card_fin] using hbij
    have hdv : Γ.degree v = s j + 6 := by
      rw [hdeg v]
      simp only [liftSeq, v, show ¬ (j.val + 4 < 4) by omega, show j.val + 4 < m + 4 by omega, ↓reduceDIte]
      have hidx : (⟨j.val + 4 - 4, by omega⟩ : Fin m) = j := by ext; dsimp; omega
      rw [hidx]
    have := congrArg Finset.card hset
    rw [SimpleGraph.card_neighborFinset_eq_degree, hdv, Finset.card_union_of_disjoint hdisj,
      hHcard, hCUcard] at this
    omega
  have hΓH_ham : ΓH.IsHamiltonian :=
    chvatal_hamiltonian (by omega) s hG.1 hchv ΓH ⟨Equiv.refl _, hΓH_deg⟩
  obtain ⟨p, _, hp_adj, _⟩ := exists_cycle_equiv_of_isHamiltonian (by omega) hΓH_ham ⟨0, by omega⟩
  have hma_lt : ∀ r : Fin 4, (matchA r).val < 4 := fun r =>
    (Finset.mem_filter.mp (hmatchA_mem r)).2
  let cycFun := liftCycFun matchA p
  have hcyc_inj : Function.Injective cycFun := liftCycFun_injective hm matchA hma_lt hmatchA_inj p
  have heqs := liftCycFun_eq_of_val hm matchA p
  let cycEquiv : Fin (m + 10) ≃ Fin (m + 10) :=
    Equiv.ofBijective cycFun ((Fintype.bijective_iff_injective_and_card cycFun).mpr ⟨hcyc_inj, rfl⟩)
  have hu1_mem : (⟨m + 8, by omega⟩ : Fin (m + 10)) ∈ U :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
  have hu2_mem : (⟨m + 9, by omega⟩ : Fin (m + 10)) ∈ U :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
  refine isHamiltonian_of_cycle_equiv (by omega) cycEquiv ?_ ?_
  · intro j hj
    change Γ.Adj (liftCycFun matchA p ⟨j, by omega⟩) (liftCycFun matchA p ⟨j + 1, hj⟩)
    by_cases h0 : j = 0
    · subst h0
      rw [show liftCycFun matchA p ⟨0, by omega⟩ = ⟨m + 8, by omega⟩ from heqs.1,
        show liftCycFun matchA p ⟨0 + 1, hj⟩ = matchA 0 from heqs.2.1]
      exact hU_adj _ hu1_mem _ (by intro h; have hv := congrArg Fin.val h; dsimp at hv; have := hma_lt 0; omega)
    by_cases h1 : j = 1
    · subst h1
      rw [show liftCycFun matchA p ⟨1, by omega⟩ = matchA 0 from heqs.2.1,
        show liftCycFun matchA p ⟨1 + 1, hj⟩ = ⟨m + 4, by omega⟩ from heqs.2.2.1]
      exact (hmatchA_adj 0).symm
    by_cases h2 : j = 2
    · subst h2
      rw [show liftCycFun matchA p ⟨2, by omega⟩ = ⟨m + 4, by omega⟩ from heqs.2.2.1,
        show liftCycFun matchA p ⟨2 + 1, hj⟩ = ⟨(p ⟨3 - 3, by omega⟩).val + 4, by omega⟩ from
          heqs.2.2.2.1 3 (by omega) (by omega)]
      exact hC_all _ (hc_mem 0) _ (by dsimp; omega)
        (by intro h; have hv := congrArg Fin.val h; dsimp at hv; have := (p ⟨3 - 3, by omega⟩).isLt; omega)
    by_cases h3 : j + 1 < m + 3
    · rw [heqs.2.2.2.1 j (by omega) (by omega), heqs.2.2.2.1 (j + 1) (by omega) h3]
      have hstep := hp_adj (j - 3) (by omega)
      have hidx : (⟨j - 3 + 1, by omega⟩ : Fin m) = ⟨j + 1 - 3, by omega⟩ := by ext; dsimp; omega
      rw [hidx] at hstep
      exact hstep
    by_cases h3' : j = m + 2
    · subst h3'
      rw [heqs.2.2.2.1 (m + 2) (by omega) (by omega),
        show liftCycFun matchA p ⟨m + 2 + 1, hj⟩ = ⟨m + 5, by omega⟩ from heqs.2.2.2.2.1]
      exact (hC_all _ (hc_mem 1) _ (by dsimp; omega)
        (by intro h; have hv := congrArg Fin.val h; dsimp at hv; have := (p ⟨m + 2 - 3, by omega⟩).isLt; omega)).symm
    by_cases h4 : j = m + 3
    · subst h4
      rw [show liftCycFun matchA p ⟨m + 3, by omega⟩ = ⟨m + 5, by omega⟩ from heqs.2.2.2.2.1,
        show liftCycFun matchA p ⟨m + 3 + 1, hj⟩ = matchA 1 from heqs.2.2.2.2.2.1]
      exact hmatchA_adj 1
    by_cases h5 : j = m + 4
    · subst h5
      rw [show liftCycFun matchA p ⟨m + 4, by omega⟩ = matchA 1 from heqs.2.2.2.2.2.1,
        show liftCycFun matchA p ⟨m + 4 + 1, hj⟩ = ⟨m + 9, by omega⟩ from heqs.2.2.2.2.2.2.1]
      exact (hU_adj _ hu2_mem _ (by intro h; have hv := congrArg Fin.val h; dsimp at hv; have := hma_lt 1; omega)).symm
    by_cases h6 : j = m + 5
    · subst h6
      rw [show liftCycFun matchA p ⟨m + 5, by omega⟩ = ⟨m + 9, by omega⟩ from heqs.2.2.2.2.2.2.1,
        show liftCycFun matchA p ⟨m + 5 + 1, hj⟩ = matchA 2 from heqs.2.2.2.2.2.2.2.1]
      exact hU_adj _ hu2_mem _ (by intro h; have hv := congrArg Fin.val h; dsimp at hv; have := hma_lt 2; omega)
    by_cases h7 : j = m + 6
    · subst h7
      rw [show liftCycFun matchA p ⟨m + 6, by omega⟩ = matchA 2 from heqs.2.2.2.2.2.2.2.1,
        show liftCycFun matchA p ⟨m + 6 + 1, hj⟩ = ⟨m + 6, by omega⟩ from heqs.2.2.2.2.2.2.2.2.1]
      exact (hmatchA_adj 2).symm
    by_cases h8 : j = m + 7
    · subst h8
      rw [show liftCycFun matchA p ⟨m + 7, by omega⟩ = ⟨m + 6, by omega⟩ from heqs.2.2.2.2.2.2.2.2.1,
        show liftCycFun matchA p ⟨m + 7 + 1, hj⟩ = ⟨m + 7, by omega⟩ from heqs.2.2.2.2.2.2.2.2.2.1]
      exact hC_all _ (hc_mem 2) _ (by dsimp; omega)
        (by intro h; have hv := congrArg Fin.val h; dsimp at hv; omega)
    · have h9 : j = m + 8 := by omega
      subst h9
      rw [show liftCycFun matchA p ⟨m + 8, by omega⟩ = ⟨m + 7, by omega⟩ from heqs.2.2.2.2.2.2.2.2.2.1,
        show liftCycFun matchA p ⟨m + 8 + 1, hj⟩ = matchA 3 from heqs.2.2.2.2.2.2.2.2.2.2]
      exact hmatchA_adj 3
  · change Γ.Adj (liftCycFun matchA p ⟨m + 10 - 1, by omega⟩) (liftCycFun matchA p ⟨0, by omega⟩)
    rw [show liftCycFun matchA p ⟨m + 10 - 1, by omega⟩ = matchA 3 from heqs.2.2.2.2.2.2.2.2.2.2,
      show liftCycFun matchA p ⟨0, by omega⟩ = ⟨m + 8, by omega⟩ from heqs.1]
    exact (hU_adj _ hu1_mem _ (by intro h; have hv := congrArg Fin.val h; dsimp at hv; have := hma_lt 3; omega)).symm

private lemma b_le_aHamiltonian_shift {m : ℕ} (hm : 4 ≤ m) :
    b m ≤ aHamiltonian (m + 10) := by
  unfold b aHamiltonian
  rw [← Set.ncard_image_of_injective _ (liftSeq_injective m)]
  refine Set.ncard_le_ncard ?_ ((finite_isGraphical (m + 10)).subset fun _ h => h.1)
  rintro _ ⟨s, ⟨hGs, hchvs⟩, rfl⟩
  refine ⟨⟨liftSeq_monotone hm s hGs hchvs, ?_⟩, liftSeq_not_chvatal hm s,
    liftSeq_forcibly_hamiltonian hm s hGs hchvs⟩
  obtain ⟨_, H, σ, hσ⟩ := hGs
  refine ⟨liftGraph (permGraph H σ), Equiv.refl _, fun k => ?_⟩
  exact liftGraph_degree (permGraph H σ) s (fun j => by rw [permGraph_degree, hσ]) k

/-! Section 5: Elementary bounds `1 ≤ b m ≤ 4 ^ m` -/

private lemma strictMono_eq_of_range_eq {m N : ℕ} {f g : Fin m → Fin N}
    (hf : StrictMono f) (hg : StrictMono g) (hr : Set.range f = Set.range g) : f = g := by
  have hrec : ∀ k : ℕ, (hk : k < m) → f ⟨k, hk⟩ = g ⟨k, hk⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      have hfg : f ⟨k, hk⟩ ∈ Set.range g := by rw [← hr]; exact ⟨⟨k, hk⟩, rfl⟩
      obtain ⟨j, hj⟩ := hfg
      have hgf : g ⟨k, hk⟩ ∈ Set.range f := by rw [hr]; exact ⟨⟨k, hk⟩, rfl⟩
      obtain ⟨i, hi⟩ := hgf
      by_cases hjk : j.val < k
      · have heq := ih j.val hjk j.isLt
        have hlt : f j < f ⟨k, hk⟩ := hf (show j < ⟨k, hk⟩ from hjk)
        rw [← hj, ← heq] at hlt
        exact absurd hlt (lt_irrefl _)
      by_cases hik : i.val < k
      · have heq := ih i.val hik i.isLt
        have hlt : g i < g ⟨k, hk⟩ := hg (show i < ⟨k, hk⟩ from hik)
        rw [← hi, heq] at hlt
        exact absurd hlt (lt_irrefl _)
      have hle1 : g ⟨k, hk⟩ ≤ f ⟨k, hk⟩ := by
        rw [← hj]; exact hg.monotone (show (⟨k, hk⟩ : Fin m) ≤ j by change k ≤ j.val; omega)
      have hle2 : f ⟨k, hk⟩ ≤ g ⟨k, hk⟩ := by
        rw [← hi]; exact hf.monotone (show (⟨k, hk⟩ : Fin m) ≤ i by change k ≤ i.val; omega)
      exact le_antisymm hle2 hle1
  funext i
  exact hrec i.val i.isLt

private lemma b_pos {m : ℕ} (hm : 4 ≤ m) : 1 ≤ b m := by
  unfold b
  have hmem : (fun _ : Fin m => m - 1) ∈ { d : Fin m → ℕ | IsGraphical d ∧ SatisfiesChvatal d } := by
    refine ⟨⟨fun _ _ _ => le_rfl, ⊤, Equiv.refl _, fun i => ?_⟩, fun i hi1 hi2 _ => by dsimp; omega⟩
    have hdeg : (⊤ : SimpleGraph (Fin m)).degree i = m - 1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hset : (⊤ : SimpleGraph (Fin m)).neighborFinset i = ({i}ᶜ : Finset (Fin m)) := by
        ext x; simp [ne_comm]
      rw [hset, Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
    convert hdeg
    rfl
  have hne : ({ d : Fin m → ℕ | IsGraphical d ∧ SatisfiesChvatal d }).Nonempty := ⟨_, hmem⟩
  have hpos := (Set.ncard_pos ((finite_isGraphical m).subset fun _ h => h.1)).mpr hne
  omega

private lemma b_le_four_pow (m : ℕ) : b m ≤ 4 ^ m := by
  unfold b
  have hlt : ∀ {d : Fin m → ℕ}, IsGraphical d → ∀ i : Fin m, d i < m := by
    intro d ⟨_, G, σ, hσ⟩ i
    have := (G.degree_lt_card_verts (σ i)).trans_eq (Fintype.card_fin m)
    rwa [hσ] at this
  let enc : { d : Fin m → ℕ // IsGraphical d ∧ SatisfiesChvatal d } → Finset (Fin (2 * m)) :=
    fun ⟨d, hG, _⟩ =>
      Finset.univ.image (fun i : Fin m => ⟨d i + i.val, by have := hlt hG i; have := i.isLt; omega⟩)
  have henc_inj : Function.Injective enc := by
    rintro ⟨d₁, hG₁, hC₁⟩ ⟨d₂, hG₂, hC₂⟩ heq
    let f₁ : Fin m → Fin (2 * m) := fun i => ⟨d₁ i + i.val, by have := hlt hG₁ i; have := i.isLt; omega⟩
    let f₂ : Fin m → Fin (2 * m) := fun i => ⟨d₂ i + i.val, by have := hlt hG₂ i; have := i.isLt; omega⟩
    have hf₁ : StrictMono f₁ := fun a b hab => by
      change d₁ a + a.val < d₁ b + b.val; have := hG₁.1 hab.le; omega
    have hf₂ : StrictMono f₂ := fun a b hab => by
      change d₂ a + a.val < d₂ b + b.val; have := hG₂.1 hab.le; omega
    have hrng : Set.range f₁ = Set.range f₂ := by
      ext x
      have hx₁ : x ∈ Set.range f₁ ↔ x ∈ enc ⟨d₁, hG₁, hC₁⟩ := by
        simp [enc, f₁, Finset.mem_image]
      have hx₂ : x ∈ Set.range f₂ ↔ x ∈ enc ⟨d₂, hG₂, hC₂⟩ := by
        simp [enc, f₂, Finset.mem_image]
      rw [hx₁, hx₂, heq]
    have hfeq := strictMono_eq_of_range_eq hf₁ hf₂ hrng
    apply Subtype.ext
    funext i
    have hv := congrArg Fin.val (congrFun hfeq i)
    dsimp [f₁, f₂] at hv
    change d₁ i = d₂ i
    omega
  rw [← Nat.card_coe_set_eq]
  have hle := Nat.card_le_card_of_injective enc henc_inj
  have hpow : Nat.card (Finset (Fin (2 * m))) = 4 ^ m := by
    rw [Nat.card_eq_fintype_card, Fintype.card_finset, Fintype.card_fin, pow_mul]
    norm_num
  exact hle.trans_eq hpow

/-! Section 6: Exponential lower bound on `b (60 * k)` via 6-block Erdős-Gallai -/

private lemma sum_le_sum_top {m : ℕ} {f : Fin m → ℕ} (hf : Monotone f)
    (A : Finset (Fin m)) :
    ∑ j ∈ A, f j ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin m => m - A.card ≤ j.val), f j := by
  let T : Finset (Fin m) := Finset.univ.filter (fun j : Fin m => m - A.card ≤ j.val)
  have hAc : A.card ≤ m := (Finset.card_le_univ A).trans_eq (Fintype.card_fin m)
  have hTcard : T.card = A.card := by
    have hbij : T.card = (Finset.univ : Finset (Fin A.card)).card :=
      Finset.card_bij (fun j hj => ⟨j.val - (m - A.card), by
        have := (Finset.mem_filter.mp hj).2; have := j.isLt; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun j₁ hj₁ j₂ hj₂ h => by
          have h1 := (Finset.mem_filter.mp hj₁).2
          have h2 := (Finset.mem_filter.mp hj₂).2
          have hv := Fin.mk.inj h; ext; omega)
        (fun r _ => ⟨⟨m - A.card + r.val, by have := r.isLt; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by ext; dsimp; omega⟩)
    simpa [Fintype.card_fin] using hbij
  by_cases hA0 : A.card = 0
  · have hAemp : A = ∅ := Finset.card_eq_zero.mp hA0
    have hTemp : T = ∅ := Finset.card_eq_zero.mp (hTcard.trans hA0)
    simp [hAemp]
  let p : Fin m := ⟨m - A.card, by omega⟩
  have h1 : ∑ j ∈ A, f j = ∑ j ∈ A ∩ T, f j + ∑ j ∈ A \ T, f j := by
    rw [add_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter A T), Finset.sdiff_union_inter]
  have h2 : ∑ j ∈ T, f j = ∑ j ∈ T ∩ A, f j + ∑ j ∈ T \ A, f j := by
    rw [add_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter T A), Finset.sdiff_union_inter]
  have hcard_eq : (A \ T).card = (T \ A).card := by
    have c1 := Finset.card_sdiff_add_card_inter A T
    have c2 := Finset.card_sdiff_add_card_inter T A
    rw [Finset.inter_comm] at c2
    omega
  have hle_p : ∑ j ∈ A \ T, f j ≤ (A \ T).card * f p := by
    calc
      ∑ j ∈ A \ T, f j ≤ ∑ _j ∈ A \ T, f p := Finset.sum_le_sum fun j hj => by
        have hnotT := (Finset.mem_sdiff.mp hj).2
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnotT
        exact hf (show j ≤ p by change j.val ≤ m - A.card; omega)
      _ = (A \ T).card * f p := by rw [Finset.sum_const, smul_eq_mul]
  have hge_p : (T \ A).card * f p ≤ ∑ j ∈ T \ A, f j := by
    calc
      (T \ A).card * f p = ∑ _j ∈ T \ A, f p := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ j ∈ T \ A, f j := Finset.sum_le_sum fun j hj => by
        have hinT := (Finset.mem_sdiff.mp hj).1
        have hge := (Finset.mem_filter.mp hinT).2
        exact hf (show p ≤ j from hge)
  rw [hcard_eq] at hle_p
  rw [h1, h2, Finset.inter_comm T A]
  omega

private lemma sum_bot_le_sum {m : ℕ} {f : Fin m → ℕ} (hf : Monotone f)
    (B : Finset (Fin m)) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < B.card), f j ≤ ∑ j ∈ B, f j := by
  let L : Finset (Fin m) := Finset.univ.filter (fun j : Fin m => j.val < B.card)
  have hBc : B.card ≤ m := (Finset.card_le_univ B).trans_eq (Fintype.card_fin m)
  have hLcard : L.card = B.card := by
    have hbij : L.card = (Finset.univ : Finset (Fin B.card)).card :=
      Finset.card_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => by ext; exact Fin.mk.inj h)
        (fun r _ => ⟨⟨r.val, by have := r.isLt; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩, by ext; rfl⟩)
    simpa [Fintype.card_fin] using hbij
  by_cases hBm : B.card = m
  · have hBuniv : B = Finset.univ := Finset.eq_univ_of_card B (by rw [Fintype.card_fin]; exact hBm)
    have hLuniv : L = Finset.univ := Finset.eq_univ_of_card L (by rw [Fintype.card_fin]; omega)
    simp [hBuniv]
  let p : Fin m := ⟨B.card, by omega⟩
  have h1 : ∑ j ∈ L, f j = ∑ j ∈ L ∩ B, f j + ∑ j ∈ L \ B, f j := by
    rw [add_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter L B), Finset.sdiff_union_inter]
  have h2 : ∑ j ∈ B, f j = ∑ j ∈ B ∩ L, f j + ∑ j ∈ B \ L, f j := by
    rw [add_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter B L), Finset.sdiff_union_inter]
  have hcard_eq : (L \ B).card = (B \ L).card := by
    have c1 := Finset.card_sdiff_add_card_inter L B
    have c2 := Finset.card_sdiff_add_card_inter B L
    rw [Finset.inter_comm] at c2
    omega
  have hle_p : ∑ j ∈ L \ B, f j ≤ (L \ B).card * f p := by
    calc
      ∑ j ∈ L \ B, f j ≤ ∑ _j ∈ L \ B, f p := Finset.sum_le_sum fun j hj => by
        have hinL := (Finset.mem_sdiff.mp hj).1
        have hlt := (Finset.mem_filter.mp hinL).2
        exact hf (show j ≤ p by change j.val ≤ B.card; omega)
      _ = (L \ B).card * f p := by rw [Finset.sum_const, smul_eq_mul]
  have hge_p : (B \ L).card * f p ≤ ∑ j ∈ B \ L, f j := by
    calc
      (B \ L).card * f p = ∑ _j ∈ B \ L, f p := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ j ∈ B \ L, f j := Finset.sum_le_sum fun j hj => by
        have hnotL := (Finset.mem_sdiff.mp hj).2
        simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnotL
        exact hf (show p ≤ j from hnotL)
  rw [hcard_eq] at hle_p
  rw [h1, h2, Finset.inter_comm B L]
  omega

private def blkLo (k : ℕ) (j : ℕ) : ℕ := (14 + 7 * (j / (10 * k))) * k
private def blkHi (k : ℕ) (j : ℕ) : ℕ := (21 + 7 * (j / (10 * k))) * k

private def InSixBlock (k : ℕ) (d : Fin (60 * k) → ℕ) : Prop :=
  Monotone d ∧ Even (∑ j, d j) ∧
  (∀ j : Fin (60 * k), blkLo k j.val ≤ d j) ∧
  (∀ j : Fin (60 * k), d j ≤ blkHi k j.val + if j.val = 60 * k - 1 then 1 else 0)

private lemma sixBlock_satisfiesChvatal {k : ℕ} (hk : 1 ≤ k) {d : Fin (60 * k) → ℕ}
    (hB : InSixBlock k d) : SatisfiesChvatal d := by
  intro i hi1 hi2 hdi
  have hlo1 := hB.2.2.1 ⟨i - 1, by omega⟩
  have hlo2 := hB.2.2.1 ⟨60 * k - i - 1, by omega⟩
  simp only [blkLo] at hlo1 hlo2
  by_cases hc1 : i - 1 < 10 * k
  · have : (i - 1) / (10 * k) = 0 := Nat.div_eq_of_lt hc1
    rw [this] at hlo1; omega
  by_cases hc2 : i - 1 < 20 * k
  · have : (i - 1) / (10 * k) = 1 := by
      rw [Nat.div_eq_iff (by omega)]; omega
    rw [this] at hlo1; omega
  by_cases hc3 : i < 28 * k
  · have : (i - 1) / (10 * k) = 2 := by
      rw [Nat.div_eq_iff (by omega)]; omega
    rw [this] at hlo1; omega
  · have hdiv2 : 3 ≤ (60 * k - i - 1) / (10 * k) := by
      rw [Nat.le_div_iff_mul_le (by omega)]; omega
    have : 35 * k ≤ (14 + 7 * ((60 * k - i - 1) / (10 * k))) * k := by
      have h1 : 35 ≤ 14 + 7 * ((60 * k - i - 1) / (10 * k)) := by omega
      exact Nat.mul_le_mul_right k h1
    omega

private lemma card_filter_Ico_fin {m a b : ℕ} (hab : a ≤ b) (hbm : b ≤ m) :
    (Finset.univ.filter (fun j : Fin m => a ≤ j.val ∧ j.val < b)).card = b - a := by
  have hbij : (Finset.univ.filter (fun j : Fin m => a ≤ j.val ∧ j.val < b)).card =
      (Finset.univ : Finset (Fin (b - a))).card :=
    Finset.card_bij (fun j hj => ⟨j.val - a, by have := (Finset.mem_filter.mp hj).2; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun j₁ hj₁ j₂ hj₂ h => by
        have h1 := (Finset.mem_filter.mp hj₁).2
        have h2 := (Finset.mem_filter.mp hj₂).2
        have hv := Fin.mk.inj h; ext; omega)
      (fun r _ => ⟨⟨a + r.val, by have := r.isLt; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; have := r.isLt; omega⟩, by ext; dsimp; omega⟩)
  simpa [Fintype.card_fin] using hbij

private lemma sum_filter_split_Ico {m a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (f : Fin m → ℕ) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin m => a ≤ j.val ∧ j.val < c), f j =
      (∑ j ∈ Finset.univ.filter (fun j : Fin m => a ≤ j.val ∧ j.val < b), f j) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin m => b ≤ j.val ∧ j.val < c), f j) := by
  rw [← Finset.sum_union]
  · congr 1; ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  · rw [Finset.disjoint_left]
    intro j h1 h2
    have := (Finset.mem_filter.mp h1).2
    have := (Finset.mem_filter.mp h2).2
    omega

private lemma sixBlock_blk_hi {k : ℕ} (hk : 1 ≤ k) {d : Fin (60 * k) → ℕ}
    (hB : InSixBlock k d) (r a b : ℕ) (ha : 10 * r * k ≤ a) (hab : a ≤ b)
    (hb : b ≤ 10 * (r + 1) * k) (hbm : b ≤ 60 * k) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin (60 * k) => a ≤ j.val ∧ j.val < b), d j ≤
      (b - a) * ((21 + 7 * r) * k) + if b = 60 * k then 1 else 0 := by
  have hsum := Finset.sum_le_sum (s := Finset.univ.filter (fun j : Fin (60 * k) => a ≤ j.val ∧ j.val < b))
    (f := d) (g := fun j => (21 + 7 * r) * k + if j.val = 60 * k - 1 then 1 else 0) (fun j hj => by
      have hR1 := (Finset.mem_filter.mp hj).2.1
      have hR2 := (Finset.mem_filter.mp hj).2.2
      have hdiv : j.val / (10 * k) = r :=
        Nat.div_eq_of_lt_le (by nlinarith) (by nlinarith)
      have hup := hB.2.2.2 j
      simp only [blkHi, hdiv] at hup
      exact hup)
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, card_filter_Ico_fin hab hbm] at hsum
  have hlast : ∑ j ∈ Finset.univ.filter (fun j : Fin (60 * k) => a ≤ j.val ∧ j.val < b),
      (if j.val = 60 * k - 1 then 1 else 0) ≤ if b = 60 * k then 1 else 0 := by
    rw [Finset.sum_boole, Nat.cast_id]
    by_cases hbm' : b = 60 * k
    · subst hbm'
      simp only [↓reduceIte]
      have hsub : (Finset.univ.filter (fun j : Fin (60 * k) => a ≤ j.val ∧ j.val < 60 * k)).filter
          (fun j : Fin (60 * k) => j.val = 60 * k - 1) ⊆ {⟨60 * k - 1, by omega⟩} := by
        intro j hj
        rw [Finset.mem_singleton]
        ext; exact (Finset.mem_filter.mp hj).2
      exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
    · simp only [hbm', ↓reduceIte]
      have hemp : (Finset.univ.filter (fun j : Fin (60 * k) => a ≤ j.val ∧ j.val < b)).filter
          (fun j : Fin (60 * k) => j.val = 60 * k - 1) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro j hj
        have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
        have h2 := (Finset.mem_filter.mp hj).2
        omega
      simp [hemp]
  omega

private lemma sixBlock_blk_lo {k : ℕ} (_hk : 1 ≤ k) {d : Fin (60 * k) → ℕ}
    (hB : InSixBlock k d) (t r a b : ℕ) (ha : 10 * r * k ≤ a) (hab : a ≤ b)
    (hb : b ≤ 10 * (r + 1) * k) (hbm : b ≤ 60 * k) :
    (b - a) * min t ((14 + 7 * r) * k) ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin (60 * k) => a ≤ j.val ∧ j.val < b), min t (d j) := by
  calc
    (b - a) * min t ((14 + 7 * r) * k) =
        ∑ _j ∈ Finset.univ.filter (fun j : Fin (60 * k) => a ≤ j.val ∧ j.val < b),
          min t ((14 + 7 * r) * k) := by
      rw [Finset.sum_const, smul_eq_mul, card_filter_Ico_fin hab hbm]
    _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin (60 * k) => a ≤ j.val ∧ j.val < b), min t (d j) :=
      Finset.sum_le_sum fun j hj => by
        have hR1 := (Finset.mem_filter.mp hj).2.1
        have hR2 := (Finset.mem_filter.mp hj).2.2
        have hdiv : j.val / (10 * k) = r :=
          Nat.div_eq_of_lt_le (by nlinarith) (by nlinarith)
        have hlo := hB.2.2.1 j
        simp only [blkLo, hdiv] at hlo
        exact min_le_min_left t hlo

private lemma sixBlock_tail_min_t {k : ℕ} (hk : 1 ≤ k) {d : Fin (60 * k) → ℕ}
    (hB : InSixBlock k d) (t r a b : ℕ) (ha : 10 * r * k ≤ a) (hab : a ≤ b)
    (hbm : b ≤ 60 * k) (ht : t ≤ (14 + 7 * r) * k) :
    (b - a) * t ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin (60 * k) => a ≤ j.val ∧ j.val < b), min t (d j) := by
  calc
    (b - a) * t = ∑ _j ∈ Finset.univ.filter (fun j : Fin (60 * k) => a ≤ j.val ∧ j.val < b), t := by
      rw [Finset.sum_const, smul_eq_mul, card_filter_Ico_fin hab hbm]
    _ ≤ _ := Finset.sum_le_sum fun j hj => by
      have hja := (Finset.mem_filter.mp hj).2.1
      have hdiv : r ≤ j.val / (10 * k) := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
      have hlo := hB.2.2.1 j
      simp only [blkLo] at hlo
      have : (14 + 7 * r) * k ≤ (14 + 7 * (j.val / (10 * k))) * k :=
        Nat.mul_le_mul_right k (by omega)
      exact le_min le_rfl (by omega)

private lemma sixBlock_cap_aux {k : ℕ} (hk : 1 ≤ k) {d : Fin (60 * k) → ℕ}
    (hB : InSixBlock k d) (t : ℕ) (ht1 : 1 ≤ t) (ht_le : t ≤ 60 * k) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin (60 * k) => 60 * k - t ≤ j.val ∧ j.val < 60 * k), d j ≤
      t * (t - 1) +
      ∑ j ∈ Finset.univ.filter (fun j : Fin (60 * k) => 0 ≤ j.val ∧ j.val < 60 * k - t), min t (d j) := by
  -- Case 1: t ≤ 14 * k
  by_cases hc1 : t ≤ 14 * k
  · have h_all_hi : ∀ j : Fin (60 * k), d j ≤ 56 * k + if j.val = 60 * k - 1 then 1 else 0 := by
      intro j
      have hdiv : j.val / (10 * k) ≤ 5 := by
        have := j.isLt; rw [Nat.div_le_iff_le_mul_add_pred (by omega)]; omega
      have hup := hB.2.2.2 j
      simp only [blkHi] at hup
      have : (21 + 7 * (j.val / (10 * k))) * k ≤ 56 * k := Nat.mul_le_mul_right k (by omega)
      omega
    have hU : ∑ j ∈ Finset.univ.filter (fun j : Fin (60 * k) => 60 * k - t ≤ j.val ∧ j.val < 60 * k), d j ≤
        t * (56 * k) + 1 := by
      have hsum := Finset.sum_le_sum (s := Finset.univ.filter (fun j : Fin (60 * k) => 60 * k - t ≤ j.val ∧ j.val < 60 * k))
        (fun j _ => h_all_hi j)
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
        card_filter_Ico_fin (by omega) le_rfl, show 60 * k - (60 * k - t) = t by omega] at hsum
      have hlast : ∑ j ∈ Finset.univ.filter (fun j : Fin (60 * k) => 60 * k - t ≤ j.val ∧ j.val < 60 * k),
          (if j.val = 60 * k - 1 then 1 else 0) ≤ 1 := by
        rw [Finset.sum_boole, Nat.cast_id]
        have hsub : (Finset.univ.filter (fun j : Fin (60 * k) => 60 * k - t ≤ j.val ∧ j.val < 60 * k)).filter
            (fun j : Fin (60 * k) => j.val = 60 * k - 1) ⊆ {⟨60 * k - 1, by omega⟩} := by
          intro j hj; rw [Finset.mem_singleton]; ext; exact (Finset.mem_filter.mp hj).2
        exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
      omega
    have hL := sixBlock_tail_min_t hk hB t 0 0 (60 * k - t) (by omega) (by omega) (by omega) (by omega)
    rw [Nat.sub_zero] at hL
    have hcalc : t * (56 * k) + 1 ≤ t * (t - 1) + (60 * k - t) * t := by
      zify [ht1, ht_le]; nlinarith
    omega
  -- Case 2: 14 * k < t ≤ 20 * k
  by_cases hc2 : t ≤ 20 * k
  · have hU : ∑ j ∈ Finset.univ.filter (fun j : Fin (60 * k) => 60 * k - t ≤ j.val ∧ j.val < 60 * k), d j ≤
        (t - 10 * k) * (49 * k) + 10 * k * (56 * k) + 1 := by
      rw [sum_filter_split_Ico (a := 60 * k - t) (b := 50 * k) (c := 60 * k) (by omega) (by omega)]
      have h1 := sixBlock_blk_hi hk hB 4 (60 * k - t) (50 * k) (by omega) (by omega) (by omega) (by omega)
      have h2 := sixBlock_blk_hi hk hB 5 (50 * k) (60 * k) (by omega) (by omega) (by omega) le_rfl
      rw [show 50 * k - (60 * k - t) = t - 10 * k by omega, show (21 + 7 * 4) * k = 49 * k by ring] at h1
      rw [show 60 * k - 50 * k = 10 * k by omega, show (21 + 7 * 5) * k = 56 * k by ring] at h2
      simp only [show 50 * k ≠ 60 * k by omega, ↓reduceIte, add_zero] at h1 h2
      omega
    have hL : 10 * k * (14 * k) + (50 * k - t) * t ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin (60 * k) => 0 ≤ j.val ∧ j.val < 60 * k - t), min t (d j) := by
      rw [sum_filter_split_Ico (a := 0) (b := 10 * k) (c := 60 * k - t) (by omega) (by omega)]
      have h1 := sixBlock_blk_lo hk hB t 0 0 (10 * k) (by omega) (by omega) (by omega) (by omega)
      rw [show min t ((14 + 7 * 0) * k) = 14 * k by rw [min_eq_right]; omega, Nat.sub_zero] at h1
      have h2 := sixBlock_tail_min_t hk hB t 1 (10 * k) (60 * k - t) (by omega) (by omega) (by omega) (by omega)
      rw [show 60 * k - t - 10 * k = 50 * k - t by omega] at h2
      omega
    have hcalc : (t - 10 * k) * (49 * k) + 10 * k * (56 * k) + 1 ≤
        t * (t - 1) + (10 * k * (14 * k) + (50 * k - t) * t) := by
      zify [ht1, show 10 * k ≤ t by omega, show t ≤ 50 * k by omega]; nlinarith
    omega
  -- Case 3a: 20 * k < t ≤ 21 * k
  by_cases hc3a : t ≤ 21 * k
  · have hU : ∑ j ∈ Finset.univ.filter (fun j : Fin (60 * k) => 60 * k - t ≤ j.val ∧ j.val < 60 * k), d j ≤
        (t - 20 * k) * (42 * k) + 10 * k * (49 * k) + 10 * k * (56 * k) + 1 := by
      rw [sum_filter_split_Ico (a := 60 * k - t) (b := 40 * k) (c := 60 * k) (by omega) (by omega),
        sum_filter_split_Ico (a := 40 * k) (b := 50 * k) (c := 60 * k) (by omega) (by omega)]
      have h1 := sixBlock_blk_hi hk hB 3 (60 * k - t) (40 * k) (by omega) (by omega) (by omega) (by omega)
      have h2 := sixBlock_blk_hi hk hB 4 (40 * k) (50 * k) (by omega) (by omega) (by omega) (by omega)
      have h3 := sixBlock_blk_hi hk hB 5 (50 * k) (60 * k) (by omega) (by omega) (by omega) le_rfl
      rw [show 40 * k - (60 * k - t) = t - 20 * k by omega, show (21 + 7 * 3) * k = 42 * k by ring] at h1
      rw [show 50 * k - 40 * k = 10 * k by omega, show (21 + 7 * 4) * k = 49 * k by ring] at h2
      rw [show 60 * k - 50 * k = 10 * k by omega, show (21 + 7 * 5) * k = 56 * k by ring] at h3
      simp only [show 40 * k ≠ 60 * k by omega, show 50 * k ≠ 60 * k by omega, ↓reduceIte, add_zero] at h1 h2 h3
      omega
    have hL : 10 * k * (14 * k) + (50 * k - t) * t ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin (60 * k) => 0 ≤ j.val ∧ j.val < 60 * k - t), min t (d j) := by
      rw [sum_filter_split_Ico (a := 0) (b := 10 * k) (c := 60 * k - t) (by omega) (by omega)]
      have h1 := sixBlock_blk_lo hk hB t 0 0 (10 * k) (by omega) (by omega) (by omega) (by omega)
      rw [show min t ((14 + 7 * 0) * k) = 14 * k by rw [min_eq_right]; omega, Nat.sub_zero] at h1
      have h2 := sixBlock_tail_min_t hk hB t 1 (10 * k) (60 * k - t) (by omega) (by omega) (by omega) (by omega)
      rw [show 60 * k - t - 10 * k = 50 * k - t by omega] at h2
      omega
    have hcalc : (t - 20 * k) * (42 * k) + 10 * k * (49 * k) + 10 * k * (56 * k) + 1 ≤
        t * (t - 1) + (10 * k * (14 * k) + (50 * k - t) * t) := by
      zify [ht1, show 20 * k ≤ t by omega, show t ≤ 50 * k by omega]; nlinarith
    omega
  -- Case 3b: 21 * k < t ≤ 28 * k
  by_cases hc3 : t ≤ 28 * k
  · have hU : ∑ j ∈ Finset.univ.filter (fun j : Fin (60 * k) => 60 * k - t ≤ j.val ∧ j.val < 60 * k), d j ≤
        (t - 20 * k) * (42 * k) + 10 * k * (49 * k) + 10 * k * (56 * k) + 1 := by
      rw [sum_filter_split_Ico (a := 60 * k - t) (b := 40 * k) (c := 60 * k) (by omega) (by omega),
        sum_filter_split_Ico (a := 40 * k) (b := 50 * k) (c := 60 * k) (by omega) (by omega)]
      have h1 := sixBlock_blk_hi hk hB 3 (60 * k - t) (40 * k) (by omega) (by omega) (by omega) (by omega)
      have h2 := sixBlock_blk_hi hk hB 4 (40 * k) (50 * k) (by omega) (by omega) (by omega) (by omega)
      have h3 := sixBlock_blk_hi hk hB 5 (50 * k) (60 * k) (by omega) (by omega) (by omega) le_rfl
      rw [show 40 * k - (60 * k - t) = t - 20 * k by omega, show (21 + 7 * 3) * k = 42 * k by ring] at h1
      rw [show 50 * k - 40 * k = 10 * k by omega, show (21 + 7 * 4) * k = 49 * k by ring] at h2
      rw [show 60 * k - 50 * k = 10 * k by omega, show (21 + 7 * 5) * k = 56 * k by ring] at h3
      simp only [show 40 * k ≠ 60 * k by omega, show 50 * k ≠ 60 * k by omega, ↓reduceIte, add_zero] at h1 h2 h3
      omega
    have hL : 10 * k * (14 * k) + 10 * k * (21 * k) + (40 * k - t) * t ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin (60 * k) => 0 ≤ j.val ∧ j.val < 60 * k - t), min t (d j) := by
      rw [sum_filter_split_Ico (a := 0) (b := 10 * k) (c := 60 * k - t) (by omega) (by omega),
        sum_filter_split_Ico (a := 10 * k) (b := 20 * k) (c := 60 * k - t) (by omega) (by omega)]
      have h1 := sixBlock_blk_lo hk hB t 0 0 (10 * k) (by omega) (by omega) (by omega) (by omega)
      have h2 := sixBlock_blk_lo hk hB t 1 (10 * k) (20 * k) (by omega) (by omega) (by omega) (by omega)
      rw [show min t ((14 + 7 * 0) * k) = 14 * k by rw [min_eq_right]; omega, Nat.sub_zero] at h1
      rw [show min t ((14 + 7 * 1) * k) = 21 * k by rw [min_eq_right]; omega,
        show 20 * k - 10 * k = 10 * k by omega] at h2
      have h3 := sixBlock_tail_min_t hk hB t 2 (20 * k) (60 * k - t) (by omega) (by omega) (by omega) (by omega)
      rw [show 60 * k - t - 20 * k = 40 * k - t by omega] at h3
      omega
    have hcalc : (t - 20 * k) * (42 * k) + 10 * k * (49 * k) + 10 * k * (56 * k) + 1 ≤
        t * (t - 1) + (10 * k * (14 * k) + 10 * k * (21 * k) + (40 * k - t) * t) := by
      zify [ht1, show 20 * k ≤ t by omega, show t ≤ 40 * k by omega]; nlinarith
    omega
  -- Case 4: 28 * k < t ≤ 30 * k
  by_cases hc4 : t ≤ 30 * k
  · have hU : ∑ j ∈ Finset.univ.filter (fun j : Fin (60 * k) => 60 * k - t ≤ j.val ∧ j.val < 60 * k), d j ≤
        (t - 20 * k) * (42 * k) + 10 * k * (49 * k) + 10 * k * (56 * k) + 1 := by
      rw [sum_filter_split_Ico (a := 60 * k - t) (b := 40 * k) (c := 60 * k) (by omega) (by omega),
        sum_filter_split_Ico (a := 40 * k) (b := 50 * k) (c := 60 * k) (by omega) (by omega)]
      have h1 := sixBlock_blk_hi hk hB 3 (60 * k - t) (40 * k) (by omega) (by omega) (by omega) (by omega)
      have h2 := sixBlock_blk_hi hk hB 4 (40 * k) (50 * k) (by omega) (by omega) (by omega) (by omega)
      have h3 := sixBlock_blk_hi hk hB 5 (50 * k) (60 * k) (by omega) (by omega) (by omega) le_rfl
      rw [show 40 * k - (60 * k - t) = t - 20 * k by omega, show (21 + 7 * 3) * k = 42 * k by ring] at h1
      rw [show 50 * k - 40 * k = 10 * k by omega, show (21 + 7 * 4) * k = 49 * k by ring] at h2
      rw [show 60 * k - 50 * k = 10 * k by omega, show (21 + 7 * 5) * k = 56 * k by ring] at h3
      simp only [show 40 * k ≠ 60 * k by omega, show 50 * k ≠ 60 * k by omega, ↓reduceIte, add_zero] at h1 h2 h3
      omega
    have hL : 10 * k * (14 * k) + 10 * k * (21 * k) + 10 * k * (28 * k) + (30 * k - t) * t ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin (60 * k) => 0 ≤ j.val ∧ j.val < 60 * k - t), min t (d j) := by
      rw [sum_filter_split_Ico (a := 0) (b := 10 * k) (c := 60 * k - t) (by omega) (by omega),
        sum_filter_split_Ico (a := 10 * k) (b := 20 * k) (c := 60 * k - t) (by omega) (by omega),
        sum_filter_split_Ico (a := 20 * k) (b := 30 * k) (c := 60 * k - t) (by omega) (by omega)]
      have h1 := sixBlock_blk_lo hk hB t 0 0 (10 * k) (by omega) (by omega) (by omega) (by omega)
      have h2 := sixBlock_blk_lo hk hB t 1 (10 * k) (20 * k) (by omega) (by omega) (by omega) (by omega)
      have h3 := sixBlock_blk_lo hk hB t 2 (20 * k) (30 * k) (by omega) (by omega) (by omega) (by omega)
      have h4 := sixBlock_blk_lo hk hB t 3 (30 * k) (60 * k - t) (by omega) (by omega) (by omega) (by omega)
      rw [show min t ((14 + 7 * 0) * k) = 14 * k by rw [min_eq_right]; omega, Nat.sub_zero] at h1
      rw [show min t ((14 + 7 * 1) * k) = 21 * k by rw [min_eq_right]; omega,
        show 20 * k - 10 * k = 10 * k by omega] at h2
      rw [show min t ((14 + 7 * 2) * k) = 28 * k by rw [min_eq_right]; omega,
        show 30 * k - 20 * k = 10 * k by omega] at h3
      rw [show min t ((14 + 7 * 3) * k) = t by rw [min_eq_left]; omega,
        show 60 * k - t - 30 * k = 30 * k - t by omega] at h4
      omega
    have hcalc : (t - 20 * k) * (42 * k) + 10 * k * (49 * k) + 10 * k * (56 * k) + 1 ≤
        t * (t - 1) + (10 * k * (14 * k) + 10 * k * (21 * k) + 10 * k * (28 * k) + (30 * k - t) * t) := by
      zify [ht1, show 20 * k ≤ t by omega, hc4]; nlinarith
    omega
  -- Case 5: 30 * k < t ≤ 40 * k
  by_cases hc5 : t ≤ 40 * k
  · have hU : ∑ j ∈ Finset.univ.filter (fun j : Fin (60 * k) => 60 * k - t ≤ j.val ∧ j.val < 60 * k), d j ≤
        (t - 30 * k) * (35 * k) + 10 * k * (42 * k) + 10 * k * (49 * k) + 10 * k * (56 * k) + 1 := by
      rw [sum_filter_split_Ico (a := 60 * k - t) (b := 30 * k) (c := 60 * k) (by omega) (by omega),
        sum_filter_split_Ico (a := 30 * k) (b := 40 * k) (c := 60 * k) (by omega) (by omega),
        sum_filter_split_Ico (a := 40 * k) (b := 50 * k) (c := 60 * k) (by omega) (by omega)]
      have h1 := sixBlock_blk_hi hk hB 2 (60 * k - t) (30 * k) (by omega) (by omega) (by omega) (by omega)
      have h2 := sixBlock_blk_hi hk hB 3 (30 * k) (40 * k) (by omega) (by omega) (by omega) (by omega)
      have h3 := sixBlock_blk_hi hk hB 4 (40 * k) (50 * k) (by omega) (by omega) (by omega) (by omega)
      have h4 := sixBlock_blk_hi hk hB 5 (50 * k) (60 * k) (by omega) (by omega) (by omega) le_rfl
      rw [show 30 * k - (60 * k - t) = t - 30 * k by omega, show (21 + 7 * 2) * k = 35 * k by ring] at h1
      rw [show 40 * k - 30 * k = 10 * k by omega, show (21 + 7 * 3) * k = 42 * k by ring] at h2
      rw [show 50 * k - 40 * k = 10 * k by omega, show (21 + 7 * 4) * k = 49 * k by ring] at h3
      rw [show 60 * k - 50 * k = 10 * k by omega, show (21 + 7 * 5) * k = 56 * k by ring] at h4
      simp only [show 30 * k ≠ 60 * k by omega, show 40 * k ≠ 60 * k by omega,
        show 50 * k ≠ 60 * k by omega, ↓reduceIte, add_zero] at h1 h2 h3 h4
      omega
    have hL : 10 * k * (14 * k) + 10 * k * (21 * k) + (40 * k - t) * (28 * k) ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin (60 * k) => 0 ≤ j.val ∧ j.val < 60 * k - t), min t (d j) := by
      rw [sum_filter_split_Ico (a := 0) (b := 10 * k) (c := 60 * k - t) (by omega) (by omega),
        sum_filter_split_Ico (a := 10 * k) (b := 20 * k) (c := 60 * k - t) (by omega) (by omega)]
      have h1 := sixBlock_blk_lo hk hB t 0 0 (10 * k) (by omega) (by omega) (by omega) (by omega)
      have h2 := sixBlock_blk_lo hk hB t 1 (10 * k) (20 * k) (by omega) (by omega) (by omega) (by omega)
      have h3 := sixBlock_blk_lo hk hB t 2 (20 * k) (60 * k - t) (by omega) (by omega) (by omega) (by omega)
      rw [show min t ((14 + 7 * 0) * k) = 14 * k by rw [min_eq_right]; omega, Nat.sub_zero] at h1
      rw [show min t ((14 + 7 * 1) * k) = 21 * k by rw [min_eq_right]; omega,
        show 20 * k - 10 * k = 10 * k by omega] at h2
      rw [show min t ((14 + 7 * 2) * k) = 28 * k by rw [min_eq_right]; omega,
        show 60 * k - t - 20 * k = 40 * k - t by omega] at h3
      omega
    have hcalc : (t - 30 * k) * (35 * k) + 10 * k * (42 * k) + 10 * k * (49 * k) + 10 * k * (56 * k) + 1 ≤
        t * (t - 1) + (10 * k * (14 * k) + 10 * k * (21 * k) + (40 * k - t) * (28 * k)) := by
      zify [ht1, show 30 * k ≤ t by omega, hc5]
      have hsq : (0 : ℤ) ≤ (2 * (t : ℤ) - 63 * (k : ℤ)) ^ 2 := sq_nonneg _
      nlinarith only [hsq, hk, hc5, show (30 * k : ℤ) ≤ t by exact_mod_cast (by omega : 30 * k ≤ t)]
    omega
  -- Case 6: 40 * k < t ≤ 50 * k
  by_cases hc6 : t ≤ 50 * k
  · have hU : ∑ j ∈ Finset.univ.filter (fun j : Fin (60 * k) => 60 * k - t ≤ j.val ∧ j.val < 60 * k), d j ≤
        (t - 40 * k) * (28 * k) + 10 * k * (35 * k) + 10 * k * (42 * k) + 10 * k * (49 * k) + 10 * k * (56 * k) + 1 := by
      rw [sum_filter_split_Ico (a := 60 * k - t) (b := 20 * k) (c := 60 * k) (by omega) (by omega),
        sum_filter_split_Ico (a := 20 * k) (b := 30 * k) (c := 60 * k) (by omega) (by omega),
        sum_filter_split_Ico (a := 30 * k) (b := 40 * k) (c := 60 * k) (by omega) (by omega),
        sum_filter_split_Ico (a := 40 * k) (b := 50 * k) (c := 60 * k) (by omega) (by omega)]
      have h1 := sixBlock_blk_hi hk hB 1 (60 * k - t) (20 * k) (by omega) (by omega) (by omega) (by omega)
      have h2 := sixBlock_blk_hi hk hB 2 (20 * k) (30 * k) (by omega) (by omega) (by omega) (by omega)
      have h3 := sixBlock_blk_hi hk hB 3 (30 * k) (40 * k) (by omega) (by omega) (by omega) (by omega)
      have h4 := sixBlock_blk_hi hk hB 4 (40 * k) (50 * k) (by omega) (by omega) (by omega) (by omega)
      have h5 := sixBlock_blk_hi hk hB 5 (50 * k) (60 * k) (by omega) (by omega) (by omega) le_rfl
      rw [show 20 * k - (60 * k - t) = t - 40 * k by omega, show (21 + 7 * 1) * k = 28 * k by ring] at h1
      rw [show 30 * k - 20 * k = 10 * k by omega, show (21 + 7 * 2) * k = 35 * k by ring] at h2
      rw [show 40 * k - 30 * k = 10 * k by omega, show (21 + 7 * 3) * k = 42 * k by ring] at h3
      rw [show 50 * k - 40 * k = 10 * k by omega, show (21 + 7 * 4) * k = 49 * k by ring] at h4
      rw [show 60 * k - 50 * k = 10 * k by omega, show (21 + 7 * 5) * k = 56 * k by ring] at h5
      simp only [show 20 * k ≠ 60 * k by omega, show 30 * k ≠ 60 * k by omega,
        show 40 * k ≠ 60 * k by omega, show 50 * k ≠ 60 * k by omega, ↓reduceIte, add_zero] at h1 h2 h3 h4 h5
      omega
    have hL : 10 * k * (14 * k) + (50 * k - t) * (21 * k) ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin (60 * k) => 0 ≤ j.val ∧ j.val < 60 * k - t), min t (d j) := by
      rw [sum_filter_split_Ico (a := 0) (b := 10 * k) (c := 60 * k - t) (by omega) (by omega)]
      have h1 := sixBlock_blk_lo hk hB t 0 0 (10 * k) (by omega) (by omega) (by omega) (by omega)
      have h2 := sixBlock_blk_lo hk hB t 1 (10 * k) (60 * k - t) (by omega) (by omega) (by omega) (by omega)
      rw [show min t ((14 + 7 * 0) * k) = 14 * k by rw [min_eq_right]; omega, Nat.sub_zero] at h1
      rw [show min t ((14 + 7 * 1) * k) = 21 * k by rw [min_eq_right]; omega,
        show 60 * k - t - 10 * k = 50 * k - t by omega] at h2
      omega
    have hcalc : (t - 40 * k) * (28 * k) + 10 * k * (35 * k) + 10 * k * (42 * k) + 10 * k * (49 * k) + 10 * k * (56 * k) + 1 ≤
        t * (t - 1) + (10 * k * (14 * k) + (50 * k - t) * (21 * k)) := by
      zify [ht1, show 40 * k ≤ t by omega, hc6]
      have h1 : (1 : ℤ) ≤ k := by exact_mod_cast hk
      have h2 : (40 : ℤ) * k ≤ t := by exact_mod_cast (show 40 * k ≤ t by omega)
      have h3 : (t : ℤ) ≤ 50 * k := by exact_mod_cast hc6
      have hdiff : ((t : ℤ) * ((t : ℤ) - 1) + (10 * k * (14 * k) + (50 * k - t) * (21 * k))) -
          ((t - 40 * k) * (28 * k) + 10 * k * (35 * k) + 10 * k * (42 * k) + 10 * k * (49 * k) + 10 * k * (56 * k) + 1) =
          (t - 40 * k) * (t - 9 * k) + 130 * k * k - t - 1 := by ring
      have hp1 : (0 : ℤ) ≤ ((t : ℤ) - 40 * k) * ((t : ℤ) - 9 * k) := mul_nonneg (by linarith) (by linarith)
      have hp2 : (130 : ℤ) * k * k ≥ 130 * k := by nlinarith only [h1]
      linarith only [hdiff, hp1, hp2, h1, h3]
    omega
  -- Case 7: 50 * k < t ≤ 60 * k
  · have hU : ∑ j ∈ Finset.univ.filter (fun j : Fin (60 * k) => 60 * k - t ≤ j.val ∧ j.val < 60 * k), d j ≤
        (t - 50 * k) * (21 * k) + 10 * k * (28 * k) + 10 * k * (35 * k) + 10 * k * (42 * k) + 10 * k * (49 * k) + 10 * k * (56 * k) + 1 := by
      rw [sum_filter_split_Ico (a := 60 * k - t) (b := 10 * k) (c := 60 * k) (by omega) (by omega),
        sum_filter_split_Ico (a := 10 * k) (b := 20 * k) (c := 60 * k) (by omega) (by omega),
        sum_filter_split_Ico (a := 20 * k) (b := 30 * k) (c := 60 * k) (by omega) (by omega),
        sum_filter_split_Ico (a := 30 * k) (b := 40 * k) (c := 60 * k) (by omega) (by omega),
        sum_filter_split_Ico (a := 40 * k) (b := 50 * k) (c := 60 * k) (by omega) (by omega)]
      have h1 := sixBlock_blk_hi hk hB 0 (60 * k - t) (10 * k) (by omega) (by omega) (by omega) (by omega)
      have h2 := sixBlock_blk_hi hk hB 1 (10 * k) (20 * k) (by omega) (by omega) (by omega) (by omega)
      have h3 := sixBlock_blk_hi hk hB 2 (20 * k) (30 * k) (by omega) (by omega) (by omega) (by omega)
      have h4 := sixBlock_blk_hi hk hB 3 (30 * k) (40 * k) (by omega) (by omega) (by omega) (by omega)
      have h5 := sixBlock_blk_hi hk hB 4 (40 * k) (50 * k) (by omega) (by omega) (by omega) (by omega)
      have h6 := sixBlock_blk_hi hk hB 5 (50 * k) (60 * k) (by omega) (by omega) (by omega) le_rfl
      rw [show 10 * k - (60 * k - t) = t - 50 * k by omega, show (21 + 7 * 0) * k = 21 * k by ring] at h1
      rw [show 20 * k - 10 * k = 10 * k by omega, show (21 + 7 * 1) * k = 28 * k by ring] at h2
      rw [show 30 * k - 20 * k = 10 * k by omega, show (21 + 7 * 2) * k = 35 * k by ring] at h3
      rw [show 40 * k - 30 * k = 10 * k by omega, show (21 + 7 * 3) * k = 42 * k by ring] at h4
      rw [show 50 * k - 40 * k = 10 * k by omega, show (21 + 7 * 4) * k = 49 * k by ring] at h5
      rw [show 60 * k - 50 * k = 10 * k by omega, show (21 + 7 * 5) * k = 56 * k by ring] at h6
      simp only [show 10 * k ≠ 60 * k by omega, show 20 * k ≠ 60 * k by omega,
        show 30 * k ≠ 60 * k by omega, show 40 * k ≠ 60 * k by omega,
        show 50 * k ≠ 60 * k by omega, ↓reduceIte, add_zero] at h1 h2 h3 h4 h5 h6
      omega
    have hL : (60 * k - t) * (14 * k) ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin (60 * k) => 0 ≤ j.val ∧ j.val < 60 * k - t), min t (d j) := by
      have h1 := sixBlock_blk_lo hk hB t 0 0 (60 * k - t) (by omega) (by omega) (by omega) (by omega)
      rw [show min t ((14 + 7 * 0) * k) = 14 * k by rw [min_eq_right]; omega, Nat.sub_zero] at h1
      exact h1
    have hcalc : (t - 50 * k) * (21 * k) + 10 * k * (28 * k) + 10 * k * (35 * k) + 10 * k * (42 * k) + 10 * k * (49 * k) + 10 * k * (56 * k) + 1 ≤
        t * (t - 1) + (60 * k - t) * (14 * k) := by
      zify [ht1, show 50 * k ≤ t by omega, ht_le]
      have h1 : (1 : ℤ) ≤ k := by exact_mod_cast hk
      have h2 : (50 : ℤ) * k ≤ t := by exact_mod_cast (show 50 * k ≤ t by omega)
      have h3 : (t : ℤ) ≤ 60 * k := by exact_mod_cast ht_le
      have hdiff : ((t : ℤ) * ((t : ℤ) - 1) + (60 * k - t) * (14 * k)) -
          ((t - 50 * k) * (21 * k) + 10 * k * (28 * k) + 10 * k * (35 * k) + 10 * k * (42 * k) + 10 * k * (49 * k) + 10 * k * (56 * k) + 1) =
          (t - 50 * k) * (t + 15 * k) + 540 * k * k - t - 1 := by ring
      have hp1 : (0 : ℤ) ≤ ((t : ℤ) - 50 * k) * ((t : ℤ) + 15 * k) := mul_nonneg (by linarith) (by linarith)
      have hp2 : (540 : ℤ) * k * k ≥ 540 * k := by nlinarith only [h1]
      linarith only [hdiff, hp1, hp2, h1, h3]
    omega

private lemma sixBlock_capacity {k : ℕ} (hk : 1 ≤ k) {d : Fin (60 * k) → ℕ}
    (hB : InSixBlock k d) : Capacity d := by
  intro A
  set t := A.card
  have ht_le : t ≤ 60 * k := (Finset.card_le_univ A).trans_eq (Fintype.card_fin _)
  by_cases ht0 : t = 0
  · have hAe : A = ∅ := Finset.card_eq_zero.mp ht0
    simp [hAe]
  have ht1 : 1 ≤ t := by omega
  have hAc_card : Aᶜ.card = 60 * k - t := by
    rw [Finset.card_compl, Fintype.card_fin]
  have hLHS_le : ∑ j ∈ A, d j ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin (60 * k) => 60 * k - t ≤ j.val ∧ j.val < 60 * k), d j := by
    have h := sum_le_sum_top hB.1 A
    convert h using 2
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨fun x => x.1, fun x => ⟨x, j.isLt⟩⟩
  have hmin_mono : Monotone (fun j : Fin (60 * k) => min t (d j)) :=
    fun _ _ hij => min_le_min_left t (hB.1 hij)
  have hRHS_ge : ∑ j ∈ Finset.univ.filter (fun j : Fin (60 * k) => 0 ≤ j.val ∧ j.val < 60 * k - t),
      min t (d j) ≤ ∑ j ∈ Aᶜ, min t (d j) := by
    have h := sum_bot_le_sum hmin_mono Aᶜ
    rw [hAc_card] at h
    convert h using 2
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨fun x => x.2, fun x => ⟨Nat.zero_le _, x⟩⟩
  have hmid := sixBlock_cap_aux hk hB t ht1 ht_le
  omega

private lemma card_mono_box (L W : ℕ) :
    Nat.card { f : Fin L → ℕ // Monotone f ∧ ∀ i : Fin L, f i ≤ W } = (L + W).choose L := by
  let S_fin : Finset (Finset (Fin (L + W))) :=
    (Finset.univ : Finset (Fin (L + W))).powersetCard L
  let φ : { f : Fin L → ℕ // Monotone f ∧ ∀ i : Fin L, f i ≤ W } → S_fin :=
    fun ⟨f, hfm, hfw⟩ =>
      ⟨Finset.univ.image (fun i : Fin L => ⟨f i + i.val, by have := hfw i; have := i.isLt; omega⟩), by
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.subset_univ _, ?_⟩
        rw [Finset.card_image_of_injective]
        · exact Finset.card_fin L
        · intro a b hab
          have hv := congrArg Fin.val hab; dsimp at hv
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have := hfm hlt.le; omega
          · have := hfm hgt.le; omega⟩
  have hφ_bij : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · rintro ⟨f₁, hm₁, hw₁⟩ ⟨f₂, hm₂, hw₂⟩ heq
      have hset : (φ ⟨f₁, hm₁, hw₁⟩).1 = (φ ⟨f₂, hm₂, hw₂⟩).1 := congrArg Subtype.val heq
      let e₁ : Fin L → Fin (L + W) := fun i => ⟨f₁ i + i.val, by have := hw₁ i; have := i.isLt; omega⟩
      let e₂ : Fin L → Fin (L + W) := fun i => ⟨f₂ i + i.val, by have := hw₂ i; have := i.isLt; omega⟩
      have he₁ : StrictMono e₁ := fun a b hab => by
        change f₁ a + a.val < f₁ b + b.val; have := hm₁ hab.le; omega
      have he₂ : StrictMono e₂ := fun a b hab => by
        change f₂ a + a.val < f₂ b + b.val; have := hm₂ hab.le; omega
      have hrng : Set.range e₁ = Set.range e₂ := by
        ext x
        have hx₁ : x ∈ Set.range e₁ ↔ x ∈ (φ ⟨f₁, hm₁, hw₁⟩).1 := by
          simp [φ, e₁, Finset.mem_image]
        have hx₂ : x ∈ Set.range e₂ ↔ x ∈ (φ ⟨f₂, hm₂, hw₂⟩).1 := by
          simp [φ, e₂, Finset.mem_image]
        rw [hx₁, hx₂, hset]
      have heeq := strictMono_eq_of_range_eq he₁ he₂ hrng
      apply Subtype.ext
      funext i
      have hv := congrArg Fin.val (congrFun heeq i)
      dsimp [e₁, e₂] at hv
      change f₁ i = f₂ i
      omega
    · rintro ⟨A, hA⟩
      have hAc : A.card = L := (Finset.mem_powersetCard.mp hA).2
      let e := A.orderEmbOfFin hAc
      have hge_nat : ∀ k : ℕ, (hk : k < L) → k ≤ (e ⟨k, hk⟩).val := by
        intro k
        induction k with
        | zero => intro _; exact Nat.zero_le _
        | succ k ih =>
          intro hk
          have h1 := ih (by omega)
          have h2 : (e ⟨k, by omega⟩).val < (e ⟨k + 1, hk⟩).val :=
            e.strictMono (show (⟨k, by omega⟩ : Fin L) < ⟨k + 1, hk⟩ by change k < k + 1; omega)
          omega
      have hge : ∀ i : Fin L, i.val ≤ (e i).val := fun i => hge_nat i.val i.isLt
      have hstep : ∀ a : Fin L, ∀ d : ℕ, (hd : a.val + d < L) →
          (e a).val + d ≤ (e ⟨a.val + d, hd⟩).val := by
        intro a d
        induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hd
          have h1 := ih (by omega)
          have h2 : (e ⟨a.val + d, by omega⟩).val < (e ⟨a.val + (d + 1), hd⟩).val :=
            e.strictMono (show (⟨a.val + d, by omega⟩ : Fin L) < ⟨a.val + (d + 1), hd⟩ by
              change a.val + d < a.val + (d + 1); omega)
          omega
      have hle : ∀ i : Fin L, (e i).val - i.val ≤ W := by
        intro i
        have hiL := i.isLt
        have htop := hstep i (L - 1 - i.val) (by omega)
        have hlt := (e ⟨i.val + (L - 1 - i.val), by omega⟩).isLt
        omega
      let f : Fin L → ℕ := fun i => (e i).val - i.val
      have hfm : Monotone f := by
        intro a b hab
        have h1 := hstep a (b.val - a.val) (by have := b.isLt; omega)
        have h2 : (⟨a.val + (b.val - a.val), by have := b.isLt; omega⟩ : Fin L) = b := by
          ext; dsimp; omega
        rw [h2] at h1
        have hga := hge a
        have hgb := hge b
        dsimp [f]; omega
      refine ⟨⟨f, hfm, hle⟩, ?_⟩
      apply Subtype.ext
      dsimp [φ]
      ext x
      rw [Finset.mem_image]
      have hx_rng : x ∈ A ↔ x ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]; rfl
      rw [hx_rng, Set.mem_range]
      constructor
      · rintro ⟨i, _, rfl⟩
        refine ⟨i, ?_⟩
        ext; dsimp [f]; have := hge i; omega
      · rintro ⟨i, rfl⟩
        refine ⟨i, Finset.mem_univ _, ?_⟩
        ext; dsimp [f]; have := hge i; omega
  rw [Nat.card_congr (Equiv.ofBijective φ hφ_bij), Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_fin]

private lemma choose_17k_lower (k : ℕ) :
    17 ^ (17 * k) ≤ (17 * k + 1) * (17 * k).choose (10 * k) * 10 ^ (10 * k) * 7 ^ (7 * k) := by
  let T : ℕ → ℕ := fun j => (17 * k).choose j * 10 ^ j * 7 ^ (17 * k - j)
  have hmax : ∀ j ∈ Finset.range (17 * k + 1), T j ≤ T (10 * k) := by
    have hinc : ∀ j : ℕ, j < 10 * k → T j ≤ T (j + 1) := by
      intro j hj
      dsimp [T]
      have hch : (j + 1) * (17 * k).choose (j + 1) = (17 * k - j) * (17 * k).choose j := by
        have h1 := Nat.choose_succ_right_eq (17 * k) j
        linarith
      have hpow1 : 10 ^ (j + 1) = 10 * 10 ^ j := by rw [pow_succ, mul_comm]
      have hpow2 : 7 ^ (17 * k - j) = 7 * 7 ^ (17 * k - (j + 1)) := by
        rw [show 17 * k - j = (17 * k - (j + 1)) + 1 by omega, pow_succ, mul_comm]
      rw [hpow1, hpow2]
      have hmul : (j + 1) * ((17 * k).choose j * 10 ^ j * (7 * 7 ^ (17 * k - (j + 1)))) ≤
          (j + 1) * ((17 * k).choose (j + 1) * (10 * 10 ^ j) * 7 ^ (17 * k - (j + 1))) := by
        have hl : (j + 1) * ((17 * k).choose j * 10 ^ j * (7 * 7 ^ (17 * k - (j + 1)))) =
            (7 * (j + 1)) * ((17 * k).choose j * 10 ^ j * 7 ^ (17 * k - (j + 1))) := by ring
        have hr : (j + 1) * ((17 * k).choose (j + 1) * (10 * 10 ^ j) * 7 ^ (17 * k - (j + 1))) =
            (10 * (17 * k - j)) * ((17 * k).choose j * 10 ^ j * 7 ^ (17 * k - (j + 1))) := by
          calc
            (j + 1) * ((17 * k).choose (j + 1) * (10 * 10 ^ j) * 7 ^ (17 * k - (j + 1)))
              = ((j + 1) * (17 * k).choose (j + 1)) * (10 * 10 ^ j * 7 ^ (17 * k - (j + 1))) := by ring
            _ = ((17 * k - j) * (17 * k).choose j) * (10 * 10 ^ j * 7 ^ (17 * k - (j + 1))) := by rw [hch]
            _ = (10 * (17 * k - j)) * ((17 * k).choose j * 10 ^ j * 7 ^ (17 * k - (j + 1))) := by ring
        rw [hl, hr]
        exact Nat.mul_le_mul_right _ (by omega)
      exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos j)
    have hdec : ∀ j : ℕ, 10 * k ≤ j → j < 17 * k → T (j + 1) ≤ T j := by
      intro j hj1 hj2
      dsimp [T]
      have hch : (j + 1) * (17 * k).choose (j + 1) = (17 * k - j) * (17 * k).choose j := by
        have h1 := Nat.choose_succ_right_eq (17 * k) j
        linarith
      have hpow1 : 10 ^ (j + 1) = 10 * 10 ^ j := by rw [pow_succ, mul_comm]
      have hpow2 : 7 ^ (17 * k - j) = 7 * 7 ^ (17 * k - (j + 1)) := by
        rw [show 17 * k - j = (17 * k - (j + 1)) + 1 by omega, pow_succ, mul_comm]
      rw [hpow1, hpow2]
      have hmul : (j + 1) * ((17 * k).choose (j + 1) * (10 * 10 ^ j) * 7 ^ (17 * k - (j + 1))) ≤
          (j + 1) * ((17 * k).choose j * 10 ^ j * (7 * 7 ^ (17 * k - (j + 1)))) := by
        have hl : (j + 1) * ((17 * k).choose (j + 1) * (10 * 10 ^ j) * 7 ^ (17 * k - (j + 1))) =
            (10 * (17 * k - j)) * ((17 * k).choose j * 10 ^ j * 7 ^ (17 * k - (j + 1))) := by
          calc
            (j + 1) * ((17 * k).choose (j + 1) * (10 * 10 ^ j) * 7 ^ (17 * k - (j + 1)))
              = ((j + 1) * (17 * k).choose (j + 1)) * (10 * 10 ^ j * 7 ^ (17 * k - (j + 1))) := by ring
            _ = ((17 * k - j) * (17 * k).choose j) * (10 * 10 ^ j * 7 ^ (17 * k - (j + 1))) := by rw [hch]
            _ = (10 * (17 * k - j)) * ((17 * k).choose j * 10 ^ j * 7 ^ (17 * k - (j + 1))) := by ring
        have hr : (j + 1) * ((17 * k).choose j * 10 ^ j * (7 * 7 ^ (17 * k - (j + 1)))) =
            (7 * (j + 1)) * ((17 * k).choose j * 10 ^ j * 7 ^ (17 * k - (j + 1))) := by ring
        rw [hl, hr]
        exact Nat.mul_le_mul_right _ (by omega)
      exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos j)
    intro j hj
    have hjle : j ≤ 17 * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    by_cases hle : j ≤ 10 * k
    · have hstep : ∀ d : ℕ, j + d ≤ 10 * k → T j ≤ T (j + d) := by
        intro d
        induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hd
          exact (ih (by omega)).trans (hinc (j + d) (by omega))
      have := hstep (10 * k - j) (by omega)
      rwa [Nat.add_sub_of_le hle] at this
    · have hstep : ∀ d : ℕ, 10 * k + d ≤ 17 * k → T (10 * k + d) ≤ T (10 * k) := by
        intro d
        induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hd
          exact (hdec (10 * k + d) (by omega) (by omega)).trans (ih (by omega))
      have := hstep (j - 10 * k) (by omega)
      rwa [Nat.add_sub_of_le (by omega)] at this
  have hbinom : 17 ^ (17 * k) = ∑ j ∈ Finset.range (17 * k + 1), T j := by
    rw [show (17 : ℕ) = 10 + 7 by rfl, add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [T]; ring
  calc
    17 ^ (17 * k) = ∑ j ∈ Finset.range (17 * k + 1), T j := hbinom
    _ ≤ ∑ _j ∈ Finset.range (17 * k + 1), T (10 * k) := Finset.sum_le_sum hmax
    _ = (17 * k + 1) * T (10 * k) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    _ = (17 * k + 1) * (17 * k).choose (10 * k) * 10 ^ (10 * k) * 7 ^ (7 * k) := by
      dsimp [T]; rw [show 17 * k - 10 * k = 7 * k by omega]; ring

private lemma b_60k_choose_lower {k : ℕ} (hk : 1 ≤ k) :
    ((17 * k).choose (10 * k)) ^ 5 * ((17 * k - 1).choose (10 * k - 1)) ≤ b (60 * k) := by
  let Box (L : ℕ) := { f : Fin L → ℕ // Monotone f ∧ ∀ i : Fin L, f i ≤ 7 * k }
  let ProdBox := (Fin 5 → Box (10 * k)) × Box (10 * k - 1)
  let prefixSeq : ProdBox → Fin (60 * k - 1) → ℕ := fun ⟨g, h⟩ j =>
    let r := j.val / (10 * k)
    if hr : r < 5 then
      (14 + 7 * r) * k + (g ⟨r, hr⟩).1 ⟨j.val % (10 * k), Nat.mod_lt _ (by omega)⟩
    else
      49 * k + h.1 ⟨j.val - 50 * k, by
        have hdiv : 5 ≤ j.val / (10 * k) := by omega
        have := (Nat.le_div_iff_mul_le (by omega)).mp hdiv
        have := j.isLt; omega⟩
  let toSeq : ProdBox → Fin (60 * k) → ℕ := fun x j =>
    if hj : j.val < 60 * k - 1 then prefixSeq x ⟨j.val, hj⟩
    else 56 * k + (∑ t : Fin (60 * k - 1), prefixSeq x t) % 2
  have htoSeq_inj : Function.Injective toSeq := by
    intro ⟨g₁, h₁⟩ ⟨g₂, h₂⟩ heq
    have hg : g₁ = g₂ := by
      funext r
      apply Subtype.ext
      funext i
      have hr4 : r.val ≤ 4 := by have := r.isLt; omega
      have hmul40 : r.val * (10 * k) ≤ 40 * k := by nlinarith
      have hiL := i.isLt
      have hlt : r.val * (10 * k) + i.val < 60 * k - 1 := by omega
      have h := congrFun heq ⟨r.val * (10 * k) + i.val, by omega⟩
      simp only [toSeq, hlt, ↓reduceDIte, prefixSeq] at h
      have hdiv : (r.val * (10 * k) + i.val) / (10 * k) = r.val :=
        Nat.div_eq_of_lt_le (by nlinarith) (by nlinarith)
      have hmod : (r.val * (10 * k) + i.val) % (10 * k) = i.val := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hiL]
      simp only [hdiv, r.isLt, ↓reduceDIte] at h
      have hidx : (⟨(r.val * (10 * k) + i.val) % (10 * k), Nat.mod_lt _ (by omega)⟩ : Fin (10 * k)) = i := by
        ext; exact hmod
      have hr_eq : (⟨r.val, r.isLt⟩ : Fin 5) = r := rfl
      rw [hidx, hr_eq] at h
      change (g₁ r).1 i = (g₂ r).1 i
      omega
    have hh : h₁ = h₂ := by
      apply Subtype.ext
      funext i
      have hiL := i.isLt
      have hlt : 50 * k + i.val < 60 * k - 1 := by omega
      have h := congrFun heq ⟨50 * k + i.val, by omega⟩
      simp only [toSeq, hlt, ↓reduceDIte, prefixSeq] at h
      have hdiv : (50 * k + i.val) / (10 * k) = 5 := by
        rw [Nat.div_eq_iff (by omega)]; omega
      simp only [hdiv, lt_irrefl, ↓reduceDIte] at h
      have hidx : (⟨50 * k + i.val - 50 * k, by omega⟩ : Fin (10 * k - 1)) = i := by
        ext; dsimp; omega
      rw [hidx] at h
      omega
    simp [hg, hh]
  have htoSeq_in : ∀ x : ProdBox, IsGraphical (toSeq x) ∧ SatisfiesChvatal (toSeq x) := by
    intro ⟨g, h⟩
    have hB : InSixBlock k (toSeq ⟨g, h⟩) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i j hij
        have hijv : i.val ≤ j.val := hij
        by_cases hj_last : j.val < 60 * k - 1
        · have hi_last : i.val < 60 * k - 1 := by omega
          simp only [toSeq, hi_last, hj_last, ↓reduceDIte, prefixSeq]
          have hdiv_le : i.val / (10 * k) ≤ j.val / (10 * k) := Nat.div_le_div_right hijv
          by_cases hdiv_eq : i.val / (10 * k) = j.val / (10 * k)
          · by_cases hr5 : i.val / (10 * k) < 5
            · have hr5' : j.val / (10 * k) < 5 := hdiv_eq ▸ hr5
              simp only [hr5, hr5', ↓reduceDIte]
              have hmod_le : i.val % (10 * k) ≤ j.val % (10 * k) := by
                have h1 := Nat.div_add_mod i.val (10 * k)
                have h2 := Nat.div_add_mod j.val (10 * k)
                nlinarith
              have h1 : (⟨i.val / (10 * k), hr5⟩ : Fin 5) = ⟨j.val / (10 * k), hr5'⟩ := by
                ext; exact hdiv_eq
              rw [h1, hdiv_eq]
              have hm := (g ⟨j.val / (10 * k), hr5'⟩).2.1
                (show (⟨i.val % (10 * k), Nat.mod_lt _ (by omega)⟩ : Fin (10 * k)) ≤
                  ⟨j.val % (10 * k), Nat.mod_lt _ (by omega)⟩ from hmod_le)
              omega
            · have hr5' : ¬ (j.val / (10 * k) < 5) := hdiv_eq ▸ hr5
              simp only [hr5, hr5', ↓reduceDIte]
              have h5le : 50 * k ≤ i.val := by
                have := (Nat.le_div_iff_mul_le (by omega)).mp (show 5 ≤ i.val / (10 * k) by omega)
                omega
              have hm := h.2.1 (show (⟨i.val - 50 * k, by omega⟩ : Fin (10 * k - 1)) ≤
                ⟨j.val - 50 * k, by omega⟩ by change i.val - 50 * k ≤ j.val - 50 * k; omega)
              omega
          · have hdiv_lt : i.val / (10 * k) + 1 ≤ j.val / (10 * k) := by omega
            by_cases hr5 : i.val / (10 * k) < 5
            · by_cases hr5' : j.val / (10 * k) < 5
              · simp only [hr5, hr5', ↓reduceDIte]
                have hle1 := (g ⟨i.val / (10 * k), hr5⟩).2.2 ⟨i.val % (10 * k), Nat.mod_lt _ (by omega)⟩
                have : (14 + 7 * (i.val / (10 * k))) * k + 7 * k ≤ (14 + 7 * (j.val / (10 * k))) * k := by
                  nlinarith
                omega
              · simp only [hr5, hr5', ↓reduceDIte]
                have hle1 := (g ⟨i.val / (10 * k), hr5⟩).2.2 ⟨i.val % (10 * k), Nat.mod_lt _ (by omega)⟩
                have : (14 + 7 * (i.val / (10 * k))) * k + 7 * k ≤ 49 * k := by nlinarith
                omega
            · exfalso
              have hjdiv : j.val / (10 * k) ≤ 5 := by
                rw [Nat.div_le_iff_le_mul_add_pred (by omega)]; omega
              omega
        · by_cases hi_last : i.val < 60 * k - 1
          · simp only [toSeq, hi_last, hj_last, ↓reduceDIte, prefixSeq]
            by_cases hr5 : i.val / (10 * k) < 5
            · simp only [hr5, ↓reduceDIte]
              have hle1 := (g ⟨i.val / (10 * k), hr5⟩).2.2 ⟨i.val % (10 * k), Nat.mod_lt _ (by omega)⟩
              have : (14 + 7 * (i.val / (10 * k))) * k + 7 * k ≤ 56 * k := by nlinarith
              omega
            · simp only [hr5, ↓reduceDIte]
              have hle1 := h.2.2 ⟨i.val - 50 * k, by
                have := (Nat.le_div_iff_mul_le (by omega)).mp (show 5 ≤ i.val / (10 * k) by omega); omega⟩
              omega
          · simp only [toSeq, hi_last, hj_last, ↓reduceDIte]
            exact le_rfl
      · have hsum : ∑ j : Fin (60 * k), toSeq ⟨g, h⟩ j =
            (∑ t : Fin (60 * k - 1), prefixSeq ⟨g, h⟩ t) +
            (56 * k + (∑ t : Fin (60 * k - 1), prefixSeq ⟨g, h⟩ t) % 2) := by
          have hlast_eq : ∑ j : Fin (60 * k), toSeq ⟨g, h⟩ j =
              (∑ j ∈ Finset.univ.erase ⟨60 * k - 1, by omega⟩, toSeq ⟨g, h⟩ j) +
              toSeq ⟨g, h⟩ ⟨60 * k - 1, by omega⟩ :=
            (Finset.sum_erase_add _ _ (Finset.mem_univ _)).symm
          rw [hlast_eq]
          congr 1
          · refine Finset.sum_bij (fun (j : Fin (60 * k)) hj => ⟨j.val, by
              have hne := (Finset.mem_erase.mp hj).1
              have hne' : j.val ≠ 60 * k - 1 := fun h0 => hne (by ext; exact h0)
              have := j.isLt; omega⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro j₁ _ j₂ _ h0; ext; exact Fin.mk.inj h0
            · intro t _
              have htL := t.isLt
              exact ⟨⟨t.val, by omega⟩, Finset.mem_erase.mpr
                ⟨fun h0 => by have := congrArg Fin.val h0; dsimp at this; omega, Finset.mem_univ _⟩,
                by ext; rfl⟩
            · intro j hj
              have hne := (Finset.mem_erase.mp hj).1
              have hlt : j.val < 60 * k - 1 := by
                have hne' : j.val ≠ 60 * k - 1 := fun h0 => hne (by ext; exact h0)
                have := j.isLt; omega
              simp only [toSeq, hlt, ↓reduceDIte]
          · simp only [toSeq, lt_irrefl, ↓reduceDIte]
        rw [hsum, Nat.even_iff]
        omega
      · intro j
        have hjL := j.isLt
        by_cases hj : j.val < 60 * k - 1
        · simp only [toSeq, hj, ↓reduceDIte, prefixSeq, blkLo]
          by_cases hr5 : j.val / (10 * k) < 5
          · simp only [hr5, ↓reduceDIte]; omega
          · simp only [hr5, ↓reduceDIte]
            have hjdiv : j.val / (10 * k) = 5 := by
              have := (Nat.le_div_iff_mul_le (by omega)).mp (show 5 ≤ j.val / (10 * k) by omega)
              exact Nat.div_eq_of_lt_le (by omega) (by omega)
            have h49 : (14 + 7 * (j.val / (10 * k))) * k = 49 * k := by rw [hjdiv]
            omega
        · simp only [toSeq, hj, ↓reduceDIte, blkLo]
          have hjdiv : j.val / (10 * k) = 5 := Nat.div_eq_of_lt_le (by omega) (by omega)
          have h49 : (14 + 7 * (j.val / (10 * k))) * k = 49 * k := by rw [hjdiv]
          omega
      · intro j
        have hjL := j.isLt
        by_cases hj : j.val < 60 * k - 1
        · simp only [toSeq, hj, ↓reduceDIte, prefixSeq, blkHi, show j.val ≠ 60 * k - 1 by omega,
            ↓reduceIte, add_zero]
          by_cases hr5 : j.val / (10 * k) < 5
          · simp only [hr5, ↓reduceDIte]
            have hle1 := (g ⟨j.val / (10 * k), hr5⟩).2.2 ⟨j.val % (10 * k), Nat.mod_lt _ (by omega)⟩
            have : (14 + 7 * (j.val / (10 * k))) * k + 7 * k = (21 + 7 * (j.val / (10 * k))) * k := by ring
            omega
          · simp only [hr5, ↓reduceDIte]
            have hjdiv : j.val / (10 * k) = 5 := by
              have := (Nat.le_div_iff_mul_le (by omega)).mp (show 5 ≤ j.val / (10 * k) by omega)
              exact Nat.div_eq_of_lt_le (by omega) (by omega)
            have h56 : (21 + 7 * (j.val / (10 * k))) * k = 56 * k := by rw [hjdiv]
            have hle1 := h.2.2 ⟨j.val - 50 * k, by
              have := (Nat.le_div_iff_mul_le (by omega)).mp (show 5 ≤ j.val / (10 * k) by omega); omega⟩
            omega
        · simp only [toSeq, hj, ↓reduceDIte, blkHi]
          rw [if_pos (by omega)]
          have hjdiv : j.val / (10 * k) = 5 := Nat.div_eq_of_lt_le (by omega) (by omega)
          have h56 : (21 + 7 * (j.val / (10 * k))) * k = 56 * k := by rw [hjdiv]
          have : (∑ t : Fin (60 * k - 1), prefixSeq ⟨g, h⟩ t) % 2 ≤ 1 := by omega
          omega
    obtain ⟨H, hH⟩ := erdos_gallai (toSeq ⟨g, h⟩) hB.2.1 (sixBlock_capacity hk hB)
    exact ⟨⟨hB.1, H, Equiv.refl _, hH⟩, sixBlock_satisfiesChvatal hk hB⟩
  unfold b
  have hfin : ({ d : Fin (60 * k) → ℕ | IsGraphical d ∧ SatisfiesChvatal d }).Finite :=
    (finite_isGraphical (60 * k)).subset fun _ h => h.1
  have hsub : Set.range toSeq ⊆ { d : Fin (60 * k) → ℕ | IsGraphical d ∧ SatisfiesChvatal d } := by
    rintro _ ⟨x, rfl⟩; exact htoSeq_in x
  have hle := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_range_of_injective htoSeq_inj] at hle
  have hcard_prod : Nat.card ProdBox =
      ((17 * k).choose (10 * k)) ^ 5 * ((17 * k - 1).choose (10 * k - 1)) := by
    dsimp [ProdBox]
    rw [Nat.card_prod, Nat.card_fun, Nat.card_fin]
    have h1 := card_mono_box (10 * k) (7 * k)
    have h2 := card_mono_box (10 * k - 1) (7 * k)
    rw [show 10 * k + 7 * k = 17 * k by omega] at h1
    rw [show 10 * k - 1 + 7 * k = 17 * k - 1 by omega] at h2
    dsimp [Box]
    rw [h1, h2]
  rwa [hcard_prod] at hle

private lemma b_60k_exp_lower {k : ℕ} (hk : 1 ≤ k) :
    ((31 : ℝ) / 10) ^ (60 * k) ≤ (17 : ℝ) / 10 * ((17 * (k : ℝ) + 1) ^ 6) * (b (60 * k) : ℝ) := by
  have h1 := b_60k_choose_lower hk
  have hch_rel : 17 * (17 * k - 1).choose (10 * k - 1) = 10 * (17 * k).choose (10 * k) := by
    have h := Nat.add_one_mul_choose_eq (17 * k - 1) (10 * k - 1)
    rw [show 17 * k - 1 + 1 = 17 * k by omega, show 10 * k - 1 + 1 = 10 * k by omega] at h
    have h' : k * (17 * (17 * k - 1).choose (10 * k - 1)) = k * (10 * (17 * k).choose (10 * k)) := by
      linarith
    exact Nat.eq_of_mul_eq_mul_left (by omega) h'
  have h2 : 10 * ((17 * k).choose (10 * k)) ^ 6 ≤ 17 * b (60 * k) := by
    calc
      10 * ((17 * k).choose (10 * k)) ^ 6
        = ((17 * k).choose (10 * k)) ^ 5 * (10 * (17 * k).choose (10 * k)) := by ring
      _ = ((17 * k).choose (10 * k)) ^ 5 * (17 * (17 * k - 1).choose (10 * k - 1)) := by rw [hch_rel]
      _ = 17 * (((17 * k).choose (10 * k)) ^ 5 * (17 * k - 1).choose (10 * k - 1)) := by ring
      _ ≤ 17 * b (60 * k) := Nat.mul_le_mul_left 17 h1
  have h3 := choose_17k_lower k
  have h3_pow : (17 ^ (17 * k)) ^ 6 ≤
      ((17 * k + 1) * (17 * k).choose (10 * k) * 10 ^ (10 * k) * 7 ^ (7 * k)) ^ 6 :=
    Nat.pow_le_pow_left h3 6
  have hnum : (31 : ℕ) ^ 10 * 7 ^ 7 ≤ 17 ^ 17 := by norm_num
  have hnum_pow : ((31 : ℕ) ^ 10 * 7 ^ 7) ^ (6 * k) ≤ (17 ^ 17) ^ (6 * k) :=
    Nat.pow_le_pow_left hnum (6 * k)
  have hnat : 10 * (31 ^ (60 * k) * 7 ^ (42 * k)) ≤
      17 * (17 * k + 1) ^ 6 * (10 ^ (60 * k) * 7 ^ (42 * k)) * b (60 * k) := by
    have hL : 31 ^ (60 * k) * 7 ^ (42 * k) = ((31 : ℕ) ^ 10 * 7 ^ 7) ^ (6 * k) := by
      rw [mul_pow, ← pow_mul, ← pow_mul]; congr 2 <;> ring
    have hR1 : (17 ^ 17) ^ (6 * k) = (17 ^ (17 * k)) ^ 6 := by
      rw [← pow_mul, ← pow_mul]; congr 1; ring
    have hR2 : ((17 * k + 1) * (17 * k).choose (10 * k) * 10 ^ (10 * k) * 7 ^ (7 * k)) ^ 6 =
        (17 * k + 1) ^ 6 * ((17 * k).choose (10 * k)) ^ 6 * (10 ^ (60 * k) * 7 ^ (42 * k)) := by
      rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      have h10 : 10 * k * 6 = 60 * k := by ring
      have h7 : 7 * k * 6 = 42 * k := by ring
      rw [h10, h7]; ring
    calc
      10 * (31 ^ (60 * k) * 7 ^ (42 * k))
        = 10 * ((31 : ℕ) ^ 10 * 7 ^ 7) ^ (6 * k) := by rw [hL]
      _ ≤ 10 * (17 ^ 17) ^ (6 * k) := Nat.mul_le_mul_left 10 hnum_pow
      _ = 10 * (17 ^ (17 * k)) ^ 6 := by rw [hR1]
      _ ≤ 10 * ((17 * k + 1) * (17 * k).choose (10 * k) * 10 ^ (10 * k) * 7 ^ (7 * k)) ^ 6 :=
        Nat.mul_le_mul_left 10 h3_pow
      _ = (17 * k + 1) ^ 6 * (10 ^ (60 * k) * 7 ^ (42 * k)) * (10 * ((17 * k).choose (10 * k)) ^ 6) := by
        rw [hR2]; ring
      _ ≤ (17 * k + 1) ^ 6 * (10 ^ (60 * k) * 7 ^ (42 * k)) * (17 * b (60 * k)) :=
        Nat.mul_le_mul_left _ h2
      _ = 17 * (17 * k + 1) ^ 6 * (10 ^ (60 * k) * 7 ^ (42 * k)) * b (60 * k) := by ring
  have hcancel : 10 * 31 ^ (60 * k) ≤ 17 * (17 * k + 1) ^ 6 * 10 ^ (60 * k) * b (60 * k) := by
    have h7pos : 0 < 7 ^ (42 * k) := pow_pos (by norm_num) _
    have hnat' : (10 * 31 ^ (60 * k)) * 7 ^ (42 * k) ≤
        (17 * (17 * k + 1) ^ 6 * 10 ^ (60 * k) * b (60 * k)) * 7 ^ (42 * k) := by
      linarith
    exact Nat.le_of_mul_le_mul_right hnat' h7pos
  have hreal : (10 : ℝ) * (31 : ℝ) ^ (60 * k) ≤
      (17 : ℝ) * (17 * (k : ℝ) + 1) ^ 6 * (10 : ℝ) ^ (60 * k) * (b (60 * k) : ℝ) := by
    exact_mod_cast hcancel
  have h10pos : (0 : ℝ) < (10 : ℝ) ^ (60 * k) := pow_pos (by norm_num) _
  rw [div_pow, div_le_iff₀ h10pos]
  nlinarith

/-! Section 7: Analytic disproofs of both limit conjectures -/

private lemma not_tendsto_ratio_zero {f : ℕ → ℕ}
    (hfb : ∀ m : ℕ, 4 ≤ m → b m ≤ f (m + 10)) :
    ¬ Filter.Tendsto (fun n : ℕ => (f n : ℝ) / (b n : ℝ)) Filter.atTop (nhds 0) := by
  intro ht
  rw [Metric.tendsto_atTop] at ht
  obtain ⟨N₀, hN₀⟩ := ht (1 / (4 : ℝ) ^ 11) (by positivity)
  set N := max N₀ 4
  have hstep : ∀ n : ℕ, N ≤ n → 4 ^ 11 * f n ≤ b n := by
    intro n hn
    have hdist := hN₀ n (le_trans (le_max_left _ _) hn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
    have hbpos : (0 : ℝ) < (b n : ℝ) := by
      have := b_pos (le_trans (le_max_right _ _) hn); positivity
    rw [div_lt_iff₀ hbpos] at hdist
    have hr : ((4 ^ 11 * f n : ℕ) : ℝ) ≤ (b n : ℝ) := by
      push_cast
      have h4pos : (0 : ℝ) < (4 : ℝ) ^ 11 := by positivity
      have := (lt_div_iff₀' h4pos).mp (by linarith : (f n : ℝ) < (b n : ℝ) / (4 : ℝ) ^ 11)
      linarith
    exact_mod_cast hr
  have hjump : ∀ m : ℕ, N ≤ m → 4 ^ 11 * b m ≤ b (m + 10) := by
    intro m hm
    calc
      4 ^ 11 * b m ≤ 4 ^ 11 * f (m + 10) :=
        Nat.mul_le_mul_left _ (hfb m (le_trans (le_max_right _ _) hm))
      _ ≤ b (m + 10) := hstep (m + 10) (by omega)
  have hind : ∀ k : ℕ, 4 ^ (11 * k) * b N ≤ b (N + 10 * k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        4 ^ (11 * (k + 1)) * b N = 4 ^ 11 * (4 ^ (11 * k) * b N) := by
          rw [mul_add, mul_one, pow_add]; ring
        _ ≤ 4 ^ 11 * b (N + 10 * k) := Nat.mul_le_mul_left _ ih
        _ ≤ b (N + 10 * k + 10) := hjump (N + 10 * k) (by omega)
        _ = b (N + 10 * (k + 1)) := by congr 1
  have hcontra := hind (N + 1)
  have hbn : 1 ≤ b N := b_pos (le_max_right _ _)
  have hub := b_le_four_pow (N + 10 * (N + 1))
  have hpow_le : 4 ^ (11 * (N + 1)) ≤ 4 ^ (N + 10 * (N + 1)) := by
    calc
      4 ^ (11 * (N + 1)) ≤ 4 ^ (11 * (N + 1)) * b N := Nat.le_mul_of_pos_right _ hbn
      _ ≤ b (N + 10 * (N + 1)) := hcontra
      _ ≤ 4 ^ (N + 10 * (N + 1)) := hub
  have hexp : 11 * (N + 1) ≤ N + 10 * (N + 1) :=
    (Nat.pow_le_pow_iff_right (by omega : 1 < 4)).mp hpow_le
  omega

private lemma not_tendsto_ratio_three {f : ℕ → ℕ}
    (hfb : ∀ m : ℕ, 4 ≤ m → b m ≤ f (m + 10)) :
    ¬ Filter.Tendsto (fun n : ℕ => (f n : ℝ) / (f (n - 1) : ℝ)) Filter.atTop (nhds 3) := by
  intro ht
  rw [Metric.tendsto_atTop] at ht
  obtain ⟨N₀, hN₀⟩ := ht (1 / 20 : ℝ) (by positivity)
  set N := max N₀ 15
  have hstep : ∀ n : ℕ, N ≤ n → (f (n + 1) : ℝ) ≤ (61 / 20 : ℝ) * (f n : ℝ) := by
    intro n hn
    have hdist := hN₀ (n + 1) (by omega)
    rw [Real.dist_eq, abs_lt] at hdist
    have hdiv_le : (f (n + 1) : ℝ) / (f n : ℝ) ≤ 61 / 20 := by
      have := hdist.2
      simp only [Nat.add_sub_cancel] at this
      linarith
    have hfpos : (0 : ℝ) < (f n : ℝ) := by
      have h1 : 1 ≤ b (n - 10) := b_pos (by omega)
      have h2 : b (n - 10) ≤ f (n - 10 + 10) := hfb (n - 10) (by omega)
      rw [show n - 10 + 10 = n by omega] at h2
      have : 1 ≤ f n := le_trans h1 h2
      positivity
    exact (div_le_iff₀ hfpos).mp hdiv_le
  have hpow_ub : ∀ t : ℕ, (f (N + t) : ℝ) ≤ (f N : ℝ) * (61 / 20 : ℝ) ^ t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      calc
        (f (N + (t + 1)) : ℝ) = (f ((N + t) + 1) : ℝ) := by congr 1
        _ ≤ (61 / 20 : ℝ) * (f (N + t) : ℝ) := hstep (N + t) (by omega)
        _ ≤ (61 / 20 : ℝ) * ((f N : ℝ) * (61 / 20 : ℝ) ^ t) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
        _ = (f N : ℝ) * (61 / 20 : ℝ) ^ (t + 1) := by rw [pow_succ]; ring
  have hgt : (2 : ℝ) < ((62 : ℝ) / 61) ^ 60 := by norm_num
  have hC_bound : ∀ k : ℕ, N ≤ 60 * k + 10 → 1 ≤ k →
      (2 : ℝ) ^ k ≤ (17 / 10 : ℝ) * ((17 * (k : ℝ) + 1) ^ 6) *
        ((f N : ℝ) * (61 / 20 : ℝ) ^ 10) := by
    intro k hkN hk1
    have hlow := b_60k_exp_lower hk1
    have hbf : (b (60 * k) : ℝ) ≤ (f (60 * k + 10) : ℝ) := by
      exact_mod_cast hfb (60 * k) (by omega)
    have hfub : (f (60 * k + 10) : ℝ) ≤ (f N : ℝ) * (61 / 20 : ℝ) ^ (60 * k + 10 - N) := by
      have h := hpow_ub (60 * k + 10 - N)
      rwa [show N + (60 * k + 10 - N) = 60 * k + 10 by omega] at h
    have hpow_le : (61 / 20 : ℝ) ^ (60 * k + 10 - N) ≤ (61 / 20 : ℝ) ^ (60 * k + 10) := by
      apply pow_le_pow_right₀ (by norm_num)
      omega
    have hcomb : ((31 : ℝ) / 10) ^ (60 * k) ≤
        (17 / 10 : ℝ) * ((17 * (k : ℝ) + 1) ^ 6) *
        ((f N : ℝ) * (61 / 20 : ℝ) ^ 10) * ((61 / 20 : ℝ) ^ (60 * k)) := by
      have h1 : (b (60 * k) : ℝ) ≤ (f N : ℝ) * (61 / 20 : ℝ) ^ 10 * ((61 / 20 : ℝ) ^ (60 * k)) := by
        calc
          (b (60 * k) : ℝ) ≤ (f (60 * k + 10) : ℝ) := hbf
          _ ≤ (f N : ℝ) * (61 / 20 : ℝ) ^ (60 * k + 10 - N) := hfub
          _ ≤ (f N : ℝ) * (61 / 20 : ℝ) ^ (60 * k + 10) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
          _ = (f N : ℝ) * (61 / 20 : ℝ) ^ 10 * ((61 / 20 : ℝ) ^ (60 * k)) := by
            rw [pow_add]; ring
      have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ (17 / 10 : ℝ) * ((17 * (k : ℝ) + 1) ^ 6) by positivity)
      linarith
    have h61pos : (0 : ℝ) < (61 / 20 : ℝ) ^ (60 * k) := by positivity
    have hdiv : (((31 : ℝ) / 10) / (61 / 20 : ℝ)) ^ (60 * k) ≤
        (17 / 10 : ℝ) * ((17 * (k : ℝ) + 1) ^ 6) * ((f N : ℝ) * (61 / 20 : ℝ) ^ 10) := by
      rw [div_pow, div_le_iff₀ h61pos]
      exact hcomb
    have hratio : ((31 : ℝ) / 10) / (61 / 20 : ℝ) = 62 / 61 := by norm_num
    rw [hratio, pow_mul] at hdiv
    have h2le : (2 : ℝ) ^ k ≤ (((62 : ℝ) / 61) ^ 60) ^ k :=
      pow_le_pow_left₀ (by norm_num) hgt.le k
    exact h2le.trans hdiv
  set C : ℝ := (17 / 10 : ℝ) * ((f N : ℝ) * (61 / 20 : ℝ) ^ 10) + 1
  have hCpos : 0 < C := by positivity
  have hchoose7 : ∀ k : ℕ, 7 ≤ k → (k.choose 7 : ℝ) ≤ (2 : ℝ) ^ k := by
    intro k hk
    have hnat : k.choose 7 ≤ 2 ^ k := by
      have h1 : k.choose 7 ≤ ∑ j ∈ Finset.range (k + 1), k.choose j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      rwa [Nat.sum_range_choose] at h1
    exact_mod_cast hnat
  obtain ⟨K, hK⟩ := exists_nat_gt (5040 * 128 * (18 : ℝ) ^ 6 * C)
  let k := max (max K N) 14
  have hk1 : 1 ≤ k := by omega
  have hk14 : 14 ≤ k := le_max_right _ _
  have hkN : N ≤ 60 * k + 10 := by
    have : N ≤ k := le_trans (le_max_right K N) (le_max_left _ 14)
    omega
  have hkK : (5040 * 128 * (18 : ℝ) ^ 6 * C) < (k : ℝ) :=
    hK.trans_le (by exact_mod_cast le_trans (le_max_left K N) (le_max_left _ 14))
  have hup := hC_bound k hkN hk1
  have hlow7 := hchoose7 k (by omega)
  have hfact : k.choose 7 * 5040 = k * (k - 1) * (k - 2) * (k - 3) * (k - 4) * (k - 5) * (k - 6) := by
    have h1 := Nat.descFactorial_eq_factorial_mul_choose k 7
    rw [show Nat.factorial 7 = 5040 by norm_num] at h1
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one] at h1
    calc
      k.choose 7 * 5040 = 5040 * k.choose 7 := mul_comm _ _
      _ = (k - 6) * ((k - 5) * ((k - 4) * ((k - 3) * ((k - 2) * ((k - 1) * k))))) := h1.symm
      _ = k * (k - 1) * (k - 2) * (k - 3) * (k - 4) * (k - 5) * (k - 6) := by ring
  have hprod_ge : k ^ 7 ≤ 128 * (k * (k - 1) * (k - 2) * (k - 3) * (k - 4) * (k - 5) * (k - 6)) := by
    have h0 : k ≤ 2 * k := by omega
    have h1 : k ≤ 2 * (k - 1) := by omega
    have h2 : k ≤ 2 * (k - 2) := by omega
    have h3 : k ≤ 2 * (k - 3) := by omega
    have h4 : k ≤ 2 * (k - 4) := by omega
    have h5 : k ≤ 2 * (k - 5) := by omega
    have h6 : k ≤ 2 * (k - 6) := by omega
    have hmul : k * k * k * k * k * k * k ≤
        (2 * k) * (2 * (k - 1)) * (2 * (k - 2)) * (2 * (k - 3)) *
        (2 * (k - 4)) * (2 * (k - 5)) * (2 * (k - 6)) := by
      gcongr
    have hl : k ^ 7 = k * k * k * k * k * k * k := by ring
    have hr : (2 * k) * (2 * (k - 1)) * (2 * (k - 2)) * (2 * (k - 3)) *
        (2 * (k - 4)) * (2 * (k - 5)) * (2 * (k - 6)) =
        128 * (k * (k - 1) * (k - 2) * (k - 3) * (k - 4) * (k - 5) * (k - 6)) := by ring
    linarith
  have hk7_le : (k : ℝ) ^ 7 ≤ 5040 * 128 * (2 : ℝ) ^ k := by
    have hnat : k ^ 7 ≤ 5040 * 128 * k.choose 7 := by linarith
    have hreal : (k : ℝ) ^ 7 ≤ 5040 * 128 * (k.choose 7 : ℝ) := by exact_mod_cast hnat
    nlinarith
  have h17_le : (17 * (k : ℝ) + 1) ^ 6 ≤ (18 * (k : ℝ)) ^ 6 := by
    have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    gcongr; linarith
  have h2_le_C : (2 : ℝ) ^ k ≤ C * ((18 : ℝ) ^ 6 * (k : ℝ) ^ 6) := by
    have hmul18 : (18 * (k : ℝ)) ^ 6 = (18 : ℝ) ^ 6 * (k : ℝ) ^ 6 := by ring
    have hsubC : (17 / 10 : ℝ) * ((f N : ℝ) * (61 / 20 : ℝ) ^ 10) ≤ C := by dsimp only [C]; linarith
    calc
      (2 : ℝ) ^ k ≤ (17 / 10 : ℝ) * ((17 * (k : ℝ) + 1) ^ 6) *
          ((f N : ℝ) * (61 / 20 : ℝ) ^ 10) := hup
      _ = ((17 / 10 : ℝ) * ((f N : ℝ) * (61 / 20 : ℝ) ^ 10)) * ((17 * (k : ℝ) + 1) ^ 6) := by ring
      _ ≤ C * ((18 * (k : ℝ)) ^ 6) := by gcongr
      _ = C * ((18 : ℝ) ^ 6 * (k : ℝ) ^ 6) := by rw [hmul18]
  have hkpos : (0 : ℝ) < (k : ℝ) ^ 6 := by
    have hk_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    positivity
  have hfinal : (k : ℝ) ^ 7 ≤ (5040 * 128 * (18 : ℝ) ^ 6 * C) * (k : ℝ) ^ 6 := by
    calc
      (k : ℝ) ^ 7 ≤ 5040 * 128 * (2 : ℝ) ^ k := hk7_le
      _ ≤ 5040 * 128 * (C * ((18 : ℝ) ^ 6 * (k : ℝ) ^ 6)) := by gcongr
      _ = (5040 * 128 * (18 : ℝ) ^ 6 * C) * (k : ℝ) ^ 6 := by ring
  have hk7_eq : (k : ℝ) ^ 7 = (k : ℝ) * (k : ℝ) ^ 6 := by ring
  rw [hk7_eq] at hfinal
  have hstrict : (5040 * 128 * (18 : ℝ) ^ 6 * C) * (k : ℝ) ^ 6 < (k : ℝ) * (k : ℝ) ^ 6 :=
    mul_lt_mul_of_pos_right hkK hkpos
  linarith

private theorem main_solution : type_of% @OMA.S_oeis_a338513_c3.main := by
  have h_ham : ∀ m : ℕ, 4 ≤ m → b m ≤ aHamiltonian (m + 10) := fun m hm =>
    b_le_aHamiltonian_shift hm
  have h_1t : ∀ m : ℕ, 4 ≤ m → b m ≤ aOneTough (m + 10) := fun m hm =>
    (h_ham m hm).trans (aHamiltonian_le_aOneTough (m + 10))
  have h_algo : ∀ m : ℕ, 4 ≤ m → b m ≤ a (m + 10) := fun m hm =>
    (h_1t m hm).trans (aOneTough_le_a (m + 10))
  exact ⟨not_tendsto_ratio_three h_algo, not_tendsto_ratio_zero h_algo,
    not_tendsto_ratio_three h_1t, not_tendsto_ratio_zero h_1t,
    not_tendsto_ratio_three h_ham, not_tendsto_ratio_zero h_ham⟩

end OMA.P_oeis_a338513_c3

theorem OMA.solution : type_of% @OMA.S_oeis_a338513_c3.main :=
  OMA.P_oeis_a338513_c3.main_solution
