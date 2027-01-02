import OMAStatements.S_opg_the_bermond_thomassen_conjecture_c2

-- Reduction opg-the-bermond-thomassen-conjecture-c2.R1 of The Bermond-Thomassen Conjecture
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_opg_the_bermond_thomassen_conjecture_c2_R1

/-- The case `k = 2` for minimal configurations (known: Thomassen 1983). A finite nonempty loopless
digraph with every out-degree exactly `3`, without a proper nonempty vertex set closed under
out-neighbours, in which every nonempty vertex set inducing minimum out-degree at least `1` meets
every directed cycle, has two disjoint directed cycles. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V),
    (∀ v, ¬ G.Adj v v) → (∀ v, {w | G.Adj v w}.ncard = 3) →
    (∀ S : Set V, S.Nonempty → (∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S) → S = Set.univ) →
    (∀ S : Set V, S.Nonempty → (∀ x ∈ S, 1 ≤ {w | w ∈ S ∧ G.Adj x w}.ncard) →
      ∀ (m : ℕ) (c : Fin m → V),
        OMA.S_opg_the_bermond_thomassen_conjecture_c2.IsDirectedCycle G c → ∃ i, c i ∈ S) →
    ∃ (m : Fin 2 → ℕ) (c : (i : Fin 2) → Fin (m i) → V),
      (∀ i, OMA.S_opg_the_bermond_thomassen_conjecture_c2.IsDirectedCycle G (c i)) ∧
      ∀ i j, i ≠ j → Disjoint (Set.range (c i)) (Set.range (c j))

/-- The case `k ≥ 3` for minimal configurations. A finite nonempty loopless digraph with every
out-degree exactly `2k - 1`, without a proper nonempty vertex set closed under out-neighbours, in
which every nonempty vertex set inducing minimum out-degree at least `2k - 3` meets every directed
cycle, has `k` pairwise disjoint directed cycles. -/
def H2 : Prop :=
  ∀ (k : ℕ), 3 ≤ k → ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V),
    (∀ v, ¬ G.Adj v v) → (∀ v, {w | G.Adj v w}.ncard = 2 * k - 1) →
    (∀ S : Set V, S.Nonempty → (∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S) → S = Set.univ) →
    (∀ S : Set V, S.Nonempty → (∀ x ∈ S, 2 * k - 3 ≤ {w | w ∈ S ∧ G.Adj x w}.ncard) →
      ∀ (m : ℕ) (c : Fin m → V),
        OMA.S_opg_the_bermond_thomassen_conjecture_c2.IsDirectedCycle G c → ∃ i, c i ∈ S) →
    ∃ (m : Fin k → ℕ) (c : (i : Fin k) → Fin (m i) → V),
      (∀ i, OMA.S_opg_the_bermond_thomassen_conjecture_c2.IsDirectedCycle G (c i)) ∧
      ∀ i j, i ≠ j → Disjoint (Set.range (c i)) (Set.range (c j))

open OMA.S_opg_the_bermond_thomassen_conjecture_c2

theorem isDirectedCycle_iff {V : Type} (G : Digraph V) {m : ℕ} (c : Fin m → V) :
    IsDirectedCycle G c ↔ 2 ≤ m ∧ Function.Injective c ∧ ∀ i, G.Adj (c i) (c (finRotate m i)) :=
  Iff.rfl

theorem finRotate_val_eq {n : ℕ} (i : Fin n) : (finRotate n i).val = (i.val + 1) % n := by
  rcases n with _ | n
  · exact i.elim0
  · rw [coe_finRotate]
    split_ifs with h
    · subst h
      simp
    · have hne : i.val ≠ n := fun h' => h (Fin.ext h')
      have hlt := i.isLt
      rw [Nat.mod_eq_of_lt (by omega)]

/-- The case `k = 1`: a finite nonempty loopless digraph in which every vertex has an
out-neighbour contains a directed cycle (the orbit of a periodic point of a choice of
out-neighbours, cut at its minimal period). -/
theorem exists_cycle {V : Type} [Finite V] [Nonempty V] (G : Digraph V)
    (hloop : ∀ v, ¬ G.Adj v v) (hout : ∀ v, ∃ w, G.Adj v w) :
    ∃ (m : ℕ) (c : Fin m → V), IsDirectedCycle G c := by
  choose f hf using hout
  obtain ⟨x₀⟩ := ‹Nonempty V›
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => f^[n] x₀)
  have key : ∃ y, y ∈ Function.periodicPts f := by
    rcases lt_or_gt_of_ne hij with h | h
    · refine ⟨f^[i] x₀, Function.mk_mem_periodicPts (n := j - i) (by omega) ?_⟩
      show f^[j - i] (f^[i] x₀) = f^[i] x₀
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel h.le]
      exact heq.symm
    · refine ⟨f^[j] x₀, Function.mk_mem_periodicPts (n := i - j) (by omega) ?_⟩
      show f^[i - j] (f^[j] x₀) = f^[j] x₀
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel h.le]
      exact heq
  obtain ⟨y, hy⟩ := key
  have hp0 : 0 < Function.minimalPeriod f y := Function.minimalPeriod_pos_of_mem_periodicPts hy
  have hp1 : Function.minimalPeriod f y ≠ 1 := by
    intro h1
    have h := Function.iterate_minimalPeriod (f := f) (x := y)
    rw [h1, Function.iterate_one] at h
    have := hf y
    rw [h] at this
    exact hloop y this
  refine ⟨Function.minimalPeriod f y, fun t => f^[t.val] y, ?_⟩
  refine (isDirectedCycle_iff G _).2 ⟨by omega, ?_, ?_⟩
  · intro a b hab
    exact Fin.ext (Function.iterate_injOn_Iio_minimalPeriod a.isLt b.isLt hab)
  · intro t
    show G.Adj (f^[t.val] y) (f^[(finRotate _ t).val] y)
    rw [finRotate_val_eq, Function.iterate_mod_minimalPeriod_eq, Function.iterate_succ_apply']
    exact hf _

theorem isDirectedCycle_mono {V : Type} {G H : Digraph V} (hHG : ∀ a b, H.Adj a b → G.Adj a b)
    {m : ℕ} {c : Fin m → V} (hc : IsDirectedCycle H c) : IsDirectedCycle G c := by
  obtain ⟨h2, hinj, hadj⟩ := (isDirectedCycle_iff H c).1 hc
  exact (isDirectedCycle_iff G c).2 ⟨h2, hinj, fun i => hHG _ _ (hadj i)⟩

/-- Out-neighbourhoods in a digraph induced on a vertex set `S`. -/
theorem ncard_induced {V : Type} (G : Digraph V) (S : Set V) (G' : Digraph S)
    (hG' : ∀ a b, G'.Adj a b ↔ G.Adj a.1 b.1) (v : S) :
    {w : S | G'.Adj v w}.ncard = ({w | G.Adj v.1 w} ∩ S).ncard := by
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
  congr 1
  ext w
  simp only [Set.mem_image, Set.mem_setOf_eq, Set.mem_inter_iff, hG']
  constructor
  · rintro ⟨w', hw', rfl⟩
    exact ⟨hw', w'.2⟩
  · rintro ⟨hw, hwS⟩
    exact ⟨⟨w, hwS⟩, hw, rfl⟩

/-- Disjoint directed cycles of a subdigraph on `S` give disjoint directed cycles of `G` in `S`. -/
theorem lift_family {V : Type} (G : Digraph V) (S : Set V) (G' : Digraph S)
    (hG' : ∀ a b, G'.Adj a b → G.Adj a.1 b.1) (k : ℕ)
    (cs : Fin k → Σ m : ℕ, (Fin m → S))
    (hc : ∀ i, IsDirectedCycle G' (cs i).2)
    (hd : ∀ i j, i ≠ j → Disjoint (Set.range (cs i).2) (Set.range (cs j).2)) :
    ∃ cs' : Fin k → Σ m : ℕ, (Fin m → V), (∀ i, IsDirectedCycle G (cs' i).2) ∧
      (∀ i j, i ≠ j → Disjoint (Set.range (cs' i).2) (Set.range (cs' j).2)) ∧
      ∀ i, Set.range (cs' i).2 ⊆ S := by
  refine ⟨fun i => ⟨(cs i).1, fun t => ((cs i).2 t).1⟩, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨h2, hinj, hadj⟩ := (isDirectedCycle_iff _ _).1 (hc i)
    exact (isDirectedCycle_iff _ _).2
      ⟨h2, Subtype.val_injective.comp hinj, fun t => hG' _ _ (hadj t)⟩
  · intro i j hij
    rw [Set.disjoint_left]
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    exact Set.disjoint_left.mp (hd i j hij) ⟨a, rfl⟩ ⟨b, Subtype.ext hb⟩
  · intro i
    rintro _ ⟨a, rfl⟩
    exact ((cs i).2 a).2

/-- Adding one more directed cycle inside `T` to a family of disjoint cycles avoiding `T`. -/
theorem add_cycle {V : Type} (G : Digraph V) (k : ℕ) (T : Set V)
    (cs : Fin k → Σ m : ℕ, (Fin m → V))
    (hc : ∀ i, IsDirectedCycle G (cs i).2)
    (hd : ∀ i j, i ≠ j → Disjoint (Set.range (cs i).2) (Set.range (cs j).2))
    (hT : ∀ i, Disjoint (Set.range (cs i).2) T)
    {p : ℕ} (d : Fin p → V) (hdc : IsDirectedCycle G d) (hdT : Set.range d ⊆ T) :
    ∃ cs' : Fin (k + 1) → Σ m : ℕ, (Fin m → V), (∀ i, IsDirectedCycle G (cs' i).2) ∧
      ∀ i j, i ≠ j → Disjoint (Set.range (cs' i).2) (Set.range (cs' j).2) := by
  refine ⟨Fin.cons ⟨p, d⟩ cs, ?_, ?_⟩
  · intro i
    induction i using Fin.cases with
    | zero => rw [Fin.cons_zero]; exact hdc
    | succ i => rw [Fin.cons_succ]; exact hc i
  · intro i j hij
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ j =>
        rw [Fin.cons_zero, Fin.cons_succ]
        exact Set.disjoint_of_subset_left hdT (hT j).symm
    | succ i =>
      induction j using Fin.cases with
      | zero =>
        rw [Fin.cons_zero, Fin.cons_succ]
        exact Set.disjoint_of_subset_right hdT (hT i)
      | succ j =>
        rw [Fin.cons_succ, Fin.cons_succ]
        exact hd i j (fun h => hij (by rw [h]))

theorem card_lt_of_ne_univ {V : Type} [Finite V] {S : Set V} (h : S ≠ Set.univ) :
    Nat.card S < Nat.card V := by
  rw [Nat.card_coe_set_eq, ← Set.ncard_univ]
  exact Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr h)

/-- The two hypotheses together cover every `k ≥ 2` in the minimal configuration. -/
theorem minimal_case (h1 : H1) (h2 : H2) (k : ℕ) (hk : 2 ≤ k) (V : Type) [Fintype V]
    [Nonempty V] (G : Digraph V) (hloop : ∀ v, ¬ G.Adj v v)
    (hdeg : ∀ v, {w | G.Adj v w}.ncard = 2 * k - 1)
    (hstrong : ∀ S : Set V, S.Nonempty → (∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S) → S = Set.univ)
    (hcheap : ∀ S : Set V, S.Nonempty → (∀ x ∈ S, 2 * k - 3 ≤ {w | w ∈ S ∧ G.Adj x w}.ncard) →
      ∀ (m : ℕ) (c : Fin m → V), IsDirectedCycle G c → ∃ i, c i ∈ S) :
    ∃ (m : Fin k → ℕ) (c : (i : Fin k) → Fin (m i) → V),
      (∀ i, IsDirectedCycle G (c i)) ∧
      ∀ i j, i ≠ j → Disjoint (Set.range (c i)) (Set.range (c j)) := by
  rcases Nat.lt_or_ge k 3 with hk3 | hk3
  · obtain rfl : k = 2 := by omega
    exact h1 V G hloop (fun v => by have := hdeg v; omega) hstrong
      (fun S hS hSdeg => hcheap S hS (fun x hx => by have := hSdeg x hx; omega))
  · exact h2 k hk3 V G hloop hdeg hstrong hcheap

/-- Strong induction on the number of vertices. For `k ≥ 2` the out-degrees are first trimmed to
exactly `2k - 1`; a proper nonempty out-closed vertex set is handled recursively; so is a nonempty
vertex set inducing minimum out-degree `2(k - 1) - 1` together with a directed cycle avoiding it
(for instance the complement of a `2`-cycle); what remains is the minimal configuration. -/
theorem aux (h1 : H1) (h2 : H2) : ∀ (n : ℕ) (V : Type) [Finite V] [Nonempty V], Nat.card V = n →
    ∀ (k : ℕ), 0 < k → ∀ (G : Digraph V), (∀ v, ¬ G.Adj v v) →
      (∀ v, 2 * k - 1 ≤ {w | G.Adj v w}.ncard) →
      ∃ cs : Fin k → Σ m : ℕ, (Fin m → V), (∀ i, IsDirectedCycle G (cs i).2) ∧
        ∀ i j, i ≠ j → Disjoint (Set.range (cs i).2) (Set.range (cs j).2) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ hn k hk G hloop hdeg
  rcases Nat.lt_or_ge k 2 with hk1 | hk2
  · obtain rfl : k = 1 := by omega
    obtain ⟨m, c, hc⟩ := exists_cycle G hloop (fun v =>
      Set.nonempty_of_ncard_ne_zero (s := {w | G.Adj v w}) (by have := hdeg v; omega))
    exact ⟨fun _ => ⟨m, c⟩, fun _ => hc, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨H, hHG, hHdeg⟩ : ∃ H : Digraph V, (∀ a b, H.Adj a b → G.Adj a b) ∧
      ∀ v, {w | H.Adj v w}.ncard = 2 * (k' + 1) - 1 := by
    choose T hT hTc using fun v => Set.exists_subset_card_eq (hdeg v)
    exact ⟨⟨fun a b => b ∈ T a⟩, fun a b h => hT a h, hTc⟩
  have hHloop : ∀ v, ¬ H.Adj v v := fun v h => hloop v (hHG v v h)
  suffices hsuff : ∃ cs : Fin (k' + 1) → Σ m : ℕ, (Fin m → V),
      (∀ i, IsDirectedCycle H (cs i).2) ∧
      ∀ i j, i ≠ j → Disjoint (Set.range (cs i).2) (Set.range (cs j).2) by
    obtain ⟨cs, hc, hd⟩ := hsuff
    exact ⟨cs, fun i => isDirectedCycle_mono hHG (hc i), hd⟩
  by_cases hA : ∃ S : Set V, S.Nonempty ∧ (∀ x ∈ S, ∀ y, H.Adj x y → y ∈ S) ∧ S ≠ Set.univ
  · obtain ⟨S, hSne, hScl, hSu⟩ := hA
    have : Nonempty S := hSne.to_subtype
    have hlt : Nat.card S < n := hn ▸ card_lt_of_ne_univ hSu
    let G' : Digraph S := ⟨fun a b => H.Adj a.1 b.1⟩
    obtain ⟨cs, hc, hd⟩ := ih _ hlt S rfl (k' + 1) hk G' (fun v => hHloop v.1) (fun v => by
      rw [ncard_induced H S G' (fun a b => Iff.rfl) v,
        Set.inter_eq_left.mpr (show {w | H.Adj v.1 w} ⊆ S from fun w hw => hScl v.1 v.2 w hw),
        hHdeg])
    obtain ⟨cs', hc', hd', -⟩ := lift_family H S G' (fun a b h => h) _ cs hc hd
    exact ⟨cs', hc', hd'⟩
  by_cases hB : ∃ S : Set V, S.Nonempty ∧
      (∀ x ∈ S, 2 * (k' + 1) - 3 ≤ {w | w ∈ S ∧ H.Adj x w}.ncard) ∧
      ∃ (m : ℕ) (c : Fin m → V), IsDirectedCycle H c ∧ ∀ i, c i ∉ S
  · obtain ⟨S, hSne, hSdeg, m, c, hc, hcS⟩ := hB
    have hm := ((isDirectedCycle_iff H c).1 hc).1
    have : Nonempty S := hSne.to_subtype
    have hSu : S ≠ Set.univ := fun h => hcS ⟨0, by omega⟩ (h ▸ Set.mem_univ _)
    have hlt : Nat.card S < n := hn ▸ card_lt_of_ne_univ hSu
    let G' : Digraph S := ⟨fun a b => H.Adj a.1 b.1⟩
    obtain ⟨cs, hcs, hd⟩ := ih _ hlt S rfl k' (by omega) G' (fun v => hHloop v.1) (fun v => by
      rw [ncard_induced H S G' (fun a b => Iff.rfl) v]
      have h1 := hSdeg v.1 v.2
      have h3 : {w | H.Adj v.1 w} ∩ S = {w | w ∈ S ∧ H.Adj v.1 w} := by
        ext w
        simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
        exact and_comm
      rw [h3]
      omega)
    obtain ⟨cs', hc', hd', hsub⟩ := lift_family H S G' (fun a b h => h) _ cs hcs hd
    exact add_cycle H k' Sᶜ cs' hc' hd'
      (fun i => Set.disjoint_of_subset_left (hsub i) disjoint_compl_right) c hc
      (by rintro _ ⟨i, rfl⟩; exact hcS i)
  have := Fintype.ofFinite V
  obtain ⟨mm, cc, hcc, hdd⟩ := minimal_case h1 h2 (k' + 1) (by omega) V H hHloop hHdeg
    (fun S hS hcl => by
      by_contra hne
      exact hA ⟨S, hS, hcl, hne⟩)
    (fun S hS hSdeg m c hc => by
      by_contra hno
      exact hB ⟨S, hS, hSdeg, m, c, hc, fun i hi => hno ⟨i, hi⟩⟩)
  exact ⟨fun i => ⟨mm i, cc i⟩, hcc, hdd⟩

theorem main : H1 → H2 → type_of% @OMA.S_opg_the_bermond_thomassen_conjecture_c2.main := by
  intro h1 h2 k hk V _ _ G hloop hdeg
  obtain ⟨cs, hc, hd⟩ := aux h1 h2 (Nat.card V) V rfl k hk G hloop hdeg
  exact ⟨fun i => (cs i).1, fun i => (cs i).2, hc, hd⟩

end OMA.R_opg_the_bermond_thomassen_conjecture_c2_R1
