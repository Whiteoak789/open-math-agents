import OMAReductions.R_opg_the_bermond_thomassen_conjecture_c2_R1

-- Step opg-the-bermond-thomassen-conjecture-c2.R1.H1: hypothesis H1 of reduction opg-the-bermond-thomassen-conjecture-c2.R1
-- Credit: @megasnappyjay
-- Mathematical proof follows Carsten Thomassen, "Disjoint cycles in digraphs",
-- Combinatorica 3 (1983), 393-396, and the arc-dominated oriented graph argument in
-- Nicolas Lichiardopol, Attila Pór, and Jean-Sébastien Sereni,
-- "A step toward the Bermond-Thomassen conjecture about disjoint cycles in digraphs",
-- SIAM J. Discrete Math. 23 (2009), 979-992 (https://hal.science/hal-00487102v1),
-- Property (B) and Proposition 4.

namespace BermondThomassenK2

open OMA.S_opg_the_bermond_thomassen_conjecture_c2
open OMA.R_opg_the_bermond_thomassen_conjecture_c2_R1

def TwoDisjointCycles {V : Type} (G : Digraph V) : Prop :=
  ∃ (m₁ m₂ : ℕ) (c₁ : Fin m₁ → V) (c₂ : Fin m₂ → V),
    IsDirectedCycle G c₁ ∧ IsDirectedCycle G c₂ ∧
    Disjoint (Set.range c₁) (Set.range c₂)

lemma twoDisjointCycles_mono {V : Type} {G H : Digraph V} (hHG : ∀ a b, H.Adj a b → G.Adj a b)
    (h : TwoDisjointCycles H) : TwoDisjointCycles G := by
  rcases h with ⟨m₁, m₂, c₁, c₂, hc₁, hc₂, hd⟩
  exact ⟨m₁, m₂, c₁, c₂, isDirectedCycle_mono hHG hc₁, isDirectedCycle_mono hHG hc₂, hd⟩

lemma twoDisjointCycles_to_fin2 {V : Type} {G : Digraph V} (h : TwoDisjointCycles G) :
    ∃ (m : Fin 2 → ℕ) (c : (i : Fin 2) → Fin (m i) → V),
      (∀ i, IsDirectedCycle G (c i)) ∧
      ∀ i j, i ≠ j → Disjoint (Set.range (c i)) (Set.range (c j)) := by
  rcases h with ⟨m₁, m₂, c₁, c₂, hc₁, hc₂, hdisj⟩
  let m : Fin 2 → ℕ
    | ⟨0, _⟩ => m₁
    | ⟨1, _⟩ => m₂
  let c : (i : Fin 2) → Fin (m i) → V
    | ⟨0, _⟩ => c₁
    | ⟨1, _⟩ => c₂
  refine ⟨m, c, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hc₁
    · exact hc₂
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hdisj
    · exact hdisj.symm
    · exact (hij rfl).elim

lemma mod_add_inj {m s a b : ℕ} (ha : a < m) (hb : b < m)
    (h : (s + a) % m = (s + b) % m) : a = b := by
  have hme : s + a ≡ s + b [MOD m] := h
  have hme' : a ≡ b [MOD m] := Nat.ModEq.add_left_cancel' s hme
  change a % m = b % m at hme'
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hme'

lemma finRotate_iterate_val {m : ℕ} (k : ℕ) (i : Fin m) :
    ((finRotate m)^[k] i).val = (i.val + k) % m := by
  induction k generalizing i with
  | zero =>
    simp [Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, finRotate_val_eq]
    have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; exact i.elim0)
    rw [Nat.add_mod, Nat.mod_mod_of_dvd _ dvd_rfl, ← Nat.add_mod, Nat.add_assoc, Nat.add_comm 1 k]

lemma finRotate_iterate_self {m : ℕ} (i : Fin m) :
    (finRotate m)^[m] i = i := by
  apply Fin.ext
  rw [finRotate_iterate_val, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

lemma equiv_symm_iterate_apply_iterate {α : Type*} (e : α ≃ α) (k : ℕ) (x : α) :
    (e.symm)^[k] (e^[k] x) = x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', Equiv.symm_apply_apply, ih]

lemma finRotate_symm_iterate_self {m : ℕ} (i : Fin m) :
    ((finRotate m).symm)^[m] i = i := by
  have h := equiv_symm_iterate_apply_iterate (finRotate m) m i
  rwa [finRotate_iterate_self] at h

lemma reverse_cycle {V : Type} {G : Digraph V} {m : ℕ} {c : Fin m → V}
    (hc : IsDirectedCycle ⟨fun a b => G.Adj b a⟩ c) :
    ∃ c' : Fin m → V, IsDirectedCycle G c' ∧ Set.range c' ⊆ Set.range c := by
  obtain ⟨hm, hinj, hadj⟩ := (isDirectedCycle_iff _ c).1 hc
  let rev : Fin m → Fin m := fun i => ⟨m - 1 - i.val, by omega⟩
  have hrev_inj : Function.Injective rev := by
    intro a b hab
    have hval : m - 1 - a.val = m - 1 - b.val := congrArg Fin.val hab
    exact Fin.ext (by omega)
  have hrev_rot : ∀ i : Fin m, finRotate m (rev (finRotate m i)) = rev i := by
    intro i
    apply Fin.ext
    rw [finRotate_val_eq]
    dsimp [rev]
    rw [finRotate_val_eq]
    by_cases hlast : i.val + 1 = m
    · rw [hlast, Nat.mod_self, Nat.sub_zero, Nat.sub_add_cancel (by omega), Nat.mod_self]
      omega
    · have hlt : i.val + 1 < m := by omega
      rw [Nat.mod_eq_of_lt hlt]
      have hlt2 : m - 1 - (i.val + 1) + 1 < m := by omega
      rw [Nat.mod_eq_of_lt hlt2]
      omega
  refine ⟨fun i => c (rev i), ?_, ?_⟩
  · refine (isDirectedCycle_iff G _).2 ⟨hm, hinj.comp hrev_inj, ?_⟩
    intro i
    have h := hadj (rev (finRotate m i))
    rw [hrev_rot i] at h
    exact h
  · rintro _ ⟨i, rfl⟩
    exact ⟨rev i, rfl⟩

lemma exists_disjoint_of_two_cycle {V : Type} [Fintype V] (G : Digraph V)
    (hloop : ∀ v, ¬ G.Adj v v) (hdeg : ∀ v, 3 ≤ {w | G.Adj v w}.ncard)
    {u v : V} (huv : G.Adj u v) (hvu : G.Adj v u) : TwoDisjointCycles G := by
  have hne : u ≠ v := fun h => hloop u (h ▸ huv)
  let c₁ : Fin 2 → V
    | ⟨0, _⟩ => u
    | ⟨1, _⟩ => v
  have hc₁ : IsDirectedCycle G c₁ := by
    refine (isDirectedCycle_iff G c₁).2 ⟨le_rfl, ?_, ?_⟩
    · intro a b hab
      fin_cases a <;> fin_cases b
      · rfl
      · exact (hne hab).elim
      · exact (hne.symm hab).elim
      · rfl
    · intro k
      fin_cases k
      · exact huv
      · exact hvu
  have hrange1 : Set.range c₁ = ({u, v} : Set V) := by
    ext x
    constructor
    · rintro ⟨⟨_ | _ | k, hk⟩, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · omega
    · rintro (rfl | rfl)
      · exact ⟨⟨0, by decide⟩, rfl⟩
      · exact ⟨⟨1, by decide⟩, rfl⟩
  have hcard_pair : ({u, v} : Set V).ncard ≤ 2 :=
    (Set.ncard_insert_le u {v}).trans (by simp)
  have hex_outside : ∀ x : V, ∃ w : V, G.Adj x w ∧ w ∉ ({u, v} : Set V) := by
    intro x
    by_contra h
    push Not at h
    have hsub : {w | G.Adj x w} ⊆ ({u, v} : Set V) := fun w hw => h w hw
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    have hx3 := hdeg x
    omega
  let S : Set V := ({u, v} : Set V)ᶜ
  obtain ⟨w₀, _, hw₀⟩ := hex_outside u
  have : Nonempty S := ⟨⟨w₀, hw₀⟩⟩
  let G_S : Digraph S := ⟨fun a b => G.Adj a.1 b.1⟩
  obtain ⟨m₂, c₂', hc₂'⟩ := exists_cycle G_S (fun a => hloop a.1) (fun a => by
    obtain ⟨w, hw, hwS⟩ := hex_outside a.1
    exact ⟨⟨w, hwS⟩, hw⟩)
  obtain ⟨hm₂, hinj₂, hadj₂⟩ := (isDirectedCycle_iff G_S c₂').1 hc₂'
  refine ⟨2, m₂, c₁, fun i => (c₂' i).1, hc₁,
    (isDirectedCycle_iff G _).2 ⟨hm₂, Subtype.val_injective.comp hinj₂, hadj₂⟩, ?_⟩
  rw [hrange1, Set.disjoint_left]
  rintro x hx ⟨i, rfl⟩
  exact (c₂' i).2 hx

lemma lift_cycle_avoid_v {V : Type} {G : Digraph V} {u v : V}
    {m : ℕ} {c' : Fin m → {x : V // x ≠ u}}
    (hc' : IsDirectedCycle ⟨fun x z => G.Adj x.1 z.1 ∨ (z.1 = v ∧ G.Adj x.1 u)⟩ c')
    (havoid : ∀ i, (c' i).1 ≠ v) :
    IsDirectedCycle G (fun i => (c' i).1) := by
  obtain ⟨hm, hinj, hadj⟩ := (isDirectedCycle_iff _ c').1 hc'
  refine (isDirectedCycle_iff G _).2 ⟨hm, Subtype.val_injective.comp hinj, fun i => ?_⟩
  rcases hadj i with h | ⟨hv, _⟩
  · exact h
  · exact (havoid (finRotate m i) hv).elim

lemma lift_cycle_general {V : Type} {G : Digraph V} {u v : V} (huv : G.Adj u v)
    {m : ℕ} {c' : Fin m → {x : V // x ≠ u}}
    (hc' : IsDirectedCycle ⟨fun x z => G.Adj x.1 z.1 ∨ (z.1 = v ∧ G.Adj x.1 u)⟩ c') :
    ∃ (m' : ℕ) (c : Fin m' → V), IsDirectedCycle G c ∧
      Set.range c ⊆ (Subtype.val '' Set.range c') ∪ {u} := by
  obtain ⟨hm, hinj, hadj⟩ := (isDirectedCycle_iff _ c').1 hc'
  by_cases hall : ∀ i, G.Adj (c' i).1 (c' (finRotate m i)).1
  · refine ⟨m, fun i => (c' i).1,
      (isDirectedCycle_iff G _).2 ⟨hm, Subtype.val_injective.comp hinj, hall⟩, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact Or.inl ⟨c' i, ⟨i, rfl⟩, rfl⟩
  push Not at hall
  obtain ⟨i₀, hi₀⟩ := hall
  have hi₀_spec : (c' (finRotate m i₀)).1 = v ∧ G.Adj (c' i₀).1 u := by
    rcases hadj i₀ with h | h
    · exact (hi₀ h).elim
    · exact h
  have hm_pos : 0 < m := by omega
  let idx : Fin m → Fin m := fun k => ⟨(i₀.val + 1 + k.val) % m, Nat.mod_lt _ hm_pos⟩
  let d : Fin m → {x : V // x ≠ u} := fun k => c' (idx k)
  have hidx_inj : Function.Injective idx := by
    intro a b hab
    exact Fin.ext (mod_add_inj a.isLt b.isLt (congrArg Fin.val hab))
  have hd_inj : Function.Injective d := hinj.comp hidx_inj
  have hidx0 : idx ⟨0, hm_pos⟩ = finRotate m i₀ := by
    apply Fin.ext
    dsimp [idx]
    rw [finRotate_val_eq, Nat.add_zero]
  have hidx_last : idx ⟨m - 1, by omega⟩ = i₀ := by
    apply Fin.ext
    dsimp [idx]
    rw [show i₀.val + 1 + (m - 1) = i₀.val + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i₀.isLt]
  have hidx_step : ∀ (k : ℕ) (hk : k + 1 < m),
      finRotate m (idx ⟨k, by omega⟩) = idx ⟨k + 1, hk⟩ := by
    intro k hk
    apply Fin.ext
    rw [finRotate_val_eq]
    dsimp [idx]
    rw [Nat.add_mod, Nat.mod_mod_of_dvd _ dvd_rfl, ← Nat.add_mod]
    rfl
  have hd_step : ∀ (k : ℕ) (hk : k + 1 < m), G.Adj (d ⟨k, by omega⟩).1 (d ⟨k + 1, hk⟩).1 := by
    intro k hk
    have hstep := hadj (idx ⟨k, by omega⟩)
    rw [hidx_step k hk] at hstep
    rcases hstep with h | ⟨hv, _⟩
    · exact h
    · have heq : idx ⟨k + 1, hk⟩ = finRotate m i₀ := by
        apply hinj
        apply Subtype.ext
        exact hv.trans hi₀_spec.1.symm
      rw [← hidx0] at heq
      have h0 : (⟨k + 1, hk⟩ : Fin m) = ⟨0, hm_pos⟩ := hidx_inj heq
      have : k + 1 = 0 := congrArg Fin.val h0
      omega
  let c : Fin (m + 1) → V := fun k => if hk : k.val < m then (d ⟨k.val, hk⟩).1 else u
  refine ⟨m + 1, c, ?_, ?_⟩
  · refine (isDirectedCycle_iff G c).2 ⟨by omega, ?_, ?_⟩
    · intro a b hab
      dsimp only [c] at hab
      split_ifs at hab with ha hb hb
      · have hval : (⟨a.val, ha⟩ : Fin m) = ⟨b.val, hb⟩ := hd_inj (Subtype.ext hab)
        exact Fin.ext (congrArg (Fin.val (n := m)) hval)
      · exact ((d ⟨a.val, ha⟩).2 hab).elim
      · exact ((d ⟨b.val, hb⟩).2 hab.symm).elim
      · exact Fin.ext (by omega)
    · intro k
      by_cases h1 : k.val + 1 < m
      · have hk : k.val < m := by omega
        have hrot : (finRotate (m + 1) k).val = k.val + 1 := by
          rw [finRotate_val_eq, Nat.mod_eq_of_lt (by omega)]
        have hk' : (finRotate (m + 1) k).val < m := by omega
        have hck : c k = (d ⟨k.val, hk⟩).1 := dif_pos hk
        have hck' : c (finRotate (m + 1) k) = (d ⟨k.val + 1, h1⟩).1 := by
          dsimp only [c]
          rw [dif_pos hk']
          congr 2
          exact Fin.ext hrot
        rw [hck, hck']
        exact hd_step k.val h1
      · by_cases h2 : k.val < m
        · have hkm : k.val = m - 1 := by omega
          have hrot : (finRotate (m + 1) k).val = m := by
            rw [finRotate_val_eq, show k.val + 1 = m by omega, Nat.mod_eq_of_lt (by omega)]
          have hck : c k = (c' i₀).1 := by
            dsimp only [c]
            rw [dif_pos h2]
            have hfin : (⟨k.val, h2⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext hkm
            rw [hfin]
            dsimp only [d]
            rw [hidx_last]
          have hck' : c (finRotate (m + 1) k) = u := by
            dsimp only [c]
            rw [dif_neg (by omega)]
          rw [hck, hck']
          exact hi₀_spec.2
        · have hkm : k.val = m := by omega
          have hrot : (finRotate (m + 1) k).val = 0 := by
            rw [finRotate_val_eq, hkm, Nat.mod_self]
          have hck : c k = u := dif_neg h2
          have hck' : c (finRotate (m + 1) k) = v := by
            dsimp only [c]
            rw [dif_pos (by omega)]
            have hfin : (⟨(finRotate (m + 1) k).val, by omega⟩ : Fin m) = ⟨0, hm_pos⟩ :=
              Fin.ext hrot
            rw [hfin]
            dsimp only [d]
            rw [hidx0]
            exact hi₀_spec.1
          rw [hck, hck']
          exact huv
  · rintro _ ⟨k, rfl⟩
    dsimp only [c]
    split_ifs with hk
    · exact Or.inl ⟨d ⟨k.val, hk⟩, ⟨idx ⟨k.val, hk⟩, rfl⟩, rfl⟩
    · exact Or.inr rfl

lemma shortest_cycle_induced {V : Type} (G : Digraph V) (hloop : ∀ v, ¬ G.Adj v v)
    {m : ℕ} {c : Fin m → V} (hc : IsDirectedCycle G c)
    (hmin : ∀ m' < m, ¬ ∃ c' : Fin m' → V, IsDirectedCycle G c') :
    ∀ i j : Fin m, G.Adj (c i) (c j) → j = finRotate m i := by
  obtain ⟨hm, hinj, hadj⟩ := (isDirectedCycle_iff G c).1 hc
  intro i j hij
  by_contra hne
  have hji : j ≠ i := fun h => hloop (c i) (h ▸ hij)
  have hji_val : j.val ≠ i.val := fun h => hji (Fin.ext h)
  have hm_pos : 0 < m := by omega
  let r : ℕ := (i.val + m - j.val) % m
  have hr_ge : 1 ≤ r := by
    dsimp only [r]
    by_cases hlt : j.val < i.val
    · rw [show i.val + m - j.val = m + (i.val - j.val) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega
  have hjr : (j.val + r) % m = i.val := by
    by_cases hlt : j.val < i.val
    · have hr_eq : r = i.val - j.val := by
        dsimp only [r]
        rw [show i.val + m - j.val = m + (i.val - j.val) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega)]
      rw [hr_eq, show j.val + (i.val - j.val) = i.val by omega, Nat.mod_eq_of_lt i.isLt]
    · have hr_eq : r = i.val + m - j.val := by
        dsimp only [r]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hr_eq, show j.val + (i.val + m - j.val) = i.val + m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  have hr_lt : r + 1 < m := by
    have hr_le : r < m := Nat.mod_lt _ hm_pos
    by_contra hge
    have hrm : r = m - 1 := by omega
    apply hne
    apply Fin.ext
    rw [finRotate_val_eq, ← hjr, hrm]
    rw [Nat.add_mod, Nat.mod_mod_of_dvd _ dvd_rfl, ← Nat.add_mod,
      show j.val + (m - 1) + 1 = j.val + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  let c' : Fin (r + 1) → V := fun t => c ⟨(j.val + t.val) % m, Nat.mod_lt _ hm_pos⟩
  apply hmin (r + 1) hr_lt
  refine ⟨c', (isDirectedCycle_iff G c').2 ⟨by omega, ?_, ?_⟩⟩
  · intro a b hab
    have hval := congrArg Fin.val (hinj hab)
    exact Fin.ext (mod_add_inj (by omega) (by omega) hval)
  · intro t
    by_cases ht : t.val < r
    · have hrot : (finRotate (r + 1) t).val = t.val + 1 := by
        rw [finRotate_val_eq, Nat.mod_eq_of_lt (by omega)]
      have hidx : (⟨(j.val + (finRotate (r + 1) t).val) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) =
          finRotate m ⟨(j.val + t.val) % m, Nat.mod_lt _ hm_pos⟩ := by
        apply Fin.ext
        change (j.val + (finRotate (r + 1) t).val) % m =
          (finRotate m ⟨(j.val + t.val) % m, Nat.mod_lt _ hm_pos⟩).val
        rw [hrot, finRotate_val_eq]
        dsimp only
        symm
        rw [Nat.add_mod, Nat.mod_mod_of_dvd _ dvd_rfl, ← Nat.add_mod, Nat.add_assoc]
      dsimp only [c']
      rw [hidx]
      exact hadj _
    · have htr : t.val = r := by omega
      have hrot : (finRotate (r + 1) t).val = 0 := by
        rw [finRotate_val_eq, show t.val + 1 = r + 1 by omega, Nat.mod_self]
      dsimp only [c']
      rw [htr, hrot, Nat.add_zero]
      have h1 : (⟨(j.val + r) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) = i := Fin.ext hjr
      have h2 : (⟨j.val % m, Nat.mod_lt _ hm_pos⟩ : Fin m) = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
      rw [h1, h2]
      exact hij

lemma disjoint_cycle_of_arc_dominated_induced {V : Type} [Fintype V] (G : Digraph V)
    (hloop : ∀ v, ¬ G.Adj v v) (hno2 : ∀ a b, G.Adj a b → ¬ G.Adj b a)
    (hdeg : ∀ v, 3 ≤ {w | G.Adj v w}.ncard)
    (hdom : ∀ a b, G.Adj a b → ∃ z, G.Adj z a ∧ G.Adj z b)
    {m : ℕ} {c' : Fin m → V} (hc' : IsDirectedCycle G c')
    (hind : ∀ i j : Fin m, G.Adj (c' i) (c' j) → j = finRotate m i) :
    TwoDisjointCycles G := by
  obtain ⟨hm, hinj, hadj⟩ := (isDirectedCycle_iff G c').1 hc'
  let X : Set V := Set.range c'
  have hXc_ne : (Xᶜ : Set V).Nonempty := by
    let i₀ : Fin m := ⟨0, by omega⟩
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have hX_univ : ∀ w : V, w ∈ X := by
      intro w
      by_contra hw
      have : w ∈ (∅ : Set V) := hne ▸ hw
      exact this
    have hsub : {w | G.Adj (c' i₀) w} ⊆ ({c' (finRotate m i₀)} : Set V) := by
      intro w hw
      obtain ⟨j, rfl⟩ := hX_univ w
      rw [hind i₀ j hw]
      rfl
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_singleton] at hle
    have h3 := hdeg (c' i₀)
    omega
  let S : Set V := {v : V | v ∉ X ∧ ∃ x ∈ X, G.Adj v x}
  by_cases hSne : S.Nonempty
  · have hS_in : ∀ v : S, ∃ z : S, G.Adj z.1 v.1 := by
      intro v
      by_contra hno
      push Not at hno
      let Y : Set V := {y ∈ X | G.Adj y v.1 ∨ G.Adj v.1 y}
      have hback : ∀ i : Fin m, c' i ∈ Y → G.Adj (c' ((finRotate m).symm i)) v.1 := by
        intro i hi
        have hzv : ∃ z : V, G.Adj z (c' i) ∧ G.Adj z v.1 := by
          rcases hi.2 with h1 | h2
          · exact hdom (c' i) v.1 h1
          · obtain ⟨z, hz1, hz2⟩ := hdom v.1 (c' i) h2
            exact ⟨z, hz2, hz1⟩
        obtain ⟨z, hzc, hzv⟩ := hzv
        have hzX : z ∈ X := by
          by_contra hznotX
          have hzS : z ∈ S := ⟨hznotX, c' i, ⟨i, rfl⟩, hzc⟩
          exact hno ⟨z, hzS⟩ hzv
        obtain ⟨j, rfl⟩ := hzX
        have hj : i = finRotate m j := hind j i hzc
        have hjs : j = (finRotate m).symm i := by
          rw [hj, Equiv.symm_apply_apply]
        rwa [← hjs]
      obtain ⟨x, ⟨i₀, rfl⟩, hvi₀⟩ := v.2.2
      have hwalk : ∀ k : ℕ, 1 ≤ k → G.Adj (c' (((finRotate m).symm)^[k] i₀)) v.1 := by
        intro k hk
        induction k with
        | zero => omega
        | succ k ih =>
          rcases Nat.eq_zero_or_pos k with rfl | hkpos
          · rw [Function.iterate_one]
            exact hback i₀ ⟨⟨i₀, rfl⟩, Or.inr hvi₀⟩
          · have hprev := ih hkpos
            rw [Function.iterate_succ_apply']
            exact hback _ ⟨⟨_, rfl⟩, Or.inl hprev⟩
      have hloop2 := hwalk m (by omega)
      rw [finRotate_symm_iterate_self] at hloop2
      exact hno2 v.1 (c' i₀) hvi₀ hloop2
    have : Nonempty S := hSne.to_subtype
    let G_S_rev : Digraph S := ⟨fun a b => G.Adj b.1 a.1⟩
    obtain ⟨m₂, c₂_rev, hc₂_rev⟩ := exists_cycle G_S_rev (fun a => hloop a.1) hS_in
    obtain ⟨c₂', hc₂', _⟩ := reverse_cycle (G := ⟨fun a b : S => G.Adj a.1 b.1⟩) hc₂_rev
    obtain ⟨hm₂, hinj₂, hadj₂⟩ := (isDirectedCycle_iff _ c₂').1 hc₂'
    refine ⟨m, m₂, c', fun i => (c₂' i).1, hc',
      (isDirectedCycle_iff G _).2 ⟨hm₂, Subtype.val_injective.comp hinj₂, hadj₂⟩, ?_⟩
    rw [Set.disjoint_left]
    rintro x hx ⟨i, rfl⟩
    exact (c₂' i).2.1 hx
  · have : Nonempty (Xᶜ : Set V) := hXc_ne.to_subtype
    let G_Xc : Digraph (Xᶜ : Set V) := ⟨fun a b => G.Adj a.1 b.1⟩
    have hout_Xc : ∀ a : (Xᶜ : Set V), ∃ b : (Xᶜ : Set V), G.Adj a.1 b.1 := by
      intro a
      have hne_out : {w | G.Adj a.1 w}.Nonempty :=
        Set.nonempty_of_ncard_ne_zero (by have := hdeg a.1; omega)
      obtain ⟨w, hw⟩ := hne_out
      have hwX : w ∉ X := fun hwX => hSne ⟨a.1, a.2, w, hwX, hw⟩
      exact ⟨⟨w, hwX⟩, hw⟩
    obtain ⟨m₂, c₂', hc₂'⟩ := exists_cycle G_Xc (fun a => hloop a.1) hout_Xc
    obtain ⟨hm₂, hinj₂, hadj₂⟩ := (isDirectedCycle_iff G_Xc c₂').1 hc₂'
    refine ⟨m, m₂, c', fun i => (c₂' i).1, hc',
      (isDirectedCycle_iff G _).2 ⟨hm₂, Subtype.val_injective.comp hinj₂, hadj₂⟩, ?_⟩
    rw [Set.disjoint_left]
    rintro x hx ⟨i, rfl⟩
    exact (c₂' i).2 hx

theorem thomassen_1983 :
    ∀ (n : ℕ) (V : Type) [Fintype V] [Nonempty V], Fintype.card V = n →
      ∀ (G : Digraph V), (∀ v, ¬ G.Adj v v) → (∀ v, 3 ≤ {w | G.Adj v w}.ncard) →
        TwoDisjointCycles G := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ hcard G hloop hdeg
  obtain ⟨H, hHG, hHdeg⟩ : ∃ H : Digraph V, (∀ a b, H.Adj a b → G.Adj a b) ∧
      ∀ v, {w | H.Adj v w}.ncard = 3 := by
    choose T hT hTc using fun v => Set.exists_subset_card_eq (hdeg v)
    exact ⟨⟨fun a b => b ∈ T a⟩, fun a b h => hT a h, hTc⟩
  have hHloop : ∀ v, ¬ H.Adj v v := fun v h => hloop v (hHG v v h)
  suffices hsuff : TwoDisjointCycles H from twoDisjointCycles_mono hHG hsuff
  by_cases h2 : ∃ u v : V, H.Adj u v ∧ H.Adj v u
  · obtain ⟨u, v, huv, hvu⟩ := h2
    exact exists_disjoint_of_two_cycle H hHloop (fun x => (hHdeg x).ge) huv hvu
  have hno2 : ∀ a b : V, H.Adj a b → ¬ H.Adj b a := fun a b hab hba => h2 ⟨a, b, hab, hba⟩
  by_cases hdom : ∀ u v : V, H.Adj u v → ∃ y : V, H.Adj y u ∧ H.Adj y v
  · have hex_cyc : ∃ m : ℕ, ∃ c : Fin m → V, IsDirectedCycle H c := by
      obtain ⟨m, c, hc⟩ := exists_cycle H hHloop (fun v =>
        Set.nonempty_of_ncard_ne_zero (s := {w | H.Adj v w}) (by rw [hHdeg v]; decide))
      exact ⟨m, c, hc⟩
    let m₀ := Nat.find hex_cyc
    obtain ⟨c', hc'⟩ := Nat.find_spec hex_cyc
    have hmin : ∀ m' < m₀, ¬ ∃ c : Fin m' → V, IsDirectedCycle H c :=
      fun m' hm' => Nat.find_min hex_cyc hm'
    have hind := shortest_cycle_induced H hHloop hc' hmin
    exact disjoint_cycle_of_arc_dominated_induced H hHloop hno2
      (fun v => (hHdeg v).ge) hdom hc' hind
  · push Not at hdom
    obtain ⟨u, v, huv, hnodom⟩ := hdom
    have hvu_ne : v ≠ u := fun h => hHloop u (h ▸ huv)
    let V' := {x : V // x ≠ u}
    have : Nonempty V' := ⟨⟨v, hvu_ne⟩⟩
    let H' : Digraph V' := ⟨fun x z => H.Adj x.1 z.1 ∨ (z.1 = v ∧ H.Adj x.1 u)⟩
    have hH'loop : ∀ x : V', ¬ H'.Adj x x := by
      intro x hx
      rcases hx with h1 | ⟨hxv, hxu⟩
      · exact hHloop x.1 h1
      · rw [hxv] at hxu
        exact hno2 u v huv hxu
    have hH'deg : ∀ x : V', 3 ≤ {z : V' | H'.Adj x z}.ncard := by
      intro x
      by_cases hxu : H.Adj x.1 u
      · have hxv : ¬ H.Adj x.1 v := hnodom x.1 hxu
        let f : V → V' := fun w => if hw : w = u then ⟨v, hvu_ne⟩ else ⟨w, hw⟩
        have hmaps : Set.MapsTo f {w | H.Adj x.1 w} {z : V' | H'.Adj x z} := by
          intro w hw
          dsimp only [f]
          split_ifs with hwu
          · exact Or.inr ⟨rfl, hxu⟩
          · exact Or.inl hw
        have hinj : Set.InjOn f {w | H.Adj x.1 w} := by
          intro w₁ hw₁ w₂ hw₂ hfeq
          dsimp only [f] at hfeq
          split_ifs at hfeq with h1 h2 h2
          · exact h1.trans h2.symm
          · have : v = w₂ := congrArg Subtype.val hfeq
            exact (hxv (this ▸ hw₂)).elim
          · have : w₁ = v := congrArg Subtype.val hfeq
            exact (hxv (this ▸ hw₁)).elim
          · exact congrArg Subtype.val hfeq
        have hsub : f '' {w | H.Adj x.1 w} ⊆ {z : V' | H'.Adj x z} := by
          rintro _ ⟨w, hw, rfl⟩
          exact hmaps hw
        have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
        rw [hinj.ncard_image, hHdeg x.1] at hle
        exact hle
      · let f : V → V' := fun w => if hw : w = u then ⟨v, hvu_ne⟩ else ⟨w, hw⟩
        have hmaps : Set.MapsTo f {w | H.Adj x.1 w} {z : V' | H'.Adj x z} := by
          intro w hw
          have hwu : w ≠ u := fun h => hxu (h ▸ hw)
          dsimp only [f]
          rw [dif_neg hwu]
          exact Or.inl hw
        have hinj : Set.InjOn f {w | H.Adj x.1 w} := by
          intro w₁ hw₁ w₂ hw₂ hfeq
          have h1 : w₁ ≠ u := fun h => hxu (h ▸ hw₁)
          have h2 : w₂ ≠ u := fun h => hxu (h ▸ hw₂)
          dsimp only [f] at hfeq
          rw [dif_neg h1, dif_neg h2] at hfeq
          exact congrArg Subtype.val hfeq
        have hsub : f '' {w | H.Adj x.1 w} ⊆ {z : V' | H'.Adj x z} := by
          rintro _ ⟨w, hw, rfl⟩
          exact hmaps hw
        have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
        rw [hinj.ncard_image, hHdeg x.1] at hle
        exact hle
    have hcard' : Fintype.card V' < n := by
      rw [← hcard]
      have hne_univ : ({x : V | x ≠ u} : Set V) ≠ Set.univ := by
        intro h
        have : u ∈ ({x : V | x ≠ u} : Set V) := h ▸ Set.mem_univ u
        exact this rfl
      have hlt := card_lt_of_ne_univ hne_univ
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hlt
      have heq : Fintype.card V' = Fintype.card ({x : V | x ≠ u} : Set V) :=
        Fintype.card_congr
          { toFun := fun x => ⟨x.1, x.2⟩
            invFun := fun x => ⟨x.1, x.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      omega
    obtain ⟨m₁, m₂, c₁', c₂', hc₁', hc₂', hdisj'⟩ :=
      ih (Fintype.card V') hcard' V' rfl H' hH'loop hH'deg
    by_cases hv1 : ∃ i, (c₁' i).1 = v
    · have hv2 : ∀ j, (c₂' j).1 ≠ v := by
        intro j hj
        obtain ⟨i, hi⟩ := hv1
        have heq : c₁' i = c₂' j := Subtype.ext (hi.trans hj.symm)
        exact Set.disjoint_left.mp hdisj' ⟨i, rfl⟩ ⟨j, heq.symm⟩
      obtain ⟨m₁', c₁, hc₁, hsub₁⟩ := lift_cycle_general huv hc₁'
      have hc₂ := lift_cycle_avoid_v hc₂' hv2
      refine ⟨m₁', m₂, c₁, fun j => (c₂' j).1, hc₁, hc₂, ?_⟩
      rw [Set.disjoint_left]
      rintro x hx1 ⟨j, rfl⟩
      rcases hsub₁ hx1 with ⟨y, ⟨i, rfl⟩, hy⟩ | hu_eq
      · exact Set.disjoint_left.mp hdisj' ⟨i, rfl⟩ ⟨j, Subtype.ext hy.symm⟩
      · exact (c₂' j).2 hu_eq
    · push Not at hv1
      have hc₁ := lift_cycle_avoid_v hc₁' hv1
      obtain ⟨m₂', c₂, hc₂, hsub₂⟩ := lift_cycle_general huv hc₂'
      refine ⟨m₁, m₂', fun i => (c₁' i).1, c₂, hc₁, hc₂, ?_⟩
      rw [Set.disjoint_left]
      rintro x ⟨i, rfl⟩ hx2
      rcases hsub₂ hx2 with ⟨y, ⟨j, rfl⟩, hy⟩ | hu_eq
      · exact Set.disjoint_left.mp hdisj' ⟨i, rfl⟩ ⟨j, Subtype.ext hy⟩
      · exact (c₁' i).2 hu_eq

end BermondThomassenK2

theorem OMA.solution : OMA.R_opg_the_bermond_thomassen_conjecture_c2_R1.H1 := by
  intro V _ _ G hloop hdeg _ _
  exact BermondThomassenK2.twoDisjointCycles_to_fin2
    (BermondThomassenK2.thomassen_1983 (Fintype.card V) V rfl G hloop (fun v => (hdeg v).ge))
