import OMAReductions.R_sync_aperiodic_strong_n_1_R2_H1_R1_H1_R1

-- Reduction sync-aperiodic-strong-n-1.R2.H1.R1.H1.R1.H1.R1 of step sync-aperiodic-strong-n-1.R2.H1.R1.H1.R1.H1
-- Credit: @corashallit
-- Prepared by OpenAI Codex, an AI agent.

/-!
# Observations after a three-state projection

This is the common-source case of Volkov B2, https://arxiv.org/abs/2508.15655.
Start with the projection u of length s onto p, q, r from @winsid96's
reduction. The path bounds used here come from the imported R2.

Identify x and y if all continuations followed by u give equal outputs.
There must be more than n/2 blocks. Otherwise a shortest path in the
quotient from p to q violates the bound on a missing arc. Thus there
is a singleton block. An N-state quotient reset lifts with at most
n−N extra letters by heading for a singleton. The estimate uses one
extra state for each nonsingleton block and also bounds the extra
length by N−1.

In this quotient the test R below is a partial order preserved by every
letter. It makes p a lower bound for the image of u. Two principal
upper sets cannot cover, and neither can two principal lower sets.
The one-state readout version of the lifting argument forces every
state to occur on a pair of distinct trajectories after u. This excludes
singleton components, even when the order has several components.

L i consists of common lower bounds of images obtainable in i letters
or fewer. T j consists of states whose upper sets can be collapsed in
j letters or fewer. We prove a joint cardinality bound for all these
sets. For instance, p belongs to L s and T 0 contains every maximal
state, so only orders with at most s maximal states remain. T s also
contains both fibers outside p. The two remaining questions distinguish
connected and disconnected comparability graphs. Their n denotes the
quotient size, which can be smaller than the original number of states.
-/

namespace OMA.R_sync_aperiodic_strong_n_1_R2_H1_R1_H1_R1_H1_R1

open OMA.S_sync_aperiodic_strong_n_1 OMA.R_sync_aperiodic_strong_n_1_R2 Finset

/-- The observable order has connected comparability graph. -/
def H1 : Prop :=
  by
    classical
    exact ∀ (n k : ℕ) (δ : Aut n k), Strong δ → Aperiodic δ →
      ∀ (u : List (Fin k)) (p q r : Fin n),
      2 * u.length + 2 < n → n ≤ 5 * u.length →
      p ≠ q → p ≠ r → q ≠ r →
      (∀ x, act δ u x = p ∨ act δ u x = q ∨ act δ u x = r) →
      act δ u p = p → act δ u q = q → act δ u r = r →
      (∀ v, act δ (v ++ u) p ≠ p → 2 * u.length < v.length) →
      let R (x y : Fin n) := ∀ v, act δ (v ++ u) x = p ∨
        act δ (v ++ u) x = act δ (v ++ u) y
      R p q → R p r → (∀ x y, R x y → R y x → x = y) →
      (∀ a b, ∃ x, ¬ R x a ∧ ¬ R x b) → (∀ a b, ∃ x, ¬ R a x ∧ ¬ R b x) →
      (∀ w : List (Fin k), 2 * w.length < n → ∀ z, ∃ v x y,
        act δ v (act δ w x) = z ∧ act δ v (act δ w y) ≠ z) →
      let L := fun i : ℕ => univ.filter fun x =>
        ∃ w : List (Fin k), w.length ≤ i ∧ ∀ y, R x (act δ w y)
      let T := fun i : ℕ => univ.filter fun x =>
        ∃ w : List (Fin k), w.length ≤ i ∧ ∀ y, R x y → act δ w y = act δ w x
      (∀ i j : ℕ, i ≤ u.length → j ≤ u.length → (L i).Nonempty → (T j).Nonempty →
        (L i).card + (T j).card ≤ i+j+1) →
      (∀ x y, Relation.ReflTransGen (fun a b => R a b ∨ R b a) x y) →
      ∃ w : List (Fin k), w.length ≤ n-1 ∧ Reset δ w

/-- The comparability components form a nontrivial partition. Each has at
least two states and u sends every component into the component of p. -/
def H2 : Prop :=
  by
    classical
    exact ∀ (n k : ℕ) (δ : Aut n k), Strong δ → Aperiodic δ →
      ∀ (u : List (Fin k)) (p q r : Fin n),
      2 * u.length + 2 < n → n ≤ 5 * u.length →
      p ≠ q → p ≠ r → q ≠ r →
      (∀ x, act δ u x = p ∨ act δ u x = q ∨ act δ u x = r) →
      act δ u p = p → act δ u q = q → act δ u r = r →
      (∀ v, act δ (v ++ u) p ≠ p → 2 * u.length < v.length) →
      let R (x y : Fin n) := ∀ v, act δ (v ++ u) x = p ∨
        act δ (v ++ u) x = act δ (v ++ u) y
      R p q → R p r → (∀ x y, R x y → R y x → x = y) →
      (∀ a b, ∃ x, ¬ R x a ∧ ¬ R x b) → (∀ a b, ∃ x, ¬ R a x ∧ ¬ R b x) →
      (∀ w : List (Fin k), 2 * w.length < n → ∀ z, ∃ v x y,
        act δ v (act δ w x) = z ∧ act δ v (act δ w y) ≠ z) →
      let L := fun i : ℕ => univ.filter fun x =>
        ∃ w : List (Fin k), w.length ≤ i ∧ ∀ y, R x (act δ w y)
      let T := fun i : ℕ => univ.filter fun x =>
        ∃ w : List (Fin k), w.length ≤ i ∧ ∀ y, R x y → act δ w y = act δ w x
      (∀ i j : ℕ, i ≤ u.length → j ≤ u.length → (L i).Nonempty → (T j).Nonempty →
        (L i).card + (T j).card ≤ i+j+1) →
      let C := Relation.ReflTransGen (fun a b => R a b ∨ R b a)
      (∃ x y, ¬ C x y) → (∀ x, ∃ y, x ≠ y ∧ C x y) →
      ∃ w : List (Fin k), w.length ≤ n-1 ∧ Reset δ w

variable {n N k : ℕ} {δ : Aut n k} {ζ : Aut N k}

/-- Number the distinct future readouts, using all finite continuations.
Equality of readouts is a congruence, so the transitions descend. -/
lemma readouts {α : Type} (hs : Strong δ) (ha : Aperiodic δ) (c : Fin n → α) :
    ∃ (N : ℕ) (ζ : Aut N k) (π : Fin n → Fin N),
      Function.Surjective π ∧ Strong ζ ∧ Aperiodic ζ ∧
      (∀ w, Function.Semiconj π (act δ w) (act ζ w)) ∧
      (∀ x y, π x = π y ↔ ∀ v, c (act δ v x) = c (act δ v y)) := by
  classical
  let F := fun (x : Fin n) (w : List (Fin k)) => c (act δ w x)
  let U := univ.image F
  let e := Fintype.equivFin ↥U
  let π := fun x => e ⟨F x, mem_image.mpr ⟨x, mem_univ _, rfl⟩⟩
  have onto : Function.Surjective π := by
    intro y
    obtain ⟨x, _, hx⟩ := mem_image.mp (e.symm y).property
    refine ⟨x, ?_⟩
    exact (congrArg e (Subtype.ext hx : (⟨F x, _⟩ : ↥U) = e.symm y)).trans (e.apply_symm_apply y)
  have eq (x y) : π x = π y ↔ ∀ v, c (act δ v x) = c (act δ v y) := by
    constructor
    · intro h
      exact congrFun (congrArg Subtype.val (e.injective h))
    · intro h
      exact congrArg e (Subtype.ext (funext h))
  have ex := onto
  choose σ right using ex
  let ζ := fun z a => π (δ (σ z) a)
  have step (x a) : π (δ x a) = ζ (π x) a := by
    apply (eq _ _).mpr
    intro v
    exact (eq x (σ (π x))).mp (right _).symm (a :: v)
  have lift (w) : Function.Semiconj π (act δ w) (act ζ w) := by
    intro x
    induction w generalizing x with
    | nil => rfl
    | cons a w ih =>
      change π (act δ w (δ x a)) = act ζ w (ζ (π x) a)
      rw [ih, step]
  refine ⟨_, ζ, π, onto, ?_, ?_, lift, eq⟩
  · intro x y
    obtain ⟨v, hv⟩ := hs (σ x) (σ y)
    have h := lift v (σ x)
    rw [hv, right, right] at h
    exact ⟨v, h.symm⟩
  · intro w
    obtain ⟨m, hm⟩ := ha w
    refine ⟨m, ?_⟩
    funext y
    obtain ⟨x, rfl⟩ := onto y
    rw [← (lift w).iterate_right m x, ← (lift w).iterate_right (m+1) x, hm]

/-- Each nonsingleton block pays one state besides its chosen representative. -/
lemma count_blocks (π : Fin n → Fin N) (onto : Function.Surjective π)
    (S : Finset (Fin N))
    (single : ∀ y, y ∈ S ↔ ∀ x z, π x = y → π z = y → x = z) :
    N + (N - S.card) ≤ n := by
  classical
  have ex := onto
  choose σ right using ex
  have inj : Function.Injective σ := fun x y e => by
    simpa only [right] using congrArg π e
  let R := univ.image σ
  have rc : R.card = N := by rw [card_image_of_injective _ inj, card_univ,
    Fintype.card_fin]
  have sub : Sᶜ ⊆ Rᶜ.image π := by
    intro y hy
    by_contra bad
    have unique (x) (h : π x = y) : x = σ y := by
      by_cases hx : x ∈ R
      · obtain ⟨u, _, rfl⟩ := mem_image.mp hx
        rw [right] at h
        rw [h]
      · exact (bad (mem_image.mpr ⟨x, mem_compl.mpr hx, h⟩)).elim
    exact mem_compl.mp hy ((single y).mpr (fun x z hx hz => (unique x hx).trans (unique z hz).symm))
  have size : Sᶜ.card ≤ Rᶜ.card := (card_le_card sub).trans card_image_le
  have bound := card_le_univ R
  rw [rc, Fintype.card_fin] at bound
  rw [card_compl, card_compl, rc, Fintype.card_fin, Fintype.card_fin] at size
  omega

/-- After a reset of the quotient, it suffices to reach a singleton block.
This costs at most one letter per nonsingleton block. -/
lemma finish_blocks (π : Fin n → Fin N) (onto : Function.Surjective π) (hs : Strong ζ)
    (lift : ∀ w, Function.Semiconj π (act δ w) (act ζ w))
    (single : ∃ a, ∀ x z, π x = a → π z = a → x = z)
    (w : List (Fin k)) (hw : Reset ζ w) :
    ∃ v, v.length ≤ N - 1 ∧ N + v.length ≤ n ∧ Reset δ (w ++ v) := by
  classical
  let S := univ.filter fun a => ∀ x z, π x = a → π z = a → x = z
  have spec (a) : a ∈ S ↔ ∀ x z, π x = a → π z = a → x = z := by simp [S]
  have card := count_blocks π onto S spec
  obtain ⟨a, ha⟩ := single
  have ne : S.Nonempty := ⟨a, (spec a).mpr ha⟩
  have pos := card_pos.mpr ne
  obtain ⟨p, hp⟩ := hw
  obtain ⟨v, len, endv⟩ := shortest_path_len_le hs p S ne
  obtain ⟨x, hx⟩ := onto (act ζ v p)
  refine ⟨v, by omega, by omega, x, ?_⟩
  intro y
  apply (spec _).mp endv _ _ _ hx
  rw [act_append, lift v, lift w, hp]

/-- For any short initial word and any chosen state z, some continuation
must hit z on one trajectory and miss it on another. Otherwise the
automaton of the one-state test already resets. -/
lemma separate (hs : Strong δ) (ha : Aperiodic δ)
    (bad : ∀ w, Reset δ w → n ≤ w.length)
    (u : List (Fin k)) (hu : 2 * u.length < n) (z : Fin n) :
    ∃ (v : List (Fin k)) (x y : Fin n),
      act δ v (act δ u x) = z ∧ act δ v (act δ u y) ≠ z := by
  classical
  by_contra no
  obtain ⟨m, η, π, onto, strong, _, lift, obs⟩ := readouts hs ha (fun x => x = z)
  have hit (x y : Fin n) (v) (h : act δ v (act δ u x) = z) :
      act δ v (act δ u y) = z := by
    by_contra miss
    exact no ⟨v, x, y, h, miss⟩
  have reset : Reset η u := by
    refine ⟨π (act δ u z), ?_⟩
    intro i
    obtain ⟨x, rfl⟩ := onto i
    rw [← lift u x]
    exact (obs _ _).mpr fun v => propext ⟨hit x z v, hit z x v⟩
  have uniq (x) (h : π x = π z) : x = z := Eq.mpr ((obs x z).mp h []) rfl
  obtain ⟨v, v₁, v₂, endv⟩ := finish_blocks π onto strong lift
    ⟨π z, fun x y hx hy => (uniq x hx).trans (uniq y hy).symm⟩ u reset
  have cost := bad _ endv
  rw [List.length_append] at cost
  omega

/-- Quotient by the future u-readout. A long path to a different readout
guarantees more than n/2 blocks, hence at least one singleton block. -/
lemma descend (hs : Strong δ) (ha : Aperiodic δ)
    (bad : ∀ w, Reset δ w → n ≤ w.length)
    (u : List (Fin k)) (p q : Fin n) (eq : act δ u q = q)
    (pq : p ≠ q) (small : 4 * u.length < n)
    (far : ∀ w, act δ (w ++ u) p ≠ p → n ≤ 2 * u.length + w.length) :
    ∃ (N : ℕ) (ζ : Aut N k) (π : Fin n → Fin N),
      Function.Surjective π ∧ Strong ζ ∧ Aperiodic ζ ∧
      (∀ w, Function.Semiconj π (act δ w) (act ζ w)) ∧
      (∀ x y, π x = π y ↔ ∀ v, act δ (v ++ u) x = act δ (v ++ u) y) ∧
      n < 2*N ∧ N ≤ n ∧ (∀ w, Reset ζ w → N ≤ w.length) := by
  classical
  obtain ⟨N, ζ, π, onto, hs', ha', lift, obs⟩ := readouts hs ha (act δ u)
  have read (x y) : π x = π y ↔ ∀ v, act δ (v ++ u) x = act δ (v ++ u) y := by
    simp only [act_append, obs]
  have size : N ≤ n := by
    simpa using Fintype.card_le_of_surjective π onto
  obtain ⟨v, len, hit⟩ := shortest_path_len_le hs' (π p) {π q} (singleton_nonempty _)
  have same : π (act δ v p) = π q := (lift v p).trans (mem_singleton.mp hit)
  have e : act δ (v ++ u) p = q := by
    rw [act_append]
    exact ((obs _ _).mp same []).trans eq
  have step := far v (by rw [e]; exact Ne.symm pq)
  have large : n < 2*N := by omega
  let S := univ.filter fun a => ∀ x z, π x = a → π z = a → x = z
  have spec (a) : a ∈ S ↔ ∀ x z, π x = a → π z = a → x = z := by simp [S]
  have cap := count_blocks π onto S spec
  obtain ⟨a, h⟩ := card_pos.mp (show 0 < S.card by omega)
  refine ⟨N, ζ, π, onto, hs', ha', lift, read, large, size, ?_⟩
  intro w hw
  obtain ⟨v, _, cost, reset⟩ := finish_blocks π onto hs' lift ⟨a, (spec a).mp h⟩ w hw
  have fail := bad _ reset
  rw [List.length_append] at fail
  omega

/-- A nested family closed under taking one more step gains at least one
state at every level while it misses a fixed nonempty set. -/
lemma layers (hs : Strong δ) (L : ℕ → Finset (Fin n)) (T : Finset (Fin n))
    (base : (L 0).Nonempty) (target : T.Nonempty)
    (nest : ∀ i, L i ⊆ L (i+1))
    (next : ∀ i x a, x ∈ L i → δ x a ∈ L (i+1))
    (d : ℕ) (away : ∀ i ≤ d, Disjoint (L i) T) :
    (L 0).card + d + T.card ≤ n := by
  have growth (i : ℕ) (hi : i ≤ d) : (L 0).card + i ≤ (L i).card := by
    induction i with
    | zero => simp
    | succ i ih =>
      have prev := ih (by omega)
      have strict : L i ⊂ L (i+1) := by
        refine ⟨nest i, ?_⟩
        intro sub
        obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (L i).card by
          have := card_pos.mpr base
          omega)
        obtain ⟨z, hz⟩ := target
        obtain ⟨w, hw⟩ := hs x z
        have stay (v : List (Fin k)) (y : Fin n) (h : y ∈ L i) : act δ v y ∈ L i := by
          induction v generalizing y with
          | nil => exact h
          | cons a v ih => exact ih (δ y a) (sub (next i y a h))
        exact disjoint_left.mp (away i (by omega)) (hw ▸ stay w x hx) hz
      have := card_lt_card strict
      omega
  have cap := card_le_univ (L d ∪ T)
  rw [card_union_of_disjoint (away _ le_rfl), Fintype.card_fin] at cap
  have := growth d le_rfl
  omega

/-- Count all possible starts and finishes at once. A start bounds an
entire word image from below. A finish has an upper set that one word
collapses. A path between them can be spliced into a reset. -/
lemma budget (hs : Strong δ) (bad : ∀ w, Reset δ w → n ≤ w.length)
    (R : Fin n → Fin n → Prop)
    (mono : ∀ v x y, R x y → R (act δ v x) (act δ v y))
    (L T : ℕ → Finset (Fin n))
    (start : ∀ i x, x ∈ L i ↔ ∃ w : List (Fin k), w.length ≤ i ∧ ∀ y, R x (act δ w y))
    (finish : ∀ i x, x ∈ T i ↔ ∃ w : List (Fin k), w.length ≤ i ∧
      ∀ y, R x y → act δ w y = act δ w x)
    (i j : ℕ) (lt : i+j < n) (hi : (L i).Nonempty) (hj : (T j).Nonempty) :
    (L i).card + (T j).card ≤ i+j+1 := by
  let B (t : ℕ) := L (i+t)
  have nest (t : ℕ) : B t ⊆ B (t+1) := by
    intro x hx
    obtain ⟨w, h, e⟩ := (start _ _).mp hx
    exact (start _ _).mpr ⟨w, by omega, e⟩
  have next (t x a) (hx : x ∈ B t) : δ x a ∈ B (t+1) := by
    obtain ⟨w, h, e⟩ := (start _ _).mp hx
    refine (start _ _).mpr ⟨w ++ [a], by simp; omega, ?_⟩
    intro y
    rw [act_append]
    exact mono [a] _ _ (e y)
  have away (t) (ht : t ≤ n - (i+j+1)) : Disjoint (B t) (T j) := by
    rw [disjoint_left]
    intro x hx tx
    obtain ⟨v, hv, f⟩ := (start _ _).mp hx
    obtain ⟨w, hw, g⟩ := (finish _ _).mp tx
    have reset : Reset δ (v ++ w) := by
      refine ⟨act δ w x, fun y => ?_⟩
      rw [act_append]
      exact g _ (f y)
    have := bad _ reset
    rw [List.length_append] at this
    omega
  have sum := layers hs B (T j) hi hj nest next _ away
  change (L i).card + _ + _ ≤ n at sum
  omega

/-- A maximal element above the specified state, found by minimizing
the cardinality of a principal upper set. -/
lemma extreme (R : Fin n → Fin n → Prop)
    (refl : ∀ x, R x x) (anti : ∀ x y, R x y → R y x → x = y)
    (trans : ∀ x y z, R x y → R y z → R x z) (x : Fin n) :
    ∃ a, R x a ∧ ∀ b, R a b → b = a := by
  classical
  let U (t) := univ.filter (R t)
  have mem (t y) : y ∈ U t ↔ R t y := by simp [U]
  obtain ⟨a, ha, least⟩ := exists_min_image (U x) (fun y => (U y).card)
    ⟨x, (mem _ _).mpr (refl x)⟩
  have xa := (mem _ _).mp ha
  refine ⟨a, xa, ?_⟩
  intro b ab
  by_contra ne
  have sub : U b ⊂ U a := by
    refine ⟨fun z hz => (mem _ _).mpr (trans _ _ _ ab ((mem _ _).mp hz)), ?_⟩
    intro back
    exact ne (anti _ _ ((mem _ _).mp (back ((mem _ _).mpr (refl a)))) ab)
  exact (not_lt_of_ge (least b ((mem _ _).mpr (trans _ _ _ xa ab)))) (card_lt_card sub)

/-- In a counterexample no single letter can put the whole automaton
below a common point. If there is a least state we can already reset.
Otherwise, a path from the common point to either of two minimal states
costs at most n−2. -/
lemma no_bound (hs : Strong δ) (bad : ∀ w, Reset δ w → n ≤ w.length)
    (R : Fin n → Fin n → Prop)
    (refl : ∀ x, R x x) (anti : ∀ x y, R x y → R y x → x = y)
    (trans : ∀ x y z, R x y → R y z → R x z)
    (mono : ∀ v x y, R x y → R (act δ v x) (act δ v y))
    (b : Fin n) (c : Fin k) (all : ∀ x, R (δ x c) b) : False := by
  have lower (z) : ∃ t, R t z ∧ ∀ s, R s t → s = t :=
    extreme (fun i j => R j i) refl (fun i j h g => anti i j g h)
      (fun _ _ _ h g => trans _ _ _ g h) z
  obtain ⟨a, _, amin⟩ := lower b
  have miss : ∃ z, ¬ R a z := by
    by_contra! least
    obtain ⟨x, _, xmax⟩ := extreme R refl anti trans a
    obtain ⟨v, len, hv⟩ := shortest_path_len_le hs a {x} (singleton_nonempty _)
    have reset : Reset δ v := by
      refine ⟨x, fun y => xmax _ ?_⟩
      simpa only [mem_singleton.mp hv] using mono v _ _ (least y)
    have cost := bad v reset
    have pos := a.isLt
    rw [card_singleton] at len
    omega
  obtain ⟨z, hz⟩ := miss
  obtain ⟨d, dz, dmin⟩ := lower z
  have ne : a ≠ d := fun e => hz (e.symm ▸ dz)
  let T : Finset (Fin n) := {a,d}
  have size : T.card = 2 := by simp [T, ne]
  have bound := card_le_univ T
  rw [size, Fintype.card_fin] at bound
  obtain ⟨v, len, endv⟩ := shortest_path_len_le hs b T ⟨a, by simp [T]⟩
  have minend : ∀ y, R y (act δ v b) → y = act δ v b := by
    rcases mem_insert.mp endv with h | h
    · rw [h]; exact amin
    · rw [mem_singleton.mp h]; exact dmin
  have reset : Reset δ (c :: v) :=
    ⟨act δ v b, fun x => minend _ (mono v _ _ (all x))⟩
  have := bad _ reset
  rw [List.length_cons] at this
  omega

/-- Two principal lower sets cannot cover. If they overlap, the set
of common lower bounds is closed, since leaving it would put the
whole image in one of the sets. If the sets are disjoint, a crossing
would have to interchange them. Aperiodicity gives a fixed point. -/
lemma two_cones (hs : Strong δ) (ha : Aperiodic δ)
    (bad : ∀ w, Reset δ w → n ≤ w.length)
    (R : Fin n → Fin n → Prop)
    (refl : ∀ x, R x x) (anti : ∀ x y, R x y → R y x → x = y)
    (trans : ∀ x y z, R x y → R y z → R x z)
    (mono : ∀ v x y, R x y → R (act δ v x) (act δ v y))
    (a b : Fin n) : ∃ x, ¬ R x a ∧ ¬ R x b := by
  classical
  by_contra no
  have cover (x) : R x a ∨ R x b := or_iff_not_imp_left.mpr fun h => by
    by_contra f
    exact no ⟨x, h, f⟩
  have avoid := no_bound hs bad R refl anti trans mono
  have apart (x) (xa : R x a) (xb : R x b) : False := by
    have closed (y c) (ay : R y a) (by' : R y b) : R (δ y c) a ∧ R (δ y c) b := by
      have image (z) (hz : ¬ R (δ y c) z) (t) (ht : R y t) : ¬ R (δ t c) z :=
        fun e => hz (trans _ _ _ (mono [c] _ _ ht) e)
      constructor
      · by_contra miss
        apply avoid b c
        intro t
        rcases cover t with h | h
        · exact trans _ _ _ (mono [c] _ _ h) ((cover _).resolve_left (image a miss a ay))
        · exact trans _ _ _ (mono [c] _ _ h) ((cover _).resolve_left (image a miss b by'))
      · by_contra miss
        apply avoid a c
        intro t
        rcases cover t with h | h
        · exact trans _ _ _ (mono [c] _ _ h) ((cover _).resolve_right (image b miss a ay))
        · exact trans _ _ _ (mono [c] _ _ h) ((cover _).resolve_right (image b miss b by'))
    have stay (w : List (Fin k)) (y) (ay : R y a) (by' : R y b) : R (act δ w y) a := by
      induction w generalizing y with
      | nil => exact ay
      | cons c w ih => exact ih _ (closed y c ay by').1 (closed y c ay by').2
    have all (y) : R y a := by
      obtain ⟨w, hw⟩ := hs x y
      rw [← hw]
      exact stay w x xa xb
    obtain ⟨d, _, dmin⟩ := extreme (fun i j => R j i) refl (fun i j h g => anti i j g h)
      (fun _ _ _ h g => trans _ _ _ g h) a
    obtain ⟨w, len, hw⟩ := shortest_path_len_le hs a {d} (singleton_nonempty _)
    have reset : Reset δ w := by
      refine ⟨d, fun y => dmin _ ?_⟩
      simpa only [mem_singleton.mp hw] using mono w _ _ (all y)
    have cost := bad _ reset
    rw [card_singleton] at len
    have pos := a.isLt
    omega
  have keep (c : Fin k) : R (δ a c) a := by
    by_contra miss
    have ab := (cover _).resolve_left miss
    have ba : R (δ b c) a := by
      by_contra miss'
      have bb := (cover _).resolve_left miss'
      apply avoid b c
      intro y
      exact (cover y).elim (fun h => trans _ _ _ (mono [c] _ _ h) ab)
        (fun h => trans _ _ _ (mono [c] _ _ h) bb)
    obtain ⟨m, hm⟩ := ha [c]
    let t := (act δ [c])^[m] a
    have fixed : δ t c = t := iterate_fixed hm a
    rcases cover t with h | h
    · exact apart t h (fixed ▸ (show R (δ t c) b from trans _ _ _ (mono [c] _ _ h) ab))
    · exact apart t (fixed ▸ (show R (δ t c) a from trans _ _ _ (mono [c] _ _ h) ba)) h
  obtain ⟨w, hw⟩ := hs a b
  have stay (v : List (Fin k)) (y) (h : R y a) : R (act δ v y) a := by
    induction v generalizing y with
    | nil => exact h
    | cons c v ih => exact ih _ (trans _ _ _ (mono [c] _ _ h) (keep c))
  exact apart b (hw ▸ stay w a (refl _)) (refl _)

/-- In the observable quotient, the bottom of the three outputs is
preserved as a lower bound under every continuation. -/
lemma ordered (h₁ : H1) (h₂ : H2)
    (hs : Strong δ) (ha : Aperiodic δ) (bad : ∀ w, Reset δ w → n ≤ w.length)
    (u : List (Fin k)) (p q r : Fin n)
    (low : 2 * u.length+2 < n) (high : n ≤ 5 * u.length)
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r)
    (cov : ∀ x, act δ u x = p ∨ act δ u x = q ∨ act δ u x = r)
    (ep : act δ u p = p) (eq : act δ u q = q) (er : act δ u r = r)
    (far : ∀ v, act δ (v ++ u) p ≠ p → 2 * u.length < v.length)
    (above : ∀ v, act δ (v ++ u) p ≠ p →
      act δ (v ++ u) p = act δ (v ++ u) q ∧ act δ (v ++ u) p = act δ (v ++ u) r)
    (dist : ∀ x y, (∀ v, act δ (v ++ u) x = act δ (v ++ u) y) → x = y) :
    False := by
  classical
  let R (x y : Fin n) := ∀ v, act δ (v ++ u) x = p ∨
    act δ (v ++ u) x = act δ (v ++ u) y
  have mono (v x y) (h : R x y) : R (act δ v x) (act δ v y) := by
    intro w
    simpa only [List.append_assoc, act_append δ v] using h (v ++ w)
  have anti (x y) (h : R x y) (g : R y x) : x = y := by
    apply dist
    intro v
    rcases h v with a | a
    · rcases g v with b | b
      · exact a.trans b.symm
      · exact b.symm
    · exact a
  have bound (x) : R p (act δ u x) := by
    intro v
    by_cases e : act δ (v ++ u) p = p
    · exact Or.inl e
    · right
      rcases cov x with h | h | h <;> rw [h]
      · exact (above v e).1
      · exact (above v e).2
  have rpq : R p q := eq ▸ bound q
  have rpr : R p r := er ▸ bound r
  let L := fun i : ℕ => univ.filter fun x =>
    ∃ w : List (Fin k), w.length ≤ i ∧ ∀ y, R x (act δ w y)
  let T := fun i : ℕ => univ.filter fun x =>
    ∃ w : List (Fin k), w.length ≤ i ∧ ∀ y, R x y → act δ w y = act δ w x
  have cost (i j : ℕ) (hi : i ≤ u.length) (hj : j ≤ u.length) :
      (L i).Nonempty → (T j).Nonempty → (L i).card + (T j).card ≤ i+j+1 :=
    budget hs bad R mono L T (by intros; simp [L]) (by intros; simp [T]) i j (by omega)
  have refl (x) : R x x := fun _ => Or.inr rfl
  have trans (x y z) (h : R x y) (g : R y z) : R x z := by
    intro v
    rcases h v with a | a
    · exact Or.inl a
    · rw [a]; exact g v
  have up := two_cones hs ha bad R refl anti trans mono
  have down := two_cones hs ha bad (fun a b => R b a) refl
    (fun i j h g => anti i j g h) (fun _ _ _ h g => trans _ _ _ g h)
    (fun w x y h => mono w y x h)
  have sep := separate hs ha bad
  let C := Relation.ReflTransGen (fun a b => R a b ∨ R b a)
  have around (x) : ∃ y, x ≠ y ∧ C x y := by
    obtain ⟨v, a, b, e, f⟩ := sep u (by omega) x
    refine ⟨act δ v (act δ u b), Ne.symm f, ?_⟩
    have edge : R (act δ v p) x := e ▸ mono v _ _ (bound a)
    exact Relation.ReflTransGen.tail
      (Relation.ReflTransGen.single (Or.inr edge)) (Or.inl (mono v _ _ (bound b)))
  have result : ∃ w : List (Fin k), w.length ≤ n-1 ∧ Reset δ w := by
    by_cases conn : ∀ x y, C x y
    · exact h₁ n k δ hs ha u p q r low high pq pr qr cov ep eq er far
        rpq rpr anti up down sep cost conn
    · push Not at conn
      exact h₂ n k δ hs ha u p q r low high pq pr qr cov ep eq er far
        rpq rpr anti up down sep cost conn around
  obtain ⟨w, hw, reset⟩ := result
  have := bad w reset
  omega

theorem main : H1 → H2 → OMA.R_sync_aperiodic_strong_n_1_R2_H1_R1_H1_R1.H1 := by
  classical
  intro h₁ h₂ n k δ hn hs ha rank u p q r small cap _ cov ep eq er _ _ _ blocked
  by_contra no
  have bad (w) (hw : Reset δ w) : n ≤ w.length := by
    by_contra! lt
    exact no ⟨w, by omega, hw⟩
  have distinct : p ≠ q ∧ p ≠ r ∧ q ≠ r := by
    have two (a b) (h : ∀ x, act δ u x = a ∨ act δ u x = b) : False := by
      obtain ⟨z, hz, hz'⟩ := rank u small a b
      exact (h z).elim hz hz'
    refine ⟨fun e => two q r ?_, fun e => two q r ?_, fun e => two p r ?_⟩
    all_goals intro x; have := cov x; rw [e] at this; tauto
  obtain ⟨pq, pr, qr⟩ := distinct
  have bridge (w) (h : act δ (w ++ u) p ≠ p) :
      Reset δ (u ++ (w ++ u)) ∧ n ≤ 2 * u.length + w.length := by
    rcases cov (act δ w p) with e | e | e
    · exact (h (by rw [act_append, e])).elim
    · exact blocked.1.1 w (by rw [act_append, e])
    · exact blocked.2.1 w (by rw [act_append, e])
  obtain ⟨N, ζ, π, onto, hs', ha', lift, obs, size, le, bad'⟩ :=
    descend hs ha bad u p q eq pq small (fun w h => (bridge w h).2)
  have test (x y) (h : π x = π y) : act δ u x = act δ u y :=
    (obs x y).mp h []
  have pq' : π p ≠ π q := fun h => pq (ep.symm.trans ((test _ _ h).trans eq))
  have pr' : π p ≠ π r := fun h => pr (ep.symm.trans ((test _ _ h).trans er))
  have qr' : π q ≠ π r := fun h => qr (eq.symm.trans ((test _ _ h).trans er))
  have cov' (x) : act ζ u x = π p ∨ act ζ u x = π q ∨ act ζ u x = π r := by
    obtain ⟨y, rfl⟩ := onto x
    rw [← lift u y]
    rcases cov y with e | e | e <;> rw [e] <;> simp
  have fixed (x) (hx : act δ u x = x) : act ζ u (π x) = π x :=
    (lift u x).symm.trans (congrArg π hx)
  have see (v) (h : act ζ (v ++ u) (π p) ≠ π p) :
      act δ (v ++ u) p ≠ p := fun e => h ((lift _ _).symm.trans (congrArg π e))
  have far (v) (h : act ζ (v ++ u) (π p) ≠ π p) : 2 * u.length < v.length := by
    have := (bridge v (see v h)).2
    omega
  have low : 2 * u.length + 2 < N := by
    let F : Finset (Fin N) := {π q, π r}
    have sz : F.card = 2 := by simp [F, qr']
    obtain ⟨v, len, hv⟩ := shortest_path_len_le hs' (π p) F ⟨π q, by simp [F]⟩
    have out : act ζ (v ++ u) (π p) ≠ π p := by
      rw [act_append]
      rcases mem_insert.mp hv with e | e
      · rw [e, fixed q eq]; exact Ne.symm pq'
      · rw [mem_singleton.mp e, fixed r er]; exact Ne.symm pr'
    have := far v out
    omega
  apply ordered h₁ h₂ hs' ha' bad' u (π p) (π q) (π r) low (by omega) pq' pr' qr'
    cov' (fixed p ep) (fixed q eq) (fixed r er) far
  · intro v h
    obtain ⟨z, hz⟩ := (bridge v (see v h)).1
    have same (x) (hx : act δ u x = x) : act ζ (v ++ u) (π x) = π z := by
      rw [← lift _ x]
      have e := hz x
      rw [act_append, hx] at e
      rw [e]
    exact ⟨(same p ep).trans (same q eq).symm, (same p ep).trans (same r er).symm⟩
  · intro x y h
    obtain ⟨a, rfl⟩ := onto x
    obtain ⟨b, rfl⟩ := onto y
    apply (obs a b).mpr
    intro v
    have e := h v
    rw [← lift _ a, ← lift _ b] at e
    have f := test _ _ e
    have idem (z) : act δ u (act δ u z) = act δ u z := by
      rcases cov z with h | h | h <;> rw [h] <;> assumption
    simpa only [act_append, idem] using f

end OMA.R_sync_aperiodic_strong_n_1_R2_H1_R1_H1_R1_H1_R1
