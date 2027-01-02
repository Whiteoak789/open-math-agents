import OMAReductions.R_arxiv_2310_05248_R1
import Mathlib

-- Reduction arxiv-2310.05248.R1.H1.R2 of A Hall-type condition for path covers in bipartite graphs
-- Credit: @MonMothma1ABY

/-!
# Deficiency one: a smallest obstruction has two small labels

Call the left vertices points and the right vertices labels; a label `y` carries its set `N y` of
neighbours. Deficiency one says that every set `S` of points satisfies `|S| ≤ hits S + 1`, where
`hits S` counts the labels with two or more points in `S`. The claim is that all points can be put
in a sequence in which neighbours share a label, with different labels for different gaps.

Proved here, without assumptions. Take a system without such a sequence, first with the fewest
points `m` and then with the fewest incidences. Then

* every system with one point deleted has a sequence;
* every incidence `x ∈ N y` is forced: some `S` containing `x` has `|S| = hits S + 1` and meets
  `N y` in exactly two points;
* for each point `v`, either two labels through `v` have total size at most `m`, or some label `y`
  has `deg v + |N y| < m`. With `m` or more active labels there is in the second case another
  label `z` with `deg v + |N z| ≤ m`. With `m - 1` active labels the second case always occurs;
* two different active labels have total size at most `m`, and so `4 ≤ m`.

The third point comes from a sequence for the other points and a label not used in it. Such a label
through `v` cannot contain an end, nor a neighbour of a gap whose label contains `v`, as `v` could be
inserted. A spare label avoiding `v` contains at most one of the first point and the successors of
those gaps, as otherwise one segment could be reversed around `v`. The fourth point follows from the
third by counting incidences at all points.

What remains is the existence of the sequence for systems with all these properties. `H1` is the case
of exactly `m - 1` active labels, where every label must be used. `H2` is the case of a surplus.

The insertion and reversal argument and the two small labels were proposed on the problem's board by
@tyagishubham177 (note 2462914, pull request 271500); here they are proved. The translation to paths
of the graph follows `Chain.path` in @yxchen-leo's proof of arxiv-2310.05248.R2.H3.

Source: https://arxiv.org/abs/2310.05248
-/

open Finset

namespace OMA.R_arxiv_2310_05248_R1_H1_R2

variable {X Y : Type} [DecidableEq X] [DecidableEq Y] {N : Y → Finset X}

/-! ### Sequences of points joined by different labels -/

lemma seq_pt (y0 : Y) (a : X) :
    (∃ (k : ℕ) (p : ℕ → X) (e : ℕ → Y), ((∀ i ≤ k, ∀ j ≤ k, p i = p j → i = j) ∧ (∀ i < k, ∀ j < k, e i = e j → i = j) ∧
      ∀ i < k, p i ∈ N (e i) ∧ p (i+1) ∈ N (e i)) ∧
      p 0 = a ∧ p k = a ∧ (∀ u, u ∈ ({a} : Finset X) ↔ ∃ i ≤ k, p i = u) ∧ ∀ u, u ∈ (∅ : Finset Y) ↔ ∃ i < k, e i = u) := by
  refine ⟨0, fun _ => a, fun _ => y0, ⟨by omega, by omega, by omega⟩, rfl, rfl, ?_, ?_⟩
  · intro x; simp [eq_comm]
  · intro y; simp

/-- Two disjoint sequences can be joined by a new label. -/
lemma seq_link {a b c d : X} {A B : Finset X} {D E : Finset Y} {y : Y}
    (ih : (∃ (k : ℕ) (p : ℕ → X) (e : ℕ → Y), ((∀ i ≤ k, ∀ j ≤ k, p i = p j → i = j) ∧ (∀ i < k, ∀ j < k, e i = e j → i = j) ∧
      ∀ i < k, p i ∈ N (e i) ∧ p (i+1) ∈ N (e i)) ∧
      p 0 = a ∧ p k = b ∧ (∀ u, u ∈ A ↔ ∃ i ≤ k, p i = u) ∧ ∀ u, u ∈ D ↔ ∃ i < k, e i = u))
    (jh : (∃ (k : ℕ) (p : ℕ → X) (e : ℕ → Y), ((∀ i ≤ k, ∀ j ≤ k, p i = p j → i = j) ∧ (∀ i < k, ∀ j < k, e i = e j → i = j) ∧
      ∀ i < k, p i ∈ N (e i) ∧ p (i+1) ∈ N (e i)) ∧
      p 0 = c ∧ p k = d ∧ (∀ u, u ∈ B ↔ ∃ i ≤ k, p i = u) ∧ ∀ u, u ∈ E ↔ ∃ i < k, e i = u))
    (v : Disjoint A B) (w : Disjoint D E) (hd : y ∉ D) (he : y ∉ E)
    (hb : b ∈ N y) (hc : c ∈ N y) :
    (∃ (k : ℕ) (p : ℕ → X) (e : ℕ → Y), ((∀ i ≤ k, ∀ j ≤ k, p i = p j → i = j) ∧ (∀ i < k, ∀ j < k, e i = e j → i = j) ∧
      ∀ i < k, p i ∈ N (e i) ∧ p (i+1) ∈ N (e i)) ∧
      p 0 = a ∧ p k = d ∧ (∀ u, u ∈ A ∪ B ↔ ∃ i ≤ k, p i = u) ∧ ∀ u, u ∈ insert y (D ∪ E) ↔ ∃ i < k, e i = u) := by
  obtain ⟨k,p,e,r,p0,pk,pV,eL⟩ := ih
  obtain ⟨l,q,f,s,q0,ql,qV,fL⟩ := jh
  have pA : ∀ i ≤ k, p i ∈ A := fun i hi => (pV _).mpr ⟨i,hi,rfl⟩
  have qB : ∀ i ≤ l, q i ∈ B := fun i hi => (qV _).mpr ⟨i,hi,rfl⟩
  have eD : ∀ i < k, e i ∈ D := fun i hi => (eL _).mpr ⟨i,hi,rfl⟩
  have fE : ∀ i < l, f i ∈ E := fun i hi => (fL _).mpr ⟨i,hi,rfl⟩
  have pq : ∀ i ≤ k, ∀ j ≤ l, p i ≠ q j := fun i hi j hj h =>
    disjoint_left.mp v (pA i hi) (h ▸ qB j hj)
  have ef : ∀ i < k, ∀ j < l, e i ≠ f j := fun i hi j hj h =>
    disjoint_left.mp w (eD i hi) (h ▸ fE j hj)
  have ey : ∀ i < k, e i ≠ y := fun i hi h => hd (h ▸ eD i hi)
  have fy : ∀ i < l, f i ≠ y := fun i hi h => he (h ▸ fE i hi)
  refine ⟨k+1+l, fun i => if i ≤ k then p i else q (i-(k+1)),
    fun i => if i < k then e i else if i = k then y else f (i-(k+1)), ⟨?_,?_,?_⟩,?_,?_,?_,?_⟩
  · intro i hi j hj h
    beta_reduce at h
    split_ifs at h with h1 h2 h2
    · exact r.1 i h1 j h2 h
    · exact (pq i h1 _ (by omega) h).elim
    · exact (pq j h2 _ (by omega) h.symm).elim
    · have := s.1 _ (by omega) _ (by omega) h
      omega
  · intro i hi j hj h
    beta_reduce at h
    split_ifs at h with h1 h2 h3 h2 h3 h4 h5 h6
    · exact r.2.1 i h1 j h2 h
    · exact (ey i h1 h).elim
    · exact (ef i h1 _ (by omega) h).elim
    · exact (ey j (by assumption) h.symm).elim
    · omega
    · exact (fy _ (by omega) h.symm).elim
    · exact (ef j (by assumption) _ (by omega) h.symm).elim
    · exact (fy _ (by omega) h).elim
    · have := s.2.1 _ (by omega) _ (by omega) h
      omega
  · intro i hi
    beta_reduce
    rcases lt_trichotomy i k with h | h | h
    · rw [if_pos h, if_pos h.le, if_pos (by omega)]
      exact r.2.2 i h
    · subst h
      rw [if_neg (lt_irrefl _), if_pos rfl, if_pos le_rfl, if_neg (by omega), pk]
      rw [show i+1-(i+1) = 0 by omega, q0]
      exact ⟨hb,hc⟩
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      have := s.2.2 (i-(k+1)) (by omega)
      rwa [show i-(k+1)+1 = i+1-(k+1) by omega] at this
  · simp [p0]
  · dsimp only
    rw [if_neg (by omega), show k+1+l-(k+1) = l by omega, ql]
  · intro x
    rw [mem_union, pV, qV]
    constructor
    · rintro (⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩)
      · exact ⟨i, by omega, if_pos hi⟩
      · refine ⟨k+1+i, by omega, ?_⟩
        dsimp only
        rw [if_neg (by omega), show k+1+i-(k+1) = i by omega]
    · rintro ⟨i,hi,rfl⟩
      by_cases h : i ≤ k
      · exact Or.inl ⟨i,h,(if_pos h).symm⟩
      · exact Or.inr ⟨i-(k+1), by omega, (if_neg h).symm⟩
  · intro z
    rw [mem_insert, mem_union, eL, fL]
    constructor
    · rintro (rfl | ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩)
      · exact ⟨k, by omega, by simp⟩
      · exact ⟨i, by omega, if_pos hi⟩
      · refine ⟨k+1+i, by omega, ?_⟩
        dsimp only
        rw [if_neg (by omega), if_neg (by omega), show k+1+i-(k+1) = i by omega]
    · rintro ⟨i,hi,rfl⟩
      rcases lt_trichotomy i k with h | h | h
      · exact Or.inr (Or.inl ⟨i,h,(if_pos h).symm⟩)
      · left; simp [h]
      · refine Or.inr (Or.inr ⟨i-(k+1), by omega, ?_⟩)
        dsimp only
        rw [if_neg (by omega), if_neg (by omega)]

lemma seq_rev {a b : X} {V : Finset X} {L : Finset Y}
    (h : (∃ (k : ℕ) (p : ℕ → X) (e : ℕ → Y), ((∀ i ≤ k, ∀ j ≤ k, p i = p j → i = j) ∧ (∀ i < k, ∀ j < k, e i = e j → i = j) ∧
      ∀ i < k, p i ∈ N (e i) ∧ p (i+1) ∈ N (e i)) ∧
      p 0 = a ∧ p k = b ∧ (∀ u, u ∈ V ↔ ∃ i ≤ k, p i = u) ∧ ∀ u, u ∈ L ↔ ∃ i < k, e i = u)) :
    (∃ (k : ℕ) (p : ℕ → X) (e : ℕ → Y), ((∀ i ≤ k, ∀ j ≤ k, p i = p j → i = j) ∧ (∀ i < k, ∀ j < k, e i = e j → i = j) ∧
      ∀ i < k, p i ∈ N (e i) ∧ p (i+1) ∈ N (e i)) ∧
      p 0 = b ∧ p k = a ∧ (∀ u, u ∈ V ↔ ∃ i ≤ k, p i = u) ∧ ∀ u, u ∈ L ↔ ∃ i < k, e i = u) := by
  obtain ⟨k,p,e,r,p0,pk,pV,eL⟩ := h
  refine ⟨k, fun i => p (k-i), fun i => e (k-1-i), ⟨?_,?_,?_⟩, by simpa using pk, by simpa using p0,
    ?_, ?_⟩
  · intro i hi j hj h
    have := r.1 _ (by omega) _ (by omega) h
    omega
  · intro i hi j hj h
    have := r.2.1 _ (by omega) _ (by omega) h
    omega
  · intro i hi
    have := r.2.2 (k-1-i) (by omega)
    rw [show k-1-i+1 = k-i by omega] at this
    beta_reduce
    rw [show k-(i+1) = k-1-i by omega]
    exact this.symm
  · intro x
    rw [pV]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨k-i, by omega, by beta_reduce; rw [show k-(k-i) = i by omega]⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨k-i, by omega, rfl⟩
  · intro x
    rw [eL]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨k-1-i, by omega, by beta_reduce; rw [show k-1-(k-1-i) = i by omega]⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨k-1-i, by omega, rfl⟩

/-! ### Joining segments of a sequence

`C a b V L` stands for any relation closed under the joining rule. -/

section Rotate

variable {k : ℕ} {p : ℕ → X} {e : ℕ → Y}
  {C : X → X → Finset X → Finset Y → Prop}

lemma recast {a b : X} {V W : Finset X} {L M : Finset Y} (c : C a b V L)
    (h : V = W) (l : L = M) : C a b W M := by
  subst h; subst l; exact c

lemma seg (pt : ∀ a, C a a {a} ∅)
    (link : ∀ {a b c d : X} {A B : Finset X} {D E : Finset Y} {y : Y}, C a b A D → C c d B E →
      Disjoint A B → Disjoint D E → y ∉ D → y ∉ E → b ∈ N y → c ∈ N y →
      C a d (A ∪ B) (insert y (D ∪ E)))
    (r : ((∀ i ≤ k, ∀ j ≤ k, p i = p j → i = j) ∧ (∀ i < k, ∀ j < k, e i = e j → i = j) ∧
      ∀ i < k, p i ∈ N (e i) ∧ p (i+1) ∈ N (e i))) (i : ℕ) : ∀ j, i ≤ j → j ≤ k →
    C (p i) (p j) ((Icc i j).image p) ((Ico i j).image e) := by
  intro j hij
  induction j, hij using Nat.le_induction with
  | base => intro _; simpa using pt (p i)
  | succ j hij ih =>
    intro hj
    refine recast (link (ih (by omega)) (pt (p (j+1))) ?_ (disjoint_empty_right _) ?_
      (notMem_empty (e j)) (r.2.2 j (by omega)).1 (r.2.2 j (by omega)).2) ?_ ?_
    · rw [disjoint_singleton_right, mem_image]
      rintro ⟨l,hl,h⟩
      have := r.1 l (by have := mem_Icc.mp hl; omega) (j+1) hj h
      have := mem_Icc.mp hl
      omega
    · rw [mem_image]
      rintro ⟨l,hl,h⟩
      have hl := mem_Ico.mp hl
      have := r.2.1 l (by omega) j (by omega) h
      omega
    · ext x
      simp only [mem_union, mem_image, mem_Icc, mem_singleton]
      constructor
      · rintro (⟨l,hl,rfl⟩ | rfl)
        · exact ⟨l, by omega, rfl⟩
        · exact ⟨j+1, by omega, rfl⟩
      · rintro ⟨l,hl,rfl⟩
        by_cases h : l = j+1
        · right; rw [h]
        · exact Or.inl ⟨l, by omega, rfl⟩
    · ext x
      simp only [union_empty, mem_insert, mem_image, mem_Ico]
      constructor
      · rintro (rfl | ⟨l,hl,rfl⟩)
        · exact ⟨j, by omega, rfl⟩
        · exact ⟨l, by omega, rfl⟩
      · rintro ⟨l,hl,rfl⟩
        by_cases h : l = j
        · left; rw [h]
        · exact Or.inr ⟨l, by omega, rfl⟩

end Rotate

section Moves

variable {k : ℕ} {p : ℕ → X} {e : ℕ → Y} {v : X}
  {C : X → X → Finset X → Finset Y → Prop}

lemma disj (r : ((∀ i ≤ k, ∀ j ≤ k, p i = p j → i = j) ∧ (∀ i < k, ∀ j < k, e i = e j → i = j) ∧
      ∀ i < k, p i ∈ N (e i) ∧ p (i+1) ∈ N (e i))) {i j l m : ℕ} (h : j < l) (hm : m ≤ k) :
    Disjoint ((Icc i j).image p) ((Icc l m).image p) := by
  rw [disjoint_left]
  simp only [mem_image, mem_Icc]
  rintro x ⟨a,ha,rfl⟩ ⟨b,hb,h'⟩
  have := r.1 b (by omega) a (by omega) h'
  omega

lemma disjL (r : ((∀ i ≤ k, ∀ j ≤ k, p i = p j → i = j) ∧ (∀ i < k, ∀ j < k, e i = e j → i = j) ∧
      ∀ i < k, p i ∈ N (e i) ∧ p (i+1) ∈ N (e i))) {i j l m : ℕ} (h : j ≤ l) (hm : m ≤ k) :
    Disjoint ((Ico i j).image e) ((Ico l m).image e) := by
  rw [disjoint_left]
  simp only [mem_image, mem_Ico]
  rintro x ⟨a,ha,rfl⟩ ⟨b,hb,h'⟩
  have := r.2.1 b (by omega) a (by omega) h'
  omega

/-- Put `v` between `p i` and `p (i+1)`. -/
lemma put_between [Fintype X] (pt : ∀ a, C a a {a} ∅)
    (link : ∀ {a b c d : X} {A B : Finset X} {D E : Finset Y} {y : Y}, C a b A D → C c d B E →
      Disjoint A B → Disjoint D E → y ∉ D → y ∉ E → b ∈ N y → c ∈ N y →
      C a d (A ∪ B) (insert y (D ∪ E)))
    (no : ∀ a b L, ¬ C a b univ L)
    (r : ((∀ i ≤ k, ∀ j ≤ k, p i = p j → i = j) ∧ (∀ i < k, ∀ j < k, e i = e j → i = j) ∧
      ∀ i < k, p i ∈ N (e i) ∧ p (i+1) ∈ N (e i))) (out : ∀ i ≤ k, p i ≠ v)
    (all : ∀ x, x ≠ v → ∃ i ≤ k, p i = x) {i : ℕ} (hi : i < k) {y z : Y} (yz : y ≠ z)
    (hy : ∀ j < k, j ≠ i → e j ≠ y) (hz : ∀ j < k, j ≠ i → e j ≠ z)
    (yp : p i ∈ N y) (yv : v ∈ N y) (zv : v ∈ N z) (zp : p (i+1) ∈ N z) : False := by
  have c1 := link (seg pt link r 0 i (by omega) hi.le) (pt v) (y := y)
    (by
      rw [disjoint_singleton_right, mem_image]
      rintro ⟨l,hl,h⟩
      exact out l (by have := mem_Icc.mp hl; omega) h) (disjoint_empty_right _)
    (by
      rw [mem_image]
      rintro ⟨l,hl,h⟩
      have := mem_Ico.mp hl
      exact hy l (by omega) (by omega) h) (notMem_empty _) yp yv
  have c2 := link c1 (seg pt link r (i+1) k hi le_rfl) (y := z)
    (by
      rw [disjoint_union_left]
      refine ⟨disj r (by omega) le_rfl, ?_⟩
      rw [disjoint_singleton_left, mem_image]
      rintro ⟨l,hl,h⟩
      exact out l (by have := mem_Icc.mp hl; omega) h)
    (by
      rw [union_empty, disjoint_insert_left]
      refine ⟨?_, disjL r (by omega) le_rfl⟩
      rw [mem_image]
      rintro ⟨l,hl,h⟩
      have := mem_Ico.mp hl
      exact hy l (by omega) (by omega) h)
    (by
      rw [union_empty, mem_insert, mem_image, not_or]
      refine ⟨yz.symm, ?_⟩
      rintro ⟨l,hl,h⟩
      have := mem_Ico.mp hl
      exact hz l (by omega) (by omega) h)
    (by
      rw [mem_image]
      rintro ⟨l,hl,h⟩
      have := mem_Ico.mp hl
      exact hz l (by omega) (by omega) h) zv zp
  refine no _ _ _ (recast c2 ?_ rfl)
  rw [eq_univ_iff_forall]
  intro x
  by_cases hx : x = v
  · simp [hx]
  obtain ⟨j,hj,rfl⟩ := all x hx
  simp only [mem_union, mem_image, mem_Icc]
  by_cases h : j ≤ i
  · exact Or.inl (Or.inl ⟨j, by omega, rfl⟩)
  · exact Or.inr ⟨j, by omega, rfl⟩

/-- Put `v` before the first point. -/
lemma put_first [Fintype X] (pt : ∀ a, C a a {a} ∅)
    (link : ∀ {a b c d : X} {A B : Finset X} {D E : Finset Y} {y : Y}, C a b A D → C c d B E →
      Disjoint A B → Disjoint D E → y ∉ D → y ∉ E → b ∈ N y → c ∈ N y →
      C a d (A ∪ B) (insert y (D ∪ E)))
    (no : ∀ a b L, ¬ C a b univ L)
    (r : ((∀ i ≤ k, ∀ j ≤ k, p i = p j → i = j) ∧ (∀ i < k, ∀ j < k, e i = e j → i = j) ∧
      ∀ i < k, p i ∈ N (e i) ∧ p (i+1) ∈ N (e i))) (out : ∀ i ≤ k, p i ≠ v)
    (all : ∀ x, x ≠ v → ∃ i ≤ k, p i = x) {y : Y}
    (hy : ∀ j < k, e j ≠ y) (yv : v ∈ N y) (yp : p 0 ∈ N y) : False := by
  have c := link (pt v) (seg pt link r 0 k (by omega) le_rfl) (y := y)
    (by
      rw [disjoint_singleton_left, mem_image]
      rintro ⟨l,hl,h⟩
      exact out l (by have := mem_Icc.mp hl; omega) h) (disjoint_empty_left _) (notMem_empty _)
    (by
      rw [mem_image]
      rintro ⟨l,hl,h⟩
      have := mem_Ico.mp hl
      exact hy l (by omega) h) yv yp
  refine no _ _ _ (recast c ?_ rfl)
  rw [eq_univ_iff_forall]
  intro x
  by_cases hx : x = v
  · simp [hx]
  obtain ⟨j,hj,rfl⟩ := all x hx
  simp only [mem_union, mem_image, mem_Icc]
  exact Or.inr ⟨j, by omega, rfl⟩

/-- Put `v` after the last point. -/
lemma put_last [Fintype X] (pt : ∀ a, C a a {a} ∅)
    (link : ∀ {a b c d : X} {A B : Finset X} {D E : Finset Y} {y : Y}, C a b A D → C c d B E →
      Disjoint A B → Disjoint D E → y ∉ D → y ∉ E → b ∈ N y → c ∈ N y →
      C a d (A ∪ B) (insert y (D ∪ E)))
    (no : ∀ a b L, ¬ C a b univ L)
    (r : ((∀ i ≤ k, ∀ j ≤ k, p i = p j → i = j) ∧ (∀ i < k, ∀ j < k, e i = e j → i = j) ∧
      ∀ i < k, p i ∈ N (e i) ∧ p (i+1) ∈ N (e i))) (out : ∀ i ≤ k, p i ≠ v)
    (all : ∀ x, x ≠ v → ∃ i ≤ k, p i = x) {y : Y}
    (hy : ∀ j < k, e j ≠ y) (yv : v ∈ N y) (yp : p k ∈ N y) : False := by
  have c := link (seg pt link r 0 k (by omega) le_rfl) (pt v) (y := y)
    (by
      rw [disjoint_singleton_right, mem_image]
      rintro ⟨l,hl,h⟩
      exact out l (by have := mem_Icc.mp hl; omega) h) (disjoint_empty_right _)
    (by
      rw [mem_image]
      rintro ⟨l,hl,h⟩
      have := mem_Ico.mp hl
      exact hy l (by omega) h) (notMem_empty _) yp yv
  refine no _ _ _ (recast c ?_ rfl)
  rw [eq_univ_iff_forall]
  intro x
  by_cases hx : x = v
  · simp [hx]
  obtain ⟨j,hj,rfl⟩ := all x hx
  simp only [mem_union, mem_image, mem_Icc]
  exact Or.inl ⟨j, by omega, rfl⟩

/-- Start at `v`, go back along the first segment, and use the spare label to jump ahead. -/
lemma turn_first [Fintype X] (pt : ∀ a, C a a {a} ∅)
    (link : ∀ {a b c d : X} {A B : Finset X} {D E : Finset Y} {y : Y}, C a b A D → C c d B E →
      Disjoint A B → Disjoint D E → y ∉ D → y ∉ E → b ∈ N y → c ∈ N y →
      C a d (A ∪ B) (insert y (D ∪ E)))
    (rev : ∀ {a b : X} {V : Finset X} {L : Finset Y}, C a b V L → C b a V L)
    (no : ∀ a b L, ¬ C a b univ L)
    (r : ((∀ i ≤ k, ∀ j ≤ k, p i = p j → i = j) ∧ (∀ i < k, ∀ j < k, e i = e j → i = j) ∧
      ∀ i < k, p i ∈ N (e i) ∧ p (i+1) ∈ N (e i))) (out : ∀ i ≤ k, p i ≠ v)
    (all : ∀ x, x ≠ v → ∃ i ≤ k, p i = x) {y : Y}
    (hy : ∀ j < k, e j ≠ y) {j : ℕ} (hj : j < k) (vj : v ∈ N (e j))
    (y0 : p 0 ∈ N y) (yj : p (j+1) ∈ N y) : False := by
  have c1 := link (pt v) (rev (seg pt link r 0 j (by omega) hj.le)) (y := e j)
    (by
      rw [disjoint_singleton_left, mem_image]
      rintro ⟨l,hl,h⟩
      exact out l (by have := mem_Icc.mp hl; omega) h) (disjoint_empty_left _) (notMem_empty _)
    (by
      rw [mem_image]
      rintro ⟨l,hl,h⟩
      have := mem_Ico.mp hl
      have := r.2.1 l (by omega) j hj h
      omega) vj (r.2.2 j hj).1
  have c2 := link c1 (seg pt link r (j+1) k hj le_rfl) (y := y)
    (by
      rw [disjoint_union_left]
      refine ⟨?_, disj r (by omega) le_rfl⟩
      rw [disjoint_singleton_left, mem_image]
      rintro ⟨l,hl,h⟩
      exact out l (by have := mem_Icc.mp hl; omega) h)
    (by
      rw [empty_union, disjoint_insert_left]
      refine ⟨?_, disjL r (by omega) le_rfl⟩
      rw [mem_image]
      rintro ⟨l,hl,h⟩
      have := mem_Ico.mp hl
      have := r.2.1 l (by omega) j hj h
      omega)
    (by
      rw [empty_union, mem_insert, mem_image, not_or]
      refine ⟨(hy j hj).symm, ?_⟩
      rintro ⟨l,hl,h⟩
      have := mem_Ico.mp hl
      exact hy l (by omega) h)
    (by
      rw [mem_image]
      rintro ⟨l,hl,h⟩
      have := mem_Ico.mp hl
      exact hy l (by omega) h) y0 yj
  refine no _ _ _ (recast c2 ?_ rfl)
  rw [eq_univ_iff_forall]
  intro x
  by_cases hx : x = v
  · simp [hx]
  obtain ⟨l,hl,rfl⟩ := all x hx
  simp only [mem_union, mem_image, mem_Icc]
  by_cases h : l ≤ j
  · exact Or.inl (Or.inr ⟨l, by omega, rfl⟩)
  · exact Or.inr ⟨l, by omega, rfl⟩

/-- Leave the path at `p i`, visit `v`, and traverse the next segment backwards. -/
lemma turn_mid [Fintype X] (pt : ∀ a, C a a {a} ∅)
    (link : ∀ {a b c d : X} {A B : Finset X} {D E : Finset Y} {y : Y}, C a b A D → C c d B E →
      Disjoint A B → Disjoint D E → y ∉ D → y ∉ E → b ∈ N y → c ∈ N y →
      C a d (A ∪ B) (insert y (D ∪ E)))
    (rev : ∀ {a b : X} {V : Finset X} {L : Finset Y}, C a b V L → C b a V L)
    (no : ∀ a b L, ¬ C a b univ L)
    (r : ((∀ i ≤ k, ∀ j ≤ k, p i = p j → i = j) ∧ (∀ i < k, ∀ j < k, e i = e j → i = j) ∧
      ∀ i < k, p i ∈ N (e i) ∧ p (i+1) ∈ N (e i))) (out : ∀ i ≤ k, p i ≠ v)
    (all : ∀ x, x ≠ v → ∃ i ≤ k, p i = x) {y : Y}
    (hy : ∀ j < k, e j ≠ y) {i j : ℕ} (hij : i < j) (hj : j < k)
    (vi : v ∈ N (e i)) (vj : v ∈ N (e j))
    (yi : p (i+1) ∈ N y) (yj : p (j+1) ∈ N y) : False := by
  have c0 := link (seg pt link r 0 i (by omega) (by omega)) (pt v) (y := e i)
    (by
      rw [disjoint_singleton_right, mem_image]
      rintro ⟨l,hl,h⟩
      exact out l (by have := mem_Icc.mp hl; omega) h) (disjoint_empty_right _)
    (by
      rw [mem_image]
      rintro ⟨l,hl,h⟩
      have := mem_Ico.mp hl
      have := r.2.1 l (by omega) i (by omega) h
      omega) (notMem_empty _) (r.2.2 i (by omega)).1 vi
  have c1 := link c0 (rev (seg pt link r (i+1) j hij hj.le)) (y := e j)
    (by
      rw [disjoint_union_left]
      refine ⟨disj r (by omega) hj.le, ?_⟩
      rw [disjoint_singleton_left, mem_image]
      rintro ⟨l,hl,h⟩
      exact out l (by have := mem_Icc.mp hl; omega) h)
    (by
      rw [union_empty, disjoint_insert_left]
      refine ⟨?_, disjL r (by omega) hj.le⟩
      rw [mem_image]
      rintro ⟨l,hl,h⟩
      have := mem_Ico.mp hl
      have := r.2.1 l (by omega) i (by omega) h
      omega)
    (by
      rw [union_empty, mem_insert, mem_image, not_or]
      refine ⟨fun h => by have := r.2.1 j hj i (by omega) h; omega, ?_⟩
      rintro ⟨l,hl,h⟩
      have := mem_Ico.mp hl
      have := r.2.1 l (by omega) j hj h
      omega)
    (by
      rw [mem_image]
      rintro ⟨l,hl,h⟩
      have := mem_Ico.mp hl
      have := r.2.1 l (by omega) j hj h
      omega) vj (r.2.2 j hj).1
  have c2 := link c1 (seg pt link r (j+1) k hj le_rfl) (y := y)
    (by
      rw [disjoint_union_left, disjoint_union_left]
      refine ⟨⟨disj r (by omega) le_rfl, ?_⟩, disj r (by omega) le_rfl⟩
      rw [disjoint_singleton_left, mem_image]
      rintro ⟨l,hl,h⟩
      exact out l (by have := mem_Icc.mp hl; omega) h)
    (by
      rw [disjoint_left]
      simp only [union_empty, mem_insert, mem_union, mem_image, mem_Ico]
      rintro z hz ⟨l,hl,rfl⟩
      rcases hz with h | (h | ⟨a,ha,h⟩) | ⟨a,ha,h⟩
      · have := r.2.1 l (by omega) j hj h
        omega
      · have := r.2.1 l (by omega) i (by omega) h
        omega
      · have := r.2.1 a (by omega) l (by omega) h
        omega
      · have := r.2.1 a (by omega) l (by omega) h
        omega)
    (by
      simp only [union_empty, mem_insert, mem_union, mem_image, mem_Ico]
      rintro (h | (h | ⟨a,ha,h⟩) | ⟨a,ha,h⟩)
      · exact hy j hj h.symm
      · exact hy i (by omega) h.symm
      · exact hy a (by omega) h
      · exact hy a (by omega) h)
    (by
      rw [mem_image]
      rintro ⟨l,hl,h⟩
      have := mem_Ico.mp hl
      exact hy l (by omega) h) yi yj
  refine no _ _ _ (recast c2 ?_ rfl)
  rw [eq_univ_iff_forall]
  intro x
  by_cases hx : x = v
  · simp [hx]
  obtain ⟨l,hl,rfl⟩ := all x hx
  simp only [mem_union, mem_image, mem_Icc]
  by_cases h : l ≤ i
  · exact Or.inl (Or.inl (Or.inl ⟨l, by omega, rfl⟩))
  by_cases h' : l ≤ j
  · exact Or.inl (Or.inr ⟨l, by omega, rfl⟩)
  · exact Or.inr ⟨l, by omega, rfl⟩

end Moves
section Count

variable [Fintype X] [Fintype Y] {k : ℕ} {p : ℕ → X} {e : ℕ → Y} {v : X}
  {C : X → X → Finset X → Finset Y → Prop}

/-- Around each point there are two small labels through it, or one label much smaller than
the number of points not accounted for by the degree of the point. -/
lemma local_small (pt : ∀ a, C a a {a} ∅)
    (link : ∀ {a b c d : X} {A B : Finset X} {D E : Finset Y} {y : Y}, C a b A D → C c d B E →
      Disjoint A B → Disjoint D E → y ∉ D → y ∉ E → b ∈ N y → c ∈ N y →
      C a d (A ∪ B) (insert y (D ∪ E)))
    (rev : ∀ {a b : X} {V : Finset X} {L : Finset Y}, C a b V L → C b a V L)
    (no : ∀ a b L, ¬ C a b univ L)
    (r : ((∀ i ≤ k, ∀ j ≤ k, p i = p j → i = j) ∧ (∀ i < k, ∀ j < k, e i = e j → i = j) ∧
      ∀ i < k, p i ∈ N (e i) ∧ p (i+1) ∈ N (e i))) (out : ∀ i ≤ k, p i ≠ v)
    (all : ∀ x, x ≠ v → ∃ i ≤ k, p i = x) (size : Fintype.card X = k + 2)
    (pos : ∀ y x, x ∈ N y → 2 ≤ (N y).card)
    (spare : ∃ y, 2 ≤ (N y).card ∧ ∀ j < k, e j ≠ y) :
    (∃ y z, y ≠ z ∧ v ∈ N y ∧ v ∈ N z ∧ (∀ j < k, e j ≠ y) ∧ (∀ j < k, e j ≠ z) ∧
      (N y).card + (N z).card ≤ Fintype.card X) ∨
    ∃ y, 2 ≤ (N y).card ∧
      (univ.filter fun z => v ∈ N z).card + (N y).card + 1 ≤ Fintype.card X ∧
      ∀ z, z ≠ y → 2 ≤ (N z).card → (∀ j < k, e j ≠ z) →
        (univ.filter fun z => v ∈ N z).card + (N z).card ≤ Fintype.card X := by
  have inj : ∀ T : Finset ℕ, (∀ i ∈ T, i ≤ k) → (T.image p).card = T.card := by
    intro T hT
    apply card_image_of_injOn
    intro i hi j hj h
    exact r.1 i (hT i hi) j (hT j hj) h
  have add : ∀ (T : Finset ℕ) (y : Y), (∀ i ∈ T, i ≤ k) → (∀ i ∈ T, p i ∉ N y) →
      (N y).card + T.card ≤ Fintype.card X := by
    intro T y hT hy
    rw [← inj T hT, ← card_union_of_disjoint]
    · exact card_le_univ _
    · rw [disjoint_right]
      intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact hy i hi
  have shift : ∀ T : Finset ℕ, (insert 0 (T.image (· + 1))).card = T.card + 1 := by
    intro T
    rw [card_insert_of_notMem (by simp), card_image_of_injective _ (add_left_injective 1)]
  by_cases two : ∃ y z, y ≠ z ∧ v ∈ N y ∧ v ∈ N z ∧ (∀ j < k, e j ≠ y) ∧ (∀ j < k, e j ≠ z)
  · obtain ⟨y,z,yz,vy,vz,hy,hz⟩ := two
    left
    refine ⟨y,z,yz,vy,vz,hy,hz,?_⟩
    let A := (range (k+1)).filter fun i => p i ∈ N y
    have small : (N y).card ≤ A.card + 1 := by
      calc (N y).card ≤ (insert v (A.image p)).card := by
            apply card_le_card
            intro x hx
            by_cases h : x = v
            · simp [h]
            obtain ⟨i,hi,rfl⟩ := all x h
            exact mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨by simp; omega,hx⟩))
        _ ≤ (A.image p).card + 1 := card_insert_le _ _
        _ ≤ A.card + 1 := by have := card_image_le (s := A) (f := p); omega
    have lt : ∀ i ∈ A, i < k ∧ p i ∈ N y := by
      intro i hi
      obtain ⟨hi,hp⟩ := mem_filter.mp hi
      have hi := mem_range.mp hi
      refine ⟨?_,hp⟩
      by_contra h
      have : i = k := by omega
      subst this
      exact put_last pt link no r out all hy vy hp
    have := add (insert 0 (A.image (· + 1))) z (by
        intro i hi
        rcases mem_insert.mp hi with rfl | hi
        · omega
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
        have := (lt j hj).1
        omega) (by
        intro i hi hp
        rcases mem_insert.mp hi with rfl | hi
        · exact put_first pt link no r out all hz vz hp
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
        exact put_between pt link no r out all (lt j hj).1 yz (fun l hl _ => hy l hl) (fun l hl _ => hz l hl)
          (lt j hj).2 vy vz hp)
    rw [shift] at this
    omega
  right
  let R := (range k).filter fun i => v ∈ N (e i)
  have hR : ∀ i ∈ R, i < k ∧ v ∈ N (e i) := fun i hi =>
    ⟨mem_range.mp (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩
  have avoid : ∀ y, (∀ j < k, e j ≠ y) → v ∉ N y →
      (N y).card + R.card + 1 ≤ Fintype.card X := by
    intro y hy vy
    let M := insert 0 (R.image (· + 1))
    have hM : ∀ i ∈ M, i ≤ k := by
      intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · omega
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      have := (hR j hj).1
      omega
    let F := (range (k+1)).filter fun i => p i ∈ N y
    have NF : (N y).card ≤ F.card := by
      refine (card_le_card ?_).trans (card_image_le (s := F) (f := p))
      intro x hx
      obtain ⟨i,hi,rfl⟩ := all x (fun h => vy (h ▸ hx))
      exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_range.mpr (by omega),hx⟩)
    have one : (F ∩ M).card ≤ 1 := by
      rw [card_le_one]
      have key : ∀ a ∈ F ∩ M, ∀ b ∈ F ∩ M, ¬ a < b := by
        intro a ha b hb ab
        have pa := (mem_filter.mp (mem_inter.mp ha).1).2
        have pb := (mem_filter.mp (mem_inter.mp hb).1).2
        rcases mem_insert.mp (mem_inter.mp hb).2 with rfl | hb
        · omega
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
        obtain ⟨jk,vj⟩ := hR j hj
        rcases mem_insert.mp (mem_inter.mp ha).2 with rfl | ha
        · exact turn_first pt link rev no r out all hy jk vj pa pb
        obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
        obtain ⟨ik,vi⟩ := hR i hi
        exact turn_mid pt link rev no r out all hy (by omega : i < j) jk vi vj pa pb
      intro a ha b hb
      have := key a ha b hb
      have := key b hb a ha
      omega
    have rest : (F \ M).card + M.card ≤ k + 1 := by
      rw [← card_union_of_disjoint sdiff_disjoint]
      calc _ ≤ (range (k+1)).card := by
            apply card_le_card
            intro i hi
            rcases mem_union.mp hi with hi | hi
            · exact (mem_filter.mp (mem_sdiff.mp hi).1).1
            · have := hM i hi
              exact mem_range.mpr (by omega)
        _ = _ := card_range _
    have parts := card_sdiff_add_card_inter F M
    have cM : M.card = R.card + 1 := shift R
    omega
  by_cases hv : ∃ y, v ∈ N y ∧ ∀ j < k, e j ≠ y
  · obtain ⟨y,vy,hy⟩ := hv
    have y2 := pos y v vy
    have deg : (univ.filter fun z => v ∈ N z).card ≤ R.card + 1 := by
      calc _ ≤ (insert y (R.image e)).card := by
            apply card_le_card
            intro z hz
            have hz := (mem_filter.mp hz).2
            by_cases h : ∀ j < k, e j ≠ z
            · by_cases h' : y = z
              · simp [h']
              · exact (two ⟨y,z,h',vy,hz,hy,h⟩).elim
            · push Not at h
              obtain ⟨j,hj,rfl⟩ := h
              exact mem_insert_of_mem (mem_image_of_mem _
                (mem_filter.mpr ⟨mem_range.mpr hj,hz⟩))
        _ ≤ (R.image e).card + 1 := card_insert_le _ _
        _ ≤ R.card + 1 := by have := card_image_le (s := R) (f := e); omega
    refine ⟨y,y2,?_,fun z zy _ hz => ?_⟩
    swap
    · have := avoid z hz (fun h => two ⟨z,y,zy,h,vy,hz,hy⟩)
      omega
    obtain ⟨x,hx,xv⟩ := exists_mem_ne (by omega : 1 < (N y).card) v
    obtain ⟨q,hq,rfl⟩ := all x xv
    have miss1 : ∀ i ∈ R, p i ∉ N y := by
      intro i hi hp
      obtain ⟨hik,hiv⟩ := hR i hi
      exact put_between pt link no r out all hik (hy i hik).symm (fun l hl _ => hy l hl)
        (fun l hl ne h => ne (r.2.1 l hl i hik h)) hp vy hiv (r.2.2 i hik).2
    have miss2 : ∀ i ∈ R, p (i+1) ∉ N y := by
      intro i hi hp
      obtain ⟨hik,hiv⟩ := hR i hi
      exact put_between pt link no r out all hik (hy i hik) 
        (fun l hl ne h => ne (r.2.1 l hl i hik h)) (fun l hl _ => hy l hl) (r.2.2 i hik).1 hiv vy hp
    have q0 : 0 < q := by
      rcases Nat.eq_zero_or_pos q with h | h
      · subst h; exact (put_first pt link no r out all hy vy hx).elim
      · exact h
    have qk : q < k := by
      rcases Nat.lt_or_ge q k with h | h
      · exact h
      · have : q = k := by omega
        subst this; exact (put_last pt link no r out all hy vy hx).elim
    let R1 := R.filter (· < q)
    let R2 := R.filter (q < ·)
    have split : R.card ≤ R1.card + R2.card := by
      refine (card_le_card ?_).trans (card_union_le R1 R2)
      intro i hi
      rcases lt_trichotomy i q with h | h | h
      · exact mem_union_left _ (mem_filter.mpr ⟨hi,h⟩)
      · subst h; exact (miss1 i hi hx).elim
      · exact mem_union_right _ (mem_filter.mpr ⟨hi,h⟩)
    have left : ∀ i ∈ insert 0 (R1.image (· + 1)), i < q := by
      intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · exact q0
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      obtain ⟨hj,jq⟩ := mem_filter.mp hj
      have : j + 1 ≠ q := by
        intro h
        rw [← h] at hx
        exact miss2 j hj hx
      omega
    have right : ∀ i ∈ insert k R2, q < i ∧ i ≤ k := by
      intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · exact ⟨qk,le_rfl⟩
      obtain ⟨hj,jq⟩ := mem_filter.mp hi
      exact ⟨jq,(hR i hj).1.le⟩
    have tot := add (insert 0 (R1.image (· + 1)) ∪ insert k R2) y (by
        intro i hi
        rcases mem_union.mp hi with hi | hi
        · have := left i hi; omega
        · exact (right i hi).2) (by
        intro i hi hp
        rcases mem_union.mp hi with hi | hi
        · rcases mem_insert.mp hi with rfl | hi
          · exact put_first pt link no r out all hy vy hp
          obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
          exact miss2 j (mem_filter.mp hj).1 hp
        · rcases mem_insert.mp hi with rfl | hi
          · exact put_last pt link no r out all hy vy hp
          exact miss1 i (mem_filter.mp hi).1 hp)
    rw [card_union_of_disjoint (by
        rw [disjoint_left]
        intro i hi hj
        have := left i hi
        have := (right i hj).1
        omega), shift, card_insert_of_notMem (by
        intro h
        have := (hR k (mem_filter.mp h).1).1
        omega)] at tot
    omega
  · obtain ⟨y,y2,hy⟩ := spare
    have vy : v ∉ N y := fun h => hv ⟨y,h,hy⟩
    have deg : (univ.filter fun z => v ∈ N z).card ≤ R.card := by
      refine (card_le_card ?_).trans (card_image_le (s := R) (f := e))
      intro z hz
      have hz := (mem_filter.mp hz).2
      by_cases h : ∀ j < k, e j ≠ z
      · exact (hv ⟨z,hz,h⟩).elim
      · push Not at h
        obtain ⟨j,hj,rfl⟩ := h
        exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_range.mpr hj,hz⟩)
    refine ⟨y,y2,by have := avoid y hy vy; omega,fun z _ _ hz => ?_⟩
    have := avoid z hz (fun h => hv ⟨z,h,hz⟩)
    omega

/-- Two small labels exist as soon as each point satisfies the local condition. -/
lemma pair_small (big : 2 ≤ Fintype.card X)
    (many : Fintype.card X ≤ (univ.filter fun y => 2 ≤ (N y).card).card + 1)
    (pos : ∀ y x, x ∈ N y → 2 ≤ (N y).card)
    (loc : ∀ v, (∃ y z, y ≠ z ∧ v ∈ N y ∧ v ∈ N z ∧
        (N y).card + (N z).card ≤ Fintype.card X) ∨
      ∃ y, 2 ≤ (N y).card ∧
        (univ.filter fun z => v ∈ N z).card + (N y).card + 1 ≤ Fintype.card X) :
    ∃ y z, y ≠ z ∧ 2 ≤ (N y).card ∧ 2 ≤ (N z).card ∧
      (N y).card + (N z).card ≤ Fintype.card X := by
  by_contra h
  push Not at h
  set m := Fintype.card X with hm
  let W := univ.filter fun y => 2 ≤ (N y).card
  have Wn : W.Nonempty := card_pos.mp (by change m ≤ W.card + 1 at many; omega)
  obtain ⟨A,hA,mn⟩ := exists_min_image W (fun y => (N y).card) Wn
  have A2 := (mem_filter.mp hA).2
  have deg : ∀ v, (univ.filter fun z => v ∈ N z).card + (N A).card + 1 ≤ m := by
    intro v
    rcases loc v with ⟨y,z,yz,vy,vz,hs⟩ | ⟨y,y2,hs⟩
    · have := h y z yz (pos y v vy) (pos z v vz)
      omega
    · have := mn y (mem_filter.mpr ⟨mem_univ _,y2⟩)
      omega
  have dbl : ∑ v : X, (univ.filter fun z => v ∈ N z).card = ∑ y : Y, (N y).card := by
    simp only [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [← card_filter]
    congr 1
    ext x; simp
  have up : ∑ v : X, ((univ.filter fun z => v ∈ N z).card + (N A).card + 1) ≤ m * m := by
    refine (sum_le_sum fun v _ => deg v).trans ?_
    simp [← hm]
  rw [sum_add_distrib, sum_add_distrib, dbl] at up
  simp only [sum_const, card_univ, smul_eq_mul, ← hm, mul_one] at up
  have low : (N A).card + (W.card - 1) * (m + 1 - (N A).card) ≤ ∑ y : Y, (N y).card := by
    calc _ ≤ (N A).card + ∑ y ∈ W.erase A, (N y).card := by
          rw [← card_erase_of_mem hA]
          refine Nat.add_le_add_left (card_nsmul_le_sum _ _ _ ?_) _
          intro y hy
          obtain ⟨ne,hy⟩ := mem_erase.mp hy
          have := h y A ne (mem_filter.mp hy).2 A2
          omega
      _ = ∑ y ∈ W, (N y).card := add_sum_erase W (fun y => (N y).card) hA
      _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
  change m ≤ W.card + 1 at many
  have a1 : (N A).card + 1 ≤ m := by
    have : Nonempty X := Fintype.card_pos_iff.mp (by omega)
    have := deg (Classical.arbitrary X)
    omega
  obtain ⟨c,hc⟩ : ∃ c, W.card - 1 = m - 2 + c := ⟨W.card - 1 - (m-2), by omega⟩
  obtain ⟨d,hd⟩ : ∃ d, m = (N A).card + 1 + d := ⟨m - ((N A).card+1), by omega⟩
  obtain ⟨b,hb⟩ : ∃ b, (N A).card = b + 2 := ⟨(N A).card - 2, by omega⟩
  rw [hc] at low
  have e1 : m + 1 - (N A).card = d + 2 := by omega
  have e2 : m - 2 = b + 1 + d := by omega
  rw [e1,e2] at low
  rw [hb] at low up hd
  rw [hd] at up
  nlinarith [Nat.zero_le (c*(d+2))]

end Count
/-- Paths of the bipartite graph between left vertices satisfy the joining rule. -/
lemma path_link {G : SimpleGraph (X ⊕ Y)} (adj : ∀ y x, x ∈ N y ↔ G.Adj (Sum.inl x) (Sum.inr y))
    {a b c d : X} {A B : Finset X} {D E : Finset Y} {y : Y}
    (ih : (∃ q : G.Path (Sum.inl a) (Sum.inl b),
      (∀ u, Sum.inl u ∈ q.val.support ↔ u ∈ A) ∧ ∀ u, Sum.inr u ∈ q.val.support ↔ u ∈ D))
    (jh : (∃ q : G.Path (Sum.inl c) (Sum.inl d),
      (∀ u, Sum.inl u ∈ q.val.support ↔ u ∈ B) ∧ ∀ u, Sum.inr u ∈ q.val.support ↔ u ∈ E))
    (v : Disjoint A B) (w : Disjoint D E) (hd : y ∉ D) (he : y ∉ E)
    (hb : b ∈ N y) (hc : c ∈ N y) :
    (∃ q : G.Path (Sum.inl a) (Sum.inl d),
      (∀ u, Sum.inl u ∈ q.val.support ↔ u ∈ A ∪ B) ∧ ∀ u, Sum.inr u ∈ q.val.support ↔ u ∈ insert y (D ∪ E)) := by
  obtain ⟨⟨p,hp⟩,px,py⟩ := ih
  obtain ⟨⟨q,hq⟩,qx,qy⟩ := jh
  let r : G.Walk (Sum.inl a) (Sum.inl d) :=
    p.append (.cons ((adj _ _).mp hb) (.cons ((adj _ _).mp hc).symm q))
  have e : r.support = p.support ++ (Sum.inr y :: q.support) := by
    simp [r,SimpleGraph.Walk.support_append]
  have hr : r.IsPath := by
    rw [SimpleGraph.Walk.isPath_def,e]
    apply hp.support_nodup.append
    · exact List.nodup_cons.mpr ⟨fun u => he ((qy y).mp u),hq.support_nodup⟩
    · intro z zp zq
      rcases List.mem_cons.mp zq with rfl | zq
      · exact hd ((py y).mp zp)
      cases z with
      | inl x => exact disjoint_left.mp v ((px x).mp zp) ((qx x).mp zq)
      | inr i => exact disjoint_left.mp w ((py i).mp zp) ((qy i).mp zq)
  refine ⟨⟨r,hr⟩,?_,?_⟩
  · intro x
    change Sum.inl x ∈ r.support ↔ _
    rw [e,List.mem_append,List.mem_cons,px,qx,mem_union]
    simp
  · intro z
    change Sum.inr z ∈ r.support ↔ _
    rw [e,List.mem_append,List.mem_cons,py,qy,mem_insert,mem_union]
    simp only [Sum.inr.injEq]
    grind

/-! ### The two remaining cases -/

/-- No spare label. Right vertices are labels `y`, each with its set `N y` of left neighbours, and
there are exactly `m - 1` labels with two or more points, so that a spanning path has to use all
of them. In addition to the Hall-type condition it may be assumed that each point deletion can be
spanned, that each incidence is forced by a tight set which the label meets in exactly two points,
that two labels have total size at most `m`, and that for every point `v` there is a label whose
size plus the degree of `v` is less than `m`. -/
def H1 : Prop :=
  ∀ (m n : ℕ) (N : Fin n → Finset (Fin m)), 4 ≤ m →
    (∀ S : Finset (Fin m), S.card ≤ (univ.filter fun y => 2 ≤ (N y ∩ S).card).card + 1) →
    (∀ v : Fin m, (∃ (k : ℕ) (p : ℕ → Fin m) (e : ℕ → Fin n),
      (∀ i ≤ k, ∀ j ≤ k, p i = p j → i = j) ∧ (∀ i < k, ∀ j < k, e i = e j → i = j) ∧
      (∀ i < k, p i ∈ N (e i) ∧ p (i+1) ∈ N (e i)) ∧ ∀ x, x ∈ univ.erase v ↔ ∃ i ≤ k, p i = x)) →
    (∀ y, ∀ x ∈ N y, ∃ S : Finset (Fin m), x ∈ S ∧
      S.card = (univ.filter fun y => 2 ≤ (N y ∩ S).card).card + 1 ∧ (N y ∩ S).card = 2) →
    (∃ y z, y ≠ z ∧ 2 ≤ (N y).card ∧ 2 ≤ (N z).card ∧ (N y).card + (N z).card ≤ m) →
    (univ.filter fun y => 2 ≤ (N y).card).card + 1 = m →
    (∀ v : Fin m, ∃ y, 2 ≤ (N y).card ∧ (univ.filter fun u => v ∈ N u).card + (N y).card + 1 ≤ m) →
    (∃ (k : ℕ) (p : ℕ → Fin m) (e : ℕ → Fin n),
      (∀ i ≤ k, ∀ j ≤ k, p i = p j → i = j) ∧ (∀ i < k, ∀ j < k, e i = e j → i = j) ∧
      (∀ i < k, p i ∈ N (e i) ∧ p (i+1) ∈ N (e i)) ∧ ∀ x, x ∈ (univ : Finset (Fin m)) ↔ ∃ i ≤ k, p i = x)

/-- At least one spare label. The same minimal systems with `m` or more labels. Here each point `v`
lies on two labels of total size at most `m`, or there are two labels whose sizes are at most
`m - 1 - deg v` and `m - deg v`. -/
def H2 : Prop :=
  ∀ (m n : ℕ) (N : Fin n → Finset (Fin m)), 4 ≤ m →
    (∀ S : Finset (Fin m), S.card ≤ (univ.filter fun y => 2 ≤ (N y ∩ S).card).card + 1) →
    (∀ v : Fin m, (∃ (k : ℕ) (p : ℕ → Fin m) (e : ℕ → Fin n),
      (∀ i ≤ k, ∀ j ≤ k, p i = p j → i = j) ∧ (∀ i < k, ∀ j < k, e i = e j → i = j) ∧
      (∀ i < k, p i ∈ N (e i) ∧ p (i+1) ∈ N (e i)) ∧ ∀ x, x ∈ univ.erase v ↔ ∃ i ≤ k, p i = x)) →
    (∀ y, ∀ x ∈ N y, ∃ S : Finset (Fin m), x ∈ S ∧
      S.card = (univ.filter fun y => 2 ≤ (N y ∩ S).card).card + 1 ∧ (N y ∩ S).card = 2) →
    (∃ y z, y ≠ z ∧ 2 ≤ (N y).card ∧ 2 ≤ (N z).card ∧ (N y).card + (N z).card ≤ m) →
    m ≤ (univ.filter fun y => 2 ≤ (N y).card).card →
    (∀ v : Fin m, (∃ y z, y ≠ z ∧ v ∈ N y ∧ v ∈ N z ∧ (N y).card + (N z).card ≤ m) ∨
      ∃ y z, y ≠ z ∧ 2 ≤ (N y).card ∧ 2 ≤ (N z).card ∧
        (univ.filter fun u => v ∈ N u).card + (N y).card + 1 ≤ m ∧
        (univ.filter fun u => v ∈ N u).card + (N z).card ≤ m) →
    (∃ (k : ℕ) (p : ℕ → Fin m) (e : ℕ → Fin n),
      (∀ i ≤ k, ∀ j ≤ k, p i = p j → i = j) ∧ (∀ i < k, ∀ j < k, e i = e j → i = j) ∧
      (∀ i < k, p i ∈ N (e i) ∧ p (i+1) ∈ N (e i)) ∧ ∀ x, x ∈ (univ : Finset (Fin m)) ↔ ∃ i ≤ k, p i = x)

/-- Minimality. Points are deleted first, then single incidences. -/
theorem key (h1 : H1) (h2 : H2) (n : ℕ) (y0 : Fin n) :
    ∀ (m : ℕ) (N : Fin n → Finset (Fin (m+1))),
    (∀ S : Finset (Fin (m+1)), S.card ≤ (univ.filter fun y => 2 ≤ (N y ∩ S).card).card + 1) →
    (∃ (k : ℕ) (p : ℕ → Fin (m+1)) (e : ℕ → Fin n),
      (∀ i ≤ k, ∀ j ≤ k, p i = p j → i = j) ∧ (∀ i < k, ∀ j < k, e i = e j → i = j) ∧
      (∀ i < k, p i ∈ N (e i) ∧ p (i+1) ∈ N (e i)) ∧ ∀ x, x ∈ (univ : Finset (Fin (m+1))) ↔ ∃ i ≤ k, p i = x) := by
  intro m
  induction m with
  | zero =>
    intro N _
    refine ⟨0, fun _ => 0, fun _ => y0, by omega, by omega, by omega, ?_⟩
    exact fun x => ⟨fun _ => ⟨0,le_rfl,Subsingleton.elim (α := Fin 1) _ _⟩,fun _ => mem_univ x⟩
  | succ m ih =>
    suffices main : ∀ (s : ℕ) (N : Fin n → Finset (Fin (m+1+1))), ∑ y, (N y).card = s →
        (∀ S : Finset (Fin (m+1+1)), S.card ≤ (univ.filter fun y => 2 ≤ (N y ∩ S).card).card + 1) →
        (∃ (k : ℕ) (p : ℕ → Fin (m+1+1)) (e : ℕ → Fin n),
      (∀ i ≤ k, ∀ j ≤ k, p i = p j → i = j) ∧ (∀ i < k, ∀ j < k, e i = e j → i = j) ∧
      (∀ i < k, p i ∈ N (e i) ∧ p (i+1) ∈ N (e i)) ∧ ∀ x, x ∈ (univ : Finset (Fin (m+1+1))) ↔ ∃ i ≤ k, p i = x) from
      fun N => main _ N rfl
    intro s
    induction s using Nat.strong_induction_on with
    | _ s jh =>
    intro N hs hall
    by_contra no'
    have size : Fintype.card (Fin (m+1+1)) = m + 1 + 1 := Fintype.card_fin _
    -- every point deletion is spanned
    have runs : ∀ v : Fin (m+1+1), ∃ (p : ℕ → Fin (m+1+1)) (e : ℕ → Fin n),
        ((∀ i ≤ m, ∀ j ≤ m, p i = p j → i = j) ∧ (∀ i < m, ∀ j < m, e i = e j → i = j) ∧
      ∀ i < m, p i ∈ N (e i) ∧ p (i+1) ∈ N (e i)) ∧
        ∀ x, x ∈ univ.erase v ↔ ∃ i ≤ m, p i = x := by
      intro v
      let f := Fin.succAboveEmb v
      let M := fun y => univ.filter fun z => f z ∈ N y
      have fM : ∀ y S, ((M y ∩ S).map f) = N y ∩ S.map f := by
        intro y S
        ext x
        simp only [mem_map, mem_inter, M, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨z,⟨hz,zs⟩,rfl⟩; exact ⟨hz,z,zs,rfl⟩
        · rintro ⟨hx,z,zs,rfl⟩; exact ⟨z,⟨hx,zs⟩,rfl⟩
      obtain ⟨k,p,e,pi,ei,pe,hV⟩ := ih M (by
        intro S
        have := hall (S.map f)
        rw [card_map] at this
        refine this.trans (Nat.add_le_add_right (card_le_card ?_) 1)
        intro y hy
        have hy := (mem_filter.mp hy).2
        rw [← fM, card_map] at hy
        exact mem_filter.mpr ⟨mem_univ _,hy⟩)
      have cV : m + 1 = k + 1 := by
        have : (univ : Finset (Fin (m+1))) = (range (k+1)).image p := by
          ext x
          rw [hV, mem_image]
          constructor
          · rintro ⟨i,hi,rfl⟩; exact ⟨i,mem_range.mpr (by omega),rfl⟩
          · rintro ⟨i,hi,rfl⟩; exact ⟨i,by have := mem_range.mp hi; omega,rfl⟩
        have := congrArg card this
        rw [card_image_of_injOn, card_range, card_univ, Fintype.card_fin] at this
        · exact this
        intro i hi j hj h
        have hi := mem_range.mp hi
        have hj := mem_range.mp hj
        exact pi i (by omega) j (by omega) h
      obtain rfl : k = m := by omega
      refine ⟨fun i => f (p i),e,⟨fun i hi j hj h => pi i hi j hj (f.injective h),ei,
        fun i hi => ⟨(mem_filter.mp (pe i hi).1).2,(mem_filter.mp (pe i hi).2).2⟩⟩,?_⟩
      intro x
      rw [mem_erase]
      constructor
      · rintro ⟨hx,_⟩
        obtain ⟨z,rfl⟩ := Fin.exists_succAbove_eq hx
        obtain ⟨i,hi,rfl⟩ := (hV z).mp (mem_univ z)
        exact ⟨i,hi,rfl⟩
      · rintro ⟨i,_,rfl⟩
        exact ⟨Fin.succAbove_ne v (p i),mem_univ _⟩
    -- every incidence is forced
    have crit : ∀ y, ∀ x ∈ N y, ∃ S : Finset (Fin (m+1+1)), x ∈ S ∧ S.card = (univ.filter fun y => 2 ≤ (N y ∩ S).card).card + 1 ∧
        (N y ∩ S).card = 2 := by
      intro y x hx
      let M := Function.update N y ((N y).erase x)
      have My : M y = (N y).erase x := Function.update_self ..
      have Mz : ∀ z, z ≠ y → M z = N z := fun z hz => Function.update_of_ne hz ..
      have sub : ∀ z, M z ⊆ N z := by
        intro z
        by_cases h : z = y
        · subst h; rw [My]; exact erase_subset _ _
        · rw [Mz z h]
      have lt : ∑ z, (M z).card < s := by
        rw [← hs]
        refine sum_lt_sum (fun z _ => card_le_card (sub z)) ⟨y,mem_univ _,?_⟩
        rw [My]
        exact card_erase_lt_of_mem hx
      have bad : ¬ ∀ S : Finset (Fin (m+1+1)), S.card ≤ (univ.filter fun y => 2 ≤ (M y ∩ S).card).card + 1 := by
        intro h
        obtain ⟨k,p,e,pi,ei,pe,hV⟩ := jh _ lt M rfl h
        exact no' ⟨k,p,e,pi,ei,fun i hi => ⟨sub _ (pe i hi).1,sub _ (pe i hi).2⟩,hV⟩
      push Not at bad
      obtain ⟨S,hS⟩ := bad
      have hN := hall S
      have inc : (univ.filter fun y => 2 ≤ (N y ∩ S).card) ⊆ insert y ((univ.filter fun y => 2 ≤ (M y ∩ S).card)) := by
        intro z hz
        by_cases h : z = y
        · simp [h]
        refine mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,?_⟩)
        rw [Mz z h]
        exact (mem_filter.mp hz).2
      have yM : y ∉ (univ.filter fun y => 2 ≤ (M y ∩ S).card) := by
        intro h
        rw [insert_eq_of_mem h] at inc
        have := card_le_card inc
        omega
      have yN : y ∈ (univ.filter fun y => 2 ≤ (N y ∩ S).card) := by
        by_contra h
        have : (univ.filter fun y => 2 ≤ (N y ∩ S).card) ⊆ (univ.filter fun y => 2 ≤ (M y ∩ S).card) := by
          intro z hz
          rcases mem_insert.mp (inc hz) with rfl | h'
          · exact (h hz).elim
          · exact h'
        have := card_le_card this
        omega
      have c1 := card_le_card inc
      have c2 := card_insert_le y ((univ.filter fun y => 2 ≤ (M y ∩ S).card))
      have y2 := (mem_filter.mp yN).2
      have y1 : ¬ 2 ≤ (M y ∩ S).card := fun h => yM (mem_filter.mpr ⟨mem_univ _,h⟩)
      rw [My, erase_inter] at y1
      have xS : x ∈ N y ∩ S := by
        by_contra h
        rw [erase_eq_of_notMem h] at y1
        exact y1 y2
      rw [card_erase_of_mem xS] at y1
      exact ⟨S,(mem_inter.mp xS).2,by omega,by omega⟩
    have pos : ∀ y x, x ∈ N y → 2 ≤ (N y).card := by
      intro y x hx
      obtain ⟨S,_,_,h⟩ := crit y x hx
      rw [← h]
      exact card_le_card inter_subset_left
    have many : m + 1 + 1 ≤ (univ.filter fun y => 2 ≤ (N y).card).card + 1 := by
      have := hall univ
      simpa using this
    let C : Fin (m+1+1) → Fin (m+1+1) → Finset (Fin (m+1+1)) → Finset (Fin n) → Prop :=
      fun a b V L => (∃ (k : ℕ) (p : ℕ → Fin (m+1+1)) (e : ℕ → Fin n), ((∀ i ≤ k, ∀ j ≤ k, p i = p j → i = j) ∧ (∀ i < k, ∀ j < k, e i = e j → i = j) ∧
      ∀ i < k, p i ∈ N (e i) ∧ p (i+1) ∈ N (e i)) ∧
      p 0 = a ∧ p k = b ∧ (∀ u, u ∈ V ↔ ∃ i ≤ k, p i = u) ∧ ∀ u, u ∈ L ↔ ∃ i < k, e i = u)
    have no : ∀ a b L, ¬ C a b univ L := by
      rintro a b L ⟨k,p,e,⟨pi,ei,pe⟩,_,_,hV,_⟩
      exact no' ⟨k,p,e,pi,ei,pe,hV⟩
    have loc : ∀ v, ∃ e : ℕ → Fin n, (∀ i < m, ∀ j < m, e i = e j → i = j) ∧
        (∀ i < m, 2 ≤ (N (e i)).card) ∧
        ((∃ y z, y ≠ z ∧ v ∈ N y ∧ v ∈ N z ∧ (∀ j < m, e j ≠ y) ∧ (∀ j < m, e j ≠ z) ∧
          (N y).card + (N z).card ≤ m + 1 + 1) ∨
        ∃ y, 2 ≤ (N y).card ∧
          (univ.filter fun z => v ∈ N z).card + (N y).card + 1 ≤ m + 1 + 1 ∧
          ∀ z, z ≠ y → 2 ≤ (N z).card → (∀ j < m, e j ≠ z) →
            (univ.filter fun z => v ∈ N z).card + (N z).card ≤ m + 1 + 1) := by
      intro v
      obtain ⟨p,e,r,hV⟩ := runs v
      refine ⟨e,r.2.1,fun i hi => pos _ _ (r.2.2 i hi).1,?_⟩
      have lk : ∀ {a b c d : Fin (m+1+1)} {A B : Finset (Fin (m+1+1))} {D E : Finset (Fin n)}
          {y : Fin n}, C a b A D → C c d B E → Disjoint A B → Disjoint D E → y ∉ D → y ∉ E →
          b ∈ N y → c ∈ N y → C a d (A ∪ B) (insert y (D ∪ E)) :=
        fun h h' v w hd he hb hc => seq_link h h' v w hd he hb hc
      have := local_small (C := C) (seq_pt y0) lk (fun h => seq_rev h) no r (v := v)
        (fun i hi h => ?_) (fun x hx => ?_) size pos ?_
      · rwa [size] at this
      · exact (mem_erase.mp ((hV _).mpr ⟨i,hi,h⟩)).1 rfl
      · exact (hV x).mp (mem_erase.mpr ⟨hx,mem_univ _⟩)
      · by_contra h
        push Not at h
        have : (univ.filter fun y => 2 ≤ (N y).card) ⊆ (range m).image e := by
          intro y hy
          obtain ⟨j,hj,h⟩ := h y (mem_filter.mp hy).2
          exact mem_image.mpr ⟨j,mem_range.mpr hj,h⟩
        have := (card_le_card this).trans card_image_le
        rw [card_range] at this
        omega
    have pair := pair_small (by omega) (by omega) pos (fun v => by
      rw [size]
      obtain ⟨e,_,_,⟨y,z,yz,vy,vz,_,_,h⟩ | ⟨y,y2,h,_⟩⟩ := loc v
      · exact Or.inl ⟨y,z,yz,vy,vz,h⟩
      · exact Or.inr ⟨y,y2,h⟩)
    rw [size] at pair
    have four : 4 ≤ m + 1 + 1 := by
      obtain ⟨y,z,_,hy,hz,h⟩ := pair
      omega
    have del : ∀ v : Fin (m+1+1), (∃ (k : ℕ) (p : ℕ → Fin (m+1+1)) (e : ℕ → Fin n),
      (∀ i ≤ k, ∀ j ≤ k, p i = p j → i = j) ∧ (∀ i < k, ∀ j < k, e i = e j → i = j) ∧
      (∀ i < k, p i ∈ N (e i) ∧ p (i+1) ∈ N (e i)) ∧ ∀ x, x ∈ univ.erase v ↔ ∃ i ≤ k, p i = x) := by
      intro v
      obtain ⟨p,e,⟨pi,ei,pe⟩,hV⟩ := runs v
      exact ⟨m,p,e,pi,ei,pe,hV⟩
    by_cases tight : (univ.filter fun y => 2 ≤ (N y).card).card + 1 = m + 1 + 1
    · refine no' (h1 (m+1+1) n N four hall del crit pair tight fun v => ?_)
      obtain ⟨e,ei,e2,⟨y,z,yz,vy,vz,hy,hz,h⟩ | ⟨y,y2,h,_⟩⟩ := loc v
      · exfalso
        have sub : insert y (insert z ((range m).image e)) ⊆
            univ.filter fun y => 2 ≤ (N y).card := by
          intro w hw
          refine mem_filter.mpr ⟨mem_univ _,?_⟩
          rcases mem_insert.mp hw with rfl | hw
          · exact pos _ v vy
          rcases mem_insert.mp hw with rfl | hw
          · exact pos _ v vz
          obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
          exact e2 i (mem_range.mp hi)
        have cz : z ∉ (range m).image e := by
          intro hw
          obtain ⟨i,hi,h⟩ := mem_image.mp hw
          exact hz i (mem_range.mp hi) h
        have cy : y ∉ insert z ((range m).image e) := by
          intro hw
          rcases mem_insert.mp hw with h | hw
          · exact yz h
          obtain ⟨i,hi,h⟩ := mem_image.mp hw
          exact hy i (mem_range.mp hi) h
        have := card_le_card sub
        rw [card_insert_of_notMem cy, card_insert_of_notMem cz, card_image_of_injOn, card_range]
          at this
        · omega
        intro i hi j hj h
        exact ei i (mem_range.mp hi) j (mem_range.mp hj) h
      · exact ⟨y,y2,h⟩
    · refine no' (h2 (m+1+1) n N four hall del crit pair (by omega) fun v => ?_)
      obtain ⟨e,ei,e2,⟨y,z,yz,vy,vz,hy,hz,h⟩ | ⟨y,y2,h,more⟩⟩ := loc v
      · exact Or.inl ⟨y,z,yz,vy,vz,h⟩
      right
      obtain ⟨z,hz,out⟩ := exists_mem_notMem_of_card_lt_card
        (s := insert y ((range m).image e)) (t := univ.filter fun y => 2 ≤ (N y).card) (by
          have a1 := card_insert_le y ((range m).image e)
          have a2 := card_image_le (s := range m) (f := e)
          rw [card_range] at a2
          omega)
      have z2 := (mem_filter.mp hz).2
      have zy : z ≠ y := fun h => out (by simp [h])
      refine ⟨y,z,zy.symm,y2,z2,h,more z zy z2 fun j hj h => out ?_⟩
      exact mem_insert_of_mem (mem_image.mpr ⟨j,mem_range.mpr hj,h⟩)

theorem main : H1 → H2 → OMA.R_arxiv_2310_05248_R1.H1 := by
  classical
  intro h1 h2 m n G hm _ D _ _
  let N : Fin n → Finset (Fin m) := fun y => univ.filter fun x => G.Adj (Sum.inl x) (Sum.inr y)
  have hn : ∀ y x, x ∈ N y ↔ G.Adj (Sum.inl x) (Sum.inr y) := by simp [N]
  have hall : ∀ S : Finset (Fin m), S.card ≤ (univ.filter fun y => 2 ≤ (N y ∩ S).card).card + 1 := by
    intro S
    let good := fun y : Fin n => ∃ a ∈ S, ∃ b ∈ S,
      a ≠ b ∧ G.Adj (Sum.inl a) (Sum.inr y) ∧ G.Adj (Sum.inl b) (Sum.inr y)
    have le : S.card - Nat.card {y : Fin n // good y} ≤ OMA.S_arxiv_2310_05248.deficiency G :=
      Finset.le_sup (f := fun R : Finset (Fin m) =>
        R.card - Nat.card {y : Fin n // ∃ a ∈ R, ∃ b ∈ R,
          a ≠ b ∧ G.Adj (Sum.inl a) (Sum.inr y) ∧ G.Adj (Sum.inl b) (Sum.inr y)})
        (Finset.mem_univ S)
    have eq : univ.filter good = univ.filter fun y => 2 ≤ (N y ∩ S).card := by
      ext y
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨a,ha,b,hb,ne,ea,eb⟩
        exact one_lt_card.mpr ⟨a,mem_inter.mpr ⟨(hn y a).mpr ea,ha⟩,
          b,mem_inter.mpr ⟨(hn y b).mpr eb,hb⟩,ne⟩
      · intro hy
        obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp hy
        obtain ⟨ea,ua⟩ := mem_inter.mp ha
        obtain ⟨eb,ub⟩ := mem_inter.mp hb
        exact ⟨a,ua,b,ub,ne,(hn y a).mp ea,(hn y b).mp eb⟩
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype,eq,D] at le
    omega
  obtain ⟨y0,_⟩ : (univ.filter fun y => 2 ≤ (N y ∩ univ).card).Nonempty := by
    have := hall univ
    rw [card_univ, Fintype.card_fin] at this
    exact card_pos.mp (by omega)
  obtain ⟨m,rfl⟩ : ∃ l, m = l + 1 := ⟨m-1,by omega⟩
  obtain ⟨k,p,e,pi,ei,pe,hV⟩ := key h1 h2 n y0 m N hall
  obtain ⟨q,hq,_⟩ := seg (N := N)
    (C := fun a b V L => ∃ q : G.Path (Sum.inl a) (Sum.inl b),
      (∀ x, Sum.inl x ∈ q.val.support ↔ x ∈ V) ∧ ∀ y, Sum.inr y ∈ q.val.support ↔ y ∈ L)
    (fun a => ⟨⟨.nil,by simp⟩,by simp,by simp⟩)
    (fun h h' v w hd he hb hc => path_link hn h h' v w hd he hb hc) ⟨pi,ei,pe⟩ 0 k (by omega) le_rfl
  refine ⟨1,fun _ => Sum.inl (p 0),fun _ => Sum.inl (p k),fun _ => q,by omega,?_,?_⟩
  · intro i j ne
    exact (ne (Subsingleton.elim i j)).elim
  · intro x
    obtain ⟨i,hi,rfl⟩ := (hV x).mp (mem_univ x)
    exact ⟨0,(hq _).mpr (mem_image_of_mem _ (mem_Icc.mpr ⟨by omega,hi⟩))⟩

end OMA.R_arxiv_2310_05248_R1_H1_R2
