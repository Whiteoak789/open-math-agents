import OMAReductions.R_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R4

-- Step opg-directed-cycle-of-length-twice-the-minimum-outdegree.R4.H1: hypothesis H1 of reduction opg-directed-cycle-of-length-twice-the-minimum-outdegree.R4
-- Credit: @Whiteoak789

/-! Thomassé's conjecture for minimum outdegree `k ≤ 2`.

Take a longest directed path. For `k = 1` it has at least two arcs: the last vertex has an
out-neighbour, which is neither itself nor its predecessor, nor (by maximality) off the path.
For `k = 2`, a longest path with at most three arcs is impossible or closes into a directed
4-cycle `p0 p1 p2 p3`; if some cycle vertex had an out-neighbour off the cycle, walking the
cycle from its successor and leaving through that arc gives a path with four arcs. Otherwise each
cycle vertex sends both of its arcs inside the cycle, but not to itself nor to its predecessor,
so `p0 → p2` and `p2 → p0`, contradicting orientation. -/

open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree

section SmallDegree

variable {V : Type} (G : Digraph V)

private theorem path_one (a b : V) (hab : a ≠ b) (e0 : G.Adj a b) :
    HasDirectedPathOfLength G 1 := by
  refine ⟨![a, b], ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  · intro i
    fin_cases i; simpa

private theorem path_two (a b c : V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (e0 : G.Adj a b) (e1 : G.Adj b c) : HasDirectedPathOfLength G 2 := by
  refine ⟨![a, b, c], ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  · intro i
    fin_cases i <;> simpa

private theorem path_three (a b c d : V) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (e0 : G.Adj a b) (e1 : G.Adj b c) (e2 : G.Adj c d) : HasDirectedPathOfLength G 3 := by
  refine ⟨![a, b, c, d], ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  · intro i
    fin_cases i <;> simpa

private theorem path_four (a b c d e : V) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hae : a ≠ e) (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e)
    (hde : d ≠ e)
    (e0 : G.Adj a b) (e1 : G.Adj b c) (e2 : G.Adj c d) (e3 : G.Adj d e) :
    HasDirectedPathOfLength G 4 := by
  refine ⟨![a, b, c, d, e], ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  · intro i
    fin_cases i <;> simpa

private theorem path_prefix {L m : ℕ} (hm : m ≤ L) (h : HasDirectedPathOfLength G L) :
    HasDirectedPathOfLength G m := by
  obtain ⟨p, hp, arcs⟩ := h
  refine ⟨fun i => p (Fin.castLE (Nat.succ_le_succ hm) i), hp.comp (Fin.castLE_injective _), ?_⟩
  intro i
  have := arcs ⟨i, by omega⟩
  convert this using 2 <;> exact Fin.ext (by simp)

private theorem path_bound [Fintype V] {L : ℕ} (h : HasDirectedPathOfLength G L) :
    L + 1 ≤ Fintype.card V := by
  obtain ⟨p, hp, -⟩ := h
  simpa using Fintype.card_le_of_injective p hp

private theorem small_degree [Fintype V] [Nonempty V] [DecidableRel G.Adj] (k : ℕ)
    (oriented : IsOriented G) (degree : ∀ v, k ≤ outdegree G v) (hk : k ≤ 2) :
    HasDirectedPathOfLength G (2 * k) := by
  classical
  have loop : ∀ v, ¬ G.Adj v v := fun v h => oriented v v h h
  rcases Nat.eq_zero_or_pos k with rfl | kpos
  · exact path_prefix G (Nat.zero_le 0) (by
      obtain ⟨v⟩ := ‹Nonempty V›
      exact ⟨fun _ => v, fun i j _ => Fin.ext (by omega), fun i => Fin.elim0 i⟩)
  have out1 : ∀ v, ∃ x, G.Adj v x := by
    intro v
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (lt_of_lt_of_le kpos (degree v))
    exact ⟨x, by simpa using hx⟩
  let P : ℕ → Prop := fun ℓ => HasDirectedPathOfLength G ℓ
  have P0 : P 0 := by
    obtain ⟨v⟩ := ‹Nonempty V›
    exact ⟨fun _ => v, fun i j _ => Fin.ext (by omega), fun i => Fin.elim0 i⟩
  let L := Nat.findGreatest P (Fintype.card V)
  have PL : P L := Nat.findGreatest_spec (P := P) (Nat.zero_le _) P0
  have hmax : ∀ ℓ, P ℓ → ℓ ≤ L := fun ℓ hℓ =>
    Nat.le_findGreatest (by have := path_bound G hℓ; omega) hℓ
  by_cases big : 2 * k ≤ L
  · exact path_prefix G big PL
  obtain ⟨p, hp, arcs⟩ := PL
  have hL : L < 4 := by omega
  have ne : ∀ {n : ℕ} {q : Fin (n + 1) → V}, Function.Injective q →
      ∀ i j : Fin (n + 1), i ≠ j → q i ≠ q j := fun hq i j hij h => hij (hq h)
  generalize hLdef : L = L' at p hp arcs big hL hmax
  interval_cases L'
  · -- a single vertex
    obtain ⟨x, hx⟩ := out1 (p 0)
    have := hmax 1 (path_one G (p 0) x (fun h => loop _ (h ▸ hx)) hx)
    omega
  · -- one arc
    obtain ⟨x, hx⟩ := out1 (p 1)
    have a01 : G.Adj (p 0) (p 1) := arcs 0
    have h01 := ne hp 0 1 (by decide)
    by_cases x0 : x = p 0
    · subst x0; exact (oriented _ _ a01 hx).elim
    have x1 : p 1 ≠ x := fun h => loop _ (h ▸ hx)
    have := hmax 2 (path_two G (p 0) (p 1) x h01 (Ne.symm x0) x1 a01 hx)
    omega
  · -- two arcs, so k = 2
    have k2 : k = 2 := by omega
    have two := degree (p 2)
    rw [k2] at two
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp two
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    have a01 : G.Adj (p 0) (p 1) := arcs 0
    have a12 : G.Adj (p 1) (p 2) := arcs 1
    have h01 := ne hp 0 1 (by decide)
    have h02 := ne hp 0 2 (by decide)
    have h12 := ne hp 1 2 (by decide)
    have isA : ∀ z, G.Adj (p 2) z → z = p 0 := by
      intro z hz
      by_contra z0
      have z1 : p 1 ≠ z := fun h => oriented _ _ a12 (h ▸ hz)
      have z2 : p 2 ≠ z := fun h => loop _ (h ▸ hz)
      have := hmax 3 (path_three G (p 0) (p 1) (p 2) z h01 h02 (Ne.symm z0) h12 z1 z2
        a01 a12 hz)
      omega
    exact (hxy ((isA x hx).trans (isA y hy).symm)).elim
  · -- three arcs, so k = 2
    have k2 : k = 2 := by omega
    subst k2
    have a01 : G.Adj (p 0) (p 1) := arcs 0
    have a12 : G.Adj (p 1) (p 2) := arcs 1
    have a23 : G.Adj (p 2) (p 3) := arcs 2
    have h01 := ne hp 0 1 (by decide)
    have h02 := ne hp 0 2 (by decide)
    have h03 := ne hp 0 3 (by decide)
    have h12 := ne hp 1 2 (by decide)
    have h13 := ne hp 1 3 (by decide)
    have h23 := ne hp 2 3 (by decide)
    -- two distinct out-neighbours of every vertex
    have two : ∀ v, ∃ x y, x ≠ y ∧ G.Adj v x ∧ G.Adj v y := by
      intro v
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by norm_num) (degree v))
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      exact ⟨x, y, hxy, hx, hy⟩
    -- a vertex with an out-neighbour off the four vertices finishes the proof
    by_contra goal
    have inside : ∀ {a b c d z : V}, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d z →
        z = a ∨ z = b ∨ z = c ∨ z = d := by
      intro a b c d z hab hac had hbc hbd hcd e0 e1 e2 e3
      by_contra hz
      simp only [not_or] at hz
      exact goal (path_four G a b c d z hab hac had (Ne.symm hz.1) hbc hbd (Ne.symm hz.2.1)
        hcd (Ne.symm hz.2.2.1) (Ne.symm hz.2.2.2) e0 e1 e2 e3)
    -- the last vertex points back to p 0
    have a30 : G.Adj (p 3) (p 0) := by
      obtain ⟨x, y, hxy, hx, hy⟩ := two (p 3)
      have rx := inside h01 h02 h03 h12 h13 h23 a01 a12 a23 hx
      have ry := inside h01 h02 h03 h12 h13 h23 a01 a12 a23 hy
      have nx2 : x ≠ p 2 := fun h => oriented _ _ a23 (h ▸ hx)
      have ny2 : y ≠ p 2 := fun h => oriented _ _ a23 (h ▸ hy)
      have nx3 : x ≠ p 3 := fun h => loop _ (h ▸ hx)
      have ny3 : y ≠ p 3 := fun h => loop _ (h ▸ hy)
      rcases rx with rx | rx | rx | rx
      · exact rx ▸ hx
      · rcases ry with ry | ry | ry | ry
        · exact ry ▸ hy
        · exact absurd (rx.trans ry.symm) hxy
        · exact absurd ry ny2
        · exact absurd ry ny3
      · exact absurd rx nx2
      · exact absurd rx nx3
    -- the cycle p1 p2 p3 p0: p 0 points to p 2
    have a02 : G.Adj (p 0) (p 2) := by
      obtain ⟨x, y, hxy, hx, hy⟩ := two (p 0)
      have rx := inside h12 h13 (Ne.symm h01) h23 (Ne.symm h02) (Ne.symm h03) a12 a23 a30 hx
      have ry := inside h12 h13 (Ne.symm h01) h23 (Ne.symm h02) (Ne.symm h03) a12 a23 a30 hy
      have nx3 : x ≠ p 3 := fun h => oriented _ _ a30 (h ▸ hx)
      have ny3 : y ≠ p 3 := fun h => oriented _ _ a30 (h ▸ hy)
      have nx0 : x ≠ p 0 := fun h => loop _ (h ▸ hx)
      have ny0 : y ≠ p 0 := fun h => loop _ (h ▸ hy)
      rcases rx with rx | rx | rx | rx
      · rcases ry with ry | ry | ry | ry
        · exact absurd (rx.trans ry.symm) hxy
        · exact ry ▸ hy
        · exact absurd ry ny3
        · exact absurd ry ny0
      · exact rx ▸ hx
      · exact absurd rx nx3
      · exact absurd rx nx0
    -- the cycle p3 p0 p1 p2: p 2 points to p 0
    have a20 : G.Adj (p 2) (p 0) := by
      obtain ⟨x, y, hxy, hx, hy⟩ := two (p 2)
      have rx := inside (Ne.symm h03) (Ne.symm h13) (Ne.symm h23) h01 h02 h12 a30 a01 a12 hx
      have ry := inside (Ne.symm h03) (Ne.symm h13) (Ne.symm h23) h01 h02 h12 a30 a01 a12 hy
      have nx1 : x ≠ p 1 := fun h => oriented _ _ a12 (h ▸ hx)
      have ny1 : y ≠ p 1 := fun h => oriented _ _ a12 (h ▸ hy)
      have nx2 : x ≠ p 2 := fun h => loop _ (h ▸ hx)
      have ny2 : y ≠ p 2 := fun h => loop _ (h ▸ hy)
      rcases rx with rx | rx | rx | rx
      · rcases ry with ry | ry | ry | ry
        · exact absurd (rx.trans ry.symm) hxy
        · exact ry ▸ hy
        · exact absurd ry ny1
        · exact absurd ry ny2
      · exact rx ▸ hx
      · exact absurd rx nx1
      · exact absurd rx nx2
    exact oriented _ _ a02 a20

end SmallDegree

theorem OMA.solution : OMA.R_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R4.H1 := by
  intro V _ _ G _ k oriented degree hk
  exact small_degree G k oriented degree hk
