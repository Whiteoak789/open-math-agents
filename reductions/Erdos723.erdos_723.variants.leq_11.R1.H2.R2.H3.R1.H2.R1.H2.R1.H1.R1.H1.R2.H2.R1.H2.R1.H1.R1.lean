import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1

/-! The four light rows through the exterior double block on heavy lines {4, 7}
partition the eight disjoint interior edges into four two-edge matchings.
Exactly four such partitions exist.

-- Source: reductions/Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H3.R1.H2.R1.H2.R1.H1.R1.H1.R2.H2.R1.H2.R1.lean
Adapted from `find_double37` and `classify_part37` of the parent reduction
for hypothesis `H1` (`part1` at exterior double `{3, 7}`).

Symmetry note across `H1.R1..H4.R1`: the involution `τ = (1 2)(3 4)(5 6)`
preserves `chart` and `{0, 1, 2}`, swaps `leftMatching ↔ rightMatching`,
and swaps `{3, 7} ↔ {4, 7}`, reducing the 16 `(part_k, q47_j)` leaves to
10 orbits (4 fixed + 6 mirror pairs):
- H1 (q47_1): mirror of H2.R1.H4 via τ = (1 2)(3 4)(5 6) swapping {3,7} ↔ {4,7} and l ↔ r
- H2 (q47_2): mirror of H3.R1.H4 via τ = (1 2)(3 4)(5 6)
- H3 (q47_3): mirror of H4.R1.H4 via τ = (1 2)(3 4)(5 6)
- H4 (q47_4): fixed under τ = (1 2)(3 4)(5 6)
-/
namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H1_R1

open Finset

private abbrev Line := Fin 8 ⊕ Fin 72
private abbrev Block := Finset Line
private abbrev Support := Finset (Fin 8)
private abbrev Graph := Finset Support

private def heavyAt (x : Block) : Support := univ.filter fun i => Sum.inl i ∈ x
private def lightAt (x : Block) : Finset (Fin 72) := univ.filter fun i => Sum.inr i ∈ x
private def shadow (s : Finset Block) (r : Fin 72) : Graph :=
  (s.filter fun x => Sum.inr r ∈ x).image heavyAt

private theorem mem_heavyAt {i : Fin 8} {x : Block} :
    i ∈ heavyAt x ↔ Sum.inl i ∈ x := by simp [heavyAt]

private theorem mem_lightAt {i : Fin 72} {x : Block} :
    i ∈ lightAt x ↔ Sum.inr i ∈ x := by simp [lightAt]

private def Cover (v s c : Finset Block) : Prop :=
  v.card = 61 ∧ s ⊆ v ∧ s.card = 16 ∧ c.card = 50 ∧
  (∀ x ∈ s, (heavyAt x).card = 2 ∧ (lightAt x).card = 9) ∧
  (∀ x ∈ v, x ∉ s → 0 < (heavyAt x).card ∧ (heavyAt x).card ≤ 3 ∧
    2 * (heavyAt x).card + (lightAt x).card = 8) ∧
  (v.filter fun x => (heavyAt x).card = 3).card = 1 ∧
  (∀ i : Fin 8, (s.filter fun x => Sum.inl i ∈ x).card = 4) ∧
  (∀ i : Fin 72, (s.filter fun x => Sum.inr i ∈ x).card = 2) ∧
  (∀ k ∈ c, (heavyAt k).card = 0 ∧ (lightAt k).card = 8) ∧
  (∀ r : Line, (v.filter fun x => r ∈ x).card + (c.filter fun k => r ∈ k).card = 11) ∧
  (∀ r t : Line, r ≠ t → (v.filter fun x => r ∈ x ∧ t ∈ x).card +
    (c.filter fun k => r ∈ k ∧ t ∈ k).card = 1)

private def chart : Graph :=
  {{0,3}, {0,4}, {0,5}, {0,6}, {1,3}, {1,4}, {1,5}, {1,7},
    {2,3}, {2,4}, {2,6}, {2,7}, {3,5}, {4,6}, {5,7}, {6,7}}
private def leftMatching : Graph := {{3,5}, {6,7}}
private def rightMatching : Graph := {{4,6}, {5,7}}
private def relabel (e : Equiv.Perm (Fin 8)) (s : Support) : Support := s.map e.toEmbedding

private def part1 : Finset Graph :=
  {{{0,4}, {1,5}}, {{0,5}, {4,6}}, {{0,6}, {2,4}}, {{1,4}, {2,6}}}

private def avail47 : Graph :=
  {{0,3}, {0,5}, {0,6}, {1,3}, {1,5}, {2,3}, {2,6}, {3,5}}

private def pairs47 : Finset Graph :=
  {{{0,3}, {1,5}}, {{0,3}, {2,6}}, {{0,5}, {1,3}}, {{0,5}, {2,3}}, {{0,5}, {2,6}},
   {{0,6}, {1,3}}, {{0,6}, {1,5}}, {{0,6}, {2,3}}, {{0,6}, {3,5}}, {{1,3}, {2,6}},
   {{1,5}, {2,3}}, {{1,5}, {2,6}}, {{2,6}, {3,5}}}

private def q47_1 : Finset Graph :=
  {{{0,3}, {1,5}}, {{0,5}, {1,3}}, {{0,6}, {2,3}}, {{2,6}, {3,5}}}
private def q47_2 : Finset Graph :=
  {{{0,3}, {1,5}}, {{0,5}, {2,3}}, {{0,6}, {1,3}}, {{2,6}, {3,5}}}
private def q47_3 : Finset Graph :=
  {{{0,3}, {1,5}}, {{0,5}, {2,3}}, {{0,6}, {3,5}}, {{1,3}, {2,6}}}
private def q47_4 : Finset Graph :=
  {{{0,3}, {2,6}}, {{0,5}, {1,3}}, {{0,6}, {3,5}}, {{1,5}, {2,3}}}

private theorem chart_disj_47 :
    ∀ a ∈ chart, (∀ i : Fin 8, i ∈ a → i ∉ ({4, 7} : Support)) → a ∈ avail47 := by
  intro a ha hd
  simp only [chart, mem_insert, mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | decide | (exfalso; exact (hd 4 (by decide) (by decide))) | (exfalso; exact (hd 7 (by decide) (by decide)))

private theorem pair_in_pairs47 :
    ∀ a ∈ avail47, ∀ b ∈ avail47, (∀ i : Fin 8, i ∈ a → i ∉ b) → ({a, b} : Graph) ∈ pairs47 := by
  intro a ha b hb hd
  simp only [avail47, mem_insert, mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | decide
    | (exfalso; exact hd 0 (by decide) (by decide))
    | (exfalso; exact hd 1 (by decide) (by decide))
    | (exfalso; exact hd 2 (by decide) (by decide))
    | (exfalso; exact hd 3 (by decide) (by decide))
    | (exfalso; exact hd 5 (by decide) (by decide))
    | (exfalso; exact hd 6 (by decide) (by decide))

private theorem pairs47_spec :
    ∀ m ∈ pairs47, m.card = 2 ∧ m ⊆ avail47 := by
  intro m hm
  simp only [pairs47, mem_insert, mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

private theorem pairs47_03 :
    ∀ m ∈ pairs47, ({0, 3} : Support) ∈ m →
      m = {{0, 3}, {1, 5}} ∨ m = {{0, 3}, {2, 6}} := by
  intro m hm h
  simp only [pairs47, mem_insert, mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    revert h <;> decide

private theorem pairs47_05 :
    ∀ m ∈ pairs47, ({0, 5} : Support) ∈ m →
      m = {{0, 5}, {1, 3}} ∨ m = {{0, 5}, {2, 3}} ∨ m = {{0, 5}, {2, 6}} := by
  intro m hm h
  simp only [pairs47, mem_insert, mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    revert h <;> decide

private theorem pairs47_06 :
    ∀ m ∈ pairs47, ({0, 6} : Support) ∈ m →
      m = {{0, 6}, {1, 3}} ∨ m = {{0, 6}, {1, 5}} ∨
      m = {{0, 6}, {2, 3}} ∨ m = {{0, 6}, {3, 5}} := by
  intro m hm h
  simp only [pairs47, mem_insert, mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    revert h <;> decide

private theorem pairs47_13 :
    ∀ m ∈ pairs47, ({1, 3} : Support) ∈ m →
      m = {{0, 5}, {1, 3}} ∨ m = {{0, 6}, {1, 3}} ∨ m = {{1, 3}, {2, 6}} := by
  intro m hm h
  simp only [pairs47, mem_insert, mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    revert h <;> decide

private theorem pairs47_15 :
    ∀ m ∈ pairs47, ({1, 5} : Support) ∈ m →
      m = {{0, 3}, {1, 5}} ∨ m = {{0, 6}, {1, 5}} ∨
      m = {{1, 5}, {2, 3}} ∨ m = {{1, 5}, {2, 6}} := by
  intro m hm h
  simp only [pairs47, mem_insert, mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    revert h <;> decide

private theorem pairs47_23 :
    ∀ m ∈ pairs47, ({2, 3} : Support) ∈ m →
      m = {{0, 5}, {2, 3}} ∨ m = {{0, 6}, {2, 3}} ∨ m = {{1, 5}, {2, 3}} := by
  intro m hm h
  simp only [pairs47, mem_insert, mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    revert h <;> decide

private theorem pairs47_35 :
    ∀ m ∈ pairs47, ({3, 5} : Support) ∈ m →
      m = {{0, 6}, {3, 5}} ∨ m = {{2, 6}, {3, 5}} := by
  intro m hm h
  simp only [pairs47, mem_insert, mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    revert h <;> decide

private theorem classify_part47 {P : Finset Graph} (hsub : P ⊆ pairs47) (hcard : P.card = 4)
    (hdisj : ∀ m₁ ∈ P, ∀ m₂ ∈ P, m₁ ≠ m₂ → Disjoint m₁ m₂) :
    P ∈ ({q47_1, q47_2, q47_3, q47_4} : Finset (Finset Graph)) := by
  have hmem_card (m : Graph) (hm : m ∈ P) : m.card = 2 := (pairs47_spec m (hsub hm)).1
  have hmem_sub (m : Graph) (hm : m ∈ P) : m ⊆ avail47 := (pairs47_spec m (hsub hm)).2
  have hbi_sub : P.biUnion (fun m => m) ⊆ avail47 := by
    intro e he
    obtain ⟨m, hm, hem⟩ := mem_biUnion.mp he
    exact hmem_sub m hm hem
  have hbi_card : (P.biUnion (fun m => m)).card = 8 := by
    rw [card_biUnion (fun m₁ hm₁ m₂ hm₂ hne => hdisj m₁ hm₁ m₂ hm₂ hne)]
    calc ∑ m ∈ P, m.card = ∑ _m ∈ P, 2 := sum_congr rfl fun m hm => hmem_card m hm
      _ = P.card * 2 := by simp
      _ = 8 := by omega
  have hbi_eq : P.biUnion (fun m => m) = avail47 :=
    eq_of_subset_of_card_le hbi_sub (by rw [hbi_card]; decide)
  have cover_edge (e : Support) (he : e ∈ avail47) : ∃ m ∈ P, e ∈ m := by
    have : e ∈ P.biUnion (fun m => m) := hbi_eq ▸ he
    exact mem_biUnion.mp this
  have no_share {m₁ m₂ : Graph} (hm₁ : m₁ ∈ P) (hm₂ : m₂ ∈ P) (hne : m₁ ≠ m₂)
      {e : Support} (he₁ : e ∈ m₁) (he₂ : e ∈ m₂) : False :=
    disjoint_left.mp (hdisj m₁ hm₁ m₂ hm₂ hne) he₁ he₂
  have eq_of_four {a b c d : Graph} (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (hd : d ∈ P)
      (h4 : ({a, b, c, d} : Finset Graph).card = 4) : P = {a, b, c, d} := by
    have hsub4 : ({a, b, c, d} : Finset Graph) ⊆ P := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    exact (eq_of_subset_of_card_le hsub4 (by omega)).symm
  obtain ⟨m03, hm03P, h03⟩ := cover_edge {0, 3} (by decide)
  obtain ⟨m35, hm35P, h35⟩ := cover_edge {3, 5} (by decide)
  obtain ⟨m05, hm05P, h05⟩ := cover_edge {0, 5} (by decide)
  obtain ⟨m06, hm06P, h06⟩ := cover_edge {0, 6} (by decide)
  obtain ⟨m13, hm13P, h13⟩ := cover_edge {1, 3} (by decide)
  obtain ⟨m15, hm15P, h15⟩ := cover_edge {1, 5} (by decide)
  obtain ⟨m23, hm23P, h23⟩ := cover_edge {2, 3} (by decide)
  have hm03 := pairs47_03 m03 (hsub hm03P) h03
  have hm35 := pairs47_35 m35 (hsub hm35P) h35
  have hm05 := pairs47_05 m05 (hsub hm05P) h05
  have hm06 := pairs47_06 m06 (hsub hm06P) h06
  have hm13 := pairs47_13 m13 (hsub hm13P) h13
  have hm15 := pairs47_15 m15 (hsub hm15P) h15
  have hm23 := pairs47_23 m23 (hsub hm23P) h23
  rcases hm03 with rfl | rfl <;> rcases hm35 with rfl | rfl
  · -- m03 = {{0,3},{1,5}}, m35 = {{0,6},{3,5}} -> q47_3
    rcases hm13 with rfl | rfl | rfl
    · rcases hm23 with rfl | rfl | rfl
      · exact (no_share hm13P hm23P (by decide) (by decide : ({0, 5} : Support) ∈ _) (by decide)).elim
      · exact (no_share hm35P hm23P (by decide) (by decide : ({0, 6} : Support) ∈ _) (by decide)).elim
      · exact (no_share hm03P hm23P (by decide) (by decide : ({1, 5} : Support) ∈ _) (by decide)).elim
    · exact (no_share hm35P hm13P (by decide) (by decide : ({0, 6} : Support) ∈ _) (by decide)).elim
    · rcases hm05 with rfl | rfl | rfl
      · exact (no_share hm13P hm05P (by decide) (by decide : ({1, 3} : Support) ∈ _) (by decide)).elim
      · have hP := eq_of_four hm03P hm05P hm35P hm13P (by decide)
        rw [hP]; decide
      · exact (no_share hm13P hm05P (by decide) (by decide : ({2, 6} : Support) ∈ _) (by decide)).elim
  · -- m03 = {{0,3},{1,5}}, m35 = {{2,6},{3,5}} -> q47_1 or q47_2
    rcases hm05 with rfl | rfl | rfl
    · rcases hm06 with rfl | rfl | rfl | rfl
      · exact (no_share hm05P hm06P (by decide) (by decide : ({1, 3} : Support) ∈ _) (by decide)).elim
      · exact (no_share hm03P hm06P (by decide) (by decide : ({1, 5} : Support) ∈ _) (by decide)).elim
      · have hP := eq_of_four hm03P hm05P hm06P hm35P (by decide)
        rw [hP]; decide
      · exact (no_share hm35P hm06P (by decide) (by decide : ({3, 5} : Support) ∈ _) (by decide)).elim
    · rcases hm06 with rfl | rfl | rfl | rfl
      · have hP := eq_of_four hm03P hm05P hm06P hm35P (by decide)
        rw [hP]; decide
      · exact (no_share hm03P hm06P (by decide) (by decide : ({1, 5} : Support) ∈ _) (by decide)).elim
      · exact (no_share hm05P hm06P (by decide) (by decide : ({2, 3} : Support) ∈ _) (by decide)).elim
      · exact (no_share hm35P hm06P (by decide) (by decide : ({3, 5} : Support) ∈ _) (by decide)).elim
    · exact (no_share hm35P hm05P (by decide) (by decide : ({2, 6} : Support) ∈ _) (by decide)).elim
  · -- m03 = {{0,3},{2,6}}, m35 = {{0,6},{3,5}} -> q47_4
    rcases hm05 with rfl | rfl | rfl
    · rcases hm15 with rfl | rfl | rfl | rfl
      · exact (no_share hm03P hm15P (by decide) (by decide : ({0, 3} : Support) ∈ _) (by decide)).elim
      · exact (no_share hm35P hm15P (by decide) (by decide : ({0, 6} : Support) ∈ _) (by decide)).elim
      · have hP := eq_of_four hm03P hm05P hm35P hm15P (by decide)
        rw [hP]; decide
      · exact (no_share hm03P hm15P (by decide) (by decide : ({2, 6} : Support) ∈ _) (by decide)).elim
    · rcases hm13 with rfl | rfl | rfl
      · exact (no_share hm05P hm13P (by decide) (by decide : ({0, 5} : Support) ∈ _) (by decide)).elim
      · exact (no_share hm35P hm13P (by decide) (by decide : ({0, 6} : Support) ∈ _) (by decide)).elim
      · exact (no_share hm03P hm13P (by decide) (by decide : ({2, 6} : Support) ∈ _) (by decide)).elim
    · exact (no_share hm03P hm05P (by decide) (by decide : ({2, 6} : Support) ∈ _) (by decide)).elim
  · -- m03 = {{0,3},{2,6}}, m35 = {{2,6},{3,5}} -> impossible
    exact (no_share hm03P hm35P (by decide) (by decide : ({2, 6} : Support) ∈ _) (by decide)).elim

private theorem relabel_symm_apply (e : Equiv.Perm (Fin 8)) (s : Support) :
    relabel e.symm (relabel e s) = s := by
  ext i
  simp [relabel]

private theorem relabel_inj (e : Equiv.Perm (Fin 8)) : Function.Injective (relabel e) := by
  intro a b h
  have := congrArg (relabel e.symm) h
  simpa only [relabel_symm_apply] using this

private theorem disjoint_relabel (e : Equiv.Perm (Fin 8)) {a b : Support} :
    Disjoint (relabel e a) (relabel e b) ↔ Disjoint a b := by
  simp [relabel]

private theorem unique_in_v {v c : Finset Block}
    (pairs : ∀ r t : Line, r ≠ t → (v.filter fun x => r ∈ x ∧ t ∈ x).card +
      (c.filter fun k => r ∈ k ∧ t ∈ k).card = 1)
    {r t : Line} (ne : r ≠ t) {x y : Block}
    (xv : x ∈ v) (yv : y ∈ v) (rx : r ∈ x) (tx : t ∈ x) (ry : r ∈ y) (ty : t ∈ y) :
    x = y := by
  have count := pairs r t ne
  have atMost : (v.filter fun z => r ∈ z ∧ t ∈ z).card ≤ 1 := by omega
  exact card_le_one.mp atMost x (mem_filter.mpr ⟨xv, rx, tx⟩) y (mem_filter.mpr ⟨yv, ry, ty⟩)

private def HasDouble37 (v s : Finset Block) (e : Equiv.Perm (Fin 8)) (part : Finset Graph) : Prop :=
  ∃ b ∈ v, heavyAt b = relabel e {3, 7} ∧
    (lightAt b).image (fun z => (shadow s z).image (relabel e.symm)) = part

private def HasDouble47 (v s : Finset Block) (e : Equiv.Perm (Fin 8)) (part : Finset Graph) : Prop :=
  ∃ d ∈ v, heavyAt d = relabel e {4, 7} ∧
    (lightAt d).image (fun z => (shadow s z).image (relabel e.symm)) = part

private def Refined47 (part : Finset Graph) : Prop :=
  ¬ ∃ (v s c : Finset Block), Cover v s c ∧
    ∃ (q : Block) (_ : q ∈ v) (l r : Fin 72), l ≠ r ∧ Sum.inr l ∈ q ∧ Sum.inr r ∈ q ∧
      ∃ e : Equiv.Perm (Fin 8),
        s.image heavyAt = chart.image (relabel e) ∧
        heavyAt q = relabel e {0, 1, 2} ∧
        shadow s l = leftMatching.image (relabel e) ∧
        shadow s r = rightMatching.image (relabel e) ∧
        HasDouble37 v s e part1 ∧
        HasDouble47 v s e part

set_option maxHeartbeats 600000 in
private theorem find_double47 {v s c : Finset Block} (cover : Cover v s c)
    {q : Block} (qv : q ∈ v) {e : Equiv.Perm (Fin 8)}
    (hchart : s.image heavyAt = chart.image (relabel e))
    (hq : heavyAt q = relabel e {0, 1, 2}) :
    ∃ d ∈ v, heavyAt d = relabel e {4, 7} ∧
      (lightAt d).image (fun z => (shadow s z).image (relabel e.symm)) ∈
        ({q47_1, q47_2, q47_3, q47_4} : Finset (Finset Graph)) := by
  classical
  rcases cover with ⟨_, sub, _, _, inside, outside, triples, _, light, noHeavy, _, pairs⟩
  have linear := @unique_in_v v c pairs
  have inj : Set.InjOn heavyAt (s : Set Block) := by
    intro x xs y ys same
    have enough : 1 < (heavyAt x).card := by rw [(inside x xs).1]; decide
    obtain ⟨i, hi, j, hj, ij⟩ := one_lt_card.mp enough
    exact linear (fun eq => ij (Sum.inl.inj eq)) (sub xs) (sub ys)
      (mem_heavyAt.mp hi) (mem_heavyAt.mp hj) (mem_heavyAt.mp (same ▸ hi)) (mem_heavyAt.mp (same ▸ hj))
  have hne47 : (Sum.inl (e 4) : Line) ≠ Sum.inl (e 7) := by
    intro h
    have : (4 : Fin 8) = 7 := e.injective (Sum.inl.inj h)
    omega
  have hc0 : (c.filter fun k => Sum.inl (e 4) ∈ k ∧ Sum.inl (e 7) ∈ k).card = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    intro k hk ⟨h4, _⟩
    have h0 := (noHeavy k hk).1
    have hpos : 0 < (heavyAt k).card := card_pos.mpr ⟨e 4, mem_heavyAt.mpr h4⟩
    omega
  have hv1 : (v.filter fun x => Sum.inl (e 4) ∈ x ∧ Sum.inl (e 7) ∈ x).card = 1 := by
    have := pairs (Sum.inl (e 4)) (Sum.inl (e 7)) hne47
    omega
  obtain ⟨d, hd⟩ := card_pos.mp (by rw [hv1]; decide)
  obtain ⟨dv, h4d, h7d⟩ := mem_filter.mp hd
  have h47sub : relabel e {4, 7} ⊆ heavyAt d := by
    intro i hi
    simp only [relabel, mem_map, Equiv.coe_toEmbedding, mem_insert, mem_singleton] at hi
    rcases hi with ⟨j, rfl | rfl, rfl⟩
    · exact mem_heavyAt.mpr h4d
    · exact mem_heavyAt.mpr h7d
  have h47card : (relabel e {4, 7}).card = 2 := by
    simp [relabel]
  have hd_ge : 2 ≤ (heavyAt d).card := by
    calc 2 = (relabel e {4, 7}).card := h47card.symm
      _ ≤ (heavyAt d).card := card_le_card h47sub
  have hdNotS : d ∉ s := by
    intro ds
    have h2 : (heavyAt d).card = 2 := (inside d ds).1
    have heq : relabel e {4, 7} = heavyAt d := eq_of_subset_of_card_le h47sub (by omega)
    have hmem : relabel e {4, 7} ∈ chart.image (relabel e) := by
      rw [← hchart, heq]
      exact mem_image_of_mem heavyAt ds
    obtain ⟨f, hf, hfe⟩ := mem_image.mp hmem
    have h47 : ({4, 7} : Support) = f := relabel_inj e hfe.symm
    have : ({4, 7} : Support) ∈ chart := h47 ▸ hf
    revert this
    decide
  have hq3 : (heavyAt q).card = 3 := by
    rw [hq]
    simp [relabel]
  have hdNeQ : d ≠ q := by
    intro eq
    subst eq
    have h4q : e 4 ∈ relabel e {0, 1, 2} := hq ▸ mem_heavyAt.mpr h4d
    simp only [relabel, mem_map, Equiv.coe_toEmbedding, mem_insert, mem_singleton] at h4q
    rcases h4q with ⟨j, hj, hje⟩
    have : j = 4 := e.injective hje
    subst this
    revert hj
    decide
  have hdNot3 : (heavyAt d).card ≠ 3 := by
    intro h3
    have hle : (v.filter fun x => (heavyAt x).card = 3).card ≤ 1 := by omega
    exact hdNeQ (card_le_one.mp hle d (mem_filter.mpr ⟨dv, h3⟩) q (mem_filter.mpr ⟨qv, hq3⟩))
  have hd2 : (heavyAt d).card = 2 := by
    have := (outside d dv hdNotS).2.1
    omega
  have hdHeavy : heavyAt d = relabel e {4, 7} :=
    (eq_of_subset_of_card_le h47sub (by omega)).symm
  have hdLight : (lightAt d).card = 4 := by
    have := (outside d dv hdNotS).2.2
    omega
  let pull : Fin 72 → Graph := fun z => (shadow s z).image (relabel e.symm)
  have hpull_mem (z : Fin 72) (hz : z ∈ lightAt d) : pull z ∈ pairs47 := by
    have zd : Sum.inr z ∈ d := mem_lightAt.mp hz
    have hsh_card : (shadow s z).card = 2 := by
      unfold shadow
      rw [card_image_of_injOn (inj.mono (show
        (↑(s.filter fun x => Sum.inr z ∈ x) : Set Block) ⊆ ↑s from filter_subset _ _))]
      exact light z
    have hpull_card : (pull z).card = 2 := by
      dsimp only [pull]
      rw [card_image_of_injective _ (relabel_inj e.symm), hsh_card]
    have hpull_sub : pull z ⊆ avail47 := by
      intro f hf
      obtain ⟨g, hg, rfl⟩ := mem_image.mp hf
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hg
      obtain ⟨xs, zx⟩ := mem_filter.mp hx
      have hmem : heavyAt x ∈ chart.image (relabel e) := by
        rw [← hchart]
        exact mem_image_of_mem heavyAt xs
      obtain ⟨f₀, hf₀, hf₀e⟩ := mem_image.mp hmem
      have hreq : relabel e.symm (heavyAt x) = f₀ := by
        rw [← hf₀e, relabel_symm_apply]
      have hdisj : Disjoint (heavyAt x) (heavyAt d) := by
        apply disjoint_left.mpr
        intro i ix id'
        have same := linear (by simp : (Sum.inl i : Line) ≠ Sum.inr z) (sub xs) dv
          (mem_heavyAt.mp ix) zx (mem_heavyAt.mp id') zd
        exact hdNotS (same ▸ xs)
      rw [hdHeavy, ← hf₀e, disjoint_relabel] at hdisj
      rw [hreq]
      exact chart_disj_47 f₀ hf₀ (disjoint_left.mp hdisj)
    have hpull_disj : ∀ f₁ ∈ pull z, ∀ f₂ ∈ pull z, f₁ ≠ f₂ → Disjoint f₁ f₂ := by
      intro f₁ hf₁ f₂ hf₂ hne
      obtain ⟨g₁, hg₁, rfl⟩ := mem_image.mp hf₁
      obtain ⟨g₂, hg₂, rfl⟩ := mem_image.mp hf₂
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hg₁
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hg₂
      obtain ⟨xs, zx⟩ := mem_filter.mp hx
      obtain ⟨ys, zy⟩ := mem_filter.mp hy
      rw [disjoint_relabel]
      apply disjoint_left.mpr
      intro i ix iy
      have same := linear (by simp : (Sum.inl i : Line) ≠ Sum.inr z) (sub xs) (sub ys)
        (mem_heavyAt.mp ix) zx (mem_heavyAt.mp iy) zy
      exact hne (congrArg (fun u => relabel e.symm (heavyAt u)) same)
    obtain ⟨f₁, f₂, hne, hpair⟩ := card_eq_two.mp hpull_card
    have hf₁ : f₁ ∈ pull z := by rw [hpair]; simp
    have hf₂ : f₂ ∈ pull z := by rw [hpair]; simp
    rw [hpair]
    exact pair_in_pairs47 f₁ (hpull_sub hf₁) f₂ (hpull_sub hf₂)
      (disjoint_left.mp (hpull_disj f₁ hf₁ f₂ hf₂ hne))
  have hpull_apart (z₁ z₂ : Fin 72) (hz₁ : z₁ ∈ lightAt d) (hz₂ : z₂ ∈ lightAt d) (hne : z₁ ≠ z₂) :
      Disjoint (pull z₁) (pull z₂) := by
    have z₁d : Sum.inr z₁ ∈ d := mem_lightAt.mp hz₁
    have z₂d : Sum.inr z₂ ∈ d := mem_lightAt.mp hz₂
    apply disjoint_left.mpr
    intro f hf₁ hf₂
    obtain ⟨g₁, hg₁, hf₁eq⟩ := mem_image.mp hf₁
    obtain ⟨g₂, hg₂, hf₂eq⟩ := mem_image.mp hf₂
    have hg : g₁ = g₂ := relabel_inj e.symm (hf₁eq.trans hf₂eq.symm)
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hg₁
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hg₂
    obtain ⟨xs, z₁x⟩ := mem_filter.mp hx
    obtain ⟨ys, z₂y⟩ := mem_filter.mp hy
    have xy : x = y := inj xs ys hg
    have same := linear (fun eq => hne (Sum.inr.inj eq)) (sub xs) dv z₁x (xy ▸ z₂y) z₁d z₂d
    exact hdNotS (same ▸ xs)
  have hpull_inj : Set.InjOn pull (lightAt d : Set (Fin 72)) := by
    intro z₁ hz₁ z₂ hz₂ eq
    by_contra hne
    have hd := hpull_apart z₁ z₂ hz₁ hz₂ hne
    rw [eq] at hd
    have hcard : (pull z₂).card = 2 := (pairs47_spec _ (hpull_mem z₂ hz₂)).1
    have hne0 : (pull z₂).Nonempty := card_pos.mp (by omega)
    obtain ⟨f, hf⟩ := hne0
    exact disjoint_left.mp hd hf hf
  let P : Finset Graph := (lightAt d).image pull
  have hP_sub : P ⊆ pairs47 := by
    intro m hm
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hm
    exact hpull_mem z hz
  have hP_card : P.card = 4 := by
    dsimp only [P]
    rw [card_image_of_injOn hpull_inj, hdLight]
  have hP_disj : ∀ m₁ ∈ P, ∀ m₂ ∈ P, m₁ ≠ m₂ → Disjoint m₁ m₂ := by
    intro m₁ hm₁ m₂ hm₂ hne
    obtain ⟨z₁, hz₁, rfl⟩ := mem_image.mp hm₁
    obtain ⟨z₂, hz₂, rfl⟩ := mem_image.mp hm₂
    exact hpull_apart z₁ z₂ hz₁ hz₂ (fun eq => hne (congrArg pull eq))
  exact ⟨d, dv, hdHeavy, classify_part47 hP_sub hP_card hP_disj⟩

/-- Refute the cover with double blocks {3, 7} (`part1`) and {4, 7} (`q47_1`). -/
def H1 : Prop := Refined47 q47_1

/-- Refute the cover with double blocks {3, 7} (`part1`) and {4, 7} (`q47_2`). -/
def H2 : Prop := Refined47 q47_2

/-- Refute the cover with double blocks {3, 7} (`part1`) and {4, 7} (`q47_3`). -/
def H3 : Prop := Refined47 q47_3

/-- Refute the cover with double blocks {3, 7} (`part1`) and {4, 7} (`q47_4`). -/
def H4 : Prop := Refined47 q47_4

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4
  change ¬ ∃ (v s c : Finset Block), Cover v s c ∧
    ∃ (q : Block) (_ : q ∈ v) (l r : Fin 72), l ≠ r ∧ Sum.inr l ∈ q ∧ Sum.inr r ∈ q ∧
      ∃ e : Equiv.Perm (Fin 8),
        s.image heavyAt = chart.image (relabel e) ∧
        heavyAt q = relabel e {0, 1, 2} ∧
        shadow s l = leftMatching.image (relabel e) ∧
        shadow s r = rightMatching.image (relabel e) ∧
        HasDouble37 v s e part1
  rintro ⟨v, s, c, cover, q, qv, l, r, lr, lq, rq, e, hchart, hq, hl, hr, hb⟩
  obtain ⟨d, dv, hdHeavy, hdMem⟩ := find_double47 cover qv hchart hq
  simp only [mem_insert, mem_singleton] at hdMem
  rcases hdMem with hp | hp | hp | hp
  · exact h1 ⟨v, s, c, cover, q, qv, l, r, lr, lq, rq, e, hchart, hq, hl, hr, hb, d, dv, hdHeavy, hp⟩
  · exact h2 ⟨v, s, c, cover, q, qv, l, r, lr, lq, rq, e, hchart, hq, hl, hr, hb, d, dv, hdHeavy, hp⟩
  · exact h3 ⟨v, s, c, cover, q, qv, l, r, lr, lq, rq, e, hchart, hq, hl, hr, hb, d, dv, hdHeavy, hp⟩
  · exact h4 ⟨v, s, c, cover, q, qv, l, r, lr, lq, rq, e, hchart, hq, hl, hr, hb, d, dv, hdHeavy, hp⟩

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H1_R1
