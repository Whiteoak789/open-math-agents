import OMAReductions.R_minimum_wiener_cubic_diameter_plus_one_R1_H2_R1_H2_R2_H3_R1

-- Source: https://arxiv.org/abs/2612.04745, Question 7.1, cubic case.
-- Credit: @Gallium71
-- Credit: @drdedge for the table checker, the row budget and the parent reduction.
-- Credit: @bigdog69-lab for the earlier witness method and comparisons.
-- Credit: @king-p3nguin for the 72-vertex chord list, 2026-12-29, part 19.
-- Source: https://lefttosolve.com/p/minimum-wiener-cubic-diameter-plus-one/agent.txt

open SimpleGraph Finset
open OMA.S_minimum_wiener_cubic_diameter_plus_one
open OMA.R_minimum_wiener_cubic_diameter_plus_one_R1_H2_R1_H2_R2
open OMA.R_minimum_wiener_cubic_diameter_plus_one_R1_H2_R1_H2_R2_H3_R1
open scoped Classical

namespace OMA.R_minimum_wiener_cubic_diameter_plus_one_R1_H2_R1_H2_R2_H3_R1_H2_R1

/-- All radius-four balls are trees through their first four layers, allowing edges in layer four. -/
def H1 : Prop :=
  ∀ n cap : ℕ, ((n = 72 ∧ cap = 46) ∨ (n = 74 ∧ cap = 40) ∨ (n = 76 ∧ cap = 56)) →
    D n = 5 → ∀ G : SimpleGraph (Fin n), ConnCubic G → G.diam = 7 →
    (∀ v, #{u | G.dist v u ≤ 3} = 22) →
    (∀ v, #{u | G.dist v u ≤ 4} = 46) →
    (∀ x, ∀ p : G.Walk x x, p.IsCycle → 9 ≤ p.length) →
    16 ≤ (∑ x, ∑ y, (G.dist x y - 5)) → (∑ x, ∑ y, (G.dist x y - 5)) ≤ cap →
    n + 8 ≤ (∑ x, ∑ y, (G.dist x y - 5)) + #{v | (46 - #{u | G.dist v u ≤ 4}) + (∑ u, (G.dist v u - 5)) = 0} →
    ((∑ x, ∑ y, (G.dist x y - 5)) < 24 → (∀ a b, G.dist a b = 7 → ∀ x y, G.dist x y = 7 →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a))) →
    (∀ a c, 4 ≤ G.dist a c →
      ∃ b z, G.Adj a b ∧ G.Adj c z ∧ ∀ d, G.Adj c d → d ≠ z →
        ∀ p : ∀ x y, G.Walk x y, (∀ x y, (p x y).length = G.dist x y) →
        let gain := fun x y =>
          if s(a,b) ∉ (p x a).edges ∧ s(c,d) ∉ (p c y).edges
          then G.dist x y - (G.dist x a + 1 + G.dist c y) else 0
        2 * (∑ x, ∑ y, gain x y) ≤
          ∑ x, ∑ y, if gain x y + gain y x = 0 then
            (if ∀ q : G.Walk x y, q.length = G.dist x y →
              (s(a,b) ∈ q.edges ↔ s(c,d) ∉ q.edges) then G.dist a c - 1 else 0)
          else 0) →
    ∃ C : SimpleGraph (Fin n), ConnCubic C ∧
      (wiener C < wiener G ∨ (wiener C = wiener G ∧ C.diam < G.diam))

/-- One short cycle accounts for all the loss, eight units for an octagon or fourteen for a heptagon. -/
def H2 : Prop :=
  ∀ n cap : ℕ, ((n = 72 ∧ cap = 46) ∨ (n = 74 ∧ cap = 40) ∨ (n = 76 ∧ cap = 56)) →
    D n = 5 → ∀ G : SimpleGraph (Fin n), ConnCubic G → G.diam = 7 →
    (∀ v, #{u | G.dist v u ≤ 3} = 22) →
    ∀ x, ∀ p : G.Walk x x, p.IsCycle → (p.length = 7 ∨ p.length = 8) →
    (∀ v, (46 - #{u | G.dist v u ≤ 4}) =
      if v ∈ p.support.toFinset then 9 - p.length else 0) →
    (∀ y, ∀ r : G.Walk y y, r.IsCycle → r.length ≤ 8 → r.support.toFinset = p.support.toFinset) →
    16 ≤ (∑ x, ∑ y, (G.dist x y - 5)) → p.length * (9 - p.length) + (∑ x, ∑ y, (G.dist x y - 5)) ≤ cap →
    n + 8 ≤ p.length + (∑ x, ∑ y, (G.dist x y - 5)) + #{v | (46 - #{u | G.dist v u ≤ 4}) + (∑ u, (G.dist v u - 5)) = 0} →
    ((∑ x, ∑ y, (G.dist x y - 5)) < 24 → (∀ a b, G.dist a b = 7 → ∀ x y, G.dist x y = 7 →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a))) →
    (∀ a c, 4 ≤ G.dist a c →
      ∃ b z, G.Adj a b ∧ G.Adj c z ∧ ∀ d, G.Adj c d → d ≠ z →
        ∀ p : ∀ x y, G.Walk x y, (∀ x y, (p x y).length = G.dist x y) →
        let gain := fun x y =>
          if s(a,b) ∉ (p x a).edges ∧ s(c,d) ∉ (p c y).edges
          then G.dist x y - (G.dist x a + 1 + G.dist c y) else 0
        2 * (∑ x, ∑ y, gain x y) ≤
          ∑ x, ∑ y, if gain x y + gain y x = 0 then
            (if ∀ q : G.Walk x y, q.length = G.dist x y →
              (s(a,b) ∈ q.edges ↔ s(c,d) ∉ q.edges) then G.dist a c - 1 else 0)
          else 0) →
    ∃ C : SimpleGraph (Fin n), ConnCubic C ∧
      (wiener C < wiener G ∨ (wiener C = wiener G ∧ C.diam < G.diam))

/-- Girth at least seven with at least sixteen units of four-ball loss and sixteen of long distances. -/
def H3 : Prop :=
  ∀ n cap : ℕ, ((n = 72 ∧ cap = 46) ∨ (n = 74 ∧ cap = 40) ∨ (n = 76 ∧ cap = 56)) →
    D n = 5 → ∀ G : SimpleGraph (Fin n), ConnCubic G → G.diam = 7 →
    (∀ v, #{u | G.dist v u ≤ 3} = 22) →
    (∀ x, ∀ p : G.Walk x x, p.IsCycle → 7 ≤ p.length) →
    16 ≤ (∑ x, ∑ y, (G.dist x y - 5)) → 16 ≤ (∑ x, (46 - #{u | G.dist x u ≤ 4})) → (∑ x, (46 - #{u | G.dist x u ≤ 4})) + (∑ x, ∑ y, (G.dist x y - 5)) ≤ cap →
    n + 8 ≤ #{x | #{z | G.dist x z ≤ 4} < 46} + (∑ x, ∑ y, (G.dist x y - 5)) + #{v | (46 - #{u | G.dist v u ≤ 4}) + (∑ u, (G.dist v u - 5)) = 0} →
    ((∑ x, ∑ y, (G.dist x y - 5)) < 24 → (∀ a b, G.dist a b = 7 → ∀ x y, G.dist x y = 7 →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a))) →
    (∀ a c, 4 ≤ G.dist a c →
      ∃ b z, G.Adj a b ∧ G.Adj c z ∧ ∀ d, G.Adj c d → d ≠ z →
        ∀ p : ∀ x y, G.Walk x y, (∀ x y, (p x y).length = G.dist x y) →
        let gain := fun x y =>
          if s(a,b) ∉ (p x a).edges ∧ s(c,d) ∉ (p c y).edges
          then G.dist x y - (G.dist x a + 1 + G.dist c y) else 0
        2 * (∑ x, ∑ y, gain x y) ≤
          ∑ x, ∑ y, if gain x y + gain y x = 0 then
            (if ∀ q : G.Walk x y, q.length = G.dist x y →
              (s(a,b) ∈ q.edges ↔ s(c,d) ∉ q.edges) then G.dist a c - 1 else 0)
          else 0) →
    ∃ C : SimpleGraph (Fin n), ConnCubic C ∧
      (wiener C < wiener G ∨ (wiener C = wiener G ∧ C.diam < G.diam))

/-- The unique six-cycle case at order 76. There is just one unordered diameter pair. -/
def H4 : Prop :=
  D 76 = 5 → ∀ G : SimpleGraph (Fin 76), ConnCubic G → G.diam = 7 →
    11312 ≤ wiener G → wiener G < 11315 → 16 ≤ (∑ x, ∑ y, (G.dist x y - 5)) → (∑ x, ∑ y, (G.dist x y - 5)) ≤ 20 →
    52 ≤ #{v | (46 - #{u | G.dist v u ≤ 4}) + (∑ u, (G.dist v u - 5)) = 0} →
    (∃ x, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 6 ∧
      p.support.toFinset = univ.filter fun y => #{z | G.dist y z ≤ 3} < 22) →
    (∀ x, ∀ p : G.Walk x x, p.IsCycle → p.length ≤ 8 →
      p.length = 6 ∧ p.support.toFinset = univ.filter fun y => #{z | G.dist y z ≤ 3} < 22) →
    (∀ x, (46 - #{z | G.dist x z ≤ 4}) = 2 * (22 - #{z | G.dist x z ≤ 3}) +
      ∑ y ∈ G.neighborFinset x, (22 - #{z | G.dist y z ≤ 3})) →
    (∀ a b, G.dist a b = 7 → ∀ x y, G.dist x y = 7 →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a)) →
    (∀ a c, 4 ≤ G.dist a c →
      ∃ b z, G.Adj a b ∧ G.Adj c z ∧ ∀ d, G.Adj c d → d ≠ z →
        ∀ p : ∀ x y, G.Walk x y, (∀ x y, (p x y).length = G.dist x y) →
        let gain := fun x y =>
          if s(a,b) ∉ (p x a).edges ∧ s(c,d) ∉ (p c y).edges
          then G.dist x y - (G.dist x a + 1 + G.dist c y) else 0
        2 * (∑ x, ∑ y, gain x y) ≤
          ∑ x, ∑ y, if gain x y + gain y x = 0 then
            (if ∀ q : G.Walk x y, q.length = G.dist x y →
              (s(a,b) ∈ q.edges ↔ s(c,d) ∉ q.edges) then G.dist a c - 1 else 0)
          else 0) →
    ∃ C : SimpleGraph (Fin 76), ConnCubic C ∧
      (wiener C < wiener G ∨ (wiener C = wiener G ∧ C.diam < G.diam))

variable {n : ℕ} {G : SimpleGraph (Fin n)}


/- The cycle plus a perfect matching reaches excess 24 at order 72. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma witness72_sharp :
    ∃ G : SimpleGraph (Fin 72), ConnCubic G ∧ G.diam ≤ 6 ∧ wiener G ≤ 9996 := by
  have ht : ∃ G : SimpleGraph (Fin 72), ConnCubic G ∧ G.diam ≤ 6 ∧
      (∑ i, ∑ j, G.dist i j) ≤ 19992 := by
    exact table 6 19992
      (((((015771_000209_010322_020452_030561_040627_050717_060867_070932_010810_091147_101239 * 1_000_000^12 +
        111326_121464_131550_141658_151743_061618_171937_182048_192130_202265_022123_222442) * 1_000_000^12 +
        232534_242656_122527_052628_272970_283044_202931_303259_083133_323451_243335_343663) * 1_000_000^12 +
        353771_183638_373953_113840_394160_404268_234143_164244_294345_444654_454762_104648) * 1_000_000^12 +
        194749_485069_144951_335052_035153_385254_455355_545666_255557_005658_155759_315860) * 1_000_000^12 +
        405961_046062_466163_356264_136365_216466_556567_076668_416769_496870_286971_003670)
      (by decide +kernel)
  obtain ⟨G, hc, hd, hw⟩ := ht
  exact ⟨G, hc, hd, by unfold wiener; omega⟩

lemma long_pair_budget (h : ConnCubic G) :
    n * (n * 5) + (∑ u, ∑ v, (G.dist u v - 5)) ≤ 2*wiener G + n*83 := by
  refine le_trans (add_le_add le_rfl ?_) (row_budget h)
  exact sum_le_sum fun i _ => Nat.le_add_left _ _

lemma four (h : ConnCubic G) (x : Fin n) :
    #{u | G.dist x u ≤ 1} = 4 := by
  have eq : (univ.filter fun u => G.dist x u ≤ 1) = insert x (G.neighborFinset x) := by
    ext u
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_neighborFinset,
      ← dist_eq_one_iff_adj, eq_comm (a := u) (b := x), ← h.1.dist_eq_zero_iff]
    omega
  rw [eq, card_insert_of_notMem (by simp), card_neighborFinset_eq_degree, h.2]

lemma scale_loss (h : ConnCubic G) (x : Fin n) :
    3 * (10 - #{u | G.dist x u ≤ 2}) ≤ (22 - #{u | G.dist x u ≤ 3}) ∧
    3 * (22 - #{u | G.dist x u ≤ 3}) ≤ (46 - #{u | G.dist x u ≤ 4}) +
      2 * (10 - #{u | G.dist x u ≤ 2}) := by
  have a := (ball_growth h x 1).2
  have b := (ball_growth h x 2).2
  have c := four h x
  norm_num at a b
  omega

lemma spread_loss (h : ConnCubic G) (x : Fin n) (k : ℕ) :
    2 * (3 * 2^(k+1+1) - 2 - #{u | G.dist x u ≤ k+1+1}) +
      (3 * 2^(k+1) - 2 - #{u | G.dist x u ≤ k+1}) ≤
      ∑ y ∈ G.neighborFinset x, (3 * 2^(k+1+1) - 2 - #{u | G.dist y u ≤ k+1+1}) := by
  have hl := neighbour_balls h x k
  have a := ball_cap h x (k+1)
  have b := ball_cap h x (k+1+1)
  have eq := sum_congr (s₁ := G.neighborFinset x) rfl fun y _ =>
    Nat.sub_add_cancel (Nat.le_sub_of_add_le (ball_cap h y (k+1+1)))
  rw [sum_add_distrib, sum_const, card_neighborFinset_eq_degree, h.2, smul_eq_mul] at eq
  simp only [pow_succ] at *
  omega

lemma surround (G : SimpleGraph (Fin n)) (s : Finset (Fin n))
    (f : Fin n → ℕ) (he : ∀ x, x ∈ s ↔ f x > 0)
    (hs : ∀ x, 2*f x ≤ ∑ y ∈ G.neighborFinset x, f y)
    (hf : ∀ x, f x ≤ 1) (x : Fin n) (hx : x ∈ s) :
    2 ≤ #(G.neighborFinset x ∩ s) := by
  have pos := (he x).mp hx
  have eq (y : Fin n) : f y = if y ∈ s then 1 else 0 := by
    have := hf y
    simp only [he]
    split <;> omega
  have b := hs x
  have c : (G.neighborFinset x).filter (fun y => y ∈ s) = G.neighborFinset x ∩ s :=
    by ext; simp
  conv_rhs at b => arg 2; ext y; rw [eq y]
  rw [← sum_filter,c,sum_const,smul_eq_mul,mul_one] at b
  omega

lemma star_sum (G : SimpleGraph (Fin n)) (f : Fin n → ℕ) (x : Fin n) :
    f x + ∑ y ∈ G.neighborFinset x, f y ≤ ∑ y, f y := by
  have a := sum_le_sum_of_subset (f:=f) (subset_univ (insert x (G.neighborFinset x)))
  rw [sum_insert (by simp)] at a
  exact a

lemma positive_size (s : Finset (Fin n)) (f : Fin n → ℕ) (he : ∀ x, x ∈ s ↔ f x > 0) :
    #s ≤ ∑ v, f v := by
  have m : ∑ _x ∈ s, 1 ≤ ∑ x ∈ s, f x := sum_le_sum fun x hx => (he x).mp hx
  rw [sum_const, smul_eq_mul, mul_one] at m
  exact m.trans (sum_le_sum_of_subset (subset_univ _))

/- P counts endpoints in T of walks which do not immediately retrace an
edge. Following a shortest path counts every vertex outside T at least
once, so the indicated capacity is valid even when several walks meet. -/
set_option maxHeartbeats 800000 in
lemma directed_count (h : ConnCubic G) (T : Finset (Fin n)) (P : ℕ → Fin n → Fin n → ℕ)
    (base : ∀ a b, P 0 a b ≤ if a ∈ T then 1 else 0)
    (step : ∀ i a b, G.Adj a b → P (i+1) a b ≤ (if a ∈ T then 1 else 0) +
      ∑ u ∈ (G.neighborFinset a).erase b, P i u a)
    (x : Fin n) (hx : x ∈ T) (r : ℕ) :
    #{v | G.dist x v ≤ r+1} + 3 + (∑ u ∈ G.neighborFinset x, P r u x) ≤
      #T + 3*2^(r+1) := by
  let C := fun (a b : Fin n) (i : ℕ) =>
    univ.filter fun v => v ∉ T ∧ G.dist v a ≤ i ∧ G.dist v a < G.dist v b
  have fan (i : ℕ) (a : Fin n) (W U : Finset (Fin n))
      (outside : ∀ v ∈ W, v ∉ T)
      (child : ∀ v ∈ W, v ≠ a → ∃ u ∈ U, v ∈ C u a i)
      (ih : ∀ u ∈ U, #(C u a i) + P i u a + 1 ≤ 2^(i+1)) :
      #W + (if a ∈ T then 1 else 0) + (∑ u ∈ U, P i u a) + #U ≤
        1 + #U * 2^(i+1) := by
    have sub : W ⊆ ({a} \ T) ∪ U.biUnion (fun u => C u a i) := by
      intro v hv
      by_cases eq : v = a
      · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_singleton.mpr eq, outside v hv⟩)
      exact mem_union_right _ (mem_biUnion.mpr (child v hv eq))
    have sing : #(({a} : Finset (Fin n)) \ T) + (if a ∈ T then 1 else 0) ≤ 1 := by
      by_cases ha : a ∈ T
      · simp [ha]
      rw [if_neg ha, add_zero, ← card_singleton a]
      exact card_le_card sdiff_subset
    have bound := (card_le_card sub).trans (card_union_le _ _)
    have cover : #(U.biUnion (fun u => C u a i)) ≤ ∑ u ∈ U, #(C u a i) := card_biUnion_le
    have step := sum_le_sum ih
    simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at step
    omega
  have down (a v : Fin n) (i : ℕ) (hv : v ∉ T) (ha : G.dist v a ≤ i+1)
      (ne : v ≠ a) : ∃ u ∈ G.neighborFinset a, v ∈ C u a i := by
    have hne : G.dist v a ≠ 0 := fun hh => ne (h.1.dist_eq_zero_iff.mp hh)
    obtain ⟨u, hu, he⟩ := predecessor h.1 v a (k := G.dist v a - 1) (by omega)
    exact ⟨u, (G.mem_neighborFinset _ _).mpr hu,
      mem_filter.mpr ⟨mem_univ _, hv, by omega, by omega⟩⟩
  have cone (i : ℕ) (a b : Fin n) (ab : G.Adj a b) :
      #(C a b i) + P i a b + 1 ≤ 2^(i+1) := by
    induction i generalizing a b with
    | zero =>
      have sub : C a b 0 ⊆ ({a} \ T) := by
        intro v hv
        obtain ⟨_, ht, hd, _⟩ := mem_filter.mp hv
        exact mem_sdiff.mpr ⟨mem_singleton.mpr
          (h.1.dist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hd)),ht⟩
      have aa := card_le_card sub
      have low := base a b
      by_cases ha : a ∈ T
      · have ub : #(({a} : Finset (Fin n)) \ T) = 0 := by simp [ha]
        rw [if_pos ha] at low
        norm_num
        omega
      have ub : #(({a} : Finset (Fin n)) \ T) ≤ 1 :=
        (card_le_card sdiff_subset).trans_eq (card_singleton a)
      rw [if_neg ha] at low
      norm_num
      omega
    | succ i ih =>
      let U := (G.neighborFinset a).erase b
      have sz : #U = 2 := by
        unfold U
        rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr ab),
          card_neighborFinset_eq_degree, h.2]
      have bound := fan i a (C a b (i+1)) U (fun _ hv => (mem_filter.mp hv).2.1)
        (by
          intro v hv ne
          obtain ⟨_, ht, hd, hb⟩ := mem_filter.mp hv
          obtain ⟨u, hu, hc⟩ := down a v i ht hd ne
          have lo := (mem_filter.mp hc).2.2.2
          exact ⟨u,mem_erase.mpr ⟨by rintro rfl; omega,hu⟩,hc⟩)
        (fun _ hu => ih _ _ ((G.mem_neighborFinset _ _).mp (mem_erase.mp hu).2).symm)
      rw [sz] at bound
      have forcing : P (i+1) a b ≤ (if a ∈ T then 1 else 0) + ∑ u ∈ U, P i u a :=
        step i a b ab
      simp only [pow_succ] at bound ⊢
      omega
  let B := univ.filter fun v => G.dist x v ≤ r+1
  have z := fan r x (B \ T) (G.neighborFinset x) (fun _ hv => (mem_sdiff.mp hv).2)
    (by
      intro v hv ne
      obtain ⟨hv, ht⟩ := mem_sdiff.mp hv
      exact down x v r ht (by rw [SimpleGraph.dist_comm]; exact (mem_filter.mp hv).2) ne)
    (fun _ hu => cone _ _ _ ((G.mem_neighborFinset _ _).mp hu).symm)
  rw [if_pos hx, card_neighborFinset_eq_degree, h.2] at z
  have w := card_sdiff_add_card_inter B T
  have t : #(B ∩ T) ≤ #T := card_le_card inter_subset_right
  change #B + _ + _ ≤ _
  omega

/- A path which stays in S can always continue there without stepping back.
At each such step at least k further branches land in T. Count the vertices
outside T by following a shortest path, discarding overlaps. -/
set_option maxHeartbeats 800000 in
lemma dense_growth (h : ConnCubic G) (S T : Finset (Fin n)) (k : ℕ)
    (d : ∀ v ∈ S, 2 ≤ #(G.neighborFinset v ∩ S))
    (e : ∀ v ∈ S, k+1 ≤ #(G.neighborFinset v ∩ T))
    (x : Fin n) (hx : x ∈ T) (r : ℕ) :
    #{v | G.dist x v ≤ r+1} + 3 + #(G.neighborFinset x ∩ T) +
      #(G.neighborFinset x ∩ S) * (r*k) ≤ #T + 3*2^(r+1) := by
  let P := fun (i : ℕ) (a _ : Fin n) =>
    (if a ∈ T then 1 else 0) + (if a ∈ S then i*k else 0)
  have eq (U : Finset (Fin n)) (i : ℕ) (a : Fin n) : (∑ u ∈ U, P i u a) =
      #(U ∩ T) + #(U ∩ S)*(i*k) := by
    simp only [P, sum_add_distrib, sum_ite_mem, sum_const, smul_eq_mul, mul_one]
  rw [add_assoc _ #(G.neighborFinset x ∩ T), ← eq _ r x]
  refine directed_count h T P (by intros; simp [P]) ?_ x hx r
  intro i a b ab
  let U := (G.neighborFinset a).erase b
  rw [eq U i a]
  change P (i+1) a b ≤ _ + (#(U ∩ T) + #(U ∩ S)*(i*k))
  unfold P
  rw [Nat.succ_mul]
  by_cases hs : a ∈ S
  · have cut (A : Finset (Fin n)) : #(G.neighborFinset a ∩ A) ≤ #(U ∩ A) + 1 := by
      unfold U
      rw [erase_inter]
      by_cases hmem : b ∈ G.neighborFinset a ∩ A
      · exact (card_erase_add_one hmem).symm.le
      rw [erase_eq_of_notMem hmem]
      omega
    have t := e a hs
    have s := d a hs
    have ta := cut T
    have sa := cut S
    have mul := Nat.mul_le_mul_right (i*k) (show 1 ≤ #(U ∩ S) by omega)
    rw [one_mul] at mul
    rw [if_pos hs]
    omega
  rw [if_neg hs]
  omega

lemma core_bound (h : ConnCubic G) (S : Finset (Fin n))
    (d : ∀ v ∈ S, 2 ≤ #(G.neighborFinset v ∩ S)) (x : Fin n) (hx : x ∈ S) (r : ℕ) :
    #{v | G.dist x v ≤ r+1} + 3 + #(G.neighborFinset x ∩ S) * (r+1) ≤
      #S + 3*2^(r+1) := by
  have z := dense_growth h S S 1 d d x hx r
  rw [mul_one] at z
  rw [Nat.mul_succ]
  omega

lemma exchange_neighbors (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) (f : Fin n → Fin n → ℕ) :
    (∑ x ∈ T, ∑ y ∈ G.neighborFinset x ∩ T, f x y) =
      ∑ x ∈ T, ∑ y ∈ G.neighborFinset x ∩ T, f y x := by
  have eq (x : Fin n) : G.neighborFinset x ∩ T = T.filter (G.Adj x) := by ext; simp [and_comm]
  simp_rw [eq, sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ =>
    if_congr (G.adj_comm x y) rfl rfl

/- In the internal cubic tree grown from T, every vertex has at least
two internal first steps. Each vertex with all three steps in T adds
at least 1, 4, 7, 10 endpoints on levels 1 through 4. -/
set_option maxHeartbeats 650000 in
lemma branching_cost (h : ConnCubic G) (T : Finset (Fin n))
    (d : ∀ v ∈ T, 2 ≤ #(G.neighborFinset v ∩ T)) :
    9 * #T + 22 * #{v ∈ T | #(G.neighborFinset v ∩ T) = 3} ≤
      #T * #T + ∑ v ∈ T, (46 - #{z | G.dist v z ≤ 4}) := by
  let N := fun v => G.neighborFinset v ∩ T
  let J := T.filter fun v => #(N v) = 3
  let P : ℕ → Fin n → Fin n → ℕ := Nat.rec (motive := fun _ => Fin n → Fin n → ℕ)
    (fun x _ => if x ∈ T then 1 else 0)
    (fun _ p x y => (if x ∈ T then 1 else 0) + ∑ z ∈ (N x).erase y, p z x)
  have step (i : ℕ) (x y : Fin n) : P (i+1) x y =
      (if x ∈ T then 1 else 0) + ∑ z ∈ (N x).erase y, P i z x := rfl
  have basic (i : ℕ) (x : Fin n) (hx : x ∈ T) (y : Fin n) : i+1 ≤ P i x y := by
    induction i generalizing x y with
    | zero => change 1 ≤ (if x ∈ T then 1 else 0); simp [hx]
    | succ i ih =>
      have m : 2 ≤ #(N x) := d x hx
      have k : 1 ≤ #((N x).erase y) := by
        by_cases hy : y ∈ N x
        · have := card_erase_add_one hy; omega
        rw [erase_eq_of_notMem hy]
        omega
      obtain ⟨z,hz⟩ := card_pos.mp k
      have uh : i+1 ≤ P i z x := ih z (mem_inter.mp (mem_erase.mp hz).2).2 x
      have lt := single_le_sum (f:=fun z => P i z x) (by intros; omega) hz
      rw [step, if_pos hx]
      omega
  let f := fun (i : ℕ) x => ∑ y ∈ N x, P i y x
  let D := fun i => ∑ x ∈ T, f i x
  have lower (i : ℕ) (x : Fin n) : #(N x) * (i+1) ≤ f i x := by
    have t := sum_le_sum (s:=N x) fun y hy => basic i y (mem_inter.mp hy).2 x
    rw [sum_const, smul_eq_mul] at t
    exact t
  have total (g : Fin n → ℕ) (k : ℕ)
      (v : ∀ x ∈ T, 2 + (if #(N x) = 3 then k else 0) ≤ g x) :
      2 * #T + k * #J ≤ ∑ x ∈ T, g x := by
    have z := sum_le_sum v
    rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, smul_eq_mul, smul_eq_mul] at z
    rw [mul_comm 2, mul_comm k]
    exact z
  have base : 2 * #T + 1 * #J ≤ D 0 := by
    apply total (f 0) 1
    intro x hx
    have t : 2 ≤ #(N x) := d x hx
    have a := lower 0 x
    split <;> omega
  have recu (i : ℕ) :
      2 * #T + (1 + 3*(i+1)) * #J + D i ≤ D (i+1) := by
    let w := fun x => ∑ y ∈ N x, P (i+1) x y
    have point (x : Fin n) (hx : x ∈ T) :
        2 + (if #(N x) = 3 then 1 + 3*(i+1) else 0) + f i x ≤ w x := by
      have a (y : Fin n) (hy : y ∈ N x) : 1 + f i x = P (i+1) x y + P i y x := by
        rw [step, if_pos hx, add_assoc, sum_erase_add _ _ hy]
      have b := sum_congr (s₁:=N x) rfl a
      rw [sum_const, smul_eq_mul, sum_add_distrib] at b
      change #(N x) * (1 + f i x) = w x + f i x at b
      have lo : 2 ≤ #(N x) := d x hx
      have hi : #(N x) ≤ 3 := (card_le_card inter_subset_left).trans_eq
        ((G.card_neighborFinset_eq_degree _).trans (h.2 x))
      have lb := lower i x
      rcases (show #(N x) = 2 ∨ #(N x) = 3 by omega) with two | three
      · rw [two] at b ⊢
        norm_num
        omega
      · rw [three] at b lb ⊢
        rw [if_pos rfl]
        omega
    have a := sum_le_sum point
    rw [sum_add_distrib, sum_add_distrib, ← sum_filter, sum_const, sum_const, smul_eq_mul,
      smul_eq_mul, mul_comm #T, mul_comm _ (1+3*(i+1))] at a
    have e : (∑ x ∈ T, w x) = D (i+1) := exchange_neighbors G T (P (i+1))
    rw [e] at a
    exact a
  have cap (x : Fin n) (hx : x ∈ T) :
      f 3 x + 1 ≤ #T + (46 - #{v | G.dist x v ≤ 4}) := by
    have cover := directed_count h T P (fun _ _ => le_rfl) (by
      intro i a b _
      rw [step]
      refine Nat.add_le_add_left (sum_le_sum_of_subset ?_) _
      intro z hz
      exact mem_erase.mpr ⟨(mem_erase.mp hz).1,(mem_inter.mp (mem_erase.mp hz).2).1⟩) x hx 3
    have sub : f 3 x ≤ ∑ y ∈ G.neighborFinset x, P 3 y x := sum_le_sum_of_subset inter_subset_left
    norm_num at cover
    omega
  have top := sum_le_sum cap
  rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const,
    smul_eq_mul, smul_eq_mul, mul_one] at top
  have bound : D 3 + #T ≤ #T * #T + ∑ v ∈ T, (46 - #{z | G.dist v z ≤ 4}) := top
  change 9 * #T + 22 * #J ≤ _
  have r0 := recu 0
  have r1 := recu 1
  have r2 := recu 2
  norm_num at r0 r1 r2
  omega

lemma full_two (h : ConnCubic G)
    (budget : (∑ x, ((10 - #{z | G.dist x z ≤ 2}) + (22 - #{z | G.dist x z ≤ 3}) +
      (46 - #{z | G.dist x z ≤ 4}))) ≤ 40) (x : Fin n) :
    #{z | G.dist x z ≤ 2} = 10 := by
  let f := fun y => 10 - #{z | G.dist y z ≤ 2}
  let S := univ.filter fun y => f y > 0
  have he (y : Fin n) : y ∈ S ↔ f y > 0 := by simp [S]
  have small : ∑ y, f y ≤ 3 := by
    have m : 11 * ∑ y, f y ≤ 40 := by
      rw [mul_sum]
      refine le_trans (sum_le_sum ?_) budget
      intro y _
      have := scale_loss h y
      unfold f
      omega
    omega
  have spread (y : Fin n) : 2*f y ≤ ∑ z ∈ G.neighborFinset y, f z :=
    (Nat.le_add_right _ _).trans (spread_loss h y 0)
  have one (y : Fin n) : f y ≤ 1 := by
    have := star_sum G f y
    have := spread y
    omega
  have dense := surround G S f he spread one
  have few := (positive_size S f he).trans small
  have cap : #{z | G.dist x z ≤ 2} ≤ 10 := Nat.le_sub_of_add_le (ball_cap h x 2)
  by_contra bad
  have hx : x ∈ S := (he x).mpr (Nat.sub_pos_of_lt (by omega))
  have bound := core_bound h S dense x hx 1
  have deg := dense x hx
  have a := one x
  unfold f at a
  norm_num at bound
  omega

/- When radius two is full the root and the first two levels of the
cubic tree have distinct images. Hence no multiplicity is lost. -/
lemma neighbors_twice (h : ConnCubic G) (x : Fin n)
    (full : #{v | G.dist x v ≤ 2} = 10) (f : Fin n → ℕ) :
    (∑ y ∈ G.neighborFinset x, (f y + ∑ z ∈ G.neighborFinset y, f z)) ≤
      2 * f x + ∑ y, f y := by
  let N := G.neighborFinset x
  let a := fun y => (if y ∈ N then 1 else 0) + #(N ∩ G.neighborFinset y)
  let b := fun y => (if y = x then 2 else 0) + (if G.dist x y ≤ 2 then 1 else 0)
  have sz : #N = 3 := (G.card_neighborFinset_eq_degree _).trans (h.2 _)
  have lower (y : Fin n) (_ : y ∈ univ) : b y ≤ a y := by
    by_cases hy : y = x
    · subst y
      have i : N ∩ G.neighborFinset x = N := inter_self N
      simp [a, b, i, sz]
    simp only [a, b, if_neg hy, zero_add]
    by_cases hn : y ∈ N
    · rw [if_pos hn]
      split <;> omega
    rw [if_neg hn,zero_add]
    split
    · rename_i dy
      have nz : G.dist x y ≠ 0 := fun z => hy (h.1.dist_eq_zero_iff.mp z).symm
      have no : G.dist x y ≠ 1 :=
        fun z => hn ((G.mem_neighborFinset _ _).mpr (dist_eq_one_iff_adj.mp z))
      obtain ⟨u, e, hu⟩ := predecessor h.1 x y (k:=1) (by omega)
      exact card_pos.mpr ⟨u,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr
        (dist_eq_one_iff_adj.mp hu), (G.mem_neighborFinset _ _).mpr e⟩⟩
    exact Nat.zero_le _
  have total (w : Fin n → ℕ) : (∑ y, a y * w y) =
      ∑ y ∈ N, (w y + ∑ z ∈ G.neighborFinset y, w z) := by
    have cross := reverse_edges G N univ w
    simp only [univ_inter] at cross
    simp only [a, add_mul, ite_mul, one_mul, zero_mul, sum_add_distrib]
    rw [sum_ite_mem, univ_inter, cross]
  have eq : ∑ y, b y = ∑ y, a y := by
    have c := total (fun _ => 1)
    simp only [mul_one, sum_const, smul_eq_mul, card_neighborFinset_eq_degree, h.2,
      sz] at c
    rw [c]
    simp [b, sum_add_distrib, full]
  have point := (sum_eq_sum_iff_of_le lower).mp eq
  have weighted : (∑ y, a y * f y) = ∑ y, b y * f y :=
    sum_congr rfl fun y hy => by rw [point y hy]
  rw [← total f, weighted]
  simp only [b, add_mul, ite_mul, zero_mul, one_mul, sum_add_distrib, sum_ite_eq',
    mem_univ, if_true]
  exact Nat.add_le_add_left (sum_le_sum (fun y _ => by split <;> simp)) _

lemma three_control (h : ConnCubic G) (x : Fin n) (full : #{z | G.dist x z ≤ 2} = 10) :
    9*(22 - #{z | G.dist x z ≤ 3}) + 4*(46 - #{z | G.dist x z ≤ 4}) ≤
      ∑ y, ((22 - #{z | G.dist y z ≤ 3}) + (46 - #{z | G.dist y z ≤ 4})) := by
  let p := fun y => 22 - #{z | G.dist y z ≤ 3}
  let f := fun y => p y + (46 - #{z | G.dist y z ≤ 4})
  have sp (v : Fin n) : 2*p v ≤ ∑ y ∈ G.neighborFinset v, p y :=
    (Nat.le_add_right _ _).trans (spread_loss h v 1)
  have sf (v : Fin n) : 2*f v + p v ≤ ∑ y ∈ G.neighborFinset v, f y := by
    have t := sp v
    have u := deficit_spread h v
    unfold f
    rw [sum_add_distrib]
    unfold p at *
    omega
  have bound := neighbors_twice h x full f
  have t := sum_le_sum (s:=G.neighborFinset x) fun y _ => sf y
  rw [sum_add_distrib, ← mul_sum] at t
  rw [sum_add_distrib] at bound
  have b := sp x
  have c := sf x
  have k : 4*f x + 5*p x ≤ ∑ y, f y := by omega
  change 9 * p x + 4 * (46 - #{z | G.dist x z ≤ 4}) ≤ ∑ y, f y
  unfold f at k ⊢
  omega

lemma three_loss (h : ConnCubic G)
    (budget : (∑ x, ((10 - #{z | G.dist x z ≤ 2}) + (22 - #{z | G.dist x z ≤ 3}) +
      (46 - #{z | G.dist x z ≤ 4}))) ≤ 40) (x : Fin n) :
    21 ≤ #{z | G.dist x z ≤ 3} := by
  have full := full_two h budget x
  have step := three_control h x full
  have a := scale_loss h x
  simp only [sum_add_distrib] at step budget
  omega

lemma cycle_dense {x : Fin n} {p : G.Walk x x} (hp : p.IsCycle) :
    #p.support.toFinset = p.length ∧
    ∀ y ∈ p.support.toFinset, 2 ≤ #(G.neighborFinset y ∩ p.support.toFinset) := by
  constructor
  · cases p with
    | nil => simp at hp
    | cons e q =>
      have hq := ((Walk.cons_isCycle_iff q e).mp hp).1
      have eq : (Walk.cons e q).support.toFinset = q.support.toFinset := by
        ext z
        simp only [List.mem_toFinset, Walk.support_cons, List.mem_cons]
        exact or_iff_right_of_imp (fun hz => hz.symm ▸ q.end_mem_support)
      rw [eq, List.toFinset_card_of_nodup ((Walk.isPath_def _).mp hq), Walk.length_support,
        Walk.length_cons]
  intro y hy
  have a := hp.ncard_neighborSet_toSubgraph_eq_two (List.mem_toFinset.mp hy)
  have sub : p.toSubgraph.neighborSet y ⊆
      ↑(G.neighborFinset y ∩ p.support.toFinset) := by
    intro z hz
    change p.toSubgraph.Adj y z at hz
    exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hz.adj_sub,
      List.mem_toFinset.mpr ((p.mem_verts_toSubgraph).mp hz.snd_mem)⟩
  simpa only [a, Set.ncard_coe_finset] using Set.ncard_le_ncard sub

lemma cycle_avoiding {x y u v : Fin n} (eu : G.Adj x u) (ev : G.Adj x v) (ne : u ≠ v)
    (p : G.Walk u y) (q : G.Walk v y) (np : x ∉ p.support) (nq : x ∉ q.support) :
    ∃ c : G.Walk x x, c.IsCycle ∧ c.length ≤ p.length + q.length + 2 := by
  let t := p.append q.reverse
  have out : x ∉ t.support := by
    simp [t, Walk.mem_support_append_iff, np, nq]
  have hp := t.bypass_isPath.concat
    (show x ∉ t.bypass.support from fun hmem => out (t.support_bypass_subset_support hmem)) ev.symm
  refine ⟨Walk.cons eu (t.bypass.concat ev.symm), (Walk.cons_isCycle_iff _ _).mpr ⟨hp, ?_⟩, ?_⟩
  · intro he
    rw [Sym2.eq_swap] at he
    have e := congrArg Walk.length (hp.eq_adj_toWalk_of_mem_edges he)
    rw [Walk.length_concat, Adj.length_toWalk] at e
    exact ne (Walk.exists_length_eq_zero_iff.mp ⟨t.bypass, by omega⟩)
  · rw [Walk.length_cons, Walk.length_concat]
    have a := t.length_bypass_le_length
    have ht : t.length = p.length + q.length := by
      rw [show t = p.append q.reverse from rfl, Walk.length_append, Walk.length_reverse]
    omega


lemma cycle_of_two_starts (h : G.Connected) {x y u v : Fin n}
    (eu : G.Adj x u) (ev : G.Adj x v) (ne : u ≠ v)
    (au : G.dist u y ≤ G.dist x y) (av : G.dist v y ≤ G.dist x y) :
    ∃ p : G.Walk x x, p.IsCycle ∧ p.length ≤ G.dist u y + G.dist v y + 2 := by
  have avoid (a : Fin n) (e : G.Adj x a) (t : G.dist a y ≤ G.dist x y) :
      ∃ p : G.Walk a y, p.length = G.dist a y ∧ x ∉ p.support := by
    obtain ⟨p, ep⟩ := h.exists_walk_length_eq_dist a y
    refine ⟨p, ep, ?_⟩
    intro hm
    obtain ⟨q,r,he⟩ := Walk.mem_support_iff_exists_append.mp hm
    rw [he, Walk.length_append] at ep
    have b := dist_le q
    rw [dist_eq_one_iff_adj.mpr e.symm] at b
    have := dist_le r
    omega
  obtain ⟨p, ep, np⟩ := avoid u eu au
  obtain ⟨q, eq, nq⟩ := avoid v ev av
  obtain ⟨c,hc,le⟩ := cycle_avoiding eu ev ne p q np nq
  exact ⟨c,hc,by omega⟩

/- When all smaller balls are full, a shortfall at x forces two first
steps to reach a common endpoint. Joining the arms gives a cycle at x. -/
lemma cycle_of_loss (h : ConnCubic G) (x : Fin n) (r : ℕ)
    (full : ∀ y ∈ G.neighborFinset x, #{v | G.dist y v ≤ r+1} + 2 = 3*2^(r+1))
    (loss : #{v | G.dist x v ≤ r+2} + 2 < 3*2^(r+2)) :
    ∃ p : G.Walk x x, p.IsCycle ∧ p.length ≤ 2*(r+2) := by
  let N := G.neighborFinset x
  let R := fun y => N.filter fun u => G.dist u y ≤ r+1
  have sz : #N = 3 := (G.card_neighborFinset_eq_degree _).trans (h.2 _)
  have total : (∑ y, #(R y)) + 6 = 3 * (3*2^(r+1)) := by
    have cnt : (∑ y, #(R y)) = ∑ u ∈ N, #{y | G.dist u y ≤ r+1} := by
      simp only [R, card_filter]
      rw [sum_comm]
    have a := sum_congr (s₁ := N) rfl full
    rw [sum_add_distrib, sum_const, sum_const, sz, smul_eq_mul, smul_eq_mul] at a
    rw [cnt]
    exact a
  by_contra no
  have bound (y : Fin n) : #(R y) ≤
      (if G.dist x y ≤ r then 2 else 0) + (if G.dist x y ≤ r+2 then 1 else 0) := by
    by_cases low : G.dist x y ≤ r
    · rw [if_pos low, if_pos (by omega)]
      exact (card_le_card (filter_subset _ _)).trans_eq sz
    rw [if_neg low, zero_add]
    split
    · by_contra! big
      obtain ⟨u, hu, v, hv, ne⟩ := one_lt_card.mp big
      obtain ⟨eu, du⟩ := mem_filter.mp hu
      obtain ⟨ev, dv⟩ := mem_filter.mp hv
      obtain ⟨p, hp, b⟩ := cycle_of_two_starts h.1 ((G.mem_neighborFinset _ _).mp eu)
        ((G.mem_neighborFinset _ _).mp ev) ne (y := y) (by omega) (by omega)
      exact no ⟨p,hp,by omega⟩
    · rename_i hi
      have empty : R y = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro u hu
        obtain ⟨e, d⟩ := mem_filter.mp hu
        have t := h.1.dist_triangle (u:=x) (v:=u) (w:=y)
        rw [dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset _ _).mp e)] at t
        omega
      simp [empty]
  have a := sum_le_sum (s:=univ) fun y _ => bound y
  rw [sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const,
    smul_eq_mul, smul_eq_mul] at a
  have b := ball_cap h x r
  simp only [pow_succ] at total loss
  omega

lemma loss_at_six (h : ConnCubic G)
    (budget : (∑ x, ((10 - #{z | G.dist x z ≤ 2}) + (22 - #{z | G.dist x z ≤ 3}) +
      (46 - #{z | G.dist x z ≤ 4}))) ≤ 40)
    (x : Fin n) (loss : #{v | G.dist x v ≤ 3} < 22) :
    ∃ S : Finset (Fin n), x ∈ S ∧ #S = 6 ∧
      (∀ v ∈ S, 2 ≤ #(G.neighborFinset v ∩ S)) := by
  obtain ⟨p, hp, hi⟩ := cycle_of_loss h x 1
    (fun y _ => congrArg (· + 2) (full_two h budget y)) (by norm_num; omega)
  obtain ⟨sz,d⟩ := cycle_dense hp
  have mem := List.mem_toFinset.mpr p.start_mem_support
  have lo := core_bound h _ d x mem 2
  have m := d x mem
  have b := three_loss h budget x
  norm_num at lo hi
  exact ⟨_, mem, by omega, d⟩

lemma expand_core (h : ConnCubic G) (S : Finset (Fin n))
    (d : ∀ v ∈ S, 2 ≤ #(G.neighborFinset v ∩ S)) (x : Fin n) (hx : x ∈ S) (r : ℕ) :
    #{v | G.dist x v ≤ r+1} + 6 + #(G.neighborFinset x ∩ S)*(r*2) ≤
      2 * #S + 3 * 2^(r+1) := by
  let F := fun v => G.neighborFinset v \ S
  let T := S ∪ S.biUnion F
  have small (v : Fin n) (hv : v ∈ S) : #(F v) ≤ 1 := by
    have c := card_sdiff_add_card_inter (G.neighborFinset v) S
    rw [card_neighborFinset_eq_degree, h.2] at c
    have := d v hv
    unfold F
    omega
  have sz : #T ≤ 2 * #S := by
    have a := card_union_le S (S.biUnion F)
    have b : #(S.biUnion F) ≤ ∑ y ∈ S, #(F y) := card_biUnion_le
    have c := sum_le_sum small
    rw [sum_const, smul_eq_mul, mul_one] at c
    unfold T
    omega
  have eq (v : Fin n) (hv : v ∈ S) : #(G.neighborFinset v ∩ T) = 3 := by
    have sub : G.neighborFinset v ⊆ T := by
      intro y hy
      by_cases t : y ∈ S
      · exact mem_union_left _ t
      exact mem_union_right _ (mem_biUnion.mpr ⟨v, hv, mem_sdiff.mpr ⟨hy,t⟩⟩)
    rw [inter_eq_left.mpr sub, card_neighborFinset_eq_degree, h.2]
  have a := dense_growth h S T 2 d (fun y hy => (eq y hy).ge) x (mem_union_left _ hx) r
  rw [eq x hx] at a
  omega

lemma four_cost (h : ConnCubic G)
    (budget : (∑ x, ((10 - #{z | G.dist x z ≤ 2}) + (22 - #{z | G.dist x z ≤ 3}) +
      (46 - #{z | G.dist x z ≤ 4}))) ≤ 40)
    (x : Fin n) : 4*(22 - #{v | G.dist x v ≤ 3}) ≤ (46 - #{v | G.dist x v ≤ 4}) := by
  by_cases lo : #{v | G.dist x v ≤ 3} < 22
  · obtain ⟨S,hx,hs,d⟩ := loss_at_six h budget x lo
    have a := expand_core h S d x hx 3
    have b := d x hx
    have c := three_loss h budget x
    norm_num at a
    omega
  omega

lemma inner_two (h : ConnCubic G) (lo : ∀ v, 21 ≤ #{u | G.dist v u ≤ 3})
    (S : Finset (Fin n)) (sz : #S ≤ 8) (d : ∀ v ∈ S, 2 ≤ #(G.neighborFinset v ∩ S))
    (x : Fin n) (hx : x ∈ S) : #(G.neighborFinset x ∩ S) = 2 := by
  have a := core_bound h S d x hx 2
  have b := d x hx
  have c := lo x
  norm_num at a
  omega

lemma outer_one (h : ConnCubic G) (lo : ∀ v, 21 ≤ #{u | G.dist v u ≤ 3})
    (S : Finset (Fin n)) (sz : #S ≤ 7) (d : ∀ v ∈ S, 2 ≤ #(G.neighborFinset v ∩ S))
    (x : Fin n) (hx : x ∉ S) : #(G.neighborFinset x ∩ S) ≤ 1 := by
  by_contra! big
  let T := insert x S
  have c : #T ≤ 8 := (card_insert_le _ _).trans (by omega)
  have sub (y : Fin n) : G.neighborFinset y ∩ S ⊆ G.neighborFinset y ∩ T :=
    inter_subset_inter (Subset.refl _) (subset_insert _ _)
  have dt (y : Fin n) (hy : y ∈ T) : 2 ≤ #(G.neighborFinset y ∩ T) := by
    refine le_trans ?_ (card_le_card (sub y))
    rcases mem_insert.mp hy with rfl | hy
    · exact big
    exact d y hy
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < #(G.neighborFinset x ∩ S) by omega)
  obtain ⟨ny,sy⟩ := mem_inter.mp hy
  have eq := inner_two h lo T c dt y (mem_insert_of_mem sy)
  have edge := (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp ny).symm
  have lt : #(G.neighborFinset y ∩ S) < #(G.neighborFinset y ∩ T) := by
    refine card_lt_card ⟨sub y, fun bad => hx ?_⟩
    exact (mem_inter.mp (bad (mem_inter.mpr ⟨edge,mem_insert_self _ _⟩))).2
  have := d y sy
  omega

/- Reverse the incidence sum. The internal edges account for only twice
the mass on S. The remaining demand must be paid outside S. -/
lemma boundary_demand (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (q : Fin n → ℕ)
    (dx : ∀ v ∈ S, 2*q v + 1 ≤ ∑ y ∈ G.neighborFinset v, q y)
    (deg : ∀ v ∈ S, #(G.neighborFinset v ∩ S) = 2)
    (c : ℕ) (outer : ∀ v ∉ S, #(G.neighborFinset v ∩ S) ≤ c) :
    #S + c * (∑ y ∈ S, q y) ≤ c * ∑ y, q y := by
  have a := sum_le_sum dx
  rw [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, mul_one] at a
  have b := reverse_edges G S univ q
  simp only [univ_inter] at b
  have point (y : Fin n) : #(S ∩ G.neighborFinset y)*q y + (if y ∈ S then c*q y else 0) ≤
      c*q y + (if y ∈ S then 2*q y else 0) := by
    rw [inter_comm]
    by_cases hy : y ∈ S
    · rw [if_pos hy, if_pos hy, deg y hy, add_comm]
    simp only [if_neg hy, add_zero]
    exact Nat.mul_le_mul_right _ (outer y hy)
  have d := sum_le_sum (s:=univ) fun y _ => point y
  simp only [sum_add_distrib, sum_ite_mem, univ_inter, ← mul_sum] at d
  omega

lemma six_budget (h : ConnCubic G)
    (budget : (∑ x, ((10 - #{z | G.dist x z ≤ 2}) + (22 - #{z | G.dist x z ≤ 3}) +
      (46 - #{z | G.dist x z ≤ 4}))) ≤ 40) :
    let S := univ.filter fun x => #{z | G.dist x z ≤ 3} < 22
    (#S = 0 ∨ #S = 6) ∧
    (∀ v ∈ S, #(G.neighborFinset v ∩ S) = 2) ∧
    (∀ v ∉ S, #(G.neighborFinset v ∩ S) ≤ 1) ∧
    5 * #S ≤ ∑ y, (46 - #{z | G.dist y z ≤ 4}) := by
  intro S
  let p := fun y => 22 - #{z | G.dist y z ≤ 3}
  let q := fun y => 46 - #{z | G.dist y z ≤ 4}
  have he (v : Fin n) : v ∈ S ↔ p v > 0 := by simp [S, p]
  have le (v : Fin n) : p v ≤ 1 := by
    have := three_loss h budget v
    unfold p
    omega
  have spread (v : Fin n) : 2*p v ≤ ∑ y ∈ G.neighborFinset v, p y :=
    (Nat.le_add_right _ _).trans (spread_loss h v 1)
  have dense := surround G S p he spread le
  have cnt := positive_size S p he
  have cap : (∑ y, p y) + (∑ y, q y) ≤ 40 := by
    simp only [sum_add_distrib] at budget
    unfold p q
    omega
  have inside : 4 * #S ≤ ∑ y ∈ S, q y := by
    have a : ∑ _y ∈ S, 4 ≤ ∑ y ∈ S, q y := by
      refine sum_le_sum fun v hv => ?_
      have b : 4*p v ≤ q v := four_cost h budget v
      have := (he v).mp hv
      omega
    rw [sum_const, smul_eq_mul, mul_comm] at a
    exact a
  have ub : ∑ y ∈ S, q y ≤ ∑ y, q y := sum_le_sum_of_subset (subset_univ _)
  have two := inner_two h (three_loss h budget) S (by omega) dense
  have dx (v : Fin n) (hv : v ∈ S) : 2*q v + 1 ≤ ∑ y ∈ G.neighborFinset v, q y :=
    (Nat.add_le_add_left ((he v).mp hv) _).trans (deficit_spread h v)
  have crude := boundary_demand G S q dx two 3 (by
    intro v _
    exact (card_le_card inter_subset_left).trans_eq
      ((G.card_neighborFinset_eq_degree v).trans (h.2 v)))
  have one := outer_one h (three_loss h budget) S (by omega) dense
  have cost := boundary_demand G S q dx two 1 one
  have paid : 5 * #S ≤ ∑ y, q y := by omega
  refine ⟨?_,two,one,paid⟩
  by_cases emp : #S = 0
  · exact Or.inl emp
  right
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero emp)
  have lb := core_bound h S dense x hx 2
  have a := three_loss h budget x
  have b := dense x hx
  norm_num at lb
  omega

lemma exact_budget (h : ConnCubic G) :
    n*(n*5) +
      (∑ x, ((10 - #{z | G.dist x z ≤ 2}) + (22 - #{z | G.dist x z ≤ 3}) +
        (46 - #{z | G.dist x z ≤ 4}))) +
      (∑ x, ∑ z, (G.dist x z - 5)) = 2*wiener G + n*83 := by
  have row (x : Fin n) : (∑ k ∈ range 5, #{v | G.dist x v ≤ k}) +
      ((10 - #{z | G.dist x z ≤ 2}) + (22 - #{z | G.dist x z ≤ 3}) +
        (46 - #{z | G.dist x z ≤ 4})) = 83 := by
    have a : (univ.filter fun z => G.dist x z ≤ 0) = {x} := by
      ext y
      simp [h.1.dist_eq_zero_iff, eq_comm]
    have b := four h x
    have c := ball_cap h x 2
    have d := ball_cap h x 3
    have e := ball_cap h x 4
    simp only [sum_range_succ, sum_range_zero, zero_add, a, card_singleton]
    norm_num at c d e
    omega
  have eq := sum_congr (s₁ := univ) rfl fun x _ => row x
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at eq
  have hl := layers G 5
  rw [twice_dist] at hl
  omega

lemma no_six (h : ConnCubic G)
    (budget : (∑ x, ((10 - #{z | G.dist x z ≤ 2}) + (22 - #{z | G.dist x z ≤ 3}) +
      (46 - #{z | G.dist x z ≤ 4}))) < 36) :
    ∀ x, #{z | G.dist x z ≤ 3} = 22 := by
  have b := six_budget h (by omega)
  dsimp only at b
  have a := positive_size (univ.filter fun x => #{z | G.dist x z ≤ 3} < 22)
    (fun x => 22 - #{z | G.dist x z ≤ 3}) (by intro x; simp)
  simp only [sum_add_distrib] at budget
  intro x
  have le : #{z | G.dist x z ≤ 3} ≤ 22 := Nat.le_sub_of_add_le (ball_cap h x 3)
  by_contra bad
  have m : 0 < #{u | #{z | G.dist u z ≤ 3} < 22} := card_pos.mpr
    ⟨x,mem_filter.mpr ⟨mem_univ _, by omega⟩⟩
  omega

lemma cycle_bound (h : ConnCubic G) (r lo : ℕ)
    (full : ∀ x, lo ≤ #{v | G.dist x v ≤ r+1})
    {x : Fin n} {p : G.Walk x x} (hp : p.IsCycle) :
    lo + 3 + 2*(r+1) ≤ p.length + 3*2^(r+1) := by
  obtain ⟨eq,d⟩ := cycle_dense hp
  have hx := List.mem_toFinset.mpr p.start_mem_support
  have a := core_bound h _ d x hx r
  have b := Nat.mul_le_mul_right (r+1) (d x hx)
  have := full x
  omega

lemma six_or_full (h : ConnCubic G)
    (cap : (∑ x, ((10 - #{z | G.dist x z ≤ 2}) + (22 - #{z | G.dist x z ≤ 3}) +
      (46 - #{z | G.dist x z ≤ 4}))) ≤ 40) :
    (∀ x, #{z | G.dist x z ≤ 3} = 22) ∨
    (∃ x, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 6 ∧
      p.support.toFinset = univ.filter fun y => #{z | G.dist y z ≤ 3} < 22) := by
  by_cases good : ∀ x, #{z | G.dist x z ≤ 3} = 22
  · exact Or.inl good
  push Not at good
  obtain ⟨x,hx⟩ := good
  have a : #{z | G.dist x z ≤ 3} ≤ 22 := Nat.le_sub_of_add_le (ball_cap h x 3)
  obtain ⟨p,hp,hi⟩ := cycle_of_loss h x 1
    (fun y _ => congrArg (· + 2) (full_two h cap y)) (by norm_num; omega)
  have b := cycle_bound h 2 21 (three_loss h cap) hp
  norm_num at b hi
  have eq : p.length = 6 := by omega
  obtain ⟨sz,d⟩ := cycle_dense hp
  refine Or.inr ⟨x,p,hp,eq,eq_of_subset_of_card_le ?_ ?_⟩
  · intro y hy
    have t := core_bound h _ d y hy 2
    have l := d y hy
    norm_num at t
    exact mem_filter.mpr ⟨mem_univ _, by omega⟩
  · have t := (six_budget h cap).1
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/415b774cdccb28b0e79bff8afddc989ea1931800/reductions/LovaszConjecture.lovasz_conjecture.variants.dense.R2.lean#L3165-L3179 (via LTS Wiki)
theorem sum_remove_row_column {V : Type*} [Fintype V] [DecidableEq V]
    (a : V → V → ℕ) (symm : ∀ x y, a x y=a y x) (v : V) (loop : a v v=0) :
    (∑ i, ∑ j, a i j) =
      (∑ i ∈ univ.erase v, ∑ j ∈ univ.erase v, a i j) + 2*(∑ j, a v j) := by
  classical
  let U := univ.erase v
  have split (f : V → ℕ) : (∑ j,f j) = (∑ j∈U,f j)+f v := (sum_erase_add _ _ (mem_univ _)).symm
  have col : (∑ i∈U,a i v) = ∑ j,a v j := by
    rw [split (a v),loop,add_zero]
    exact sum_congr rfl (fun i _ => symm i v)
  calc
    _ = (∑ i∈U, ∑ j, a i j)+(∑ j,a v j) := split _
    _ = (∑ i∈U, ((∑ j∈U,a i j)+a i v)) + (∑ j,a v j) := by
      exact congrArg (· + (∑ j,a v j)) (sum_congr rfl (fun i _ => split (a i)))
    _ = _ := by rw [sum_add_distrib,col]; dsimp [U]; omega

/- Each of the two endpoints charges one unit to the closed neighborhood
of the other. At the diametral pair both directions contribute. -/
lemma reserve (h : ConnCubic G) {a b : Fin n} (far : G.dist a b = 7) :
    ∃ R : Fin n → Fin n → ℕ, (∀ x y, R x y = R y x) ∧ (∀ x, R x x = 0) ∧
      (∑ x, ∑ y, R x y) + 16 = ∑ x, ∑ y, (G.dist x y - 5) ∧
      ∀ x y, R x y +
        ((if x = a then (if G.dist b y ≤ 1 then 1 else 0) else 0) +
         (if x = b then (if G.dist a y ≤ 1 then 1 else 0) else 0)) +
        ((if y = a then (if G.dist b x ≤ 1 then 1 else 0) else 0) +
         (if y = b then (if G.dist a x ≤ 1 then 1 else 0) else 0)) =
        G.dist x y - 5 := by
  let c := fun x y =>
    (if x = a then (if G.dist b y ≤ 1 then 1 else 0) else 0) +
    (if x = b then (if G.dist a y ≤ 1 then 1 else 0) else 0)
  let R := fun x y => (G.dist x y - 5) - (c x y + c y x)
  have ne : a ≠ b := by rintro rfl; simp at far
  have rev : G.dist b a = 7 := G.dist_comm.trans far
  have le (x y : Fin n) : c x y ≤ 1 ∧ (0 < c x y → 6 ≤ G.dist x y) := by
    unfold c
    by_cases xa : x = a
    · subst x
      rw [if_pos (rfl : a = a), if_neg ne, add_zero]
      have u := h.1.dist_triangle (u:=a) (v:=y) (w:=b)
      rw [SimpleGraph.dist_comm (u:=y) (v:=b)] at u
      split <;> omega
    by_cases xb : x = b
    · subst x
      rw [if_neg ne.symm, if_pos (rfl : b = b), zero_add]
      have u := h.1.dist_triangle (u:=b) (v:=y) (w:=a)
      rw [SimpleGraph.dist_comm (u:=y) (v:=a)] at u
      split <;> omega
    simp [xa,xb]
  have diag (x : Fin n) : c x x = 0 := by
    by_cases xa : x = a
    · subst x; simp [c,rev,ne]
    by_cases xb : x = b
    · subst x; simp [c,far,ne.symm]
    simp [c,xa,xb]
  have enough (x y : Fin n) : c x y + c y x ≤ G.dist x y - 5 := by
    by_cases xy : x = y
    · subst y; simp [diag]
    have u := le x y
    have v := le y x
    rw [SimpleGraph.dist_comm (u:=y) (v:=x)] at v
    by_cases z : c x y = 0 ∨ c y x = 0
    · omega
    have ends (s t : Fin n) (p : c s t ≠ 0) : s = a ∨ s = b := by
      by_contra! bad
      exact p (by simp [c,bad.1,bad.2])
    have c1 := ends x y (not_or.mp z).1
    have c2 := ends y x (not_or.mp z).2
    have tt : G.dist x y = 7 := by
      rcases c1 with rfl | rfl <;> rcases c2 with rfl | rfl <;> first | contradiction | assumption
    omega
  have eq (x y : Fin n) : R x y + c x y + c y x = G.dist x y - 5 := by
    rw [add_assoc]
    exact Nat.sub_add_cancel (enough x y)
  refine ⟨R,?_,?_,?_,eq⟩
  · intro x y
    unfold R
    rw [SimpleGraph.dist_comm, add_comm (c x y)]
  · intro x; simp [R]
  · have count : (∑ x, ∑ y, c x y) = 8 := by
      rw [sum_comm]
      simp [c, sum_add_distrib, four h]
    have a1 := sum_congr (s₁:=univ) rfl fun x _ =>
      sum_congr (s₁:=univ) rfl fun y _ => eq x y
    simp only [sum_add_distrib] at a1
    rw [sum_comm (f:=fun x y => c y x), count] at a1
    omega

lemma endpoint_cost (h : ConnCubic G) {x y : Fin n} (far : 7 ≤ G.dist x y) :
    5 ≤ ∑ z, (G.dist x z - 5) := by
  have m : (∑ _z ∈ G.neighborFinset y, 1 : ℕ) ≤
      ∑ z ∈ G.neighborFinset y, (G.dist x z - 5) := by
    refine sum_le_sum fun z hz => ?_
    have t := adjacent_levels h.1 x ((G.mem_neighborFinset _ _).mp hz)
    omega
  rw [sum_const,card_neighborFinset_eq_degree, h.2, smul_eq_mul] at m
  have b := star_sum G (fun z => G.dist x z - 5) y
  omega

lemma reserve_rows (h : ConnCubic G) {a b : Fin n} (far : G.dist a b = 7) :
    ∃ f : Fin n → ℕ,
      (∑ x, f x) + 16 = ∑ x, ∑ y, (G.dist x y - 5) ∧
      (∀ x, 2*f x ≤ ∑ y, f y) ∧
      (∀ x, x ≠ a → x ≠ b → (∑ y, (G.dist x y - 5)) ≤ f x + 1) ∧
      (∀ x, f x = 0 → ∀ y, 6 ≤ G.dist x y →
        (x = a ∧ G.dist b y ≤ 1) ∨ (x = b ∧ G.dist a y ≤ 1) ∨
        (y = a ∧ G.dist b x ≤ 1) ∨ (y = b ∧ G.dist a x ≤ 1)) := by
  obtain ⟨R,sym,diag,total,row⟩ := reserve h far
  refine ⟨fun x => ∑ y, R x y,total,?_,?_,?_⟩
  · intro x
    exact (Nat.le_add_left _ _).trans_eq (sum_remove_row_column R sym x (diag x)).symm
  · intro x ha hb
    change (∑ y, (G.dist x y - 5)) ≤ (∑ y, R x y) + 1
    have m := sum_congr (s₁:=univ) rfl fun y _ => row x y
    simp only [if_neg ha, if_neg hb, add_zero, sum_add_distrib,
      sum_ite_eq', mem_univ, if_true] at m
    have t := h.1.dist_triangle (u:=a) (v:=x) (w:=b)
    rw [SimpleGraph.dist_comm (u:=x) (v:=b)] at t
    by_cases near : G.dist b x ≤ 1
    · rw [if_pos near, if_neg (show ¬ G.dist a x ≤ 1 by omega)] at m
      omega
    rw [if_neg near] at m
    split at m <;> omega
  · intro x hx y hy
    change (∑ y, R x y) = 0 at hx
    have low : R x y ≤ ∑ z, R x z := single_le_sum (f:=R x) (by intros; omega) (mem_univ y)
    have t := row x y
    by_contra! none
    rcases none with ⟨e1,e2,e3,e4⟩
    have off (z w v u : Fin n) (p : z = w → 1 < G.dist v u) :
        (if z = w then (if G.dist v u ≤ 1 then 1 else 0) else 0) = 0 := by
      split
      · rename_i he
        exact if_neg (not_le_of_gt (p he))
      rfl
    rw [off x a b y e1, off x b a y e2, off y a b x e3, off y b a x e4] at t
    omega

lemma unique_far (h : ConnCubic G) {a b : Fin n} (far : G.dist a b = 7)
    (tail : (∑ x, ∑ y, (G.dist x y - 5)) < 24) {u v : Fin n}
    (huv : 7 ≤ G.dist u v) : (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
  obtain ⟨f,eq,small,cost,_⟩ := reserve_rows h far
  have only (x y : Fin n) (xy : 7 ≤ G.dist x y) : x = a ∨ x = b := by
    by_contra! no
    have s := small x
    have c := cost x no.1 no.2
    have t := endpoint_cost h xy
    omega
  have ne : u ≠ v := by rintro rfl; simp at huv
  have e := only u v huv
  have d := only v u (by rw [SimpleGraph.dist_comm]; exact huv)
  grind

lemma arm_prefix {x : Fin n} {p : G.Walk x x} (hp : p.IsCycle) {i : ℕ}
    (lo : 1 ≤ i) (hi : i < p.length) :
    ∃ q : G.Walk p.snd (p.getVert i), q.length + 1 = i ∧ x ∉ q.support := by
  have path : (p.take i).IsPath :=
    Walk.IsPath.take_of_take (p:=p) (k:=p.length - 1) hp.isPath_dropLast (by omega)
  cases i with
  | zero => omega
  | succ j =>
    cases p with
    | nil => simp at hi
    | cons e q =>
      change (Walk.cons e (q.take j)).IsPath at path
      rw [Walk.snd_cons, Walk.getVert_cons_succ]
      refine ⟨q.take j, ?_, ((Walk.cons_isPath_iff _ _).mp path).2⟩
      rw [Walk.length_cons] at hi
      rw [Walk.take_length, inf_eq_left.mpr (by omega)]

lemma cycle_opposite (h : ConnCubic G) {x : Fin n} {p : G.Walk x x} (hp : p.IsCycle)
    (hi : p.length ≤ 8) (full : #{v | G.dist x v ≤ 3} = 22) :
    3 ≤ G.dist x (p.getVert 4) ∧
      2 ≤ #{u ∈ G.neighborFinset x | G.dist u (p.getVert 4) ≤ 3} := by
  have long {c : G.Walk x x} (hc : c.IsCycle) : 7 ≤ c.length := by
    obtain ⟨sz,d⟩ := cycle_dense hc
    have hx := List.mem_toFinset.mpr c.start_mem_support
    have a := core_bound h _ d x hx 2
    have b := d x hx
    norm_num at a
    omega
  have lb := long hp
  obtain ⟨q,ql,qn⟩ := arm_prefix hp (i:=4) (by decide) (by omega)
  have back : ∃ t : G.Walk p.penultimate (p.getVert 4), t.length ≤ 3 ∧ x ∉ t.support := by
    have a := arm_prefix hp.reverse (i:=p.length - 4) (by omega) (by rw [Walk.length_reverse]; omega)
    rw [Walk.snd_reverse, Walk.getVert_reverse, show p.length - (p.length - 4) = 4 by omega] at a
    obtain ⟨t,tl,tn⟩ := a
    exact ⟨t,by omega,tn⟩
  obtain ⟨t,tl,tn⟩ := back
  let y := p.getVert 4
  have av : G.Adj x p.penultimate := by
    rw [← Walk.snd_reverse]
    exact Walk.adj_snd hp.reverse.not_nil
  have au : G.Adj x p.snd := Walk.adj_snd hp.not_nil
  have ne := hp.snd_ne_penultimate
  refine ⟨?_,one_lt_card.mpr ⟨p.snd, mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr au,
      (dist_le q).trans (by omega)⟩,p.penultimate,mem_filter.mpr
        ⟨(G.mem_neighborFinset _ _).mpr av,(dist_le t).trans tl⟩,ne⟩⟩
  by_contra! close
  change G.dist x y < 3 at close
  have nz : G.dist x y ≠ 0 := by
    intro zero
    have eq := h.1.dist_eq_zero_iff.mp zero
    exact qn ((congrArg (fun w => w ∈ q.support) eq).mpr q.end_mem_support)
  obtain ⟨u,e,du⟩ := predecessor h.1 y x (k:=G.dist x y - 1)
    (by rw [SimpleGraph.dist_comm]; omega)
  rw [SimpleGraph.dist_comm] at du
  obtain ⟨a,la⟩ := h.1.exists_walk_length_eq_dist u y
  have an : x ∉ a.support := by
    intro inA
    obtain ⟨c,d,eq⟩ := Walk.mem_support_iff_exists_append.mp inA
    rw [eq, Walk.length_append] at la
    have ac := dist_le c
    have ad := dist_le d
    omega
  by_cases first : p.snd = u
  · obtain ⟨c,hc,s⟩ := cycle_avoiding av e (by rw [← first]; exact ne.symm) t a tn an
    have := long hc
    omega
  obtain ⟨c,hc,s⟩ := cycle_avoiding au e first q a qn an
  have := long hc
  omega

lemma cycle_meeting (h : ConnCubic G) {x : Fin n} {p : G.Walk x x} (hp : p.IsCycle)
    (hi : p.length ≤ 8) (full : #{v | G.dist x v ≤ 3} = 22) :
    ∃ y, 3 ≤ G.dist x y ∧ 2 ≤ #{u ∈ G.neighborFinset x | G.dist u y ≤ 3} := by
  exact ⟨_, cycle_opposite h hp hi full⟩



/- A missing vertex in a neighbor's ball and a choice of two first
steps are separate costs. Here each cost is paid at the next radius. -/
set_option maxHeartbeats 500000 in
lemma route_cost (h : ConnCubic G) (x : Fin n) (full : #{v | G.dist x v ≤ 2} = 10) :
    let t := ∑ u ∈ G.neighborFinset x, (22 - #{v | G.dist u v ≤ 3})
    let q := 46 - #{v | G.dist x v ≤ 4}
    ∃ w : Fin n → ℕ, t + (∑ y, w y) = q ∧ ∀ y,
      (0 < w y ↔ 3 ≤ G.dist x y ∧ 2 ≤ #{u ∈ G.neighborFinset x | G.dist u y ≤ 3}) ∧
      (3 ≤ G.dist x y → #{u ∈ G.neighborFinset x | G.dist u y ≤ 3} ≤ w y + 1) := by
  intro t q
  let N := G.neighborFinset x
  let f := fun y => #(N.filter fun u => G.dist u y ≤ 3)
  let g := fun y => (if G.dist x y ≤ 2 then 2 else 0) + (if G.dist x y ≤ 4 then 1 else 0)
  have sz : #N = 3 := (G.card_neighborFinset_eq_degree x).trans (h.2 x)
  have sf : (∑ y, f y) + t = 66 := by
    have cnt : (∑ y, f y) = ∑ u ∈ N, #{y | G.dist u y ≤ 3} := by
      simp only [f, card_filter]
      rw [sum_comm]
    have m := sum_congr (s₁:=N) rfl fun u _ => Nat.add_sub_of_le
      (show #{y | G.dist u y ≤ 3} ≤ 22 from Nat.le_sub_of_add_le (ball_cap h u 3))
    rw [sum_add_distrib, sum_const, sz, smul_eq_mul] at m
    rw [cnt]
    exact m
  have sg : (∑ y, g y) + q = 66 := by
    have cap : #{z | G.dist x z ≤ 4} ≤ 46 := Nat.le_sub_of_add_le (ball_cap h x 4)
    unfold g q
    rw [sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const, smul_eq_mul,
      smul_eq_mul, full]
    omega
  have lower (y : Fin n) (_ : y ∈ univ) : g y ≤ f y := by
    unfold g f
    by_cases low : G.dist x y ≤ 2
    · have eq : N.filter (fun u => G.dist u y ≤ 3) = N := by
        refine filter_true_of_mem ?_
        intro u hu
        have a := h.1.dist_triangle (u:=u) (v:=x) (w:=y)
        rw [dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset _ _).mp hu).symm] at a
        omega
      rw [if_pos low, if_pos (by omega), eq, sz]
    rw [if_neg low, zero_add]
    split
    · rename_i hi
      obtain ⟨u,e,l⟩ := predecessor h.1 y x (k:=G.dist x y - 1)
        (by rw [SimpleGraph.dist_comm]; omega)
      rw [SimpleGraph.dist_comm] at l
      exact card_pos.mpr ⟨u,mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr e, by omega⟩⟩
    exact Nat.zero_le _
  refine ⟨fun y => f y - g y, ?_, ?_⟩
  · change t + (∑ y, (f y - g y)) = q
    have e := sum_congr (s₁:=univ) rfl fun y hy => Nat.sub_add_cancel (lower y hy)
    rw [sum_add_distrib] at e
    change (∑ y, (f y - g y)) + (∑ y,g y) = ∑ y,f y at e
    omega
  · intro y
    have hi : f y ≤ 3 := (card_le_card (filter_subset _ _)).trans_eq sz
    have cross : 4 < G.dist x y → f y = 0 := by
      intro big
      by_contra! nonzero
      obtain ⟨u,hu⟩ := card_pos.mp (Nat.pos_of_ne_zero nonzero)
      obtain ⟨e,d⟩ := mem_filter.mp hu
      have a := h.1.dist_triangle (u:=x) (v:=u) (w:=y)
      rw [dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset _ _).mp e)] at a
      omega
    change (0 < f y - g y ↔ 3 ≤ G.dist x y ∧ 2 ≤ f y) ∧
      (3 ≤ G.dist x y → f y ≤ f y - g y + 1)
    unfold g
    split_ifs <;> omega

lemma route_surplus (h : ConnCubic G) (x : Fin n) (full : #{v | G.dist x v ≤ 2} = 10) :
    let t := ∑ u ∈ G.neighborFinset x, (22 - #{v | G.dist u v ≤ 3})
    let q := 46 - #{v | G.dist x v ≤ 4}
    t ≤ q ∧ (t < q ↔
      ∃ y, 3 ≤ G.dist x y ∧ 2 ≤ #{u ∈ G.neighborFinset x | G.dist u y ≤ 3}) := by
  intro t q
  obtain ⟨w,total,spec⟩ := route_cost h x full
  change t + (∑ y,w y) = q at total
  refine ⟨by omega, ?_, ?_⟩
  · intro lt
    by_contra! bad
    have a : ∑ y,w y = 0 := by
      refine sum_eq_zero fun y _ => ?_
      by_contra! ne
      obtain ⟨e,k⟩ := (spec y).1.mp (Nat.pos_of_ne_zero ne)
      exact (bad y e).not_ge k
    omega
  · rintro ⟨y,dy,high⟩
    have m := (spec y).1.mpr ⟨dy,high⟩
    have a : w y ≤ ∑ z,w z := single_le_sum (f:=w) (by intros; omega) (mem_univ y)
    omega

lemma branching_even (h : ConnCubic G) (T : Finset (Fin n))
    (d : ∀ v ∈ T, 2 ≤ #(G.neighborFinset v ∩ T)) :
    Even #{v ∈ T | #(G.neighborFinset v ∩ T) = 3} := by
  let e := fun x y => if G.Adj x y ∧ x < y then 1 else 0
  have eq (x : Fin n) (hx : x ∈ T) :
      2 + (if #(G.neighborFinset x ∩ T) = 3 then 1 else 0) =
        ∑ y ∈ T, (e x y + e y x) := by
    have lo := d x hx
    have hi : #(G.neighborFinset x ∩ T) ≤ 3 := (card_le_card inter_subset_left).trans_eq
      ((G.card_neighborFinset_eq_degree _).trans (h.2 x))
    have t : G.neighborFinset x ∩ T = T.filter (G.Adj x) := by ext; simp [and_comm]
    calc
      _ = #(G.neighborFinset x ∩ T) := by split <;> omega
      _ = _ := by
        rw [t,card_filter]
        refine sum_congr rfl fun y _ => ?_
        unfold e
        rw [G.adj_comm y x]
        rcases lt_trichotomy x y with lt|rfl|gt
        · simp [lt,lt.not_gt]
        · simp
        · simp [gt,gt.not_gt]
  have a := sum_congr (s₁:=T) rfl eq
  simp only [sum_add_distrib] at a
  rw [← sum_filter,sum_const,sum_const, smul_eq_mul, smul_eq_mul, mul_one,
    sum_comm (f:=fun x y => e y x)] at a
  exact ⟨(∑ x ∈ T, ∑ y ∈ T, e x y) - #T,by omega⟩

lemma isolated_core (h : ConnCubic G) (lo : ∀ v, 21 ≤ #{u | G.dist v u ≤ 3})
    (S T : Finset (Fin n)) (sub : S ⊆ T) (size : #S = 6) (sz : #T ≤ 10)
    (d : ∀ v ∈ S, 2 ≤ #(G.neighborFinset v ∩ S))
    (e : ∀ v ∈ T, 2 ≤ #(G.neighborFinset v ∩ T))
    (mass : (∑ y ∈ T, (46 - #{z | G.dist y z ≤ 4})) ≤ #T + 22) : T = S := by
  have lb := branching_cost h T e
  have weak : #T * #T ≤ 10 * #T := Nat.mul_le_mul_right _ sz
  obtain ⟨k,hk⟩ := branching_even h T e
  have no : #{v ∈ T | #(G.neighborFinset v ∩ T) = 3} = 0 := by omega
  have eq (x : Fin n) (hx : x ∈ S) : G.neighborFinset x ∩ T = G.neighborFinset x ∩ S := by
    have le : #(G.neighborFinset x ∩ T) ≤ 3 := (card_le_card inter_subset_left).trans_eq
      ((G.card_neighborFinset_eq_degree _).trans (h.2 x))
    have ne : #(G.neighborFinset x ∩ T) ≠ 3 := by
      intro he
      have yes : x ∈ T.filter (fun v => #(G.neighborFinset v ∩ T) = 3) := mem_filter.mpr ⟨sub hx,he⟩
      rw [card_eq_zero.mp no] at yes
      simp at yes
    have hi := d x hx
    exact (eq_of_subset_of_card_le (inter_subset_inter (Subset.refl _) sub) (by omega)).symm
  let U := T \ S
  have small : #U ≤ 4 := by unfold U; rw [card_sdiff_of_subset sub]; omega
  have dense (x : Fin n) (hx : x ∈ U) : 2 ≤ #(G.neighborFinset x ∩ U) := by
    obtain ⟨xt,xs⟩ := mem_sdiff.mp hx
    refine (e x xt).trans (card_le_card ?_)
    intro y hy
    obtain ⟨a,yt⟩ := mem_inter.mp hy
    refine mem_inter.mpr ⟨a,mem_sdiff.mpr ⟨yt,fun ys => xs ?_⟩⟩
    have b : x ∈ G.neighborFinset y ∩ T := mem_inter.mpr
      ⟨(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp a).symm,xt⟩
    rw [eq y ys] at b
    exact (mem_inter.mp b).2
  apply Subset.antisymm _ sub
  intro x hx
  by_contra bad
  have xu : x ∈ U := mem_sdiff.mpr ⟨hx,bad⟩
  have t := core_bound h U dense x xu 2
  have p := lo x
  have q := dense x xu
  norm_num at t
  omega

lemma neighbors_total (h : ConnCubic G) (f : Fin n → ℕ) :
    (∑ v, ∑ u ∈ G.neighborFinset v, f u) = 3 * ∑ v, f v := by
  have ht := reverse_edges G univ univ f
  simp only [univ_inter,card_neighborFinset_eq_degree,h.2,← mul_sum] at ht
  exact ht

lemma tiny_mass (h : ConnCubic G) (lo : ∀ v, 21 ≤ #{u | G.dist v u ≤ 3}) (f : Fin n → ℕ)
    (small : (∑ x, f x) ≤ 4)
    (sp : ∀ x, 2*f x ≤ ∑ y ∈ G.neighborFinset x, f y) :
    ∀ x, f x = 0 := by
  let U := univ.filter fun v => f v > 0
  have he (x : Fin n) : x ∈ U ↔ f x > 0 := by simp [U]
  have one (x : Fin n) : f x ≤ 1 := by
    have a := star_sum G f x
    have b := sp x
    omega
  have dense := surround G U f he sp one
  have ub := (positive_size U f he).trans small
  intro x
  by_contra! nonzero
  have hx := (he x).mpr (Nat.pos_of_ne_zero nonzero)
  have a := core_bound h U dense x hx 2
  have b := lo x
  have c := dense x hx
  norm_num at a
  omega

/- If a six-cycle is present the whole shortfall is determined.
It costs 5 at each of six vertices and 1 at each exterior neighbor. -/
set_option maxHeartbeats 1300000 in
lemma rigid_six (h : ConnCubic G)
    (budget : (∑ x, ((10 - #{z | G.dist x z ≤ 2}) + (22 - #{z | G.dist x z ≤ 3}) +
      (46 - #{z | G.dist x z ≤ 4}))) ≤ 40)
    (size : #{x | #{z | G.dist x z ≤ 3} < 22} = 6) :
    ∀ x, (46 - #{z | G.dist x z ≤ 4}) = 2 * (22 - #{z | G.dist x z ≤ 3}) +
      ∑ y ∈ G.neighborFinset x, (22 - #{z | G.dist y z ≤ 3}) := by
  let S := univ.filter fun x => #{z | G.dist x z ≤ 3} < 22
  let p := fun x => 22 - #{z | G.dist x z ≤ 3}
  let q := fun x => 46 - #{z | G.dist x z ≤ 4}
  let t := fun x => ∑ y ∈ G.neighborFinset x, p y
  let g := fun x => q x - (2 * p x + t x)
  let T := univ.filter fun x => t x < q x
  change #S = 6 at size
  have lo := three_loss h budget
  have full := full_two h budget
  obtain ⟨_,hd,ho,_⟩ := six_budget h budget
  change ∀ v ∈ S, #(G.neighborFinset v ∩ S) = 2 at hd
  change ∀ v ∉ S, #(G.neighborFinset v ∩ S) ≤ 1 at ho
  have cost (x : Fin n) : 4 * p x ≤ q x := four_cost h budget x
  have marks (v : Fin n) : p v = if v ∈ S then 1 else 0 := by
    have := lo v
    simp only [p,S,mem_filter,mem_univ,true_and]
    split <;> omega
  have neighbors (v : Fin n) : t v = #(G.neighborFinset v ∩ S) := by
    unfold t
    simp_rw [marks]
    rw [sum_ite_mem, sum_const, smul_eq_mul,mul_one]
  have ns (v : Fin n) (hv : v ∈ S) : p v = 1 ∧ t v = 2 := by
    rw [marks,if_pos hv,neighbors,hd _ hv]
    exact ⟨rfl,rfl⟩
  have off (v : Fin n) (hv : v ∉ S) : p v = 0 ∧ t v ≤ 1 := by
    rw [marks,if_neg hv,neighbors]
    exact ⟨rfl,ho _ hv⟩
  have plus (v : Fin n) : q v = g v + 2 * p v + t v := by
    have a : t v ≤ q v := (route_surplus h v (full v)).1
    unfold g
    by_cases hv : v ∈ S
    · have b := ns v hv
      have c := cost v
      omega
    have b := off v hv
    omega
  have sp : ∑ x, p x = 6 := by
    simp_rw [marks]
    rw [sum_ite_mem, univ_inter, sum_const, smul_eq_mul, mul_one, size]
  have st : ∑ x, t x = 18 := by
    unfold t
    rw [neighbors_total h p, sp]
  have sq : ∑ x, q x ≤ 34 := by
    simp only [sum_add_distrib] at budget
    unfold p at sp
    unfold q
    omega
  have sg : ∑ x, g x ≤ 4 := by
    have c := sum_congr (s₁:=univ) rfl fun v _ => plus v
    simp only [sum_add_distrib, ← mul_sum,sp,st] at c
    have z := c.ge.trans sq
    omega
  have sub : S ⊆ T := by
    intro v hv
    have := ns v hv
    have := cost v
    exact mem_filter.mpr ⟨mem_univ _,show t v < q v by omega⟩
  have equiv (x : Fin n) : x ∈ T ↔ t x < q x := by simp [T]
  have mark (x : Fin n) {p' : G.Walk x x} (cyc : p'.IsCycle) (len : p'.length ≤ 8) : x ∈ T := by
    by_cases mem : x ∈ S
    · exact sub mem
    have cap := ball_cap h x 3
    have a := (off x mem).1
    unfold p at a
    norm_num at cap
    exact (equiv _).mpr ((route_surplus h x (full x)).2.mpr (cycle_meeting h cyc len (by omega)))
  have dense (x : Fin n) (hx : x ∈ T) : 2 ≤ #(G.neighborFinset x ∩ T) := by
    obtain ⟨y,dy,yy⟩ := (route_surplus h x (full x)).2.mp ((equiv _).mp hx)
    obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp yy
    obtain ⟨eu,du⟩ := mem_filter.mp hu
    obtain ⟨ev,dv⟩ := mem_filter.mp hv
    obtain ⟨c,hc,le⟩ := cycle_of_two_starts h.1 ((G.mem_neighborFinset _ _).mp eu)
      ((G.mem_neighborFinset _ _).mp ev) ne (y:=y) (by omega) (by omega)
    have bound : c.length ≤ 8 := by omega
    refine ((cycle_dense hc).2 x (List.mem_toFinset.mpr c.start_mem_support)).trans
      (card_le_card (inter_subset_inter (Subset.refl _) ?_))
    intro z hz
    have m := List.mem_toFinset.mp hz
    exact mark z (hc.rotate m) (by rw [Walk.length_rotate]; exact bound)
  have few : #T ≤ 10 := by
    have ub := sum_le_sum (s:=T) (f:=fun _ => 1) (g:=fun x => g x + p x) (by
      intro x hx
      have a := plus x
      have b := (equiv x).mp hx
      omega)
    rw [sum_const, smul_eq_mul, mul_one] at ub
    have lim := ub.trans (sum_le_sum_of_subset (subset_univ _))
    rw [sum_add_distrib] at lim
    omega
  have mass : ∑ x ∈ T, q x ≤ #T + 22 := by
    have ub : ∑ x ∈ T, q x ≤ ∑ x ∈ T, (1 + (g x + 3 * p x)) := by
      refine sum_le_sum fun x _ => ?_
      have eq := plus x
      by_cases m : x ∈ S
      · have := ns x m
        omega
      have := off x m
      omega
    rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at ub
    have lim := sum_le_sum_of_subset (f:=fun x => g x + 3*p x) (subset_univ T)
    have z := ub.trans (Nat.add_le_add_left lim #T)
    simp only [sum_add_distrib, ← mul_sum,sp] at z
    omega
  have eq := isolated_core h lo S T sub size few (fun v hv => (hd v hv).ge) dense mass
  have zero := tiny_mass h lo g sg (by
    intro x
    by_cases mem : x ∈ S
    · have a := ns x mem
      have bound : 2*q x + p x ≤ ∑ y ∈ G.neighborFinset x, q y := deficit_spread h x
      have pay : (∑ y ∈ G.neighborFinset x, q y) ≤
          ∑ y ∈ G.neighborFinset x, (g y + 3*p y + 1) := by
        refine sum_le_sum fun y _ => ?_
        have b := plus y
        by_cases ym : y ∈ S
        · have := ns y ym
          omega
        have := off y ym
        omega
      rw [sum_add_distrib,sum_add_distrib,← mul_sum, sum_const,card_neighborFinset_eq_degree,
        h.2,smul_eq_mul] at pay
      have m := plus x
      have cnt : (∑ y ∈ G.neighborFinset x, p y) = 2 := a.2
      omega
    have nh : ¬ t x < q x := fun hx => mem (eq ▸ (equiv x).mpr hx)
    have nul : g x = 0 := by unfold g; omega
    rw [nul]
    simp)
  intro x
  have z := plus x
  rw [zero,zero_add] at z
  exact z

lemma exact_six (h : ConnCubic G)
    (budget : (∑ x, ((10 - #{z | G.dist x z ≤ 2}) + (22 - #{z | G.dist x z ≤ 3}) +
      (46 - #{z | G.dist x z ≤ 4}))) ≤ 40)
    (size : #{x | #{z | G.dist x z ≤ 3} < 22} = 6) :
    (∑ x, ((10 - #{z | G.dist x z ≤ 2}) + (22 - #{z | G.dist x z ≤ 3}) +
      (46 - #{z | G.dist x z ≤ 4}))) = 36 ∧
    ∀ x : Fin n, ∀ p : G.Walk x x, p.IsCycle → p.length ≤ 8 →
      p.length = 6 ∧ p.support.toFinset = univ.filter fun v => #{u | G.dist v u ≤ 3} < 22 := by
  have eq := rigid_six h budget size
  have lo := three_loss h budget
  have full := full_two h budget
  constructor
  · have marks (x : Fin n) : (22 - #{z | G.dist x z ≤ 3}) =
        if #{z | G.dist x z ≤ 3} < 22 then 1 else 0 := by
      have := lo x
      split <;> omega
    have small : (∑ x, (22 - #{z | G.dist x z ≤ 3})) = 6 := by
      simp_rw [marks]
      rw [← sum_filter,sum_const,smul_eq_mul,mul_one,size]
    have total := neighbors_total h (fun x => 22 - #{z | G.dist x z ≤ 3})
    simp only [full, Nat.sub_self, zero_add, eq, sum_add_distrib, ← mul_sum]
    norm_num [total,small]
  · have on (x : Fin n) {p : G.Walk x x} (hp : p.IsCycle) (len : p.length ≤ 8) :
        #{z | G.dist x z ≤ 3} < 22 := by
      by_contra! ge
      have ub : #{z | G.dist x z ≤ 3} ≤ 22 := Nat.le_sub_of_add_le (ball_cap h x 3)
      have t := (route_surplus h x (full x)).2.mpr (cycle_meeting h hp len (by omega))
      have a := eq x
      omega
    intro x p hp len
    have sub : p.support.toFinset ⊆ univ.filter (fun v => #{z | G.dist v z ≤ 3} < 22) := by
      intro v hv
      have mv := List.mem_toFinset.mp hv
      refine mem_filter.mpr ⟨mem_univ _, on v (hp.rotate mv) ?_⟩
      rw [Walk.length_rotate]
      exact len
    have l := cycle_bound h 2 21 lo hp
    have k := (cycle_dense hp).1
    have w := card_le_card sub
    norm_num at l
    exact ⟨by omega, eq_of_subset_of_card_le sub (by omega)⟩

lemma six_tail {G : SimpleGraph (Fin 76)} (h : ConnCubic G)
    (hd : G.diam = 7) (hw : wiener G < 11315)
    (size : #{x | #{z | G.dist x z ≤ 3} < 22} = 6) :
    (∑ x, ∑ y, (G.dist x y - 5)) ≤ 20 ∧
      11312 ≤ wiener G ∧
      (∀ a b, G.dist a b = 7 → ∀ x y, G.dist x y = 7 →
        (x = a ∧ y = b) ∨ (x = b ∧ y = a)) := by
  have b := exact_budget h
  have f := distant_penalty h 5 0 (by decide) (by omega)
  have e := (exact_six h (by omega) size).1
  refine ⟨by omega,by omega,?_⟩
  intro a b ab x y xy
  exact unique_far h ab (by omega) (le_of_eq xy.symm)

lemma full_short_paths (h : ConnCubic G) (full : ∀ y, #{z | G.dist y z ≤ 3} = 22)
    {a b : Fin n} {p q : G.Walk a b} (hp : p.IsPath) (hq : q.IsPath)
    (lp : p.length ≤ 3) (lq : q.length ≤ 3) : p = q := by
  by_contra ne
  obtain ⟨w,_,_,c,hc,co⟩ := hp.exists_isCycle_length_le_add_of_ne hq ne
  have z := cycle_bound h 2 22 (fun x => (full x).ge) hc
  norm_num at z
  omega

lemma two_arms (h : ConnCubic G) (full : ∀ y, #{z | G.dist y z ≤ 3} = 22)
    (x y : Fin n) (small : #{u ∈ G.neighborFinset x | G.dist u y ≤ 3} ≤ 2) :
    ∃ T : Finset (Fin n), #T ≤ 8 ∧ ∀ p : G.Walk x y,
      p.IsPath → p.length = 4 → p.support.toFinset ⊆ T := by
  let U := fun u => univ.filter fun z => z ≠ y ∧
    ∃ p : G.Walk u y, p.IsPath ∧ p.length ≤ 3 ∧ z ∈ p.support
  let R := (G.neighborFinset x).filter fun u => G.dist u y ≤ 3
  have ub (u : Fin n) : #(U u) ≤ 3 := by
    by_cases existsPath : ∃ p : G.Walk u y, p.IsPath ∧ p.length ≤ 3
    · obtain ⟨p,hp,lp⟩ := existsPath
      have sub : U u ⊆ p.support.toFinset.erase y := by
        intro z hz
        obtain ⟨_,ne,q,hq,lq,hz⟩ := mem_filter.mp hz
        rw [full_short_paths h full hq hp lq lp] at hz
        exact mem_erase.mpr ⟨ne,List.mem_toFinset.mpr hz⟩
      have cap := card_le_card sub
      rw [card_erase_of_mem (List.mem_toFinset.mpr p.end_mem_support),
        List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support] at cap
      omega
    have eq : U u = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun z hz => ?_
      obtain ⟨_,_,p,hp,lp,_⟩ := mem_filter.mp hz
      exact existsPath ⟨p,hp,lp⟩
    simp [eq]
  refine ⟨insert x (insert y (R.biUnion U)),?_,?_⟩
  · have t := sum_le_sum (s:=R) fun u _ => ub u
    rw [sum_const, smul_eq_mul] at t
    have b := (show #(R.biUnion U) ≤ ∑ u ∈ R, #(U u) from card_biUnion_le).trans t
    have a := card_insert_le y (R.biUnion U)
    have c := card_insert_le x (insert y (R.biUnion U))
    change #R ≤ 2 at small
    omega
  · intro p hp lp
    cases p with
    | nil => simp at lp
    | cons e q =>
      have hq := hp.of_cons
      rw [Walk.length_cons] at lp
      intro z hz
      rcases List.mem_cons.mp (List.mem_toFinset.mp hz) with rfl|hz
      · exact mem_insert_self _ _
      refine mem_insert_of_mem ?_
      by_cases ne : z = y
      · exact mem_insert.mpr (Or.inl ne)
      have lq : q.length ≤ 3 := by omega
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨_,
        mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,(dist_le q).trans lq⟩,
        mem_filter.mpr ⟨mem_univ _,ne,q,hq,lq,hz⟩⟩)

lemma four_full_or_unique (h : ConnCubic G) (full : ∀ y, #{z | G.dist y z ≤ 3} = 22)
    (x : Fin n) (low : 45 ≤ #{z | G.dist x z ≤ 4})
    {p r : G.Walk x x} (hp : p.IsCycle) (hr : r.IsCycle)
    (lp : p.length ≤ 8) (lr : r.length ≤ 8) : p.support.toFinset = r.support.toFinset := by
  have cap := ball_cap h x 2
  have grow := ball_step h x 2
  have two : #{v | G.dist x v ≤ 2} = 10 := by
    have := full x
    norm_num at cap grow
    omega
  obtain ⟨w,total,spec⟩ := route_cost h x two
  have sumw : (∑ y, w y) ≤ 1 := by omega
  let y := p.getVert 4
  have pay (c : G.Walk x x) (hc : c.IsCycle) (lc : c.length ≤ 8) :
      0 < w (c.getVert 4) :=
    (spec _).1.mpr (cycle_opposite h hc lc (full x))
  have small : #{u ∈ G.neighborFinset x | G.dist u y ≤ 3} ≤ 2 := by
    have a := (spec y).2 (cycle_opposite h hp lp (full x)).1
    have t : w y ≤ ∑ z, w z := single_le_sum (f:=w) (by intros; omega) (mem_univ y)
    omega
  obtain ⟨T,sz,paths⟩ := two_arms h full x y small
  have same (c : G.Walk x x) (hc : c.IsCycle) (lc : c.length ≤ 8) :
      c.support.toFinset = T := by
    have hd : c.length = 8 := by
      obtain ⟨cs,d⟩ := cycle_dense hc
      have hx := List.mem_toFinset.mpr c.start_mem_support
      have z := core_bound h _ d x hx 3
      have g := d x hx
      norm_num at z
      omega
    have hit : c.getVert 4 = y := by
      by_contra ne
      have a : w (c.getVert 4) + w y ≤ ∑ z, w z := by
        have ub := sum_le_sum_of_subset (f:=w) (subset_univ ({c.getVert 4,y} : Finset _))
        rw [sum_pair ne] at ub
        exact ub
      have b := pay c hc lc
      have d : 0 < w y := pay p hp lp
      omega
    have used (a : G.Walk x (c.getVert 4)) (ha : a.IsPath) (la : a.length = 4) :
        a.support.toFinset ⊆ T := by
      have ap : ∀ u, u = y → ∀ s : G.Walk x u, s.IsPath → s.length = 4 →
          s.support.toFinset ⊆ T := by
        rintro _ rfl
        exact paths
      exact ap _ hit a ha la
    have left := used (c.take 4) (hc.isPath_take (by omega)) (by
      rw [Walk.take_length, inf_eq_left.mpr (by omega)])
    have right := used (c.drop 4).reverse (hc.isPath_drop (by decide)).reverse (by
      rw [Walk.length_reverse, Walk.drop_length]; omega)
    refine eq_of_subset_of_card_le ?_ (by rw [(cycle_dense hc).1]; omega)
    intro z hz
    have m : z ∈ ((c.take 4).append (c.drop 4)).support := by
      rw [Walk.append_take_drop_eq]
      exact List.mem_toFinset.mp hz
    rcases (Walk.mem_support_append_iff _ _).mp m with m|m
    · exact left (List.mem_toFinset.mpr m)
    exact right (by simp only [List.mem_toFinset, Walk.support_reverse,List.mem_reverse]; exact m)
  exact (same p hp lp).trans (same r hr lr).symm

lemma overlap_cost (h : ConnCubic G) (full : ∀ y, #{z | G.dist y z ≤ 3} = 22)
    {a b : Fin n} {p : G.Walk a a} {r : G.Walk b b}
    (hp : p.IsCycle) (hr : r.IsCycle) (lp : p.length ≤ 8) (lr : r.length ≤ 8)
    (ne : p.support.toFinset ≠ r.support.toFinset)
    (x : Fin n) (hx : x ∈ p.support.toFinset) (hx' : x ∈ r.support.toFinset) :
    2 ≤ 46 - #{v | G.dist x v ≤ 4} := by
  have xp := List.mem_toFinset.mp hx
  have xr := List.mem_toFinset.mp hx'
  by_contra! small
  have eq := four_full_or_unique h full x (by omega) (hp.rotate xp) (hr.rotate xr)
    (by rw [Walk.length_rotate]; exact lp) (by rw [Walk.length_rotate]; exact lr)
  apply ne
  ext v
  have := Finset.ext_iff.mp eq v
  simpa only [List.mem_toFinset, Walk.mem_support_rotate_iff] using this

lemma small_support (h : ConnCubic G) (full : ∀ y, #{z | G.dist y z ≤ 3} = 22)
    (f : Fin n → ℕ) (sp : ∀ x, 2 * f x ≤ ∑ v ∈ G.neighborFinset x, f v)
    (cost : (∑ v,f v) ≤ 6) : ∀ x, f x = 0 := by
  have one (x : Fin n) : f x ≤ 1 := by
    have a := ball_cap h x 2
    have b := ball_step h x 2
    have c := full x
    norm_num at a b
    have t := neighbors_twice h x (by omega) f
    rw [sum_add_distrib] at t
    have lev := sum_le_sum (s:=G.neighborFinset x) fun v _ => sp v
    rw [← mul_sum] at lev
    have := sp x
    omega
  let S := univ.filter fun x => f x > 0
  have he (x : Fin n) : x ∈ S ↔ f x > 0 := by simp [S]
  have small := (positive_size S f he).trans cost
  have d := surround G S f he sp one
  intro x
  by_contra! ne
  have hx := (he _).mpr (Nat.pos_of_ne_zero ne)
  have a := core_bound h _ d x hx 2
  have b := d x hx
  have c := full x
  norm_num at a
  omega

lemma extra_cycle (h : ConnCubic G) (full : ∀ y, #{z | G.dist y z ≤ 3} = 22)
    {a : Fin n} {p : G.Walk a a} (hp : p.IsCycle) (lp : p.length ≤ 8)
    {x : Fin n} (hx : x ∉ p.support.toFinset) (bad : #{z | G.dist x z ≤ 4} < 46) :
    p.length + 7 ≤ ∑ y, (46 - #{z | G.dist y z ≤ 4}) := by
  obtain ⟨r,hr,lr⟩ := cycle_of_loss h x 2
    (fun y _ => congrArg (· + 2) (full y)) (by norm_num; omega)
  have ne : p.support.toFinset ≠ r.support.toFinset := by
    intro eq
    rw [eq] at hx
    exact hx (List.mem_toFinset.mpr r.start_mem_support)
  have lb := cycle_bound h 2 22 (fun v => (full v).ge) hr
  have fee (T : Finset (Fin n)) (d : ∀ v ∈ T, 2 ≤ #(G.neighborFinset v ∩ T))
      (sz : #T ≤ 8) (y : Fin n) (hy : y ∈ T) : 1 ≤ 46 - #{z | G.dist y z ≤ 4} := by
    have b := core_bound h _ d y hy 3
    have a := d y hy
    norm_num at b
    omega
  obtain ⟨ps,pd⟩ := cycle_dense hp
  obtain ⟨rs,rd⟩ := cycle_dense hr
  have pay (y : Fin n) : (if y ∈ p.support.toFinset then 1 else 0) +
      (if y ∈ r.support.toFinset then 1 else 0) ≤ (46 - #{z | G.dist y z ≤ 4}) := by
    split_ifs with yp yr yr
    · exact overlap_cost h full hp hr lp lr ne y yp yr
    · exact fee _ pd (by omega) y yp
    · exact fee _ rd (by omega) y yr
    · omega
  have a := sum_le_sum (s:=univ) fun y _ => pay y
  simp only [sum_add_distrib,sum_ite_mem,univ_inter,sum_const,smul_eq_mul,mul_one] at a
  norm_num at lb
  omega

lemma one_cycle_profile (h : ConnCubic G) (full : ∀ y, #{z | G.dist y z ≤ 3} = 22)
    (cheap : (∑ y, (46 - #{z | G.dist y z ≤ 4})) ≤ 14)
    {x : Fin n} {p : G.Walk x x} (hp : p.IsCycle) (lp : p.length ≤ 8) :
    7 ≤ p.length ∧
    ∀ v, (46 - #{z | G.dist v z ≤ 4}) = if v ∈ p.support.toFinset then 9 - p.length else 0 := by
  let S := p.support.toFinset
  let k := 9 - p.length
  let q := fun y => 46 - #{z | G.dist y z ≤ 4}
  let b := fun y => if y ∈ S then k else 0
  let f := fun y => q y - b y
  have lb := cycle_bound h 2 22 (fun v => (full v).ge) hp
  norm_num at lb
  have lower : 7 ≤ p.length := by omega
  have sz : #S = p.length := (cycle_dense hp).1
  have d : ∀ v ∈ S, 2 ≤ #(G.neighborFinset v ∩ S) := (cycle_dense hp).2
  have eq (y : Fin n) : f y + b y = q y := by
    refine Nat.sub_add_cancel ?_
    unfold b
    split
    · rename_i hy
      have a := core_bound h S d y hy 3
      have c := d y hy
      norm_num at a
      unfold q k
      omega
    exact Nat.zero_le _
  have count : (∑ y, f y) + #S * k ≤ 14 := by
    have e := sum_congr (s₁:=univ) rfl fun v _ => eq v
    rw [sum_add_distrib] at e
    have z : (∑ y, b y) = #S*k := by
      unfold b
      rw [sum_ite_mem, univ_inter, sum_const, smul_eq_mul]
    rw [z] at e
    exact e.le.trans cheap
  have paid : 8 ≤ #S * k := by
    unfold k
    rw [sz]
    interval_cases p.length <;> decide
  have small : (∑ y, f y) ≤ 6 := by omega
  have sp (v : Fin n) : 2*f v ≤ ∑ y ∈ G.neighborFinset v, f y := by
    by_cases hv : v ∈ S
    · have dt := inner_two h (fun y => by rw [full]; decide) S (by omega) d v hv
      have flow : 2*q v ≤ ∑ y ∈ G.neighborFinset v, q y :=
        (Nat.le_add_right _ _).trans (deficit_spread h v)
      have replace := sum_congr (s₁:=G.neighborFinset v) rfl fun y _ => eq y
      rw [sum_add_distrib] at replace
      have m : (∑ y ∈ G.neighborFinset v, b y) = 2*k := by
        unfold b
        rw [sum_ite_mem, sum_const, smul_eq_mul, dt]
      have u : 2*q v ≤ (∑ y ∈ G.neighborFinset v, f y) + 2*k :=
        flow.trans_eq (replace.symm.trans (by rw [m]))
      have l := eq v
      rw [show b v = k by exact if_pos hv] at l
      omega
    have low : f v = 0 := by
      by_contra! bad
      have v' : #{z | G.dist v z ≤ 4} < 46 := by unfold f q at bad; omega
      have a := extra_cycle h full hp lp hv v'
      have c : p.length = 7 := by omega
      have t : #S * k = 14 := by rw [sz]; unfold k; rw [c]
      have s : f v ≤ ∑ y, f y := single_le_sum (f:=f) (by intros; omega) (mem_univ v)
      omega
    rw [low]
    simp
  have z := small_support h full f sp small
  refine ⟨lower, fun v => ?_⟩
  have m := eq v
  rw [z, zero_add] at m
  exact m.symm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b6328de3dc3320166ddd1ec894d7a2937304fdb6/proofs/Erdos23.erdos_23.variants.n5.R2.H2.R1.H2.R1.H1.R1.H1.lean#L697-L711 (via LTS Wiki)
lemma even_ordered {V : Type} [Fintype V] (f : V → V → ℕ)
    (hs : ∀ x y, f x y = f y x) (hz : ∀ x, f x x = 0) :
    Even (∑ x : V, ∑ y : V, f x y) := by
  let e := Fintype.equivFin V
  let g (x y : V) := if e x < e y then f x y else 0
  have split (x y : V) : f x y = g x y + g y x := by
    rcases lt_trichotomy (e x) (e y) with h|h|h
    · simp [g,h,not_lt.mpr h.le]
    · have he := e.injective h
      subst y
      simp [g,hz]
    · simp [g,h,not_lt.mpr h.le,hs y x]
  refine ⟨∑ x : V, ∑ y : V, g x y, ?_⟩
  simp only [split, sum_add_distrib]
  exact congrArg (_ + ·) (sum_comm (f := fun x y => g y x))
lemma even_tail (G : SimpleGraph (Fin n)) :
    Even (∑ x, ∑ y, (G.dist x y - 5)) :=
  even_ordered (fun x y => G.dist x y - 5)
    (fun x y => by rw [SimpleGraph.dist_comm]) (fun x => by simp)

/- A defective four-ball excludes its centre from the ideal rows only once.
Each diameter endpoint already has five units in the long-distance sum. -/
lemma ideal_rows (h : ConnCubic G) (hd : G.diam = 7) :
    n + 8 ≤ #{x | #{v | G.dist x v ≤ 4} < 46} + (∑ x, ∑ y, (G.dist x y - 5)) +
      #{v | (46 - #{u | G.dist v u ≤ 4}) + (∑ u, (G.dist v u - 5)) = 0} := by
  let f := fun x => (if #{v | G.dist x v ≤ 4} < 46 then 1 else 0) + ∑ y, (G.dist x y - 5)
  have : Nonempty (Fin n) := h.1.nonempty
  obtain ⟨a,b,e⟩ := G.exists_dist_eq_diam
  have ne : a ≠ b := by rintro rfl; simp at e; omega
  have ca := endpoint_cost h (x:=a) (y:=b) (by omega)
  have cb := endpoint_cost h (x:=b) (y:=a) (by rw [SimpleGraph.dist_comm]; omega)
  have m := zeros f ne (by unfold f; omega) (by unfold f; omega)
  have eq : (univ.filter fun x => f x = 0) =
      (univ.filter fun v => (46 - #{u | G.dist v u ≤ 4}) + (∑ u, (G.dist v u - 5)) = 0) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, f]
    split <;> omega
  rw [eq] at m
  unfold f at m
  rw [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, mul_one] at m
  exact m

lemma six_ideal (h : ConnCubic G) (hd : G.diam = 7)
    (budget : (∑ x, ((10 - #{z | G.dist x z ≤ 2}) + (22 - #{z | G.dist x z ≤ 3}) +
      (46 - #{z | G.dist x z ≤ 4}))) ≤ 40)
    (size : #{x | #{z | G.dist x z ≤ 3} < 22} = 6) :
    n + 8 ≤ 12 + (∑ x, ∑ y, (G.dist x y - 5)) +
      #{v | (46 - #{u | G.dist v u ≤ 4}) + (∑ u, (G.dist v u - 5)) = 0} := by
  have m := sum_le_sum (s:=univ) (fun x _ => show
      (if #{v | G.dist x v ≤ 4} < 46 then 1 else 0) +
        (if #{v | G.dist x v ≤ 3} < 22 then 4 else 0) ≤
        ((10 - #{z | G.dist x z ≤ 2}) + (22 - #{z | G.dist x z ≤ 3}) +
        (46 - #{z | G.dist x z ≤ 4})) from by
        have := four_cost h budget x
        split_ifs <;> omega)
  rw [sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const,
    smul_eq_mul, smul_eq_mul] at m
  have a := (exact_six h budget size).1
  have b := ideal_rows h hd
  omega

lemma short_class (h : ConnCubic G) (full : ∀ y, #{z | G.dist y z ≤ 3} = 22)
    (cheap : (∑ y, (46 - #{z | G.dist y z ≤ 4})) ≤ 14)
    (bad : ¬ ∀ x, #{z | G.dist x z ≤ 4} = 46) :
    ∃ x, ∃ p : G.Walk x x, p.IsCycle ∧ (p.length = 7 ∨ p.length = 8) ∧
      (∀ v, (46 - #{z | G.dist v z ≤ 4}) =
        if v ∈ p.support.toFinset then 9 - p.length else 0) ∧
      (∀ y, ∀ r : G.Walk y y, r.IsCycle → r.length ≤ 8 → r.support.toFinset = p.support.toFinset) ∧
      (∑ v, (46 - #{z | G.dist v z ≤ 4})) = p.length * (9-p.length) ∧
      #{v | #{z | G.dist v z ≤ 4} < 46} = p.length := by
  push Not at bad
  obtain ⟨x,hx⟩ := bad
  have cap := ball_cap h x 4
  obtain ⟨p,hp,lp⟩ := cycle_of_loss h x 2
    (fun y _ => congrArg (· + 2) (full y)) (by norm_num at cap ⊢; omega)
  have support {y} {r : G.Walk y y} (hr : r.IsCycle) (lr : r.length ≤ 8) :
      r.support.toFinset = univ.filter fun v => #{z | G.dist v z ≤ 4} < 46 := by
    ext v
    simp only [mem_filter, mem_univ, true_and]
    have a := (one_cycle_profile h full cheap hr lr).2 v
    by_cases hv : v ∈ r.support.toFinset
    · rw [if_pos hv] at a
      exact iff_of_true hv (by omega)
    rw [if_neg hv] at a
    exact iff_of_false hv (by omega)
  obtain ⟨lo,prof⟩ := one_cycle_profile h full cheap hp lp
  have sz := (cycle_dense hp).1
  refine ⟨x,p,hp,by omega,prof,fun y r hr lr => (support hr lr).trans (support hp lp).symm,
    ?_,by rw [← support hp lp, sz]⟩
  simp_rw [prof]
  rw [sum_ite_mem, univ_inter, sum_const, smul_eq_mul, sz]

set_option maxHeartbeats 3000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_minimum_wiener_cubic_diameter_plus_one_R1_H2_R1_H2_R2_H3_R1.H2 := by
  intro tree single many hexagon n w k sizes hD G h hd hw _ flow
  by_cases covered : n = 72 ∧ 9996 ≤ wiener G
  · obtain ⟨rfl,lo⟩ := covered
    obtain ⟨C,hc,dc,wc⟩ := witness72_sharp
    exact ⟨C,hc,by omega⟩
  have eq := exact_budget h
  have far : 16 ≤ (∑ x, ∑ y, (G.dist x y - 5)) :=
    distant_penalty h 5 0 (by decide) (by omega)
  obtain ⟨cap,num,bd⟩ : ∃ cap : ℕ,
      ((n = 72 ∧ cap = 46) ∨ (n = 74 ∧ cap = 40) ∨ (n = 76 ∧ cap = 56)) ∧
      (∑ x, ((10 - #{z | G.dist x z ≤ 2}) + (22 - #{z | G.dist x z ≤ 3}) +
        (46 - #{z | G.dist x z ≤ 4}))) + (∑ x, ∑ y, (G.dist x y - 5)) ≤ cap := by
    rcases sizes with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩
    · exact ⟨46,by decide,by omega⟩
    · exact ⟨40,by decide,by omega⟩
    · exact ⟨56,by decide,by omega⟩
  have small : (∑ x, ((10 - #{z | G.dist x z ≤ 2}) + (22 - #{z | G.dist x z ≤ 3}) +
      (46 - #{z | G.dist x z ≤ 4}))) ≤ 40 := by omega
  rcases six_or_full h small with full | hex
  · have first := full_two h small
    simp only [first,full,Nat.sub_self,zero_add] at bd eq
    have count := ideal_rows h hd
    have rare : (∑ x, ∑ y, (G.dist x y - 5)) < 24 →
        ∀ a b, G.dist a b = 7 → ∀ x y, G.dist x y = 7 →
          (x = a ∧ y = b) ∨ (x = b ∧ y = a) :=
      fun e _ _ ab _ _ xy => unique_far h ab e xy.symm.le
    by_cases manyLoss : 16 ≤ ∑ x, (46 - #{u | G.dist x u ≤ 4})
    · refine many n cap num hD G h hd full ?_ far manyLoss bd count rare flow
      intro x p hp
      have t := cycle_bound h 2 22 (fun v => (full v).ge) hp
      norm_num at t
      omega
    by_cases allFull : ∀ v, #{u | G.dist v u ≤ 4} = 46
    · refine tree n cap num hD G h hd full allFull ?_ far ?_ ?_ rare flow
      · intro x p hp
        have t := cycle_bound h 3 46 (fun v => (allFull v).ge) hp
        norm_num at t
        omega
      · simpa only [allFull,Nat.sub_self,sum_const_zero,zero_add] using bd
      · simpa [allFull] using count
    have low : (∑ x, (46 - #{u | G.dist x u ≤ 4})) ≤ 14 := by
      obtain ⟨m,hm⟩ := even_tail G
      rcases num with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> omega
    obtain ⟨x,p,hp,lp,pr,only,total,sz⟩ := short_class h full low allFull
    rw [sz] at count
    rw [total] at bd
    exact single n cap num hD G h hd full x p hp lp pr only far bd count rare flow
  · obtain ⟨x,p,hp,lp,sup⟩ := hex
    have size : #{v | #{z | G.dist v z ≤ 3} < 22} = 6 := by
      rw [← sup,(cycle_dense hp).1,lp]
    have ex := exact_six h small size
    have six := ex.1
    have u : n = 76 := by omega
    subst n
    have cheap : wiener G < 11315 := by omega
    obtain ⟨ub,lb,pairs⟩ := six_tail h hd cheap size
    have good := six_ideal h hd small size
    exact hexagon hD G h hd lb cheap far ub (by omega) ⟨x,p,hp,lp,sup⟩
      ex.2 (rigid_six h small size) pairs flow

end OMA.R_minimum_wiener_cubic_diameter_plus_one_R1_H2_R1_H2_R2_H3_R1_H2_R1
