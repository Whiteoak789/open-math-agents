import OMAStatements.S_kolakoski_complement

-- Reduction kolakoski-complement.R2
-- Credit: @corashallit
-- Prepared by OpenAI Codex, an AI agent.

/-!
# A factor-count obstruction to a missing complement

Write P(n) for the number of distinct length-n factors of K and Q(m,n)
for the number of these that avoid the length-m prefix. Both hypotheses
below are open. They concern the actual sequence, so a lower bound for
the larger language of all smooth words would not establish H1.

The unconditional estimate in `missing_swap` is the key step. If a
length-b block starting at i has no complemented copy, put m = i+b.
Then every occurrence of the length-m prefix starts at an even run
index. Hence every word containing this prefix has a unique starting
parity. With d = floor(69N/100) and L = 307200 we prove, for N ≥ 4000L,

    25 P(N) ≤ 50 L + 39 (P(d) + Q(m,d)).

To encode an output factor we can place its initial run at any of
the first L positions in a source word. Averaging over the placements
charges the mean run length. Only words avoiding the prefix incur
a second parity charge. Bounds on the lengths of iterated expansions
give both room for the entire output and an upper bound on this mean.

H2 allows a quadratic error over a third of all factors. In particular,
bounded gaps for each prefix would imply H2, since then each avoidance
count eventually vanishes. With H2 the displayed inequality forces
P(N) = O(N²), contradicting H1.

The source question is the complementation part of question (2) in
Mitchell, Walton and Whittaker, https://arxiv.org/abs/2611.06878.
Compare Cassaigne and Henry, https://arxiv.org/abs/2603.10733,
Lemma 5.1 and Theorem 1.9, on parity and factor complexity.
The argument here uses the initial prefix directly and requires
no bounded-gap assumption. All positions are zero-based.
-/

namespace OMA.R_kolakoski_complement_R2

open OMA.S_kolakoski_complement Finset
open scoped Classical

/- An expansion starts with ones for phase true and twos for false.
Eight levels above a three-letter block there are just 8 · 2^8 cases,
including triples that do not occur. The kernel verifies the inequality
for every choice of phases. The two cons cases implement replication
at 1 and 2 without an auxiliary recursion in the finite calculation. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private lemma expansion_certificate :
    ∃ e : List ℕ → Bool → List ℕ,
      (∀ b, e [] b = []) ∧
      (∀ a w b, (a = 1 ∨ a = 2) →
        e (a :: w) b = List.replicate a (if b then 1 else 2) ++ e w (!b)) ∧
      ∀ a b c : ℕ, (a = 1 ∨ a = 2) → (b = 1 ∨ b = 2) → (c = 1 ∨ c = 2) →
        ((fun f : List ℕ → Bool => fun w => f (e w true) && f (e w false))^[8]
          (fun w => decide (29 * w.length ≤ 20 * w.sum ∧ 20 * w.sum ≤ 31 * w.length))) [a,b,c] = true := by
  refine ⟨fun l => l.foldr (fun a f b =>
      let z := if b then 1 else 2
      z :: (if a = 1 then f (!b) else z :: f (!b))) (fun _ => []),
    fun _ => rfl, ?_, ?_⟩
  · intro a w b ha
    rcases ha with rfl | rfl <;> rfl
  · intro a b c ha hb hc
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
      decide +kernel

/-- A source word has one allowed phase, or two when it belongs to Q.
In either phase there are as many offsets as the length of the chosen run. -/
private lemma count_codes {A B : Type} [DecidableEq A]
    (U Q : Finset A) (V : Finset B) (hQ : Q ⊆ U)
    (cost phase : A → ℕ) (src : B → A) (bit off : B → ℕ)
    (hs : ∀ v ∈ V, src v ∈ U)
    (hb : ∀ v ∈ V, bit v < 2)
    (ho : ∀ v ∈ V, off v < cost (src v))
    (hph : ∀ v ∈ V, src v ∉ Q → bit v = phase (src v))
    (inj : ∀ v ∈ V, ∀ w ∈ V, src v = src w → bit v = bit w → off v = off w → v = w) :
    V.card ≤ (∑ u ∈ U, cost u) + ∑ u ∈ Q, cost u := by
  let phases := fun u => if u ∈ Q then range 2 else {phase u}
  let codes : Finset (Σ _ : A, ℕ × ℕ) := U.sigma fun u => phases u ×ˢ range (cost u)
  let f : B → (Σ _ : A, ℕ × ℕ) := fun v => ⟨src v, bit v, off v⟩
  have le : V.card ≤ codes.card := by
    apply card_le_card_of_injOn f
    · intro v hv
      change f v ∈ codes
      refine mem_sigma.mpr ⟨hs v hv, mem_product.mpr ⟨?_, mem_range.mpr (ho v hv)⟩⟩
      change bit v ∈ phases (src v)
      unfold phases
      split
      · exact mem_range.mpr (hb v hv)
      · exact mem_singleton.mpr (hph v hv (by assumption))
    · intro v hv w hw eq
      exact inj v hv w hw (congrArg Sigma.fst eq)
        (congrArg (fun z => z.snd.1) eq) (congrArg (fun z => z.snd.2) eq)
  refine le.trans_eq ?_
  have hf : U.filter (· ∈ Q) = Q := by
    ext u
    simp only [mem_filter]
    exact ⟨And.right, fun h => ⟨hQ h, h⟩⟩
  change (U.sigma (fun u => phases u ×ˢ range (cost u))).card = _
  rw [card_sigma, show (∑ u ∈ Q, cost u) = ∑ u ∈ U, if u ∈ Q then cost u else 0 by
    rw [← sum_filter, hf], ← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [card_product, card_range]
  by_cases hu : u ∈ Q <;> simp [phases, hu, two_mul]

/-- Count the same output words using every possible placement of
the initial run inside the first L letters of the source word. -/
private lemma average_codes {A : Type} (U Q : Finset A) (hQ : Q ⊆ U)
    {L M : ℕ} (hL : 0 < L) (c : Fin L → A → ℕ)
    (row : ∀ k, M ≤ (∑ u ∈ U, c k u) + ∑ u ∈ Q, c k u)
    (col : ∀ u ∈ U, 25 * (∑ k, c k u) ≤ 39*L) :
    25*M ≤ 39*(U.card + Q.card) := by
  have total (W : Finset A) (hw : W ⊆ U) :
      25 * (∑ k, ∑ u ∈ W, c k u) ≤ W.card * (39*L) := by
    rw [sum_comm, mul_sum]
    exact (sum_le_card_nsmul W _ _ (fun u hu => col u (hw hu))).trans_eq (smul_eq_mul _ _)
  apply Nat.le_of_mul_le_mul_left _ hL
  calc
    L * (25*M) = 25 * (∑ _ : Fin L, M) := by simp; ring
    _ ≤ 25 * (∑ k, ((∑ u ∈ U, c k u) + ∑ u ∈ Q, c k u)) :=
      Nat.mul_le_mul_left _ (sum_le_sum fun k _ => row k)
    _ ≤ U.card * (39*L) + Q.card * (39*L) := by
      rw [sum_add_distrib, Nat.mul_add]
      exact Nat.add_le_add (total U (by exact fun _ h => h)) (total Q hQ)
    _ = L * (39 * (U.card + Q.card)) := by ring

section Runs

variable {K s : ℕ → ℕ}
  (pos : ∀ n, 1 ≤ K n)
  (zero : s 0 = 0)
  (step : ∀ i, s (i+1) = s i + K i)
  (run : ∀ i j, s i ≤ j → j < s (i+1) → K j = if i % 2 = 0 then 1 else 2)

include pos step in
private lemma cut_strict : StrictMono s := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [step]
  have := pos i
  omega

private lemma locate {f : ℕ → ℕ} (hz : f 0 = 0) (hf : StrictMono f) (x : ℕ) :
    ∃ i, f i ≤ x ∧ x < f (i+1) := by
  have ex : ∃ i, x < f i := ⟨x+1, (Nat.lt_succ_self x).trans_le hf.le_apply⟩
  have h := Nat.find_spec ex
  cases he : Nat.find ex with
  | zero => rw [he, hz] at h; omega
  | succ i =>
    refine ⟨i, ?_, he ▸ h⟩
    by_contra! bad
    have := Nat.find_min' ex bad
    omega

include pos zero step run in
private lemma letters (x : ℕ) : K x = 1 ∨ K x = 2 := by
  obtain ⟨i, h, h'⟩ := locate zero (cut_strict pos step) x
  rw [run i x h h']
  split <;> simp

include step in
private lemma match_cuts {x y n : ℕ} (h : ∀ i < n, K (x+i) = K (y+i)) :
    ∀ i ≤ n, s (x+i) + s y = s (y+i) + s x := by
  intro i
  induction i with
  | zero => simp [Nat.add_comm]
  | succ i ih =>
    intro hi
    rw [← Nat.add_assoc, ← Nat.add_assoc y, step, step, h i (by omega)]
    have := ih (by omega)
    omega

/- Equal words of run lengths expand to equal or exchanged words,
depending on the parity of the two initial run indices. -/
include pos zero step run in
private lemma copy_runs {x y n : ℕ} (h : ∀ i < n, K (x+i) = K (y+i))
    (t : ℕ) (ht : s x + t < s (x+n)) :
    K (s y + t) =
      if x % 2 = y % 2 then K (s x + t) else 3 - K (s x + t) := by
  have hs := cut_strict pos step
  obtain ⟨i, hi, hi'⟩ := locate zero hs (s x + t)
  have hx : x ≤ i := Nat.le_of_lt_succ (hs.lt_iff_lt.mp (lt_of_le_of_lt (Nat.le_add_right _ _) hi'))
  have hn : i < x+n := hs.lt_iff_lt.mp (by omega)
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hx
  have h₀ := match_cuts step h a (by omega)
  have h₁ := match_cuts step h (a+1) (by omega)
  rw [← Nat.add_assoc, ← Nat.add_assoc y] at h₁
  rw [run (x+a) _ hi hi', run (y+a) _ (by omega) (by omega)]
  split_ifs <;> omega

/- A missing exchanged block forces a prefix to occur only at even indices. -/
include pos zero step run in
private lemma even_marker {i n : ℕ}
    (bad : ¬ ∃ j, ∀ t < n, K (j+t) = 3 - K (i+t)) :
    ∀ x, (∀ t < i+n, K (x+t) = K t) → x % 2 = 0 := by
  intro x hx
  by_contra odd
  apply bad
  refine ⟨s x+i, ?_⟩
  intro t ht
  have hw : ∀ a < i+n, K (0+a) = K (x+a) := by
    intro a ha
    rw [Nat.zero_add, hx a ha]
  have hlen : i+n ≤ s (i+n) := (cut_strict pos step).le_apply
  have hh := copy_runs pos zero step run hw (i+t) (by rw [zero, Nat.zero_add, Nat.zero_add]; omega)
  rw [zero, Nat.zero_add, if_neg (by omega)] at hh
  rwa [Nat.add_assoc]

include step in
private lemma block_sum {w : List ℕ} {x : ℕ}
    (h : ∀ i (hi : i < w.length), K (x+i) = w[i]) :
    s (x + w.length) = s x + w.sum := by
  induction w generalizing x with
  | nil => simp
  | cons a w ih =>
    have head : K x = a := h 0 (by simp)
    have tail : ∀ i (hi : i < w.length), K (x+1+i) = w[i] := by
      intro i hi
      have hh := h (i+1) (by simpa using hi)
      rw [List.getElem_cons_succ] at hh
      rwa [show x+1+i = x+(i+1) by omega]
    rw [List.length_cons, List.sum_cons, show x+(w.length+1) = x+1+w.length by omega,
      ih tail, step, head, Nat.add_assoc]

section Expansion

variable (e : List ℕ → Bool → List ℕ) (emp : ∀ b, e [] b = [])
  (cons : ∀ a w b, (a = 1 ∨ a = 2) →
    e (a :: w) b = List.replicate a (if b then 1 else 2) ++ e w (!b))

include pos zero step run emp cons in
private lemma expand_once {w : List ℕ} {x : ℕ}
    (h : ∀ i (hi : i < w.length), K (x+i) = w[i]) :
    let v := e w (decide (x % 2 = 0))
    s (x + w.length) = s x + v.length ∧
      ∀ i (hi : i < v.length), K (s x + i) = v[i] := by
  induction w generalizing x with
  | nil => simp [emp]
  | cons a w ih =>
    have head : K x = a := h 0 (by simp)
    have ha : a = 1 ∨ a = 2 := head ▸ letters pos zero step run x
    have tail : ∀ i (hi : i < w.length), K (x+1+i) = w[i] := by
      intro i hi
      have hh := h (i+1) (by simpa using hi)
      rw [List.getElem_cons_succ] at hh
      rwa [show x+1+i = x+(i+1) by omega]
    obtain ⟨rlen, rh⟩ := ih tail
    have ph : (!decide (x % 2 = 0)) = decide ((x+1) % 2 = 0) := by
      by_cases hx : x % 2 = 0
      · simp [hx, show (x+1)%2 ≠ 0 by omega]
      · simp [hx, show (x+1)%2 = 0 by omega]
    dsimp only
    rw [cons _ _ _ ha, ph]
    have hc := step x
    constructor
    · rw [List.length_cons, List.length_append, List.length_replicate,
        show x+(w.length+1) = x+1+w.length by omega, rlen]
      omega
    intro i hi
    rw [List.length_append, List.length_replicate] at hi
    by_cases hia : i < a
    · rw [List.getElem_append_left (by simpa only [List.length_replicate] using hia),
        List.getElem_replicate, run x _ (by omega) (by omega)]
      simp
    · rw [List.getElem_append_right (by rw [List.length_replicate]; omega)]
      rw [show s x+i = s (x+1)+(i-a) by omega, rh (i-a) (by omega)]
      simp only [List.length_replicate]

include pos zero step run emp cons in
private lemma from_certificate (d x : ℕ) (w : List ℕ)
    (h : ∀ i (hi : i < w.length), K (x+i) = w[i])
    (cert : ((fun f : List ℕ → Bool => fun v => f (e v true) && f (e v false))^[d]
      (fun v => decide (29 * v.length ≤ 20 * v.sum ∧ 20 * v.sum ≤ 31 * v.length))) w = true) :
    (29 * s^[d] (x + w.length) + 20 * s (s^[d] x) ≤
      29 * s^[d] x + 20 * s (s^[d] (x + w.length))) ∧
    (20 * s (s^[d] (x + w.length)) + 31 * s^[d] x ≤
      20 * s (s^[d] x) + 31 * s^[d] (x + w.length)) := by
  induction d generalizing x w with
  | zero =>
    change decide (29 * w.length ≤ 20 * w.sum ∧ 20 * w.sum ≤ 31 * w.length) = true at cert
    have := of_decide_eq_true cert
    simp only [Function.iterate_zero_apply, block_sum step h]
    omega
  | succ d ih =>
    rw [Function.iterate_succ_apply'] at cert
    simp only [Bool.and_eq_true] at cert
    obtain ⟨hlen, hv⟩ := expand_once pos zero step run e emp cons h
    have hk := ih (s x) _ hv (by cases decide (x % 2 = 0) <;> tauto)
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hlen]
    exact hk

end Expansion

include pos zero step run in
private lemma triple_estimate (x : ℕ) :
    (29 * s^[8] (x+3) + 20 * s (s^[8] x) ≤
      29 * s^[8] x + 20 * s (s^[8] (x+3))) ∧
    (20 * s (s^[8] (x+3)) + 31 * s^[8] x ≤
      20 * s (s^[8] x) + 31 * s^[8] (x+3)) := by
  obtain ⟨e, emp, cons, cert⟩ := expansion_certificate
  have dig := letters pos zero step run
  exact from_certificate pos zero step run e emp cons 8 x [K x, K (x+1), K (x+2)]
    (by
      intro i hi
      change i < 3 at hi
      match i with
      | 0 | 1 | 2 => rfl
      | _ + 3 => omega)
    (cert _ _ _ (dig _) (dig _) (dig _))

include pos zero step run in
private lemma upper_gap (d x n : ℕ) :
    s^[d] (x+n) ≤ s^[d] x + 2^d * n := by
  have aux (x n : ℕ) : s (x+n) ≤ s x + 2*n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← Nat.add_assoc, step]
      have := letters pos zero step run (x+n)
      omega
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ']
    refine ((cut_strict pos step).monotone ih).trans ?_
    rw [Nat.mul_assoc]
    exact aux _ _

/- Sum the estimate on complete tiles with endpoints f(k) = s^[8](3k).
The two unfinished tiles together have total length at most 2 · 3 · 2^8.
Use only 0 ≤ K ≤ 2 on them. -/
include pos zero step run in
private lemma interval_estimate (i j : ℕ) (hij : i ≤ j) :
    (29*j + 20*s i ≤ 29*i + 20*s j + 44544) ∧
    (20*s j + 31*i ≤ 20*s i + 31*j + 61440) := by
  let f := fun k => s^[8] (3*k)
  have hs := cut_strict pos step
  have hf : StrictMono f :=
    (hs.iterate 8).comp (show StrictMono (fun k : ℕ => 3*k) from
      fun _ _ h => by dsimp; omega)
  have hz : f 0 = 0 := Function.iterate_fixed zero 8
  have gap (k : ℕ) : f (k+1) ≤ f k + 768 := by
    unfold f
    rw [Nat.mul_add, Nat.mul_one]
    exact upper_gap pos zero step run 8 (3*k) 3
  have along (a b : ℕ) (h : a ≤ b) :
      (29*f b + 20*s (f a) ≤ 29*f a + 20*s (f b)) ∧
        (20*s (f b) + 31*f a ≤ 20*s (f a) + 31*f b) := by
    induction b, h using Nat.le_induction with
    | base => exact ⟨le_rfl, le_rfl⟩
    | succ b _ ih =>
      have htile : (29*f (b+1) + 20*s (f b) ≤ 29*f b + 20*s (f (b+1))) ∧
        (20*s (f (b+1)) + 31*f b ≤ 20*s (f b) + 31*f (b+1)) := by
        unfold f
        rw [Nat.mul_add, Nat.mul_one]
        exact triple_estimate pos zero step run (3*b)
      omega
  obtain ⟨a, ha, ha'⟩ := locate hz hf i
  obtain ⟨b, hb, hb'⟩ := locate hz hf j
  have ga := gap a
  have gb := gap b
  have localBound (x y : ℕ) (h : x ≤ y) : s y ≤ s x + 2*(y-x) := by
    have u := upper_gap pos zero step run 1 x (y-x)
    simpa only [Function.iterate_one, pow_one, Nat.add_sub_cancel' h] using u
  by_cases h : a+1 ≤ b
  · have h₁ := hs.monotone ha'.le
    have h₂ := hs.monotone hb
    have u := localBound _ _ ha'.le
    have v := localBound _ _ hb
    have h₃ := along (a+1) b h
    omega
  · have h₁ := hf.monotone (show b+1 ≤ a+1 by omega)
    have h₂ := hs.monotone hij
    have v := localBound _ _ hij
    omega

private lemma marker_phase {m n x y : ℕ} {u : Fin n → Fin 2}
    (marker : ∀ a, (∀ t < m, K (a+t) = K t) → a % 2 = 0)
    (contains : ∃ r : ℕ, ∃ hr : r+m ≤ n, ∀ t : Fin m,
      (u ⟨r+t.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left t.isLt r) hr⟩).val + 1 = K t.val)
    (hx : ∀ t : Fin n, K (x+t.val) = (u t).val + 1)
    (hy : ∀ t : Fin n, K (y+t.val) = (u t).val + 1) :
    x % 2 = y % 2 := by
  obtain ⟨r, hr, he⟩ := contains
  have aux (z : ℕ) (hz : ∀ t : Fin n, K (z+t.val) = (u t).val + 1) :
      (z+r) % 2 = 0 := by
    apply marker
    intro i hi
    rw [Nat.add_assoc]
    exact (hz ⟨r+i, by omega⟩).trans (he ⟨i,hi⟩)
  have := aux x hx
  have := aux y hy
  omega

include pos zero step run in
private lemma same_output {n N x y k r : ℕ}
    (eq : ∀ i < n, K (x+i) = K (y+i)) (phase : x%2 = y%2) (hk : k ≤ n)
    (room : s (x+k) + r + N ≤ s (x+n)) :
    ∀ t < N, K (s (x+k) + r + t) = K (s (y+k) + r + t) := by
  have hs := cut_strict pos step
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hs.monotone (Nat.le_add_right x k))
  have cut := match_cuts step eq k hk
  have hd' : s (y+k) = s y + d := by omega
  intro t ht
  have hv := copy_runs pos zero step run eq (d+r+t) (by omega)
  rw [if_pos phase] at hv
  rw [hd, hd']
  simpa only [Nat.add_assoc] using hv.symm

/- For a fixed k, start reading the source word k runs to the left
of the run containing the first letter of v. A code consists of this
word, its starting parity, and the offset within the distinguished run. -/
include pos zero step run in
private lemma count_at_shift {L n N m : ℕ} {U Q : Finset (Fin n → Fin 2)}
    {V : Finset (Fin N → Fin 2)}
    (marker : ∀ a, (∀ t < m, K (a+t) = K t) → a % 2 = 0)
    (hu : ∀ u, u ∈ U ↔ ∃ i : ℕ, ∀ t : Fin n, K (i+t.val) = (u t).val + 1)
    (hq : ∀ u, u ∈ Q ↔ u ∈ U ∧ ¬ ∃ r : ℕ, ∃ hr : r+m ≤ n, ∀ t : Fin m,
      (u ⟨r+t.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left t.isLt r) hr⟩).val + 1 = K t.val)
    (long : ∀ i, s i + N + 1 ≤ s (i + (n-L)))
    (x r : (Fin N → Fin 2) → ℕ)
    (hx : ∀ v ∈ V, L ≤ x v) (hr : ∀ v ∈ V, r v < K (x v))
    (hit : ∀ v ∈ V, ∀ t : Fin N, K (s (x v) + r v + t.val) = (v t).val + 1)
    (k : Fin n) (hk : k.val < L) :
    V.card ≤ (∑ u ∈ U, ((u k).val+1)) + ∑ u ∈ Q, ((u k).val+1) := by
  have hQ : Q ⊆ U := fun u h => ((hq u).mp h).1
  have dig := letters pos zero step run
  have first : ∀ u ∈ U, ∃ i : ℕ, ∀ t : Fin n, K (i+t.val) = (u t).val + 1 :=
    fun u h => (hu u).mp h
  choose! start start_ok using first
  let a := fun v => x v - k.val
  let src := fun v (t : Fin n) =>
    (⟨K (a v + t.val) - 1, by have := dig (a v + t.val); omega⟩ : Fin 2)
  have read (v) (t : Fin n) : K (a v + t.val) = (src v t).val + 1 := by
    dsimp [src]
    have := dig (a v + t.val)
    omega
  have hu' : ∀ v ∈ V, src v ∈ U := fun v _ => (hu _).mpr ⟨a v, read v⟩
  have at_k (v) (hv : v ∈ V) : a v + k.val = x v :=
    Nat.sub_add_cancel (by have := hx v hv; omega)
  apply count_codes U Q V hQ (fun u => (u k).val+1) (fun u => start u % 2)
    src (fun v => a v % 2) r hu' (fun _ _ => Nat.mod_lt _ (by decide))
  · intro v hv
    rw [← read v k, at_k v hv]
    exact hr v hv
  · intro v hv notQ
    apply marker_phase marker _ (read v) (start_ok _ (hu' v hv))
    by_contra bad
    exact notQ ((hq _).mpr ⟨hu' v hv, bad⟩)
  · intro v hv w hw he hp hrw
    have agree : ∀ i < n, K (a v+i) = K (a w+i) := by
      intro i hi
      exact (read v ⟨i,hi⟩).trans (by rw [he]; exact (read w ⟨i,hi⟩).symm)
    have room : s (a v + k.val) + r v + N ≤ s (a v+n) := by
      have env := (cut_strict pos step).monotone
        (show x v + (n-L) ≤ a v+n by have := at_k v hv; omega)
      have := long (x v)
      have := hr v hv
      have := dig (x v)
      rw [at_k v hv]
      omega
    have same := same_output pos zero step run agree hp k.isLt.le room
    rw [at_k v hv, at_k w hw] at same
    funext t
    have hs := same t.val t.isLt
    rw [hit v hv t, hrw, hit w hw t] at hs
    exact Fin.ext (Nat.add_right_cancel hs)

include pos zero step run in
private lemma cost_bound {n L : ℕ} (hLn : L ≤ n) (hL : 307200 ≤ L)
    (u : Fin n → Fin 2) {i : ℕ}
    (hu : ∀ t : Fin n, K (i+t.val) = (u t).val + 1) :
    25 * (∑ k : Fin L, ((u (Fin.castLE hLn k)).val + 1)) ≤ 39 * L := by
  have sumcut (d : ℕ) : s i + (∑ z ∈ range d, K (i+z)) = s (i+d) := by
    induction d with
    | zero => simp
    | succ d ih => rw [sum_range_succ, ← Nat.add_assoc, ih, ← Nat.add_assoc i, step]
  have ct := sumcut L
  rw [← Fin.sum_univ_eq_sum_range] at ct
  have hs : (∑ k : Fin L, ((u (Fin.castLE hLn k)).val + 1)) = ∑ k : Fin L, K (i+k.val) :=
    sum_congr rfl fun k _ => (hu (Fin.castLE hLn k)).symm
  have bound := (interval_estimate pos zero step run i (i+L) (by omega)).2
  rw [hs]
  omega

/- Suppose that N+1 symbols fit in the expansion of any n-L
consecutive letters. In the first L runs we might not have enough
left context, so set these output positions aside. -/
include pos zero step run in
private lemma one_scale {L n N m : ℕ} {U Q : Finset (Fin n → Fin 2)}
    {W : Finset (Fin N → Fin 2)}
    (marker : ∀ a, (∀ t < m, K (a+t) = K t) → a % 2 = 0)
    (hu : ∀ u, u ∈ U ↔ ∃ i : ℕ, ∀ t : Fin n, K (i+t.val) = (u t).val + 1)
    (hq : ∀ u, u ∈ Q ↔ u ∈ U ∧ ¬ ∃ r : ℕ, ∃ hr : r+m ≤ n, ∀ t : Fin m,
      (u ⟨r+t.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left t.isLt r) hr⟩).val + 1 = K t.val)
    (hw : ∀ w ∈ W, ∃ i : ℕ, ∀ t : Fin N, K (i+t.val) = (w t).val + 1)
    (hL : 307200 ≤ L) (hLn : L ≤ n)
    (long : ∀ i, s i + N + 1 ≤ s (i + (n-L))) :
    25 * W.card ≤ 50 * L + 39 * (U.card + Q.card) := by
  have hs := cut_strict pos step
  choose! j hj using hw
  let V := W.filter (fun v => s L ≤ j v)
  have early : (W.filter fun v => ¬s L ≤ j v).card ≤ 2*L := by
    have size : s L ≤ 2*L := by
      have hh := upper_gap pos zero step run 1 0 L
      simpa only [Function.iterate_one, pow_one, Nat.zero_add, zero] using hh
    refine le_trans ?_ size
    refine le_trans ?_ (card_range (s L)).le
    apply card_le_card_of_injOn j
    · intro v hv
      exact mem_range.mpr (Nat.lt_of_not_le (mem_filter.mp hv).2)
    · intro v hv w hw' he
      funext t
      have h₁ := hj v (mem_filter.mp hv).1 t
      have h₂ := hj w (mem_filter.mp hw').1 t
      rw [he, h₂] at h₁
      exact Fin.ext (Nat.add_right_cancel h₁.symm)
  have rep : ∀ v ∈ V, ∃ x r : ℕ, L ≤ x ∧ r < K x ∧
      ∀ t : Fin N, K (s x + r + t.val) = (v t).val + 1 := by
    intro v hv
    obtain ⟨inW, deep⟩ := mem_filter.mp hv
    obtain ⟨x, hlo, hhi⟩ := locate zero hs (j v)
    have le : L ≤ x := Nat.le_of_lt_succ (hs.lt_iff_lt.mp (lt_of_le_of_lt deep hhi))
    rw [step] at hhi
    refine ⟨x, j v - s x, le, by omega, ?_⟩
    rw [Nat.add_sub_cancel' hlo]
    exact hj v inW
  choose! x r hr using rep
  have hQ : Q ⊆ U := fun u h => ((hq u).mp h).1
  have avg : 25 * V.card ≤ 39 * (U.card + Q.card) := by
    apply average_codes U Q hQ (show 0 < L by omega)
      (fun k u => (u (Fin.castLE hLn k)).val + 1)
    · intro k
      exact count_at_shift pos zero step run marker hu hq long x r
        (fun v hv => (hr v hv).1) (fun v hv => (hr v hv).2.1) (fun v hv => (hr v hv).2.2)
        (Fin.castLE hLn k) k.isLt
    · intro u uin
      obtain ⟨i, hi⟩ := (hu u).mp uin
      exact cost_bound pos zero step run hLn hL u hi
  have size := card_filter_add_card_filter_not (s := W) (fun v => s L ≤ j v)
  unfold V at avg
  omega

end Runs

/-- Merging the two counting estimates costs a factor of 156/75.
At the smaller scale n even the slightly larger factor 157/75 is
absorbed by the square of the change of scale. -/
private lemma quadratic_bound (P Q : ℕ → ℕ) {L C : ℕ} (hL : 0 < L)
    (avoid : ∀ n, 0 < n → 3*Q n ≤ P n + C*n^2)
    (growth : ∀ N, 4000*L ≤ N → ∀ n, n = 69*N/100 →
      25*P N ≤ 50*L + 39*(P n + Q n)) :
    ∃ D : ℕ, ∀ N : ℕ, 0 < N → P N ≤ D*N^2 := by
  let D := (∑ i ∈ range (4000*L), P i) + 150*(C+L)
  have cover : 150*(C+L) ≤ D := Nat.le_add_left _ _
  refine ⟨D, ?_⟩
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro hN
    by_cases small : N < 4000*L
    · have le : P N ≤ ∑ i ∈ range (4000*L), P i :=
        single_le_sum (f := P) (fun _ _ => Nat.zero_le _) (mem_range.mpr small)
      apply le.trans
      exact (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right D (by positivity))
    let n := 69*N/100
    have hn : 0 < n := by unfold n; omega
    have sn : n < N := by unfold n; omega
    have scales : 157*n^2 ≤ 75*N^2 := by
      have h := Nat.pow_le_pow_left (show 100*n ≤ 69*N by unfold n; omega) 2
      rw [mul_pow, mul_pow] at h
      norm_num at h
      omega
    have allowance : 150*L + 39*(C*n^2) ≤ D*n^2 := by
      have h := Nat.mul_le_mul_right (n^2) cover
      have f := Nat.le_mul_of_pos_right L (show 0 < n^2 by positivity)
      rw [Nat.mul_assoc, Nat.add_mul] at h
      omega
    have recurrence := growth N (by omega) n rfl
    have density := avoid n hn
    have prior := ih n sn hn
    have final := Nat.mul_le_mul_left D scales
    rw [Nat.mul_left_comm D 157, Nat.mul_left_comm D 75] at final
    omega

/-- If any exchanged block is absent, a single prefix (of length i+n)
gives an obstruction expressed entirely in terms of factor counts. -/
theorem missing_swap {K : ℕ → ℕ} (hK : IsKolakoski K) {i n : ℕ}
    (missing : ¬ ∃ j, ∀ t < n, K (j+t) = 3 - K (i+t)) :
    let U := fun d : ℕ => (univ : Finset (Fin d → Fin 2)).filter fun u =>
      ∃ a : ℕ, ∀ t : Fin d, K (a+t.val) = (u t).val + 1
    let m := i+n
    let Q := fun d : ℕ => (U d).filter fun u => ¬ ∃ r : ℕ, ∃ hr : r+m ≤ d, ∀ t : Fin m,
      (u ⟨r+t.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left t.isLt r) hr⟩).val + 1 = K t.val
    ∀ N : ℕ, 4000*307200 ≤ N → ∀ d, d = 69*N/100 →
      25*(U N).card ≤ 50*307200 + 39*((U d).card + (Q d).card) := by
  obtain ⟨pos, s, zero, step, run⟩ := hK
  have mark := even_marker pos zero step run missing
  intro U m Q N hN d hd
  refine one_scale pos zero step run mark (fun _ => mem_filter.trans ?_)
    (fun _ => mem_filter) (fun _ hw => (mem_filter.mp hw).2) le_rfl (by omega) ?_
  · simp only [mem_univ, true_and]
  · intro x
    have := (interval_estimate pos zero step run x (x+(d-307200)) (by omega)).1
    omega

/-- The number of distinct length-n factors has no quadratic upper
bound. Encode the two letters by 0 and 1, respectively. -/
def H1 : Prop :=
  ∀ K, IsKolakoski K → ∀ C : ℕ, ∃ n : ℕ, 0 < n ∧
    C*n^2 < ((univ : Finset (Fin n → Fin 2)).filter fun u =>
      ∃ i : ℕ, ∀ t : Fin n, K (i+t.val) = (u t).val + 1).card

/-- For each fixed prefix, at most one third of the distinct factors
can avoid it, up to a quadratic error whose constant may depend on
the prefix. An occurrence can start at any offset r, including n-m. -/
def H2 : Prop :=
  ∀ K, IsKolakoski K → ∀ m : ℕ, ∃ C : ℕ, ∀ n : ℕ, 0 < n →
    let U := (univ : Finset (Fin n → Fin 2)).filter fun u =>
      ∃ i : ℕ, ∀ t : Fin n, K (i+t.val) = (u t).val + 1
    let Q := U.filter fun u => ¬ ∃ r : ℕ, ∃ hr : r+m ≤ n, ∀ t : Fin m,
      (u ⟨r+t.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left t.isLt r) hr⟩).val + 1 = K t.val
    3*Q.card ≤ U.card + C*n^2

theorem main : H1 → H2 → type_of% @OMA.S_kolakoski_complement.main := by
  intro many avoid K hK i n
  by_contra missing
  let U := fun d : ℕ => (univ : Finset (Fin d → Fin 2)).filter fun u =>
    ∃ a : ℕ, ∀ t : Fin d, K (a+t.val) = (u t).val + 1
  let m := i+n
  let Q := fun d : ℕ => (U d).filter fun u => ¬ ∃ r : ℕ, ∃ hr : r+m ≤ d, ∀ t : Fin m,
    (u ⟨r+t.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left t.isLt r) hr⟩).val + 1 = K t.val
  obtain ⟨C, hc⟩ := avoid K hK m
  obtain ⟨D, hD⟩ := quadratic_bound (fun d => (U d).card) (fun d => (Q d).card)
    (C := C) (show 0 < 307200 by decide) hc (missing_swap hK missing)
  obtain ⟨d, hd, large⟩ := many K hK D
  exact (not_lt_of_ge (hD d hd)) large

end OMA.R_kolakoski_complement_R2
