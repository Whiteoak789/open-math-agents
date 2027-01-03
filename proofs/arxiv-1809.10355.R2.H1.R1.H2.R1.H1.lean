import OMAReductions.R_arxiv_1809_10355_R2_H1_R1_H2_R1

namespace K6Rainbow

inductive C3 : Type
  | c0 | c1 | c2
  deriving DecidableEq

def C3.eqb : C3 → C3 → Bool
  | .c0, .c0 => true
  | .c1, .c1 => true
  | .c2, .c2 => true
  | _, _ => false

lemma C3.eqb_eq_true (x y : C3) : x.eqb y = true ↔ x = y := by
  cases x <;> cases y <;> decide

def c3ToFin : C3 → Fin 3
  | .c0 => 0
  | .c1 => 1
  | .c2 => 2

def finToC3 : Fin 3 → C3
  | ⟨0, _⟩ => .c0
  | ⟨1, _⟩ => .c1
  | ⟨2, _⟩ => .c2

lemma c3ToFin_finToC3 (i : Fin 3) : c3ToFin (finToC3 i) = i := by
  fin_cases i <;> rfl

lemma finToC3_c3ToFin (x : C3) : finToC3 (c3ToFin x) = x := by
  cases x <;> rfl

def d3 : C3 → C3 → C3 → Bool
  | .c0, .c1, .c2 => true
  | .c0, .c2, .c1 => true
  | .c1, .c0, .c2 => true
  | .c1, .c2, .c0 => true
  | .c2, .c0, .c1 => true
  | .c2, .c1, .c0 => true
  | _, _, _ => false

lemma d3_iff (x y z : C3) : d3 x y z = true ↔ x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  cases x <;> cases y <;> cases z <;> decide

inductive I9 : Type
  | i0 | i1 | i2 | i3 | i4 | i5 | i6 | i7 | i8
  deriving DecidableEq

def I9.toFin : I9 → Fin 9
  | .i0 => 0 | .i1 => 1 | .i2 => 2 | .i3 => 3 | .i4 => 4
  | .i5 => 5 | .i6 => 6 | .i7 => 7 | .i8 => 8

def I9.ofFin : Fin 9 → I9
  | ⟨0, _⟩ => .i0 | ⟨1, _⟩ => .i1 | ⟨2, _⟩ => .i2 | ⟨3, _⟩ => .i3 | ⟨4, _⟩ => .i4
  | ⟨5, _⟩ => .i5 | ⟨6, _⟩ => .i6 | ⟨7, _⟩ => .i7 | ⟨8, _⟩ => .i8

def I9.equivFin9 : I9 ≃ Fin 9 where
  toFun := I9.toFin
  invFun := I9.ofFin
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype I9 := Fintype.ofEquiv (Fin 9) I9.equivFin9.symm

def all5 : List (Fin 5) := [0, 1, 2, 3, 4]
def all6 : List (Fin 6) := [0, 1, 2, 3, 4, 5]
def all15 : List (Fin 15) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]

lemma mem_all5 (t : Fin 5) : t ∈ all5 := by fin_cases t <;> decide
lemma mem_all6 (v : Fin 6) : v ∈ all6 := by fin_cases v <;> decide
lemma mem_all15 (k : Fin 15) : k ∈ all15 := by fin_cases k <;> decide

def edgePair : Fin 15 → Fin 6 × Fin 6
  | ⟨0, _⟩ => (0, 1) | ⟨1, _⟩ => (0, 2) | ⟨2, _⟩ => (0, 3) | ⟨3, _⟩ => (0, 4) | ⟨4, _⟩ => (0, 5)
  | ⟨5, _⟩ => (1, 2) | ⟨6, _⟩ => (1, 3) | ⟨7, _⟩ => (1, 4) | ⟨8, _⟩ => (1, 5)
  | ⟨9, _⟩ => (2, 3) | ⟨10, _⟩ => (2, 4) | ⟨11, _⟩ => (2, 5)
  | ⟨12, _⟩ => (3, 4) | ⟨13, _⟩ => (3, 5) | ⟨14, _⟩ => (4, 5)

def edgeSym (k : Fin 15) : Sym2 (Fin 6) :=
  s((edgePair k).1, (edgePair k).2)

def pairToEdge (u v : Fin 6) : Fin 15 :=
  let a := if u.val ≤ v.val then u.val else v.val
  let b := if u.val ≤ v.val then v.val else u.val
  match a, b with
  | 0, 1 => 0 | 0, 2 => 1 | 0, 3 => 2 | 0, 4 => 3 | 0, 5 => 4
  | 1, 2 => 5 | 1, 3 => 6 | 1, 4 => 7 | 1, 5 => 8
  | 2, 3 => 9 | 2, 4 => 10 | 2, 5 => 11
  | 3, 4 => 12 | 3, 5 => 13 | 4, 5 => 14
  | _, _ => 0

lemma edgePair_ne (k : Fin 15) : (edgePair k).1 ≠ (edgePair k).2 := by
  fin_cases k <;> decide

lemma pairToEdge_comm (u v : Fin 6) : pairToEdge u v = pairToEdge v u := by
  fin_cases u <;> fin_cases v <;> decide

lemma pairToEdge_edgePair (k : Fin 15) : pairToEdge (edgePair k).1 (edgePair k).2 = k := by
  fin_cases k <;> decide

lemma edgeSym_pairToEdge (u v : Fin 6) (h : u ≠ v) : edgeSym (pairToEdge u v) = s(u, v) := by
  fin_cases u <;> fin_cases v <;> first | exact absurd rfl h | decide

lemma edgeSym_injective : Function.Injective edgeSym := by
  intro a b h
  fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; revert h; decide)

lemma ne_of_edgeSym_eq (k : Fin 15) (u v : Fin 6) (hk : edgeSym k = s(u, v)) : u ≠ v := by
  intro heq; subst heq
  have h1 : (edgePair k).1 ∈ s(u, u) := by rw [← hk]; exact Sym2.mem_mk_left _ _
  have h2 : (edgePair k).2 ∈ s(u, u) := by rw [← hk]; exact Sym2.mem_mk_right _ _
  simp only [Sym2.mem_iff, or_self] at h1 h2
  exact edgePair_ne k (h1.trans h2.symm)

lemma mem_top_iff_exists_edgeSym (e : Sym2 (Fin 6)) :
    e ∈ (⊤ : SimpleGraph (Fin 6)).edgeSet ↔ ∃ k : Fin 15, edgeSym k = e := by
  induction e using Sym2.ind with
  | _ u v =>
    simp only [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]
    constructor
    · intro huv; exact ⟨pairToEdge u v, edgeSym_pairToEdge u v huv⟩
    · rintro ⟨k, hk⟩; exact ne_of_edgeSym_eq k u v hk

-- Decompositions
structure D15 where
  e0 : C3
  e1 : C3
  e2 : C3
  e3 : C3
  e4 : C3
  e5 : C3
  e6 : C3
  e7 : C3
  e8 : C3
  e9 : C3
  e10 : C3
  e11 : C3
  e12 : C3
  e13 : C3
  e14 : C3

def D15.get (d : D15) : Fin 15 → C3
  | ⟨0, _⟩ => d.e0 | ⟨1, _⟩ => d.e1 | ⟨2, _⟩ => d.e2 | ⟨3, _⟩ => d.e3 | ⟨4, _⟩ => d.e4
  | ⟨5, _⟩ => d.e5 | ⟨6, _⟩ => d.e6 | ⟨7, _⟩ => d.e7 | ⟨8, _⟩ => d.e8 | ⟨9, _⟩ => d.e9
  | ⟨10, _⟩ => d.e10 | ⟨11, _⟩ => d.e11 | ⟨12, _⟩ => d.e12 | ⟨13, _⟩ => d.e13 | ⟨14, _⟩ => d.e14

def graphOf (d : D15) (col : C3) : SimpleGraph (Fin 6) where
  Adj u v := u ≠ v ∧ d.get (pairToEdge u v) = col
  symm := ⟨fun u v h => ⟨h.1.symm, by rw [pairToEdge_comm]; exact h.2⟩⟩
  loopless := ⟨fun u h => h.1 rfl⟩

lemma mem_edgeSet_graphOf (d : D15) (col : C3) (e : Sym2 (Fin 6)) :
    e ∈ (graphOf d col).edgeSet ↔ ∃ k : Fin 15, edgeSym k = e ∧ d.get k = col := by
  induction e using Sym2.ind with
  | _ u v =>
    simp only [SimpleGraph.mem_edgeSet, graphOf]
    constructor
    · rintro ⟨huv, hc⟩; exact ⟨pairToEdge u v, edgeSym_pairToEdge u v huv, hc⟩
    · rintro ⟨k, hk, hc⟩
      have huv := ne_of_edgeSym_eq k u v hk
      refine ⟨huv, ?_⟩
      have hk' : pairToEdge u v = k := edgeSym_injective (by rw [edgeSym_pairToEdge u v huv, hk])
      rw [hk']; exact hc

def countColor (d : D15) (col : C3) : Nat :=
  (d.e0.eqb col).toNat + (d.e1.eqb col).toNat + (d.e2.eqb col).toNat +
  (d.e3.eqb col).toNat + (d.e4.eqb col).toNat + (d.e5.eqb col).toNat +
  (d.e6.eqb col).toNat + (d.e7.eqb col).toNat + (d.e8.eqb col).toNat +
  (d.e9.eqb col).toNat + (d.e10.eqb col).toNat + (d.e11.eqb col).toNat +
  (d.e12.eqb col).toNat + (d.e13.eqb col).toNat + (d.e14.eqb col).toNat

def count5 (d : D15) (col : C3) : Bool :=
  countColor d col == 5

lemma countColor_eq_card (d : D15) (col : C3) :
    countColor d col = (Finset.univ.filter (fun k : Fin 15 => d.get k = col)).card := by
  rw [Finset.card_filter]
  have hcongr : ∑ k ∈ (Finset.univ : Finset (Fin 15)), (if d.get k = col then 1 else 0) =
      ∑ k ∈ (Finset.univ : Finset (Fin 15)), ((d.get k).eqb col).toNat :=
    Finset.sum_congr rfl fun k _ => by cases d.get k <;> cases col <;> decide
  rw [hcongr]
  have hu : (Finset.univ : Finset (Fin 15)) =
      {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14} := by decide
  rw [hu]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  simp only [countColor, D15.get]
  omega

lemma card_edgeSet_graphOf (d : D15) (col : C3) :
    Nat.card ↑(graphOf d col).edgeSet = countColor d col := by
  have hset : (graphOf d col).edgeSet =
      ↑((Finset.univ.filter (fun k : Fin 15 => d.get k = col)).image edgeSym) := by
    ext e
    simp only [mem_edgeSet_graphOf, Finset.coe_image, Set.mem_image, Finset.mem_coe,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, hk, hc⟩; exact ⟨k, hc, hk⟩
    · rintro ⟨k, hc, hk⟩; exact ⟨k, hk, hc⟩
  rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset,
    Finset.card_image_of_injective _ edgeSym_injective, countColor_eq_card]

structure V6 where
  v0 : Bool
  v1 : Bool
  v2 : Bool
  v3 : Bool
  v4 : Bool
  v5 : Bool

def V6.get (s : V6) : Fin 6 → Bool
  | ⟨0, _⟩ => s.v0 | ⟨1, _⟩ => s.v1 | ⟨2, _⟩ => s.v2
  | ⟨3, _⟩ => s.v3 | ⟨4, _⟩ => s.v4 | ⟨5, _⟩ => s.v5

def stepV6 (d : D15) (col : C3) (s : V6) : V6 :=
  let e0 := d.e0.eqb col; let e1 := d.e1.eqb col; let e2 := d.e2.eqb col
  let e3 := d.e3.eqb col; let e4 := d.e4.eqb col
  let e5 := d.e5.eqb col; let e6 := d.e6.eqb col; let e7 := d.e7.eqb col; let e8 := d.e8.eqb col
  let e9 := d.e9.eqb col; let e10 := d.e10.eqb col; let e11 := d.e11.eqb col
  let e12 := d.e12.eqb col; let e13 := d.e13.eqb col; let e14 := d.e14.eqb col
  { v0 := s.v0 || (s.v1 && e0) || (s.v2 && e1) || (s.v3 && e2) || (s.v4 && e3) || (s.v5 && e4)
    v1 := s.v1 || (s.v0 && e0) || (s.v2 && e5) || (s.v3 && e6) || (s.v4 && e7) || (s.v5 && e8)
    v2 := s.v2 || (s.v0 && e1) || (s.v1 && e5) || (s.v3 && e9) || (s.v4 && e10) || (s.v5 && e11)
    v3 := s.v3 || (s.v0 && e2) || (s.v1 && e6) || (s.v2 && e9) || (s.v4 && e12) || (s.v5 && e13)
    v4 := s.v4 || (s.v0 && e3) || (s.v1 && e7) || (s.v2 && e10) || (s.v3 && e12) || (s.v5 && e14)
    v5 := s.v5 || (s.v0 && e4) || (s.v1 && e8) || (s.v2 && e11) || (s.v3 && e13) || (s.v4 && e14) }

def isConnV6 (d : D15) (col : C3) : Bool :=
  let s0 : V6 := ⟨true, false, false, false, false, false⟩
  let s1 := stepV6 d col s0
  let s2 := stepV6 d col s1
  let s3 := stepV6 d col s2
  let s4 := stepV6 d col s3
  let s5 := stepV6 d col s4
  s5.v0 && s5.v1 && s5.v2 && s5.v3 && s5.v4 && s5.v5

def isValidD15 (d : D15) : Bool :=
  count5 d .c0 && count5 d .c1 && count5 d .c2 &&
  isConnV6 d .c0 && isConnV6 d .c1 && isConnV6 d .c2

private lemma reach_step_edge (d : D15) (col : C3) (u v : Fin 6) (k : Fin 15)
    (huv : u ≠ v) (hk : pairToEdge u v = k)
    (hu : (graphOf d col).Reachable 0 u) (he : d.get k = col) :
    (graphOf d col).Reachable 0 v := by
  have hadj : (graphOf d col).Adj u v := ⟨huv, by rw [hk]; exact he⟩
  exact hu.trans hadj.reachable

lemma stepV6_sound (d : D15) (col : C3) (s : V6)
    (hs : ∀ v : Fin 6, s.get v = true → (graphOf d col).Reachable 0 v) :
    ∀ v : Fin 6, (stepV6 d col s).get v = true → (graphOf d col).Reachable 0 v := by
  intro v hv
  fin_cases v
  · simp only [stepV6, V6.get, Bool.or_eq_true, Bool.and_eq_true, C3.eqb_eq_true] at hv
    rcases hv with ((((h | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩
    · exact hs 0 h
    · exact reach_step_edge d col 1 0 0 (by decide) (by decide) (hs 1 h1) h2
    · exact reach_step_edge d col 2 0 1 (by decide) (by decide) (hs 2 h1) h2
    · exact reach_step_edge d col 3 0 2 (by decide) (by decide) (hs 3 h1) h2
    · exact reach_step_edge d col 4 0 3 (by decide) (by decide) (hs 4 h1) h2
    · exact reach_step_edge d col 5 0 4 (by decide) (by decide) (hs 5 h1) h2
  · simp only [stepV6, V6.get, Bool.or_eq_true, Bool.and_eq_true, C3.eqb_eq_true] at hv
    rcases hv with ((((h | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩
    · exact hs 1 h
    · exact reach_step_edge d col 0 1 0 (by decide) (by decide) (hs 0 h1) h2
    · exact reach_step_edge d col 2 1 5 (by decide) (by decide) (hs 2 h1) h2
    · exact reach_step_edge d col 3 1 6 (by decide) (by decide) (hs 3 h1) h2
    · exact reach_step_edge d col 4 1 7 (by decide) (by decide) (hs 4 h1) h2
    · exact reach_step_edge d col 5 1 8 (by decide) (by decide) (hs 5 h1) h2
  · simp only [stepV6, V6.get, Bool.or_eq_true, Bool.and_eq_true, C3.eqb_eq_true] at hv
    rcases hv with ((((h | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩
    · exact hs 2 h
    · exact reach_step_edge d col 0 2 1 (by decide) (by decide) (hs 0 h1) h2
    · exact reach_step_edge d col 1 2 5 (by decide) (by decide) (hs 1 h1) h2
    · exact reach_step_edge d col 3 2 9 (by decide) (by decide) (hs 3 h1) h2
    · exact reach_step_edge d col 4 2 10 (by decide) (by decide) (hs 4 h1) h2
    · exact reach_step_edge d col 5 2 11 (by decide) (by decide) (hs 5 h1) h2
  · simp only [stepV6, V6.get, Bool.or_eq_true, Bool.and_eq_true, C3.eqb_eq_true] at hv
    rcases hv with ((((h | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩
    · exact hs 3 h
    · exact reach_step_edge d col 0 3 2 (by decide) (by decide) (hs 0 h1) h2
    · exact reach_step_edge d col 1 3 6 (by decide) (by decide) (hs 1 h1) h2
    · exact reach_step_edge d col 2 3 9 (by decide) (by decide) (hs 2 h1) h2
    · exact reach_step_edge d col 4 3 12 (by decide) (by decide) (hs 4 h1) h2
    · exact reach_step_edge d col 5 3 13 (by decide) (by decide) (hs 5 h1) h2
  · simp only [stepV6, V6.get, Bool.or_eq_true, Bool.and_eq_true, C3.eqb_eq_true] at hv
    rcases hv with ((((h | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩
    · exact hs 4 h
    · exact reach_step_edge d col 0 4 3 (by decide) (by decide) (hs 0 h1) h2
    · exact reach_step_edge d col 1 4 7 (by decide) (by decide) (hs 1 h1) h2
    · exact reach_step_edge d col 2 4 10 (by decide) (by decide) (hs 2 h1) h2
    · exact reach_step_edge d col 3 4 12 (by decide) (by decide) (hs 3 h1) h2
    · exact reach_step_edge d col 5 4 14 (by decide) (by decide) (hs 5 h1) h2
  · simp only [stepV6, V6.get, Bool.or_eq_true, Bool.and_eq_true, C3.eqb_eq_true] at hv
    rcases hv with ((((h | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩
    · exact hs 5 h
    · exact reach_step_edge d col 0 5 4 (by decide) (by decide) (hs 0 h1) h2
    · exact reach_step_edge d col 1 5 8 (by decide) (by decide) (hs 1 h1) h2
    · exact reach_step_edge d col 2 5 11 (by decide) (by decide) (hs 2 h1) h2
    · exact reach_step_edge d col 3 5 13 (by decide) (by decide) (hs 3 h1) h2
    · exact reach_step_edge d col 4 5 14 (by decide) (by decide) (hs 4 h1) h2

lemma isConnV6_connected (d : D15) (col : C3) (h : isConnV6 d col = true) :
    (graphOf d col).Connected := by
  have h0 : ∀ v : Fin 6, (V6.mk true false false false false false).get v = true →
      (graphOf d col).Reachable 0 v := by
    intro v hv; fin_cases v
    · exact SimpleGraph.Reachable.refl 0
    all_goals simp [V6.get] at hv
  have h5 := stepV6_sound d col _ (stepV6_sound d col _ (stepV6_sound d col _
    (stepV6_sound d col _ (stepV6_sound d col _ h0))))
  simp only [isConnV6, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨hv0, hv1⟩, hv2⟩, hv3⟩, hv4⟩, hv5⟩
  have hall : ∀ v : Fin 6, (graphOf d col).Reachable 0 v := by
    intro v; fin_cases v
    · exact h5 0 hv0
    · exact h5 1 hv1
    · exact h5 2 hv2
    · exact h5 3 hv3
    · exact h5 4 hv4
    · exact h5 5 hv5
  exact ⟨fun u v => (hall u).symm.trans (hall v)⟩

lemma isValidD15_isTree (d : D15) (h : isValidD15 d = true) (col : C3) :
    (graphOf d col).IsTree := by
  simp only [isValidD15, count5, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, hk0⟩, hk1⟩, hk2⟩
  rw [SimpleGraph.isTree_iff_connected_and_card, card_edgeSet_graphOf, Nat.card_eq_fintype_card,
    Fintype.card_fin]
  cases col
  · exact ⟨isConnV6_connected d .c0 hk0, by omega⟩
  · exact ⟨isConnV6_connected d .c1 hk1, by omega⟩
  · exact ⟨isConnV6_connected d .c2 hk2, by omega⟩

-- Permutations on Fin 6
structure P6 where
  p0 : Fin 6
  p1 : Fin 6
  p2 : Fin 6
  p3 : Fin 6
  p4 : Fin 6
  p5 : Fin 6

def P6.get (p : P6) : Fin 6 → Fin 6
  | ⟨0, _⟩ => p.p0 | ⟨1, _⟩ => p.p1 | ⟨2, _⟩ => p.p2
  | ⟨3, _⟩ => p.p3 | ⟨4, _⟩ => p.p4 | ⟨5, _⟩ => p.p5

def P6.isBij (p : P6) : Bool :=
  all6.all (fun y => all6.any (fun x => p.get x == y))

lemma P6.bijective_of_isBij (p : P6) (h : p.isBij = true) : Function.Bijective p.get := by
  have hsurj : Function.Surjective p.get := by
    intro y
    simp only [P6.isBij, List.all_eq_true, List.any_eq_true, beq_iff_eq] at h
    rcases h y (mem_all6 y) with ⟨x, _, hx⟩
    exact ⟨x, hx⟩
  exact ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩

noncomputable def P6.toEquiv (p : P6) (h : p.isBij = true) : Equiv.Perm (Fin 6) :=
  Equiv.ofBijective p.get (p.bijective_of_isBij h)

def mapEdge (p : Fin 6 → Fin 6) (k : Fin 15) : Fin 15 :=
  pairToEdge (p (edgePair k).1) (p (edgePair k).2)

lemma edgeSym_mapEdge (σ : Equiv.Perm (Fin 6)) (k : Fin 15) :
    edgeSym (mapEdge σ k) = Sym2.map σ (edgeSym k) := by
  simp only [mapEdge, edgeSym, Sym2.map_mk]
  exact edgeSym_pairToEdge _ _ (σ.injective.ne (edgePair_ne k))

lemma mapEdge_injective (σ : Equiv.Perm (Fin 6)) : Function.Injective (mapEdge σ) := by
  intro a b h
  apply edgeSym_injective
  apply Sym2.map.injective σ.injective
  rw [← edgeSym_mapEdge, ← edgeSym_mapEdge, h]

lemma mapEdge_comp (σ τ : Equiv.Perm (Fin 6)) (k : Fin 15) :
    mapEdge (σ.trans τ) k = mapEdge τ (mapEdge σ k) := by
  apply edgeSym_injective
  rw [edgeSym_mapEdge, edgeSym_mapEdge, edgeSym_mapEdge]
  simp only [edgeSym, Sym2.map_mk, Equiv.trans_apply]

-- Degrees and blockType
def hasInc (k : Fin 15) (v : Fin 6) : Bool :=
  (edgePair k).1 == v || (edgePair k).2 == v

lemma hasInc_iff (k : Fin 15) (v : Fin 6) : hasInc k v = true ↔ v ∈ edgeSym k := by
  simp only [hasInc, edgeSym, Bool.or_eq_true, beq_iff_eq, Sym2.mem_iff]
  tauto

def degOf (s : Finset (Fin 15)) (v : Fin 6) : Nat :=
  (s.filter (fun k => v ∈ edgeSym k)).card

lemma degOf_image_mapEdge (σ : Equiv.Perm (Fin 6)) (s : Finset (Fin 15)) (v : Fin 6) :
    degOf (s.image (mapEdge σ)) (σ v) = degOf s v := by
  simp only [degOf]
  rw [Finset.filter_image, Finset.card_image_of_injective _ (mapEdge_injective σ)]
  congr 1
  ext k
  simp only [Finset.mem_filter, edgeSym_mapEdge]
  constructor
  · rintro ⟨hk, hv⟩
    refine ⟨hk, ?_⟩
    rw [Sym2.mem_map] at hv
    rcases hv with ⟨w, hw, hweq⟩
    rw [← σ.injective hweq]; exact hw
  · rintro ⟨hk, hv⟩
    exact ⟨hk, Sym2.mem_map.mpr ⟨v, hv, rfl⟩⟩

def blockType (s : Finset (Fin 15)) : Fin 5 :=
  let d0 := degOf s 0; let d1 := degOf s 1; let d2 := degOf s 2
  let d3 := degOf s 3; let d4 := degOf s 4; let d5 := degOf s 5
  let dmax := max d0 (max d1 (max d2 (max d3 (max d4 d5))))
  let nd2 := (if d0 == 2 then 1 else 0) + (if d1 == 2 then 1 else 0) +
             (if d2 == 2 then 1 else 0) + (if d3 == 2 then 1 else 0) +
             (if d4 == 2 then 1 else 0) + (if d5 == 2 then 1 else 0)
  if dmax ≤ 1 then 0
  else if dmax == 3 then 2
  else if nd2 == 3 then 1
  else if nd2 == 2 then 3
  else 4

lemma blockType_eq_finset_form (s : Finset (Fin 15)) :
    blockType s =
      let dmax := Finset.univ.sup (degOf s)
      let nd2 := (Finset.univ.filter (fun v : Fin 6 => degOf s v = 2)).card
      if dmax ≤ 1 then 0
      else if dmax == 3 then 2
      else if nd2 == 3 then 1
      else if nd2 == 2 then 3
      else 4 := by
  have hsup : Finset.univ.sup (degOf s) =
      max (degOf s 0) (max (degOf s 1) (max (degOf s 2) (max (degOf s 3) (max (degOf s 4) (degOf s 5))))) := by
    have hu : (Finset.univ : Finset (Fin 6)) = {0, 1, 2, 3, 4, 5} := by decide
    rw [hu]
    simp only [Finset.sup_insert, Finset.sup_singleton]
  have hnd2 : (Finset.univ.filter (fun v : Fin 6 => degOf s v = 2)).card =
      (if degOf s 0 == 2 then 1 else 0) + (if degOf s 1 == 2 then 1 else 0) +
      (if degOf s 2 == 2 then 1 else 0) + (if degOf s 3 == 2 then 1 else 0) +
      (if degOf s 4 == 2 then 1 else 0) + (if degOf s 5 == 2 then 1 else 0) := by
    rw [Finset.card_filter]
    have hu : (Finset.univ : Finset (Fin 6)) = {0, 1, 2, 3, 4, 5} := by decide
    rw [hu]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    simp only [beq_iff_eq]
    omega
  simp only [blockType, hsup, hnd2]

lemma blockType_image_mapEdge (σ : Equiv.Perm (Fin 6)) (s : Finset (Fin 15)) :
    blockType (s.image (mapEdge σ)) = blockType s := by
  rw [blockType_eq_finset_form, blockType_eq_finset_form]
  have hsup : Finset.univ.sup (degOf (s.image (mapEdge σ))) = Finset.univ.sup (degOf s) := by
    conv_lhs => rw [← Finset.image_univ_of_surjective σ.surjective, Finset.sup_image]
    congr 1; funext v; exact degOf_image_mapEdge σ s v
  have hnd2 : (Finset.univ.filter (fun v : Fin 6 => degOf (s.image (mapEdge σ)) v = 2)).card =
      (Finset.univ.filter (fun v : Fin 6 => degOf s v = 2)).card := by
    conv_lhs => rw [← Finset.image_univ_of_surjective σ.surjective, Finset.filter_image,
      Finset.card_image_of_injective _ σ.injective]
    congr 1; ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, degOf_image_mapEdge]
  simp only [hsup, hnd2]

def degT (a b c : Fin 15) (v : Fin 6) : Nat :=
  (if hasInc a v then 1 else 0) + (if hasInc b v then 1 else 0) + (if hasInc c v then 1 else 0)

def tripleType (a b c : Fin 15) : Fin 5 :=
  let d0 := degT a b c 0; let d1 := degT a b c 1; let d2 := degT a b c 2
  let d3 := degT a b c 3; let d4 := degT a b c 4; let d5 := degT a b c 5
  let dmax := max d0 (max d1 (max d2 (max d3 (max d4 d5))))
  let nd2 := (if d0 == 2 then 1 else 0) + (if d1 == 2 then 1 else 0) +
             (if d2 == 2 then 1 else 0) + (if d3 == 2 then 1 else 0) +
             (if d4 == 2 then 1 else 0) + (if d5 == 2 then 1 else 0)
  if dmax ≤ 1 then 0
  else if dmax == 3 then 2
  else if nd2 == 3 then 1
  else if nd2 == 2 then 3
  else 4

lemma degT_eq_degOf {a b c : Fin 15} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (v : Fin 6) :
    degT a b c v = degOf {a, b, c} v := by
  simp only [degOf, degT, Finset.card_filter]
  rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
    Finset.sum_singleton]
  simp only [hasInc_iff]
  omega

lemma tripleType_eq_blockType {a b c : Fin 15} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    tripleType a b c = blockType {a, b, c} := by
  simp only [tripleType, blockType, degT_eq_degOf hab hac hbc]

def canonB0 : Fin 5 → Fin 15 × Fin 15 × Fin 15
  | ⟨0, _⟩ => (0, 9, 14)
  | ⟨1, _⟩ => (0, 1, 5)
  | ⟨2, _⟩ => (0, 1, 2)
  | ⟨3, _⟩ => (0, 5, 9)
  | ⟨4, _⟩ => (0, 1, 12)

lemma canonB0_nd (t : Fin 5) :
    (canonB0 t).1 ≠ (canonB0 t).2.1 ∧
    (canonB0 t).1 ≠ (canonB0 t).2.2 ∧
    (canonB0 t).2.1 ≠ (canonB0 t).2.2 := by
  fin_cases t <;> decide

def tripleEq (x y z : Fin 15) (t : Fin 15 × Fin 15 × Fin 15) : Bool :=
  let a := t.1; let b := t.2.1; let c := t.2.2
  (x == a || x == b || x == c) &&
  (y == a || y == b || y == c) &&
  (z == a || z == b || z == c)

lemma tripleEq_sound {x y z a b c : Fin 15} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h : tripleEq x y z (a, b, c) = true) :
    ({x, y, z} : Finset (Fin 15)) = {a, b, c} := by
  simp only [tripleEq, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨hx, hy⟩, hz⟩
  have hsub : ({x, y, z} : Finset (Fin 15)) ⊆ {a, b, c} := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk ⊢
    rcases hk with rfl | rfl | rfl <;> tauto
  have hcard1 : ({x, y, z} : Finset (Fin 15)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]),
      Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton]
  have hcard2 : ({a, b, c} : Finset (Fin 15)).card ≤ 3 :=
    le_trans (Finset.card_insert_le _ _)
      (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))
  exact Finset.eq_of_subset_of_card_le hsub (by omega)

lemma card_three_sorted {α : Type} [LinearOrder α] {s : Finset α} (hs : s.card = 3) :
    ∃ a b c : α, a < b ∧ b < c ∧ s = {a, b, c} := by
  rcases Finset.card_eq_three.mp hs with ⟨x, y, z, hxy, hxz, hyz, rfl⟩
  rcases lt_or_gt_of_ne hxy with h1 | h1 <;>
  rcases lt_or_gt_of_ne hxz with h2 | h2 <;>
  rcases lt_or_gt_of_ne hyz with h3 | h3
  · exact ⟨x, y, z, h1, h3, rfl⟩
  · exact ⟨x, z, y, h2, h3, by ext w; simp; tauto⟩
  · exact absurd (lt_trans h1 h3) (not_lt.mpr (le_of_lt h2))
  · exact ⟨z, x, y, h2, h1, by ext w; simp; tauto⟩
  · exact ⟨y, x, z, h1, h2, by ext w; simp; tauto⟩
  · exact absurd (lt_trans h3 h1) (not_lt.mpr (le_of_lt h2))
  · exact ⟨y, z, x, h3, h2, by ext w; simp; tauto⟩
  · exact ⟨z, y, x, h3, h1, by ext w; simp; tauto⟩

-- D9 & check9_sound
structure D9 where
  c0 : C3
  c1 : C3
  c2 : C3
  c3 : C3
  c4 : C3
  c5 : C3
  c6 : C3
  c7 : C3
  c8 : C3

def D9.get (d : D9) : I9 → C3
  | .i0 => d.c0 | .i1 => d.c1 | .i2 => d.c2
  | .i3 => d.c3 | .i4 => d.c4 | .i5 => d.c5
  | .i6 => d.c6 | .i7 => d.c7 | .i8 => d.c8

def isRainbowI9 (g : D9) (s : Finset I9) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → g.get x ≠ g.get y

lemma isRainbowI9_of_d3 (g : D9) {p q r : I9} (h : d3 (g.get p) (g.get q) (g.get r) = true) :
    isRainbowI9 g {p, q, r} := by
  rw [d3_iff] at h
  intro x hx y hy hxy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · exact absurd rfl hxy
  · exact h.1
  · exact h.2.1
  · exact h.1.symm
  · exact absurd rfl hxy
  · exact h.2.2
  · exact h.2.1.symm
  · exact h.2.2.symm
  · exact absurd rfl hxy

def check6 (ds : List D9) (a b c d e f : I9) : Bool :=
  let okPair (p q r s t u : I9) : Bool :=
    ds.any (fun g => d3 (g.get p) (g.get q) (g.get r) && d3 (g.get s) (g.get t) (g.get u))
  okPair a b c d e f &&
  okPair a b d c e f &&
  okPair a b e c d f &&
  okPair a b f c d e &&
  okPair a c d b e f &&
  okPair a c e b d f &&
  okPair a c f b d e &&
  okPair a d e b c f &&
  okPair a d f b c e &&
  okPair a e f b c d

def check9 (ds : List D9) : Bool :=
  let go (x y a b c d e f : I9) : Bool :=
    let ds' := ds.filter (fun g => d3 g.c0 (g.get x) (g.get y))
    check6 ds' a b c d e f
  go .i1 .i2 .i3 .i4 .i5 .i6 .i7 .i8 && go .i1 .i3 .i2 .i4 .i5 .i6 .i7 .i8 &&
  go .i1 .i4 .i2 .i3 .i5 .i6 .i7 .i8 && go .i1 .i5 .i2 .i3 .i4 .i6 .i7 .i8 &&
  go .i1 .i6 .i2 .i3 .i4 .i5 .i7 .i8 && go .i1 .i7 .i2 .i3 .i4 .i5 .i6 .i8 &&
  go .i1 .i8 .i2 .i3 .i4 .i5 .i6 .i7 &&
  go .i2 .i3 .i1 .i4 .i5 .i6 .i7 .i8 && go .i2 .i4 .i1 .i3 .i5 .i6 .i7 .i8 &&
  go .i2 .i5 .i1 .i3 .i4 .i6 .i7 .i8 && go .i2 .i6 .i1 .i3 .i4 .i5 .i7 .i8 &&
  go .i2 .i7 .i1 .i3 .i4 .i5 .i6 .i8 && go .i2 .i8 .i1 .i3 .i4 .i5 .i6 .i7 &&
  go .i3 .i4 .i1 .i2 .i5 .i6 .i7 .i8 && go .i3 .i5 .i1 .i2 .i4 .i6 .i7 .i8 &&
  go .i3 .i6 .i1 .i2 .i4 .i5 .i7 .i8 && go .i3 .i7 .i1 .i2 .i4 .i5 .i6 .i8 &&
  go .i3 .i8 .i1 .i2 .i4 .i5 .i6 .i7 &&
  go .i4 .i5 .i1 .i2 .i3 .i6 .i7 .i8 && go .i4 .i6 .i1 .i2 .i3 .i5 .i7 .i8 &&
  go .i4 .i7 .i1 .i2 .i3 .i5 .i6 .i8 && go .i4 .i8 .i1 .i2 .i3 .i5 .i6 .i7 &&
  go .i5 .i6 .i1 .i2 .i3 .i4 .i7 .i8 && go .i5 .i7 .i1 .i2 .i3 .i4 .i6 .i8 &&
  go .i5 .i8 .i1 .i2 .i3 .i4 .i6 .i7 &&
  go .i6 .i7 .i1 .i2 .i3 .i4 .i5 .i8 && go .i6 .i8 .i1 .i2 .i3 .i4 .i5 .i7 &&
  go .i7 .i8 .i1 .i2 .i3 .i4 .i5 .i6

private lemma okPair_sound (ds : List D9) {p q r s t u : I9} {s1 s2 : Finset I9}
    (h1 : s1 = {p, q, r}) (h2 : s2 = {s, t, u})
    (h : ds.any (fun g => d3 (g.get p) (g.get q) (g.get r) && d3 (g.get s) (g.get t) (g.get u)) = true) :
    ∃ g ∈ ds, isRainbowI9 g s1 ∧ isRainbowI9 g s2 := by
  rw [List.any_eq_true] at h
  rcases h with ⟨g, hg, hboth⟩
  rw [Bool.and_eq_true] at hboth
  exact ⟨g, hg, h1 ▸ isRainbowI9_of_d3 g hboth.1, h2 ▸ isRainbowI9_of_d3 g hboth.2⟩

private lemma compl_of_card6 {α : Type} [DecidableEq α] {U s1 s2 s3 : Finset α}
    (hd : Disjoint s1 s2) (hu : s1 ∪ s2 = U)
    (hdisj : Disjoint s1 s3) (hu' : s1 ∪ s3 = U) :
    s2 = s3 := by
  have h1 : s2 = U \ s1 := by rw [← hu, Finset.union_sdiff_cancel_left hd]
  have h2 : s3 = U \ s1 := by rw [← hu', Finset.union_sdiff_cancel_left hdisj]
  exact h1.trans h2.symm

lemma check6_sound (ds : List D9) (a b c d e f : I9)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (haf : a ≠ f)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hbf : b ≠ f)
    (hcd : c ≠ d) (hce : c ≠ e) (hcf : c ≠ f)
    (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f)
    (s1 s2 : Finset I9) (ha : a ∈ s1) (h1 : s1.card = 3)
    (hd : Disjoint s1 s2) (hu : s1 ∪ s2 = {a, b, c, d, e, f})
    (hchk : check6 ds a b c d e f = true) :
    ∃ g ∈ ds, isRainbowI9 g s1 ∧ isRainbowI9 g s2 := by
  have hcard_er : (s1.erase a).card = 2 := by rw [Finset.card_erase_of_mem ha, h1]
  rcases Finset.card_eq_two.mp hcard_er with ⟨x, y, hxy, hxy_eq⟩
  have hs1 : s1 = {a, x, y} := by rw [← Finset.insert_erase ha, hxy_eq]
  have hxa : x ≠ a := (Finset.mem_erase.mp (by rw [hxy_eq]; simp)).1
  have hya : y ≠ a := (Finset.mem_erase.mp (by rw [hxy_eq]; simp)).1
  have hx_mem : x ∈ ({b, c, d, e, f} : Finset I9) := by
    have hxu : x ∈ s1 ∪ s2 := Finset.mem_union_left _ (by rw [hs1]; simp)
    rw [hu] at hxu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxu ⊢
    rcases hxu with rfl | h | h | h | h | h
    · exact absurd rfl hxa
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  have hy_mem : y ∈ ({b, c, d, e, f} : Finset I9) := by
    have hyu : y ∈ s1 ∪ s2 := Finset.mem_union_left _ (by rw [hs1]; simp)
    rw [hu] at hyu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hyu ⊢
    rcases hyu with rfl | h | h | h | h | h
    · exact absurd rfl hya
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  simp only [check6, Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩, c10⟩
  have step : ∀ {p q r s t u : I9},
      s1 = {p, q, r} →
      Disjoint ({p, q, r} : Finset I9) {s, t, u} →
      ({p, q, r} : Finset I9) ∪ {s, t, u} = {a, b, c, d, e, f} →
      ds.any (fun g => d3 (g.get p) (g.get q) (g.get r) && d3 (g.get s) (g.get t) (g.get u)) = true →
      ∃ g ∈ ds, isRainbowI9 g s1 ∧ isRainbowI9 g s2 := by
    intro p q r s t u hs1' hdj hun hok
    exact okPair_sound ds hs1' (compl_of_card6 hd hu (hs1' ▸ hdj) (hs1' ▸ hun)) hok
  have hs1_swap : s1 = {a, y, x} := by rw [hs1]; ext w; simp [or_comm]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx_mem hy_mem
  have mk_dj : ∀ {p q r s t u : I9},
      p ≠ s → p ≠ t → p ≠ u → q ≠ s → q ≠ t → q ≠ u → r ≠ s → r ≠ t → r ≠ u →
      Disjoint ({p, q, r} : Finset I9) {s, t, u} := by
    intro p q r s t u h1 h2 h3 h4 h5 h6 h7 h8 h9
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
    rcases hw1 with rfl | rfl | rfl <;> rcases hw2 with rfl | rfl | rfl <;>
      first | exact h1 rfl | exact h2 rfl | exact h3 rfl | exact h4 rfl | exact h5 rfl |
        exact h6 rfl | exact h7 rfl | exact h8 rfl | exact h9 rfl
  rcases hx_mem with rfl | rfl | rfl | rfl | rfl <;>
  rcases hy_mem with rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hxy
  · exact step hs1 (mk_dj had hae haf hbd hbe hbf hcd hce hcf) (by ext w; simp [or_comm, or_left_comm]) c1
  · exact step hs1 (mk_dj hac hae haf hbc hbe hbf hcd.symm hde hdf) (by ext w; simp [or_comm, or_left_comm]) c2
  · exact step hs1 (mk_dj hac had haf hbc hbd hbf hce.symm hde.symm hef) (by ext w; simp [or_comm, or_left_comm]) c3
  · exact step hs1 (mk_dj hac had hae hbc hbd hbe hcf.symm hdf.symm hef.symm) (by ext w; simp [or_comm, or_left_comm]) c4
  · exact step hs1_swap (mk_dj had hae haf hbd hbe hbf hcd hce hcf) (by ext w; simp [or_comm, or_left_comm]) c1
  · exact absurd rfl hxy
  · exact step hs1 (mk_dj hab hae haf hbc.symm hce hcf hbd.symm hde hdf) (by ext w; simp [or_comm, or_left_comm]) c5
  · exact step hs1 (mk_dj hab had haf hbc.symm hcd hcf hbe.symm hde.symm hef) (by ext w; simp [or_comm, or_left_comm]) c6
  · exact step hs1 (mk_dj hab had hae hbc.symm hcd hce hbf.symm hdf.symm hef.symm) (by ext w; simp [or_comm, or_left_comm]) c7
  · exact step hs1_swap (mk_dj hac hae haf hbc hbe hbf hcd.symm hde hdf) (by ext w; simp [or_comm, or_left_comm]) c2
  · exact step hs1_swap (mk_dj hab hae haf hbc.symm hce hcf hbd.symm hde hdf) (by ext w; simp [or_comm, or_left_comm]) c5
  · exact absurd rfl hxy
  · exact step hs1 (mk_dj hab hac haf hbd.symm hcd.symm hdf hbe.symm hce.symm hef) (by ext w; simp [or_comm, or_left_comm]) c8
  · exact step hs1 (mk_dj hab hac hae hbd.symm hcd.symm hde hbf.symm hcf.symm hef.symm) (by ext w; simp [or_comm, or_left_comm]) c9
  · exact step hs1_swap (mk_dj hac had haf hbc hbd hbf hce.symm hde.symm hef) (by ext w; simp [or_comm, or_left_comm]) c3
  · exact step hs1_swap (mk_dj hab had haf hbc.symm hcd hcf hbe.symm hde.symm hef) (by ext w; simp [or_comm, or_left_comm]) c6
  · exact step hs1_swap (mk_dj hab hac haf hbd.symm hcd.symm hdf hbe.symm hce.symm hef) (by ext w; simp [or_comm, or_left_comm]) c8
  · exact absurd rfl hxy
  · exact step hs1 (mk_dj hab hac had hbe.symm hce.symm hde.symm hbf.symm hcf.symm hdf.symm) (by ext w; simp [or_comm, or_left_comm]) c10
  · exact step hs1_swap (mk_dj hac had hae hbc hbd hbe hcf.symm hdf.symm hef.symm) (by ext w; simp [or_comm, or_left_comm]) c4
  · exact step hs1_swap (mk_dj hab had hae hbc.symm hcd hce hbf.symm hdf.symm hef.symm) (by ext w; simp [or_comm, or_left_comm]) c7
  · exact step hs1_swap (mk_dj hab hac hae hbd.symm hcd.symm hde hbf.symm hcf.symm hef.symm) (by ext w; simp [or_comm, or_left_comm]) c9
  · exact step hs1_swap (mk_dj hab hac had hbe.symm hce.symm hde.symm hbf.symm hcf.symm hdf.symm) (by ext w; simp [or_comm, or_left_comm]) c10
  · exact absurd rfl hxy

private lemma check9_case (ds : List D9) (x y a b c d e f : I9)
    {s0 s1 s2 : Finset I9}
    (hs0 : s0 = {.i0, x, y}) (h1 : s1.card = 3) (h2 : s2.card = 3)
    (hd01 : Disjoint s0 s1) (hd02 : Disjoint s0 s2) (hd12 : Disjoint s1 s2)
    (hu : s0 ∪ s1 ∪ s2 = Finset.univ)
    (hpart : ({.i0, x, y} : Finset I9) ∪ {a, b, c, d, e, f} = Finset.univ ∧
             Disjoint ({.i0, x, y} : Finset I9) {a, b, c, d, e, f} ∧
             a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ a ≠ f ∧
             b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ b ≠ f ∧
             c ≠ d ∧ c ≠ e ∧ c ≠ f ∧ d ≠ e ∧ d ≠ f ∧ e ≠ f)
    (hgo : check6 (ds.filter (fun g => d3 g.c0 (g.get x) (g.get y))) a b c d e f = true) :
    ∃ g ∈ ds, isRainbowI9 g s0 ∧ isRainbowI9 g s1 ∧ isRainbowI9 g s2 := by
  rcases hpart with ⟨hun, hdj, hab, hac, had, hae, haf, hbc, hbd, hbe, hbf, hcd, hce, hcf, hde, hdf, hef⟩
  have hu12 : s1 ∪ s2 = {a, b, c, d, e, f} := by
    have hd012 : Disjoint s0 (s1 ∪ s2) := Finset.disjoint_union_right.mpr ⟨hd01, hd02⟩
    have hu' : s0 ∪ (s1 ∪ s2) = Finset.univ := by rw [← Finset.union_assoc]; exact hu
    exact compl_of_card6 hd012 hu' (hs0 ▸ hdj) (hs0 ▸ hun)
  have ha_mem : a ∈ s1 ∪ s2 := by rw [hu12]; simp
  rw [Finset.mem_union] at ha_mem
  rcases ha_mem with ha1 | ha2
  · rcases check6_sound _ a b c d e f hab hac had hae haf hbc hbd hbe hbf hcd hce hcf hde hdf hef
      s1 s2 ha1 h1 hd12 hu12 hgo with ⟨g, hg, hr1, hr2⟩
    rw [List.mem_filter] at hg
    exact ⟨g, hg.1, hs0 ▸ isRainbowI9_of_d3 g hg.2, hr1, hr2⟩
  · rcases check6_sound _ a b c d e f hab hac had hae haf hbc hbd hbe hbf hcd hce hcf hde hdf hef
      s2 s1 ha2 h2 hd12.symm (by rw [Finset.union_comm]; exact hu12) hgo with ⟨g, hg, hr2, hr1⟩
    rw [List.mem_filter] at hg
    exact ⟨g, hg.1, hs0 ▸ isRainbowI9_of_d3 g hg.2, hr1, hr2⟩

lemma check9_sound (ds : List D9) (s0 s1 s2 : Finset I9)
    (hi0 : .i0 ∈ s0) (h0 : s0.card = 3) (h1 : s1.card = 3) (h2 : s2.card = 3)
    (hd01 : Disjoint s0 s1) (hd02 : Disjoint s0 s2) (hd12 : Disjoint s1 s2)
    (hu : s0 ∪ s1 ∪ s2 = Finset.univ)
    (hchk : check9 ds = true) :
    ∃ g ∈ ds, isRainbowI9 g s0 ∧ isRainbowI9 g s1 ∧ isRainbowI9 g s2 := by
  have hcard_er : (s0.erase .i0).card = 2 := by rw [Finset.card_erase_of_mem hi0, h0]
  rcases Finset.card_eq_two.mp hcard_er with ⟨x, y, hxy, hxy_eq⟩
  have hxi0 : x ≠ .i0 := (Finset.mem_erase.mp (by rw [hxy_eq]; simp)).1
  have hyi0 : y ≠ .i0 := (Finset.mem_erase.mp (by rw [hxy_eq]; simp)).1
  have hs0 : s0 = {.i0, x, y} := by rw [← Finset.insert_erase hi0, hxy_eq]
  have hs0_swap : s0 = {.i0, y, x} := by rw [hs0]; ext w; simp [or_comm, or_left_comm]
  simp only [check9, Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩, g7⟩, g8⟩, g9⟩, g10⟩,
    g11⟩, g12⟩, g13⟩, g14⟩, g15⟩, g16⟩, g17⟩, g18⟩, g19⟩, g20⟩, g21⟩, g22⟩, g23⟩, g24⟩, g25⟩, g26⟩, g27⟩, g28⟩
  -- Normalize to ordered (u, v) with u.toFin < v.toFin
  have hord : ∃ u v : I9, u ≠ .i0 ∧ v ≠ .i0 ∧ u.toFin < v.toFin ∧ s0 = {.i0, u, v} := by
    have hne_fin : x.toFin ≠ y.toFin := fun h => hxy (I9.equivFin9.injective h)
    rcases lt_or_gt_of_ne hne_fin with hlt | hlt
    · exact ⟨x, y, hxi0, hyi0, hlt, hs0⟩
    · exact ⟨y, x, hyi0, hxi0, hlt, hs0_swap⟩
  rcases hord with ⟨u, v, hu0, hv0, huv, hsuv⟩
  cases u <;> cases v
  all_goals first
    | exact absurd rfl hu0
    | exact absurd rfl hv0
    | exact absurd huv (by decide)
    | skip
  · exact check9_case ds .i1 .i2 .i3 .i4 .i5 .i6 .i7 .i8 hsuv h1 h2 hd01 hd02 hd12 hu (by decide) g1
  · exact check9_case ds .i1 .i3 .i2 .i4 .i5 .i6 .i7 .i8 hsuv h1 h2 hd01 hd02 hd12 hu (by decide) g2
  · exact check9_case ds .i1 .i4 .i2 .i3 .i5 .i6 .i7 .i8 hsuv h1 h2 hd01 hd02 hd12 hu (by decide) g3
  · exact check9_case ds .i1 .i5 .i2 .i3 .i4 .i6 .i7 .i8 hsuv h1 h2 hd01 hd02 hd12 hu (by decide) g4
  · exact check9_case ds .i1 .i6 .i2 .i3 .i4 .i5 .i7 .i8 hsuv h1 h2 hd01 hd02 hd12 hu (by decide) g5
  · exact check9_case ds .i1 .i7 .i2 .i3 .i4 .i5 .i6 .i8 hsuv h1 h2 hd01 hd02 hd12 hu (by decide) g6
  · exact check9_case ds .i1 .i8 .i2 .i3 .i4 .i5 .i6 .i7 hsuv h1 h2 hd01 hd02 hd12 hu (by decide) g7
  · exact check9_case ds .i2 .i3 .i1 .i4 .i5 .i6 .i7 .i8 hsuv h1 h2 hd01 hd02 hd12 hu (by decide) g8
  · exact check9_case ds .i2 .i4 .i1 .i3 .i5 .i6 .i7 .i8 hsuv h1 h2 hd01 hd02 hd12 hu (by decide) g9
  · exact check9_case ds .i2 .i5 .i1 .i3 .i4 .i6 .i7 .i8 hsuv h1 h2 hd01 hd02 hd12 hu (by decide) g10
  · exact check9_case ds .i2 .i6 .i1 .i3 .i4 .i5 .i7 .i8 hsuv h1 h2 hd01 hd02 hd12 hu (by decide) g11
  · exact check9_case ds .i2 .i7 .i1 .i3 .i4 .i5 .i6 .i8 hsuv h1 h2 hd01 hd02 hd12 hu (by decide) g12
  · exact check9_case ds .i2 .i8 .i1 .i3 .i4 .i5 .i6 .i7 hsuv h1 h2 hd01 hd02 hd12 hu (by decide) g13
  · exact check9_case ds .i3 .i4 .i1 .i2 .i5 .i6 .i7 .i8 hsuv h1 h2 hd01 hd02 hd12 hu (by decide) g14
  · exact check9_case ds .i3 .i5 .i1 .i2 .i4 .i6 .i7 .i8 hsuv h1 h2 hd01 hd02 hd12 hu (by decide) g15
  · exact check9_case ds .i3 .i6 .i1 .i2 .i4 .i5 .i7 .i8 hsuv h1 h2 hd01 hd02 hd12 hu (by decide) g16
  · exact check9_case ds .i3 .i7 .i1 .i2 .i4 .i5 .i6 .i8 hsuv h1 h2 hd01 hd02 hd12 hu (by decide) g17
  · exact check9_case ds .i3 .i8 .i1 .i2 .i4 .i5 .i6 .i7 hsuv h1 h2 hd01 hd02 hd12 hu (by decide) g18
  · exact check9_case ds .i4 .i5 .i1 .i2 .i3 .i6 .i7 .i8 hsuv h1 h2 hd01 hd02 hd12 hu (by decide) g19
  · exact check9_case ds .i4 .i6 .i1 .i2 .i3 .i5 .i7 .i8 hsuv h1 h2 hd01 hd02 hd12 hu (by decide) g20
  · exact check9_case ds .i4 .i7 .i1 .i2 .i3 .i5 .i6 .i8 hsuv h1 h2 hd01 hd02 hd12 hu (by decide) g21
  · exact check9_case ds .i4 .i8 .i1 .i2 .i3 .i5 .i6 .i7 hsuv h1 h2 hd01 hd02 hd12 hu (by decide) g22
  · exact check9_case ds .i5 .i6 .i1 .i2 .i3 .i4 .i7 .i8 hsuv h1 h2 hd01 hd02 hd12 hu (by decide) g23
  · exact check9_case ds .i5 .i7 .i1 .i2 .i3 .i4 .i6 .i8 hsuv h1 h2 hd01 hd02 hd12 hu (by decide) g24
  · exact check9_case ds .i5 .i8 .i1 .i2 .i3 .i4 .i6 .i7 hsuv h1 h2 hd01 hd02 hd12 hu (by decide) g25
  · exact check9_case ds .i6 .i7 .i1 .i2 .i3 .i4 .i5 .i8 hsuv h1 h2 hd01 hd02 hd12 hu (by decide) g26
  · exact check9_case ds .i6 .i8 .i1 .i2 .i3 .i4 .i5 .i7 hsuv h1 h2 hd01 hd02 hd12 hu (by decide) g27
  · exact check9_case ds .i7 .i8 .i1 .i2 .i3 .i4 .i5 .i6 hsuv h1 h2 hd01 hd02 hd12 hu (by decide) g28


-- Binary tree for O(log N) pool lookup
inductive BTree (α : Type) : Type
  | leaf (x : α)
  | node (l r : BTree α)

def BTree.get {α : Type} : BTree α → Nat → α
  | .leaf x, _ => x
  | .node l r, n => if n % 2 == 0 then l.get (n / 2) else r.get (n / 2)

def BTree.all {α : Type} (p : α → Bool) : BTree α → Bool
  | .leaf x => p x
  | .node l r => l.all p && r.all p

lemma BTree.all_get {α : Type} (p : α → Bool) :
    ∀ (t : BTree α) (n : Nat), t.all p = true → p (t.get n) = true
  | .leaf x, _, h => h
  | .node l r, n, h => by
    simp only [BTree.all, Bool.and_eq_true] at h
    simp only [BTree.get]
    split
    · exact BTree.all_get p l (n / 2) h.1
    · exact BTree.all_get p r (n / 2) h.2

-- Canon1 constructive permutation
def hasEdgeT (a b c : Fin 15) (u v : Fin 6) : Bool :=
  u != v && (let k := pairToEdge u v; k == a || k == b || k == c)

def findIdx6 : List (Fin 6) → Fin 6 → Fin 6 → Fin 6
  | [], _, _ => 0
  | w :: ws, i, x => if w == x then i else findIdx6 ws ⟨(i.val + 1) % 6, Nat.mod_lt _ (by decide)⟩ x

def permFromList (L : List (Fin 6)) : P6 :=
  ⟨findIdx6 L 0 0, findIdx6 L 0 1, findIdx6 L 0 2, findIdx6 L 0 3, findIdx6 L 0 4, findIdx6 L 0 5⟩

def canon1Perm (a b c : Fin 15) : P6 :=
  let t := tripleType a b c
  let deg (v : Fin 6) := degT a b c v
  let L : List (Fin 6) :=
    match t with
    | ⟨0, _⟩ => [(edgePair a).1, (edgePair a).2, (edgePair b).1, (edgePair b).2, (edgePair c).1, (edgePair c).2]
    | ⟨1, _⟩ => all6.filter (fun v => deg v == 2) ++ all6.filter (fun v => deg v == 0)
    | ⟨2, _⟩ => all6.filter (fun v => deg v == 3) ++ all6.filter (fun v => deg v == 1) ++ all6.filter (fun v => deg v == 0)
    | ⟨3, _⟩ =>
      let m := all6.filter (fun v => deg v == 2)
      let m1 := m.headD 0
      let m2 := (m.tail).headD 0
      let l1 := (all6.filter (fun v => deg v == 1 && hasEdgeT a b c m1 v)).headD 0
      let l2 := (all6.filter (fun v => deg v == 1 && hasEdgeT a b c m2 v)).headD 0
      let zs := all6.filter (fun v => deg v == 0)
      [l1, m1, m2, l2] ++ zs
    | ⟨4, _⟩ =>
      let m := (all6.filter (fun v => deg v == 2)).headD 0
      let ns := all6.filter (fun v => hasEdgeT a b c m v)
      let rs := all6.filter (fun v => deg v == 1 && !hasEdgeT a b c m v)
      let zs := all6.filter (fun v => deg v == 0)
      [m] ++ ns ++ rs ++ zs
  permFromList L

def checkCanon1 : Bool :=
  all15.all fun a =>
    all15.all fun b =>
      all15.all fun c =>
        if a.val < b.val && b.val < c.val then
          let p := canon1Perm a b c
          p.isBij && tripleEq (mapEdge p.get a) (mapEdge p.get b) (mapEdge p.get c) (canonB0 (tripleType a b c))
        else true

-- Orbit structure
structure OrbitData where
  b0a : Fin 15
  b0b : Fin 15
  b0c : Fin 15
  b1a : Fin 15
  b1b : Fin 15
  b1c : Fin 15
  r0 : Fin 15
  r1 : Fin 15
  r2 : Fin 15
  r3 : Fin 15
  r4 : Fin 15
  r5 : Fin 15
  r6 : Fin 15
  r7 : Fin 15
  r8 : Fin 15
  covers : List Nat

def OrbitData.rem9 (o : OrbitData) : I9 → Fin 15
  | .i0 => o.r0 | .i1 => o.r1 | .i2 => o.r2
  | .i3 => o.r3 | .i4 => o.r4 | .i5 => o.r5
  | .i6 => o.r6 | .i7 => o.r7 | .i8 => o.r8

def OrbitData.list15 (o : OrbitData) : List (Fin 15) :=
  [o.b0a, o.b0b, o.b0c, o.b1a, o.b1b, o.b1c,
   o.r0, o.r1, o.r2, o.r3, o.r4, o.r5, o.r6, o.r7, o.r8]

def OrbitData.isFullPart (o : OrbitData) : Bool :=
  all15.all (fun k => o.list15.any (fun x => x == k))

def projD9 (d : D15) (o : OrbitData) : D9 :=
  ⟨d.get o.r0, d.get o.r1, d.get o.r2, d.get o.r3, d.get o.r4,
   d.get o.r5, d.get o.r6, d.get o.r7, d.get o.r8⟩

lemma projD9_get (d : D15) (o : OrbitData) (j : I9) :
    (projD9 d o).get j = d.get (o.rem9 j) := by
  cases j <;> rfl

def checkOrbit (pool : BTree D15) (t0 : Fin 5) (o : OrbitData) : Bool :=
  let b0 := canonB0 t0
  let ds15 := o.covers.map (fun idx => pool.get idx)
  o.b0a == b0.1 && o.b0b == b0.2.1 && o.b0c == b0.2.2 &&
  o.isFullPart &&
  ds15.all (fun d => d3 (d.get o.b0a) (d.get o.b0b) (d.get o.b0c) && d3 (d.get o.b1a) (d.get o.b1b) (d.get o.b1c)) &&
  check9 (ds15.map (fun d => projD9 d o))

def checkAutOne (t0 : Fin 5) (aut : List P6) : Bool :=
  let b0 := canonB0 t0
  aut.all fun p =>
    p.isBij && tripleEq (mapEdge p.get b0.1) (mapEdge p.get b0.2.1) (mapEdge p.get b0.2.2) b0

def checkStep2One (t0 : Fin 5) (aut : List P6) (orbs : List OrbitData) : Bool :=
  let b0 := canonB0 t0
  let rem := all15.filter (fun k => k != b0.1 && k != b0.2.1 && k != b0.2.2)
  rem.all fun x =>
    rem.all fun y =>
      rem.all fun z =>
        if x.val < y.val && y.val < z.val && t0.val ≤ (tripleType x y z).val then
          aut.any fun p =>
            let mx := mapEdge p.get x
            let my := mapEdge p.get y
            let mz := mapEdge p.get z
            orbs.any fun o => tripleEq mx my mz (o.b1a, o.b1b, o.b1c)
        else true

private lemma nodup_of_all15 {l : List (Fin 15)} (hlen : l.length = 15)
    (hcov : all15.all (fun k => l.any (fun x => x == k)) = true) : l.Nodup := by
  have huniv : l.toFinset = Finset.univ := by
    ext k
    simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
    simp only [List.all_eq_true, List.any_eq_true, beq_iff_eq] at hcov
    rcases hcov k (mem_all15 k) with ⟨x, hx, rfl⟩
    exact hx
  have hdedup_len : l.dedup.length = 15 := by
    rw [← List.card_toFinset, huniv, Finset.card_univ, Fintype.card_fin]
  have heq : l.dedup = l := (List.dedup_sublist l).eq_of_length (by omega)
  rw [← heq]
  exact List.nodup_dedup l

def isRainbow15 (d : D15) (s : Finset (Fin 15)) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → d.get x ≠ d.get y

private lemma isRainbow15_of_d3 (d : D15) {a b c : Fin 15}
    (h : d3 (d.get a) (d.get b) (d.get c) = true) : isRainbow15 d {a, b, c} := by
  rw [d3_iff] at h
  intro x hx y hy hxy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · exact absurd rfl hxy
  · exact h.1
  · exact h.2.1
  · exact h.1.symm
  · exact absurd rfl hxy
  · exact h.2.2
  · exact h.2.1.symm
  · exact h.2.2.symm
  · exact absurd rfl hxy

lemma solve_orbit (pool : BTree D15) (hpool : pool.all isValidD15 = true)
    (t0 : Fin 5) (o : OrbitData) (ho : checkOrbit pool t0 o = true)
    (B : Finset (Finset (Fin 15))) (hBcard : B.card = 5)
    (hB3 : ∀ b ∈ B, b.card = 3)
    (hBpd : (↑B : Set (Finset (Fin 15))).PairwiseDisjoint id)
    (hb0 : ({o.b0a, o.b0b, o.b0c} : Finset (Fin 15)) ∈ B)
    (hb1 : ({o.b1a, o.b1b, o.b1c} : Finset (Fin 15)) ∈ B) :
    ∃ d : D15, isValidD15 d = true ∧ ∀ b ∈ B, isRainbow15 d b := by
  simp only [checkOrbit, Bool.and_eq_true, beq_iff_eq] at ho
  rcases ho with ⟨⟨⟨⟨⟨_, _⟩, _⟩, hfull⟩, hr01⟩, hchk9⟩
  have hnd : o.list15.Nodup := nodup_of_all15 rfl hfull
  have hcov : ∀ k : Fin 15, k ∈ o.list15 := by
    intro k
    simp only [OrbitData.isFullPart, List.all_eq_true, List.any_eq_true, beq_iff_eq] at hfull
    rcases hfull k (mem_all15 k) with ⟨x, hx, rfl⟩
    exact hx
  have hget_rem9 : ∀ j : I9, o.rem9 j = o.list15[j.toFin.val + 6]'(by simp [OrbitData.list15]; omega) := by
    intro j; cases j <;> rfl
  have hrem9_inj : Function.Injective o.rem9 := by
    intro i j hij
    rw [hget_rem9 i, hget_rem9 j, List.Nodup.getElem_inj_iff hnd] at hij
    apply I9.equivFin9.injective
    ext; change i.toFin.val = j.toFin.val; omega
  have hrem9_cover : ∀ k : Fin 15,
      k ∉ ({o.b0a, o.b0b, o.b0c} : Finset (Fin 15)) →
      k ∉ ({o.b1a, o.b1b, o.b1c} : Finset (Fin 15)) →
      ∃ j : I9, o.rem9 j = k := by
    intro k hk0 hk1
    have hmem := hcov k
    simp only [OrbitData.list15, List.mem_cons, List.not_mem_nil, or_false] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk0 hk1
    rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact absurd h hk0.1
    · exact absurd h hk0.2.1
    · exact absurd h hk0.2.2
    · exact absurd h hk1.1
    · exact absurd h hk1.2.1
    · exact absurd h hk1.2.2
    · exact ⟨.i0, h.symm⟩
    · exact ⟨.i1, h.symm⟩
    · exact ⟨.i2, h.symm⟩
    · exact ⟨.i3, h.symm⟩
    · exact ⟨.i4, h.symm⟩
    · exact ⟨.i5, h.symm⟩
    · exact ⟨.i6, h.symm⟩
    · exact ⟨.i7, h.symm⟩
    · exact ⟨.i8, h.symm⟩
  let B0 : Finset (Fin 15) := {o.b0a, o.b0b, o.b0c}
  let B1 : Finset (Fin 15) := {o.b1a, o.b1b, o.b1c}
  have hB01_ne : B0 ≠ B1 := by
    intro heq
    have hmem : o.b0a ∈ B1 := heq ▸ (by simp [B0])
    simp only [B1, Finset.mem_insert, Finset.mem_singleton] at hmem
    have hne0 : ∀ k (hk : k < o.list15.length), k ≠ 0 → o.list15[0]'(by simp [OrbitData.list15]) ≠ o.list15[k]'hk := by
      intro k hk hne heq0
      exact hne ((List.Nodup.getElem_inj_iff hnd).mp heq0).symm
    rcases hmem with h | h | h
    · exact hne0 3 (by simp [OrbitData.list15]) (by omega) h
    · exact hne0 4 (by simp [OrbitData.list15]) (by omega) h
    · exact hne0 5 (by simp [OrbitData.list15]) (by omega) h
  have hremB_card : ((B.erase B0).erase B1).card = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hB01_ne.symm, hb1⟩),
      Finset.card_erase_of_mem hb0, hBcard]
  rcases Finset.card_eq_three.mp hremB_card with ⟨b2, b3, b4, h23, h24, h34, hBrem⟩
  have hB_eq : B = {B0, B1, b2, b3, b4} := by
    have h1 : B1 ∈ B.erase B0 := Finset.mem_erase.mpr ⟨hB01_ne.symm, hb1⟩
    rw [← Finset.insert_erase hb0, ← Finset.insert_erase h1, hBrem]
  have hb2_mem : b2 ∈ B := by rw [hB_eq]; simp
  have hb3_mem : b3 ∈ B := by rw [hB_eq]; simp
  have hb4_mem : b4 ∈ B := by rw [hB_eq]; simp
  have hb2_ne0 : b2 ≠ B0 := by
    have : b2 ∈ (B.erase B0).erase B1 := by rw [hBrem]; simp
    exact (Finset.mem_erase.mp (Finset.mem_erase.mp this).2).1
  have hb2_ne1 : b2 ≠ B1 := by
    have : b2 ∈ (B.erase B0).erase B1 := by rw [hBrem]; simp
    exact (Finset.mem_erase.mp this).1
  have hb3_ne0 : b3 ≠ B0 := by
    have : b3 ∈ (B.erase B0).erase B1 := by rw [hBrem]; simp
    exact (Finset.mem_erase.mp (Finset.mem_erase.mp this).2).1
  have hb3_ne1 : b3 ≠ B1 := by
    have : b3 ∈ (B.erase B0).erase B1 := by rw [hBrem]; simp
    exact (Finset.mem_erase.mp this).1
  have hb4_ne0 : b4 ≠ B0 := by
    have : b4 ∈ (B.erase B0).erase B1 := by rw [hBrem]; simp
    exact (Finset.mem_erase.mp (Finset.mem_erase.mp this).2).1
  have hb4_ne1 : b4 ≠ B1 := by
    have : b4 ∈ (B.erase B0).erase B1 := by rw [hBrem]; simp
    exact (Finset.mem_erase.mp this).1
  let pull9 (s : Finset (Fin 15)) : Finset I9 := Finset.univ.filter (fun j => o.rem9 j ∈ s)
  have pull9_image : ∀ s ∈ B, s ≠ B0 → s ≠ B1 → (pull9 s).image o.rem9 = s := by
    intro s hs hs0 hs1
    ext k
    simp only [pull9, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact hj
    · intro hk
      have hk0 : k ∉ B0 := Finset.disjoint_left.mp (hBpd hs hb0 hs0) hk
      have hk1 : k ∉ B1 := Finset.disjoint_left.mp (hBpd hs hb1 hs1) hk
      rcases hrem9_cover k hk0 hk1 with ⟨j, rfl⟩
      exact ⟨j, hk, rfl⟩
  have pull9_card : ∀ s ∈ B, s ≠ B0 → s ≠ B1 → (pull9 s).card = 3 := by
    intro s hs hs0 hs1
    rw [← Finset.card_image_of_injective (pull9 s) hrem9_inj, pull9_image s hs hs0 hs1]
    exact hB3 s hs
  have pull9_disj : ∀ s t, Disjoint s t → Disjoint (pull9 s) (pull9 t) := by
    intro s t hst
    rw [Finset.disjoint_left]
    intro j hjs hjt
    simp only [pull9, Finset.mem_filter, Finset.mem_univ, true_and] at hjs hjt
    exact Finset.disjoint_left.mp hst hjs hjt
  let s2 := pull9 b2
  let s3 := pull9 b3
  let s4 := pull9 b4
  have hs2c : s2.card = 3 := pull9_card b2 hb2_mem hb2_ne0 hb2_ne1
  have hs3c : s3.card = 3 := pull9_card b3 hb3_mem hb3_ne0 hb3_ne1
  have hs4c : s4.card = 3 := pull9_card b4 hb4_mem hb4_ne0 hb4_ne1
  have hd23 : Disjoint s2 s3 := pull9_disj _ _ (hBpd hb2_mem hb3_mem h23)
  have hd24 : Disjoint s2 s4 := pull9_disj _ _ (hBpd hb2_mem hb4_mem h24)
  have hd34 : Disjoint s3 s4 := pull9_disj _ _ (hBpd hb3_mem hb4_mem h34)
  have hu9 : s2 ∪ s3 ∪ s4 = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd24, hd34⟩),
      Finset.card_union_of_disjoint hd23, hs2c, hs3c, hs4c]
    rfl
  have hi0 : I9.i0 ∈ s2 ∪ s3 ∪ s4 := by rw [hu9]; exact Finset.mem_univ I9.i0
  have hfound : ∃ g ∈ (o.covers.map (fun idx => pool.get idx)).map (fun d => projD9 d o),
      isRainbowI9 g s2 ∧ isRainbowI9 g s3 ∧ isRainbowI9 g s4 := by
    simp only [Finset.mem_union] at hi0
    rcases hi0 with (h | h) | h
    · exact check9_sound _ s2 s3 s4 h hs2c hs3c hs4c hd23 hd24 hd34 hu9 hchk9
    · rcases check9_sound _ s3 s2 s4 h hs3c hs2c hs4c hd23.symm hd34 hd24
        (by rw [Finset.union_comm s3 s2]; exact hu9) hchk9 with ⟨g, hg, r3, r2, r4⟩
      exact ⟨g, hg, r2, r3, r4⟩
    · rcases check9_sound _ s4 s2 s3 h hs4c hs2c hs3c hd24.symm hd34.symm hd23
        (by ext j; have hj := Finset.ext_iff.mp hu9 j; simp only [Finset.mem_union, Finset.mem_univ, iff_true] at hj ⊢; tauto) hchk9 with ⟨g, hg, r4, r2, r3⟩
      exact ⟨g, hg, r2, r3, r4⟩
  rcases hfound with ⟨g, hg, hr2, hr3, hr4⟩
  rw [List.mem_map] at hg
  rcases hg with ⟨d, hd_mem, rfl⟩
  have hd_mem' := hd_mem
  rw [List.mem_map] at hd_mem'
  rcases hd_mem' with ⟨idx, _, rfl⟩
  refine ⟨pool.get idx, BTree.all_get isValidD15 pool idx hpool, ?_⟩
  rw [List.all_eq_true] at hr01
  have hd01 := hr01 (pool.get idx) hd_mem
  rw [Bool.and_eq_true] at hd01
  have lift9 : ∀ s ∈ B, s ≠ B0 → s ≠ B1 → isRainbowI9 (projD9 (pool.get idx) o) (pull9 s) →
      isRainbow15 (pool.get idx) s := by
    intro s hs hs0 hs1 hr x hx y hy hxy
    have hx' : x ∈ (pull9 s).image o.rem9 := by rw [pull9_image s hs hs0 hs1]; exact hx
    have hy' : y ∈ (pull9 s).image o.rem9 := by rw [pull9_image s hs hs0 hs1]; exact hy
    rw [Finset.mem_image] at hx' hy'
    rcases hx' with ⟨jx, hjx, rfl⟩
    rcases hy' with ⟨jy, hjy, rfl⟩
    have hjne : jx ≠ jy := fun h => hxy (congrArg o.rem9 h)
    have := hr jx hjx jy hjy hjne
    simpa only [projD9_get] using this
  intro b hb
  rw [hB_eq] at hb
  simp only [Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl
  · exact isRainbow15_of_d3 _ hd01.1
  · exact isRainbow15_of_d3 _ hd01.2
  · exact lift9 b hb2_mem hb2_ne0 hb2_ne1 hr2
  · exact lift9 b hb3_mem hb3_ne0 hb3_ne1 hr3
  · exact lift9 b hb4_mem hb4_ne0 hb4_ne1 hr4

-- Pullback from Fin 15 solution to H1 goal
lemma solve_from_fin15
    (hsolve : ∀ B : Finset (Finset (Fin 15)), B.card = 5 → (∀ b ∈ B, b.card = 3) →
      (↑B : Set (Finset (Fin 15))).PairwiseDisjoint id →
      ∃ (σ : Equiv.Perm (Fin 6)) (d : D15), isValidD15 d = true ∧
        ∀ b ∈ B, isRainbow15 d (b.image (mapEdge σ))) :
    OMA.R_arxiv_1809_10355_R2_H1_R1_H2_R1.H1 := by
  intro B hBcard hBsub hBpd
  let pull (b : Finset (Sym2 (Fin 6))) : Finset (Fin 15) :=
    Finset.univ.filter (fun k => edgeSym k ∈ b)
  have pull_img : ∀ b ∈ B, (pull b).image edgeSym = b := by
    intro b hb
    ext e
    simp only [pull, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, hk, rfl⟩; exact hk
    · intro he
      have htop : e ∈ (⊤ : SimpleGraph (Fin 6)).edgeSet :=
        SimpleGraph.mem_edgeFinset.mp ((hBsub b hb).1 he)
      rcases (mem_top_iff_exists_edgeSym e).mp htop with ⟨k, rfl⟩
      exact ⟨k, he, rfl⟩
  have pull_inj : Set.InjOn pull ↑B := by
    intro b1 hb1 b2 hb2 h
    rw [← pull_img b1 hb1, ← pull_img b2 hb2, h]
  let B' : Finset (Finset (Fin 15)) := B.image pull
  have hB'card : B'.card = 5 := by
    rw [Finset.card_image_of_injOn pull_inj, hBcard]
  have hB'3 : ∀ s ∈ B', s.card = 3 := by
    intro s hs
    rw [Finset.mem_image] at hs
    rcases hs with ⟨b, hb, rfl⟩
    rw [← Finset.card_image_of_injective _ edgeSym_injective, pull_img b hb]
    exact (hBsub b hb).2
  have hB'pd : (↑B' : Set (Finset (Fin 15))).PairwiseDisjoint id := by
    intro s1 hs1 s2 hs2 hne
    simp only [B', Finset.coe_image, Set.mem_image, Finset.mem_coe] at hs1 hs2
    rcases hs1 with ⟨b1, hb1, rfl⟩
    rcases hs2 with ⟨b2, hb2, rfl⟩
    have hbne : b1 ≠ b2 := fun h => hne (congrArg pull h)
    rw [Function.onFun, id_eq, id_eq, Finset.disjoint_left]
    intro k hk1 hk2
    simp only [pull, Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
    exact Finset.disjoint_left.mp (hBpd hb1 hb2 hbne) hk1 hk2
  rcases hsolve B' hB'card hB'3 hB'pd with ⟨σ, d, hdval, hdrain⟩
  refine ⟨fun i => (graphOf d (finToC3 i)).comap σ, ?_, ?_, ?_⟩
  · intro i
    let iso : (graphOf d (finToC3 i)).comap σ ≃g graphOf d (finToC3 i) :=
      ⟨σ, fun {_ _} => Iff.rfl⟩
    exact (SimpleGraph.Iso.isTree_iff iso).mpr (isValidD15_isTree d hdval (finToC3 i))
  · intro e he
    rcases (mem_top_iff_exists_edgeSym e).mp he with ⟨k, rfl⟩
    have hmem_comap : ∀ i : Fin 3, edgeSym k ∈ ((graphOf d (finToC3 i)).comap σ).edgeSet ↔
        d.get (mapEdge σ k) = finToC3 i := by
      intro i
      simp only [edgeSym, SimpleGraph.mem_edgeSet, SimpleGraph.comap_adj, graphOf, mapEdge]
      exact ⟨fun h => h.2, fun h => ⟨σ.injective.ne (edgePair_ne k), h⟩⟩
    refine ⟨c3ToFin (d.get (mapEdge σ k)), ?_, ?_⟩
    · dsimp only; rw [hmem_comap, finToC3_c3ToFin]
    · intro j hj
      dsimp only at hj
      rw [hmem_comap] at hj
      rw [hj, c3ToFin_finToC3]
  · intro b hb i
    rw [Set.ncard_le_one_iff (Set.toFinite _)]
    intro e1 e2 h1 h2
    rcases h1 with ⟨he1b, he1t⟩
    rcases h2 with ⟨he2b, he2t⟩
    have htop1 : e1 ∈ (⊤ : SimpleGraph (Fin 6)).edgeSet :=
      SimpleGraph.mem_edgeFinset.mp ((hBsub b hb).1 he1b)
    have htop2 : e2 ∈ (⊤ : SimpleGraph (Fin 6)).edgeSet :=
      SimpleGraph.mem_edgeFinset.mp ((hBsub b hb).1 he2b)
    rcases (mem_top_iff_exists_edgeSym e1).mp htop1 with ⟨k1, rfl⟩
    rcases (mem_top_iff_exists_edgeSym e2).mp htop2 with ⟨k2, rfl⟩
    have hk1 : k1 ∈ pull b := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he1b⟩
    have hk2 : k2 ∈ pull b := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he2b⟩
    have hc1 : d.get (mapEdge σ k1) = finToC3 i := by
      simp only [edgeSym, SimpleGraph.mem_edgeSet, SimpleGraph.comap_adj] at he1t
      exact he1t.2
    have hc2 : d.get (mapEdge σ k2) = finToC3 i := by
      simp only [edgeSym, SimpleGraph.mem_edgeSet, SimpleGraph.comap_adj] at he2t
      exact he2t.2
    have hrb := hdrain (pull b) (Finset.mem_image_of_mem pull hb)
    have hmeq : mapEdge σ k1 = mapEdge σ k2 := by
      by_contra hne
      exact hrb _ (Finset.mem_image_of_mem _ hk1) _ (Finset.mem_image_of_mem _ hk2) hne (hc1.trans hc2.symm)
    rw [mapEdge_injective σ hmeq]

-- Master reduction theorem (parametrized by pool, aut, orbits)
lemma solve_fin15_of_cert
    (pool : BTree D15)
    (autGroup : Fin 5 → List P6)
    (orbitsFor : Fin 5 → List OrbitData)
    (hcanon1 : checkCanon1 = true)
    (haut : ∀ t0 : Fin 5, checkAutOne t0 (autGroup t0) = true)
    (hstep2 : ∀ t0 : Fin 5, checkStep2One t0 (autGroup t0) (orbitsFor t0) = true)
    (hpool : pool.all isValidD15 = true)
    (horbs : ∀ t0 : Fin 5, (orbitsFor t0).all (checkOrbit pool t0) = true)
    (B : Finset (Finset (Fin 15))) (hBcard : B.card = 5)
    (hB3 : ∀ b ∈ B, b.card = 3)
    (hBpd : (↑B : Set (Finset (Fin 15))).PairwiseDisjoint id) :
    ∃ (σ : Equiv.Perm (Fin 6)) (d : D15), isValidD15 d = true ∧
      ∀ b ∈ B, isRainbow15 d (b.image (mapEdge σ)) := by
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  rcases Finset.exists_min_image B blockType hBne with ⟨s0, hs0, hs0min⟩
  have hBer : (B.erase s0).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem hs0, hBcard]; omega
  rcases hBer with ⟨s1, hs1_er⟩
  have hs1 : s1 ∈ B := Finset.mem_of_mem_erase hs1_er
  have hs10 : s1 ≠ s0 := (Finset.mem_erase.mp hs1_er).1
  -- Step 1: canonicalize s0
  rcases card_three_sorted (hB3 s0 hs0) with ⟨a, b, c, hab, hbc, hs0_eq⟩
  have hac : a < c := lt_trans hab hbc
  have hc1 := hcanon1
  simp only [checkCanon1, List.all_eq_true] at hc1
  have hc1_abc := hc1 a (mem_all15 a) b (mem_all15 b) c (mem_all15 c)
  have hcond1 : (a.val < b.val && b.val < c.val) = true := by
    simp [Fin.lt_def.mp hab, Fin.lt_def.mp hbc]
  rw [if_pos hcond1, Bool.and_eq_true] at hc1_abc
  rcases hc1_abc with ⟨hp1_bij, hp1_eq⟩
  obtain ⟨p1, hp1_get⟩ : ∃ p1 : Equiv.Perm (Fin 6), ∀ k, mapEdge p1 k = mapEdge (canon1Perm a b c).get k :=
    ⟨(canon1Perm a b c).toEquiv hp1_bij, fun _ => rfl⟩
  let t0 : Fin 5 := tripleType a b c
  have ht0_eq : t0 = blockType s0 := by
    rw [hs0_eq]
    exact tripleType_eq_blockType (ne_of_lt hab) (ne_of_lt hac) (ne_of_lt hbc)
  have hs0_img : s0.image (mapEdge p1) = {(canonB0 t0).1, (canonB0 t0).2.1, (canonB0 t0).2.2} := by
    rw [hs0_eq]
    simp only [Finset.image_insert, Finset.image_singleton]
    exact tripleEq_sound
      ((mapEdge_injective p1).ne (ne_of_lt hab))
      ((mapEdge_injective p1).ne (ne_of_lt hac))
      ((mapEdge_injective p1).ne (ne_of_lt hbc))
      (by simpa only [← hp1_get] using hp1_eq)
  -- Step 2: canonicalize s1' := s1.image (mapEdge p1)
  let s1' := s1.image (mapEdge p1)
  have hs1'_card : s1'.card = 3 := by
    rw [Finset.card_image_of_injective _ (mapEdge_injective p1)]
    exact hB3 s1 hs1
  rcases card_three_sorted hs1'_card with ⟨x, y, z, hxy, hyz, hs1'_eq⟩
  have hxz : x < z := lt_trans hxy hyz
  have hdisj01 : Disjoint (s0.image (mapEdge p1)) s1' := by
    rw [Finset.disjoint_left]
    intro k hk0 hk1
    rw [Finset.mem_image] at hk0 hk1
    rcases hk0 with ⟨u, hu, rfl⟩
    rcases hk1 with ⟨v, hv, huv⟩
    have := mapEdge_injective p1 huv
    subst this
    exact Finset.disjoint_left.mp (hBpd hs0 hs1 hs10.symm) hu hv
  have hmem_rem : ∀ k ∈ ({x, y, z} : Finset (Fin 15)),
      k ∈ all15.filter (fun k => k != (canonB0 t0).1 && k != (canonB0 t0).2.1 && k != (canonB0 t0).2.2) := by
    intro k hk
    rw [← hs1'_eq] at hk
    have hnot : k ∉ s0.image (mapEdge p1) := Finset.disjoint_right.mp hdisj01 hk
    rw [hs0_img] at hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    simp only [List.mem_filter, mem_all15, true_and, Bool.and_eq_true, bne_iff_ne]
    exact ⟨⟨hnot.1, hnot.2.1⟩, hnot.2.2⟩
  have htype_le : t0 ≤ tripleType x y z := by
    rw [ht0_eq, tripleType_eq_blockType (ne_of_lt hxy) (ne_of_lt hxz) (ne_of_lt hyz),
      ← hs1'_eq, blockType_image_mapEdge]
    exact hs0min s1 hs1
  have hs2 := hstep2 t0
  simp only [checkStep2One, List.all_eq_true] at hs2
  have hs2_xyz := hs2 x (hmem_rem x (by simp)) y (hmem_rem y (by simp)) z (hmem_rem z (by simp))
  have hcond2 : (x.val < y.val && y.val < z.val && t0.val ≤ (tripleType x y z).val) = true := by
    simp [Fin.lt_def.mp hxy, Fin.lt_def.mp hyz, Fin.le_def.mp htype_le]
  rw [if_pos hcond2, List.any_eq_true] at hs2_xyz
  rcases hs2_xyz with ⟨p2_raw, hp2_mem, horb_ex⟩
  rw [List.any_eq_true] at horb_ex
  rcases horb_ex with ⟨o, ho_mem, hp2_b1⟩
  have ha := haut t0
  simp only [checkAutOne, List.all_eq_true] at ha
  have hp2_ok := ha p2_raw hp2_mem
  rw [Bool.and_eq_true] at hp2_ok
  rcases hp2_ok with ⟨hp2_bij, hp2_b0⟩
  obtain ⟨p2, hp2_get⟩ : ∃ p2 : Equiv.Perm (Fin 6), ∀ k, mapEdge p2 k = mapEdge p2_raw.get k :=
    ⟨p2_raw.toEquiv hp2_bij, fun _ => rfl⟩
  let σ : Equiv.Perm (Fin 6) := p1.trans p2
  have ho_chk : checkOrbit pool t0 o = true := (List.all_eq_true.mp (horbs t0)) o ho_mem
  have ho_b0_eq : o.b0a = (canonB0 t0).1 ∧ o.b0b = (canonB0 t0).2.1 ∧ o.b0c = (canonB0 t0).2.2 := by
    have h := ho_chk
    simp only [checkOrbit, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2⟩
  have hb0_canon_nd := canonB0_nd t0
  have hs0_final : s0.image (mapEdge σ) = {o.b0a, o.b0b, o.b0c} := by
    have hcomp : s0.image (mapEdge σ) = (s0.image (mapEdge p1)).image (mapEdge p2) := by
      rw [Finset.image_image]
      congr 1; funext k; exact mapEdge_comp p1 p2 k
    rw [hcomp, hs0_img, ho_b0_eq.1, ho_b0_eq.2.1, ho_b0_eq.2.2]
    simp only [Finset.image_insert, Finset.image_singleton]
    exact tripleEq_sound
      ((mapEdge_injective p2).ne hb0_canon_nd.1)
      ((mapEdge_injective p2).ne hb0_canon_nd.2.1)
      ((mapEdge_injective p2).ne hb0_canon_nd.2.2)
      (by simpa only [← hp2_get] using hp2_b0)
  have hs1_final : s1.image (mapEdge σ) = {o.b1a, o.b1b, o.b1c} := by
    have hcomp : s1.image (mapEdge σ) = s1'.image (mapEdge p2) := by
      rw [Finset.image_image]
      congr 1; funext k; exact mapEdge_comp p1 p2 k
    rw [hcomp, hs1'_eq]
    simp only [Finset.image_insert, Finset.image_singleton]
    exact tripleEq_sound
      ((mapEdge_injective p2).ne (ne_of_lt hxy))
      ((mapEdge_injective p2).ne (ne_of_lt hxz))
      ((mapEdge_injective p2).ne (ne_of_lt hyz))
      (by simpa only [← hp2_get] using hp2_b1)
  let B'' : Finset (Finset (Fin 15)) := B.image (fun s => s.image (mapEdge σ))
  have himg_inj : Function.Injective (fun s : Finset (Fin 15) => s.image (mapEdge σ)) := by
    intro u v huv
    ext k
    have := Finset.ext_iff.mp huv (mapEdge σ k)
    simpa only [Finset.mem_image, (mapEdge_injective σ).eq_iff, exists_eq_right] using this
  have hB''card : B''.card = 5 := by
    rw [Finset.card_image_of_injective _ himg_inj, hBcard]
  have hB''3 : ∀ b ∈ B'', b.card = 3 := by
    intro b hb
    rw [Finset.mem_image] at hb
    rcases hb with ⟨s, hs, rfl⟩
    rw [Finset.card_image_of_injective _ (mapEdge_injective σ)]
    exact hB3 s hs
  have hB''pd : (↑B'' : Set (Finset (Fin 15))).PairwiseDisjoint id := by
    intro u hu v hv huv
    simp only [B'', Finset.coe_image, Set.mem_image, Finset.mem_coe] at hu hv
    rcases hu with ⟨su, hsu, rfl⟩
    rcases hv with ⟨sv, hsv, rfl⟩
    have hne : su ≠ sv := fun h => huv (congrArg _ h)
    rw [Function.onFun, id_eq, id_eq, Finset.disjoint_left]
    intro k hku hkv
    rw [Finset.mem_image] at hku hkv
    rcases hku with ⟨ku, hku, rfl⟩
    rcases hkv with ⟨kv, hkv, heq⟩
    have := mapEdge_injective σ heq
    subst this
    exact Finset.disjoint_left.mp (hBpd hsu hsv hne) hku hkv
  have hb0_in : ({o.b0a, o.b0b, o.b0c} : Finset (Fin 15)) ∈ B'' := by
    rw [← hs0_final]; exact Finset.mem_image_of_mem _ hs0
  have hb1_in : ({o.b1a, o.b1b, o.b1c} : Finset (Fin 15)) ∈ B'' := by
    rw [← hs1_final]; exact Finset.mem_image_of_mem _ hs1
  rcases solve_orbit pool hpool t0 o ho_chk B'' hB''card hB''3 hB''pd hb0_in hb1_in with
    ⟨d, hdval, hdrain⟩
  refine ⟨σ, d, hdval, fun b hb => hdrain _ (Finset.mem_image_of_mem _ hb)⟩

-- Verified pool of 3-spanning-tree decompositions of K_6
def poolTree : BTree D15 :=
(.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩) (.leaf ⟨.c0,.c1,.c2,.c2,.c2,.c2,.c1,.c1,.c0,.c1,.c2,.c0,.c0,.c0,.c1⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c2,.c2,.c0,.c1,.c1,.c1,.c0,.c2,.c1,.c0,.c2⟩) (.leaf ⟨.c0,.c1,.c1,.c1,.c2,.c0,.c0,.c1,.c2,.c2,.c0,.c0,.c2,.c2,.c1⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c0,.c1,.c2,.c2,.c1,.c1,.c1,.c0,.c2,.c0,.c2,.c2,.c0⟩) (.leaf ⟨.c0,.c0,.c1,.c0,.c2,.c1,.c0,.c2,.c1,.c2,.c2,.c2,.c1,.c0,.c1⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c2,.c2,.c1,.c2,.c1,.c0,.c0,.c2,.c0,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))) (.node (.node (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c0,.c2,.c1,.c1,.c1,.c1,.c2,.c0,.c0,.c2,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c0,.c2,.c1,.c0,.c2,.c1,.c2,.c2,.c2,.c1,.c1,.c0⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c1,.c1,.c0,.c1,.c0,.c2,.c2,.c2,.c2,.c1,.c0,.c0⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c0,.c2,.c2,.c2,.c1,.c0,.c0,.c2,.c0,.c1,.c2,.c1,.c1⟩) (.leaf ⟨.c0,.c1,.c1,.c2,.c1,.c0,.c2,.c1,.c1,.c0,.c0,.c2,.c2,.c2,.c0⟩)) (.node (.leaf ⟨.c0,.c0,.c1,.c1,.c2,.c1,.c2,.c2,.c2,.c2,.c0,.c1,.c0,.c1,.c0⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))))) (.node (.node (.node (.node (.leaf ⟨.c0,.c1,.c2,.c1,.c1,.c2,.c2,.c0,.c1,.c1,.c0,.c0,.c0,.c2,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c2,.c1,.c2,.c1,.c0,.c2,.c0,.c2,.c0,.c1,.c1⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c2,.c1,.c1,.c1,.c0,.c2,.c2,.c2,.c0,.c0⟩) (.leaf ⟨.c0,.c1,.c2,.c0,.c0,.c1,.c1,.c2,.c1,.c2,.c1,.c0,.c2,.c0,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c0,.c0,.c2,.c2,.c1,.c1,.c0,.c1,.c0,.c2,.c2,.c1,.c2⟩) (.leaf ⟨.c0,.c1,.c0,.c0,.c2,.c1,.c2,.c1,.c2,.c0,.c2,.c1,.c2,.c1,.c0⟩)) (.node (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c2,.c0,.c2,.c2,.c1,.c1,.c1,.c0,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))) (.node (.node (.node (.leaf ⟨.c0,.c1,.c0,.c1,.c2,.c2,.c1,.c2,.c2,.c1,.c0,.c1,.c2,.c0,.c0⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c1,.c1,.c2,.c1,.c2,.c2,.c0,.c0,.c1,.c0,.c2⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c2,.c0,.c1,.c2,.c0,.c1,.c0,.c2,.c0,.c1,.c1,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c1,.c2,.c2,.c0,.c1,.c2,.c0,.c0,.c2,.c1⟩) (.leaf ⟨.c0,.c1,.c1,.c2,.c2,.c2,.c0,.c1,.c0,.c0,.c0,.c2,.c2,.c1,.c1⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c2,.c2,.c1,.c2,.c0,.c0,.c2,.c1,.c0,.c1,.c0,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))))) (.node (.node (.node (.node (.node (.leaf ⟨.c0,.c1,.c2,.c1,.c2,.c0,.c0,.c2,.c1,.c1,.c2,.c1,.c0,.c0,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c0,.c2,.c2,.c0,.c1,.c0,.c1,.c2,.c2,.c1,.c2,.c1⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c0,.c1,.c1,.c2,.c2,.c2,.c2,.c0,.c0,.c1⟩) (.leaf ⟨.c0,.c1,.c2,.c1,.c1,.c2,.c0,.c0,.c1,.c2,.c0,.c0,.c2,.c1,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c0,.c2,.c1,.c2,.c2,.c1,.c0,.c1,.c0,.c0,.c1,.c2,.c2⟩) (.leaf ⟨.c0,.c1,.c0,.c1,.c2,.c2,.c1,.c0,.c0,.c1,.c2,.c0,.c2,.c1,.c2⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c2,.c0,.c2,.c1,.c0,.c1,.c0,.c1,.c2,.c1,.c0,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))) (.node (.node (.node (.leaf ⟨.c0,.c0,.c0,.c1,.c2,.c2,.c2,.c1,.c0,.c1,.c1,.c1,.c0,.c2,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c0,.c2,.c1,.c1,.c2,.c1,.c2,.c1,.c0,.c2,.c0,.c2⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c2,.c1,.c1,.c1,.c2,.c0,.c0,.c0,.c2,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c2,.c2,.c0,.c1,.c0,.c1,.c2,.c0,.c2,.c2,.c0,.c1,.c1⟩) (.leaf ⟨.c0,.c1,.c0,.c0,.c2,.c2,.c1,.c2,.c2,.c0,.c1,.c0,.c2,.c1,.c1⟩)) (.node (.leaf ⟨.c0,.c0,.c0,.c1,.c2,.c2,.c1,.c1,.c1,.c1,.c0,.c2,.c2,.c0,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))))) (.node (.node (.node (.node (.leaf ⟨.c0,.c0,.c1,.c0,.c2,.c1,.c2,.c1,.c0,.c1,.c2,.c1,.c0,.c2,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c0,.c2,.c2,.c0,.c1,.c0,.c1,.c1,.c2,.c2,.c2,.c1⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c0,.c1,.c0,.c2,.c1,.c0,.c2,.c2,.c2,.c1,.c1⟩) (.leaf ⟨.c0,.c1,.c1,.c0,.c2,.c2,.c0,.c1,.c1,.c2,.c1,.c0,.c2,.c2,.c0⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c0,.c2,.c2,.c2,.c1,.c1,.c1,.c1,.c2,.c0,.c2,.c0,.c0⟩) (.leaf ⟨.c0,.c1,.c1,.c2,.c2,.c2,.c1,.c0,.c2,.c0,.c0,.c1,.c2,.c0,.c1⟩)) (.node (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c1,.c2,.c1,.c2,.c1,.c2,.c2,.c0,.c0⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))) (.node (.node (.node (.leaf ⟨.c0,.c1,.c0,.c2,.c1,.c2,.c1,.c0,.c1,.c2,.c0,.c2,.c2,.c0,.c1⟩) (.leaf ⟨.c0,.c1,.c2,.c2,.c1,.c1,.c0,.c2,.c0,.c2,.c0,.c2,.c0,.c1,.c1⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c1,.c0,.c1,.c2,.c2,.c1,.c0,.c2,.c0,.c0,.c1,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c2,.c2,.c0,.c0,.c1,.c2,.c1,.c1,.c0,.c2,.c1,.c0,.c2⟩) (.leaf ⟨.c0,.c1,.c0,.c2,.c0,.c2,.c1,.c0,.c1,.c0,.c1,.c2,.c2,.c2,.c1⟩)) (.node (.leaf ⟨.c0,.c0,.c1,.c0,.c2,.c1,.c1,.c1,.c2,.c2,.c2,.c2,.c0,.c0,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))))))) (.node (.node (.node (.node (.node (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c2,.c2,.c1,.c0,.c1,.c2,.c0,.c1,.c0,.c2⟩) (.leaf ⟨.c0,.c0,.c0,.c1,.c2,.c1,.c1,.c2,.c0,.c2,.c2,.c2,.c1,.c1,.c0⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c0,.c1,.c2,.c1,.c1,.c2,.c0,.c2,.c0,.c1,.c2⟩) (.leaf ⟨.c0,.c1,.c0,.c2,.c2,.c2,.c1,.c0,.c2,.c0,.c1,.c0,.c2,.c1,.c1⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c0,.c2,.c2,.c2,.c2,.c1,.c1,.c1,.c0,.c2,.c0,.c1,.c0⟩) (.leaf ⟨.c0,.c1,.c2,.c2,.c2,.c1,.c1,.c2,.c0,.c2,.c1,.c0,.c0,.c0,.c1⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c0,.c2,.c1,.c2,.c1,.c2,.c2,.c1,.c0,.c0⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))) (.node (.node (.node (.leaf ⟨.c0,.c1,.c1,.c2,.c2,.c0,.c1,.c0,.c2,.c2,.c1,.c2,.c0,.c0,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c2,.c0,.c1,.c2,.c1,.c1,.c1,.c0,.c2,.c2⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c2,.c2,.c0,.c1,.c1,.c2,.c1,.c2,.c0,.c0,.c1,.c0⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c0,.c2,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c0,.c0,.c1,.c2⟩) (.leaf ⟨.c0,.c1,.c0,.c2,.c2,.c0,.c1,.c1,.c2,.c1,.c0,.c2,.c2,.c1,.c0⟩)) (.node (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c1,.c2,.c1,.c2,.c2,.c2,.c0,.c0,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))))) (.node (.node (.node (.node (.leaf ⟨.c0,.c1,.c0,.c1,.c2,.c1,.c2,.c0,.c2,.c2,.c2,.c0,.c1,.c0,.c1⟩) (.leaf ⟨.c0,.c0,.c0,.c1,.c2,.c2,.c1,.c1,.c0,.c1,.c2,.c1,.c2,.c2,.c0⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c0,.c1,.c1,.c1,.c2,.c0,.c2,.c1,.c0,.c2,.c2⟩) (.leaf ⟨.c0,.c1,.c0,.c1,.c2,.c2,.c1,.c2,.c2,.c0,.c0,.c1,.c2,.c1,.c0⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c0,.c1,.c2,.c2,.c1,.c1,.c2,.c0,.c0,.c0,.c2,.c1,.c2⟩) (.leaf ⟨.c0,.c1,.c1,.c2,.c2,.c2,.c2,.c1,.c0,.c0,.c0,.c0,.c2,.c1,.c1⟩)) (.node (.leaf ⟨.c0,.c0,.c1,.c0,.c2,.c1,.c1,.c2,.c1,.c2,.c2,.c0,.c0,.c2,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))) (.node (.node (.node (.leaf ⟨.c0,.c1,.c0,.c1,.c2,.c2,.c1,.c1,.c2,.c0,.c0,.c0,.c2,.c2,.c1⟩) (.leaf ⟨.c0,.c1,.c2,.c2,.c1,.c2,.c0,.c2,.c1,.c1,.c0,.c0,.c0,.c2,.c1⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c0,.c2,.c1,.c1,.c0,.c2,.c0,.c1,.c2,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c2,.c1,.c2,.c1,.c0,.c0,.c2,.c2,.c1,.c0,.c1⟩) (.leaf ⟨.c0,.c1,.c2,.c0,.c2,.c2,.c0,.c1,.c0,.c1,.c0,.c2,.c2,.c1,.c1⟩)) (.node (.leaf ⟨.c0,.c0,.c0,.c1,.c2,.c2,.c2,.c1,.c0,.c1,.c2,.c1,.c0,.c2,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))))) (.node (.node (.node (.node (.node (.leaf ⟨.c0,.c0,.c1,.c0,.c2,.c2,.c0,.c2,.c1,.c2,.c1,.c2,.c1,.c0,.c1⟩) (.leaf ⟨.c0,.c1,.c2,.c1,.c1,.c2,.c2,.c1,.c0,.c1,.c2,.c0,.c0,.c0,.c2⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c0,.c0,.c1,.c2,.c1,.c2,.c1,.c1,.c2,.c0,.c2⟩) (.leaf ⟨.c0,.c1,.c0,.c1,.c2,.c1,.c2,.c0,.c2,.c0,.c2,.c1,.c2,.c1,.c0⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c0,.c0,.c2,.c2,.c2,.c1,.c1,.c0,.c1,.c2,.c2,.c1,.c0⟩) (.leaf ⟨.c0,.c1,.c0,.c2,.c1,.c2,.c2,.c0,.c1,.c1,.c1,.c0,.c2,.c0,.c2⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c2,.c2,.c1,.c2,.c1,.c1,.c0,.c0,.c0,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))) (.node (.node (.node (.leaf ⟨.c0,.c1,.c1,.c1,.c2,.c0,.c1,.c0,.c2,.c2,.c2,.c0,.c0,.c2,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c0,.c2,.c1,.c0,.c1,.c2,.c2,.c2,.c1,.c1,.c0,.c2⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c2,.c0,.c0,.c1,.c2,.c1,.c1,.c2,.c2,.c1,.c0⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c2,.c0,.c1,.c0,.c1,.c0,.c2,.c1,.c2,.c2⟩) (.leaf ⟨.c0,.c1,.c0,.c2,.c2,.c2,.c1,.c2,.c1,.c1,.c0,.c0,.c2,.c0,.c1⟩)) (.node (.leaf ⟨.c0,.c1,.c1,.c2,.c1,.c1,.c2,.c0,.c2,.c2,.c0,.c0,.c1,.c0,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))))) (.node (.node (.node (.node (.leaf ⟨.c0,.c0,.c0,.c1,.c2,.c2,.c2,.c1,.c1,.c1,.c1,.c0,.c0,.c2,.c2⟩) (.leaf ⟨.c0,.c1,.c2,.c1,.c1,.c2,.c0,.c0,.c1,.c1,.c2,.c0,.c2,.c2,.c0⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c0,.c1,.c2,.c0,.c2,.c1,.c2,.c1,.c0,.c2⟩) (.leaf ⟨.c0,.c1,.c0,.c0,.c2,.c1,.c2,.c1,.c2,.c1,.c2,.c0,.c2,.c0,.c1⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c0,.c2,.c0,.c2,.c1,.c1,.c1,.c1,.c2,.c0,.c2,.c2,.c0⟩) (.leaf ⟨.c0,.c1,.c2,.c1,.c0,.c2,.c1,.c1,.c2,.c2,.c0,.c0,.c2,.c0,.c1⟩)) (.node (.leaf ⟨.c0,.c0,.c1,.c1,.c2,.c1,.c0,.c1,.c2,.c2,.c2,.c1,.c0,.c0,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))) (.node (.node (.node (.leaf ⟨.c0,.c1,.c0,.c2,.c0,.c2,.c2,.c1,.c1,.c1,.c1,.c0,.c2,.c2,.c0⟩) (.leaf ⟨.c0,.c1,.c2,.c2,.c1,.c2,.c2,.c0,.c1,.c1,.c1,.c0,.c0,.c2,.c0⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c2,.c1,.c1,.c0,.c2,.c2,.c0,.c0,.c2,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c1,.c0,.c2,.c2,.c2,.c2,.c0,.c1,.c0,.c1⟩) (.leaf ⟨.c0,.c1,.c1,.c0,.c2,.c1,.c2,.c1,.c1,.c2,.c0,.c2,.c2,.c0,.c0⟩)) (.node (.leaf ⟨.c0,.c0,.c0,.c1,.c2,.c1,.c2,.c2,.c1,.c2,.c1,.c0,.c1,.c2,.c0⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c2,.c2,.c2,.c0,.c1,.c2,.c1,.c1⟩) (.leaf ⟨.c0,.c1,.c0,.c2,.c0,.c2,.c1,.c1,.c1,.c1,.c2,.c0,.c0,.c2,.c2⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c2,.c2,.c1,.c2,.c2,.c0,.c0,.c1,.c1,.c0,.c1⟩) (.leaf ⟨.c0,.c1,.c0,.c2,.c2,.c2,.c1,.c0,.c1,.c0,.c2,.c1,.c2,.c0,.c1⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c0,.c1,.c2,.c2,.c1,.c1,.c0,.c2,.c0,.c1,.c2,.c2,.c0⟩) (.leaf ⟨.c0,.c0,.c0,.c1,.c2,.c1,.c2,.c0,.c2,.c2,.c1,.c1,.c2,.c1,.c0⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c2,.c0,.c2,.c1,.c0,.c1,.c2,.c2,.c0,.c1,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))) (.node (.node (.node (.leaf ⟨.c0,.c0,.c0,.c1,.c2,.c1,.c2,.c2,.c0,.c1,.c1,.c2,.c0,.c1,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c0,.c2,.c2,.c0,.c1,.c1,.c1,.c2,.c0,.c1,.c2,.c2⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c1,.c1,.c0,.c1,.c2,.c1,.c2,.c0,.c0,.c0,.c2,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c0,.c2,.c2,.c2,.c1,.c0,.c0,.c1,.c2,.c0,.c2,.c1,.c1⟩) (.leaf ⟨.c0,.c1,.c2,.c1,.c0,.c2,.c0,.c0,.c1,.c2,.c0,.c2,.c2,.c1,.c1⟩)) (.node (.leaf ⟨.c0,.c0,.c0,.c1,.c2,.c1,.c1,.c2,.c1,.c2,.c0,.c2,.c1,.c0,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))))) (.node (.node (.node (.node (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c2,.c1,.c2,.c0,.c2,.c2,.c1,.c1⟩) (.leaf ⟨.c0,.c0,.c0,.c1,.c2,.c1,.c1,.c0,.c2,.c2,.c1,.c1,.c2,.c0,.c2⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c1,.c1,.c0,.c1,.c2,.c2,.c0,.c0,.c2,.c1,.c2,.c0⟩) (.leaf ⟨.c0,.c1,.c2,.c0,.c2,.c1,.c1,.c2,.c1,.c2,.c0,.c0,.c2,.c0,.c1⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c0,.c2,.c2,.c2,.c1,.c0,.c0,.c2,.c1,.c0,.c2,.c1,.c1⟩) (.leaf ⟨.c0,.c1,.c0,.c0,.c2,.c2,.c1,.c1,.c1,.c2,.c0,.c1,.c2,.c2,.c0⟩)) (.node (.leaf ⟨.c0,.c0,.c1,.c0,.c2,.c1,.c1,.c2,.c1,.c2,.c1,.c0,.c0,.c2,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))) (.node (.node (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c2,.c0,.c1,.c2,.c1,.c1,.c0,.c2,.c0,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c0,.c2,.c1,.c2,.c1,.c1,.c2,.c2,.c2,.c0,.c1,.c0⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c0,.c2,.c1,.c0,.c2,.c1,.c2,.c1,.c0,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c1,.c2,.c2,.c0,.c0,.c2,.c0,.c1,.c1,.c2⟩) (.leaf ⟨.c0,.c1,.c0,.c0,.c2,.c0,.c1,.c1,.c2,.c2,.c1,.c1,.c2,.c0,.c2⟩)) (.node (.leaf ⟨.c0,.c0,.c0,.c1,.c2,.c2,.c2,.c1,.c2,.c1,.c1,.c0,.c2,.c1,.c0⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))))) (.node (.node (.node (.node (.node (.leaf ⟨.c0,.c0,.c1,.c0,.c2,.c2,.c2,.c1,.c1,.c1,.c1,.c0,.c2,.c0,.c2⟩) (.leaf ⟨.c0,.c0,.c0,.c1,.c2,.c1,.c2,.c0,.c2,.c2,.c1,.c1,.c1,.c0,.c2⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c2,.c0,.c1,.c2,.c2,.c2,.c0,.c1,.c0,.c1⟩) (.leaf ⟨.c0,.c1,.c0,.c1,.c2,.c0,.c2,.c0,.c1,.c1,.c2,.c0,.c2,.c2,.c1⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c0,.c0,.c2,.c2,.c1,.c2,.c1,.c2,.c0,.c1,.c1,.c0,.c2⟩) (.leaf ⟨.c0,.c1,.c0,.c2,.c0,.c1,.c2,.c1,.c1,.c1,.c0,.c2,.c2,.c2,.c0⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c1,.c2,.c2,.c0,.c1,.c1,.c0,.c2,.c0,.c0,.c1,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))) (.node (.node (.node (.leaf ⟨.c0,.c1,.c2,.c2,.c2,.c1,.c1,.c2,.c0,.c2,.c0,.c0,.c1,.c0,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c2,.c2,.c0,.c1,.c1,.c1,.c2,.c2,.c0,.c1⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c2,.c2,.c1,.c1,.c1,.c2,.c0,.c0,.c2,.c0⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c2,.c1,.c1,.c2,.c2,.c0,.c2,.c0,.c0,.c1,.c1⟩) (.leaf ⟨.c0,.c1,.c1,.c0,.c2,.c0,.c1,.c2,.c2,.c0,.c1,.c2,.c2,.c0,.c1⟩)) (.node (.leaf ⟨.c0,.c0,.c0,.c1,.c2,.c1,.c1,.c2,.c2,.c2,.c1,.c0,.c2,.c1,.c0⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))))) (.node (.node (.node (.node (.leaf ⟨.c0,.c1,.c2,.c2,.c0,.c1,.c0,.c0,.c2,.c2,.c1,.c0,.c1,.c2,.c1⟩) (.leaf ⟨.c0,.c0,.c0,.c1,.c2,.c2,.c2,.c1,.c1,.c1,.c0,.c1,.c2,.c0,.c2⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c2,.c0,.c1,.c2,.c2,.c1,.c1,.c2,.c0,.c1,.c0⟩) (.leaf ⟨.c0,.c1,.c0,.c2,.c0,.c0,.c1,.c2,.c2,.c1,.c1,.c2,.c2,.c1,.c0⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c0,.c2,.c1,.c2,.c1,.c1,.c1,.c2,.c2,.c0,.c0,.c2,.c0⟩) (.leaf ⟨.c0,.c1,.c0,.c2,.c2,.c0,.c1,.c0,.c2,.c1,.c2,.c0,.c2,.c1,.c1⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c2,.c2,.c2,.c0,.c1,.c2,.c1,.c1,.c0,.c0,.c1,.c0⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))) (.node (.node (.node (.leaf ⟨.c0,.c1,.c0,.c1,.c2,.c2,.c2,.c1,.c2,.c0,.c2,.c0,.c0,.c1,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c1,.c1,.c0,.c2,.c1,.c2,.c2,.c2,.c1,.c0,.c0⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c0,.c2,.c1,.c2,.c1,.c2,.c0,.c1,.c0,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c0,.c1,.c1,.c1,.c2,.c0,.c0,.c2,.c2,.c2,.c1⟩) (.leaf ⟨.c0,.c1,.c2,.c0,.c2,.c0,.c1,.c1,.c2,.c0,.c1,.c2,.c2,.c0,.c1⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c2,.c2,.c1,.c0,.c2,.c1,.c2,.c0,.c0,.c0,.c1,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))))))) (.node (.node (.node (.node (.node (.node (.leaf ⟨.c0,.c0,.c1,.c0,.c2,.c2,.c0,.c1,.c0,.c1,.c2,.c1,.c1,.c2,.c2⟩) (.leaf ⟨.c0,.c1,.c2,.c1,.c1,.c2,.c2,.c1,.c0,.c1,.c0,.c0,.c2,.c0,.c2⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c2,.c0,.c2,.c1,.c0,.c1,.c1,.c0,.c2,.c1,.c0,.c2⟩) (.leaf ⟨.c0,.c1,.c0,.c2,.c0,.c1,.c2,.c0,.c1,.c2,.c0,.c2,.c2,.c1,.c1⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c0,.c1,.c2,.c2,.c2,.c1,.c1,.c0,.c2,.c0,.c1,.c2,.c0⟩) (.leaf ⟨.c0,.c1,.c0,.c1,.c2,.c2,.c2,.c1,.c2,.c1,.c0,.c0,.c2,.c0,.c1⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c1,.c0,.c2,.c0,.c2,.c1,.c2,.c0,.c2,.c0,.c1,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))) (.node (.node (.node (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c2,.c2,.c1,.c2,.c0,.c2,.c0,.c1,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c0,.c2,.c2,.c2,.c1,.c0,.c1,.c1,.c2,.c0,.c1,.c2⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c2,.c2,.c0,.c1,.c1,.c2,.c1,.c0,.c2,.c0,.c0,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c0,.c2,.c2,.c2,.c1,.c1,.c0,.c0,.c2,.c1,.c0,.c2,.c1⟩) (.leaf ⟨.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c1,.c0,.c1,.c2,.c2,.c0,.c2⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c2,.c2,.c1,.c1,.c0,.c2,.c2,.c0,.c0,.c0,.c1,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))))) (.node (.node (.node (.node (.leaf ⟨.c0,.c1,.c2,.c1,.c2,.c1,.c2,.c2,.c0,.c2,.c0,.c0,.c1,.c0,.c1⟩) (.leaf ⟨.c0,.c1,.c0,.c2,.c2,.c2,.c2,.c1,.c0,.c1,.c0,.c1,.c0,.c2,.c1⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c0,.c1,.c0,.c2,.c2,.c2,.c0,.c1,.c1,.c2,.c1⟩) (.leaf ⟨.c0,.c1,.c1,.c0,.c2,.c1,.c2,.c1,.c1,.c0,.c0,.c2,.c2,.c2,.c0⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c0,.c2,.c1,.c2,.c1,.c1,.c0,.c1,.c2,.c0,.c2,.c2,.c0⟩) (.leaf ⟨.c0,.c1,.c0,.c2,.c0,.c2,.c1,.c2,.c1,.c0,.c1,.c1,.c2,.c2,.c0⟩)) (.node (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c1,.c1,.c2,.c2,.c2,.c1,.c0,.c0,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))) (.node (.node (.node (.leaf ⟨.c0,.c1,.c0,.c2,.c0,.c2,.c1,.c1,.c2,.c0,.c0,.c1,.c2,.c2,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c2,.c2,.c2,.c1,.c1,.c1,.c2,.c0,.c0,.c1⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c2,.c2,.c1,.c1,.c0,.c1,.c0,.c2,.c0,.c1,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c2,.c2,.c0,.c0,.c1,.c1,.c2,.c1,.c2,.c2,.c0,.c1,.c0⟩) (.leaf ⟨.c0,.c1,.c0,.c2,.c1,.c2,.c1,.c0,.c2,.c2,.c0,.c0,.c2,.c1,.c1⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c2,.c2,.c2,.c1,.c1,.c0,.c0,.c0,.c2,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))))) (.node (.node (.node (.node (.node (.leaf ⟨.c0,.c1,.c2,.c2,.c0,.c2,.c1,.c0,.c1,.c1,.c2,.c0,.c1,.c0,.c2⟩) (.leaf ⟨.c0,.c0,.c0,.c1,.c2,.c1,.c2,.c2,.c1,.c2,.c0,.c0,.c1,.c2,.c1⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c2,.c0,.c2,.c1,.c0,.c2,.c0,.c0,.c1,.c1,.c1,.c2⟩) (.leaf ⟨.c0,.c1,.c0,.c2,.c2,.c2,.c1,.c1,.c2,.c0,.c1,.c0,.c2,.c1,.c0⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c0,.c2,.c2,.c2,.c2,.c0,.c1,.c1,.c1,.c0,.c2,.c1,.c0⟩) (.leaf ⟨.c0,.c1,.c0,.c2,.c2,.c1,.c2,.c1,.c1,.c0,.c2,.c0,.c2,.c1,.c0⟩)) (.node (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c2,.c1,.c2,.c2,.c0,.c1,.c1,.c0,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))) (.node (.node (.node (.leaf ⟨.c0,.c1,.c0,.c1,.c2,.c2,.c1,.c1,.c1,.c0,.c0,.c2,.c2,.c0,.c2⟩) (.leaf ⟨.c0,.c1,.c0,.c2,.c1,.c2,.c2,.c1,.c2,.c1,.c1,.c0,.c2,.c0,.c0⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c1,.c1,.c2,.c0,.c2,.c2,.c0,.c1,.c0,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c0,.c2,.c2,.c1,.c0,.c2,.c0,.c1,.c1,.c2⟩) (.leaf ⟨.c0,.c1,.c2,.c0,.c2,.c1,.c0,.c1,.c2,.c1,.c0,.c2,.c2,.c1,.c0⟩)) (.node (.leaf ⟨.c0,.c0,.c1,.c2,.c2,.c1,.c1,.c0,.c2,.c2,.c1,.c2,.c0,.c0,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))))) (.node (.node (.node (.node (.leaf ⟨.c0,.c1,.c0,.c2,.c0,.c1,.c2,.c2,.c1,.c2,.c0,.c0,.c1,.c2,.c1⟩) (.leaf ⟨.c0,.c0,.c0,.c1,.c2,.c1,.c1,.c2,.c1,.c2,.c1,.c0,.c0,.c2,.c2⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c0,.c2,.c1,.c2,.c2,.c1,.c0,.c1,.c0,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c0,.c2,.c0,.c2,.c1,.c0,.c2,.c1,.c0,.c1,.c1,.c2,.c2⟩) (.leaf ⟨.c0,.c1,.c0,.c2,.c2,.c0,.c1,.c2,.c0,.c1,.c1,.c2,.c2,.c1,.c0⟩)) (.node (.leaf ⟨.c0,.c0,.c1,.c2,.c1,.c1,.c2,.c0,.c0,.c2,.c1,.c1,.c0,.c2,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))) (.node (.node (.node (.leaf ⟨.c0,.c1,.c0,.c2,.c0,.c2,.c2,.c2,.c1,.c1,.c0,.c1,.c0,.c2,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c0,.c2,.c1,.c2,.c2,.c1,.c2,.c1,.c2,.c1,.c0,.c0⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c2,.c0,.c0,.c0,.c1,.c2,.c1,.c0,.c2,.c1,.c1,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c2,.c1,.c1,.c2,.c1,.c0,.c0,.c2,.c2,.c0,.c1⟩) (.leaf ⟨.c0,.c1,.c1,.c1,.c2,.c2,.c0,.c1,.c2,.c0,.c2,.c1,.c2,.c0,.c0⟩)) (.node (.leaf ⟨.c0,.c0,.c0,.c1,.c2,.c1,.c1,.c2,.c2,.c2,.c1,.c2,.c0,.c0,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf ⟨.c0,.c0,.c1,.c2,.c1,.c1,.c0,.c2,.c1,.c2,.c2,.c2,.c0,.c0,.c1⟩) (.leaf ⟨.c0,.c1,.c2,.c0,.c2,.c2,.c2,.c1,.c0,.c1,.c0,.c1,.c2,.c0,.c1⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c1,.c2,.c1,.c2,.c2⟩) (.leaf ⟨.c0,.c1,.c2,.c1,.c1,.c0,.c0,.c1,.c2,.c2,.c0,.c2,.c2,.c1,.c0⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c0,.c1,.c2,.c2,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c2⟩) (.leaf ⟨.c0,.c0,.c0,.c1,.c2,.c1,.c1,.c2,.c1,.c2,.c1,.c0,.c2,.c2,.c0⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c2,.c2,.c1,.c1,.c1,.c0,.c0,.c2,.c0,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))) (.node (.node (.node (.leaf ⟨.c0,.c0,.c1,.c1,.c2,.c1,.c2,.c2,.c1,.c1,.c2,.c0,.c0,.c0,.c2⟩) (.leaf ⟨.c0,.c1,.c1,.c1,.c2,.c1,.c0,.c2,.c2,.c2,.c0,.c2,.c0,.c1,.c0⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c0,.c1,.c0,.c1,.c2,.c2,.c0,.c2,.c1,.c1,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c0,.c0,.c2,.c2,.c1,.c2,.c1,.c2,.c1,.c0,.c1,.c0,.c2⟩) (.leaf ⟨.c0,.c1,.c1,.c0,.c2,.c2,.c0,.c1,.c1,.c0,.c2,.c0,.c2,.c1,.c2⟩)) (.node (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c2,.c1,.c2,.c2,.c2,.c1,.c0,.c1,.c0⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))))) (.node (.node (.node (.node (.leaf ⟨.c0,.c1,.c0,.c2,.c2,.c1,.c1,.c2,.c0,.c2,.c0,.c0,.c1,.c2,.c1⟩) (.leaf ⟨.c0,.c1,.c0,.c2,.c0,.c2,.c1,.c1,.c1,.c1,.c0,.c2,.c2,.c2,.c0⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c2,.c0,.c2,.c0,.c1,.c1,.c1,.c2,.c0,.c0,.c1,.c2⟩) (.leaf ⟨.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c2,.c1,.c0,.c2,.c1,.c0⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c0,.c2,.c0,.c2,.c1,.c0,.c1,.c1,.c0,.c2,.c2,.c2,.c1⟩) (.leaf ⟨.c0,.c1,.c0,.c2,.c1,.c0,.c1,.c2,.c1,.c2,.c0,.c0,.c2,.c2,.c1⟩)) (.node (.leaf ⟨.c0,.c0,.c1,.c2,.c1,.c2,.c2,.c1,.c0,.c1,.c1,.c2,.c0,.c0,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))) (.node (.node (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c2,.c2,.c1,.c0,.c0,.c1,.c2,.c1,.c0,.c2⟩) (.leaf ⟨.c0,.c1,.c1,.c2,.c1,.c1,.c0,.c1,.c2,.c2,.c0,.c0,.c2,.c0,.c2⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c1,.c0,.c2,.c1,.c0,.c2,.c1,.c2,.c0,.c2,.c0,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c2,.c1,.c2,.c1,.c0,.c0,.c2,.c1,.c0,.c1,.c2⟩) (.leaf ⟨.c0,.c1,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c2,.c1,.c0,.c2,.c2,.c1⟩)) (.node (.leaf ⟨.c0,.c0,.c0,.c1,.c2,.c1,.c1,.c2,.c1,.c2,.c2,.c2,.c0,.c0,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))))) (.node (.node (.node (.node (.node (.leaf ⟨.c0,.c0,.c1,.c2,.c1,.c2,.c2,.c2,.c1,.c1,.c0,.c0,.c1,.c0,.c2⟩) (.leaf ⟨.c0,.c1,.c1,.c1,.c2,.c1,.c0,.c0,.c2,.c2,.c0,.c2,.c2,.c0,.c1⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c1,.c2,.c2,.c2,.c2,.c1,.c1,.c0⟩) (.leaf ⟨.c0,.c1,.c0,.c2,.c0,.c2,.c1,.c0,.c2,.c0,.c1,.c1,.c2,.c1,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c0,.c2,.c0,.c2,.c1,.c0,.c1,.c2,.c1,.c0,.c2,.c2,.c1⟩) (.leaf ⟨.c0,.c1,.c0,.c1,.c2,.c0,.c1,.c1,.c2,.c2,.c0,.c1,.c2,.c2,.c0⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c2,.c1,.c2,.c2,.c0,.c1,.c0,.c2,.c1,.c0,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))) (.node (.node (.node (.leaf ⟨.c0,.c1,.c1,.c0,.c2,.c0,.c0,.c1,.c2,.c2,.c2,.c0,.c1,.c2,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c1,.c2,.c1,.c2,.c2,.c0,.c2,.c1,.c2,.c0,.c1,.c0⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c0,.c0,.c0,.c1,.c2,.c1,.c2,.c2,.c1,.c2,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c2,.c1,.c2,.c1,.c2,.c0,.c0,.c1,.c0,.c2⟩) (.leaf ⟨.c0,.c1,.c0,.c0,.c2,.c0,.c1,.c1,.c2,.c1,.c2,.c1,.c2,.c0,.c2⟩)) (.node (.leaf ⟨.c0,.c0,.c0,.c1,.c2,.c2,.c1,.c1,.c0,.c1,.c0,.c2,.c2,.c2,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))))) (.node (.node (.node (.node (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c1,.c2,.c2,.c2,.c0,.c2,.c0,.c1,.c1⟩) (.leaf ⟨.c0,.c1,.c2,.c0,.c2,.c2,.c0,.c1,.c0,.c1,.c2,.c0,.c2,.c1,.c1⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c2,.c1,.c2,.c1,.c0,.c0,.c0,.c1,.c2,.c2⟩) (.leaf ⟨.c0,.c1,.c1,.c2,.c1,.c2,.c1,.c2,.c0,.c0,.c0,.c0,.c2,.c2,.c1⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c0,.c0,.c2,.c2,.c2,.c1,.c0,.c1,.c2,.c0,.c1,.c2,.c1⟩) (.leaf ⟨.c0,.c1,.c2,.c1,.c0,.c2,.c1,.c1,.c1,.c2,.c0,.c0,.c2,.c0,.c2⟩)) (.node (.leaf ⟨.c0,.c0,.c1,.c1,.c2,.c1,.c2,.c1,.c2,.c2,.c0,.c0,.c2,.c0,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))) (.node (.node (.node (.leaf ⟨.c0,.c1,.c0,.c2,.c0,.c2,.c1,.c0,.c1,.c1,.c0,.c2,.c1,.c2,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c2,.c1,.c1,.c2,.c1,.c2,.c2,.c0,.c1,.c0,.c0⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c2,.c0,.c2,.c1,.c2,.c2,.c1,.c1,.c0,.c0,.c0,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c1,.c2,.c2,.c2,.c0,.c0,.c2,.c1,.c1,.c0⟩) (.leaf ⟨.c0,.c1,.c2,.c0,.c0,.c2,.c1,.c1,.c2,.c0,.c0,.c1,.c2,.c2,.c1⟩)) (.node (.leaf ⟨.c0,.c1,.c0,.c1,.c2,.c2,.c2,.c2,.c1,.c1,.c0,.c0,.c0,.c2,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))))))) (.node (.node (.node (.node (.node (.node (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c2,.c0,.c1,.c2,.c2,.c2,.c1,.c0,.c1⟩) (.leaf ⟨.c0,.c1,.c0,.c2,.c0,.c2,.c1,.c2,.c1,.c1,.c0,.c2,.c0,.c2,.c1⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c2,.c2,.c1,.c2,.c2,.c1,.c0,.c1,.c0,.c0,.c1⟩) (.leaf ⟨.c0,.c1,.c0,.c0,.c2,.c2,.c1,.c2,.c2,.c1,.c1,.c0,.c2,.c0,.c1⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c0,.c2,.c0,.c2,.c1,.c0,.c2,.c0,.c2,.c1,.c2,.c1,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c2,.c1,.c0,.c1,.c1,.c2,.c2,.c2,.c0,.c1⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c1,.c1,.c1,.c2,.c0,.c0,.c2,.c2,.c2,.c0⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))) (.node (.node (.node (.leaf ⟨.c0,.c1,.c1,.c2,.c1,.c0,.c2,.c1,.c2,.c2,.c0,.c0,.c2,.c0,.c1⟩) (.leaf ⟨.c0,.c0,.c0,.c1,.c2,.c1,.c1,.c0,.c2,.c2,.c1,.c0,.c2,.c1,.c2⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c2,.c2,.c0,.c1,.c2,.c1,.c1,.c0,.c2,.c1,.c0,.c0⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c1,.c1,.c2,.c2,.c0,.c1,.c2,.c0,.c2,.c0,.c0,.c2,.c1⟩) (.leaf ⟨.c0,.c1,.c0,.c2,.c2,.c2,.c1,.c1,.c2,.c0,.c0,.c1,.c2,.c1,.c0⟩)) (.node (.leaf ⟨.c0,.c0,.c1,.c2,.c2,.c2,.c1,.c1,.c1,.c1,.c0,.c2,.c2,.c0,.c0⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))))) (.node (.node (.node (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c0,.c1,.c2,.c2,.c1,.c2,.c0,.c2,.c0,.c1,.c1⟩) (.leaf ⟨.c0,.c1,.c2,.c1,.c1,.c1,.c0,.c2,.c0,.c2,.c0,.c0,.c2,.c1,.c2⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c0,.c2,.c2,.c1,.c0,.c2,.c2,.c1,.c0,.c1⟩) (.leaf ⟨.c0,.c1,.c2,.c1,.c2,.c0,.c1,.c1,.c2,.c0,.c0,.c2,.c2,.c0,.c1⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c0,.c0,.c2,.c2,.c1,.c1,.c1,.c1,.c2,.c0,.c2,.c0,.c2⟩) (.leaf ⟨.c0,.c1,.c0,.c0,.c2,.c2,.c1,.c1,.c1,.c0,.c1,.c2,.c2,.c2,.c0⟩)) (.node (.leaf ⟨.c0,.c0,.c1,.c2,.c2,.c1,.c2,.c0,.c1,.c2,.c2,.c0,.c1,.c0,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))) (.node (.node (.node (.leaf ⟨.c0,.c1,.c0,.c2,.c0,.c2,.c1,.c2,.c2,.c1,.c1,.c0,.c2,.c1,.c0⟩) (.leaf ⟨.c0,.c1,.c2,.c2,.c2,.c1,.c2,.c0,.c0,.c2,.c0,.c1,.c1,.c0,.c1⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c2,.c0,.c2,.c1,.c2,.c2,.c1,.c0,.c1,.c1,.c0,.c0⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c0,.c1,.c0,.c2,.c1,.c2,.c0,.c2,.c1,.c1,.c2⟩) (.leaf ⟨.c0,.c1,.c2,.c1,.c1,.c0,.c2,.c0,.c1,.c0,.c2,.c2,.c2,.c1,.c0⟩)) (.node (.leaf ⟨.c0,.c0,.c0,.c1,.c2,.c1,.c2,.c1,.c2,.c2,.c2,.c0,.c0,.c1,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))))) (.node (.node (.node (.node (.node (.leaf ⟨.c0,.c0,.c1,.c2,.c2,.c2,.c1,.c2,.c1,.c2,.c1,.c0,.c0,.c0,.c1⟩) (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c2,.c1,.c1,.c0,.c1,.c2,.c0,.c2,.c0,.c2⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c0,.c1,.c0,.c2,.c2,.c2,.c1,.c0,.c2,.c1,.c1⟩) (.leaf ⟨.c0,.c1,.c1,.c0,.c2,.c2,.c1,.c2,.c1,.c0,.c0,.c2,.c2,.c0,.c1⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c0,.c1,.c2,.c2,.c1,.c1,.c1,.c0,.c2,.c2,.c0,.c2,.c0⟩) (.leaf ⟨.c0,.c1,.c1,.c2,.c0,.c2,.c1,.c0,.c1,.c0,.c0,.c2,.c2,.c2,.c1⟩)) (.node (.leaf ⟨.c0,.c0,.c1,.c0,.c2,.c2,.c2,.c1,.c2,.c1,.c1,.c0,.c0,.c1,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))) (.node (.node (.node (.leaf ⟨.c0,.c0,.c1,.c2,.c1,.c2,.c0,.c1,.c2,.c1,.c1,.c0,.c0,.c2,.c2⟩) (.leaf ⟨.c0,.c0,.c0,.c1,.c2,.c2,.c1,.c2,.c0,.c1,.c0,.c2,.c1,.c2,.c1⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c2,.c2,.c1,.c1,.c2,.c1,.c0,.c1,.c0,.c0,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c2,.c1,.c0,.c1,.c1,.c2,.c1,.c0,.c0,.c2,.c2,.c0,.c2⟩) (.leaf ⟨.c0,.c1,.c1,.c2,.c2,.c0,.c1,.c2,.c1,.c2,.c1,.c0,.c2,.c0,.c0⟩)) (.node (.leaf ⟨.c0,.c1,.c1,.c2,.c1,.c1,.c0,.c1,.c2,.c2,.c0,.c2,.c0,.c0,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))))) (.node (.node (.node (.node (.leaf ⟨.c0,.c0,.c1,.c2,.c1,.c1,.c2,.c0,.c0,.c1,.c1,.c2,.c0,.c2,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c1,.c2,.c1,.c0,.c0,.c2,.c2,.c1,.c1,.c2,.c0,.c2⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c2,.c0,.c1,.c2,.c1,.c1,.c2,.c2,.c1,.c0,.c0⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c1,.c2,.c1,.c2,.c0,.c2,.c1,.c2,.c0,.c2,.c0,.c0,.c1⟩) (.leaf ⟨.c0,.c1,.c1,.c2,.c2,.c0,.c2,.c0,.c1,.c0,.c2,.c0,.c2,.c1,.c1⟩)) (.node (.leaf ⟨.c0,.c0,.c1,.c0,.c2,.c1,.c1,.c2,.c0,.c2,.c1,.c1,.c0,.c2,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))) (.node (.node (.node (.leaf ⟨.c0,.c1,.c0,.c2,.c1,.c2,.c1,.c1,.c1,.c0,.c0,.c2,.c2,.c2,.c0⟩) (.leaf ⟨.c0,.c0,.c0,.c1,.c2,.c1,.c1,.c2,.c0,.c2,.c0,.c2,.c1,.c1,.c2⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c1,.c0,.c2,.c2,.c0,.c1,.c0,.c2,.c2,.c1,.c0,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c2,.c0,.c1,.c1,.c0,.c2,.c2,.c1,.c2,.c0⟩) (.leaf ⟨.c0,.c1,.c0,.c1,.c2,.c0,.c2,.c1,.c1,.c2,.c0,.c2,.c2,.c1,.c0⟩)) (.node (.leaf ⟨.c0,.c1,.c1,.c2,.c1,.c1,.c0,.c0,.c2,.c2,.c2,.c0,.c1,.c0,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf ⟨.c0,.c0,.c1,.c2,.c1,.c2,.c1,.c2,.c0,.c2,.c0,.c1,.c0,.c2,.c1⟩) (.leaf ⟨.c0,.c1,.c2,.c2,.c2,.c2,.c0,.c1,.c1,.c1,.c2,.c0,.c1,.c0,.c0⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c2,.c2,.c0,.c0,.c1,.c2,.c1,.c1,.c2,.c0,.c0,.c1⟩) (.leaf ⟨.c0,.c1,.c0,.c1,.c2,.c1,.c1,.c2,.c2,.c2,.c0,.c0,.c2,.c0,.c1⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c2,.c2,.c1,.c1,.c2,.c0,.c1,.c0,.c0,.c1,.c2⟩) (.leaf ⟨.c0,.c1,.c0,.c1,.c2,.c2,.c2,.c2,.c1,.c1,.c0,.c1,.c0,.c2,.c0⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c2,.c0,.c1,.c1,.c2,.c0,.c0,.c1,.c2,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))) (.node (.node (.node (.leaf ⟨.c0,.c1,.c2,.c2,.c0,.c1,.c2,.c0,.c2,.c2,.c1,.c0,.c1,.c0,.c1⟩) (.leaf ⟨.c0,.c1,.c0,.c2,.c0,.c2,.c2,.c1,.c1,.c1,.c0,.c1,.c0,.c2,.c2⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c0,.c2,.c2,.c1,.c1,.c1,.c2,.c0,.c2,.c0⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c0,.c2,.c2,.c2,.c1,.c0,.c2,.c1,.c1,.c0,.c2,.c0,.c1⟩) (.leaf ⟨.c0,.c1,.c2,.c1,.c1,.c2,.c1,.c0,.c1,.c0,.c2,.c2,.c2,.c0,.c0⟩)) (.node (.leaf ⟨.c0,.c1,.c1,.c0,.c2,.c1,.c0,.c2,.c2,.c2,.c2,.c0,.c1,.c0,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))))) (.node (.node (.node (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c2,.c1,.c1,.c0,.c1,.c0,.c2,.c0,.c2,.c2⟩) (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c1,.c1,.c2,.c0,.c2,.c1,.c0,.c2,.c0,.c2⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c0,.c1,.c2,.c1,.c2,.c0,.c2,.c1,.c1,.c0,.c2⟩) (.leaf ⟨.c0,.c1,.c0,.c2,.c2,.c1,.c1,.c0,.c2,.c2,.c0,.c1,.c2,.c0,.c1⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c0,.c1,.c2,.c2,.c1,.c0,.c0,.c2,.c0,.c2,.c1,.c1,.c2⟩) (.leaf ⟨.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c0,.c1,.c2,.c2,.c0,.c1⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c1,.c2,.c2,.c0,.c1,.c2,.c1,.c0,.c0,.c2,.c0,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))) (.node (.node (.node (.leaf ⟨.c0,.c1,.c0,.c1,.c2,.c2,.c1,.c0,.c1,.c0,.c2,.c2,.c1,.c2,.c0⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c2,.c1,.c1,.c2,.c0,.c2,.c0,.c1,.c2⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c2,.c2,.c2,.c0,.c1,.c1,.c0,.c2,.c1,.c0,.c1,.c0⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c2,.c1,.c0,.c2,.c0,.c1,.c2,.c2,.c0,.c0,.c1,.c1,.c2⟩) (.leaf ⟨.c0,.c1,.c2,.c1,.c1,.c0,.c1,.c2,.c1,.c0,.c2,.c0,.c2,.c2,.c0⟩)) (.node (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c1,.c2,.c1,.c2,.c0,.c2,.c1,.c0,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))))) (.node (.node (.node (.node (.node (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c2,.c1,.c0,.c2,.c2,.c2,.c1,.c0,.c1,.c1⟩) (.leaf ⟨.c0,.c1,.c1,.c2,.c1,.c1,.c2,.c2,.c0,.c2,.c1,.c0,.c0,.c0,.c2⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c1,.c2,.c0,.c1,.c0,.c2,.c0,.c2,.c0,.c1,.c1,.c2⟩) (.leaf ⟨.c0,.c1,.c0,.c1,.c2,.c2,.c1,.c0,.c1,.c2,.c0,.c1,.c2,.c2,.c0⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c0,.c2,.c2,.c2,.c2,.c1,.c1,.c0,.c1,.c2,.c1,.c0,.c0⟩) (.leaf ⟨.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c1,.c2,.c1,.c0,.c2,.c2,.c0⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c0,.c1,.c2,.c1,.c2,.c2,.c0,.c0,.c2,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))) (.node (.node (.node (.leaf ⟨.c0,.c1,.c0,.c2,.c2,.c1,.c1,.c2,.c1,.c2,.c0,.c0,.c2,.c0,.c1⟩) (.leaf ⟨.c0,.c0,.c0,.c1,.c2,.c1,.c1,.c0,.c2,.c2,.c1,.c2,.c2,.c0,.c1⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c0,.c2,.c1,.c0,.c0,.c1,.c2,.c2,.c1,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c2,.c1,.c1,.c2,.c2,.c0,.c0,.c0,.c1,.c2⟩) (.leaf ⟨.c0,.c1,.c2,.c0,.c0,.c0,.c2,.c1,.c2,.c1,.c1,.c2,.c2,.c0,.c1⟩)) (.node (.leaf ⟨.c0,.c0,.c1,.c1,.c2,.c1,.c0,.c2,.c2,.c2,.c0,.c1,.c2,.c1,.c0⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))))) (.node (.node (.node (.node (.leaf ⟨.c0,.c0,.c0,.c1,.c2,.c1,.c2,.c1,.c2,.c1,.c2,.c1,.c0,.c0,.c2⟩) (.leaf ⟨.c0,.c1,.c1,.c2,.c1,.c1,.c2,.c0,.c2,.c2,.c1,.c0,.c2,.c0,.c0⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c0,.c0,.c1,.c2,.c1,.c0,.c1,.c2,.c2,.c2,.c1⟩) (.leaf ⟨.c0,.c1,.c0,.c2,.c0,.c1,.c1,.c2,.c2,.c0,.c1,.c2,.c2,.c1,.c0⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c1,.c0,.c2,.c2,.c0,.c2,.c1,.c2,.c0,.c2,.c1,.c0,.c1⟩) (.leaf ⟨.c0,.c1,.c2,.c1,.c0,.c0,.c1,.c1,.c2,.c0,.c0,.c2,.c2,.c2,.c1⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c2,.c2,.c2,.c0,.c1,.c0,.c1,.c2,.c0,.c1,.c1,.c0⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))) (.node (.node (.node (.leaf ⟨.c0,.c1,.c0,.c1,.c2,.c2,.c1,.c2,.c2,.c1,.c0,.c0,.c2,.c0,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c1,.c2,.c0,.c2,.c1,.c1,.c1,.c2,.c0,.c2,.c0⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c1,.c0,.c0,.c1,.c2,.c1,.c0,.c0,.c2,.c1,.c2,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c2,.c1,.c0,.c0,.c2,.c1,.c2,.c2,.c2,.c1,.c0,.c1,.c0⟩) (.leaf ⟨.c0,.c1,.c0,.c1,.c2,.c0,.c1,.c2,.c0,.c2,.c0,.c2,.c2,.c1,.c1⟩)) (.node (.leaf ⟨.c0,.c0,.c1,.c0,.c2,.c1,.c1,.c2,.c2,.c2,.c2,.c0,.c1,.c0,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))))))) (.node (.node (.node (.node (.node (.node (.leaf ⟨.c0,.c0,.c1,.c2,.c2,.c2,.c1,.c1,.c2,.c2,.c1,.c0,.c0,.c0,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c1,.c1,.c2,.c0,.c1,.c2,.c1,.c2,.c0,.c0,.c2⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c2,.c0,.c1,.c2,.c1,.c2,.c0,.c2,.c0,.c1⟩) (.leaf ⟨.c0,.c1,.c1,.c2,.c1,.c0,.c2,.c1,.c1,.c0,.c2,.c2,.c2,.c0,.c0⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c0,.c0,.c2,.c2,.c1,.c1,.c2,.c2,.c1,.c0,.c2,.c1,.c0⟩) (.leaf ⟨.c0,.c1,.c1,.c0,.c2,.c2,.c0,.c1,.c2,.c2,.c0,.c0,.c2,.c1,.c1⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c2,.c2,.c1,.c2,.c1,.c0,.c0,.c1,.c0,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))) (.node (.node (.node (.leaf ⟨.c0,.c1,.c1,.c2,.c0,.c1,.c2,.c2,.c2,.c2,.c0,.c0,.c1,.c0,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c0,.c2,.c1,.c0,.c2,.c0,.c2,.c1,.c1,.c2,.c1,.c2⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c0,.c2,.c1,.c1,.c0,.c2,.c2,.c2,.c1,.c0⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c2,.c2,.c0,.c1,.c1,.c0,.c2,.c1,.c1,.c0,.c2⟩) (.leaf ⟨.c0,.c1,.c0,.c2,.c2,.c1,.c2,.c1,.c0,.c1,.c2,.c0,.c2,.c1,.c0⟩)) (.node (.leaf ⟨.c0,.c0,.c0,.c1,.c2,.c1,.c2,.c2,.c1,.c2,.c0,.c2,.c1,.c1,.c0⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))))) (.node (.node (.node (.node (.leaf ⟨.c0,.c0,.c1,.c0,.c2,.c2,.c1,.c1,.c1,.c1,.c2,.c0,.c0,.c2,.c2⟩) (.leaf ⟨.c0,.c1,.c2,.c1,.c1,.c2,.c2,.c0,.c1,.c1,.c2,.c0,.c0,.c0,.c2⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c2,.c0,.c1,.c0,.c2,.c1,.c1,.c2,.c0,.c1,.c2,.c0⟩) (.leaf ⟨.c0,.c1,.c1,.c0,.c2,.c2,.c1,.c2,.c0,.c0,.c1,.c1,.c2,.c0,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c0,.c2,.c1,.c2,.c1,.c1,.c0,.c0,.c1,.c2,.c2,.c2,.c0⟩) (.leaf ⟨.c0,.c1,.c0,.c0,.c2,.c2,.c1,.c2,.c2,.c1,.c0,.c0,.c2,.c1,.c1⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c1,.c1,.c1,.c2,.c0,.c2,.c2,.c0,.c0,.c0,.c1,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))) (.node (.node (.node (.leaf ⟨.c0,.c1,.c0,.c1,.c2,.c2,.c2,.c1,.c2,.c0,.c0,.c0,.c1,.c1,.c2⟩) (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c2,.c0,.c2,.c1,.c1,.c1,.c0,.c2,.c0,.c2⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c2,.c2,.c1,.c2,.c2,.c1,.c0,.c1,.c1,.c0,.c0⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c2,.c1,.c0,.c2,.c0,.c1,.c0,.c2,.c1,.c1,.c2⟩) (.leaf ⟨.c0,.c1,.c2,.c0,.c2,.c1,.c0,.c1,.c2,.c2,.c0,.c1,.c2,.c1,.c0⟩)) (.node (.leaf ⟨.c0,.c0,.c0,.c1,.c2,.c2,.c1,.c1,.c0,.c1,.c2,.c2,.c2,.c1,.c0⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))))) (.node (.node (.node (.node (.node (.leaf ⟨.c0,.c0,.c1,.c0,.c2,.c2,.c0,.c2,.c1,.c1,.c1,.c0,.c2,.c1,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c1,.c1,.c1,.c0,.c2,.c2,.c2,.c0,.c1,.c0,.c2⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c2,.c1,.c1,.c0,.c0,.c2,.c2,.c2,.c0,.c1⟩) (.leaf ⟨.c0,.c1,.c1,.c1,.c2,.c2,.c1,.c0,.c0,.c2,.c0,.c2,.c2,.c0,.c1⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c1,.c2,.c2,.c2,.c2,.c1,.c0,.c0,.c0,.c0,.c1,.c2,.c1⟩) (.leaf ⟨.c0,.c1,.c1,.c2,.c2,.c2,.c2,.c0,.c1,.c0,.c0,.c0,.c2,.c1,.c1⟩)) (.node (.leaf ⟨.c0,.c0,.c1,.c0,.c2,.c2,.c2,.c1,.c0,.c1,.c1,.c1,.c0,.c2,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))) (.node (.node (.node (.leaf ⟨.c0,.c1,.c0,.c1,.c2,.c2,.c1,.c1,.c2,.c0,.c2,.c0,.c0,.c2,.c1⟩) (.leaf ⟨.c0,.c1,.c2,.c2,.c1,.c2,.c2,.c1,.c0,.c1,.c1,.c0,.c0,.c2,.c0⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c2,.c0,.c0,.c0,.c1,.c2,.c1,.c1,.c2,.c0,.c1,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c2,.c1,.c0,.c0,.c2,.c2,.c1,.c1,.c0,.c2,.c0,.c2,.c1⟩) (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c1,.c0,.c1,.c2,.c2,.c0,.c2,.c2,.c1,.c0⟩)) (.node (.leaf ⟨.c0,.c0,.c1,.c1,.c2,.c1,.c1,.c0,.c2,.c2,.c2,.c0,.c0,.c1,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))))) (.node (.node (.node (.node (.leaf ⟨.c0,.c1,.c0,.c2,.c0,.c1,.c1,.c0,.c2,.c2,.c0,.c2,.c2,.c1,.c1⟩) (.leaf ⟨.c0,.c0,.c0,.c1,.c2,.c1,.c2,.c1,.c2,.c2,.c2,.c1,.c1,.c0,.c0⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c2,.c2,.c0,.c1,.c2,.c0,.c1,.c2,.c1,.c1,.c0,.c0⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c0,.c1,.c2,.c2,.c1,.c2,.c0,.c1,.c0,.c2,.c2,.c1,.c0⟩) (.leaf ⟨.c0,.c1,.c0,.c0,.c2,.c0,.c1,.c2,.c1,.c1,.c1,.c2,.c2,.c2,.c0⟩)) (.node (.leaf ⟨.c0,.c0,.c1,.c2,.c1,.c1,.c1,.c1,.c2,.c2,.c2,.c0,.c0,.c0,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))) (.node (.node (.node (.leaf ⟨.c0,.c1,.c0,.c2,.c0,.c2,.c2,.c1,.c1,.c0,.c2,.c1,.c1,.c2,.c0⟩) (.leaf ⟨.c0,.c0,.c1,.c0,.c2,.c1,.c0,.c2,.c0,.c2,.c2,.c1,.c1,.c2,.c1⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c2,.c1,.c2,.c1,.c2,.c0,.c2,.c0,.c0,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c2,.c1,.c0,.c2,.c1,.c1,.c1,.c2,.c2,.c0,.c0,.c0,.c2⟩) (.leaf ⟨.c0,.c1,.c2,.c0,.c2,.c2,.c0,.c1,.c0,.c2,.c0,.c1,.c2,.c1,.c1⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c1,.c1,.c1,.c0,.c2,.c2,.c2,.c0,.c2,.c0,.c1,.c0⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c1,.c2,.c2,.c2,.c0,.c1,.c0,.c2,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c2,.c1,.c1,.c0,.c2,.c2,.c1,.c0,.c2,.c0,.c1⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c0,.c1,.c2,.c1,.c2,.c1,.c0,.c2,.c2,.c0,.c1⟩) (.leaf ⟨.c0,.c1,.c0,.c1,.c2,.c1,.c1,.c2,.c0,.c0,.c0,.c2,.c2,.c2,.c1⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c0,.c2,.c0,.c2,.c1,.c1,.c0,.c1,.c1,.c2,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c1,.c2,.c1,.c2,.c1,.c2,.c2,.c0,.c0,.c0,.c1,.c2⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c1,.c1,.c1,.c2,.c2,.c0,.c2,.c0,.c0,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))) (.node (.node (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c0,.c1,.c1,.c1,.c2,.c2,.c2,.c0,.c0,.c2,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c1,.c2,.c1,.c0,.c2,.c2,.c2,.c1,.c2,.c0,.c1,.c0⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c1,.c0,.c2,.c1,.c1,.c1,.c2,.c2,.c0,.c0,.c2,.c0⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c0,.c0,.c2,.c2,.c2,.c1,.c0,.c0,.c1,.c2,.c1,.c1,.c2⟩) (.leaf ⟨.c0,.c1,.c2,.c1,.c1,.c2,.c1,.c0,.c1,.c0,.c0,.c2,.c2,.c2,.c0⟩)) (.node (.leaf ⟨.c0,.c0,.c0,.c1,.c2,.c1,.c2,.c2,.c2,.c2,.c1,.c0,.c1,.c1,.c0⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))))) (.node (.node (.node (.node (.leaf ⟨.c0,.c0,.c1,.c2,.c2,.c1,.c2,.c2,.c1,.c2,.c0,.c0,.c1,.c0,.c1⟩) (.leaf ⟨.c0,.c1,.c2,.c1,.c1,.c2,.c1,.c0,.c0,.c1,.c2,.c0,.c2,.c0,.c2⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c2,.c0,.c2,.c1,.c0,.c1,.c0,.c2,.c1,.c1,.c0,.c2⟩) (.leaf ⟨.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c0,.c2,.c1,.c0,.c2,.c1,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c0,.c0,.c2,.c2,.c1,.c1,.c0,.c2,.c1,.c0,.c2,.c1,.c2⟩) (.leaf ⟨.c0,.c1,.c0,.c0,.c2,.c2,.c1,.c1,.c1,.c1,.c2,.c0,.c2,.c2,.c0⟩)) (.node (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c2,.c0,.c1,.c2,.c2,.c2,.c0,.c1,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))) (.node (.node (.node (.leaf ⟨.c0,.c1,.c0,.c2,.c1,.c2,.c1,.c0,.c1,.c2,.c1,.c0,.c2,.c0,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c2,.c1,.c1,.c2,.c0,.c2,.c1,.c0,.c2⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c2,.c2,.c1,.c1,.c2,.c0,.c2,.c1,.c0,.c1,.c0⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c2,.c2,.c1,.c1,.c2,.c0,.c2,.c1,.c0,.c0,.c1⟩) (.leaf ⟨.c0,.c1,.c0,.c2,.c0,.c0,.c1,.c2,.c1,.c1,.c0,.c2,.c2,.c2,.c1⟩)) (.node (.leaf ⟨.c0,.c0,.c0,.c1,.c2,.c1,.c1,.c2,.c2,.c2,.c2,.c0,.c0,.c1,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))))) (.node (.node (.node (.node (.node (.leaf ⟨.c0,.c0,.c1,.c2,.c2,.c2,.c0,.c1,.c0,.c2,.c0,.c1,.c2,.c1,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c1,.c1,.c0,.c2,.c0,.c2,.c0,.c1,.c1,.c2,.c2⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c0,.c0,.c0,.c1,.c2,.c1,.c2,.c2,.c2,.c1,.c1⟩) (.leaf ⟨.c0,.c1,.c1,.c1,.c2,.c2,.c0,.c2,.c1,.c0,.c0,.c2,.c2,.c0,.c1⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c0,.c0,.c2,.c2,.c1,.c1,.c1,.c2,.c0,.c1,.c2,.c0,.c2⟩) (.leaf ⟨.c0,.c1,.c1,.c0,.c2,.c0,.c2,.c1,.c2,.c0,.c2,.c0,.c2,.c1,.c1⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c2,.c0,.c2,.c1,.c0,.c2,.c1,.c2,.c0,.c1,.c0,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))) (.node (.node (.node (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c2,.c1,.c2,.c1,.c0,.c2,.c0,.c1,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c1,.c2,.c2,.c1,.c0,.c0,.c1,.c2,.c1,.c0,.c2,.c2⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c1,.c2,.c1,.c2,.c2,.c1,.c2,.c0⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c2,.c0,.c1,.c0,.c2,.c1,.c0,.c2,.c1,.c2⟩) (.leaf ⟨.c0,.c1,.c0,.c0,.c2,.c2,.c1,.c1,.c1,.c0,.c2,.c1,.c2,.c2,.c0⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c2,.c2,.c0,.c1,.c2,.c1,.c1,.c0,.c2,.c0,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))))) (.node (.node (.node (.node (.leaf ⟨.c0,.c1,.c1,.c2,.c0,.c1,.c0,.c2,.c2,.c2,.c0,.c0,.c1,.c2,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c1,.c1,.c0,.c2,.c2,.c2,.c2,.c1,.c0,.c0,.c1⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c1,.c2,.c0,.c1,.c2,.c2,.c0,.c2,.c0,.c1,.c1,.c0⟩) (.leaf ⟨.c0,.c1,.c0,.c1,.c2,.c0,.c2,.c1,.c2,.c1,.c0,.c2,.c2,.c1,.c0⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c0,.c2,.c2,.c2,.c1,.c2,.c0,.c2,.c0,.c1,.c1,.c1,.c0⟩) (.leaf ⟨.c0,.c1,.c1,.c2,.c1,.c0,.c0,.c2,.c1,.c2,.c0,.c0,.c2,.c2,.c1⟩)) (.node (.leaf ⟨.c0,.c0,.c1,.c2,.c1,.c2,.c0,.c1,.c2,.c1,.c1,.c0,.c2,.c2,.c0⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))) (.node (.node (.node (.leaf ⟨.c0,.c1,.c0,.c2,.c0,.c2,.c1,.c0,.c1,.c0,.c2,.c1,.c2,.c2,.c1⟩) (.leaf ⟨.c0,.c1,.c2,.c2,.c1,.c1,.c2,.c1,.c0,.c2,.c0,.c2,.c0,.c1,.c0⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c2,.c2,.c2,.c1,.c1,.c0,.c2,.c0,.c0,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c2,.c2,.c0,.c2,.c1,.c0,.c1,.c0,.c1,.c1,.c2⟩) (.leaf ⟨.c0,.c1,.c1,.c0,.c2,.c1,.c0,.c2,.c1,.c2,.c1,.c0,.c2,.c2,.c0⟩)) (.node (.leaf ⟨.c0,.c0,.c1,.c0,.c2,.c1,.c1,.c2,.c2,.c2,.c1,.c1,.c0,.c2,.c0⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))))))) (.node (.node (.node (.node (.node (.node (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c1,.c0,.c2,.c2,.c2,.c2,.c1,.c0,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c0,.c2,.c2,.c2,.c2,.c1,.c1,.c1,.c1,.c0,.c2,.c0⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c1,.c1,.c0,.c2,.c2,.c1,.c0,.c2,.c0,.c0,.c1,.c2⟩) (.leaf ⟨.c0,.c1,.c1,.c0,.c2,.c2,.c1,.c2,.c2,.c0,.c0,.c0,.c2,.c1,.c1⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c1,.c0,.c2,.c2,.c0,.c1,.c0,.c0,.c2,.c2,.c1,.c2,.c1⟩) (.leaf ⟨.c0,.c0,.c0,.c1,.c2,.c2,.c1,.c0,.c1,.c1,.c2,.c2,.c2,.c0,.c1⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c0,.c2,.c1,.c1,.c1,.c2,.c0,.c2,.c0,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))) (.node (.node (.node (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c2,.c0,.c1,.c2,.c2,.c2,.c1,.c0,.c1,.c1⟩) (.leaf ⟨.c0,.c0,.c0,.c1,.c2,.c1,.c1,.c0,.c2,.c2,.c2,.c2,.c1,.c0,.c1⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c0,.c2,.c2,.c1,.c2,.c1,.c2,.c1,.c0,.c0⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c0,.c2,.c2,.c2,.c2,.c1,.c1,.c0,.c0,.c1,.c1,.c2,.c0⟩) (.leaf ⟨.c0,.c1,.c0,.c2,.c1,.c2,.c2,.c1,.c2,.c0,.c0,.c0,.c2,.c1,.c1⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c0,.c2,.c2,.c1,.c2,.c1,.c1,.c0,.c2,.c0,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))))) (.node (.node (.node (.node (.leaf ⟨.c0,.c1,.c0,.c2,.c0,.c0,.c2,.c0,.c1,.c1,.c2,.c1,.c1,.c2,.c2⟩) (.leaf ⟨.c0,.c1,.c0,.c2,.c0,.c2,.c2,.c1,.c2,.c1,.c1,.c0,.c2,.c1,.c0⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c0,.c1,.c2,.c2,.c1,.c0,.c2,.c2,.c0,.c1,.c1⟩) (.leaf ⟨.c0,.c1,.c0,.c1,.c2,.c1,.c1,.c2,.c2,.c2,.c0,.c1,.c2,.c0,.c0⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c0,.c2,.c2,.c2,.c2,.c1,.c2,.c1,.c0,.c1,.c0,.c0,.c1⟩) (.leaf ⟨.c0,.c1,.c0,.c2,.c0,.c1,.c1,.c2,.c2,.c2,.c1,.c0,.c2,.c1,.c0⟩)) (.node (.leaf ⟨.c0,.c0,.c1,.c2,.c2,.c2,.c1,.c1,.c1,.c1,.c2,.c0,.c0,.c2,.c0⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))) (.node (.node (.node (.leaf ⟨.c0,.c1,.c0,.c1,.c2,.c2,.c1,.c0,.c0,.c0,.c2,.c2,.c1,.c2,.c1⟩) (.leaf ⟨.c0,.c0,.c0,.c1,.c2,.c2,.c1,.c1,.c0,.c1,.c2,.c2,.c0,.c2,.c1⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c1,.c0,.c0,.c2,.c2,.c1,.c0,.c0,.c2,.c1,.c2,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c0,.c1,.c1,.c2,.c2,.c2,.c2,.c0,.c1,.c0,.c1⟩) (.leaf ⟨.c0,.c1,.c0,.c0,.c2,.c2,.c1,.c1,.c1,.c2,.c1,.c0,.c2,.c0,.c2⟩)) (.node (.leaf ⟨.c0,.c0,.c0,.c1,.c2,.c1,.c1,.c2,.c0,.c2,.c1,.c1,.c2,.c2,.c0⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))))) (.node (.node (.node (.node (.node (.leaf ⟨.c0,.c0,.c1,.c2,.c1,.c2,.c1,.c1,.c2,.c1,.c0,.c0,.c2,.c0,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c0,.c2,.c2,.c1,.c1,.c2,.c1,.c2,.c0,.c2,.c0,.c1⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c0,.c1,.c0,.c2,.c1,.c0,.c1,.c2,.c1,.c2,.c2⟩) (.leaf ⟨.c0,.c1,.c0,.c2,.c0,.c2,.c1,.c2,.c2,.c0,.c1,.c1,.c2,.c1,.c0⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c0,.c1,.c2,.c2,.c1,.c1,.c0,.c0,.c2,.c1,.c0,.c2,.c2⟩) (.leaf ⟨.c0,.c1,.c0,.c2,.c1,.c2,.c1,.c1,.c0,.c2,.c1,.c0,.c2,.c2,.c0⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c0,.c1,.c1,.c2,.c1,.c0,.c2,.c0,.c2,.c2,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))) (.node (.node (.node (.leaf ⟨.c0,.c0,.c1,.c2,.c1,.c2,.c0,.c1,.c0,.c1,.c1,.c2,.c0,.c2,.c2⟩) (.leaf ⟨.c0,.c1,.c0,.c2,.c1,.c2,.c2,.c0,.c1,.c1,.c0,.c0,.c2,.c2,.c1⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c2,.c2,.c2,.c0,.c0,.c1,.c0,.c2,.c1,.c1,.c0,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c2,.c0,.c2,.c1,.c0,.c1,.c2,.c1,.c2,.c0⟩) (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c1,.c2,.c2,.c1,.c2,.c2,.c1,.c0⟩)) (.node (.leaf ⟨.c0,.c0,.c0,.c1,.c2,.c2,.c2,.c0,.c1,.c1,.c1,.c0,.c2,.c2,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))))) (.node (.node (.node (.node (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c2,.c1,.c0,.c2,.c2,.c2,.c1,.c1,.c0,.c1⟩) (.leaf ⟨.c0,.c0,.c0,.c1,.c2,.c2,.c1,.c2,.c1,.c1,.c0,.c2,.c1,.c2,.c0⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c2,.c0,.c1,.c2,.c0,.c0,.c1,.c2,.c2,.c1,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c0,.c2,.c2,.c2,.c1,.c2,.c0,.c1,.c1,.c0,.c2,.c1,.c0⟩) (.leaf ⟨.c0,.c1,.c0,.c2,.c2,.c0,.c2,.c1,.c1,.c2,.c1,.c0,.c2,.c1,.c0⟩)) (.node (.leaf ⟨.c0,.c0,.c1,.c0,.c2,.c2,.c2,.c1,.c2,.c1,.c1,.c1,.c0,.c0,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))) (.node (.node (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c2,.c2,.c0,.c1,.c1,.c2,.c1,.c0,.c1,.c0,.c2⟩) (.leaf ⟨.c0,.c1,.c2,.c0,.c0,.c2,.c0,.c1,.c2,.c1,.c1,.c0,.c2,.c2,.c1⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c2,.c2,.c1,.c2,.c1,.c1,.c0,.c0,.c1,.c0,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c0,.c1,.c1,.c1,.c2,.c0,.c2,.c1,.c2,.c0,.c2⟩) (.leaf ⟨.c0,.c1,.c0,.c2,.c0,.c2,.c1,.c2,.c2,.c1,.c0,.c0,.c2,.c1,.c1⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c2,.c2,.c1,.c0,.c2,.c1,.c2,.c1,.c0,.c0,.c1,.c0⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c2,.c2,.c2,.c2,.c0,.c1,.c1,.c0,.c1⟩) (.leaf ⟨.c0,.c0,.c0,.c1,.c2,.c1,.c1,.c1,.c2,.c2,.c2,.c2,.c0,.c1,.c0⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c0,.c1,.c0,.c1,.c2,.c2,.c2,.c0,.c1,.c1,.c2⟩) (.leaf ⟨.c0,.c1,.c1,.c2,.c0,.c0,.c1,.c2,.c1,.c0,.c0,.c2,.c2,.c2,.c1⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c0,.c1,.c2,.c2,.c1,.c0,.c1,.c0,.c2,.c1,.c2,.c2,.c0⟩) (.leaf ⟨.c0,.c1,.c0,.c2,.c1,.c2,.c2,.c1,.c2,.c1,.c0,.c0,.c2,.c0,.c1⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c1,.c2,.c1,.c2,.c1,.c2,.c0,.c2,.c0,.c0⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))) (.node (.node (.node (.leaf ⟨.c0,.c1,.c2,.c2,.c0,.c1,.c1,.c0,.c2,.c2,.c1,.c0,.c0,.c2,.c1⟩) (.leaf ⟨.c0,.c1,.c2,.c2,.c0,.c2,.c0,.c1,.c2,.c1,.c1,.c0,.c0,.c1,.c2⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c0,.c1,.c0,.c1,.c2,.c0,.c2,.c1,.c1,.c2,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c0,.c2,.c1,.c2,.c1,.c0,.c2,.c1,.c2,.c0,.c2,.c0,.c1⟩) (.leaf ⟨.c0,.c1,.c2,.c1,.c1,.c0,.c1,.c1,.c2,.c0,.c2,.c2,.c2,.c0,.c0⟩)) (.node (.leaf ⟨.c0,.c1,.c1,.c0,.c2,.c1,.c0,.c2,.c0,.c2,.c2,.c0,.c1,.c1,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))))) (.node (.node (.node (.node (.leaf ⟨.c0,.c0,.c1,.c2,.c2,.c1,.c2,.c0,.c0,.c2,.c2,.c1,.c1,.c0,.c1⟩) (.leaf ⟨.c0,.c0,.c0,.c1,.c2,.c2,.c1,.c1,.c2,.c1,.c2,.c0,.c2,.c1,.c0⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c2,.c1,.c0,.c1,.c1,.c2,.c0,.c2,.c2,.c0,.c1,.c0⟩) (.leaf ⟨.c0,.c1,.c1,.c2,.c0,.c1,.c2,.c1,.c1,.c0,.c0,.c2,.c2,.c0,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c0,.c0,.c2,.c2,.c2,.c2,.c1,.c0,.c1,.c2,.c1,.c0,.c1⟩) (.leaf ⟨.c0,.c1,.c0,.c0,.c2,.c2,.c1,.c1,.c0,.c2,.c0,.c1,.c2,.c1,.c2⟩)) (.node (.leaf ⟨.c0,.c0,.c1,.c0,.c2,.c1,.c2,.c2,.c1,.c2,.c1,.c0,.c1,.c0,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))) (.node (.node (.node (.leaf ⟨.c0,.c1,.c0,.c1,.c2,.c2,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c2,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c1,.c1,.c2,.c1,.c1,.c2,.c0,.c0,.c2,.c0,.c2⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c2,.c2,.c0,.c0,.c2,.c1,.c1,.c2,.c0,.c0,.c1,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c2,.c1,.c1,.c1,.c0,.c0,.c2,.c2,.c0,.c2⟩) (.leaf ⟨.c0,.c1,.c0,.c2,.c0,.c0,.c2,.c0,.c1,.c1,.c2,.c2,.c2,.c1,.c1⟩)) (.node (.leaf ⟨.c0,.c0,.c1,.c0,.c2,.c2,.c1,.c2,.c1,.c1,.c1,.c2,.c0,.c2,.c0⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))))) (.node (.node (.node (.node (.node (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c2,.c1,.c0,.c1,.c2,.c2,.c1,.c0,.c2,.c1⟩) (.leaf ⟨.c0,.c1,.c2,.c1,.c0,.c2,.c2,.c1,.c2,.c1,.c0,.c0,.c0,.c1,.c2⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c0,.c1,.c2,.c2,.c1,.c0,.c1,.c2,.c0,.c1,.c2⟩) (.leaf ⟨.c0,.c1,.c0,.c2,.c0,.c2,.c1,.c1,.c1,.c0,.c1,.c2,.c2,.c2,.c0⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c0,.c0,.c2,.c2,.c1,.c1,.c0,.c0,.c2,.c1,.c2,.c1,.c2⟩) (.leaf ⟨.c0,.c1,.c0,.c2,.c2,.c2,.c2,.c0,.c1,.c1,.c0,.c1,.c2,.c0,.c1⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c0,.c2,.c2,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))) (.node (.node (.node (.leaf ⟨.c0,.c0,.c1,.c1,.c2,.c2,.c0,.c1,.c0,.c2,.c0,.c1,.c2,.c2,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c1,.c2,.c1,.c1,.c0,.c1,.c0,.c2,.c0,.c2,.c2⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c2,.c2,.c1,.c1,.c1,.c1,.c0,.c2,.c0,.c0,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c2,.c1,.c1,.c2,.c0,.c0,.c0,.c2,.c1,.c2⟩) (.leaf ⟨.c0,.c1,.c1,.c2,.c0,.c2,.c1,.c0,.c1,.c0,.c2,.c0,.c2,.c2,.c1⟩)) (.node (.leaf ⟨.c0,.c0,.c1,.c2,.c1,.c1,.c0,.c2,.c2,.c2,.c1,.c0,.c1,.c2,.c0⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))))) (.node (.node (.node (.node (.leaf ⟨.c0,.c1,.c1,.c2,.c2,.c0,.c0,.c2,.c1,.c2,.c0,.c0,.c1,.c2,.c1⟩) (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c2,.c2,.c1,.c0,.c1,.c0,.c2,.c2,.c0,.c1⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c2,.c1,.c0,.c2,.c1,.c0,.c2,.c0,.c1,.c1,.c2⟩) (.leaf ⟨.c0,.c1,.c0,.c2,.c2,.c0,.c1,.c2,.c1,.c1,.c1,.c2,.c2,.c0,.c0⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c0,.c0,.c2,.c2,.c1,.c2,.c2,.c2,.c1,.c0,.c1,.c1,.c0⟩) (.leaf ⟨.c0,.c1,.c0,.c2,.c2,.c0,.c2,.c0,.c1,.c1,.c1,.c2,.c2,.c1,.c0⟩)) (.node (.leaf ⟨.c0,.c0,.c1,.c1,.c2,.c2,.c0,.c1,.c1,.c1,.c0,.c2,.c2,.c0,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))) (.node (.node (.node (.leaf ⟨.c0,.c1,.c0,.c2,.c0,.c2,.c2,.c0,.c1,.c1,.c1,.c0,.c2,.c1,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c2,.c2,.c2,.c1,.c1,.c1,.c1,.c0,.c2,.c0⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c1,.c1,.c0,.c2,.c1,.c0,.c2,.c0,.c2,.c1,.c0,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c0,.c1,.c1,.c1,.c2,.c0,.c2,.c0,.c2,.c1,.c2⟩) (.leaf ⟨.c0,.c1,.c0,.c1,.c2,.c0,.c1,.c2,.c0,.c1,.c0,.c2,.c2,.c1,.c2⟩)) (.node (.leaf ⟨.c0,.c0,.c0,.c1,.c2,.c1,.c1,.c1,.c2,.c2,.c0,.c2,.c2,.c1,.c0⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))))))) (.node (.node (.node (.node (.node (.node (.leaf ⟨.c0,.c0,.c1,.c0,.c2,.c2,.c1,.c2,.c2,.c2,.c1,.c0,.c0,.c1,.c1⟩) (.leaf ⟨.c0,.c0,.c0,.c1,.c2,.c1,.c2,.c0,.c0,.c2,.c1,.c2,.c1,.c1,.c2⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c0,.c1,.c1,.c2,.c1,.c0,.c0,.c2,.c1,.c2,.c2⟩) (.leaf ⟨.c0,.c1,.c0,.c1,.c2,.c2,.c1,.c1,.c1,.c0,.c2,.c2,.c2,.c0,.c0⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c0,.c0,.c2,.c2,.c2,.c1,.c0,.c1,.c2,.c0,.c1,.c1,.c2⟩) (.leaf ⟨.c0,.c1,.c0,.c2,.c0,.c1,.c1,.c2,.c1,.c0,.c0,.c2,.c2,.c2,.c1⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c1,.c2,.c1,.c2,.c2,.c2,.c0,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))) (.node (.node (.node (.leaf ⟨.c0,.c1,.c0,.c2,.c2,.c1,.c1,.c2,.c1,.c2,.c0,.c2,.c0,.c0,.c1⟩) (.leaf ⟨.c0,.c1,.c2,.c2,.c1,.c2,.c2,.c0,.c1,.c1,.c0,.c2,.c0,.c0,.c1⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c2,.c0,.c0,.c0,.c1,.c2,.c1,.c2,.c2,.c1,.c1,.c0⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c0,.c2,.c0,.c2,.c1,.c1,.c2,.c2,.c0,.c1,.c0,.c1,.c2⟩) (.leaf ⟨.c0,.c1,.c0,.c0,.c2,.c0,.c1,.c1,.c2,.c1,.c2,.c0,.c2,.c2,.c1⟩)) (.node (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c1,.c0,.c2,.c2,.c1,.c1,.c2,.c0,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))))) (.node (.node (.node (.node (.leaf ⟨.c0,.c0,.c1,.c0,.c2,.c1,.c2,.c1,.c0,.c2,.c2,.c2,.c1,.c0,.c1⟩) (.leaf ⟨.c0,.c1,.c1,.c2,.c1,.c1,.c0,.c2,.c2,.c2,.c0,.c0,.c2,.c0,.c1⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c0,.c1,.c1,.c2,.c1,.c0,.c1,.c2,.c2,.c0,.c2⟩) (.leaf ⟨.c0,.c1,.c0,.c2,.c2,.c0,.c1,.c2,.c1,.c2,.c1,.c1,.c2,.c0,.c0⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c0,.c2,.c2,.c2,.c1,.c1,.c1,.c0,.c1,.c2,.c2,.c0,.c0⟩) (.leaf ⟨.c0,.c1,.c0,.c2,.c1,.c1,.c1,.c1,.c2,.c0,.c2,.c0,.c2,.c2,.c0⟩)) (.node (.leaf ⟨.c0,.c0,.c1,.c1,.c2,.c1,.c0,.c0,.c2,.c2,.c1,.c2,.c2,.c0,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))) (.node (.node (.node (.leaf ⟨.c0,.c1,.c1,.c0,.c2,.c2,.c2,.c1,.c0,.c0,.c2,.c1,.c1,.c0,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c1,.c2,.c1,.c0,.c2,.c0,.c2,.c0,.c1,.c2,.c1,.c2⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c0,.c1,.c2,.c1,.c0,.c2,.c2,.c1,.c2,.c0⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c2,.c1,.c1,.c2,.c1,.c0,.c0,.c2,.c1,.c0,.c2⟩) (.leaf ⟨.c0,.c1,.c0,.c0,.c2,.c2,.c1,.c1,.c2,.c0,.c1,.c0,.c2,.c2,.c1⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c2,.c2,.c1,.c0,.c2,.c0,.c2,.c1,.c0,.c0,.c1,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))))) (.node (.node (.node (.node (.node (.leaf ⟨.c0,.c0,.c1,.c2,.c2,.c1,.c0,.c2,.c1,.c2,.c0,.c0,.c2,.c1,.c1⟩) (.leaf ⟨.c0,.c1,.c0,.c2,.c0,.c2,.c2,.c1,.c1,.c1,.c0,.c1,.c2,.c2,.c0⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c2,.c2,.c1,.c0,.c0,.c2,.c2,.c0,.c1,.c1⟩) (.leaf ⟨.c0,.c1,.c0,.c1,.c2,.c0,.c2,.c1,.c0,.c2,.c0,.c1,.c2,.c1,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c0,.c2,.c0,.c2,.c1,.c0,.c1,.c1,.c2,.c1,.c2⟩) (.leaf ⟨.c0,.c1,.c0,.c0,.c2,.c1,.c2,.c1,.c2,.c1,.c0,.c2,.c2,.c1,.c0⟩)) (.node (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c2,.c1,.c1,.c2,.c2,.c2,.c0,.c1,.c0⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))) (.node (.node (.node (.leaf ⟨.c0,.c1,.c0,.c1,.c2,.c2,.c1,.c0,.c1,.c0,.c2,.c1,.c2,.c0,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c0,.c2,.c1,.c1,.c2,.c2,.c2,.c2,.c1,.c1,.c0,.c0⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c1,.c2,.c2,.c0,.c1,.c0,.c2,.c1,.c0,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c2,.c1,.c0,.c0,.c2,.c2,.c1,.c0,.c2,.c2,.c0,.c1,.c1⟩) (.leaf ⟨.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c1,.c0,.c2,.c0,.c2,.c2,.c1⟩)) (.node (.leaf ⟨.c0,.c0,.c1,.c2,.c1,.c2,.c1,.c0,.c0,.c1,.c2,.c2,.c2,.c0,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))))) (.node (.node (.node (.node (.leaf ⟨.c0,.c0,.c1,.c1,.c2,.c2,.c1,.c0,.c0,.c1,.c2,.c1,.c2,.c0,.c2⟩) (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c2,.c2,.c1,.c1,.c1,.c0,.c0,.c0,.c2,.c2⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c0,.c2,.c2,.c1,.c2,.c1,.c2,.c0,.c1,.c0⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c0,.c1,.c2,.c2,.c1,.c1,.c0,.c0,.c0,.c2,.c2,.c1,.c2⟩) (.leaf ⟨.c0,.c1,.c2,.c0,.c0,.c2,.c1,.c2,.c2,.c1,.c1,.c0,.c2,.c0,.c1⟩)) (.node (.leaf ⟨.c0,.c0,.c1,.c2,.c2,.c1,.c1,.c0,.c2,.c2,.c1,.c2,.c0,.c1,.c0⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))) (.node (.node (.node (.leaf ⟨.c0,.c1,.c0,.c2,.c1,.c2,.c1,.c0,.c1,.c0,.c2,.c2,.c1,.c2,.c0⟩) (.leaf ⟨.c0,.c1,.c2,.c2,.c2,.c2,.c2,.c0,.c1,.c1,.c0,.c1,.c1,.c0,.c0⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c1,.c0,.c2,.c1,.c2,.c1,.c0,.c0,.c2,.c1,.c2,.c0⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c2,.c2,.c0,.c1,.c2,.c0,.c1,.c1,.c1,.c0,.c2⟩) (.leaf ⟨.c0,.c1,.c0,.c2,.c0,.c2,.c1,.c2,.c1,.c0,.c0,.c1,.c2,.c2,.c1⟩)) (.node (.leaf ⟨.c0,.c0,.c1,.c2,.c2,.c1,.c0,.c2,.c1,.c2,.c2,.c0,.c0,.c1,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c0,.c1,.c2,.c1,.c2,.c2,.c2,.c0,.c1,.c0,.c1⟩) (.leaf ⟨.c0,.c1,.c2,.c2,.c1,.c2,.c1,.c1,.c0,.c1,.c2,.c0,.c0,.c2,.c0⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c0,.c1,.c0,.c2,.c2,.c1,.c0,.c2,.c2,.c1,.c1⟩) (.leaf ⟨.c0,.c1,.c0,.c1,.c2,.c1,.c1,.c2,.c1,.c0,.c0,.c2,.c2,.c0,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c0,.c2,.c0,.c2,.c2,.c1,.c2,.c0,.c0,.c1,.c1,.c1,.c2⟩) (.leaf ⟨.c0,.c1,.c1,.c2,.c1,.c1,.c2,.c2,.c0,.c2,.c0,.c2,.c0,.c0,.c1⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c1,.c2,.c2,.c0,.c0,.c1,.c0,.c2,.c2,.c1,.c0,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))) (.node (.node (.node (.leaf ⟨.c0,.c1,.c1,.c2,.c2,.c2,.c0,.c1,.c2,.c2,.c1,.c0,.c0,.c0,.c1⟩) (.leaf ⟨.c0,.c1,.c0,.c2,.c1,.c2,.c2,.c1,.c1,.c1,.c0,.c0,.c0,.c2,.c2⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c0,.c2,.c2,.c1,.c1,.c2,.c0,.c0,.c2,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c0,.c2,.c2,.c2,.c1,.c0,.c0,.c0,.c1,.c2,.c2,.c1,.c1⟩) (.leaf ⟨.c0,.c1,.c2,.c0,.c2,.c2,.c1,.c1,.c2,.c0,.c0,.c1,.c2,.c1,.c0⟩)) (.node (.leaf ⟨.c0,.c0,.c1,.c2,.c1,.c2,.c1,.c1,.c0,.c1,.c2,.c2,.c2,.c0,.c0⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))))) (.node (.node (.node (.node (.leaf ⟨.c0,.c0,.c1,.c1,.c2,.c1,.c0,.c2,.c2,.c2,.c1,.c2,.c0,.c0,.c1⟩) (.leaf ⟨.c0,.c1,.c2,.c1,.c1,.c1,.c2,.c2,.c0,.c2,.c0,.c2,.c0,.c1,.c0⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c2,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c0,.c1⟩) (.leaf ⟨.c0,.c1,.c0,.c2,.c0,.c0,.c2,.c0,.c1,.c1,.c2,.c1,.c2,.c2,.c1⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c0,.c2,.c2,.c2,.c1,.c0,.c0,.c0,.c2,.c1,.c2,.c1,.c1⟩) (.leaf ⟨.c0,.c1,.c0,.c0,.c2,.c2,.c1,.c1,.c1,.c0,.c1,.c2,.c2,.c0,.c2⟩)) (.node (.leaf ⟨.c0,.c0,.c1,.c2,.c2,.c1,.c0,.c2,.c0,.c2,.c1,.c1,.c1,.c2,.c0⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))) (.node (.node (.node (.leaf ⟨.c0,.c1,.c0,.c2,.c1,.c2,.c1,.c0,.c2,.c0,.c1,.c0,.c1,.c2,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c1,.c0,.c2,.c2,.c2,.c2,.c0,.c1,.c1⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c0,.c0,.c1,.c1,.c2,.c1,.c2,.c1,.c0,.c2,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c0,.c1,.c2,.c1,.c2,.c1,.c2,.c0,.c0,.c1,.c2⟩) (.leaf ⟨.c0,.c1,.c0,.c2,.c0,.c2,.c2,.c0,.c1,.c0,.c1,.c2,.c2,.c1,.c1⟩)) (.node (.leaf ⟨.c0,.c0,.c0,.c1,.c2,.c1,.c2,.c1,.c2,.c2,.c2,.c1,.c0,.c1,.c0⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))))) (.node (.node (.node (.node (.node (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c2,.c2,.c0,.c1,.c1,.c1,.c1,.c2,.c0,.c2⟩) (.leaf ⟨.c0,.c1,.c0,.c0,.c2,.c2,.c1,.c1,.c2,.c1,.c2,.c0,.c2,.c0,.c1⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c2,.c0,.c1,.c2,.c2,.c0,.c0,.c2,.c1,.c1⟩) (.leaf ⟨.c0,.c1,.c1,.c2,.c2,.c2,.c0,.c2,.c1,.c0,.c0,.c0,.c2,.c1,.c1⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c0,.c2,.c0,.c2,.c1,.c0,.c1,.c2,.c0,.c1,.c2,.c2,.c1⟩) (.leaf ⟨.c0,.c1,.c0,.c2,.c2,.c2,.c1,.c1,.c1,.c1,.c0,.c2,.c2,.c0,.c0⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c1,.c0,.c0,.c1,.c0,.c2,.c0,.c2,.c2,.c1,.c2,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))) (.node (.node (.node (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c2,.c2,.c2,.c2,.c0,.c1,.c0,.c1,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c1,.c2,.c1,.c2,.c2,.c1,.c2,.c1,.c0,.c0,.c2,.c0⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c2,.c1,.c0,.c2,.c0,.c1,.c2,.c0,.c1,.c1,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c2,.c1,.c0,.c1,.c2,.c0,.c2,.c0,.c1,.c1,.c2⟩) (.leaf ⟨.c0,.c1,.c2,.c1,.c1,.c2,.c1,.c0,.c2,.c0,.c0,.c0,.c2,.c1,.c2⟩)) (.node (.leaf ⟨.c0,.c1,.c1,.c2,.c1,.c1,.c0,.c2,.c0,.c2,.c2,.c0,.c0,.c2,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))))) (.node (.node (.node (.node (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c1,.c2,.c2,.c2,.c0,.c1,.c2,.c0,.c1⟩) (.leaf ⟨.c0,.c1,.c1,.c2,.c1,.c1,.c0,.c2,.c2,.c2,.c0,.c2,.c0,.c0,.c1⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c0,.c1,.c0,.c1,.c2,.c0,.c2,.c2,.c2,.c1,.c1⟩) (.leaf ⟨.c0,.c1,.c2,.c0,.c2,.c1,.c0,.c1,.c2,.c0,.c2,.c1,.c2,.c1,.c0⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c0,.c2,.c0,.c2,.c1,.c1,.c1,.c2,.c0,.c1,.c2,.c2,.c0⟩) (.leaf ⟨.c0,.c1,.c2,.c1,.c0,.c2,.c1,.c1,.c2,.c2,.c0,.c1,.c2,.c0,.c0⟩)) (.node (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c2,.c2,.c2,.c1,.c1,.c2,.c1,.c0⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))) (.node (.node (.node (.leaf ⟨.c0,.c1,.c0,.c2,.c0,.c2,.c1,.c2,.c2,.c0,.c0,.c1,.c2,.c1,.c1⟩) (.leaf ⟨.c0,.c1,.c2,.c2,.c2,.c2,.c1,.c0,.c1,.c1,.c0,.c2,.c1,.c0,.c0⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c1,.c2,.c2,.c1,.c0,.c1,.c2,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c1,.c0,.c1,.c2,.c2,.c0,.c0,.c2,.c1,.c2⟩) (.leaf ⟨.c0,.c1,.c2,.c0,.c0,.c2,.c1,.c1,.c2,.c0,.c1,.c0,.c2,.c2,.c1⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c1,.c0,.c2,.c2,.c2,.c1,.c1,.c0,.c1,.c0,.c2,.c0⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))))))) (.node (.node (.node (.node (.node (.node (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c2,.c0,.c2,.c1,.c2,.c1,.c1,.c0,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c1,.c2,.c2,.c0,.c0,.c1,.c1,.c2,.c0,.c2,.c2,.c1⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c1,.c2,.c2,.c1,.c0,.c2,.c0,.c2,.c0,.c1,.c1,.c0⟩) (.leaf ⟨.c0,.c1,.c1,.c0,.c2,.c2,.c1,.c2,.c2,.c0,.c1,.c1,.c2,.c0,.c0⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c0,.c2,.c0,.c2,.c2,.c1,.c2,.c0,.c0,.c1,.c2,.c1,.c1⟩) (.leaf ⟨.c0,.c1,.c0,.c1,.c2,.c2,.c2,.c0,.c1,.c1,.c0,.c1,.c2,.c0,.c2⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c2,.c1,.c0,.c2,.c1,.c0,.c1,.c2,.c1,.c0,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))) (.node (.node (.node (.leaf ⟨.c0,.c0,.c0,.c1,.c2,.c1,.c1,.c2,.c0,.c2,.c2,.c1,.c0,.c2,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c0,.c2,.c2,.c2,.c1,.c1,.c1,.c1,.c0,.c0,.c2,.c2⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c0,.c2,.c1,.c2,.c0,.c1,.c2,.c2,.c1,.c0⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c0,.c0,.c2,.c2,.c1,.c1,.c2,.c2,.c0,.c1,.c2,.c0,.c1⟩) (.leaf ⟨.c0,.c1,.c0,.c0,.c2,.c0,.c1,.c1,.c2,.c2,.c1,.c0,.c2,.c1,.c2⟩)) (.node (.leaf ⟨.c0,.c0,.c1,.c2,.c2,.c1,.c1,.c2,.c1,.c2,.c0,.c2,.c1,.c0,.c0⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))))) (.node (.node (.node (.node (.leaf ⟨.c0,.c1,.c0,.c1,.c2,.c0,.c1,.c0,.c2,.c2,.c2,.c2,.c1,.c0,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c2,.c1,.c2,.c0,.c2,.c2,.c1,.c0,.c1,.c0,.c1⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c2,.c2,.c1,.c2,.c2,.c0,.c0,.c1,.c1,.c1,.c0⟩) (.leaf ⟨.c0,.c1,.c0,.c2,.c1,.c0,.c1,.c2,.c2,.c2,.c0,.c0,.c2,.c1,.c1⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c0,.c1,.c2,.c2,.c1,.c0,.c0,.c2,.c2,.c0,.c1,.c1,.c2⟩) (.leaf ⟨.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c1,.c2,.c0,.c2,.c0,.c2,.c1,.c2⟩)) (.node (.leaf ⟨.c0,.c0,.c1,.c0,.c2,.c1,.c1,.c2,.c1,.c2,.c2,.c2,.c1,.c0,.c0⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))) (.node (.node (.node (.leaf ⟨.c0,.c1,.c0,.c2,.c1,.c2,.c1,.c1,.c0,.c2,.c0,.c0,.c2,.c1,.c2⟩) (.leaf ⟨.c0,.c0,.c0,.c1,.c2,.c2,.c1,.c0,.c0,.c1,.c2,.c2,.c2,.c1,.c1⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c2,.c1,.c2,.c0,.c0,.c1,.c1,.c0,.c2,.c1,.c0,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c0,.c1,.c1,.c2,.c2,.c0,.c2,.c0,.c2,.c1,.c1⟩) (.leaf ⟨.c0,.c1,.c1,.c2,.c0,.c2,.c1,.c1,.c2,.c0,.c2,.c1,.c2,.c0,.c0⟩)) (.node (.leaf ⟨.c0,.c0,.c1,.c0,.c2,.c1,.c1,.c2,.c0,.c2,.c1,.c2,.c0,.c1,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))))) (.node (.node (.node (.node (.node (.leaf ⟨.c0,.c1,.c0,.c0,.c2,.c2,.c2,.c1,.c1,.c1,.c0,.c0,.c1,.c2,.c2⟩) (.leaf ⟨.c0,.c0,.c0,.c1,.c2,.c1,.c1,.c2,.c0,.c2,.c0,.c1,.c1,.c2,.c2⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c2,.c1,.c2,.c1⟩) (.leaf ⟨.c0,.c1,.c0,.c1,.c2,.c0,.c1,.c1,.c2,.c2,.c0,.c0,.c2,.c1,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c0,.c2,.c2,.c2,.c2,.c1,.c2,.c1,.c1,.c0,.c0,.c0,.c1⟩) (.leaf ⟨.c0,.c1,.c0,.c0,.c2,.c1,.c2,.c1,.c0,.c1,.c0,.c2,.c2,.c2,.c1⟩)) (.node (.leaf ⟨.c0,.c0,.c1,.c2,.c2,.c1,.c2,.c2,.c0,.c2,.c0,.c1,.c0,.c1,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))) (.node (.node (.node (.leaf ⟨.c0,.c1,.c0,.c1,.c2,.c2,.c1,.c0,.c2,.c2,.c0,.c0,.c1,.c1,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c1,.c1,.c0,.c0,.c2,.c2,.c2,.c1,.c1,.c0,.c2⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c2,.c2,.c1,.c2,.c1,.c1,.c0,.c2,.c0,.c0⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c2,.c1,.c2,.c2,.c1,.c0,.c0,.c0,.c2,.c2,.c0,.c1,.c1⟩) (.leaf ⟨.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c1,.c0,.c2,.c2,.c2,.c0,.c1⟩)) (.node (.leaf ⟨.c0,.c1,.c1,.c2,.c1,.c1,.c0,.c1,.c2,.c2,.c2,.c0,.c0,.c0,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))))) (.node (.node (.node (.node (.leaf ⟨.c0,.c0,.c0,.c1,.c2,.c2,.c1,.c0,.c0,.c1,.c2,.c1,.c1,.c2,.c2⟩) (.leaf ⟨.c0,.c1,.c1,.c1,.c2,.c1,.c0,.c2,.c0,.c2,.c0,.c1,.c0,.c2,.c2⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c1,.c0,.c2,.c1,.c1,.c1,.c0,.c0,.c2,.c2,.c0,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c0,.c1,.c2,.c2,.c1,.c0,.c0,.c2,.c0,.c2,.c2,.c1,.c1⟩) (.leaf ⟨.c0,.c1,.c0,.c2,.c0,.c0,.c1,.c1,.c2,.c1,.c0,.c2,.c2,.c1,.c2⟩)) (.node (.leaf ⟨.c0,.c0,.c1,.c0,.c2,.c1,.c2,.c2,.c0,.c2,.c1,.c1,.c1,.c0,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))) (.node (.node (.node (.leaf ⟨.c0,.c1,.c0,.c2,.c2,.c2,.c1,.c1,.c1,.c0,.c1,.c2,.c0,.c2,.c0⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c1,.c1,.c2,.c2,.c0,.c2,.c0,.c1,.c1,.c0,.c2⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c0,.c1,.c2,.c2,.c1,.c2,.c0,.c2,.c1,.c0,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c1,.c0,.c1,.c2,.c1,.c2,.c0,.c2,.c2,.c0⟩) (.leaf ⟨.c0,.c1,.c1,.c0,.c2,.c2,.c0,.c1,.c1,.c2,.c0,.c2,.c2,.c1,.c0⟩)) (.node (.leaf ⟨.c0,.c0,.c1,.c1,.c2,.c2,.c1,.c2,.c0,.c1,.c0,.c2,.c0,.c2,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf ⟨.c0,.c1,.c0,.c2,.c0,.c1,.c1,.c1,.c2,.c2,.c2,.c0,.c0,.c2,.c1⟩) (.leaf ⟨.c0,.c0,.c0,.c1,.c2,.c2,.c1,.c0,.c1,.c1,.c1,.c2,.c2,.c2,.c0⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c1,.c0,.c2,.c1,.c1,.c1,.c2,.c0,.c2,.c2,.c0,.c0⟩) (.leaf ⟨.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c1,.c2,.c2,.c0,.c0,.c2,.c2,.c1⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c0,.c2,.c1,.c2,.c1,.c0,.c0,.c2,.c2,.c0,.c1,.c1,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c0,.c2,.c1,.c2,.c2,.c2,.c2,.c1,.c0,.c1,.c0,.c1⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c1,.c0,.c1,.c1,.c0,.c2,.c0,.c2,.c0,.c2,.c1,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))) (.node (.node (.node (.leaf ⟨.c0,.c0,.c1,.c2,.c1,.c2,.c0,.c1,.c0,.c2,.c0,.c1,.c2,.c2,.c1⟩) (.leaf ⟨.c0,.c0,.c0,.c1,.c2,.c1,.c1,.c0,.c2,.c2,.c1,.c1,.c2,.c2,.c0⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c1,.c0,.c0,.c1,.c2,.c1,.c0,.c2,.c2,.c1,.c2,.c0⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c1,.c0,.c2,.c2,.c1,.c2,.c1,.c2,.c0,.c0,.c0,.c2,.c1⟩) (.leaf ⟨.c0,.c1,.c0,.c2,.c0,.c1,.c2,.c1,.c2,.c2,.c0,.c0,.c2,.c1,.c1⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c2,.c1,.c1,.c2,.c0,.c0,.c2,.c0,.c2,.c0,.c1,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))))) (.node (.node (.node (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c0,.c1,.c1,.c2,.c2,.c2,.c0,.c1,.c2,.c0,.c1⟩) (.leaf ⟨.c0,.c0,.c0,.c1,.c2,.c1,.c1,.c0,.c2,.c2,.c2,.c0,.c1,.c1,.c2⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c1,.c0,.c2,.c1,.c0,.c1,.c0,.c0,.c2,.c1,.c2,.c2⟩) (.leaf ⟨.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c1,.c2,.c2,.c0,.c1,.c2,.c0,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c0,.c1,.c2,.c2,.c1,.c0,.c0,.c0,.c2,.c1,.c1,.c2,.c2⟩) (.leaf ⟨.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c1,.c0,.c1,.c2,.c2,.c2,.c0⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c2,.c2,.c2,.c0,.c1,.c1,.c1,.c0,.c2,.c0,.c1,.c0⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))) (.node (.node (.node (.leaf ⟨.c0,.c1,.c0,.c1,.c2,.c2,.c1,.c0,.c2,.c1,.c0,.c0,.c2,.c1,.c2⟩) (.leaf ⟨.c0,.c1,.c2,.c1,.c1,.c2,.c1,.c0,.c0,.c1,.c0,.c2,.c0,.c2,.c2⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c1,.c2,.c2,.c0,.c1,.c2,.c0,.c0,.c1,.c1,.c0,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c1,.c2,.c2,.c2,.c0,.c2,.c0,.c1,.c1,.c0⟩) (.leaf ⟨.c0,.c1,.c0,.c2,.c1,.c0,.c2,.c1,.c1,.c2,.c0,.c0,.c2,.c1,.c2⟩)) (.node (.leaf ⟨.c0,.c0,.c0,.c1,.c2,.c2,.c2,.c2,.c1,.c1,.c1,.c2,.c0,.c0,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))))) (.node (.node (.node (.node (.node (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c2,.c2,.c1,.c1,.c1,.c0,.c1,.c2,.c0,.c2⟩) (.leaf ⟨.c0,.c1,.c1,.c2,.c1,.c1,.c2,.c1,.c0,.c2,.c2,.c0,.c0,.c0,.c2⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c0,.c0,.c1,.c1,.c2,.c1,.c2,.c2,.c0,.c2,.c1⟩) (.leaf ⟨.c0,.c1,.c0,.c2,.c2,.c1,.c2,.c0,.c1,.c0,.c1,.c2,.c2,.c1,.c0⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c0,.c0,.c2,.c2,.c2,.c1,.c2,.c0,.c1,.c0,.c2,.c1,.c1⟩) (.leaf ⟨.c0,.c1,.c1,.c1,.c2,.c0,.c2,.c1,.c1,.c2,.c0,.c2,.c2,.c0,.c0⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c2,.c0,.c1,.c2,.c2,.c0,.c0,.c1,.c1,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))) (.node (.node (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c2,.c2,.c1,.c2,.c0,.c2,.c1,.c0,.c1,.c0,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c0,.c2,.c1,.c0,.c1,.c2,.c2,.c2,.c0,.c1,.c2,.c1⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c0,.c1,.c1,.c2,.c0,.c1,.c2,.c2,.c2,.c0⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c2,.c1,.c2,.c0,.c2,.c1,.c0,.c1,.c0,.c2⟩) (.leaf ⟨.c0,.c1,.c2,.c1,.c2,.c0,.c2,.c1,.c1,.c0,.c0,.c2,.c2,.c1,.c0⟩)) (.node (.leaf ⟨.c0,.c0,.c0,.c1,.c2,.c1,.c1,.c2,.c2,.c2,.c1,.c1,.c2,.c0,.c0⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))))) (.node (.node (.node (.node (.leaf ⟨.c0,.c0,.c1,.c1,.c2,.c1,.c2,.c1,.c0,.c2,.c0,.c2,.c2,.c0,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c1,.c2,.c1,.c0,.c2,.c0,.c2,.c2,.c1,.c0,.c1,.c2⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c0,.c1,.c0,.c2,.c1,.c2,.c0,.c2,.c2,.c1,.c1⟩) (.leaf ⟨.c0,.c1,.c2,.c1,.c1,.c2,.c1,.c1,.c0,.c2,.c0,.c0,.c2,.c0,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c0,.c2,.c0,.c2,.c1,.c1,.c2,.c1,.c0,.c0,.c2,.c2,.c1⟩) (.leaf ⟨.c0,.c1,.c1,.c2,.c1,.c0,.c2,.c1,.c2,.c0,.c0,.c2,.c2,.c0,.c1⟩)) (.node (.leaf ⟨.c0,.c0,.c1,.c2,.c1,.c1,.c2,.c0,.c0,.c2,.c1,.c1,.c2,.c0,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))) (.node (.node (.node (.leaf ⟨.c0,.c1,.c0,.c2,.c2,.c2,.c1,.c1,.c1,.c2,.c0,.c1,.c0,.c2,.c0⟩) (.leaf ⟨.c0,.c1,.c2,.c1,.c1,.c1,.c0,.c0,.c2,.c2,.c0,.c2,.c2,.c1,.c0⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c1,.c0,.c1,.c2,.c1,.c0,.c2,.c2,.c2,.c0⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c0,.c1,.c2,.c2,.c2,.c2,.c1,.c0,.c1,.c0,.c1⟩) (.leaf ⟨.c0,.c1,.c1,.c0,.c2,.c1,.c2,.c1,.c2,.c0,.c0,.c2,.c2,.c0,.c1⟩)) (.node (.leaf ⟨.c0,.c1,.c1,.c1,.c2,.c1,.c2,.c2,.c0,.c2,.c0,.c1,.c0,.c2,.c0⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))))))) (.node (.node (.node (.node (.node (.node (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c2,.c2,.c1,.c1,.c1,.c2,.c1,.c0,.c0,.c2⟩) (.leaf ⟨.c0,.c1,.c0,.c0,.c2,.c2,.c1,.c1,.c1,.c1,.c0,.c2,.c2,.c0,.c2⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c2,.c1,.c2,.c1,.c1,.c0,.c0,.c2,.c2,.c0,.c1,.c0⟩) (.leaf ⟨.c0,.c1,.c1,.c1,.c2,.c0,.c1,.c2,.c2,.c0,.c2,.c0,.c2,.c1,.c0⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c0,.c2,.c2,.c2,.c1,.c0,.c1,.c2,.c1,.c0,.c2,.c0,.c1⟩) (.leaf ⟨.c0,.c1,.c0,.c2,.c0,.c1,.c2,.c0,.c1,.c2,.c1,.c0,.c2,.c1,.c2⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c2,.c2,.c1,.c1,.c0,.c0,.c2,.c1,.c0,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))) (.node (.node (.node (.leaf ⟨.c0,.c0,.c0,.c1,.c2,.c1,.c1,.c2,.c1,.c2,.c2,.c0,.c0,.c2,.c1⟩) (.leaf ⟨.c0,.c1,.c1,.c0,.c2,.c1,.c0,.c2,.c0,.c2,.c1,.c0,.c2,.c1,.c2⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c2,.c0,.c1,.c2,.c0,.c1,.c2,.c1,.c1,.c0,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c2,.c1,.c1,.c1,.c0,.c2,.c0,.c2,.c2,.c0⟩) (.leaf ⟨.c0,.c1,.c2,.c1,.c0,.c2,.c2,.c1,.c2,.c0,.c0,.c0,.c2,.c1,.c1⟩)) (.node (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c2,.c2,.c2,.c2,.c1,.c1,.c1,.c0,.c0⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))))) (.node (.node (.node (.node (.leaf ⟨.c0,.c0,.c1,.c0,.c2,.c2,.c1,.c1,.c1,.c1,.c2,.c0,.c2,.c0,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c1,.c2,.c1,.c2,.c1,.c2,.c0,.c0,.c2⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c0,.c0,.c1,.c2,.c1,.c1,.c2,.c2,.c2,.c0,.c1⟩) (.leaf ⟨.c0,.c1,.c0,.c0,.c2,.c0,.c2,.c1,.c1,.c1,.c2,.c1,.c2,.c2,.c0⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c0,.c2,.c2,.c2,.c1,.c1,.c1,.c2,.c0,.c1,.c2,.c0,.c0⟩) (.leaf ⟨.c0,.c1,.c0,.c2,.c0,.c1,.c2,.c0,.c1,.c1,.c2,.c0,.c2,.c2,.c1⟩)) (.node (.leaf ⟨.c0,.c0,.c1,.c0,.c2,.c2,.c0,.c1,.c0,.c1,.c2,.c1,.c2,.c2,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))) (.node (.node (.node (.leaf ⟨.c0,.c1,.c0,.c2,.c0,.c2,.c1,.c0,.c1,.c1,.c2,.c0,.c2,.c2,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c2,.c0,.c2,.c1,.c1,.c1,.c1,.c0,.c2,.c2⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c0,.c1,.c2,.c1,.c2,.c2,.c0,.c1,.c0,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c2,.c1,.c1,.c2,.c2,.c0,.c2,.c0,.c1,.c1,.c0⟩) (.leaf ⟨.c0,.c1,.c1,.c2,.c0,.c2,.c1,.c2,.c2,.c0,.c0,.c0,.c2,.c1,.c1⟩)) (.node (.leaf ⟨.c0,.c0,.c0,.c1,.c2,.c2,.c2,.c1,.c1,.c1,.c1,.c2,.c0,.c0,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))))) (.node (.node (.node (.node (.node (.leaf ⟨.c0,.c0,.c1,.c1,.c2,.c2,.c2,.c2,.c1,.c1,.c0,.c1,.c0,.c0,.c2⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c2,.c2,.c0,.c1,.c0,.c1,.c1,.c2,.c0,.c2,.c1⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c0,.c2,.c1,.c1,.c2,.c2,.c2,.c1,.c0,.c0⟩) (.leaf ⟨.c0,.c1,.c0,.c1,.c2,.c0,.c1,.c0,.c2,.c1,.c2,.c2,.c2,.c1,.c0⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c0,.c2,.c2,.c2,.c2,.c2,.c1,.c1,.c1,.c0,.c0,.c1,.c0⟩) (.leaf ⟨.c0,.c1,.c0,.c0,.c2,.c2,.c1,.c1,.c0,.c1,.c2,.c0,.c2,.c1,.c2⟩)) (.node (.leaf ⟨.c0,.c1,.c0,.c2,.c0,.c2,.c2,.c2,.c1,.c1,.c1,.c0,.c0,.c2,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))) (.node (.node (.node (.leaf ⟨.c0,.c1,.c0,.c2,.c1,.c2,.c1,.c2,.c0,.c1,.c1,.c0,.c0,.c2,.c2⟩) (.leaf ⟨.c0,.c0,.c0,.c1,.c2,.c1,.c1,.c2,.c2,.c2,.c0,.c0,.c2,.c1,.c1⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c0,.c2,.c2,.c1,.c1,.c2,.c2,.c0,.c0,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c2,.c1,.c2,.c2,.c1,.c0,.c0,.c0,.c2,.c0,.c1,.c1,.c2⟩) (.leaf ⟨.c0,.c1,.c0,.c2,.c0,.c0,.c2,.c1,.c1,.c1,.c1,.c2,.c2,.c2,.c0⟩)) (.node (.leaf ⟨.c0,.c0,.c0,.c1,.c2,.c1,.c1,.c2,.c1,.c2,.c1,.c2,.c2,.c0,.c0⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))))) (.node (.node (.node (.node (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c2,.c2,.c1,.c1,.c1,.c2,.c0,.c0,.c2⟩) (.leaf ⟨.c0,.c1,.c0,.c2,.c1,.c2,.c2,.c1,.c0,.c1,.c1,.c0,.c0,.c2,.c2⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c1,.c0,.c1,.c2,.c0,.c2,.c2,.c2,.c1,.c0,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c0,.c0,.c2,.c2,.c1,.c1,.c0,.c0,.c1,.c2,.c2,.c1,.c2⟩) (.leaf ⟨.c0,.c1,.c2,.c0,.c0,.c2,.c0,.c1,.c2,.c1,.c0,.c1,.c2,.c2,.c1⟩)) (.node (.leaf ⟨.c0,.c0,.c0,.c1,.c2,.c1,.c2,.c0,.c2,.c2,.c2,.c1,.c1,.c0,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))) (.node (.node (.node (.leaf ⟨.c0,.c1,.c0,.c2,.c2,.c2,.c2,.c0,.c1,.c0,.c1,.c2,.c1,.c0,.c1⟩) (.leaf ⟨.c0,.c1,.c2,.c2,.c2,.c2,.c0,.c1,.c2,.c1,.c1,.c0,.c0,.c0,.c1⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c1,.c0,.c2,.c2,.c1,.c2,.c1,.c0,.c0,.c2,.c0,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩))) (.node (.node (.leaf ⟨.c0,.c1,.c2,.c0,.c2,.c2,.c0,.c1,.c0,.c1,.c0,.c2,.c1,.c1,.c2⟩) (.leaf ⟨.c0,.c1,.c0,.c1,.c2,.c0,.c1,.c0,.c2,.c1,.c2,.c0,.c2,.c2,.c1⟩)) (.node (.leaf ⟨.c0,.c1,.c2,.c1,.c0,.c2,.c2,.c0,.c1,.c1,.c2,.c0,.c0,.c2,.c1⟩) (.leaf ⟨.c0,.c0,.c1,.c2,.c0,.c1,.c0,.c0,.c2,.c1,.c1,.c2,.c2,.c1,.c2⟩)))))))))))

def aut0 : List P6 := [⟨0,1,2,3,4,5⟩, ⟨0,1,2,3,5,4⟩, ⟨0,1,3,2,4,5⟩, ⟨0,1,3,2,5,4⟩, ⟨0,1,4,5,2,3⟩, ⟨0,1,4,5,3,2⟩, ⟨0,1,5,4,2,3⟩, ⟨0,1,5,4,3,2⟩, ⟨1,0,2,3,4,5⟩, ⟨1,0,2,3,5,4⟩, ⟨1,0,3,2,4,5⟩, ⟨1,0,3,2,5,4⟩, ⟨1,0,4,5,2,3⟩, ⟨1,0,4,5,3,2⟩, ⟨1,0,5,4,2,3⟩, ⟨1,0,5,4,3,2⟩, ⟨2,3,0,1,4,5⟩, ⟨2,3,0,1,5,4⟩, ⟨2,3,1,0,4,5⟩, ⟨2,3,1,0,5,4⟩, ⟨2,3,4,5,0,1⟩, ⟨2,3,4,5,1,0⟩, ⟨2,3,5,4,0,1⟩, ⟨2,3,5,4,1,0⟩, ⟨3,2,0,1,4,5⟩, ⟨3,2,0,1,5,4⟩, ⟨3,2,1,0,4,5⟩, ⟨3,2,1,0,5,4⟩, ⟨3,2,4,5,0,1⟩, ⟨3,2,4,5,1,0⟩, ⟨3,2,5,4,0,1⟩, ⟨3,2,5,4,1,0⟩, ⟨4,5,0,1,2,3⟩, ⟨4,5,0,1,3,2⟩, ⟨4,5,1,0,2,3⟩, ⟨4,5,1,0,3,2⟩, ⟨4,5,2,3,0,1⟩, ⟨4,5,2,3,1,0⟩, ⟨4,5,3,2,0,1⟩, ⟨4,5,3,2,1,0⟩, ⟨5,4,0,1,2,3⟩, ⟨5,4,0,1,3,2⟩, ⟨5,4,1,0,2,3⟩, ⟨5,4,1,0,3,2⟩, ⟨5,4,2,3,0,1⟩, ⟨5,4,2,3,1,0⟩, ⟨5,4,3,2,0,1⟩, ⟨5,4,3,2,1,0⟩]
def aut1 : List P6 := [⟨0,1,2,3,4,5⟩, ⟨0,1,2,3,5,4⟩, ⟨0,1,2,4,3,5⟩, ⟨0,1,2,4,5,3⟩, ⟨0,1,2,5,3,4⟩, ⟨0,1,2,5,4,3⟩, ⟨0,2,1,3,4,5⟩, ⟨0,2,1,3,5,4⟩, ⟨0,2,1,4,3,5⟩, ⟨0,2,1,4,5,3⟩, ⟨0,2,1,5,3,4⟩, ⟨0,2,1,5,4,3⟩, ⟨1,0,2,3,4,5⟩, ⟨1,0,2,3,5,4⟩, ⟨1,0,2,4,3,5⟩, ⟨1,0,2,4,5,3⟩, ⟨1,0,2,5,3,4⟩, ⟨1,0,2,5,4,3⟩, ⟨1,2,0,3,4,5⟩, ⟨1,2,0,3,5,4⟩, ⟨1,2,0,4,3,5⟩, ⟨1,2,0,4,5,3⟩, ⟨1,2,0,5,3,4⟩, ⟨1,2,0,5,4,3⟩, ⟨2,0,1,3,4,5⟩, ⟨2,0,1,3,5,4⟩, ⟨2,0,1,4,3,5⟩, ⟨2,0,1,4,5,3⟩, ⟨2,0,1,5,3,4⟩, ⟨2,0,1,5,4,3⟩, ⟨2,1,0,3,4,5⟩, ⟨2,1,0,3,5,4⟩, ⟨2,1,0,4,3,5⟩, ⟨2,1,0,4,5,3⟩, ⟨2,1,0,5,3,4⟩, ⟨2,1,0,5,4,3⟩]
def aut2 : List P6 := [⟨0,1,2,3,4,5⟩, ⟨0,1,2,3,5,4⟩, ⟨0,1,3,2,4,5⟩, ⟨0,1,3,2,5,4⟩, ⟨0,2,1,3,4,5⟩, ⟨0,2,1,3,5,4⟩, ⟨0,2,3,1,4,5⟩, ⟨0,2,3,1,5,4⟩, ⟨0,3,1,2,4,5⟩, ⟨0,3,1,2,5,4⟩, ⟨0,3,2,1,4,5⟩, ⟨0,3,2,1,5,4⟩]
def aut3 : List P6 := [⟨0,1,2,3,4,5⟩, ⟨0,1,2,3,5,4⟩, ⟨3,2,1,0,4,5⟩, ⟨3,2,1,0,5,4⟩]
def aut4 : List P6 := [⟨0,1,2,3,4,5⟩, ⟨0,1,2,4,3,5⟩, ⟨0,2,1,3,4,5⟩, ⟨0,2,1,4,3,5⟩]

def autGroup : Fin 5 → List P6
  | ⟨0, _⟩ => aut0 | ⟨1, _⟩ => aut1 | ⟨2, _⟩ => aut2 | ⟨3, _⟩ => aut3 | ⟨4, _⟩ => aut4

def orbits0 : List OrbitData := [
  ⟨0,9,14,1,2,3,4,5,6,7,8,10,11,12,13,[0,1,2,3,4,5,6,7,8,9,10,11]⟩,
  ⟨0,9,14,1,2,5,3,4,6,7,8,10,11,12,13,[6,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27]⟩,
  ⟨0,9,14,1,2,7,3,4,5,6,8,10,11,12,13,[24,13,1,28,29,30,31,32,5,4,33,34,35,36]⟩,
  ⟨0,9,14,1,2,10,3,4,5,6,7,8,11,12,13,[12,21,2,37,38,39,10,7,40,41,42,43,44,45,46,47,48]⟩,
  ⟨0,9,14,1,3,6,2,4,5,7,8,10,11,12,13,[21,14,49,6,50,51,52,53,3,54,55,26,56,57]⟩,
  ⟨0,9,14,1,3,10,2,4,5,6,7,8,11,12,13,[54,19,58,14,8,59,60,61,62,63,64,65,66]⟩,
  ⟨0,9,14,1,3,11,2,4,5,6,7,8,10,12,13,[4,57,7,67,1,5,68,6,69,70,17,71,11]⟩,
  ⟨0,9,14,1,3,13,2,4,5,6,7,8,10,11,12,[59,38,72,56,73,74,75,76,64,77,50,78,79,80,81,82]⟩,
  ⟨0,9,14,1,7,13,2,3,4,5,6,8,10,11,12,[68,13,83,84,32,85,86,87,88,89,90,16]⟩
]
def orbits1 : List OrbitData := [
  ⟨0,1,5,2,3,4,6,7,8,9,10,11,12,13,14,[38,8,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105]⟩,
  ⟨0,1,5,2,3,6,4,7,8,9,10,11,12,13,14,[99,67,106,107,64,108,109,38,110,111,112,113,114,115]⟩,
  ⟨0,1,5,2,3,8,4,6,7,9,10,11,12,13,14,[113,103,116,117,118,119,120,121,104,64,122,123,124,125]⟩,
  ⟨0,1,5,2,3,12,4,6,7,8,9,10,11,13,14,[114,104,126,127,118,32,128,8,129,130,131,92,132,133,93,101]⟩,
  ⟨0,1,5,2,3,13,4,6,7,8,9,10,11,12,14,[117,133,134,115,101,135,136,137,138,139,106,140]⟩,
  ⟨0,1,5,2,6,9,3,4,7,8,10,11,12,13,14,[27,117,124,67,129,141,91,135,100,142,143,144,145,146,147,136,148]⟩,
  ⟨0,1,5,2,6,10,3,4,7,8,9,11,12,13,14,[113,94,149,150,151,152,153,154,117,155,156,157,158,159]⟩,
  ⟨0,1,5,2,6,12,3,4,7,8,9,10,11,13,14,[149,113,104,150,146,160,161,162,163,164]⟩,
  ⟨0,1,5,2,6,14,3,4,7,8,9,10,11,12,13,[149,148,160,161,114,165,135,155,166,107,167,168,169,170,130,171]⟩,
  ⟨0,1,5,2,7,12,3,4,6,8,9,10,11,13,14,[149,104,172,173,160,161,165,174,175,176]⟩,
  ⟨0,1,5,2,7,13,3,4,6,8,9,10,11,12,14,[27,128,177,106,104,178,172,179,130,180,181,182,183,184,185,186,98]⟩,
  ⟨0,1,5,2,12,13,3,4,6,7,8,9,10,11,14,[149,125,185,187,115,164,188,189,190,161,134,191]⟩,
  ⟨0,1,5,2,12,14,3,4,6,7,8,9,10,11,13,[141,111,104,192,147,193,194,195,196,197]⟩,
  ⟨0,1,5,12,13,14,2,3,4,6,7,8,9,10,11,[152,124,198,199,140,200,201,202,190,118,203,204,205,206]⟩
]
def orbits2 : List OrbitData := [
  ⟨0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,[100,69,207,208,38,209,210,16,211,212,213,214,215,216,217,98]⟩,
  ⟨0,1,2,3,4,7,5,6,8,9,10,11,12,13,14,[211,215,218,219,217,208,220,221,222,223]⟩,
  ⟨0,1,2,3,5,6,4,7,8,9,10,11,12,13,14,[42,3,224,207,52,208,225,226,227,228,229,230,231,232]⟩,
  ⟨0,1,2,3,5,7,4,6,8,9,10,11,12,13,14,[42,224,233,229,52,228,225,100,64,234,214,235,236,237,238]⟩,
  ⟨0,1,2,3,5,8,4,6,7,9,10,11,12,13,14,[157,227,239,121,240,241,229,242,243,244,245,246,247,248,249]⟩,
  ⟨0,1,2,3,5,12,4,6,7,8,9,10,11,13,14,[129,249,250,121,251,252,253,254,255,256,244,257,258,219,259]⟩,
  ⟨0,1,2,3,5,14,4,6,7,8,9,10,11,12,13,[234,245,228,260,227,225,87,243,261,262,263,264,265,266]⟩,
  ⟨0,1,2,3,7,8,4,5,6,9,10,11,12,13,14,[157,227,267,249,241,268,269,270,271,272,129,251,273,274,275,276]⟩,
  ⟨0,1,2,3,7,10,4,5,6,8,9,11,12,13,14,[273,3,277,278,65,218,279,280,281,282]⟩,
  ⟨0,1,2,3,7,11,4,5,6,8,9,10,12,13,14,[273,265,283,284,279,280,285,286,229,287,250,288,289,290]⟩,
  ⟨0,1,2,3,7,14,4,5,6,8,9,10,11,12,13,[259,233,266,216,69,291,292,293,294,295,296,297,8]⟩,
  ⟨0,1,2,3,8,11,4,5,6,7,9,10,12,13,14,[281,39,298,299,277,42,300,301,302,253,303,304]⟩,
  ⟨0,1,2,3,8,14,4,5,6,7,9,10,11,12,13,[273,277,3,305,279,280,281,301,65,129,306,307]⟩,
  ⟨0,1,2,5,6,7,3,4,8,9,10,11,12,13,14,[303,216,308,309,275,270,310,311,312,283,313,258]⟩,
  ⟨0,1,2,5,6,10,3,4,7,8,9,11,12,13,14,[279,211,314,315,272,217,316,304,317,236,318,307,208,319,320]⟩,
  ⟨0,1,2,5,6,14,3,4,7,8,9,10,11,12,13,[280,309,321,281,243,278,322,270,298,283,323,324,325,261]⟩,
  ⟨0,1,2,5,7,8,3,4,6,9,10,11,12,13,14,[273,220,326,291,38,327,328,221,289,240,329,330,331,28,279]⟩,
  ⟨0,1,2,5,7,11,3,4,6,8,9,10,12,13,14,[273,228,100,134,290,64,332,333,334,275,335,336,337,338,339]⟩,
  ⟨0,1,2,5,7,12,3,4,6,8,9,10,11,13,14,[273,335,340,220,284,341,342,254,290,343,344,38,305,345,277,289]⟩,
  ⟨0,1,2,5,7,13,3,4,6,8,9,10,11,12,14,[338,313,346,347,301,233,343,219,348,221,263,349,8]⟩,
  ⟨0,1,2,5,7,14,3,4,6,8,9,10,11,12,13,[310,291,350,303,351,352,353,354,263,345,355,356,357,358]⟩,
  ⟨0,1,2,5,12,13,3,4,6,7,8,9,10,11,14,[338,342,359,252,360,361,362,363,256,364,65,214,365,366,358]⟩,
  ⟨0,1,2,5,12,14,3,4,6,7,8,9,10,11,13,[273,313,264,367,299,240,368,369,370,371,372,373,374,375,376]⟩,
  ⟨0,1,2,7,8,10,3,4,5,6,9,11,12,13,14,[322,313,377,378,243,379,380,381,269,230,382,383,384,385]⟩,
  ⟨0,1,2,7,10,12,3,4,5,6,8,9,11,13,14,[355,238,386,234,242,387,388,278,275,271,244,306,272,366,240,269]⟩,
  ⟨0,1,2,7,10,13,3,4,5,6,8,9,11,12,14,[280,286,42,389,267,390,391,392,3,301,370,393,219,394,395,396,397]⟩,
  ⟨0,1,2,7,10,14,3,4,5,6,8,9,11,12,13,[322,334,364,398,353,399,400,401,251,396,402,403]⟩,
  ⟨0,1,2,7,11,14,3,4,5,6,8,9,10,12,13,[261,360,404,245,227,213,405,406,407,398,408,409]⟩
]
def orbits3 : List OrbitData := [
  ⟨0,5,9,1,2,6,3,4,7,8,10,11,12,13,14,[45,15,410,411,141,412,413,120,100,414,415,76,416,417,418]⟩,
  ⟨0,5,9,1,2,7,3,4,6,8,10,11,12,13,14,[30,4,35,419,1,5,29,33,420,421]⟩,
  ⟨0,5,9,1,2,10,3,4,6,7,8,11,12,13,14,[12,172,422,423,141,424,425,45,417,234,7,426,2,427,428]⟩,
  ⟨0,5,9,1,2,12,3,4,6,7,8,10,11,13,14,[30,4,429,430,20,29,431,432,433,25,434,435]⟩,
  ⟨0,5,9,1,2,14,3,4,6,7,8,10,11,12,13,[12,421,15,436,437,438,439,414,18,440,130,441,27,442,443,428,444,61]⟩,
  ⟨0,5,9,1,3,6,2,4,7,8,10,11,12,13,14,[80,1,445,446,55,8,438,447,448,31,369,449]⟩,
  ⟨0,5,9,1,3,7,2,4,6,8,10,11,12,13,14,[75,35,450,451,15,233,363,452,453,454]⟩,
  ⟨0,5,9,1,3,8,2,4,6,7,10,11,12,13,14,[447,35,18,455,144,270,346,456,457,282,458,459]⟩,
  ⟨0,5,9,1,3,11,2,4,6,7,8,10,12,13,14,[452,1,428,460,55,450,5,461,462,4,23,120,35,463,464]⟩,
  ⟨0,5,9,1,3,12,2,4,6,7,8,10,11,13,14,[464,9,311,465,429,384,466,467,39,468,469,470,471]⟩,
  ⟨0,5,9,1,3,13,2,4,6,7,8,10,11,12,14,[59,445,411,472,75,56,76,473,78,84,64,474,83,475]⟩,
  ⟨0,5,9,1,3,14,2,4,6,7,8,10,11,12,13,[59,411,476,80,76,377,156,56,100,464,2,83,477,478,51,452,36]⟩,
  ⟨0,5,9,1,6,7,2,3,4,8,10,11,12,13,14,[75,441,479,480,452,468,420,456,481,482]⟩,
  ⟨0,5,9,1,7,8,2,3,4,6,10,11,12,13,14,[452,428,460,483,462,450,453,484,485,486]⟩,
  ⟨0,5,9,1,7,10,2,3,4,6,8,11,12,13,14,[468,420,84,487,479,369,488,489,490,491]⟩,
  ⟨0,5,9,1,7,11,2,3,4,6,8,10,12,13,14,[466,45,492,493,413,494,495,496,497,498]⟩,
  ⟨0,5,9,1,7,12,2,3,4,6,8,10,11,13,14,[466,449,499,500,452,486,197,501,502,196,498,503,504]⟩,
  ⟨0,5,9,1,7,14,2,3,4,6,8,10,11,12,13,[75,441,50,505,437,506,507,36,508,456,103,4,29,159,509,510,185]⟩,
  ⟨0,5,9,1,10,12,2,3,4,6,7,8,11,13,14,[59,484,511,512,429,86,513,514,515,439,422,516,473]⟩,
  ⟨0,5,9,1,10,13,2,3,4,6,7,8,11,12,14,[473,420,517,518,490,499,519,520,521,80,522,483]⟩,
  ⟨0,5,9,1,10,14,2,3,4,6,7,8,11,12,13,[447,444,523,524,414,363,525,526,527,79,32,528,431]⟩,
  ⟨0,5,9,1,12,13,2,3,4,6,7,8,10,11,14,[59,504,419,511,32,529,530,484,514,515,65,531,7]⟩,
  ⟨0,5,9,1,12,14,2,3,4,6,7,8,10,11,13,[525,416,36,51,96,473,190,532,533,32,534,535,536,486,529,537]⟩,
  ⟨0,5,9,2,3,7,1,4,6,8,10,11,12,13,14,[75,479,538,489,452,481,468,482,539,346,540,541,542,502]⟩,
  ⟨0,5,9,2,3,8,1,4,6,7,10,11,12,13,14,[532,468,543,496,544,545,546,502,120,379,467,156,311,547,548,410]⟩,
  ⟨0,5,9,2,3,10,1,4,6,7,8,11,12,13,14,[59,482,549,550,75,481,458,551,552,553]⟩,
  ⟨0,5,9,2,3,11,1,4,6,7,8,10,12,13,14,[525,501,90,554,466,464,555,556,557,558]⟩,
  ⟨0,5,9,2,3,13,1,4,6,7,8,10,11,12,14,[59,540,559,526,196,558,560,561,562,563,62,101]⟩,
  ⟨0,5,9,2,3,14,1,4,6,7,8,10,11,12,13,[525,420,103,435,183,564,42,248,155,453,565,551,12,566,443]⟩,
  ⟨0,5,9,2,7,8,1,3,4,6,10,11,12,13,14,[540,479,567,568,490,517,542,569,570,442,571,572]⟩,
  ⟨0,5,9,2,7,10,1,3,4,6,8,11,12,13,14,[488,479,346,524,489,490,468,487,106,36,573,574]⟩,
  ⟨0,5,9,2,7,14,1,3,4,6,8,10,11,12,13,[75,542,497,77,575,340,576,448,416,469,577,578,52,579,419]⟩,
  ⟨0,5,9,3,4,7,1,2,6,8,10,11,12,13,14,[525,450,429,477,580,581,582,551,566,583,584,472,585,586,12,47]⟩,
  ⟨0,5,9,3,4,10,1,2,6,7,8,11,12,13,14,[539,441,538,452,432,587,588,589,540,106,557,590,591,592]⟩,
  ⟨0,5,9,3,4,12,1,2,6,7,8,10,11,13,14,[75,463,478,550,481,482,593,594,595,9,10,416]⟩,
  ⟨0,5,9,3,7,8,1,2,4,6,10,11,12,13,14,[586,576,596,597,583,598,599,600,601,410,117,602,585]⟩,
  ⟨0,5,9,3,7,11,1,2,4,6,8,10,12,13,14,[525,497,603,604,90,554,605,598,560,290,540,25,468,606,607]⟩,
  ⟨0,5,9,3,7,13,1,2,4,6,8,10,11,12,14,[59,445,38,608,473,523,609,590,451,587,610,62,611,455]⟩,
  ⟨0,5,9,3,8,10,1,2,4,6,7,11,12,13,14,[59,576,363,47,75,575,552,601,64,410,33,89,612,613,614]⟩,
  ⟨0,5,9,3,8,11,1,2,4,6,7,10,12,13,14,[525,497,600,55,516,120,466,615,37,427,579,366,264,190,616,617,547,484]⟩,
  ⟨0,5,9,3,8,12,1,2,4,6,7,10,11,13,14,[466,600,417,618,508,619,620,621,622,419,527,623,2]⟩,
  ⟨0,5,9,3,8,13,1,2,4,6,7,10,11,12,14,[59,485,18,615,574,261,624,625,75,2,626,627]⟩,
  ⟨0,5,9,3,8,14,1,2,4,6,7,10,11,12,13,[525,420,628,502,621,629,630,631,632,544,633,593,527,634,622,574,47]⟩,
  ⟨0,5,9,3,10,11,1,2,4,6,7,8,12,13,14,[551,485,4,635,1,5,69,636,637,560,12,638]⟩,
  ⟨0,5,9,3,11,14,1,2,4,6,7,8,10,12,13,[586,443,450,370,478,467,639,12,577,533,640,49,494,641,426]⟩,
  ⟨0,5,9,3,13,14,1,2,4,6,7,8,10,11,12,[548,638,480,599,596,642,426,464,561,492,136,643,410,560,536,519,528]⟩,
  ⟨0,5,9,7,8,10,1,2,3,4,6,11,12,13,14,[586,36,383,438,12,644,645,646,598,491,429,445]⟩,
  ⟨0,5,9,7,11,14,1,2,3,4,6,8,10,12,13,[59,611,647,648,481,587,386,649,650,651]⟩
]
def orbits4 : List OrbitData := [
  ⟨0,1,12,2,3,5,4,6,7,8,9,10,11,13,14,[62,132,652,189,96,304,259,653,394,104,654,130,651,92,655,656]⟩,
  ⟨0,1,12,2,3,8,4,5,6,7,9,10,11,13,14,[113,103,657,117,118,658,120,122,104,622,143,659,660,661,176]⟩,
  ⟨0,1,12,2,4,5,3,6,7,8,9,10,11,13,14,[601,244,662,663,107,664,665,666,311,257,667,668]⟩,
  ⟨0,1,12,2,4,7,3,5,6,8,9,10,11,13,14,[191,531,669,670,667,203,671,672,673,249,674,675]⟩,
  ⟨0,1,12,2,5,7,3,4,6,8,9,10,11,13,14,[191,531,670,676,671,203,673,677,678,679]⟩,
  ⟨0,1,12,2,5,8,3,4,6,7,9,10,11,13,14,[678,673,680,145,162,681,682,676,113,541,405,683,684,93,170]⟩,
  ⟨0,1,12,2,5,13,3,4,6,7,8,9,10,11,14,[191,653,273,152,685,656,195,662,686,687,688,190,689,164,334,185]⟩,
  ⟨0,1,12,2,6,10,3,4,5,7,8,9,11,13,14,[149,113,151,152,690,691,692,693,344,694,695,39,156,696,697,671]⟩,
  ⟨0,1,12,2,6,11,3,4,5,7,8,9,10,13,14,[191,122,698,679,195,157,696,538,139,190,699,700,701,702,703,672,678]⟩,
  ⟨0,1,12,2,6,14,3,4,5,7,8,9,10,11,13,[191,311,704,130,282,687,705,706,707,708,273,709]⟩,
  ⟨0,1,12,2,7,8,3,4,5,6,9,10,11,13,14,[702,683,203,710,672,711,712,713,662,714,669,139,715,562,716,717]⟩,
  ⟨0,1,12,2,7,10,3,4,5,6,8,9,11,13,14,[717,149,718,719,702,565,386,720,106,672,721,263,662,722,275,716]⟩,
  ⟨0,1,12,2,7,13,3,4,5,6,8,9,10,11,14,[717,676,681,723,682,673,565,724,108,660,263,172,725,726,546]⟩,
  ⟨0,1,12,2,7,14,3,4,5,6,8,9,10,11,13,[715,101,727,683,686,728,729,730,653,375,731,732,733,734]⟩,
  ⟨0,1,12,2,8,11,3,4,5,6,7,9,10,13,14,[722,679,693,203,115,409,735,74,736,737,738,739,740,741,139,690]⟩,
  ⟨0,1,12,2,8,14,3,4,5,6,7,9,10,11,13,[717,716,115,742,104,207,514,743,744,745,746,747,748,749,334]⟩,
  ⟨0,1,12,4,5,6,2,3,7,8,9,10,11,13,14,[717,147,750,751,687,331,752,753,108,754,711,74,755,756,757]⟩,
  ⟨0,1,12,4,5,13,2,3,6,7,8,9,10,11,14,[715,138,719,545,139,524,758,759,760,106,761,762]⟩,
  ⟨0,1,12,4,6,7,2,3,5,8,9,10,11,13,14,[737,106,763,684,103,557,764,133,765,192,766,235,736,767,768]⟩,
  ⟨0,1,12,4,6,9,2,3,5,7,8,10,11,13,14,[191,741,179,716,682,681,769,770,771,749,457,744,772,687,104,683]⟩,
  ⟨0,1,12,4,6,11,2,3,5,7,8,9,10,13,14,[717,62,773,749,692,774,775,776,745,743,777,128,196,778]⟩,
  ⟨0,1,12,4,6,14,2,3,5,7,8,9,10,11,13,[702,133,779,257,780,781,782,659,783,744,784,785,786]⟩,
  ⟨0,1,12,5,6,14,2,3,4,7,8,9,10,11,13,[715,179,787,672,669,788,184,789,790,280,791,792]⟩,
  ⟨0,1,12,5,13,14,2,3,4,6,7,8,9,10,11,[717,661,793,794,660,550,795,796,152,197,797,798]⟩,
  ⟨0,1,12,6,7,11,2,3,4,5,8,9,10,13,14,[733,120,763,710,62,713,799,800,112,801,802,803,185,804]⟩,
  ⟨0,1,12,6,8,10,2,3,4,5,7,9,11,13,14,[149,183,805,96,691,806,213,163,807,808,809,810,811,812]⟩,
  ⟨0,1,12,6,9,14,2,3,4,5,7,8,10,11,13,[191,660,813,658,311,670,315,683,786,676,249,665,716,675,814,815,139]⟩,
  ⟨0,1,12,6,10,13,2,3,4,5,7,8,9,11,14,[722,711,816,731,705,817,713,818,162,781,709,797,819,765]⟩,
  ⟨0,1,12,6,11,14,2,3,4,5,7,8,9,10,13,[715,656,713,698,745,74,273,157,174,820,719,821,97,822,823,824,103]⟩
]

def orbitsFor : Fin 5 → List OrbitData
  | ⟨0, _⟩ => orbits0 | ⟨1, _⟩ => orbits1 | ⟨2, _⟩ => orbits2 | ⟨3, _⟩ => orbits3 | ⟨4, _⟩ => orbits4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem canon1_ok : checkCanon1 = true := rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem aut_ok : ∀ t0 : Fin 5, checkAutOne t0 (autGroup t0) = true := by
  intro t0
  fin_cases t0
  · exact (rfl : checkAutOne 0 aut0 = true)
  · exact (rfl : checkAutOne 1 aut1 = true)
  · exact (rfl : checkAutOne 2 aut2 = true)
  · exact (rfl : checkAutOne 3 aut3 = true)
  · exact (rfl : checkAutOne 4 aut4 = true)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem step2_ok_0 : checkStep2One 0 aut0 orbits0 = true := rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem step2_ok_1 : checkStep2One 1 aut1 orbits1 = true := rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem step2_ok_2 : checkStep2One 2 aut2 orbits2 = true := rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem step2_ok_3 : checkStep2One 3 aut3 orbits3 = true := rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem step2_ok_4 : checkStep2One 4 aut4 orbits4 = true := rfl

private theorem step2_ok : ∀ t0 : Fin 5, checkStep2One t0 (autGroup t0) (orbitsFor t0) = true := by
  intro t0
  fin_cases t0
  · exact step2_ok_0
  · exact step2_ok_1
  · exact step2_ok_2
  · exact step2_ok_3
  · exact step2_ok_4

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem pool_valid : poolTree.all isValidD15 = true := rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem orbits_ok_0 : orbits0.all (checkOrbit poolTree 0) = true := rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem orbits_ok_1 : orbits1.all (checkOrbit poolTree 1) = true := rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem orbits_ok_2 : orbits2.all (checkOrbit poolTree 2) = true := rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem orbits_ok_3 : orbits3.all (checkOrbit poolTree 3) = true := rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem orbits_ok_4 : orbits4.all (checkOrbit poolTree 4) = true := rfl

private theorem orbits_ok : ∀ t0 : Fin 5, (orbitsFor t0).all (checkOrbit poolTree t0) = true := by
  intro t0
  fin_cases t0
  · exact orbits_ok_0
  · exact orbits_ok_1
  · exact orbits_ok_2
  · exact orbits_ok_3
  · exact orbits_ok_4

end K6Rainbow

theorem OMA.solution : OMA.R_arxiv_1809_10355_R2_H1_R1_H2_R1.H1 :=
  K6Rainbow.solve_from_fin15
    (K6Rainbow.solve_fin15_of_cert
      K6Rainbow.poolTree K6Rainbow.autGroup K6Rainbow.orbitsFor
      K6Rainbow.canon1_ok K6Rainbow.aut_ok K6Rainbow.step2_ok
      K6Rainbow.pool_valid K6Rainbow.orbits_ok)


