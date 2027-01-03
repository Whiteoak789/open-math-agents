import OMAReductions.R_Erdos724_erdos_724_variants_wilson_R1

/-!
Wilson’s truncated transversal design recursion. The array gluing argument generalizes the four-column construction of @ptc-prover-bot in merged PR 3230, commit 02c8589. The arbitrary-size Latin square family and its conversion to and from an orthogonal array are supplied here.
-/
/-! Generalized from @ptc-prover-bot, merged PR 3230, commit 02c8589. -/
namespace W724
open Finset Erdos724

-- An orthogonal array: any two columns take each pair of symbols exactly once.
def IsOA {α J : Type*} {k : ℕ} (f : J → Fin k → α) : Prop :=
  ∀ a b, a ≠ b → Function.Bijective fun j => (f j a, f j b)

lemma bdd (n : ℕ) : BddAbove {k | ∃ S : Finset (LatinSquare n), #S = k ∧
    (S : Set (LatinSquare n)).Pairwise IsOrthogonal} :=
  ⟨Fintype.card (LatinSquare n), by rintro _ ⟨S,rfl,_⟩; exact card_le_univ S⟩

-- Latin squares give an array whose first two columns are the coordinates of the cell.
lemma input {s n : ℕ} (h : s ≤ maxMOLS n) :
    ∃ f : Fin n × Fin n → Fin (s+2) → Fin n, IsOA f ∧ ∀ p, f p 0 = p.1 := by
  obtain ⟨S,hS,hp⟩ := (Nat.sSup_mem · (bdd n)) ⟨0,∅,rfl,by simp⟩
  obtain ⟨E⟩ : Nonempty (Fin s ↪ S) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hS ▸ h)
  refine ⟨fun p => Fin.cases p.1 (Fin.cases p.2 fun v => (E v).1.mat p.1 p.2),
    fun c d hcd => Finite.injective_iff_bijective.1 ?_, fun _ => rfl⟩
  wlog h : c < d generalizing c d
  · exact fun p q e => this d c hcd.symm (hcd.lt_or_gt.resolve_left h) (congrArg Prod.swap e)
  rintro ⟨i,j⟩ ⟨i',j'⟩ eq
  rcases d.eq_zero_or_eq_succ with rfl|⟨d,rfl⟩
  · simp at h
  rcases c.eq_zero_or_eq_succ with rfl|⟨c,rfl⟩ <;> rcases d.eq_zero_or_eq_succ with rfl|⟨d,rfl⟩
  · exact eq
  · obtain ⟨rfl,e⟩ := Prod.mk.inj eq
    exact congrArg _ ((E d).1.row_injective i e)
  · simp at h
  rcases c.eq_zero_or_eq_succ with rfl|⟨c,rfl⟩
  · obtain ⟨rfl,e⟩ := Prod.mk.inj eq
    exact Prod.ext ((E d).1.col_injective j e) rfl
  exact hp (E c).2 (E d).2 (fun e => h.ne (by rw [E.injective (Subtype.ext e)])) eq

-- The two axes and the remaining columns of an array give the required family.
theorem output {s n : ℕ} (hn : 2 ≤ n) {α J : Type*} (e : α ≃ Fin n) {f : J → Fin (s+2) → α}
    (h : IsOA f) : s ≤ maxMOLS n := by
  let E := (Equiv.ofBijective _ (h 0 1 Fin.zero_ne_one)).trans (e.prodCongr e)
  have hE (p) : e (f (E.symm p) 0) = p.1 ∧ e (f (E.symm p) 1) = p.2 :=
    Prod.ext_iff.1 (E.apply_symm_apply p)
  have K (a b : Fin (s+2)) (hab : a ≠ b) :
      Function.Injective fun p => (e (f (E.symm p) a), e (f (E.symm p) b)) :=
    (e.prodCongr e).injective.comp ((h a b hab).1.comp E.symm.injective)
  let L (i : Fin s) : LatinSquare n := {
    mat := fun x y => e (f (E.symm (x,y)) i.succ.succ)
    row_injective := fun x y z eq => (Prod.mk.inj (K 0 i.succ.succ (Fin.succ_ne_zero _).symm
      (a₁ := (x,y)) (a₂ := (x,z)) (by simp [hE, eq]))).2
    col_injective := fun y x z eq => (Prod.mk.inj (K 1 i.succ.succ (Fin.succ_succ_ne_one _).symm
      (a₁ := (x,y)) (a₂ := (z,y)) (by simp [hE]; exact e.injective eq))).1 }
  have horth : Pairwise (Function.onFun IsOrthogonal L) := fun i j hij =>
    K _ _ fun h => hij (Fin.succ_injective _ (Fin.succ_injective _ h))
  have hinj : Function.Injective L := fun i j h => by
    by_contra hij
    have := Fin.nontrivial_iff_two_le.2 hn
    obtain ⟨x,y,hxy⟩ := exists_pair_ne (Fin n)
    obtain ⟨p,hp⟩ := Finite.surjective_of_injective (horth hij) (x,y)
    rw [h] at hp
    exact hxy ((Prod.mk.inj hp).1.symm.trans (Prod.mk.inj hp).2)
  exact le_csSup (bdd n) ⟨univ.map ⟨L,hinj⟩, by simp, by simpa using horth.range_pairwise⟩

-- Column 0 of the array over `Fin (u+w)` is the truncated one.
theorem wilson (m t u s : ℕ) (hm : 1 ≤ m) (hu : 1 ≤ u) (hut : u ≤ t)
    (h1 : s ≤ maxMOLS m) (h2 : s ≤ maxMOLS (m+1)) (h3 : s+1 ≤ maxMOLS t)
    (h4 : s ≤ maxMOLS u) : s ≤ maxMOLS (m*t+u) := by
  obtain ⟨A,hA,h0⟩ := input h3
  obtain ⟨B,hB,-⟩ := input h1
  obtain ⟨C,hC,-⟩ := input h2
  obtain ⟨D,hD,-⟩ := input h4
  obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le hut
  let o i := (finSuccEquiv m).trans (Equiv.swap (finSuccEquiv m (C 0 i)) none)
  have ho (i) : o i (C 0 i) = none := by simp [o]
  have hC' a b (hab : a ≠ b) : Function.Bijective fun p => (o a (C p a), o b (C p b)) :=
    ((o a).prodCongr (o b)).bijective.comp (hC a b hab)
  let F : (Fin w × Fin (u+w)) × (Fin m × Fin m) ⊕
      (Fin u × Fin (u+w)) × {p : Fin (m+1) × Fin (m+1) // p ≠ 0} ⊕ Fin u × Fin u →
      Fin (s+2) → Fin (u+w) × Fin m ⊕ Fin u :=
    Sum.elim (fun p g => .inl (A (p.1.1.natAdd u, p.1.2) g.succ, B p.2 g))
      (Sum.elim (fun p g => (o g (C p.2 g)).elim (.inr p.1.1)
          fun x => .inl (A (p.1.1.castAdd w, p.1.2) g.succ, x))
        fun p g => .inr (D p g))
  refine output (by nlinarith) (Fintype.equivFinOfCardEq (by simp [Nat.mul_comm]) :
    Fin (u+w) × Fin m ⊕ Fin u ≃ Fin (m*(u+w)+u)) (f := F) fun a b hab =>
    (Fintype.bijective_iff_surjective_and_card _).2
      ⟨?_, by simp [Fintype.card_subtype_compl, add_mul, mul_add, ← add_assoc]; ring⟩
  have key : ∀ a b : Fin (s+2), a ≠ b → ∀ p k, ∃ j, F j a = .inl p ∧ F j b = .inr k := by
    rintro a b hab ⟨p,x⟩ k
    obtain ⟨⟨v,q⟩,h⟩ := (hA a.succ 0 (Fin.succ_ne_zero _)).2 (p, k.castAdd w)
    obtain ⟨e1,e2⟩ := Prod.mk.inj h
    obtain rfl := (h0 _).symm.trans e2
    obtain ⟨r,hr⟩ := (hC' a b hab).2 (some x, none)
    obtain ⟨r1,r2⟩ := Prod.mk.inj hr
    refine ⟨.inr (.inl ((k,q), ⟨r, fun h => by simp [h, ho] at r1⟩)), ?_⟩
    simp [F, r1, r2, e1]
  rintro ⟨p|k, q|k'⟩
  · obtain ⟨⟨v,y⟩,h⟩ := (hA a.succ b.succ ((Fin.succ_injective _).ne hab)).2 (p.1, q.1)
    obtain ⟨e1,e2⟩ := Prod.mk.inj h
    induction v using Fin.addCases with
    | left k =>
      obtain ⟨r,hr⟩ := (hC' a b hab).2 (some p.2, some q.2)
      obtain ⟨r1,r2⟩ := Prod.mk.inj hr
      exact ⟨.inr (.inl ((k,y), ⟨r, fun h => by simp [h, ho] at r1⟩)), by simp [F, r1, r2, e1, e2]⟩
    | right v =>
      obtain ⟨r,hr⟩ := (hB a b hab).2 (p.2, q.2)
      obtain ⟨r1,r2⟩ := Prod.mk.inj hr
      exact ⟨.inl ((v,y), r), by simp [F, r1, r2, e1, e2]⟩
  · exact (key a b hab p k').imp fun _ h => Prod.ext h.1 h.2
  · exact (key b a hab.symm q k).imp fun _ h => Prod.ext h.2 h.1
  · obtain ⟨r,h⟩ := (hD a b hab).2 (k,k')
    obtain ⟨r1,r2⟩ := Prod.mk.inj h
    exact ⟨.inr (.inr r), by simp [F, r1, r2]⟩
end W724


theorem OMA.solution : OMA.R_Erdos724_erdos_724_variants_wilson_R1.H3 := W724.wilson
