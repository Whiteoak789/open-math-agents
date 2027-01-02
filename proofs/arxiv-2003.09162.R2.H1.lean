import OMAReductions.R_arxiv_2003_09162_R2

-- Proof of arxiv-2003.09162.R2.H1: every 3-flow-critical loopless multigraph on
-- 7 ≤ n ≤ 12 vertices has at most 3n - 8 edges.
-- Method: Tutte ZMod 3 <-> Z-3-flow, Z3-connectivity / Z3-irreducibility,
-- contraction closure, vertex splitting (Lemma 3.5), W4 wheel obstruction,
-- ex(5, C4) = 6, ex(6, C4) = 7, base cases n <= 7, and induction for 8 <= n <= 12.

namespace OMA.P_arxiv_2003_09162_R2_H1

open OMA.S_arxiv_2003_09162 OMA.R_arxiv_2003_09162_R2 Finset

-- ============================================================
-- Section 1: Boundary / excess sums for oriented multigraphs
-- ============================================================

private def excess {V E M : Type} [Fintype E] [DecidableEq V] [AddCommGroup M]
    (tail head : E → V) (f : E → M) (v : V) : M :=
  (∑ e ∈ Finset.univ.filter (fun e => head e = v), f e) -
    ∑ e ∈ Finset.univ.filter (fun e => tail e = v), f e

private lemma excess_eq_sum {V E M : Type} [Fintype E] [DecidableEq V] [AddCommGroup M]
    (tail head : E → V) (f : E → M) (v : V) :
    excess tail head f v =
      ∑ e : E, ((if head e = v then f e else 0) - (if tail e = v then f e else 0)) := by
  unfold excess
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_sub_distrib]

private lemma sum_excess_subset {V E M : Type} [Fintype E] [DecidableEq V] [AddCommGroup M]
    (tail head : E → V) (f : E → M) (S : Finset V) :
    ∑ v ∈ S, excess tail head f v =
      ∑ e : E, ((if head e ∈ S then f e else 0) - (if tail e ∈ S then f e else 0)) := by
  simp_rw [excess_eq_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]

private lemma sum_excess_univ {V E M : Type} [Fintype V] [Fintype E] [DecidableEq V]
    [AddCommGroup M] (tail head : E → V) (f : E → M) :
    ∑ v : V, excess tail head f v = 0 := by
  rw [sum_excess_subset]
  simp

private lemma excess_update_add {V E M : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    [AddCommGroup M] (tail head : E → V) (f : E → M) (e₀ : E) (d : M) (v : V) :
    excess tail head (Function.update f e₀ (f e₀ + d)) v =
      excess tail head f v +
        ((if head e₀ = v then d else 0) - (if tail e₀ = v then d else 0)) := by
  rw [excess_eq_sum, excess_eq_sum]
  have hterm : ∀ e : E,
      ((if head e = v then Function.update f e₀ (f e₀ + d) e else 0) -
        (if tail e = v then Function.update f e₀ (f e₀ + d) e else 0)) =
      ((if head e = v then f e else 0) - (if tail e = v then f e else 0)) +
      (if e = e₀ then (if head e₀ = v then d else 0) - (if tail e₀ = v then d else 0) else 0) := by
    intro e
    by_cases he : e = e₀
    · subst he
      simp only [Function.update_self, ↓reduceIte]
      by_cases hh : head e = v <;> by_cases ht : tail e = v <;> (simp [hh, ht]; try abel)
    · simp [he]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ e₀)]

private lemma excess_transport {V E V' E' M : Type} [Fintype E] [Fintype E']
    [DecidableEq V] [DecidableEq V'] [AddCommGroup M]
    (eV : V ≃ V') (eE : E ≃ E') (tail head : E → V) (f : E → M) (v' : V') :
    excess (fun x => eV (tail (eE.symm x))) (fun x => eV (head (eE.symm x)))
      (fun x => f (eE.symm x)) v' = excess tail head f (eV.symm v') := by
  rw [excess_eq_sum, excess_eq_sum]
  refine Fintype.sum_equiv eE.symm _ _ fun x => ?_
  have h1 : (eV (head (eE.symm x)) = v') ↔ (head (eE.symm x) = eV.symm v') :=
    eV.eq_symm_apply.symm
  have h2 : (eV (tail (eE.symm x)) = v') ↔ (tail (eE.symm x) = eV.symm v') :=
    eV.eq_symm_apply.symm
  simp only [h1, h2]

-- ============================================================
-- Section 2: Tutte's equivalence (ZMod 3-flow <-> Z-3-flow)
-- ============================================================

private def IsZ3Flow {V E : Type} [Fintype E] [DecidableEq V]
    (tail head : E → V) (f : E → ZMod 3) : Prop :=
  (∀ e, f e ≠ 0) ∧ ∀ v, excess tail head f v = 0

private lemma int_nz3_cast_ne_zero {z : ℤ} (h1 : 0 < |z|) (h2 : |z| < 3) :
    (z : ZMod 3) ≠ 0 := by
  have hcases : z = -2 ∨ z = -1 ∨ z = 1 ∨ z = 2 := by
    have hlt : -3 < z ∧ z < 3 := abs_lt.mp h2
    have hne : z ≠ 0 := by
      intro hz; subst hz; simp at h1
    omega
  rcases hcases with rfl | rfl | rfl | rfl <;> decide

private lemma z3Flow_of_intFlow {V E : Type} [Fintype E] [DecidableEq V]
    (tail head : E → V) (f : E → ℤ) (hf : IsNowhereZeroFlow tail head 3 f) :
    IsZ3Flow tail head (fun e => (f e : ZMod 3)) := by
  refine ⟨fun e => int_nz3_cast_ne_zero (hf.1 e).1 (by exact_mod_cast (hf.1 e).2), fun v => ?_⟩
  unfold excess
  have hv := hf.2 v
  have hcast : ((∑ e ∈ Finset.univ.filter (fun e => head e = v), f e : ℤ) : ZMod 3) =
      ((∑ e ∈ Finset.univ.filter (fun e => tail e = v), f e : ℤ) : ZMod 3) :=
    congrArg (Int.cast : ℤ → ZMod 3) hv
  push_cast at hcast
  exact sub_eq_zero.mpr hcast

private def CanPush {V E : Type} (tail head : E → V) (f : E → ℤ) (u w : V) : Prop :=
  (∃ e : E, tail e = u ∧ head e = w ∧ f e < 0) ∨
  (∃ e : E, head e = u ∧ tail e = w ∧ 0 < f e)

private lemma exists_chain_of_reflTransGen {V : Type} {R : V → V → Prop} {x y : V}
    (h : Relation.ReflTransGen R x y) :
    ∃ L : List V, L.head? = some x ∧ L.getLast? = some y ∧ L.IsChain R := by
  induction h with
  | refl => exact ⟨[x], rfl, rfl, List.isChain_singleton x⟩
  | @tail b c _ hbc ih =>
    rcases ih with ⟨L, hhd, hlt, hch⟩
    refine ⟨L ++ [c], ?_, ?_, ?_⟩
    · cases L with
      | nil => simp at hhd
      | cons a t => simpa using hhd
    · simp
    · cases L with
      | nil => simp at hlt
      | cons a t =>
        rw [List.isChain_append]
        refine ⟨hch, List.isChain_singleton c, ?_⟩
        intro u hu v hv
        rw [hlt] at hu
        simp only [Option.mem_def, Option.some.injEq] at hu
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hv
        rw [← hu, ← hv]
        exact hbc

private lemma exists_nodup_chain_of_chain {V : Type} {R : V → V → Prop} {x y : V}
    (h : ∃ L : List V, L.head? = some x ∧ L.getLast? = some y ∧ L.IsChain R) :
    ∃ L : List V, L.Nodup ∧ L.head? = some x ∧ L.getLast? = some y ∧ L.IsChain R := by
  classical
  obtain ⟨L, hhd, hlt, hch⟩ := h
  suffices ∀ n : ℕ, ∀ L : List V, L.length = n →
      L.head? = some x → L.getLast? = some y → L.IsChain R →
      ∃ L' : List V, L'.Nodup ∧ L'.head? = some x ∧ L'.getLast? = some y ∧ L'.IsChain R by
    exact this L.length L rfl hhd hlt hch
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro L hlen hhd hlt hch
    by_cases hnd : L.Nodup
    · exact ⟨L, hnd, hhd, hlt, hch⟩
    · have hdup : ∃ L₁ a L₂ L₃, L = L₁ ++ a :: L₂ ++ a :: L₃ := by
        clear ih hlen hhd hlt hch
        induction L with
        | nil => exact False.elim (hnd List.nodup_nil)
        | cons u t iht =>
          rw [List.nodup_cons] at hnd
          by_cases hu : u ∈ t
          · obtain ⟨L₂, L₃, rfl⟩ := List.append_of_mem hu
            exact ⟨[], u, L₂, L₃, by simp⟩
          · have hnt : ¬ t.Nodup := fun ht => hnd ⟨hu, ht⟩
            obtain ⟨L₁, a, L₂, L₃, rfl⟩ := iht hnt
            exact ⟨u :: L₁, a, L₂, L₃, by simp⟩
      obtain ⟨L₁, a, L₂, L₃, rfl⟩ := hdup
      let L' : List V := L₁ ++ a :: L₃
      have hlen' : L'.length < n := by
        rw [← hlen]
        simp [L']
      have hhd' : L'.head? = some x := by
        cases L₁ with
        | nil => simpa [L'] using hhd
        | cons u t => simpa [L'] using hhd
      have hlt' : L'.getLast? = some y := by
        have h1 : (L₁ ++ a :: L₂ ++ a :: L₃).getLast? = (a :: L₃).getLast? := by
          have hassoc : L₁ ++ a :: L₂ ++ a :: L₃ = (L₁ ++ a :: L₂) ++ (a :: L₃) := by simp
          rw [hassoc]
          exact List.getLast?_append_of_ne_nil _ (List.cons_ne_nil a L₃)
        have h2 : (L₁ ++ a :: L₃).getLast? = (a :: L₃).getLast? :=
          List.getLast?_append_of_ne_nil _ (List.cons_ne_nil a L₃)
        rw [← h1] at h2
        simpa [L', h2] using hlt
      have hch' : L'.IsChain R := by
        have hsplit1 : (L₁ ++ a :: L₂ ++ a :: L₃) = (L₁ ++ [a]) ++ (L₂ ++ a :: L₃) := by simp
        have hsplit2 : (L₁ ++ a :: L₂ ++ a :: L₃) = (L₁ ++ a :: L₂) ++ (a :: L₃) := by simp
        have hc1 : (L₁ ++ [a]).IsChain R := by
          rw [hsplit1, List.isChain_append] at hch
          exact hch.1
        have hc2 : (a :: L₃).IsChain R := by
          rw [hsplit2, List.isChain_append] at hch
          exact hch.2.1
        cases L₁ with
        | nil => simpa [L'] using hc2
        | cons u t =>
          have hL' : L' = (u :: t) ++ (a :: L₃) := rfl
          rw [hL', List.isChain_append]
          refine ⟨?_, hc2, ?_⟩
          · rw [List.isChain_append] at hc1
            exact hc1.1
          · intro p hp q hq
            rw [List.isChain_append] at hc1
            exact hc1.2.2 p hp q (by simpa using hq)
      exact ih L'.length hlen' L' rfl hhd' hlt' hch'

private lemma push_along_nodup_chain {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (L : List V) :
    ∀ (f : E → ℤ), (∀ e, 0 < |f e| ∧ |f e| < 3) →
      L.Nodup → L.IsChain (CanPush tail head f) →
      ∀ {a b : V}, L.head? = some a → L.getLast? = some b →
      ∃ f' : E → ℤ, (∀ e, 0 < |f' e| ∧ |f' e| < 3) ∧
        ∀ v, excess tail head f' v =
          excess tail head f v - (if v = a then 3 else 0) + (if v = b then 3 else 0) := by
  induction L with
  | nil => intro f _ _ _ a b hhd; simp at hhd
  | cons x t ih =>
    intro f hf hnd hch a b hhd hlt
    simp only [List.head?_cons, Option.some.injEq] at hhd
    subst hhd
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlt
      subst hlt
      refine ⟨f, hf, fun v => ?_⟩
      by_cases hv : v = x <;> simp [hv]
    | cons c rest =>
      rw [List.nodup_cons] at hnd
      rw [List.isChain_cons_cons] at hch
      have hne_xc : x ≠ c := fun h => hnd.1 (by simp [h])
      have hstep : ∃ (e₀ : E) (d : ℤ),
          ((tail e₀ = x ∧ head e₀ = c ∧ f e₀ < 0 ∧ d = 3) ∨
           (head e₀ = x ∧ tail e₀ = c ∧ 0 < f e₀ ∧ d = -3)) := by
        rcases hch.1 with ⟨e₀, ht0, hh0, hneg⟩ | ⟨e₀, hh0, ht0, hpos⟩
        · exact ⟨e₀, 3, Or.inl ⟨ht0, hh0, hneg, rfl⟩⟩
        · exact ⟨e₀, -3, Or.inr ⟨hh0, ht0, hpos, rfl⟩⟩
      rcases hstep with ⟨e₀, d, hcase⟩
      let f₁ : E → ℤ := Function.update f e₀ (f e₀ + d)
      have hf₁ : ∀ e, 0 < |f₁ e| ∧ |f₁ e| < 3 := by
        intro e
        by_cases he : e = e₀
        · subst he
          simp only [f₁, Function.update_self]
          have h0 := hf e
          have habs : -3 < f e ∧ f e < 3 := abs_lt.mp h0.2
          rcases hcase with ⟨_, _, hneg, rfl⟩ | ⟨_, _, hpos, rfl⟩
          · constructor
            · rw [abs_pos]; omega
            · rw [abs_lt]; omega
          · constructor
            · rw [abs_pos]; omega
            · rw [abs_lt]; omega
        · simp only [f₁, Function.update_of_ne he]
          exact hf e
      have hex₁ : ∀ v, excess tail head f₁ v =
          excess tail head f v - (if v = x then 3 else 0) + (if v = c then 3 else 0) := by
        intro v
        rw [excess_update_add]
        rcases hcase with ⟨ht0, hh0, _, rfl⟩ | ⟨hh0, ht0, _, rfl⟩
        · rw [ht0, hh0]
          by_cases hvc : v = c
          · subst hvc; simp [hne_xc, hne_xc.symm]
          · by_cases hvx : v = x
            · subst hvx; simp [hvc, Ne.symm hvc]; omega
            · simp [hvc, hvx, Ne.symm hvc, Ne.symm hvx]
        · rw [ht0, hh0]
          by_cases hvc : v = c
          · subst hvc; simp [hne_xc, hne_xc.symm]
          · by_cases hvx : v = x
            · subst hvx; simp [hvc, Ne.symm hvc]; omega
            · simp [hvc, hvx, Ne.symm hvc, Ne.symm hvx]
      have hch₁ : (c :: rest).IsChain (CanPush tail head f₁) := by
        have hnotmem : ∀ u ∈ c :: rest, u ≠ x := fun u hu hux => hnd.1 (hux ▸ hu)
        have hsub : ∀ {L₀ : List V}, (∀ u ∈ L₀, u ≠ x) →
            L₀.IsChain (CanPush tail head f) → L₀.IsChain (CanPush tail head f₁) := by
          intro L₀
          induction L₀ with
          | nil => intro _ _; exact List.isChain_nil
          | cons u t₀ iht =>
            intro hall hcu
            cases t₀ with
            | nil => exact List.isChain_singleton u
            | cons w t₁ =>
              rw [List.isChain_cons_cons] at hcu ⊢
              refine ⟨?_, iht (fun z hz => hall z (List.mem_cons_of_mem u hz)) hcu.2⟩
              have hu : u ≠ x := hall u (List.mem_cons_self ..)
              have hw : w ≠ x := hall w (List.mem_cons_of_mem u (List.mem_cons_self ..))
              have hne_e : ∀ e : E, ((tail e = u ∧ head e = w) ∨ (head e = u ∧ tail e = w)) →
                  e ≠ e₀ := by
                intro e htw heq
                subst heq
                rcases hcase with ⟨ht0, _, _, _⟩ | ⟨hh0, _, _, _⟩
                · rcases htw with ⟨h1, _⟩ | ⟨_, h2⟩
                  · exact hu (h1.symm.trans ht0)
                  · exact hw (h2.symm.trans ht0)
                · rcases htw with ⟨_, h2⟩ | ⟨h1, _⟩
                  · exact hw (h2.symm.trans hh0)
                  · exact hu (h1.symm.trans hh0)
              rcases hcu.1 with ⟨e, hte, hhe, hlt0⟩ | ⟨e, hhe, hte, hgt0⟩
              · refine Or.inl ⟨e, hte, hhe, ?_⟩
                simpa [f₁, Function.update_of_ne (hne_e e (Or.inl ⟨hte, hhe⟩))] using hlt0
              · refine Or.inr ⟨e, hhe, hte, ?_⟩
                simpa [f₁, Function.update_of_ne (hne_e e (Or.inr ⟨hhe, hte⟩))] using hgt0
        exact hsub hnotmem hch.2
      have hlt_tail : (c :: rest).getLast? = some b := by
        simpa [List.getLast?_cons_cons] using hlt
      obtain ⟨f', hf', hex'⟩ := ih f₁ hf₁ hnd.2 hch₁ rfl hlt_tail
      refine ⟨f', hf', fun v => ?_⟩
      rw [hex' v, hex₁ v]
      by_cases hvc : v = c <;> simp [hvc]

private lemma intFlow_of_z3Flow {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (g : E → ZMod 3) (hg : IsZ3Flow tail head g) :
    ∃ f : E → ℤ, IsNowhereZeroFlow tail head 3 f := by
  classical
  let pot : (E → ℤ) → ℕ := fun f => ∑ v : V, (excess tail head f v).natAbs
  suffices hrec : ∀ k : ℕ, ∀ f : E → ℤ, pot f = k →
      (∀ e, 0 < |f e| ∧ |f e| < 3) →
      (∀ v, ((excess tail head f v : ℤ) : ZMod 3) = 0) →
      ∃ f' : E → ℤ, IsNowhereZeroFlow tail head 3 f' by
    let f₀ : E → ℤ := fun e => if g e = 1 then 1 else -1
    have hf₀_bd : ∀ e, 0 < |f₀ e| ∧ |f₀ e| < 3 := by
      intro e
      dsimp [f₀]
      split_ifs <;> norm_num
    have hf₀_cast : ∀ e, (f₀ e : ZMod 3) = g e := by
      intro e
      dsimp only [f₀]
      have hge := hg.1 e
      by_cases h1 : g e = 1
      · rw [if_pos h1, h1]; rfl
      · rw [if_neg h1]
        have hval : (g e).val = 2 := by
          have hlt := ZMod.val_lt (g e)
          have hne0 : (g e).val ≠ 0 := fun hv => hge ((ZMod.val_eq_zero _).mp hv)
          have hne1 : (g e).val ≠ 1 := fun hv => h1 (ZMod.val_injective 3 hv)
          omega
        have h2 : g e = 2 := ZMod.val_injective 3 (by rw [hval]; rfl)
        rw [h2]; rfl
    have hf₀_mod : ∀ v, ((excess tail head f₀ v : ℤ) : ZMod 3) = 0 := by
      intro v
      unfold excess
      push_cast
      simp_rw [hf₀_cast]
      exact hg.2 v
    exact hrec (pot f₀) f₀ rfl hf₀_bd hf₀_mod
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro f hpot hf_bd hf_mod
    by_cases hk0 : k = 0
    · refine ⟨f, fun e => ⟨(hf_bd e).1, by exact_mod_cast (hf_bd e).2⟩, fun v => ?_⟩
      have hzero : ∑ u : V, (excess tail head f u).natAbs = 0 := hpot.trans hk0
      have hv0 : (excess tail head f v).natAbs = 0 :=
        Finset.sum_eq_zero_iff.mp hzero v (Finset.mem_univ v)
      exact sub_eq_zero.mp (Int.natAbs_eq_zero.mp hv0)
    · have hex_pos : ∃ v₀ : V, 0 < excess tail head f v₀ := by
        by_contra hno
        push Not at hno
        have hall0 : ∀ v : V, excess tail head f v = 0 := by
          have hsum0 : ∑ v : V, excess tail head f v = 0 := sum_excess_univ tail head f
          have hle0 : ∀ v ∈ (Finset.univ : Finset V), excess tail head f v ≤ 0 := fun v _ => hno v
          intro v
          by_contra hvne
          have hvlt : excess tail head f v < 0 := lt_of_le_of_ne (hno v) hvne
          have hlt0 : ∑ u : V, excess tail head f u < 0 := by
            have h1 : ∑ u ∈ (Finset.univ : Finset V).erase v, excess tail head f u ≤ 0 :=
              Finset.sum_nonpos fun u _ => hno u
            have h2 := Finset.add_sum_erase Finset.univ (fun u => excess tail head f u)
              (Finset.mem_univ v)
            linarith
          linarith
        have hpot0 : pot f = 0 := Finset.sum_eq_zero fun v _ => by simp [hall0 v]
        exact hk0 (hpot.symm.trans hpot0)
      obtain ⟨v₀, hv₀_pos⟩ := hex_pos
      have hv₀_dvd : (3 : ℤ) ∣ excess tail head f v₀ :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp (hf_mod v₀)
      have hv₀_ge3 : 3 ≤ excess tail head f v₀ := by
        rcases hv₀_dvd with ⟨q, hq⟩; omega
      let R : Finset V := Finset.univ.filter (fun w => Relation.ReflTransGen (CanPush tail head f) v₀ w)
      have hv₀_mem : v₀ ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
      have hsumR_le : ∑ u ∈ R, excess tail head f u ≤ 0 := by
        rw [sum_excess_subset]
        refine Finset.sum_nonpos fun e _ => ?_
        by_cases hh : head e ∈ R <;> by_cases ht : tail e ∈ R
        · simp [hh, ht]
        · simp only [hh, ht, ↓reduceIte, sub_zero]
          by_contra hpos
          push Not at hpos
          have hr1 : Relation.ReflTransGen (CanPush tail head f) v₀ (head e) :=
            (Finset.mem_filter.mp hh).2
          have hr2 : Relation.ReflTransGen (CanPush tail head f) v₀ (tail e) :=
            hr1.tail (Or.inr ⟨e, rfl, rfl, hpos⟩)
          exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr2⟩)
        · simp only [hh, ht, ↓reduceIte, zero_sub, neg_nonpos]
          by_contra hneg
          push Not at hneg
          have hr1 : Relation.ReflTransGen (CanPush tail head f) v₀ (tail e) :=
            (Finset.mem_filter.mp ht).2
          have hr2 : Relation.ReflTransGen (CanPush tail head f) v₀ (head e) :=
            hr1.tail (Or.inl ⟨e, rfl, rfl, hneg⟩)
          exact hh (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr2⟩)
        · simp [hh, ht]
      have hex_neg : ∃ w ∈ R, excess tail head f w < 0 := by
        by_contra hno
        push Not at hno
        have hsum_ge : excess tail head f v₀ ≤ ∑ u ∈ R, excess tail head f u :=
          Finset.single_le_sum (fun u hu => hno u hu) hv₀_mem
        linarith
      obtain ⟨w, hw_mem, hw_neg⟩ := hex_neg
      have hw_dvd : (3 : ℤ) ∣ excess tail head f w :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp (hf_mod w)
      have hw_le3 : excess tail head f w ≤ -3 := by
        rcases hw_dvd with ⟨q, hq⟩; omega
      have hvw : v₀ ≠ w := by
        intro h; subst h; omega
      have hreach : Relation.ReflTransGen (CanPush tail head f) v₀ w :=
        (Finset.mem_filter.mp hw_mem).2
      obtain ⟨L, hnd, hhd, hlt, hch⟩ :=
        exists_nodup_chain_of_chain (exists_chain_of_reflTransGen hreach)
      obtain ⟨f', hf'_bd, hf'_ex⟩ := push_along_nodup_chain tail head L f hf_bd hnd hch hhd hlt
      have hf'_mod : ∀ v, ((excess tail head f' v : ℤ) : ZMod 3) = 0 := by
        intro v
        rw [hf'_ex v]
        have h3 : (3 : ZMod 3) = 0 := rfl
        by_cases h1 : v = v₀ <;> by_cases h2 : v = w
        · simp only [if_pos h1, if_pos h2]; push_cast; rw [hf_mod v, h3]; ring
        · simp only [if_pos h1, if_neg h2]; push_cast; rw [hf_mod v, h3]; ring
        · simp only [if_neg h1, if_pos h2]; push_cast; rw [hf_mod v, h3]; ring
        · simp only [if_neg h1, if_neg h2]; push_cast; rw [hf_mod v]; ring
      have hpot_lt : pot f' < k := by
        rw [← hpot]
        dsimp only [pot]
        have hterm_le : ∀ v : V, (excess tail head f' v).natAbs ≤ (excess tail head f v).natAbs := by
          intro v
          rw [hf'_ex v]
          by_cases h1 : v = v₀
          · subst h1; simp [hvw]; omega
          · by_cases h2 : v = w
            · subst h2; simp [h1]; omega
            · simp [h1, h2]
        have hv₀_lt : (excess tail head f' v₀).natAbs < (excess tail head f v₀).natAbs := by
          rw [hf'_ex v₀]
          simp [hvw]; omega
        exact Finset.sum_lt_sum (fun v _ => hterm_le v) ⟨v₀, Finset.mem_univ v₀, hv₀_lt⟩
      exact ih (pot f') hpot_lt f' rfl hf'_bd hf'_mod

-- ============================================================
-- Section 3: Z3-connectivity, Z3-irreducibility, and 3-flow-criticality
-- ============================================================

private def Z3Connected {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) : Prop :=
  ∀ β : V → ZMod 3, (∑ v : V, β v = 0) →
    ∃ f : E → ZMod 3, (∀ e, f e ≠ 0) ∧ ∀ v, excess tail head f v = β v

private abbrev InducedEdge {V E : Type} (tail head : E → V) (X : Finset V) : Type :=
  {e : E // tail e ∈ X ∧ head e ∈ X}

private def inducedTail {V E : Type} (tail head : E → V) (X : Finset V)
    (e : InducedEdge tail head X) : {v : V // v ∈ X} :=
  ⟨tail e.1, e.2.1⟩

private def inducedHead {V E : Type} (tail head : E → V) (X : Finset V)
    (e : InducedEdge tail head X) : {v : V // v ∈ X} :=
  ⟨head e.1, e.2.2⟩

private def Z3Irreducible {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) : Prop :=
  ∀ X : Finset V, 2 ≤ X.card → ¬ Z3Connected (inducedTail tail head X) (inducedHead tail head X)

private lemma z3_two_sum (s₁ s₂ : ZMod 3) (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0) (r : ZMod 3) :
    ∃ x y : ZMod 3, x ≠ 0 ∧ y ≠ 0 ∧ s₁ * x + s₂ * y = r := by
  revert s₁ s₂ r
  decide

private lemma z3Connected_transport {V E V' E' : Type} [Fintype V] [Fintype E]
    [Fintype V'] [Fintype E'] [DecidableEq V] [DecidableEq V']
    (eV : V ≃ V') (eE : E ≃ E') (tail head : E → V) (tail' head' : E' → V')
    (ht : ∀ x, tail' x = eV (tail (eE.symm x)))
    (hh : ∀ x, head' x = eV (head (eE.symm x)))
    (h : Z3Connected tail head) :
    Z3Connected tail' head' := by
  intro β' hβ'
  have hsum : ∑ v : V, β' (eV v) = 0 := by
    rw [← hβ']
    exact Fintype.sum_equiv eV _ _ (fun _ => rfl)
  obtain ⟨f, hfnz, hfex⟩ := h (fun v => β' (eV v)) hsum
  refine ⟨fun x => f (eE.symm x), fun x => hfnz _, fun v' => ?_⟩
  have hteq : tail' = fun x => eV (tail (eE.symm x)) := funext ht
  have hheq : head' = fun x => eV (head (eE.symm x)) := funext hh
  rw [hteq, hheq, excess_transport, hfex, eV.apply_symm_apply]

private lemma z3Connected_mono_edges {V E₁ E₂ : Type} [Fintype V] [Fintype E₁] [Fintype E₂]
    [DecidableEq V] [DecidableEq E₂]
    (tail₁ head₁ : E₁ → V) (tail₂ head₂ : E₂ → V)
    (ι : E₁ ↪ E₂) (ht : ∀ e, tail₂ (ι e) = tail₁ e) (hh : ∀ e, head₂ (ι e) = head₁ e)
    (h : Z3Connected tail₁ head₁) :
    Z3Connected tail₂ head₂ := by
  classical
  intro β hβ
  let S : Finset E₂ := Finset.univ.map ι
  let extVal : E₂ → ZMod 3 := fun e => if e ∈ S then 0 else 1
  let β₁ : V → ZMod 3 := fun v => β v - excess tail₂ head₂ extVal v
  have hβ₁ : ∑ v : V, β₁ v = 0 := by
    simp only [β₁, Finset.sum_sub_distrib, hβ, sum_excess_univ, sub_zero]
  obtain ⟨f₁, hf₁_nz, hf₁_ex⟩ := h β₁ hβ₁
  let f₂ : E₂ → ZMod 3 := fun e =>
    if he : ∃ e₁ : E₁, ι e₁ = e then f₁ (Classical.choose he) else 1
  refine ⟨f₂, ?_, ?_⟩
  · intro e
    dsimp only [f₂]
    split_ifs with he
    · exact hf₁_nz _
    · decide
  · intro v
    have hf₂_eq : ∀ e : E₂, f₂ e = extVal e + (if he : ∃ e₁ : E₁, ι e₁ = e then f₁ (Classical.choose he) else 0) := by
      intro e
      dsimp only [f₂, extVal, S]
      by_cases he : ∃ e₁ : E₁, ι e₁ = e
      · have hmem : e ∈ Finset.univ.map ι := by
          rcases he with ⟨e₁, rfl⟩
          exact Finset.mem_map_of_mem ι (Finset.mem_univ e₁)
        simp [he, hmem]
      · have hnot : e ∉ Finset.univ.map ι := by
          intro hmem
          rcases Finset.mem_map.mp hmem with ⟨e₁, _, rfl⟩
          exact he ⟨e₁, rfl⟩
        simp [he, hnot]
    let g₂ : E₂ → ZMod 3 := fun e => if he : ∃ e₁ : E₁, ι e₁ = e then f₁ (Classical.choose he) else 0
    have hex_split : excess tail₂ head₂ f₂ v = excess tail₂ head₂ extVal v + excess tail₂ head₂ g₂ v := by
      simp_rw [excess_eq_sum, hf₂_eq]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases h1 : head₂ e = v <;> by_cases h2 : tail₂ e = v <;> simp [h1, h2] <;> ring
    have hex_g₂ : excess tail₂ head₂ g₂ v = excess tail₁ head₁ f₁ v := by
      rw [excess_eq_sum, excess_eq_sum]
      have hzero : ∀ e ∈ (Finset.univ : Finset E₂), e ∉ S →
          ((if head₂ e = v then g₂ e else 0) - (if tail₂ e = v then g₂ e else 0)) = 0 := by
        intro e _ hnot
        have hno : ¬ ∃ e₁ : E₁, ι e₁ = e := by
          rintro ⟨e₁, rfl⟩
          exact hnot (Finset.mem_map_of_mem ι (Finset.mem_univ e₁))
        simp [g₂, hno]
      rw [← Finset.sum_subset (Finset.subset_univ S) hzero]
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun e₁ _ => ?_
      have hex : ∃ x : E₁, ι x = ι e₁ := ⟨e₁, rfl⟩
      have hch : Classical.choose hex = e₁ := ι.injective (Classical.choose_spec hex)
      simp only [g₂, dif_pos hex, hch, ht e₁, hh e₁]
    rw [hex_split, hex_g₂, hf₁_ex v]
    dsimp only [β₁]
    ring

private lemma z3Irreducible_of_subgraph {V E₁ E₂ : Type} [Fintype V] [Fintype E₁] [Fintype E₂]
    [DecidableEq V] [DecidableEq E₂]
    (tail₁ head₁ : E₁ → V) (tail₂ head₂ : E₂ → V)
    (ι : E₁ ↪ E₂) (ht : ∀ e, tail₂ (ι e) = tail₁ e) (hh : ∀ e, head₂ (ι e) = head₁ e)
    (hirr : Z3Irreducible tail₂ head₂) :
    Z3Irreducible tail₁ head₁ := by
  intro X hX hconn
  refine hirr X hX ?_
  let ιX : InducedEdge tail₁ head₁ X ↪ InducedEdge tail₂ head₂ X :=
    ⟨fun e => ⟨ι e.1, by rw [ht]; exact e.2.1, by rw [hh]; exact e.2.2⟩,
      fun a b h => Subtype.ext (ι.injective (congrArg Subtype.val h))⟩
  exact z3Connected_mono_edges (inducedTail tail₁ head₁ X) (inducedHead tail₁ head₁ X)
    (inducedTail tail₂ head₂ X) (inducedHead tail₂ head₂ X) ιX
    (fun e => Subtype.ext (ht e.1)) (fun e => Subtype.ext (hh e.1)) hconn

private lemma z3Irreducible_induced {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (S : Finset V) (hirr : Z3Irreducible tail head) :
    Z3Irreducible (inducedTail tail head S) (inducedHead tail head S) := by
  intro Y hY hconn
  let X : Finset V := Y.map (Function.Embedding.subtype _)
  have hXcard : 2 ≤ X.card := by simpa [X] using hY
  have hsub : ∀ v ∈ X, v ∈ S := by
    intro v hv
    rcases Finset.mem_map.mp hv with ⟨u, _, rfl⟩
    exact u.2
  let eV : {u : {v : V // v ∈ S} // u ∈ Y} ≃ {v : V // v ∈ X} :=
    { toFun := fun u => ⟨u.1.1, Finset.mem_map.mpr ⟨u.1, u.2, rfl⟩⟩
      invFun := fun v => ⟨⟨v.1, hsub v.1 v.2⟩, by
        rcases Finset.mem_map.mp v.2 with ⟨u, hu, heq⟩
        have : u = ⟨v.1, hsub v.1 v.2⟩ := Subtype.ext heq
        rwa [← this]⟩
      left_inv := fun u => by ext; rfl
      right_inv := fun v => by ext; rfl }
  let eE : InducedEdge (inducedTail tail head S) (inducedHead tail head S) Y ≃
      InducedEdge tail head X :=
    { toFun := fun e => ⟨e.1.1, Finset.mem_map.mpr ⟨_, e.2.1, rfl⟩,
        Finset.mem_map.mpr ⟨_, e.2.2, rfl⟩⟩
      invFun := fun e => ⟨⟨e.1, hsub _ e.2.1, hsub _ e.2.2⟩,
        by
          rcases Finset.mem_map.mp e.2.1 with ⟨u, hu, heq⟩
          have : u = ⟨tail e.1, hsub _ e.2.1⟩ := Subtype.ext heq
          change ⟨tail e.1, hsub _ e.2.1⟩ ∈ Y
          rwa [← this],
        by
          rcases Finset.mem_map.mp e.2.2 with ⟨u, hu, heq⟩
          have : u = ⟨head e.1, hsub _ e.2.2⟩ := Subtype.ext heq
          change ⟨head e.1, hsub _ e.2.2⟩ ∈ Y
          rwa [← this]⟩
      left_inv := fun e => by ext; rfl
      right_inv := fun e => by ext; rfl }
  exact hirr X hXcard (z3Connected_transport eV eE _ _ _ _ (fun _ => rfl) (fun _ => rfl) hconn)

private lemma delete_edge_has_z3Flow {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (hloop : ∀ e, tail e ≠ head e)
    (hcrit : IsThreeFlowCritical tail head) (e₀ : E) :
    ∃ g : {e : E // e ≠ e₀} → ZMod 3,
      IsZ3Flow (fun e => tail e.1) (fun e => head e.1) g := by
  obtain ⟨f, hf⟩ := hcrit.2.2 e₀
  have hg := z3Flow_of_intFlow _ _ f hf
  let g : {e : E // e ≠ e₀} → ZMod 3 := fun e => (f e : ZMod 3)
  have hgnz : ∀ e, g e ≠ 0 := hg.1
  have hex_other : ∀ v : V, v ≠ tail e₀ → v ≠ head e₀ →
      excess (fun e : {e : E // e ≠ e₀} => tail e.1) (fun e => head e.1) g v = 0 := by
    intro v hvt hvh
    have hmerge : ∀ u : V, (merge tail head e₀ u = v) ↔ (u = v) := by
      intro u
      unfold merge
      by_cases hu : u = head e₀
      · simp [hu, hvt.symm, hvh.symm]
      · simp [hu]
    have h1 := hg.2 v
    rw [excess_eq_sum] at h1 ⊢
    simpa [hmerge] using h1
  let c : ZMod 3 := excess (fun e : {e : E // e ≠ e₀} => tail e.1) (fun e => head e.1) g (head e₀)
  have hex_tail : excess (fun e : {e : E // e ≠ e₀} => tail e.1) (fun e => head e.1) g (tail e₀) = -c := by
    have hsum0 : ∑ v : V, excess (fun e : {e : E // e ≠ e₀} => tail e.1) (fun e => head e.1) g v = 0 :=
      sum_excess_univ _ _ g
    have hsub : ∑ v : V, excess (fun e : {e : E // e ≠ e₀} => tail e.1) (fun e => head e.1) g v =
        excess (fun e : {e : E // e ≠ e₀} => tail e.1) (fun e => head e.1) g (tail e₀) + c := by
      have hpair : ∑ v ∈ ({tail e₀, head e₀} : Finset V),
          excess (fun e : {e : E // e ≠ e₀} => tail e.1) (fun e => head e.1) g v =
          excess (fun e : {e : E // e ≠ e₀} => tail e.1) (fun e => head e.1) g (tail e₀) + c := by
        rw [Finset.sum_pair (hloop e₀)]
      rw [← hpair]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      exact hex_other v hv.1 hv.2
    rw [hsub] at hsum0
    exact eq_neg_of_add_eq_zero_left hsum0
  have hc0 : c = 0 := by
    by_contra hne
    let G : E → ZMod 3 := fun e => if he : e = e₀ then -c else g ⟨e, he⟩
    have hGnz : ∀ e, G e ≠ 0 := by
      intro e
      dsimp only [G]
      split_ifs with he
      · exact neg_ne_zero.mpr hne
      · exact hgnz _
    have hGex : ∀ v, excess tail head G v = 0 := by
      intro v
      rw [excess_eq_sum]
      have hsplit : (∑ e : E, ((if head e = v then G e else 0) - (if tail e = v then G e else 0))) =
          ((if head e₀ = v then -c else 0) - (if tail e₀ = v then -c else 0)) +
          excess (fun e : {e : E // e ≠ e₀} => tail e.1) (fun e => head e.1) g v := by
        rw [excess_eq_sum]
        have h1 := Finset.add_sum_erase Finset.univ
          (fun e : E => (if head e = v then G e else 0) - (if tail e = v then G e else 0))
          (Finset.mem_univ e₀)
        rw [← h1]
        congr 1
        · simp [G]
        · refine Finset.sum_bij (fun e he => ⟨e, (Finset.mem_erase.mp he).1⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun a _ b _ h => congrArg Subtype.val h)
            (fun x _ => ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩, rfl⟩)
            (fun e he => by simp [G, (Finset.mem_erase.mp he).1])
      rw [hsplit]
      by_cases hv1 : v = head e₀
      · subst hv1
        have hne' : tail e₀ ≠ head e₀ := hloop e₀
        simp only [↓reduceIte, hne', sub_zero]
        change -c + c = 0
        ring
      · by_cases hv2 : v = tail e₀
        · subst hv2
          have hne' : head e₀ ≠ tail e₀ := (hloop e₀).symm
          simp only [hne', ↓reduceIte, zero_sub, neg_neg, hex_tail]
          ring
        · simp [Ne.symm hv1, Ne.symm hv2, hex_other v hv2 hv1]
    exact hcrit.2.1 (intFlow_of_z3Flow tail head G ⟨hGnz, hGex⟩)
  refine ⟨g, hgnz, fun v => ?_⟩
  by_cases hv1 : v = head e₀
  · subst hv1; exact hc0
  · by_cases hv2 : v = tail e₀
    · subst hv2; rw [hex_tail, hc0, neg_zero]
    · exact hex_other v hv2 hv1

private lemma z3Irreducible_of_threeFlowCritical {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (hloop : ∀ e, tail e ≠ head e)
    (hcrit : IsThreeFlowCritical tail head) :
    Z3Irreducible tail head := by
  intro X hX hconn
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < X.card)
  let β0 : {x : V // x ∈ X} → ZMod 3 := fun x =>
    if x.1 = u then 1 else if x.1 = v then 2 else 0
  have hβ0_sum : ∑ x : {x : V // x ∈ X}, β0 x = 0 := by
    let xu : {x : V // x ∈ X} := ⟨u, hu⟩
    let xv : {x : V // x ∈ X} := ⟨v, hv⟩
    have hxuv : xu ≠ xv := fun h => huv (congrArg Subtype.val h)
    have hsub : ∑ x : {x : V // x ∈ X}, β0 x = ∑ x ∈ ({xu, xv} : Finset _), β0 x := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      have h1 : x.1 ≠ u := fun h => hx.1 (Subtype.ext h)
      have h2 : x.1 ≠ v := fun h => hx.2 (Subtype.ext h)
      simp [β0, h1, h2]
    rw [hsub, Finset.sum_pair hxuv]
    simp only [β0, xu, xv, ↓reduceIte, huv.symm]
    decide
  obtain ⟨f0, _, hf0_ex⟩ := hconn β0 hβ0_sum
  have hnonempty : Nonempty (InducedEdge tail head X) := by
    by_contra hemp
    have hne : ∀ e : InducedEdge tail head X, False := fun e => hemp ⟨e⟩
    have h1 := hf0_ex ⟨u, hu⟩
    have hfilt1 : Finset.univ.filter (fun e : InducedEdge tail head X =>
        inducedHead tail head X e = ⟨u, hu⟩) = ∅ :=
      Finset.eq_empty_of_forall_notMem fun e _ => hne e
    have hfilt2 : Finset.univ.filter (fun e : InducedEdge tail head X =>
        inducedTail tail head X e = ⟨u, hu⟩) = ∅ :=
      Finset.eq_empty_of_forall_notMem fun e _ => hne e
    simp [excess, hfilt1, hfilt2, β0] at h1
  obtain ⟨e₀⟩ := hnonempty
  obtain ⟨g, hgnz, hgex⟩ := delete_edge_has_z3Flow tail head hloop hcrit e₀.1
  let gExt : E → ZMod 3 := fun e =>
    if h : tail e ∈ X ∧ head e ∈ X then 0
    else g ⟨e, fun heq => h (heq ▸ e₀.2)⟩
  have hgExt_out : ∀ w : V, w ∉ X → excess tail head gExt w = 0 := by
    intro w hw
    have h1 := hgex w
    rw [excess_eq_sum] at h1 ⊢
    have heq : (∑ e : E, ((if head e = w then gExt e else 0) - (if tail e = w then gExt e else 0))) =
        ∑ e : {e : E // e ≠ e₀.1}, ((if head e.1 = w then g e else 0) - (if tail e.1 = w then g e else 0)) := by
      have hterm0 : ((if head e₀.1 = w then gExt e₀.1 else 0) - (if tail e₀.1 = w then gExt e₀.1 else 0)) = 0 := by
        have hh : head e₀.1 ≠ w := fun h => hw (h ▸ e₀.2.2)
        have ht : tail e₀.1 ≠ w := fun h => hw (h ▸ e₀.2.1)
        simp [hh, ht]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₀.1), hterm0, zero_add]
      refine Finset.sum_bij (fun e he => ⟨e, (Finset.mem_erase.mp he).1⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => congrArg Subtype.val h)
        (fun x _ => ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩, rfl⟩)
        (fun e he => ?_)
      by_cases h1w : head e = w
      · have hnot : ¬ (tail e ∈ X ∧ head e ∈ X) := fun h => hw (h1w ▸ h.2)
        have h2w : tail e ≠ w := fun h => hloop e (h.trans h1w.symm)
        simp only [gExt, dif_neg hnot, h1w, h2w, ↓reduceIte]
      · by_cases h2w : tail e = w
        · have hnot : ¬ (tail e ∈ X ∧ head e ∈ X) := fun h => hw (h2w ▸ h.1)
          simp only [gExt, dif_neg hnot, h1w, h2w, ↓reduceIte]
        · simp only [h1w, h2w, ↓reduceIte]
    rw [heq, h1]
  let β : {x : V // x ∈ X} → ZMod 3 := fun x => -excess tail head gExt x.1
  have hβ_sum : ∑ x : {x : V // x ∈ X}, β x = 0 := by
    have hsum_all : ∑ w : V, excess tail head gExt w = 0 := sum_excess_univ tail head gExt
    have hsum_X : ∑ w ∈ X, excess tail head gExt w = 0 := by
      rw [← hsum_all]
      exact Finset.sum_subset (Finset.subset_univ X) (fun w _ hw => hgExt_out w hw)
    have hcoe : (∑ x : {x : V // x ∈ X}, excess tail head gExt x.1) = ∑ w ∈ X, excess tail head gExt w :=
      Finset.sum_coe_sort X (fun w => excess tail head gExt w)
    simp only [β, Finset.sum_neg_distrib, hcoe, hsum_X, neg_zero]
  obtain ⟨fX, hfX_nz, hfX_ex⟩ := hconn β hβ_sum
  let F : E → ZMod 3 := fun e =>
    if h : tail e ∈ X ∧ head e ∈ X then fX ⟨e, h⟩
    else g ⟨e, fun heq => h (heq ▸ e₀.2)⟩
  have hFnz : ∀ e, F e ≠ 0 := by
    intro e
    dsimp only [F]
    split_ifs with h
    · exact hfX_nz _
    · exact hgnz _
  have hFex : ∀ w : V, excess tail head F w = 0 := by
    intro w
    let fIn : E → ZMod 3 := fun e => if h : tail e ∈ X ∧ head e ∈ X then fX ⟨e, h⟩ else 0
    have hF_split : ∀ e, F e = gExt e + fIn e := by
      intro e
      dsimp only [F, gExt, fIn]
      split_ifs <;> simp
    have hex_split : excess tail head F w = excess tail head gExt w + excess tail head fIn w := by
      simp_rw [excess_eq_sum, hF_split]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases h1 : head e = w <;> by_cases h2 : tail e = w <;> (simp only [h1, h2, ↓reduceIte]; ring)
    rw [hex_split]
    by_cases hw : w ∈ X
    · have hin : excess tail head fIn w =
          excess (inducedTail tail head X) (inducedHead tail head X) fX ⟨w, hw⟩ := by
        rw [excess_eq_sum, excess_eq_sum]
        let S : Finset E := Finset.univ.filter (fun e => tail e ∈ X ∧ head e ∈ X)
        have hzero : ∀ e ∈ (Finset.univ : Finset E), e ∉ S →
            ((if head e = w then fIn e else 0) - (if tail e = w then fIn e else 0)) = 0 := by
          intro e _ hnot
          have hcond : ¬ (tail e ∈ X ∧ head e ∈ X) := by simpa [S] using hnot
          simp [fIn, hcond]
        rw [← Finset.sum_subset (Finset.subset_univ S) hzero]
        refine Finset.sum_bij (fun e he => ⟨e, (Finset.mem_filter.mp he).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => congrArg Subtype.val h)
          (fun x _ => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩, rfl⟩)
          (fun e he => ?_)
        have hcond : tail e ∈ X ∧ head e ∈ X := (Finset.mem_filter.mp he).2
        simp only [fIn, dif_pos hcond, inducedTail, inducedHead, Subtype.mk.injEq]
      rw [hin, hfX_ex ⟨w, hw⟩]
      dsimp only [β]
      ring
    · rw [hgExt_out w hw, zero_add, excess_eq_sum]
      refine Finset.sum_eq_zero fun e _ => ?_
      by_cases hcond : tail e ∈ X ∧ head e ∈ X
      · have h1 : head e ≠ w := fun h => hw (h ▸ hcond.2)
        have h2 : tail e ≠ w := fun h => hw (h ▸ hcond.1)
        simp [h1, h2]
      · simp [fIn, hcond]
  exact hcrit.2.1 (intFlow_of_z3Flow tail head F ⟨hFnz, hFex⟩)

private lemma z3Irreducible_no_parallel {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (hloop : ∀ e, tail e ≠ head e) (hirr : Z3Irreducible tail head)
    {e₁ e₂ : E}
    (hpar : (tail e₁ = tail e₂ ∧ head e₁ = head e₂) ∨ (tail e₁ = head e₂ ∧ head e₁ = tail e₂)) :
    e₁ = e₂ := by
  by_contra hne
  let u := tail e₁
  let w := head e₁
  have huw : u ≠ w := hloop e₁
  let X : Finset V := {u, w}
  have hXcard : 2 ≤ X.card := by rw [Finset.card_pair huw]
  have he₁X : tail e₁ ∈ X ∧ head e₁ ∈ X := ⟨by simp [X, u], by simp [X, w]⟩
  have he₂X : tail e₂ ∈ X ∧ head e₂ ∈ X := by
    rcases hpar with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by simp [X, u, ← h1], by simp [X, w, ← h2]⟩
    · exact ⟨by simp [X, w, ← h2], by simp [X, u, ← h1]⟩
  let ι : Fin 2 ↪ InducedEdge tail head X :=
    ⟨fun i => if i = 0 then ⟨e₁, he₁X⟩ else ⟨e₂, he₂X⟩, by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
      · exact False.elim (hne hij)
      · exact False.elim (hne hij.symm)⟩
  let t2 : Fin 2 → {v : V // v ∈ X} := fun i => inducedTail tail head X (ι i)
  let h2 : Fin 2 → {v : V // v ∈ X} := fun i => inducedHead tail head X (ι i)
  have hconn2 : Z3Connected t2 h2 := by
    intro β hβ
    let xu : {v : V // v ∈ X} := ⟨u, by simp [X]⟩
    let xw : {v : V // v ∈ X} := ⟨w, by simp [X]⟩
    have hxuw : xu ≠ xw := fun h => huw (congrArg Subtype.val h)
    have hsum_pair : β xu + β xw = 0 := by
      have huniv : (Finset.univ : Finset {v : V // v ∈ X}) = {xu, xw} := by
        ext x
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        have hx := x.2
        simp only [X, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hx | hx
        · exact Or.inl (Subtype.ext hx)
        · exact Or.inr (Subtype.ext hx)
      rw [← hβ, huniv, Finset.sum_pair hxuw]
    let s0 : ZMod 3 := -1
    let s1 : ZMod 3 := if tail e₂ = u then -1 else 1
    have hs0 : s0 ≠ 0 := by decide
    have hs1 : s1 ≠ 0 := by dsimp [s1]; split_ifs <;> decide
    obtain ⟨x, y, hxnz, hynz, hxy⟩ := z3_two_sum s0 s1 hs0 hs1 (β xu)
    let f : Fin 2 → ZMod 3 := fun i => if i = 0 then x else y
    refine ⟨f, ?_, ?_⟩
    · intro i; fin_cases i <;> simp [f, hxnz, hynz]
    · intro z
      have hex_xu : excess t2 h2 f xu = β xu := by
        rw [excess_eq_sum, Fin.sum_univ_two]
        have ht0 : t2 0 = xu := rfl
        have hh0 : h2 0 = xw := rfl
        rcases hpar with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
        · have ht1 : t2 1 = xu := Subtype.ext hp1.symm
          have hh1 : h2 1 = xw := Subtype.ext hp2.symm
          have hs1_eq : s1 = -1 := by simp [s1, hp1.symm, u]
          rw [ht0, hh0, ht1, hh1]
          simp only [hxuw.symm, ↓reduceIte, f, Fin.one_eq_zero_iff, Nat.succ_ne_self]
          rw [hs1_eq] at hxy
          dsimp only [s0] at hxy
          linear_combination hxy
        · have ht1 : t2 1 = xw := Subtype.ext hp2.symm
          have hh1 : h2 1 = xu := Subtype.ext hp1.symm
          have hs1_eq : s1 = 1 := by simp [s1, hp2.symm, u, w, huw.symm]
          rw [ht0, hh0, ht1, hh1]
          simp only [hxuw.symm, ↓reduceIte, f, Fin.one_eq_zero_iff, Nat.succ_ne_self]
          rw [hs1_eq] at hxy
          dsimp only [s0] at hxy
          linear_combination hxy
      have hz_cases : z = xu ∨ z = xw := by
        have hz := z.2
        simp only [X, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with hz | hz
        · exact Or.inl (Subtype.ext hz)
        · exact Or.inr (Subtype.ext hz)
      rcases hz_cases with rfl | rfl
      · exact hex_xu
      · have hsum_ex : excess t2 h2 f xu + excess t2 h2 f xw = 0 := by
          have h0 := sum_excess_univ t2 h2 f
          have huniv : (Finset.univ : Finset {v : V // v ∈ X}) = {xu, xw} := by
            ext z'
            simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
            have hz' := z'.2
            simp only [X, Finset.mem_insert, Finset.mem_singleton] at hz'
            rcases hz' with hz' | hz'
            · exact Or.inl (Subtype.ext hz')
            · exact Or.inr (Subtype.ext hz')
          rw [huniv, Finset.sum_pair hxuw] at h0
          exact h0
        rw [hex_xu] at hsum_ex
        linear_combination hsum_ex - hsum_pair
  exact hirr X hXcard (z3Connected_mono_edges t2 h2 _ _ ι (fun _ => rfl) (fun _ => rfl) hconn2)

-- ============================================================
-- Section 4: Contraction closure, Z3-reduction, and vertex split
-- ============================================================

private abbrev QuotientEdge {V E Q : Type} (tail head : E → V) (π : V → Q) : Type :=
  {e : E // π (tail e) ≠ π (head e)}

private def fiber {V Q : Type} [Fintype V] [DecidableEq Q] (π : V → Q) (q : Q) : Finset V :=
  Finset.univ.filter (fun v => π v = q)

private lemma z3Connected_of_card_le_one {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (hcard : Fintype.card V ≤ 1) :
    Z3Connected tail head := by
  intro β hβ
  refine ⟨fun _ => 1, fun _ => (by decide : (1 : ZMod 3) ≠ 0), fun v => ?_⟩
  have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hcard
  have hβv : β v = 0 := by
    have huniv : (Finset.univ : Finset V) = {v} := by
      ext u; simp [Subsingleton.elim u v]
    rw [huniv, Finset.sum_singleton] at hβ
    exact hβ
  rw [hβv, excess_eq_sum]
  refine Finset.sum_eq_zero fun e _ => ?_
  simp [Subsingleton.elim (head e) v, Subsingleton.elim (tail e) v]

private lemma contraction_closure_map {V E Q : Type} [Fintype V] [Fintype E] [Fintype Q]
    [DecidableEq V] [DecidableEq E] [DecidableEq Q]
    (tail head : E → V) (π : V → Q)
    (hfib : ∀ q : Q, Z3Connected (inducedTail tail head (fiber π q)) (inducedHead tail head (fiber π q)))
    (hquot : Z3Connected (fun e : QuotientEdge tail head π => π (tail e.1))
      (fun e : QuotientEdge tail head π => π (head e.1))) :
    Z3Connected tail head := by
  intro β hβ
  let βQ : Q → ZMod 3 := fun q => ∑ v ∈ fiber π q, β v
  have hβQ_sum : ∑ q : Q, βQ q = 0 := by
    dsimp only [βQ]
    rw [← hβ]
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) β
  obtain ⟨fQ, hfQ_nz, hfQ_ex⟩ := hquot βQ hβQ_sum
  let fQext : E → ZMod 3 := fun e => if h : π (tail e) ≠ π (head e) then fQ ⟨e, h⟩ else 0
  have hsum_fQext : ∀ q : Q,
      ∑ v ∈ fiber π q, excess tail head fQext v = βQ q := by
    intro q
    rw [sum_excess_subset, ← hfQ_ex q, excess_eq_sum]
    let S : Finset E := Finset.univ.filter (fun e => π (tail e) ≠ π (head e))
    have hzero : ∀ e ∈ (Finset.univ : Finset E), e ∉ S →
        ((if head e ∈ fiber π q then fQext e else 0) -
         (if tail e ∈ fiber π q then fQext e else 0)) = 0 := by
      intro e _ hnot
      have hcond : ¬ (π (tail e) ≠ π (head e)) := by simpa [S] using hnot
      simp only [fQext, dif_neg hcond, ite_self, sub_self]
    rw [← Finset.sum_subset (Finset.subset_univ S) hzero]
    refine Finset.sum_bij (fun e he => ⟨e, (Finset.mem_filter.mp he).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => congrArg Subtype.val h)
      (fun x _ => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩, rfl⟩)
      (fun e he => ?_)
    have hcond : π (tail e) ≠ π (head e) := (Finset.mem_filter.mp he).2
    simp [fQext, hcond, fiber]
  have hfib_sol : ∀ q : Q, ∃ fq : InducedEdge tail head (fiber π q) → ZMod 3,
      (∀ e, fq e ≠ 0) ∧
      ∀ v : {v : V // v ∈ fiber π q},
        excess (inducedTail tail head (fiber π q)) (inducedHead tail head (fiber π q)) fq v =
          β v.1 - excess tail head fQext v.1 := by
    intro q
    refine hfib q (fun v => β v.1 - excess tail head fQext v.1) ?_
    rw [Finset.sum_sub_distrib, Finset.sum_coe_sort (fiber π q) β,
      Finset.sum_coe_sort (fiber π q) (excess tail head fQext), hsum_fQext q]
    exact sub_self _
  choose fq hfq_nz hfq_ex using hfib_sol
  let F : E → ZMod 3 := fun e =>
    if h : π (tail e) ≠ π (head e) then fQ ⟨e, h⟩
    else fq (π (tail e)) ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (not_ne_iff.mp h).symm⟩⟩
  refine ⟨F, ?_, ?_⟩
  · intro e
    dsimp only [F]
    split_ifs with h
    · exact hfQ_nz _
    · exact hfq_nz _ _
  · intro v
    let q := π v
    have hvq : v ∈ fiber π q := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    let fIn : E → ZMod 3 := fun e =>
      if h : π (tail e) = π (head e) then
        fq (π (tail e)) ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.symm⟩⟩
      else 0
    have hF_split : ∀ e, F e = fQext e + fIn e := by
      intro e
      dsimp only [F, fQext, fIn]
      by_cases h : π (tail e) ≠ π (head e)
      · simp [h]
      · have h' : π (tail e) = π (head e) := not_ne_iff.mp h
        simp [h']
    have hex_split : excess tail head F v = excess tail head fQext v + excess tail head fIn v := by
      simp_rw [excess_eq_sum, hF_split]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases h1 : head e = v <;> by_cases h2 : tail e = v <;> (simp only [h1, h2, ↓reduceIte]; ring)
    have hex_in : excess tail head fIn v =
        excess (inducedTail tail head (fiber π q)) (inducedHead tail head (fiber π q))
          (fq q) ⟨v, hvq⟩ := by
      rw [excess_eq_sum, excess_eq_sum]
      let S : Finset E := Finset.univ.filter (fun e => tail e ∈ fiber π q ∧ head e ∈ fiber π q)
      have hzero : ∀ e ∈ (Finset.univ : Finset E), e ∉ S →
          ((if head e = v then fIn e else 0) - (if tail e = v then fIn e else 0)) = 0 := by
        intro e _ hnot
        have hcond : ¬ (tail e ∈ fiber π q ∧ head e ∈ fiber π q) := by simpa [S] using hnot
        by_cases heq : π (tail e) = π (head e)
        · have h1 : head e ≠ v := by
            intro hh
            apply hcond
            refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hh]⟩⟩
            rw [heq, hh]
          have h2 : tail e ≠ v := by
            intro ht
            apply hcond
            refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [ht]⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
            rw [← heq, ht]
          simp [h1, h2]
        · simp [fIn, heq]
      rw [← Finset.sum_subset (Finset.subset_univ S) hzero]
      refine Finset.sum_bij (fun e he => ⟨e, (Finset.mem_filter.mp he).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => congrArg Subtype.val h)
        (fun x _ => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩, rfl⟩)
        (fun e he => ?_)
      have hmem := (Finset.mem_filter.mp he).2
      have htq : π (tail e) = q := (Finset.mem_filter.mp hmem.1).2
      have hhq : π (head e) = q := (Finset.mem_filter.mp hmem.2).2
      have heq : π (tail e) = π (head e) := htq.trans hhq.symm
      have hfIn_val : fIn e = fq q ⟨e, hmem⟩ := by
        simp only [fIn, dif_pos heq]
        generalize_proofs hp1
        revert hp1
        rw [htq]
        intro hp1
        rfl
      simp only [hfIn_val, inducedTail, inducedHead, Subtype.mk.injEq]
    rw [hex_split, hex_in, hfq_ex q ⟨v, hvq⟩]
    ring

private lemma exists_z3_reduction :
    ∀ n : ℕ, ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      (tail head : E → V), Fintype.card V = n → (∀ e, tail e ≠ head e) →
      ∃ (k : ℕ) (π : V → Fin k), Function.Surjective π ∧
        (∀ q : Fin k, Z3Connected (inducedTail tail head (fiber π q))
          (inducedHead tail head (fiber π q))) ∧
        Z3Irreducible (fun e : QuotientEdge tail head π => π (tail e.1))
          (fun e : QuotientEdge tail head π => π (head e.1)) := by
  classical
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V E _ _ _ _ tail head hcard hloop
    by_cases hirr : Z3Irreducible tail head
    · let eV : V ≃ Fin n := Fintype.equivFinOfCardEq hcard
      refine ⟨n, eV, eV.surjective, ?_, ?_⟩
      · intro q
        refine z3Connected_of_card_le_one _ _ ?_
        have hfib : fiber eV q = {eV.symm q} := by
          ext v; simp [fiber, eV.eq_symm_apply.symm]
        rw [Fintype.card_coe, hfib, Finset.card_singleton]
      · intro Y hY hconn
        let X : Finset V := Y.map eV.symm.toEmbedding
        have hXcard : 2 ≤ X.card := by simpa [X] using hY
        let eVX : {u : Fin n // u ∈ Y} ≃ {v : V // v ∈ X} :=
          { toFun := fun u => ⟨eV.symm u.1, Finset.mem_map.mpr ⟨u.1, u.2, rfl⟩⟩
            invFun := fun v => ⟨eV v.1, by
              rcases Finset.mem_map.mp v.2 with ⟨u, hu, heq⟩
              have heq' : eV.symm u = v.1 := heq
              have : eV v.1 = u := by rw [← heq', eV.apply_symm_apply]
              rwa [this]⟩
            left_inv := fun u => Subtype.ext (eV.apply_symm_apply u.1)
            right_inv := fun v => Subtype.ext (eV.symm_apply_apply v.1) }
        let eEX : InducedEdge (fun e : QuotientEdge tail head eV => eV (tail e.1))
            (fun e : QuotientEdge tail head eV => eV (head e.1)) Y ≃ InducedEdge tail head X :=
          { toFun := fun e => ⟨e.1.1,
              Finset.mem_map.mpr ⟨eV (tail e.1.1), e.2.1, eV.symm_apply_apply _⟩,
              Finset.mem_map.mpr ⟨eV (head e.1.1), e.2.2, eV.symm_apply_apply _⟩⟩
            invFun := fun e =>
              ⟨⟨e.1, fun h => hloop e.1 (eV.injective h)⟩,
               by
                 rcases Finset.mem_map.mp e.2.1 with ⟨u, hu, heq⟩
                 have heq' : eV.symm u = tail e.1 := heq
                 have hval : eV (tail e.1) = u := by rw [← heq', eV.apply_symm_apply]
                 change eV (tail e.1) ∈ Y
                 rw [hval]; exact hu,
               by
                 rcases Finset.mem_map.mp e.2.2 with ⟨u, hu, heq⟩
                 have heq' : eV.symm u = head e.1 := heq
                 have hval : eV (head e.1) = u := by rw [← heq', eV.apply_symm_apply]
                 change eV (head e.1) ∈ Y
                 rw [hval]; exact hu⟩
            left_inv := fun e => by ext; rfl
            right_inv := fun e => by ext; rfl }
        refine hirr X hXcard (z3Connected_transport eVX eEX _ _ _ _ ?_ ?_ hconn)
        · intro e; exact Subtype.ext (eV.symm_apply_apply (tail e.1)).symm
        · intro e; exact Subtype.ext (eV.symm_apply_apply (head e.1)).symm
    · unfold Z3Irreducible at hirr
      push Not at hirr
      obtain ⟨X, hXcard, hXconn⟩ := hirr
      have hXne : X.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨x₀, hx₀⟩ := hXne
      let Q₁ : Type := {v : V // v ∉ X ∨ v = x₀}
      let π₁ : V → Q₁ := fun v =>
        if h : v ∈ X then ⟨x₀, Or.inr rfl⟩ else ⟨v, Or.inl h⟩
      have hπ₁_surj : Function.Surjective π₁ := by
        rintro ⟨v, hv | hv⟩
        · exact ⟨v, by simp [π₁, hv]⟩
        · subst hv
          exact ⟨v, by simp [π₁, hx₀]⟩
      have hQ₁_lt : Fintype.card Q₁ < n := by
        rw [← hcard]
        let S : Finset V := Finset.univ.filter (fun v => v ∉ X ∨ v = x₀)
        have hScard : Fintype.card Q₁ = S.card := Fintype.card_subtype _
        rw [hScard]
        have hsub : S ⊂ Finset.univ := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.subset_univ _, fun hEq => ?_⟩
          obtain ⟨u, hu, w, hw, huw⟩ := Finset.one_lt_card.mp (by omega : 1 < X.card)
          have hex : ∃ y ∈ X, y ≠ x₀ := by
            by_cases hux : u = x₀
            · exact ⟨w, hw, fun h => huw (hux.trans h.symm)⟩
            · exact ⟨u, hu, hux⟩
          obtain ⟨y, hyX, hyne⟩ := hex
          have hyS : y ∈ S := by rw [hEq]; exact Finset.mem_univ y
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hyS
          rcases hyS with hnot | heq
          · exact hnot hyX
          · exact hyne heq
        exact Finset.card_lt_card hsub
      let E₁ := QuotientEdge tail head π₁
      let tail₁ : E₁ → Q₁ := fun e => π₁ (tail e.1)
      let head₁ : E₁ → Q₁ := fun e => π₁ (head e.1)
      have hloop₁ : ∀ e : E₁, tail₁ e ≠ head₁ e := fun e => e.2
      obtain ⟨k, π₂, hπ₂_surj, hfib₂, hirr₂⟩ :=
        ih (Fintype.card Q₁) hQ₁_lt Q₁ E₁ tail₁ head₁ rfl hloop₁
      let π : V → Fin k := π₂ ∘ π₁
      refine ⟨k, π, hπ₂_surj.comp hπ₁_surj, ?_, ?_⟩
      · intro q
        let fq : Finset V := fiber π q
        let fq2 : Finset Q₁ := fiber π₂ q
        let π₁r : {v : V // v ∈ fq} → {y : Q₁ // y ∈ fq2} :=
          fun v => ⟨π₁ v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp v.2).2⟩⟩
        refine contraction_closure_map (inducedTail tail head fq) (inducedHead tail head fq) π₁r ?_ ?_
        · intro y
          by_cases hy : y.1.1 = x₀
          · have hfib_eq : ∀ v : {v : V // v ∈ fq}, (v ∈ fiber π₁r y) ↔ (v.1 ∈ X) := by
              intro v
              simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, π₁r, π₁]
              by_cases hvX : v.1 ∈ X
              · simp only [hvX, ↓reduceDIte, iff_true]
                exact Subtype.ext (Subtype.ext hy.symm)
              · simp only [hvX, ↓reduceDIte, iff_false]
                intro hEq
                have hval : v.1 = x₀ := (congrArg (fun a => a.1.1) hEq).trans hy
                exact hvX (hval ▸ hx₀)
            have hXsub : X ⊆ fq := by
              intro v hvX
              have hyq : π₂ y.1 = q := (Finset.mem_filter.mp y.2).2
              have hπ₁v : π₁ v = y.1 := by
                apply Subtype.ext
                simp [π₁, hvX, hy]
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [π, hπ₁v, hyq]⟩
            let eV : {v : V // v ∈ X} ≃ {u : {v : V // v ∈ fq} // u ∈ fiber π₁r y} :=
              { toFun := fun v => ⟨⟨v.1, hXsub v.2⟩, (hfib_eq _).mpr v.2⟩
                invFun := fun u => ⟨u.1.1, (hfib_eq u.1).mp u.2⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
            let eE : InducedEdge tail head X ≃
                InducedEdge (inducedTail tail head fq) (inducedHead tail head fq) (fiber π₁r y) :=
              { toFun := fun e => ⟨⟨e.1, hXsub e.2.1, hXsub e.2.2⟩,
                  (hfib_eq _).mpr e.2.1, (hfib_eq _).mpr e.2.2⟩
                invFun := fun e => ⟨e.1.1, (hfib_eq _).mp e.2.1, (hfib_eq _).mp e.2.2⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
            exact z3Connected_transport eV eE _ _ _ _ (fun _ => rfl) (fun _ => rfl) hXconn
          · refine z3Connected_of_card_le_one _ _ ?_
            have hnotX : y.1.1 ∉ X := by
              rcases y.1.2 with hnot | heq
              · exact hnot
              · exact False.elim (hy heq)
            have hsub : ∀ a b : {u : {v : V // v ∈ fq} // u ∈ fiber π₁r y}, a = b := by
              intro a b
              have ha : π₁ a.1.1 = y.1 := congrArg Subtype.val (Finset.mem_filter.mp a.2).2
              have hb : π₁ b.1.1 = y.1 := congrArg Subtype.val (Finset.mem_filter.mp b.2).2
              have ha' : a.1.1 = y.1.1 := by
                dsimp only [π₁] at ha
                split_ifs at ha with h
                · exact False.elim (hy (congrArg Subtype.val ha).symm)
                · exact congrArg Subtype.val ha
              have hb' : b.1.1 = y.1.1 := by
                dsimp only [π₁] at hb
                split_ifs at hb with h
                · exact False.elim (hy (congrArg Subtype.val hb).symm)
                · exact congrArg Subtype.val hb
              exact Subtype.ext (Subtype.ext (ha'.trans hb'.symm))
            exact Fintype.card_le_one_iff_subsingleton.mpr ⟨hsub⟩
        · let eE : InducedEdge tail₁ head₁ fq2 ≃
              QuotientEdge (inducedTail tail head fq) (inducedHead tail head fq) π₁r :=
            { toFun := fun e =>
                ⟨⟨e.1.1,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp e.2.1).2⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp e.2.2).2⟩⟩,
                 fun h => e.1.2 (congrArg Subtype.val h)⟩
              invFun := fun e =>
                ⟨⟨e.1.1, fun h => e.2 (Subtype.ext h)⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp e.1.2.1).2⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp e.1.2.2).2⟩⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          exact z3Connected_transport (Equiv.refl _) eE _ _ _ _
            (fun _ => rfl) (fun _ => rfl) (hfib₂ q)
      · intro Y hY hconn
        refine hirr₂ Y hY ?_
        let eE : InducedEdge (fun e : QuotientEdge tail head π => π (tail e.1))
            (fun e : QuotientEdge tail head π => π (head e.1)) Y ≃
            InducedEdge (fun e : QuotientEdge tail₁ head₁ π₂ => π₂ (tail₁ e.1))
            (fun e : QuotientEdge tail₁ head₁ π₂ => π₂ (head₁ e.1)) Y :=
          { toFun := fun e =>
              ⟨⟨⟨e.1.1, fun h => e.1.2 (congrArg π₂ h)⟩, e.1.2⟩, e.2.1, e.2.2⟩
            invFun := fun e => ⟨⟨e.1.1.1, e.1.2⟩, e.2.1, e.2.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        exact z3Connected_transport (Equiv.refl _) eE _ _ _ _ (fun _ => rfl) (fun _ => rfl) hconn

private lemma card_edges_quotient_add_fibers {V E Q : Type} [Fintype V] [Fintype E] [Fintype Q]
    [DecidableEq V] [DecidableEq E] [DecidableEq Q]
    (tail head : E → V) (π : V → Q) :
    Fintype.card E = Fintype.card (QuotientEdge tail head π) +
      ∑ q : Q, Fintype.card (InducedEdge tail head (fiber π q)) := by
  classical
  have h1 : Fintype.card (QuotientEdge tail head π) =
      (Finset.univ.filter (fun e : E => π (tail e) ≠ π (head e))).card :=
    Fintype.card_subtype _
  have h2 : ∀ q : Q, Fintype.card (InducedEdge tail head (fiber π q)) =
      (Finset.univ.filter (fun e : E => π (tail e) = q ∧ π (head e) = q)).card := by
    intro q
    rw [Fintype.card_subtype]
    congr 1; ext e; simp [fiber]
  rw [h1]
  simp_rw [h2]
  have hsum : (∑ q : Q, (Finset.univ.filter (fun e : E => π (tail e) = q ∧ π (head e) = q)).card) =
      (Finset.univ.filter (fun e : E => π (tail e) = π (head e))).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun ⟨q, h1, h2⟩ => h1.trans h2.symm, fun h => ⟨π (tail e), rfl, h.symm⟩⟩
    · intro q₁ _ q₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e he1 he2
      have h1 := (Finset.mem_filter.mp he1).2.1
      have h2 := (Finset.mem_filter.mp he2).2.1
      exact hne (h1.symm.trans h2)
  rw [hsum]
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset E)) (p := fun e : E => π (tail e) = π (head e))
  have hneg : (Finset.univ.filter (fun e : E => ¬ π (tail e) = π (head e))).card =
      (Finset.univ.filter (fun e : E => π (tail e) ≠ π (head e))).card := rfl
  rw [hneg] at hpart
  have huniv : (Finset.univ : Finset E).card = Fintype.card E := Finset.card_univ
  omega

-- Vertex splitting (Lemma 3.5)
private abbrev NonZEdge {V E : Type} (tail head : E → V) (z : V) : Type :=
  {e : E // tail e ≠ z ∧ head e ≠ z}

private def splitTail {V E : Type} (tail head : E → V) (z : V)
    (v₁ : {v : V // v ≠ z}) : Option (NonZEdge tail head z) → {v : V // v ≠ z}
  | none => v₁
  | some e => ⟨tail e.1, e.2.1⟩

private def splitHead {V E : Type} (tail head : E → V) (z : V)
    (v₂ : {v : V // v ≠ z}) : Option (NonZEdge tail head z) → {v : V // v ≠ z}
  | none => v₂
  | some e => ⟨head e.1, e.2.2⟩

private lemma vertex_split {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (hloop : ∀ e, tail e ≠ head e) (z : V)
    (e₁ e₂ : E) (he₁₂ : e₁ ≠ e₂)
    (v₁ v₂ : {v : V // v ≠ z})
    (h1 : (tail e₁ = z ∧ head e₁ = v₁.1) ∨ (tail e₁ = v₁.1 ∧ head e₁ = z))
    (h2 : (tail e₂ = z ∧ head e₂ = v₂.1) ∨ (tail e₂ = v₂.1 ∧ head e₂ = z))
    (hother : 2 ≤ (Finset.univ.filter (fun e : E => (tail e = z ∨ head e = z) ∧ e ≠ e₁ ∧ e ≠ e₂)).card)
    (hconn' : Z3Connected (splitTail tail head z v₁) (splitHead tail head z v₂)) :
    Z3Connected tail head := by
  intro β hβ
  let Iother : Finset E := Finset.univ.filter (fun e : E => (tail e = z ∨ head e = z) ∧ e ≠ e₁ ∧ e ≠ e₂)
  have hIother : 2 ≤ Iother.card := hother
  obtain ⟨ea, hea, eb, heb, heab⟩ := Finset.one_lt_card.mp (by omega : 1 < Iother.card)
  have hea_inc : tail ea = z ∨ head ea = z := (Finset.mem_filter.mp hea).2.1
  have heb_inc : tail eb = z ∨ head eb = z := (Finset.mem_filter.mp heb).2.1
  let Irest : Finset E := (Iother.erase ea).erase eb
  let fRest : E → ZMod 3 := fun e => if e ∈ Irest then 1 else 0
  let sgn : E → ZMod 3 := fun e => (if head e = z then (1 : ZMod 3) else 0) - (if tail e = z then 1 else 0)
  have hsgn_nz : ∀ e : E, (tail e = z ∨ head e = z) → sgn e ≠ 0 := by
    intro e he
    rcases he with ht | hh
    · have hhh : head e ≠ z := fun h => hloop e (ht.trans h.symm)
      simp [sgn, ht, hhh]
    · have htt : tail e ≠ z := fun h => hloop e (h.trans hh.symm)
      simp [sgn, htt, hh]
  obtain ⟨xa, xb, hxanz, hxbnz, hsumab⟩ :=
    z3_two_sum (sgn ea) (sgn eb) (hsgn_nz ea hea_inc) (hsgn_nz eb heb_inc)
      (β z - excess tail head fRest z)
  let fInc : E → ZMod 3 := fun e =>
    if e = ea then xa else if e = eb then xb else if e ∈ Irest then 1 else 0
  have hfInc_nz : ∀ e ∈ Iother, fInc e ≠ 0 := by
    intro e he
    dsimp only [fInc]
    by_cases h1e : e = ea
    · rw [if_pos h1e]; exact hxanz
    · by_cases h2e : e = eb
      · rw [if_neg h1e, if_pos h2e]; exact hxbnz
      · have hmem : e ∈ Irest := Finset.mem_erase.mpr ⟨h2e, Finset.mem_erase.mpr ⟨h1e, he⟩⟩
        rw [if_neg h1e, if_neg h2e, if_pos hmem]; decide
  have hfInc_z : excess tail head fInc z = β z := by
    have hsplit : ∀ e : E, fInc e = fRest e + (if e = ea then xa else 0) + (if e = eb then xb else 0) := by
      intro e
      dsimp only [fInc, fRest]
      by_cases h1e : e = ea
      · have hnr : e ∉ Irest := by simp [Irest, h1e]
        have h2e : e ≠ eb := h1e.symm ▸ heab
        rw [if_pos h1e, if_neg hnr, if_pos h1e, if_neg h2e]; ring
      · by_cases h2e : e = eb
        · have hnr : e ∉ Irest := by simp [Irest, h2e]
          rw [if_neg h1e, if_pos h2e, if_neg hnr, if_neg h1e, if_pos h2e]; ring
        · simp only [if_neg h1e, if_neg h2e]; ring
    rw [excess_eq_sum]
    have hrew : (∑ e : E, ((if head e = z then fInc e else 0) - (if tail e = z then fInc e else 0))) =
        excess tail head fRest z + sgn ea * xa + sgn eb * xb := by
      rw [excess_eq_sum]
      have hpoint : ∀ e : E,
          ((if head e = z then fInc e else 0) - (if tail e = z then fInc e else 0)) =
          ((if head e = z then fRest e else 0) - (if tail e = z then fRest e else 0)) +
          (if e = ea then sgn ea * xa else 0) +
          (if e = eb then sgn eb * xb else 0) := by
        intro e
        rw [hsplit e]
        by_cases h1e : e = ea
        · subst h1e
          by_cases hh : head e = z <;> by_cases ht : tail e = z <;>
            (simp only [sgn, heab, hh, ht, ↓reduceIte]; ring)
        · by_cases h2e : e = eb
          · subst h2e
            by_cases hh : head e = z <;> by_cases ht : tail e = z <;>
              (simp only [sgn, h1e, hh, ht, ↓reduceIte]; ring)
          · by_cases hh : head e = z <;> by_cases ht : tail e = z <;> simp [h1e, h2e, hh, ht]
      simp_rw [hpoint]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_ite_eq', if_pos (Finset.mem_univ ea),
        Finset.sum_ite_eq', if_pos (Finset.mem_univ eb)]
    rw [hrew]
    linear_combination hsumab
  let β' : {v : V // v ≠ z} → ZMod 3 := fun v => β v.1 - excess tail head fInc v.1
  have hβ'_sum : ∑ v : {v : V // v ≠ z}, β' v = 0 := by
    have hsum_β : (∑ v : {v : V // v ≠ z}, β v.1) + β z = 0 := by
      rw [← hβ, ← Finset.add_sum_erase Finset.univ β (Finset.mem_univ z), add_comm]
      congr 1
      refine Finset.sum_bij (fun v _ => v.1) (fun v _ => Finset.mem_erase.mpr ⟨v.2, Finset.mem_univ _⟩)
        (fun a _ b _ h => Subtype.ext h)
        (fun v hv => ⟨⟨v, (Finset.mem_erase.mp hv).1⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    have hsum_ex : (∑ v : {v : V // v ≠ z}, excess tail head fInc v.1) + β z = 0 := by
      rw [← hfInc_z, ← sum_excess_univ tail head fInc,
        ← Finset.add_sum_erase Finset.univ (excess tail head fInc) (Finset.mem_univ z), add_comm]
      congr 1
      refine Finset.sum_bij (fun v _ => v.1) (fun v _ => Finset.mem_erase.mpr ⟨v.2, Finset.mem_univ _⟩)
        (fun a _ b _ h => Subtype.ext h)
        (fun v hv => ⟨⟨v, (Finset.mem_erase.mp hv).1⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    simp only [β', Finset.sum_sub_distrib]
    linear_combination hsum_β - hsum_ex
  obtain ⟨f', hf'_nz, hf'_ex⟩ := hconn' β' hβ'_sum
  let c : ZMod 3 := f' none
  have hcnz : c ≠ 0 := hf'_nz none
  let val1 : ZMod 3 := if tail e₁ = z then -c else c
  let val2 : ZMod 3 := if tail e₂ = z then c else -c
  let F : E → ZMod 3 := fun e =>
    if h : tail e ≠ z ∧ head e ≠ z then f' (some ⟨e, h⟩)
    else if e = e₁ then val1
    else if e = e₂ then val2
    else fInc e
  have hFnz : ∀ e, F e ≠ 0 := by
    intro e
    dsimp only [F]
    split_ifs with h h1e h2e
    · exact hf'_nz _
    · dsimp only [val1]; split_ifs <;> simp [hcnz]
    · dsimp only [val2]; split_ifs <;> simp [hcnz]
    · have hinc : tail e = z ∨ head e = z := by
        by_contra hno; push Not at hno; exact h hno
      exact hfInc_nz e (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc, h1e, h2e⟩)
  have he₁_inc : ¬ (tail e₁ ≠ z ∧ head e₁ ≠ z) := by
    rcases h1 with ⟨ht, _⟩ | ⟨_, hh⟩
    · simp [ht]
    · simp [hh]
  have he₂_inc : ¬ (tail e₂ ≠ z ∧ head e₂ ≠ z) := by
    rcases h2 with ⟨ht, _⟩ | ⟨_, hh⟩
    · simp [ht]
    · simp [hh]
  have hfInc_zero_nonI : ∀ e : E, e ∉ Iother → fInc e = 0 := by
    intro e he
    have hnea : e ≠ ea := fun h => he (h ▸ hea)
    have hneb : e ≠ eb := fun h => he (h ▸ heb)
    have hnr : e ∉ Irest := fun h => he (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
    simp [fInc, hnea, hneb, hnr]
  have hF_decomp : ∀ e : E, F e = fInc e +
      (if h : tail e ≠ z ∧ head e ≠ z then f' (some ⟨e, h⟩) else 0) +
      (if e = e₁ then val1 else 0) + (if e = e₂ then val2 else 0) := by
    intro e
    dsimp only [F]
    by_cases h : tail e ≠ z ∧ head e ≠ z
    · have hnotI : e ∉ Iother := by
        intro hmem; rcases (Finset.mem_filter.mp hmem).2.1 with ht | hh
        · exact h.1 ht
        · exact h.2 hh
      have hne1 : e ≠ e₁ := fun heq => he₁_inc (heq ▸ h)
      have hne2 : e ≠ e₂ := fun heq => he₂_inc (heq ▸ h)
      simp [h, hne1, hne2, hfInc_zero_nonI e hnotI]
    · by_cases h1e : e = e₁
      · subst h1e
        have hnotI : e ∉ Iother := by simp [Iother]
        simp [h, he₁₂, hfInc_zero_nonI e hnotI]
      · by_cases h2e : e = e₂
        · subst h2e
          have hnotI : e ∉ Iother := by simp [Iother]
          simp [h, h1e, hfInc_zero_nonI e hnotI]
        · simp [h, h1e, h2e]
  have he1_contrib : ∀ v : V,
      ((if head e₁ = v then val1 else 0) - (if tail e₁ = v then val1 else 0)) =
      (if v = z then c else 0) - (if v = v₁.1 then c else 0) := by
    intro v
    rcases h1 with ⟨ht, hh⟩ | ⟨ht, hh⟩
    · have hval : val1 = -c := by simp [val1, ht]
      rw [ht, hh, hval]
      by_cases hvz : v = z
      · subst hvz; simp [v₁.2, v₁.2.symm]
      · by_cases hv1 : v = v₁.1
        · subst hv1; simp [hvz, Ne.symm hvz]
        · simp [hvz, hv1, Ne.symm hvz, Ne.symm hv1]
    · have hval : val1 = c := by simp [val1, ht, v₁.2]
      rw [ht, hh, hval]
      by_cases hvz : v = z
      · subst hvz; simp [v₁.2, v₁.2.symm]
      · by_cases hv1 : v = v₁.1
        · subst hv1; simp [hvz, Ne.symm hvz]
        · simp [hvz, hv1, Ne.symm hvz, Ne.symm hv1]
  have he2_contrib : ∀ v : V,
      ((if head e₂ = v then val2 else 0) - (if tail e₂ = v then val2 else 0)) =
      (if v = v₂.1 then c else 0) - (if v = z then c else 0) := by
    intro v
    rcases h2 with ⟨ht, hh⟩ | ⟨ht, hh⟩
    · have hval : val2 = c := by simp [val2, ht]
      rw [ht, hh, hval]
      by_cases hvz : v = z
      · subst hvz; simp [v₂.2, v₂.2.symm]
      · by_cases hv2 : v = v₂.1
        · subst hv2; simp [hvz, Ne.symm hvz]
        · simp [hvz, hv2, Ne.symm hvz, Ne.symm hv2]
    · have hval : val2 = -c := by simp [val2, ht, v₂.2]
      rw [ht, hh, hval]
      by_cases hvz : v = z
      · subst hvz; simp [v₂.2, v₂.2.symm]
      · by_cases hv2 : v = v₂.1
        · subst hv2; simp [hvz, Ne.symm hvz]
        · simp [hvz, hv2, Ne.symm hvz, Ne.symm hv2]
  refine ⟨F, hFnz, fun v => ?_⟩
  let fNonZ : E → ZMod 3 := fun e => if h : tail e ≠ z ∧ head e ≠ z then f' (some ⟨e, h⟩) else 0
  have hex_F : excess tail head F v = excess tail head fInc v + excess tail head fNonZ v +
      ((if v = z then c else 0) - (if v = v₁.1 then c else 0)) +
      ((if v = v₂.1 then c else 0) - (if v = z then c else 0)) := by
    rw [excess_eq_sum, excess_eq_sum, excess_eq_sum]
    rw [← he1_contrib v, ← he2_contrib v]
    have hpoint : ∀ e : E,
        ((if head e = v then F e else 0) - (if tail e = v then F e else 0)) =
        ((if head e = v then fInc e else 0) - (if tail e = v then fInc e else 0)) +
        ((if head e = v then fNonZ e else 0) - (if tail e = v then fNonZ e else 0)) +
        (if e = e₁ then ((if head e₁ = v then val1 else 0) - (if tail e₁ = v then val1 else 0)) else 0) +
        (if e = e₂ then ((if head e₂ = v then val2 else 0) - (if tail e₂ = v then val2 else 0)) else 0) := by
      intro e
      have hfd : F e = fInc e + fNonZ e + (if e = e₁ then val1 else 0) + (if e = e₂ then val2 else 0) :=
        hF_decomp e
      rw [hfd]
      by_cases h1e : e = e₁
      · subst h1e
        by_cases hh : head e = v <;> by_cases ht : tail e = v <;> (simp [he₁₂, hh, ht]; try ring)
      · by_cases h2e : e = e₂
        · subst h2e
          by_cases hh : head e = v <;> by_cases ht : tail e = v <;> (simp [h1e, hh, ht]; try ring)
        · by_cases hh : head e = v <;> by_cases ht : tail e = v <;> (simp [h1e, h2e, hh, ht]; try ring)
    simp_rw [hpoint]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq', if_pos (Finset.mem_univ e₁),
      Finset.sum_ite_eq', if_pos (Finset.mem_univ e₂)]
  rw [hex_F]
  by_cases hvz : v = z
  · subst hvz
    have hnz0 : excess tail head fNonZ v = 0 := by
      rw [excess_eq_sum]
      refine Finset.sum_eq_zero fun e _ => ?_
      by_cases h : tail e ≠ v ∧ head e ≠ v
      · simp [h.1, h.2]
      · simp [fNonZ, h]
    rw [hfInc_z, hnz0]
    simp [v₁.2.symm, v₂.2.symm]
  · have hnonz_eq : excess tail head fNonZ v +
        ((if v = v₂.1 then c else 0) - (if v = v₁.1 then c else 0)) =
        excess (splitTail tail head z v₁) (splitHead tail head z v₂) f' ⟨v, hvz⟩ := by
      rw [excess_eq_sum, excess_eq_sum, Fintype.sum_option]
      have hnone : ((if splitHead tail head z v₂ none = ⟨v, hvz⟩ then f' none else 0) -
          (if splitTail tail head z v₁ none = ⟨v, hvz⟩ then f' none else 0)) =
          ((if v = v₂.1 then c else 0) - (if v = v₁.1 then c else 0)) := by
        simp [splitHead, splitTail, Subtype.ext_iff, c, eq_comm]
      rw [hnone, add_comm]
      congr 1
      let S : Finset E := Finset.univ.filter (fun e => tail e ≠ z ∧ head e ≠ z)
      have hzero : ∀ e ∈ (Finset.univ : Finset E), e ∉ S →
          ((if head e = v then fNonZ e else 0) - (if tail e = v then fNonZ e else 0)) = 0 := by
        intro e _ hnot
        have hcond : ¬ (tail e ≠ z ∧ head e ≠ z) := by simpa [S] using hnot
        simp [fNonZ, hcond]
      rw [← Finset.sum_subset (Finset.subset_univ S) hzero]
      refine Finset.sum_bij (fun e he => ⟨e, (Finset.mem_filter.mp he).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => congrArg Subtype.val h)
        (fun x _ => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩, rfl⟩)
        (fun e he => ?_)
      have hcond : tail e ≠ z ∧ head e ≠ z := (Finset.mem_filter.mp he).2
      simp [fNonZ, hcond, splitHead, splitTail, Subtype.ext_iff]
    have hex_f' := hf'_ex ⟨v, hvz⟩
    simp only [hvz, ↓reduceIte, zero_sub, sub_zero]
    have hcalc : excess tail head fInc v + excess tail head fNonZ v +
        -(if v = v₁.1 then c else 0) + (if v = v₂.1 then c else 0) =
        excess tail head fInc v + (excess tail head fNonZ v +
          ((if v = v₂.1 then c else 0) - (if v = v₁.1 then c else 0))) := by ring
    rw [hcalc, hnonz_eq, hex_f']
    dsimp only [β']
    ring

-- ============================================================
-- Section 5: Simple graph helpers, W4 obstruction, and C4 Turan bounds
-- ============================================================

private def isSimple {V E : Type} (tail head : E → V) : Prop :=
  ∀ e₁ e₂ : E,
    (tail e₁ = tail e₂ ∧ head e₁ = head e₂) ∨ (tail e₁ = head e₂ ∧ head e₁ = tail e₂) →
    e₁ = e₂

private def incEdges {V E : Type} [Fintype E] [DecidableEq V] (tail head : E → V) (v : V) : Finset E :=
  Finset.univ.filter (fun e => tail e = v ∨ head e = v)

private def deg {V E : Type} [Fintype E] [DecidableEq V] (tail head : E → V) (v : V) : ℕ :=
  (incEdges tail head v).card

private lemma sum_deg_eq_two_mul_card {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (hloop : ∀ e, tail e ≠ head e) :
    ∑ v : V, deg tail head v = 2 * Fintype.card E := by
  classical
  have hdisj : ∀ v : V, deg tail head v =
      (Finset.univ.filter (fun e : E => tail e = v)).card +
      (Finset.univ.filter (fun e : E => head e = v)).card := by
    intro v
    unfold deg incEdges
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext e; simp [Finset.mem_union]
    · rw [Finset.disjoint_left]
      intro e he1 he2
      exact hloop e ((Finset.mem_filter.mp he1).2.trans (Finset.mem_filter.mp he2).2.symm)
  simp_rw [hdisj, Finset.sum_add_distrib]
  have ht : ∑ v : V, (Finset.univ.filter (fun e : E => tail e = v)).card = Fintype.card E := by
    simpa [Finset.card_univ] using
      Finset.sum_card_fiberwise_eq_card_filter (s := (Finset.univ : Finset E))
        (t := (Finset.univ : Finset V)) (g := tail)
  have hh : ∑ v : V, (Finset.univ.filter (fun e : E => head e = v)).card = Fintype.card E := by
    simpa [Finset.card_univ] using
      Finset.sum_card_fiberwise_eq_card_filter (s := (Finset.univ : Finset E))
        (t := (Finset.univ : Finset V)) (g := head)
  rw [ht, hh]; omega

private def mAdj {V E : Type} (tail head : E → V) (u w : V) : Prop :=
  ∃ e : E, (tail e = u ∧ head e = w) ∨ (tail e = w ∧ head e = u)

private lemma mAdj_symm {V E : Type} {tail head : E → V} {u w : V}
    (h : mAdj tail head u w) : mAdj tail head w u := by
  rcases h with ⟨e, h1 | h2⟩
  · exact ⟨e, Or.inr h1⟩
  · exact ⟨e, Or.inl h2⟩

private lemma mAdj_irrefl {V E : Type} {tail head : E → V} (hloop : ∀ e, tail e ≠ head e)
    (v : V) : ¬ mAdj tail head v v := by
  rintro ⟨e, ⟨ht, hh⟩ | ⟨ht, hh⟩⟩ <;> exact hloop e (ht.trans hh.symm)

private def nbrs {V : Type} [Fintype V] (R : V → V → Prop) [DecidableRel R] (v : V) : Finset V :=
  Finset.univ.filter (fun u => R v u)

private lemma card_nbrs_eq_deg {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (hloop : ∀ e, tail e ≠ head e) (hsimp : isSimple tail head)
    [DecidableRel (mAdj tail head)] (v : V) :
    (nbrs (mAdj tail head) v).card = deg tail head v := by
  unfold nbrs deg incEdges
  symm
  refine Finset.card_bij (fun e _ => if tail e = v then head e else tail e) ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    rcases he with ht | hh
    · simp only [ht, ↓reduceIte]; exact ⟨e, Or.inl ⟨ht, rfl⟩⟩
    · have hne : tail e ≠ v := fun h => hloop e (h.trans hh.symm)
      simp only [hne, ↓reduceIte]; exact ⟨e, Or.inr ⟨rfl, hh⟩⟩
  · intro e₁ he₁ e₂ he₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
    rcases he₁ with ht₁ | hh₁ <;> rcases he₂ with ht₂ | hh₂
    · simp only [ht₁, ht₂, ↓reduceIte] at heq
      exact hsimp e₁ e₂ (Or.inl ⟨ht₁.trans ht₂.symm, heq⟩)
    · have hne₂ : tail e₂ ≠ v := fun h => hloop e₂ (h.trans hh₂.symm)
      simp only [ht₁, hne₂, ↓reduceIte] at heq
      exact hsimp e₁ e₂ (Or.inr ⟨ht₁.trans hh₂.symm, heq⟩)
    · have hne₁ : tail e₁ ≠ v := fun h => hloop e₁ (h.trans hh₁.symm)
      simp only [hne₁, ht₂, ↓reduceIte] at heq
      exact hsimp e₁ e₂ (Or.inr ⟨heq, hh₁.trans ht₂.symm⟩)
    · have hne₁ : tail e₁ ≠ v := fun h => hloop e₁ (h.trans hh₁.symm)
      have hne₂ : tail e₂ ≠ v := fun h => hloop e₂ (h.trans hh₂.symm)
      simp only [hne₁, hne₂, ↓reduceIte] at heq
      exact hsimp e₁ e₂ (Or.inl ⟨heq, hh₁.trans hh₂.symm⟩)
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    rcases hu with ⟨e, ⟨ht, hh⟩ | ⟨ht, hh⟩⟩
    · exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ht⟩, by simp [ht, hh]⟩
    · have hne : tail e ≠ v := fun h => hloop e (h.trans hh.symm)
      exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hh⟩, by rw [if_neg hne, ht]⟩

private lemma deg_le_card_sub_one {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (hloop : ∀ e, tail e ≠ head e) (hsimp : isSimple tail head) (v : V) :
    deg tail head v ≤ Fintype.card V - 1 := by
  classical
  rw [← card_nbrs_eq_deg tail head hloop hsimp v]
  have hsub : nbrs (mAdj tail head) v ⊆ Finset.univ.erase v := by
    intro u hu
    simp only [nbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    exact Finset.mem_erase.mpr ⟨fun h => mAdj_irrefl hloop v (h ▸ hu), Finset.mem_univ u⟩
  exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ])

private lemma card_edges_erase_vertex {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (z : V) :
    Fintype.card (InducedEdge tail head (Finset.univ.erase z)) + deg tail head z = Fintype.card E := by
  classical
  rw [Fintype.card_subtype]
  unfold deg incEdges
  have h1 : (Finset.univ.filter (fun e : E => tail e ∈ Finset.univ.erase z ∧ head e ∈ Finset.univ.erase z)) =
      Finset.univ.filter (fun e : E => ¬ (tail e = z ∨ head e = z)) := by
    ext e; simp [not_or]
  rw [h1, add_comm]
  simpa [Finset.card_univ] using
    Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset E))
      (p := fun e : E => tail e = z ∨ head e = z)

-- W4 (wheel on 5 vertices) is Z3-connected
private lemma w4_solve (b1 b2 b3 b4 : ZMod 3) :
    ∃ r1 r2 r3 r4 : ZMod 3,
      r1 ≠ 0 ∧ r2 ≠ 0 ∧ r3 ≠ 0 ∧ r4 ≠ 0 ∧
      b1 + r1 - r4 ≠ 0 ∧ b2 + r2 - r1 ≠ 0 ∧ b3 + r3 - r2 ≠ 0 ∧ b4 + r4 - r3 ≠ 0 := by
  revert b1 b2 b3 b4
  decide

private lemma no_w4_of_z3Irreducible {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (hloop : ∀ e, tail e ≠ head e) (hirr : Z3Irreducible tail head)
    {c a₁ a₂ a₃ a₄ : V}
    (hc1 : c ≠ a₁) (hc2 : c ≠ a₂) (hc3 : c ≠ a₃) (hc4 : c ≠ a₄)
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h14 : a₁ ≠ a₄)
    (h23 : a₂ ≠ a₃) (h24 : a₂ ≠ a₄) (h34 : a₃ ≠ a₄)
    (hs1 : mAdj tail head c a₁) (hs2 : mAdj tail head c a₂)
    (hs3 : mAdj tail head c a₃) (hs4 : mAdj tail head c a₄)
    (hr1 : mAdj tail head a₁ a₂) (hr2 : mAdj tail head a₂ a₃)
    (hr3 : mAdj tail head a₃ a₄) (hr4 : mAdj tail head a₄ a₁) :
    False := by
  let X : Finset V := {c, a₁, a₂, a₃, a₄}
  have hXcard : X.card = 5 := by
    simp [X, hc1, hc2, hc3, hc4, h12, h13, h14, h23, h24, h34]
  let idx : Fin 5 → V
    | ⟨0, _⟩ => c
    | ⟨1, _⟩ => a₁
    | ⟨2, _⟩ => a₂
    | ⟨3, _⟩ => a₃
    | ⟨4, _⟩ => a₄
  have hidx_inj : Function.Injective idx := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [idx] at hij ⊢ <;>
      first | exact absurd hij hc1 | exact absurd hij.symm hc1
            | exact absurd hij hc2 | exact absurd hij.symm hc2
            | exact absurd hij hc3 | exact absurd hij.symm hc3
            | exact absurd hij hc4 | exact absurd hij.symm hc4
            | exact absurd hij h12 | exact absurd hij.symm h12
            | exact absurd hij h13 | exact absurd hij.symm h13
            | exact absurd hij h14 | exact absurd hij.symm h14
            | exact absurd hij h23 | exact absurd hij.symm h23
            | exact absurd hij h24 | exact absurd hij.symm h24
            | exact absurd hij h34 | exact absurd hij.symm h34
  have hidx_mem : ∀ i : Fin 5, idx i ∈ X := by
    intro i; fin_cases i <;> simp [idx, X]
  rcases hs1 with ⟨es1, hes1⟩
  rcases hs2 with ⟨es2, hes2⟩
  rcases hs3 with ⟨es3, hes3⟩
  rcases hs4 with ⟨es4, hes4⟩
  rcases hr1 with ⟨er1, her1⟩
  rcases hr2 with ⟨er2, her2⟩
  rcases hr3 with ⟨er3, her3⟩
  rcases hr4 with ⟨er4, her4⟩
  let wEdge : Fin 8 → E
    | ⟨0, _⟩ => es1
    | ⟨1, _⟩ => es2
    | ⟨2, _⟩ => es3
    | ⟨3, _⟩ => es4
    | ⟨4, _⟩ => er1
    | ⟨5, _⟩ => er2
    | ⟨6, _⟩ => er3
    | ⟨7, _⟩ => er4
  let wSrc : Fin 8 → Fin 5
    | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 0 | ⟨3, _⟩ => 0
    | ⟨4, _⟩ => 1 | ⟨5, _⟩ => 2 | ⟨6, _⟩ => 3 | ⟨7, _⟩ => 4
  let wDst : Fin 8 → Fin 5
    | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 3 | ⟨3, _⟩ => 4
    | ⟨4, _⟩ => 2 | ⟨5, _⟩ => 3 | ⟨6, _⟩ => 4 | ⟨7, _⟩ => 1
  have hw_end : ∀ k : Fin 8,
      (tail (wEdge k) = idx (wSrc k) ∧ head (wEdge k) = idx (wDst k)) ∨
      (tail (wEdge k) = idx (wDst k) ∧ head (wEdge k) = idx (wSrc k)) := by
    intro k; fin_cases k <;> simpa [wEdge, wSrc, wDst, idx] using
      (by first | exact hes1 | exact hes2 | exact hes3 | exact hes4
                | exact her1 | exact her2 | exact her3 | exact her4)
  have hw_inj : Function.Injective wEdge := by
    intro i j hij
    have hpi := hw_end i
    have hpj := hw_end j
    rw [hij] at hpi
    have hpair : (wSrc i = wSrc j ∧ wDst i = wDst j) ∨ (wSrc i = wDst j ∧ wDst i = wSrc j) := by
      rcases hpi with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hpj with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact Or.inl ⟨hidx_inj (h1.symm.trans h3), hidx_inj (h2.symm.trans h4)⟩
      · exact Or.inr ⟨hidx_inj (h1.symm.trans h3), hidx_inj (h2.symm.trans h4)⟩
      · exact Or.inr ⟨hidx_inj (h2.symm.trans h4), hidx_inj (h1.symm.trans h3)⟩
      · exact Or.inl ⟨hidx_inj (h2.symm.trans h4), hidx_inj (h1.symm.trans h3)⟩
    fin_cases i <;> fin_cases j <;> simp [wSrc, wDst] at hpair ⊢
  have hw_mem : ∀ k : Fin 8, tail (wEdge k) ∈ X ∧ head (wEdge k) ∈ X := by
    intro k
    rcases hw_end k with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1 ▸ hidx_mem _, h2 ▸ hidx_mem _⟩
    · exact ⟨h1 ▸ hidx_mem _, h2 ▸ hidx_mem _⟩
  let ι : Fin 8 ↪ InducedEdge tail head X :=
    ⟨fun k => ⟨wEdge k, hw_mem k⟩, fun i j h => hw_inj (congrArg Subtype.val h)⟩
  let tW : Fin 8 → {v : V // v ∈ X} := fun k => inducedTail tail head X (ι k)
  let hW : Fin 8 → {v : V // v ∈ X} := fun k => inducedHead tail head X (ι k)
  have hW_conn : Z3Connected tW hW := by
    intro β hβ
    let b : Fin 5 → ZMod 3 := fun i => β ⟨idx i, hidx_mem i⟩
    have hb_sum : b 0 + b 1 + b 2 + b 3 + b 4 = 0 := by
      let e5 : Fin 5 ≃ {v : V // v ∈ X} :=
        Equiv.ofBijective (fun i => ⟨idx i, hidx_mem i⟩)
          ((Fintype.bijective_iff_injective_and_card _).mpr
            ⟨fun i j h => hidx_inj (congrArg Subtype.val h), by simp [Fintype.card_coe, hXcard]⟩)
      have h0 : ∑ i : Fin 5, b i = 0 := by
        rw [← hβ]
        exact Fintype.sum_equiv e5 _ _ (fun _ => by simp only [b, e5, Equiv.ofBijective_apply])
      rw [Fin.sum_univ_five] at h0
      exact h0
    obtain ⟨r1, r2, r3, r4, hr1nz, hr2nz, hr3nz, hr4nz, hs1nz, hs2nz, hs3nz, hs4nz⟩ :=
      w4_solve (b 1) (b 2) (b 3) (b 4)
    let raw : Fin 8 → ZMod 3
      | ⟨0, _⟩ => b 1 + r1 - r4
      | ⟨1, _⟩ => b 2 + r2 - r1
      | ⟨2, _⟩ => b 3 + r3 - r2
      | ⟨3, _⟩ => b 4 + r4 - r3
      | ⟨4, _⟩ => r1
      | ⟨5, _⟩ => r2
      | ⟨6, _⟩ => r3
      | ⟨7, _⟩ => r4
    let f : Fin 8 → ZMod 3 := fun k =>
      if tail (wEdge k) = idx (wSrc k) then raw k else -raw k
    have hfnz : ∀ k : Fin 8, f k ≠ 0 := by
      intro k
      have hraw : raw k ≠ 0 := by
        fin_cases k <;> simp [raw, hs1nz, hs2nz, hs3nz, hs4nz, hr1nz, hr2nz, hr3nz, hr4nz]
      dsimp only [f]
      split_ifs
      · exact hraw
      · exact neg_ne_zero.mpr hraw
    refine ⟨f, hfnz, fun x => ?_⟩
    have hx_ex : ∃ i : Fin 5, x = ⟨idx i, hidx_mem i⟩ := by
      have hx := x.2
      simp only [X, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx | hx | hx | hx | hx
      · exact ⟨0, Subtype.ext hx⟩
      · exact ⟨1, Subtype.ext hx⟩
      · exact ⟨2, Subtype.ext hx⟩
      · exact ⟨3, Subtype.ext hx⟩
      · exact ⟨4, Subtype.ext hx⟩
    obtain ⟨i, rfl⟩ := hx_ex
    have hterm : ∀ k : Fin 8,
        ((if hW k = ⟨idx i, hidx_mem i⟩ then f k else 0) -
         (if tW k = ⟨idx i, hidx_mem i⟩ then f k else 0)) =
        ((if wDst k = i then raw k else 0) - (if wSrc k = i then raw k else 0)) := by
      intro k
      have heq_t : (tW k = ⟨idx i, hidx_mem i⟩) ↔ (tail (wEdge k) = idx i) := Subtype.ext_iff
      have heq_h : (hW k = ⟨idx i, hidx_mem i⟩) ↔ (head (wEdge k) = idx i) := Subtype.ext_iff
      simp_rw [heq_t, heq_h]
      rcases hw_end k with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hfval : f k = raw k := by simp [f, h1]
        rw [hfval, h1, h2]; simp_rw [hidx_inj.eq_iff]
      · have hne : tail (wEdge k) ≠ idx (wSrc k) := fun h => hloop (wEdge k) (h.trans h2.symm)
        have hfval : f k = -raw k := by simp [f, hne]
        rw [hfval, h1, h2]; simp_rw [hidx_inj.eq_iff]
        by_cases hA : wSrc k = i <;> by_cases hB : wDst k = i <;> simp [hA, hB]
    rw [excess_eq_sum]
    simp_rw [hterm]
    rw [Fin.sum_univ_eight]
    change _ = b i
    fin_cases i
    · dsimp only [wSrc, wDst, raw]; simp [Fin.ext_iff]; linear_combination -hb_sum
    · dsimp only [wSrc, wDst, raw]; simp [Fin.ext_iff]; ring
    · dsimp only [wSrc, wDst, raw]; simp [Fin.ext_iff]
    · dsimp only [wSrc, wDst, raw]; simp [Fin.ext_iff]
    · dsimp only [wSrc, wDst, raw]; simp [Fin.ext_iff]
  exact hirr X (by omega) (z3Connected_mono_edges tW hW _ _ ι (fun _ => rfl) (fun _ => rfl) hW_conn)

-- C4 Turan bounds for n = 4, 5, 6 on arbitrary symmetric irreflexive relations
private def HasC4 {V : Type} (R : V → V → Prop) : Prop :=
  ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    R a b ∧ R b c ∧ R c d ∧ R d a

private lemma hasC4_of_two_common_nbrs {V : Type} {R : V → V → Prop} (hsym : ∀ {a b}, R a b → R b a)
    (hirr : ∀ a, ¬ R a a) {u w x y : V} (huw : u ≠ w) (hxy : x ≠ y)
    (hux : R u x) (hwx : R w x) (huy : R u y) (hwy : R w y) :
    HasC4 R := by
  have h1 : u ≠ x := fun h => hirr u (h ▸ hux)
  have h2 : u ≠ y := fun h => hirr u (h ▸ huy)
  have h3 : x ≠ w := fun h => hirr w (h ▸ hwx)
  have h4 : w ≠ y := fun h => hirr w (h ▸ hwy)
  exact ⟨u, x, w, y, h1, huw, h2, h3, hxy, h4, hux, hsym hwx, hwy, hsym huy⟩

private lemma hasC4_of_card_four {V : Type} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R] (hsym : ∀ {a b}, R a b → R b a) (hirr : ∀ a, ¬ R a a)
    (hcard : Fintype.card V = 4) (hsum : 10 ≤ ∑ v : V, (nbrs R v).card) :
    HasC4 R := by
  have hdeg_le : ∀ v : V, (nbrs R v).card ≤ 3 := by
    intro v
    have hsub : nbrs R v ⊆ Finset.univ.erase v := by
      intro u hu
      exact Finset.mem_erase.mpr ⟨fun h => hirr v (h ▸ (Finset.mem_filter.mp hu).2), Finset.mem_univ _⟩
    exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard])
  by_cases hfull : ∀ u w : V, u ≠ w → R u w
  · let e : Fin 4 ≃ V := (Fintype.equivFinOfCardEq hcard).symm
    exact ⟨e 0, e 1, e 2, e 3,
      fun h => by have := e.injective h; omega,
      fun h => by have := e.injective h; omega,
      fun h => by have := e.injective h; omega,
      fun h => by have := e.injective h; omega,
      fun h => by have := e.injective h; omega,
      fun h => by have := e.injective h; omega,
      hfull _ _ (fun h => by have := e.injective h; omega),
      hfull _ _ (fun h => by have := e.injective h; omega),
      hfull _ _ (fun h => by have := e.injective h; omega),
      hfull _ _ (fun h => by have := e.injective h; omega)⟩
  · push Not at hfull
    obtain ⟨a, c, hac, hnac⟩ := hfull
    have hrest_card : ((Finset.univ.erase a).erase c).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hac.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
    obtain ⟨b, hb, d, hd, hbd⟩ := Finset.one_lt_card.mp (by omega : 1 < ((Finset.univ.erase a).erase c).card)
    have hba : b ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
    have hbc : b ≠ c := (Finset.mem_erase.mp hb).1
    have hda : d ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).1
    have hdc : d ≠ c := (Finset.mem_erase.mp hd).1
    have ha_le : (nbrs R a).card ≤ 2 := by
      have hsub : nbrs R a ⊆ (Finset.univ.erase a).erase c := by
        intro u hu
        have hRu : R a u := (Finset.mem_filter.mp hu).2
        refine Finset.mem_erase.mpr ⟨fun h => hnac (h ▸ hRu),
          Finset.mem_erase.mpr ⟨fun h => hirr a (h ▸ hRu), Finset.mem_univ _⟩⟩
      exact (Finset.card_le_card hsub).trans (by omega)
    have hc_le : (nbrs R c).card ≤ 2 := by
      have hsub : nbrs R c ⊆ (Finset.univ.erase a).erase c := by
        intro u hu
        have hRu : R c u := (Finset.mem_filter.mp hu).2
        refine Finset.mem_erase.mpr ⟨fun h => hirr c (h ▸ hRu),
          Finset.mem_erase.mpr ⟨fun h => hnac (hsym (h ▸ hRu)), Finset.mem_univ _⟩⟩
      exact (Finset.card_le_card hsub).trans (by omega)
    have huniv : (Finset.univ : Finset V) = {a, c, b, d} := by
      have hsub : ({a, c, b, d} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
      have h4 : ({a, c, b, d} : Finset V).card = 4 := by
        simp [hac, hba.symm, hda.symm, hbc.symm, hdc.symm, hbd]
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_univ, hcard, h4])).symm
    have hsum4 : ∑ v : V, (nbrs R v).card =
        (nbrs R a).card + (nbrs R c).card + (nbrs R b).card + (nbrs R d).card := by
      rw [huniv]
      simp [hac, hba.symm, hda.symm, hbc.symm, hdc.symm, hbd, add_assoc]
    have ha_eq : (nbrs R a).card = 2 := by
      have := hdeg_le b; have := hdeg_le d; omega
    have hc_eq : (nbrs R c).card = 2 := by
      have := hdeg_le b; have := hdeg_le d; omega
    have ha_set : nbrs R a = (Finset.univ.erase a).erase c := by
      refine Finset.eq_of_subset_of_card_le (fun u hu => ?_) (by omega)
      have hRu : R a u := (Finset.mem_filter.mp hu).2
      exact Finset.mem_erase.mpr ⟨fun h => hnac (h ▸ hRu),
        Finset.mem_erase.mpr ⟨fun h => hirr a (h ▸ hRu), Finset.mem_univ _⟩⟩
    have hc_set : nbrs R c = (Finset.univ.erase a).erase c := by
      refine Finset.eq_of_subset_of_card_le (fun u hu => ?_) (by omega)
      have hRu : R c u := (Finset.mem_filter.mp hu).2
      exact Finset.mem_erase.mpr ⟨fun h => hirr c (h ▸ hRu),
        Finset.mem_erase.mpr ⟨fun h => hnac (hsym (h ▸ hRu)), Finset.mem_univ _⟩⟩
    have hab : R a b := (Finset.mem_filter.mp (ha_set ▸ hb)).2
    have had : R a d := (Finset.mem_filter.mp (ha_set ▸ hd)).2
    have hcb : R c b := (Finset.mem_filter.mp (hc_set ▸ hb)).2
    have hcd : R c d := (Finset.mem_filter.mp (hc_set ▸ hd)).2
    exact hasC4_of_two_common_nbrs hsym hirr hac hbd hab hcb had hcd

private lemma hasC4_of_card_five {V : Type} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R] (hsym : ∀ {a b}, R a b → R b a) (hirr : ∀ a, ¬ R a a)
    (hcard : Fintype.card V = 5) (hsum : 14 ≤ ∑ v : V, (nbrs R v).card) :
    HasC4 R := by
  by_contra hno
  have hinter_le : ∀ u w : V, u ≠ w → (nbrs R u ∩ nbrs R w).card ≤ 1 := by
    intro u w huw
    by_contra hgt
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (nbrs R u ∩ nbrs R w).card)
    rw [Finset.mem_inter] at hx hy
    exact hno (hasC4_of_two_common_nbrs hsym hirr huw hxy
      (Finset.mem_filter.mp hx.1).2 (Finset.mem_filter.mp hx.2).2
      (Finset.mem_filter.mp hy.1).2 (Finset.mem_filter.mp hy.2).2)
  have hdouble :
      ∑ v : V, ((nbrs R v).card * ((nbrs R v).card - 1)) =
      ∑ p ∈ (Finset.univ : Finset V).offDiag, (nbrs R p.1 ∩ nbrs R p.2).card := by
    have hlhs : ∀ v : V, (nbrs R v).card * ((nbrs R v).card - 1) = (nbrs R v).offDiag.card := by
      intro v; rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
    simp_rw [hlhs]
    have hcard_eq : (∑ v : V, (nbrs R v).offDiag.card) =
        ∑ v : V, ∑ p ∈ (Finset.univ : Finset V).offDiag, if p ∈ (nbrs R v).offDiag then 1 else 0 := by
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.card_filter]
      congr 1; ext p
      simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and]
      exact ⟨fun h => ⟨h.2.2, h⟩, fun h => h.2⟩
    rw [hcard_eq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← Finset.card_filter]
    congr 1; ext v
    have hpne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_offDiag,
      Finset.mem_inter, nbrs]
    exact ⟨fun ⟨h1, h2, _⟩ => ⟨hsym h1, hsym h2⟩, fun ⟨h1, h2⟩ => ⟨hsym h1, hsym h2, hpne⟩⟩
  have hupper : ∑ v : V, ((nbrs R v).card * ((nbrs R v).card - 1)) ≤ 20 := by
    rw [hdouble]
    calc
      ∑ p ∈ (Finset.univ : Finset V).offDiag, (nbrs R p.1 ∩ nbrs R p.2).card
        ≤ ∑ _p ∈ (Finset.univ : Finset V).offDiag, 1 :=
          Finset.sum_le_sum fun p hp => hinter_le p.1 p.2 (Finset.mem_offDiag.mp hp).2.2
      _ = (Finset.univ : Finset V).offDiag.card := by simp
      _ = 20 := by rw [Finset.offDiag_card, Finset.card_univ, hcard]
  -- Cauchy-Schwarz over Z: 5 * sum d^2 >= (sum d)^2
  let d : V → ℤ := fun v => ((nbrs R v).card : ℤ)
  have hcs : (∑ v : V, d v) ^ 2 ≤ 5 * ∑ v : V, d v ^ 2 := by
    have hnn : (0 : ℤ) ≤ ∑ u : V, ∑ w : V, (d u - d w) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ u : V, ∑ w : V, (d u - d w) ^ 2 =
        2 * (5 * ∑ v : V, d v ^ 2 - (∑ v : V, d v) ^ 2) := by
      have h1 : ∀ u w : V, (d u - d w) ^ 2 = d u ^ 2 - 2 * d u * d w + d w ^ 2 := fun u w => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have ha : ∑ u : V, ∑ _w : V, d u ^ 2 = 5 * ∑ v : V, d v ^ 2 := by
        simp [Finset.sum_const, Finset.card_univ, hcard, Finset.mul_sum]
      have hb : ∑ _u : V, ∑ w : V, d w ^ 2 = 5 * ∑ v : V, d v ^ 2 := by
        simp [Finset.sum_const, Finset.card_univ, hcard]
      have hc : ∑ u : V, ∑ w : V, 2 * d u * d w = 2 * (∑ v : V, d v) ^ 2 := by
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => by ring
      rw [ha, hb, hc]; ring
    linarith
  have hupperZ : ∑ v : V, (d v ^ 2 - d v) ≤ 20 := by
    have hterm : ∀ v : V, d v ^ 2 - d v = (((nbrs R v).card * ((nbrs R v).card - 1) : ℕ) : ℤ) := by
      intro v
      dsimp only [d]
      cases h : (nbrs R v).card with
      | zero => simp
      | succ k => push_cast; ring
    simp_rw [hterm]
    rw [← Nat.cast_sum]
    exact_mod_cast hupper
  have hsumZ : (14 : ℤ) ≤ ∑ v : V, d v := by
    dsimp only [d]
    rw [← Nat.cast_sum]
    exact_mod_cast hsum
  rw [Finset.sum_sub_distrib] at hupperZ
  nlinarith

private lemma hasC4_of_card_six {V : Type} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R] (hsym : ∀ {a b}, R a b → R b a) (hirr : ∀ a, ¬ R a a)
    (hcard : Fintype.card V = 6) (hsum : 16 ≤ ∑ v : V, (nbrs R v).card) :
    HasC4 R := by
  by_contra hno
  -- Case 1: some vertex has degree <= 1 -> delete it and apply card 5
  by_cases hlow : ∃ v : V, (nbrs R v).card ≤ 1
  · obtain ⟨v, hv⟩ := hlow
    let V' := {u : V // u ≠ v}
    let R' : V' → V' → Prop := fun a b => R a.1 b.1
    have hcard' : Fintype.card V' = 5 := by
      have hu1 : Fintype.card {x : V // x = v} = 1 := Fintype.card_unique
      rw [Fintype.card_subtype_compl, hu1, hcard]
    have hsum' : 14 ≤ ∑ u : V', (nbrs R' u).card := by
      have htot : (∑ u : V', (nbrs R' u).card) + 2 * (nbrs R v).card =
          ∑ u : V, (nbrs R u).card := by
        have h1 : ∀ u : V', (nbrs R' u).card + (if R v u.1 then 1 else 0) = (nbrs R u.1).card := by
          intro u
          have heq : (nbrs R' u).card = ((nbrs R u.1).erase v).card := by
            refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
            · intro w hw
              exact Finset.mem_erase.mpr ⟨w.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩⟩
            · intro a _ b _ h; exact Subtype.ext h
            · intro w hw
              have hne : w ≠ v := (Finset.mem_erase.mp hw).1
              have hmem := (Finset.mem_filter.mp (Finset.mem_erase.mp hw).2).2
              exact ⟨⟨w, hne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩, rfl⟩
          rw [heq]
          by_cases hrv : R v u.1
          · have hmem : v ∈ nbrs R u.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsym hrv⟩
            simp [hrv, Finset.card_erase_add_one hmem]
          · have hnot : v ∉ nbrs R u.1 := fun h => hrv (hsym (Finset.mem_filter.mp h).2)
            simp [hrv, Finset.erase_eq_of_notMem hnot]
        have hsum1 : (∑ u : V', (nbrs R' u).card) + ∑ u : V', (if R v u.1 then 1 else 0) =
            ∑ u : V', (nbrs R u.1).card := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun u _ => h1 u
        have hsum_v : ∑ u : V', (if R v u.1 then 1 else 0) = (nbrs R v).card := by
          rw [← Finset.card_filter]
          refine Finset.card_bij (fun u _ => u.1)
            (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩)
            (fun a _ b _ h => Subtype.ext h)
            (fun w hw => ⟨⟨w, fun h => hirr v (h ▸ (Finset.mem_filter.mp hw).2)⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩, rfl⟩)
        have hsum_all : (∑ u : V', (nbrs R u.1).card) + (nbrs R v).card = ∑ u : V, (nbrs R u).card := by
          rw [← Finset.add_sum_erase Finset.univ (fun u => (nbrs R u).card) (Finset.mem_univ v), add_comm]
          congr 1
          refine Finset.sum_bij (fun u _ => u.1)
            (fun u _ => Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩)
            (fun a _ b _ h => Subtype.ext h)
            (fun w hw => ⟨⟨w, (Finset.mem_erase.mp hw).1⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl)
        omega
      omega
    obtain ⟨a, b, c, d, h1, h2, h3, h4, h5, h6, r1, r2, r3, r4⟩ :=
      hasC4_of_card_five R' (fun h => hsym h) (fun a h => hirr a.1 h) hcard' hsum'
    exact hno ⟨a.1, b.1, c.1, d.1,
      fun h => h1 (Subtype.ext h), fun h => h2 (Subtype.ext h), fun h => h3 (Subtype.ext h),
      fun h => h4 (Subtype.ext h), fun h => h5 (Subtype.ext h), fun h => h6 (Subtype.ext h),
      r1, r2, r3, r4⟩
  push Not at hlow
  -- Every vertex has degree >= 2
  have hdeg_ge2 : ∀ v : V, 2 ≤ (nbrs R v).card := fun v => hlow v
  have hdeg_le5 : ∀ v : V, (nbrs R v).card ≤ 5 := by
    intro v
    have hsub : nbrs R v ⊆ Finset.univ.erase v := by
      intro u hu
      exact Finset.mem_erase.mpr ⟨fun h => hirr v (h ▸ (Finset.mem_filter.mp hu).2), Finset.mem_univ _⟩
    exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard])
  -- Helper: any u != v has at most 1 common neighbor with v
  have hcommon_le1 : ∀ u v : V, u ≠ v → (nbrs R u ∩ nbrs R v).card ≤ 1 := by
    intro u v huv
    by_contra hgt
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (nbrs R u ∩ nbrs R v).card)
    rw [Finset.mem_inter] at hx hy
    exact hno (hasC4_of_two_common_nbrs hsym hirr huv hxy
      (Finset.mem_filter.mp hx.1).2 (Finset.mem_filter.mp hx.2).2
      (Finset.mem_filter.mp hy.1).2 (Finset.mem_filter.mp hy.2).2)
  -- Case 2: some vertex has degree >= 4
  by_cases hhi : ∃ v : V, 4 ≤ (nbrs R v).card
  · obtain ⟨v, hv⟩ := hhi
    by_cases hv4 : (nbrs R v).card = 4
    · have hv_nmem : v ∉ nbrs R v := fun h => hirr v (Finset.mem_filter.mp h).2
      have hins_card : (insert v (nbrs R v)).card = 5 := by
        rw [Finset.card_insert_of_notMem hv_nmem, hv4]
      have hrem_card : (Finset.univ \ insert v (nbrs R v)).card = 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard, hins_card]
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ \ insert v (nbrs R v)).card)
      rw [Finset.mem_sdiff, Finset.mem_insert, not_or] at hw
      have hwv : w ≠ v := hw.2.1
      have hwnv : ¬ R v w := fun h => hw.2.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hw_sub : nbrs R w ⊆ nbrs R v := by
        intro u hu
        have hRwu : R w u := (Finset.mem_filter.mp hu).2
        have huv : u ≠ v := fun h => hwnv (hsym (h ▸ hRwu))
        have huw : u ≠ w := fun h => hirr w (h ▸ hRwu)
        by_contra hnu
        have hu_rem : u ∈ Finset.univ \ insert v (nbrs R v) := by
          simp [huv, hnu]
        have hw_rem : w ∈ Finset.univ \ insert v (nbrs R v) := by
          simp [hwv, hw.2.2]
        have hEq := Finset.card_le_one.mp (by omega : (Finset.univ \ insert v (nbrs R v)).card ≤ 1) u hu_rem w hw_rem
        exact huw hEq
      have hge2 : 2 ≤ (nbrs R w ∩ nbrs R v).card := by
        rw [Finset.inter_eq_left.mpr hw_sub]
        exact hdeg_ge2 w
      have hle1 := hcommon_le1 w v hwv
      omega
    · have hv5 : (nbrs R v).card = 5 := by have := hdeg_le5 v; omega
      have hnv_eq : nbrs R v = Finset.univ.erase v := by
        refine Finset.eq_of_subset_of_card_le (fun u hu => Finset.mem_erase.mpr
          ⟨fun h => hirr v (h ▸ (Finset.mem_filter.mp hu).2), Finset.mem_univ _⟩) ?_
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard, hv5]
      have hsum_er : ∑ u ∈ Finset.univ.erase v, (nbrs R u).card ≥ 11 := by
        have h1 := Finset.add_sum_erase Finset.univ (fun u => (nbrs R u).card) (Finset.mem_univ v)
        omega
      have hex_ge3 : ∃ u ∈ Finset.univ.erase v, 3 ≤ (nbrs R u).card := by
        by_contra hall
        push Not at hall
        have hle10 : ∑ u ∈ Finset.univ.erase v, (nbrs R u).card ≤ 10 := by
          calc
            ∑ u ∈ Finset.univ.erase v, (nbrs R u).card
              ≤ ∑ _u ∈ Finset.univ.erase v, 2 := Finset.sum_le_sum fun u hu => by have := hall u hu; omega
            _ = 10 := by simp [Finset.card_erase_of_mem (Finset.mem_univ _), hcard]
        omega
      obtain ⟨u, hu, hu3⟩ := hex_ge3
      have huv : u ≠ v := (Finset.mem_erase.mp hu).1
      have hsub : (nbrs R u).erase v ⊆ nbrs R u ∩ nbrs R v := by
        intro x hx
        rw [Finset.mem_erase] at hx
        exact Finset.mem_inter.mpr ⟨hx.2, hnv_eq ▸ Finset.mem_erase.mpr ⟨hx.1, Finset.mem_univ _⟩⟩
      have hge2 : 2 ≤ (nbrs R u ∩ nbrs R v).card := by
        have hcard_er : (nbrs R u).card - 1 ≤ ((nbrs R u).erase v).card :=
          Finset.pred_card_le_card_erase
        exact (by omega : 2 ≤ (nbrs R u).card - 1).trans (hcard_er.trans (Finset.card_le_card hsub))
      have hle1 := hcommon_le1 u v huv
      omega
  push Not at hhi
  -- Case 3: every vertex has degree 2 or 3, and some u has degree 3
  have hex3 : ∃ u : V, (nbrs R u).card = 3 := by
    by_contra hall
    have hle12 : ∑ v : V, (nbrs R v).card ≤ 12 := by
      calc
        ∑ v : V, (nbrs R v).card ≤ ∑ _v : V, 2 := Finset.sum_le_sum fun v _ => by
          have h1 := hhi v; have h2 : (nbrs R v).card ≠ 3 := fun h => hall ⟨v, h⟩; omega
        _ = 12 := by simp [hcard]
    omega
  obtain ⟨u, hu3⟩ := hex3
  let N : Finset V := nbrs R u
  have hu_nmem : u ∉ N := fun h => hirr u (Finset.mem_filter.mp h).2
  let U : Finset V := Finset.univ \ insert u N
  have hUcard : U.card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard,
      Finset.card_insert_of_notMem hu_nmem, hu3]
  have hz_deg_le2 : ∀ z ∈ U, (nbrs R z).card ≤ 2 := by
    intro z hz
    have hzu : z ≠ u := fun h => (Finset.mem_sdiff.mp hz).2 (Finset.mem_insert.mpr (Or.inl h))
    have hznu : ¬ R z u := fun h =>
      (Finset.mem_sdiff.mp hz).2 (Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsym h⟩)))
    have hsub : nbrs R z ⊆ (nbrs R z ∩ N) ∪ (U.erase z) := by
      intro w hw
      have hRzw : R z w := (Finset.mem_filter.mp hw).2
      by_cases hwN : w ∈ N
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hw, hwN⟩)
      · refine Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨fun h => hirr z (h ▸ hRzw), ?_⟩)
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
        simp only [Finset.mem_insert, not_or]
        exact ⟨fun h => hznu (h ▸ hRzw), hwN⟩
    have h1 : (nbrs R z ∩ N).card ≤ 1 := hcommon_le1 z u hzu
    have h2 : (U.erase z).card = 1 := by rw [Finset.card_erase_of_mem hz, hUcard]
    calc
      (nbrs R z).card ≤ ((nbrs R z ∩ N) ∪ (U.erase z)).card := Finset.card_le_card hsub
      _ ≤ (nbrs R z ∩ N).card + (U.erase z).card := Finset.card_union_le _ _
      _ ≤ 2 := by omega
  have hsumU : ∑ z ∈ U, (nbrs R z).card ≤ 4 := by
    calc
      ∑ z ∈ U, (nbrs R z).card ≤ ∑ _z ∈ U, 2 := Finset.sum_le_sum hz_deg_le2
      _ = 4 := by simp [hUcard]
  have hsumN : 9 ≤ ∑ a ∈ N, (nbrs R a).card := by
    have hpart : (Finset.univ : Finset V) = insert u N ∪ U := by
      ext v; simp [U]
    have hdisj : Disjoint (insert u N) U := Finset.disjoint_sdiff
    have htot : ∑ v : V, (nbrs R v).card =
        (nbrs R u).card + (∑ a ∈ N, (nbrs R a).card) + ∑ z ∈ U, (nbrs R z).card := by
      conv_lhs => rw [hpart]
      rw [Finset.sum_union hdisj, Finset.sum_insert hu_nmem]
    omega
  have hcross : ∑ a ∈ N, (nbrs R a ∩ U).card ≤ 2 := by
    have hswap : ∑ a ∈ N, (nbrs R a ∩ U).card = ∑ z ∈ U, (nbrs R z ∩ N).card := by
      have h1 : ∀ a ∈ N, (nbrs R a ∩ U).card = ∑ z ∈ U, if R a z then 1 else 0 := by
        intro a _
        rw [← Finset.card_filter]
        congr 1; ext z; simp [nbrs, and_comm]
      have h2 : ∀ z ∈ U, (nbrs R z ∩ N).card = ∑ a ∈ N, if R a z then 1 else 0 := by
        intro z _
        rw [← Finset.card_filter]
        congr 1; ext a; simp only [Finset.mem_inter, nbrs, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h2, hsym h1⟩, fun ⟨h1, h2⟩ => ⟨hsym h2, h1⟩⟩
      rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.sum_congr rfl h2]
    rw [hswap]
    calc
      ∑ z ∈ U, (nbrs R z ∩ N).card ≤ ∑ _z ∈ U, 1 := Finset.sum_le_sum fun z hz =>
        hcommon_le1 z u (fun h => (Finset.mem_sdiff.mp hz).2 (Finset.mem_insert.mpr (Or.inl h)))
      _ = 2 := by simp [hUcard]
  have hdeg_split : ∀ a ∈ N, (nbrs R a).card ≤ 1 + (nbrs R a ∩ U).card + (nbrs R a ∩ N).card := by
    intro a _
    have hsub : nbrs R a ⊆ ({u} ∪ (nbrs R a ∩ U)) ∪ (nbrs R a ∩ N) := by
      intro w hw
      by_cases hwu : w = u
      · subst hwu; simp
      · by_cases hwN : w ∈ N
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hw, hwN⟩)
        · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hw, ?_⟩))
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hwu, hwN]⟩
    calc
      (nbrs R a).card ≤ (({u} ∪ (nbrs R a ∩ U)) ∪ (nbrs R a ∩ N)).card := Finset.card_le_card hsub
      _ ≤ ({u} ∪ (nbrs R a ∩ U)).card + (nbrs R a ∩ N).card := Finset.card_union_le _ _
      _ ≤ ({u} : Finset V).card + (nbrs R a ∩ U).card + (nbrs R a ∩ N).card := by
          gcongr; exact Finset.card_union_le _ _
      _ = 1 + (nbrs R a ∩ U).card + (nbrs R a ∩ N).card := by simp
  have hsumNN : 4 ≤ ∑ a ∈ N, (nbrs R a ∩ N).card := by
    have hle := Finset.sum_le_sum hdeg_split
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hu3] at hle
    omega
  have hex_q : ∃ q ∈ N, 2 ≤ (nbrs R q ∩ N).card := by
    by_contra hall
    push Not at hall
    have hle3 : ∑ a ∈ N, (nbrs R a ∩ N).card ≤ 3 := by
      have hN3 : N.card = 3 := hu3
      calc
        ∑ a ∈ N, (nbrs R a ∩ N).card ≤ ∑ _a ∈ N, 1 := Finset.sum_le_sum fun a ha => by have := hall a ha; omega
        _ = 3 := by simp [hN3]
    omega
  obtain ⟨q, hqN, hq2⟩ := hex_q
  have hqu : q ≠ u := fun h => hu_nmem (h ▸ hqN)
  have hle1 : (nbrs R q ∩ N).card ≤ 1 := hcommon_le1 q u hqu
  omega

-- ============================================================
-- Section 6: Split Corollary, Base Cases n <= 7, and Induction 8 <= n <= 12
-- ============================================================

private def edgeBound : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 3
  | 4 => 6
  | 5 => 8
  | 6 => 11
  | n => 3 * n - 8

private lemma edgeBound_split_n7 {s : ℕ} (hs1 : 2 ≤ s) (hs2 : s ≤ 5) :
    edgeBound s + 1 + edgeBound (7 - s) ≤ 10 := by
  interval_cases s <;> decide

private lemma edgeBound_split_le {n s : ℕ} (hn1 : 8 ≤ n) (hn2 : n ≤ 12)
    (hs1 : 2 ≤ s) (hs2 : s ≤ n - 2) :
    edgeBound s + 1 + edgeBound (n - s) ≤ 3 * n - 11 := by
  interval_cases n <;> interval_cases s <;> decide

private lemma delete_edges_to_exact {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (hloop : ∀ e, tail e ≠ head e) (hirr : Z3Irreducible tail head)
    {k : ℕ} (hk : k ≤ Fintype.card E) :
    ∃ (E' : Type) (_ : Fintype E') (_ : DecidableEq E') (tail' head' : E' → V),
      Fintype.card E' = k ∧ (∀ e, tail' e ≠ head' e) ∧ Z3Irreducible tail' head' := by
  obtain ⟨S, _, hScard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset E)) (by simpa using hk)
  refine ⟨{e : E // e ∈ S}, inferInstance, inferInstance, fun e => tail e.1, fun e => head e.1,
    by rw [Fintype.card_coe, hScard], fun e => hloop e.1, ?_⟩
  exact z3Irreducible_of_subgraph _ _ tail head (Function.Embedding.subtype _)
    (fun _ => rfl) (fun _ => rfl) hirr

private lemma no_c4_in_nbrs {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (hloop : ∀ e, tail e ≠ head e) (hirr : Z3Irreducible tail head)
    [DecidableRel (mAdj tail head)] (v : V) :
    ¬ HasC4 (fun a b : {u : V // u ∈ nbrs (mAdj tail head) v} => mAdj tail head a.1 b.1) := by
  rintro ⟨a₁, a₂, a₃, a₄, h12, h13, h14, h23, h24, h34, r1, r2, r3, r4⟩
  have hne : ∀ x : {u : V // u ∈ nbrs (mAdj tail head) v}, v ≠ x.1 := by
    intro x h
    have hx := (Finset.mem_filter.mp x.2).2
    rw [← h] at hx
    exact mAdj_irrefl hloop v hx
  exact no_w4_of_z3Irreducible tail head hloop hirr
    (hne a₁) (hne a₂) (hne a₃) (hne a₄)
    (fun h => h12 (Subtype.ext h)) (fun h => h13 (Subtype.ext h)) (fun h => h14 (Subtype.ext h))
    (fun h => h23 (Subtype.ext h)) (fun h => h24 (Subtype.ext h)) (fun h => h34 (Subtype.ext h))
    (Finset.mem_filter.mp a₁.2).2 (Finset.mem_filter.mp a₂.2).2
    (Finset.mem_filter.mp a₃.2).2 (Finset.mem_filter.mp a₄.2).2
    r1 r2 r3 r4

private lemma sum_deg_nbrs_sub {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (hloop : ∀ e, tail e ≠ head e) (hsimp : isSimple tail head)
    [DecidableRel (mAdj tail head)] (v : V) (hfull : deg tail head v = Fintype.card V - 1) :
    ∑ u : {u : V // u ∈ nbrs (mAdj tail head) v},
      (nbrs (fun a b : {u : V // u ∈ nbrs (mAdj tail head) v} => mAdj tail head a.1 b.1) u).card =
      2 * (Fintype.card E - deg tail head v) := by
  classical
  have hnv : nbrs (mAdj tail head) v = Finset.univ.erase v := by
    refine Finset.eq_of_subset_of_card_le (fun u hu => Finset.mem_erase.mpr
      ⟨fun h => mAdj_irrefl hloop v (h ▸ (Finset.mem_filter.mp hu).2), Finset.mem_univ _⟩) ?_
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      card_nbrs_eq_deg tail head hloop hsimp v, hfull]
  let E' := InducedEdge tail head (Finset.univ.erase v)
  let t' := inducedTail tail head (Finset.univ.erase v)
  let h' := inducedHead tail head (Finset.univ.erase v)
  have hloop' : ∀ e : E', t' e ≠ h' e := fun e h => hloop e.1 (congrArg Subtype.val h)
  have hsimp' : isSimple t' h' := by
    intro e₁ e₂ hpar
    apply Subtype.ext
    refine hsimp e₁.1 e₂.1 ?_
    rcases hpar with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
    · exact Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
  have hcardE' : Fintype.card E' = Fintype.card E - deg tail head v := by
    have h := card_edges_erase_vertex tail head v
    dsimp only [E']
    omega
  have hsum' := sum_deg_eq_two_mul_card t' h' hloop'
  rw [hcardE'] at hsum'
  rw [← hsum']
  refine Finset.sum_bij (fun u _ => (⟨u.1, hnv ▸ u.2⟩ : {x : V // x ∈ Finset.univ.erase v}))
    (fun _ _ => Finset.mem_univ _)
    (fun a _ b _ h => Subtype.ext (by simpa using congrArg Subtype.val h))
    (fun w _ => ⟨⟨w.1, hnv.symm ▸ w.2⟩, Finset.mem_univ _, rfl⟩)
    (fun u _ => ?_)
  rw [← card_nbrs_eq_deg t' h' hloop' hsimp']
  refine Finset.card_bij (fun w _ => (⟨w.1, hnv ▸ w.2⟩ : {x : V // x ∈ Finset.univ.erase v})) ?_
    (fun a _ b _ h => Subtype.ext (by simpa using congrArg Subtype.val h)) ?_
  · intro w hw
    have hadj : mAdj tail head u.1 w.1 := (Finset.mem_filter.mp hw).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases hadj with ⟨e, ⟨ht, hh⟩ | ⟨ht, hh⟩⟩
    · exact ⟨⟨e, hnv ▸ (ht ▸ u.2), hnv ▸ (hh ▸ w.2)⟩, Or.inl ⟨Subtype.ext ht, Subtype.ext hh⟩⟩
    · exact ⟨⟨e, hnv ▸ (ht ▸ w.2), hnv ▸ (hh ▸ u.2)⟩, Or.inr ⟨Subtype.ext ht, Subtype.ext hh⟩⟩
  · intro w hw
    have hadj : mAdj t' h' ⟨u.1, hnv ▸ u.2⟩ w := (Finset.mem_filter.mp hw).2
    refine ⟨⟨w.1, hnv.symm ▸ w.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    rcases hadj with ⟨e, ⟨ht, hh⟩ | ⟨ht, hh⟩⟩
    · exact ⟨e.1, Or.inl ⟨congrArg Subtype.val ht, congrArg Subtype.val hh⟩⟩
    · exact ⟨e.1, Or.inr ⟨congrArg Subtype.val ht, congrArg Subtype.val hh⟩⟩

private lemma z3Irreducible_edge_bound :
    ∀ n : ℕ, n ≤ 12 →
    ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      (tail head : E → V), Fintype.card V = n → (∀ e, tail e ≠ head e) →
      Z3Irreducible tail head → Fintype.card E ≤ edgeBound n := by
  classical
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn12 V E _ _ _ _ tail head hcard hloop hirr
    have hsimp : isSimple tail head := fun _ _ hp => z3Irreducible_no_parallel tail head hloop hirr hp
    have hhand : ∑ v : V, deg tail head v = 2 * Fintype.card E :=
      sum_deg_eq_two_mul_card tail head hloop
    have hdeg_le : ∀ v : V, deg tail head v ≤ n - 1 := fun v =>
      hcard ▸ deg_le_card_sub_one tail head hloop hsimp v
    -- Case n <= 4: complete graph bound
    by_cases hn4 : n ≤ 4
    · have hsum_le : ∑ v : V, deg tail head v ≤ n * (n - 1) := by
        calc
          ∑ v : V, deg tail head v ≤ ∑ _v : V, (n - 1) := Finset.sum_le_sum fun v _ => hdeg_le v
          _ = n * (n - 1) := by simp [hcard]
      have h2E : 2 * Fintype.card E ≤ n * (n - 1) := hhand ▸ hsum_le
      interval_cases n <;> simp [edgeBound] at h2E ⊢ <;> omega
    -- Case n = 5: edgeBound 5 = 8
    by_cases hn5 : n = 5
    · subst hn5
      by_contra hgt
      have hge9 : 9 ≤ Fintype.card E := by simp [edgeBound] at hgt; omega
      have hex4 : ∃ v : V, deg tail head v = 4 := by
        by_contra hno
        have hle15 : ∑ v : V, deg tail head v ≤ 15 := by
          calc
            ∑ v : V, deg tail head v ≤ ∑ _v : V, 3 := Finset.sum_le_sum fun v _ => by
              have h1 := hdeg_le v; have h2 : deg tail head v ≠ 4 := fun h => hno ⟨v, h⟩; omega
            _ = 15 := by simp [hcard]
        omega
      obtain ⟨v, hv4⟩ := hex4
      have hcardN : Fintype.card {u : V // u ∈ nbrs (mAdj tail head) v} = 4 := by
        rw [Fintype.card_coe, card_nbrs_eq_deg tail head hloop hsimp v, hv4]
      have hsumN := sum_deg_nbrs_sub tail head hloop hsimp v (by omega)
      have hc4 := hasC4_of_card_four
        (fun a b : {u : V // u ∈ nbrs (mAdj tail head) v} => mAdj tail head a.1 b.1)
        (fun h => mAdj_symm h) (fun a h => mAdj_irrefl hloop a.1 h) hcardN (by omega)
      exact no_c4_in_nbrs tail head hloop hirr v hc4
    -- Case n = 6: edgeBound 6 = 11
    by_cases hn6 : n = 6
    · subst hn6
      by_contra hgt
      have hge12 : 12 ≤ Fintype.card E := by simp [edgeBound] at hgt; omega
      by_cases hex5 : ∃ v : V, deg tail head v = 5
      · obtain ⟨v, hv5⟩ := hex5
        have hcardN : Fintype.card {u : V // u ∈ nbrs (mAdj tail head) v} = 5 := by
          rw [Fintype.card_coe, card_nbrs_eq_deg tail head hloop hsimp v, hv5]
        have hsumN := sum_deg_nbrs_sub tail head hloop hsimp v (by omega)
        have hc4 := hasC4_of_card_five
          (fun a b : {u : V // u ∈ nbrs (mAdj tail head) v} => mAdj tail head a.1 b.1)
          (fun h => mAdj_symm h) (fun a h => mAdj_irrefl hloop a.1 h) hcardN (by omega)
        exact no_c4_in_nbrs tail head hloop hirr v hc4
      · push Not at hex5
        have hall4 : ∀ v : V, deg tail head v = 4 := by
          intro v
          have hvle4 : deg tail head v ≤ 4 := by have := hdeg_le v; have := hex5 v; omega
          by_contra hvne4
          have hvle3 : deg tail head v ≤ 3 := by omega
          have hsum_le23 : ∑ u : V, deg tail head u ≤ 23 := by
            have h1 := Finset.add_sum_erase Finset.univ (fun u => deg tail head u) (Finset.mem_univ v)
            have h2 : ∑ u ∈ Finset.univ.erase v, deg tail head u ≤ 20 := by
              calc
                ∑ u ∈ Finset.univ.erase v, deg tail head u
                  ≤ ∑ _u ∈ Finset.univ.erase v, 4 := Finset.sum_le_sum fun u _ => by
                    have := hdeg_le u; have := hex5 u; omega
                _ = 20 := by simp [Finset.card_erase_of_mem (Finset.mem_univ _), hcard]
            omega
          omega
        obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
        let N : Finset V := nbrs (mAdj tail head) v
        have hNcard : N.card = 4 := by rw [card_nbrs_eq_deg tail head hloop hsimp v, hall4 v]
        have hv_nmem : v ∉ N := fun h => mAdj_irrefl hloop v (Finset.mem_filter.mp h).2
        have hrem : (Finset.univ \ insert v N).card = 1 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard,
            Finset.card_insert_of_notMem hv_nmem, hNcard]
        obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ \ insert v N).card)
        rw [Finset.mem_sdiff, Finset.mem_insert, not_or] at hw
        have hwv : w ≠ v := hw.2.1
        have hwnv : ¬ mAdj tail head v w := fun h => hw.2.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have hNw : nbrs (mAdj tail head) w = N := by
          refine Finset.eq_of_subset_of_card_le (fun u hu => ?_) ?_
          · have hRwu : mAdj tail head w u := (Finset.mem_filter.mp hu).2
            have huv : u ≠ v := fun h => hwnv (mAdj_symm (h ▸ hRwu))
            have huw : u ≠ w := fun h => mAdj_irrefl hloop w (h ▸ hRwu)
            by_contra hnu
            have hu_rem : u ∈ Finset.univ \ insert v N := by simp [huv, hnu]
            have hw_rem : w ∈ Finset.univ \ insert v N := by simp [hwv, hw.2.2]
            exact huw (Finset.card_le_one.mp (by omega : (Finset.univ \ insert v N).card ≤ 1) u hu_rem w hw_rem)
          · rw [hNcard, card_nbrs_eq_deg tail head hloop hsimp w, hall4 w]
        -- Every a in N is adj to v and w, so has degree 2 inside N -> C4 inside N!
        have hdegN2 : ∀ a ∈ N, (nbrs (mAdj tail head) a ∩ N).card = 2 := by
          intro a ha
          have hav : v ∈ nbrs (mAdj tail head) a :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, mAdj_symm (Finset.mem_filter.mp ha).2⟩
          have haw : w ∈ nbrs (mAdj tail head) a :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, mAdj_symm (Finset.mem_filter.mp (hNw.symm ▸ ha)).2⟩
          have hsub : nbrs (mAdj tail head) a = {v, w} ∪ (nbrs (mAdj tail head) a ∩ N) := by
            ext x
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_inter]
            constructor
            · intro hx
              by_cases hxv : x = v
              · exact Or.inl (Or.inl hxv)
              · by_cases hxw : x = w
                · exact Or.inl (Or.inr hxw)
                · refine Or.inr ⟨hx, ?_⟩
                  by_contra hxN
                  have hx_rem : x ∈ Finset.univ \ insert v N := by simp [hxv, hxN]
                  have hw_rem : w ∈ Finset.univ \ insert v N := by simp [hwv, hw.2.2]
                  exact hxw (Finset.card_le_one.mp (by omega : (Finset.univ \ insert v N).card ≤ 1) x hx_rem w hw_rem)
            · rintro ((rfl | rfl) | ⟨hx, _⟩)
              · exact hav
              · exact haw
              · exact hx
          have hdisj : Disjoint ({v, w} : Finset V) (nbrs (mAdj tail head) a ∩ N) := by
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
            rcases hx1 with rfl | rfl
            · exact hv_nmem (Finset.mem_inter.mp hx2).2
            · exact hw.2.2 (Finset.mem_inter.mp hx2).2
          have h4a : (nbrs (mAdj tail head) a).card = 4 := by
            rw [card_nbrs_eq_deg tail head hloop hsimp a, hall4 a]
          rw [hsub, Finset.card_union_of_disjoint hdisj, Finset.card_pair hwv.symm] at h4a
          omega
        obtain ⟨a, haN⟩ := Finset.card_pos.mp (by omega : 0 < N.card)
        have ha2 : (nbrs (mAdj tail head) a ∩ N).card = 2 := hdegN2 a haN
        obtain ⟨b, hb, c, hc, hbc⟩ := Finset.one_lt_card.mp (by omega : 1 < (nbrs (mAdj tail head) a ∩ N).card)
        have hbN : b ∈ N := (Finset.mem_inter.mp hb).2
        have hcN : c ∈ N := (Finset.mem_inter.mp hc).2
        have hab : mAdj tail head a b := (Finset.mem_filter.mp (Finset.mem_inter.mp hb).1).2
        have hac : mAdj tail head a c := (Finset.mem_filter.mp (Finset.mem_inter.mp hc).1).2
        have hne_ab : a ≠ b := fun h => mAdj_irrefl hloop a (h ▸ hab)
        have hne_ac : a ≠ c := fun h => mAdj_irrefl hloop a (h ▸ hac)
        have hN_rem : (N \ {a, b, c}).card = 1 := by
          have hsub3 : ({a, b, c} : Finset V) ⊆ N := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
          rw [Finset.card_sdiff_of_subset hsub3, hNcard]
          simp [hne_ab, hne_ac, hbc]
        obtain ⟨d, hd⟩ := Finset.card_pos.mp (by omega : 0 < (N \ {a, b, c}).card)
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton,
          not_or, not_or] at hd
        have hdN : d ∈ N := hd.1
        have hda : d ≠ a := hd.2.1
        have hdb : d ≠ b := hd.2.2.1
        have hdc : d ≠ c := hd.2.2.2
        have hnda : ¬ mAdj tail head a d := by
          intro had
          have h3sub : ({b, c, d} : Finset V) ⊆ nbrs (mAdj tail head) a ∩ N := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl
            · exact hb
            · exact hc
            · exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, had⟩, hdN⟩
          have h3le := Finset.card_le_card h3sub
          have h3card : ({b, c, d} : Finset V).card = 3 := by simp [hbc, hdb.symm, hdc.symm]
          have h2a := hdegN2 a haN
          omega
        have hd_sub : nbrs (mAdj tail head) d ∩ N ⊆ {b, c} := by
          intro x hx
          have hRdx : mAdj tail head d x := (Finset.mem_filter.mp (Finset.mem_inter.mp hx).1).2
          have hxN : x ∈ N := (Finset.mem_inter.mp hx).2
          have hxd : x ≠ d := fun h => mAdj_irrefl hloop d (h ▸ hRdx)
          have hxa : x ≠ a := fun h => hnda (mAdj_symm (h ▸ hRdx))
          by_contra hxbc
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxbc
          have hx_rem : x ∈ N \ {a, b, c} := by simp [hxN, hxa, hxbc.1, hxbc.2]
          have hd_rem : d ∈ N \ {a, b, c} := by simp [hdN, hda, hdb, hdc]
          exact hxd (Finset.card_le_one.mp (by omega : (N \ {a, b, c}).card ≤ 1) x hx_rem d hd_rem)
        have hd_eq : nbrs (mAdj tail head) d ∩ N = {b, c} :=
          Finset.eq_of_subset_of_card_le hd_sub (by rw [Finset.card_pair hbc, hdegN2 d hdN])
        have hdb_adj : mAdj tail head d b :=
          (Finset.mem_filter.mp (Finset.mem_inter.mp (hd_eq.symm ▸ (by simp : b ∈ ({b, c} : Finset V)))).1).2
        have hdc_adj : mAdj tail head d c :=
          (Finset.mem_filter.mp (Finset.mem_inter.mp (hd_eq.symm ▸ (by simp : c ∈ ({b, c} : Finset V)))).1).2
        exact no_c4_in_nbrs tail head hloop hirr v
          ⟨⟨a, haN⟩, ⟨b, hbN⟩, ⟨d, hdN⟩, ⟨c, hcN⟩,
            fun h => hne_ab (congrArg Subtype.val h), fun h => hda.symm (congrArg Subtype.val h),
            fun h => hne_ac (congrArg Subtype.val h), fun h => hdb.symm (congrArg Subtype.val h),
            fun h => hbc (congrArg Subtype.val h), fun h => hdc (congrArg Subtype.val h),
            hab, mAdj_symm hdb_adj, hdc_adj, mAdj_symm hac⟩
    -- Shared split-corollary helper for n >= 7 (using IH for all m < n)
    have hsplit_bound : ∀ (V₀ E₀ : Type) [Fintype V₀] [Fintype E₀] [DecidableEq V₀] [DecidableEq E₀]
        (t₀ h₀ : E₀ → V₀), Fintype.card V₀ = n → (∀ e, t₀ e ≠ h₀ e) → Z3Irreducible t₀ h₀ →
        ∀ (z : V₀) (e₁ e₂ : E₀) (v₁ v₂ : {v : V₀ // v ≠ z}),
          e₁ ≠ e₂ → v₁ ≠ v₂ → 4 ≤ deg t₀ h₀ z →
          ((t₀ e₁ = z ∧ h₀ e₁ = v₁.1) ∨ (t₀ e₁ = v₁.1 ∧ h₀ e₁ = z)) →
          ((t₀ e₂ = z ∧ h₀ e₂ = v₂.1) ∨ (t₀ e₂ = v₂.1 ∧ h₀ e₂ = z)) →
          ((Z3Irreducible (splitTail t₀ h₀ z v₁) (splitHead t₀ h₀ z v₂) ∧
              Fintype.card E₀ - deg t₀ h₀ z + 1 ≤ edgeBound (n - 1)) ∨
           (∃ s : ℕ, 2 ≤ s ∧ s ≤ n - 2 ∧
              Fintype.card E₀ - deg t₀ h₀ z + 1 ≤ edgeBound s + 1 + edgeBound (n - s))) := by
      intro V₀ E₀ _ _ _ _ t₀ h₀ hcard₀ hloop₀ hirr₀ z e₁ e₂ v₁ v₂ he₁₂ hv₁₂ hdeg4 h1 h2
      let V' := {v : V₀ // v ≠ z}
      let E' := Option (NonZEdge t₀ h₀ z)
      let t' := splitTail t₀ h₀ z v₁
      let h' := splitHead t₀ h₀ z v₂
      have hcardV' : Fintype.card V' = n - 1 := by
        have hu1 : Fintype.card {x : V₀ // x = z} = 1 := Fintype.card_unique
        rw [Fintype.card_subtype_compl, hu1, hcard₀]
      have hcardE' : Fintype.card E' = Fintype.card E₀ - deg t₀ h₀ z + 1 := by
        rw [Fintype.card_option]
        have hnz_eq : Fintype.card (NonZEdge t₀ h₀ z) =
            Fintype.card (InducedEdge t₀ h₀ (Finset.univ.erase z)) := by
          refine Fintype.card_congr
            { toFun := fun e => ⟨e.1, Finset.mem_erase.mpr ⟨e.2.1, Finset.mem_univ _⟩,
                Finset.mem_erase.mpr ⟨e.2.2, Finset.mem_univ _⟩⟩
              invFun := fun e => ⟨e.1, (Finset.mem_erase.mp e.2.1).1, (Finset.mem_erase.mp e.2.2).1⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        rw [hnz_eq]
        have hc := card_edges_erase_vertex t₀ h₀ z
        omega
      have hloop' : ∀ e : E', t' e ≠ h' e := by
        intro e
        cases e with
        | none => exact hv₁₂
        | some e => intro hEq; exact hloop₀ e.1 (congrArg Subtype.val hEq)
      obtain ⟨k, π, hπ_surj, hfib, hirrQ⟩ := exists_z3_reduction (n - 1) V' E' t' h' hcardV' hloop'
      have hother_card : 2 ≤ (Finset.univ.filter (fun e : E₀ => (t₀ e = z ∨ h₀ e = z) ∧ e ≠ e₁ ∧ e ≠ e₂)).card := by
        have hsub : ((incEdges t₀ h₀ z).erase e₁).erase e₂ ⊆
            Finset.univ.filter (fun e : E₀ => (t₀ e = z ∨ h₀ e = z) ∧ e ≠ e₁ ∧ e ≠ e₂) := by
          intro e he
          simp only [Finset.mem_erase, incEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
          exact ⟨he.2.2, he.2.1, he.1⟩
        have h1e : e₁ ∈ incEdges t₀ h₀ z := by
          simp only [incEdges, Finset.mem_filter, Finset.mem_univ, true_and]
          rcases h1 with ⟨ht, _⟩ | ⟨_, hh⟩
          · exact Or.inl ht
          · exact Or.inr hh
        have h2e : e₂ ∈ (incEdges t₀ h₀ z).erase e₁ := by
          refine Finset.mem_erase.mpr ⟨he₁₂.symm, ?_⟩
          simp only [incEdges, Finset.mem_filter, Finset.mem_univ, true_and]
          rcases h2 with ⟨ht, _⟩ | ⟨_, hh⟩
          · exact Or.inl ht
          · exact Or.inr hh
        have hc2 : (((incEdges t₀ h₀ z).erase e₁).erase e₂).card = deg t₀ h₀ z - 2 := by
          rw [Finset.card_erase_of_mem h2e, Finset.card_erase_of_mem h1e]; rfl
        have := Finset.card_le_card hsub
        omega
      -- k >= 2 (else G' is Z3Connected -> G is Z3Connected by vertex_split)
      have hk_ge2 : 2 ≤ k := by
        have hk_pos : 0 < k := by
          have hne : Nonempty V' := ⟨v₁⟩
          exact Fin.pos (π v₁)
        by_contra hk1
        have hkeq1 : k = 1 := by omega
        subst hkeq1
        have hfib0 : fiber π 0 = Finset.univ := by
          ext u; simp [fiber, Fin.eq_zero (π u)]
        have hG'conn : Z3Connected t' h' := by
          let eV : {u : V' // u ∈ fiber π 0} ≃ V' :=
            { toFun := Subtype.val
              invFun := fun u => ⟨u, hfib0 ▸ Finset.mem_univ u⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          let eE : InducedEdge t' h' (fiber π 0) ≃ E' :=
            { toFun := Subtype.val
              invFun := fun e => ⟨e, hfib0 ▸ Finset.mem_univ _, hfib0 ▸ Finset.mem_univ _⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          exact z3Connected_transport eV eE _ _ t' h' (fun _ => rfl) (fun _ => rfl) (hfib 0)
        have hGconn : Z3Connected t₀ h₀ :=
          vertex_split t₀ h₀ hloop₀ z e₁ e₂ he₁₂ v₁ v₂ h1 h2 hother_card hG'conn
        have hXconn : Z3Connected (inducedTail t₀ h₀ Finset.univ) (inducedHead t₀ h₀ Finset.univ) := by
          let eV : V₀ ≃ {v : V₀ // v ∈ (Finset.univ : Finset V₀)} :=
            { toFun := fun v => ⟨v, Finset.mem_univ v⟩
              invFun := Subtype.val
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          let eE : E₀ ≃ InducedEdge t₀ h₀ Finset.univ :=
            { toFun := fun e => ⟨e, Finset.mem_univ _, Finset.mem_univ _⟩
              invFun := Subtype.val
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          exact z3Connected_transport eV eE t₀ h₀ _ _ (fun _ => rfl) (fun _ => rfl) hGconn
        exact hirr₀ Finset.univ (by rw [Finset.card_univ, hcard₀]; omega) hXconn
      -- Any fiber of size >= 2 must contain both v1 and v2
      have hfib_big : ∀ q : Fin k, 2 ≤ (fiber π q).card → v₁ ∈ fiber π q ∧ v₂ ∈ fiber π q := by
        intro q hq2
        by_contra hmiss
        have hno_none : ∀ e : InducedEdge t' h' (fiber π q), e.1 ≠ none := by
          intro e he
          apply hmiss
          have h1e := e.2.1
          have h2e := e.2.2
          rw [he] at h1e h2e
          exact ⟨h1e, h2e⟩
        let X : Finset V₀ := (fiber π q).map (Function.Embedding.subtype _)
        have hXcard : 2 ≤ X.card := by simpa [X] using hq2
        have hXnotz : ∀ x ∈ X, x ≠ z := by
          intro x hx
          rcases Finset.mem_map.mp hx with ⟨u, _, rfl⟩
          exact u.2
        let eV : {u : V' // u ∈ fiber π q} ≃ {x : V₀ // x ∈ X} :=
          { toFun := fun u => ⟨u.1.1, Finset.mem_map.mpr ⟨u.1, u.2, rfl⟩⟩
            invFun := fun x => ⟨⟨x.1, hXnotz x.1 x.2⟩, by
              rcases Finset.mem_map.mp x.2 with ⟨u, hu, heq⟩
              have : u = ⟨x.1, hXnotz x.1 x.2⟩ := Subtype.ext heq
              rwa [← this]⟩
            left_inv := fun _ => by ext; rfl
            right_inv := fun _ => by ext; rfl }
        let eE : InducedEdge t' h' (fiber π q) ≃ InducedEdge t₀ h₀ X :=
          { toFun := fun e =>
              match heq : e.1 with
              | none => False.elim (hno_none e heq)
              | some e0 => ⟨e0.1,
                  Finset.mem_map.mpr ⟨⟨t₀ e0.1, e0.2.1⟩, by simpa [t', splitTail, heq] using e.2.1, rfl⟩,
                  Finset.mem_map.mpr ⟨⟨h₀ e0.1, e0.2.2⟩, by simpa [h', splitHead, heq] using e.2.2, rfl⟩⟩
            invFun := fun e =>
              ⟨some ⟨e.1, hXnotz _ e.2.1, hXnotz _ e.2.2⟩,
               by
                 rcases Finset.mem_map.mp e.2.1 with ⟨u, hu, heq⟩
                 have : u = ⟨t₀ e.1, hXnotz _ e.2.1⟩ := Subtype.ext heq
                 simpa [t', splitTail, ← this] using hu,
               by
                 rcases Finset.mem_map.mp e.2.2 with ⟨u, hu, heq⟩
                 have : u = ⟨h₀ e.1, hXnotz _ e.2.2⟩ := Subtype.ext heq
                 simpa [h', splitHead, ← this] using hu⟩
            left_inv := fun e => by
              rcases e with ⟨e1, he1⟩
              cases e1 with
              | none => exact False.elim (hno_none ⟨none, he1⟩ rfl)
              | some e0 => rfl
            right_inv := fun e => by ext; rfl }
        refine hirr₀ X hXcard (z3Connected_transport eV eE _ _ _ _ ?_ ?_ (hfib q))
        · intro e; rfl
        · intro e; rfl
      by_cases hall1 : ∀ q : Fin k, (fiber π q).card ≤ 1
      · -- Case A: π is a bijection, so G' is Z3Irreducible on n - 1 vertices
        have hπ_inj : Function.Injective π := by
          intro a b hab
          have ha : a ∈ fiber π (π a) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
          have hb : b ∈ fiber π (π a) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab.symm⟩
          exact Finset.card_le_one.mp (hall1 (π a)) a ha b hb
        let eπ : V' ≃ Fin k := Equiv.ofBijective π ⟨hπ_inj, hπ_surj⟩
        have hirr' : Z3Irreducible t' h' := by
          intro X hX hconn
          let Y : Finset (Fin k) := X.map eπ.toEmbedding
          have hYcard : 2 ≤ Y.card := by simpa [Y] using hX
          let eVX : {u : V' // u ∈ X} ≃ {q : Fin k // q ∈ Y} :=
            { toFun := fun u => ⟨eπ u.1, Finset.mem_map.mpr ⟨u.1, u.2, rfl⟩⟩
              invFun := fun q => ⟨eπ.symm q.1, by
                rcases Finset.mem_map.mp q.2 with ⟨u, hu, heq⟩
                have : eπ.symm q.1 = u := by rw [← heq]; exact eπ.symm_apply_apply u
                rwa [this]⟩
              left_inv := fun u => Subtype.ext (eπ.symm_apply_apply u.1)
              right_inv := fun q => Subtype.ext (eπ.apply_symm_apply q.1) }
          let eEX : InducedEdge t' h' X ≃
              InducedEdge (fun e : QuotientEdge t' h' π => π (t' e.1))
                (fun e : QuotientEdge t' h' π => π (h' e.1)) Y :=
            { toFun := fun e =>
                ⟨⟨e.1, fun h => hloop' e.1 (hπ_inj h)⟩,
                  Finset.mem_map.mpr ⟨t' e.1, e.2.1, rfl⟩,
                  Finset.mem_map.mpr ⟨h' e.1, e.2.2, rfl⟩⟩
              invFun := fun e =>
                ⟨e.1.1,
                 by
                   rcases Finset.mem_map.mp e.2.1 with ⟨u, hu, heq⟩
                   have : t' e.1.1 = u := hπ_inj heq.symm
                   rwa [this],
                 by
                   rcases Finset.mem_map.mp e.2.2 with ⟨u, hu, heq⟩
                   have : h' e.1.1 = u := hπ_inj heq.symm
                   rwa [this]⟩
              left_inv := fun _ => by ext; rfl
              right_inv := fun _ => by ext; rfl }
          refine hirrQ Y hYcard (z3Connected_transport eVX eEX _ _ _ _ ?_ ?_ hconn)
          · intro e; exact Subtype.ext rfl
          · intro e; exact Subtype.ext rfl
        have hbd := ih (n - 1) (by omega) (by omega) V' E' t' h' hcardV' hloop' hirr'
        rw [hcardE'] at hbd
        exact Or.inl ⟨hirr', hbd⟩
      · -- Case B: unique big fiber q0 of size s in [2, n - 2], k = n - s
        push Not at hall1
        obtain ⟨q₀, hq₀_ge2⟩ := hall1
        let s : ℕ := (fiber π q₀).card
        have hother_one : ∀ q : Fin k, q ≠ q₀ → (fiber π q).card = 1 := by
          intro q hqne
          have hne_emp : (fiber π q).Nonempty := by
            obtain ⟨u, hu⟩ := hπ_surj q
            exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
          have hge1 : 1 ≤ (fiber π q).card := Finset.card_pos.mpr hne_emp
          have hle1 : (fiber π q).card ≤ 1 := by
            by_contra h2
            have hv1_q := (hfib_big q (by omega)).1
            have hv1_q0 := (hfib_big q₀ hq₀_ge2).1
            exact hqne ((Finset.mem_filter.mp hv1_q).2.symm.trans (Finset.mem_filter.mp hv1_q0).2)
          omega
        have hsum_fib : ∑ q : Fin k, (fiber π q).card = n - 1 := by
          rw [← hcardV', ← Finset.card_univ]
          simpa [fiber] using Finset.sum_card_fiberwise_eq_card_filter (s := Finset.univ) (t := Finset.univ) (g := π)
        have hks : k = n - s := by
          have h1 := Finset.add_sum_erase Finset.univ (fun q : Fin k => (fiber π q).card) (Finset.mem_univ q₀)
          have h2 : ∑ q ∈ Finset.univ.erase q₀, (fiber π q).card = k - 1 := by
            calc
              ∑ q ∈ Finset.univ.erase q₀, (fiber π q).card
                = ∑ _q ∈ Finset.univ.erase q₀, 1 := Finset.sum_congr rfl fun q hq =>
                    hother_one q (Finset.mem_erase.mp hq).1
              _ = k - 1 := by simp [Finset.card_erase_of_mem (Finset.mem_univ q₀)]
          dsimp only [s] at *
          omega
        have hs_ge2 : 2 ≤ s := hq₀_ge2
        have hs_le : s ≤ n - 2 := by omega
        have hk_lt : k < n := by omega
        have hs_lt : s < n := by omega
        -- Bound quotient edges by edgeBound (n - s)
        have hQ_bd : Fintype.card (QuotientEdge t' h' π) ≤ edgeBound (n - s) := by
          rw [← hks]
          exact ih k hk_lt (by omega) (Fin k) (QuotientEdge t' h' π)
            (fun e => π (t' e.1)) (fun e => π (h' e.1)) (Fintype.card_fin k)
            (fun e => e.2) hirrQ
        -- Every fiber q != q0 has 0 internal edges (loopless, size 1)
        have hsmall_zero : ∀ q : Fin k, q ≠ q₀ →
            Fintype.card (InducedEdge t' h' (fiber π q)) = 0 := by
          intro q hqne
          refine Fintype.card_eq_zero_iff.mpr ⟨fun e => ?_⟩
          have heq := Finset.card_le_one.mp (by rw [hother_one q hqne]) (t' e.1) e.2.1 (h' e.1) e.2.2
          exact hloop' e.1 heq
        -- Fiber q0 has at most edgeBound s + 1 edges (at most 1 from none + induced subgraph of G)
        let X₀ : Finset V₀ := (fiber π q₀).map (Function.Embedding.subtype _)
        have hX₀_card : Fintype.card {v : V₀ // v ∈ X₀} = s := by
          rw [Fintype.card_coe, Finset.card_map]
        have hX₀_bd : Fintype.card (InducedEdge t₀ h₀ X₀) ≤ edgeBound s := by
          exact ih s hs_lt (by omega) {v : V₀ // v ∈ X₀} (InducedEdge t₀ h₀ X₀)
            (inducedTail t₀ h₀ X₀) (inducedHead t₀ h₀ X₀) hX₀_card
            (fun e h => hloop₀ e.1 (congrArg Subtype.val h))
            (z3Irreducible_induced t₀ h₀ X₀ hirr₀)
        have hbig_bd : Fintype.card (InducedEdge t' h' (fiber π q₀)) ≤ edgeBound s + 1 := by
          let fEmbAux : (e1 : E') → (t' e1 ∈ fiber π q₀ ∧ h' e1 ∈ fiber π q₀) →
              Option (InducedEdge t₀ h₀ X₀)
            | none, _ => none
            | some e0, h =>
              some ⟨e0.1,
                Finset.mem_map.mpr ⟨⟨t₀ e0.1, e0.2.1⟩, h.1, rfl⟩,
                Finset.mem_map.mpr ⟨⟨h₀ e0.1, e0.2.2⟩, h.2, rfl⟩⟩
          let fEmb : InducedEdge t' h' (fiber π q₀) → Option (InducedEdge t₀ h₀ X₀) :=
            fun e => fEmbAux e.1 e.2
          have hfEmb_inj : Function.Injective fEmb := by
            rintro ⟨a1, ha⟩ ⟨b1, hb⟩ hab
            cases a1 with
            | none =>
              cases b1 with
              | none => rfl
              | some eb =>
                change none = some _ at hab
                cases hab
            | some ea =>
              cases b1 with
              | none =>
                change some _ = none at hab
                cases hab
              | some eb =>
                have hsome : (some ea.1 : Option E₀) = some eb.1 :=
                  congrArg (Option.map Subtype.val) hab
                exact Subtype.ext (congrArg some (Subtype.ext (Option.some.inj hsome)))
          have hle := Fintype.card_le_of_injective fEmb hfEmb_inj
          rw [Fintype.card_option] at hle
          omega
        have htot := card_edges_quotient_add_fibers t' h' π
        have hsum_in : ∑ q : Fin k, Fintype.card (InducedEdge t' h' (fiber π q)) =
            Fintype.card (InducedEdge t' h' (fiber π q₀)) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ q₀)]
          have h0 : ∑ q ∈ Finset.univ.erase q₀, Fintype.card (InducedEdge t' h' (fiber π q)) = 0 :=
            Finset.sum_eq_zero fun q hq => hsmall_zero q (Finset.mem_erase.mp hq).1
          omega
        rw [hsum_in, hcardE'] at htot
        exact Or.inr ⟨s, hs_ge2, hs_le, by omega⟩
    -- Case n = 7: edgeBound 7 = 13
    by_cases hn7 : n = 7
    · subst hn7
      by_contra hgt
      have hge14 : 14 ≤ Fintype.card E := by simp [edgeBound] at hgt; omega
      obtain ⟨E₀, _, _, t₀, h₀, hcardE₀, hloop₀, hirr₀⟩ :=
        delete_edges_to_exact tail head hloop hirr hge14
      have hsimp₀ : isSimple t₀ h₀ := fun _ _ hp => z3Irreducible_no_parallel t₀ h₀ hloop₀ hirr₀ hp
      have hhand₀ : ∑ v : V, deg t₀ h₀ v = 28 := by
        rw [sum_deg_eq_two_mul_card t₀ h₀ hloop₀, hcardE₀]
      have hdeg_le₀ : ∀ v : V, deg t₀ h₀ v ≤ 6 := fun v => by
        have := deg_le_card_sub_one t₀ h₀ hloop₀ hsimp₀ v; omega
      -- No vertex of degree <= 2 (else G - v has 6v, >= 12e > 11)
      have hdeg_ge3 : ∀ v : V, 3 ≤ deg t₀ h₀ v := by
        intro v
        by_contra hle2
        have hbd := ih 6 (by omega) (by omega) {u : V // u ∈ Finset.univ.erase v}
          (InducedEdge t₀ h₀ (Finset.univ.erase v))
          (inducedTail t₀ h₀ (Finset.univ.erase v)) (inducedHead t₀ h₀ (Finset.univ.erase v))
          (by rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard])
          (fun e h => hloop₀ e.1 (congrArg Subtype.val h))
          (z3Irreducible_induced t₀ h₀ (Finset.univ.erase v) hirr₀)
        have hce := card_edges_erase_vertex t₀ h₀ v
        simp [edgeBound] at hbd
        omega
      -- No vertex of degree 6 (else G[N(v)] has 6v, 8e -> C4 -> W4)
      have hdeg_le5 : ∀ v : V, deg t₀ h₀ v ≤ 5 := by
        intro v
        by_contra hgt5
        have hv6 : deg t₀ h₀ v = 6 := by have := hdeg_le₀ v; omega
        have hcardN : Fintype.card {u : V // u ∈ nbrs (mAdj t₀ h₀) v} = 6 := by
          rw [Fintype.card_coe, card_nbrs_eq_deg t₀ h₀ hloop₀ hsimp₀ v, hv6]
        have hsumN := sum_deg_nbrs_sub t₀ h₀ hloop₀ hsimp₀ v (by omega)
        have hc4 := hasC4_of_card_six
          (fun a b : {u : V // u ∈ nbrs (mAdj t₀ h₀) v} => mAdj t₀ h₀ a.1 b.1)
          (fun h => mAdj_symm h) (fun a h => mAdj_irrefl hloop₀ a.1 h) hcardN (by omega)
        exact no_c4_in_nbrs t₀ h₀ hloop₀ hirr₀ v hc4
      -- Count vertices of degree 3, 4, 5: n3 = n5, so n4 >= 1 and n3 <= 3
      let S3 := Finset.univ.filter (fun v : V => deg t₀ h₀ v = 3)
      let S4 := Finset.univ.filter (fun v : V => deg t₀ h₀ v = 4)
      let S5 := Finset.univ.filter (fun v : V => deg t₀ h₀ v = 5)
      have hpart345 : S3.card + S4.card + S5.card = 7 := by
        have hunion : S3 ∪ S4 ∪ S5 = Finset.univ := by
          ext v; simp only [S3, S4, S5, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          have := hdeg_ge3 v; have := hdeg_le5 v; omega
        have hd34 : Disjoint S3 S4 := by rw [Finset.disjoint_left]; intro v h1 h2; simp [S3, S4] at h1 h2; omega
        have hd345 : Disjoint (S3 ∪ S4) S5 := by
          rw [Finset.disjoint_left]; intro v h1 h2; simp [S3, S4, S5] at h1 h2; omega
        rw [← Finset.card_union_of_disjoint hd34, ← Finset.card_union_of_disjoint hd345,
          hunion, Finset.card_univ, hcard]
      have hsum345 : 3 * S3.card + 4 * S4.card + 5 * S5.card = 28 := by
        have h1 : ∀ v : V, deg t₀ h₀ v =
            (if v ∈ S3 then 3 else 0) + (if v ∈ S4 then 4 else 0) + (if v ∈ S5 then 5 else 0) := by
          intro v; simp only [S3, S4, S5, Finset.mem_filter, Finset.mem_univ, true_and]
          have := hdeg_ge3 v; have := hdeg_le5 v
          split_ifs <;> omega
        rw [← hhand₀]
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
          Finset.sum_const, smul_eq_mul, mul_comm _ 3, mul_comm _ 4, mul_comm _ 5]
      have hS4_pos : 0 < S4.card := by omega
      have hS3_le3 : S3.card ≤ 3 := by omega
      obtain ⟨z, hz4⟩ := Finset.card_pos.mp hS4_pos
      have hdegz : deg t₀ h₀ z = 4 := (Finset.mem_filter.mp hz4).2
      let Nz := nbrs (mAdj t₀ h₀) z
      have hNz_card : Nz.card = 4 := by rw [card_nbrs_eq_deg t₀ h₀ hloop₀ hsimp₀ z, hdegz]
      -- Nz cannot be independent (else all 4 vertices in Nz have deg <= 7 - 4 = 3 -> n3 >= 4)
      have hex_adj : ∃ v₁ ∈ Nz, ∃ v₂ ∈ Nz, v₁ ≠ v₂ ∧ mAdj t₀ h₀ v₁ v₂ := by
        by_contra hind
        push Not at hind
        have hsubS3 : Nz ⊆ S3 := by
          intro u hu
          have hsub_u : nbrs (mAdj t₀ h₀) u ⊆ Finset.univ \ Nz := by
            intro w hw
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hwN => ?_⟩
            have hne : u ≠ w := fun h => mAdj_irrefl hloop₀ u (h ▸ (Finset.mem_filter.mp hw).2)
            exact hind u hu w hwN hne (Finset.mem_filter.mp hw).2
          have hle3 : deg t₀ h₀ u ≤ 3 := by
            rw [← card_nbrs_eq_deg t₀ h₀ hloop₀ hsimp₀ u]
            exact (Finset.card_le_card hsub_u).trans
              (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard, hNz_card])
          have hge3 := hdeg_ge3 u
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        have h4le := Finset.card_le_card hsubS3
        omega
      obtain ⟨v₁, hv₁N, v₂, hv₂N, hv₁₂, hadj12⟩ := hex_adj
      have hv₁z : v₁ ≠ z := fun h => mAdj_irrefl hloop₀ z (h ▸ (Finset.mem_filter.mp hv₁N).2)
      have hv₂z : v₂ ≠ z := fun h => mAdj_irrefl hloop₀ z (h ▸ (Finset.mem_filter.mp hv₂N).2)
      obtain ⟨e₁, he₁⟩ := (Finset.mem_filter.mp hv₁N).2
      obtain ⟨e₂, he₂⟩ := (Finset.mem_filter.mp hv₂N).2
      have he₁₂ : e₁ ≠ e₂ := by
        intro hEq; subst hEq
        rcases he₁ with ⟨ht1, hh1⟩ | ⟨ht1, hh1⟩ <;> rcases he₂ with ⟨ht2, hh2⟩ | ⟨ht2, hh2⟩
        · exact hv₁₂ (hh1.symm.trans hh2)
        · exact hv₁z (hh1.symm.trans hh2)
        · exact hv₁z (ht1.symm.trans ht2)
        · exact hv₁₂ (ht1.symm.trans ht2)
      have hres := hsplit_bound V E₀ t₀ h₀ hcard hloop₀ hirr₀ z e₁ e₂ ⟨v₁, hv₁z⟩ ⟨v₂, hv₂z⟩
        he₁₂ (fun h => hv₁₂ (congrArg Subtype.val h)) (by omega)
        (by rcases he₁ with h | h; exact Or.inl h; exact Or.inr h)
        (by rcases he₂ with h | h; exact Or.inl h; exact Or.inr h)
      rcases hres with ⟨hirr', _⟩ | ⟨s, hs1, hs2, hbd⟩
      · -- Case A impossible because G' has parallel edges between v1 and v2!
        obtain ⟨e₁₂, he₁₂_end⟩ := hadj12
        have hnz12 : t₀ e₁₂ ≠ z ∧ h₀ e₁₂ ≠ z := by
          rcases he₁₂_end with ⟨ht, hh⟩ | ⟨ht, hh⟩
          · exact ⟨ht.symm ▸ hv₁z, hh.symm ▸ hv₂z⟩
          · exact ⟨ht.symm ▸ hv₂z, hh.symm ▸ hv₁z⟩
        have hloop' : ∀ e : Option (NonZEdge t₀ h₀ z),
            splitTail t₀ h₀ z ⟨v₁, hv₁z⟩ e ≠ splitHead t₀ h₀ z ⟨v₂, hv₂z⟩ e := by
          intro e; cases e with
          | none => exact fun h => hv₁₂ (congrArg Subtype.val h)
          | some e => intro h; exact hloop₀ e.1 (congrArg Subtype.val h)
        have hpar : (splitTail t₀ h₀ z ⟨v₁, hv₁z⟩ none = splitTail t₀ h₀ z ⟨v₁, hv₁z⟩ (some ⟨e₁₂, hnz12⟩) ∧
              splitHead t₀ h₀ z ⟨v₂, hv₂z⟩ none = splitHead t₀ h₀ z ⟨v₂, hv₂z⟩ (some ⟨e₁₂, hnz12⟩)) ∨
            (splitTail t₀ h₀ z ⟨v₁, hv₁z⟩ none = splitHead t₀ h₀ z ⟨v₂, hv₂z⟩ (some ⟨e₁₂, hnz12⟩) ∧
              splitHead t₀ h₀ z ⟨v₂, hv₂z⟩ none = splitTail t₀ h₀ z ⟨v₁, hv₁z⟩ (some ⟨e₁₂, hnz12⟩)) := by
          rcases he₁₂_end with ⟨ht, hh⟩ | ⟨ht, hh⟩
          · exact Or.inl ⟨Subtype.ext ht.symm, Subtype.ext hh.symm⟩
          · exact Or.inr ⟨Subtype.ext hh.symm, Subtype.ext ht.symm⟩
        have hEq := z3Irreducible_no_parallel _ _ hloop' hirr' hpar
        simp at hEq
      · have h10 := edgeBound_split_n7 hs1 hs2
        omega
    -- Case 8 <= n <= 12: edgeBound n = 3 * n - 8
    have hn8 : 8 ≤ n := by omega
    have hbd_eq : edgeBound n = 3 * n - 8 := by interval_cases n <;> rfl
    rw [hbd_eq]
    by_contra hgt
    have hm_ge : 3 * n - 7 ≤ Fintype.card E := by omega
    -- If min degree <= 3, delete that vertex and apply IH
    by_cases hlow : ∃ z : V, deg tail head z ≤ 3
    · obtain ⟨z, hz3⟩ := hlow
      have hbd := ih (n - 1) (by omega) (by omega) {u : V // u ∈ Finset.univ.erase z}
        (InducedEdge tail head (Finset.univ.erase z))
        (inducedTail tail head (Finset.univ.erase z)) (inducedHead tail head (Finset.univ.erase z))
        (by rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard])
        (fun e h => hloop e.1 (congrArg Subtype.val h))
        (z3Irreducible_induced tail head (Finset.univ.erase z) hirr)
      have hce := card_edges_erase_vertex tail head z
      have hbd_prev : edgeBound (n - 1) = 3 * n - 11 := by interval_cases n <;> rfl
      omega
    push Not at hlow
    -- Every vertex has degree >= 4; pick minimum-degree vertex z
    have hVne : (Finset.univ : Finset V).Nonempty := Finset.card_pos.mp (by rw [Finset.card_univ, hcard]; omega)
    obtain ⟨z, _, hz_min⟩ := Finset.exists_min_image Finset.univ (fun v : V => deg tail head v) hVne
    let d : ℕ := deg tail head z
    have hd_ge4 : 4 ≤ d := hlow z
    have h2m_ge : n * d ≤ 2 * Fintype.card E := by
      rw [← hhand]
      calc
        n * d = ∑ _v : V, d := by simp [hcard]
        _ ≤ ∑ v : V, deg tail head v := Finset.sum_le_sum fun v _ => hz_min v (Finset.mem_univ v)
    have hNz_card : (nbrs (mAdj tail head) z).card = d := card_nbrs_eq_deg tail head hloop hsimp z
    obtain ⟨v₁, hv₁N, v₂, hv₂N, hv₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < (nbrs (mAdj tail head) z).card)
    have hv₁z : v₁ ≠ z := fun h => mAdj_irrefl hloop z (h ▸ (Finset.mem_filter.mp hv₁N).2)
    have hv₂z : v₂ ≠ z := fun h => mAdj_irrefl hloop z (h ▸ (Finset.mem_filter.mp hv₂N).2)
    obtain ⟨e₁, he₁⟩ := (Finset.mem_filter.mp hv₁N).2
    obtain ⟨e₂, he₂⟩ := (Finset.mem_filter.mp hv₂N).2
    have he₁₂ : e₁ ≠ e₂ := by
      intro hEq; subst hEq
      rcases he₁ with ⟨ht1, hh1⟩ | ⟨ht1, hh1⟩ <;> rcases he₂ with ⟨ht2, hh2⟩ | ⟨ht2, hh2⟩
      · exact hv₁₂ (hh1.symm.trans hh2)
      · exact hv₁z (hh1.symm.trans hh2)
      · exact hv₁z (ht1.symm.trans ht2)
      · exact hv₁₂ (ht1.symm.trans ht2)
    have hres := hsplit_bound V E tail head hcard hloop hirr z e₁ e₂ ⟨v₁, hv₁z⟩ ⟨v₂, hv₂z⟩
      he₁₂ (fun h => hv₁₂ (congrArg Subtype.val h)) hd_ge4
      (by rcases he₁ with h | h; exact Or.inl h; exact Or.inr h)
      (by rcases he₂ with h | h; exact Or.inl h; exact Or.inr h)
    have hm'_le : Fintype.card E - d + 1 ≤ 3 * n - 11 := by
      rcases hres with ⟨_, hbd⟩ | ⟨s, hs1, hs2, hbd⟩
      · have hbd_prev : edgeBound (n - 1) = 3 * n - 11 := by interval_cases n <;> rfl
        exact hbd_prev ▸ hbd
      · exact hbd.trans (edgeBound_split_le hn8 hn12 hs1 hs2)
    have hd_le_m : d ≤ Fintype.card E := by
      have : 2 * d ≤ 2 * Fintype.card E := by nlinarith
      omega
    have hm_ub : Fintype.card E + 12 ≤ 3 * n + d := by omega
    by_cases hd4 : d = 4
    · omega
    by_cases hd5 : d = 5
    · rw [hd5] at h2m_ge; omega
    have hd6 : 6 ≤ d := by omega
    nlinarith

private theorem h1_proof : OMA.R_arxiv_2003_09162_R2.H1 := by
  intro n m tail head hn7 hn12 hloop hcrit
  have hirr := z3Irreducible_of_threeFlowCritical tail head hloop hcrit
  have hbd := z3Irreducible_edge_bound n hn12 (Fin n) (Fin m) tail head
    (Fintype.card_fin n) hloop hirr
  rw [Fintype.card_fin] at hbd
  have heq : edgeBound n = 3 * n - 8 := by interval_cases n <;> rfl
  rwa [heq] at hbd

end OMA.P_arxiv_2003_09162_R2_H1

theorem OMA.solution : OMA.R_arxiv_2003_09162_R2.H1 :=
  OMA.P_arxiv_2003_09162_R2_H1.h1_proof
