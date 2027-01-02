import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1

-- Proof for aist-zieve-conjecture-three-branch-points.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H2.R1.H4.R1.H2
-- Credit: @pokemonlover1234

/-!
# Universal F3-A Low-Regime Box-Core Certificate Producer (Leaf H3-Box)

Constructs dummy valid `S5Op` items realizing the input weight profiles and runs
`s5_originA1_F3_box_core` / `s5_F3A_box_core_W0pos` to produce the theta certificate.
-/

namespace OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2

open Equiv Equiv.Perm
open Multiset (replicate)
open Finset (univ)
open OMA.S_aist_zieve_conjecture_three_branch_points


private lemma list_length_mul_le_sum {L : List ℕ} {a : ℕ} (h : ∀ x ∈ L, a ≤ x) :
    L.length * a ≤ L.sum := by
  induction L with
  | nil => simp
  | cons x t ih =>
    have hx := h x List.mem_cons_self
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp [Nat.succ_mul]; omega



private inductive S5Op
  | partC (y k : ℕ)
  | loop12 (wsub : List S5Op)
  | pairW (x y : ℕ) (wsub csub : List S5Op)
  | attachC (x : ℕ) (csub : List S5Op)
  | pairC (x y : ℕ) (wsub csub : List S5Op)
  | attachW (x : ℕ) (wsub : List S5Op)
  | b2c1 (wsub : List S5Op)

private noncomputable instance instDecEqS5Op : DecidableEq S5Op := Classical.decEq S5Op

private def S5Op.isW : S5Op → Bool
  | .partC _ _ => true
  | .loop12 _ => true
  | .pairW _ _ _ _ => true
  | .attachC _ _ => true
  | .pairC _ _ _ _ => false
  | .attachW _ _ => false
  | .b2c1 _ => false


mutual
  private def s5OpValid : S5Op → Prop
    | .partC y k => 1 ≤ k ∧ k ≤ y - 1
    | .loop12 ws => s5OpsValid true ws
    | .pairW x y ws cs => 2 ≤ x ∧ x < y ∧ s5OpsValid true ws ∧ s5OpsValid false cs
    | .attachC x cs => 2 ≤ x ∧ s5OpsValid false cs
    | .pairC x y ws cs => 2 ≤ y ∧ y < x ∧ s5OpsValid true ws ∧ s5OpsValid false cs
    | .attachW x ws => 2 ≤ x ∧ s5OpsValid true ws
    | .b2c1 ws => s5OpsValid true ws

  private def s5OpsValid (side : Bool) : List S5Op → Prop
    | [] => True
    | op :: rest => op.isW = side ∧ s5OpValid op ∧ s5OpsValid side rest
end


mutual
  private def s5OpDF : S5Op → ℕ
    | .partC y k => y - k
    | .loop12 ws => 3 + s5OpsDF ws
    | .pairW _ _ ws cs => 2 + s5OpsDF ws + s5OpsDF cs
    | .attachC _ cs => 1 + s5OpsDF cs
    | .pairC _ _ ws cs => 2 + s5OpsDF ws + s5OpsDF cs
    | .attachW _ ws => 1 + s5OpsDF ws
    | .b2c1 ws => 2 + s5OpsDF ws

  private def s5OpsDF : List S5Op → ℕ
    | [] => 0
    | op :: rest => s5OpDF op + s5OpsDF rest
end


mutual
  private def s5OpDS : S5Op → ℕ
    | .partC _ k => k
    | .loop12 ws => 1 + s5OpsDS ws
    | .pairW _ y ws cs => (y - 2) + s5OpsDS ws + s5OpsDS cs
    | .attachC x cs => (x - 1) + s5OpsDS cs
    | .pairC x _ ws cs => (x - 2) + s5OpsDS ws + s5OpsDS cs
    | .attachW x ws => (x - 1) + s5OpsDS ws
    | .b2c1 ws => s5OpsDS ws

  private def s5OpsDS : List S5Op → ℕ
    | [] => 0
    | op :: rest => s5OpDS op + s5OpsDS rest
end


mutual
  private def s5OpDBW : S5Op → ℕ
    | .partC _ k => k + 1
    | .loop12 _ => 1
    | .pairW x y _ _ => y - x
    | .attachC x _ => x
    | .pairC _ _ _ _ => 0
    | .attachW _ _ => 0
    | .b2c1 _ => 0

  private def s5OpsDBW : List S5Op → ℕ
    | [] => 0
    | op :: rest => s5OpDBW op + s5OpsDBW rest
end


mutual
  private def s5OpDBC : S5Op → ℕ
    | .partC _ _ => 0
    | .loop12 _ => 0
    | .pairW _ _ _ _ => 0
    | .attachC _ _ => 0
    | .pairC x y _ _ => x - y
    | .attachW x _ => x
    | .b2c1 _ => 1

  private def s5OpsDBC : List S5Op → ℕ
    | [] => 0
    | op :: rest => s5OpDBC op + s5OpsDBC rest
end


mutual
  private def s5OpDAdd : S5Op → ℕ
    | .partC y _ => y
    | .loop12 ws => 4 + s5OpsDAdd ws
    | .pairW _ y ws cs => y + s5OpsDAdd ws + s5OpsDAdd cs
    | .attachC x cs => x + s5OpsDAdd cs
    | .pairC x _ ws cs => x + s5OpsDAdd ws + s5OpsDAdd cs
    | .attachW x ws => x + s5OpsDAdd ws
    | .b2c1 ws => 2 + s5OpsDAdd ws

  private def s5OpsDAdd : List S5Op → ℕ
    | [] => 0
    | op :: rest => s5OpDAdd op + s5OpsDAdd rest
end


mutual
  private def s5OpBExt : S5Op → Multiset ℕ
    | .partC y k => Multiset.replicate (y - 1 - k) 1
    | .loop12 ws => (3 + s5OpsDBW ws) ::ₘ s5OpsBExt ws
    | .pairW x _ ws cs => (x + s5OpsDBW ws) ::ₘ (s5OpsBExt ws + s5OpsBExt cs)
    | .attachC _ cs => s5OpsBExt cs
    | .pairC x _ ws cs => (x + s5OpsDBW ws) ::ₘ (s5OpsBExt ws + s5OpsBExt cs)
    | .attachW x ws => (x + s5OpsDBW ws) ::ₘ s5OpsBExt ws
    | .b2c1 ws => (2 + s5OpsDBW ws) ::ₘ s5OpsBExt ws

  private def s5OpsBExt : List S5Op → Multiset ℕ
    | [] => 0
    | op :: rest => s5OpBExt op + s5OpsBExt rest
end


mutual
  private def s5OpCExt : S5Op → Multiset ℕ
    | .partC y _ => {y}
    | .loop12 ws => 2 ::ₘ 2 ::ₘ s5OpsCExt ws
    | .pairW _ y ws cs => (y + s5OpsDBC cs) ::ₘ (s5OpsCExt ws + s5OpsCExt cs)
    | .attachC x cs => (x + s5OpsDBC cs) ::ₘ s5OpsCExt cs
    | .pairC _ y ws cs => (y + s5OpsDBC cs) ::ₘ (s5OpsCExt ws + s5OpsCExt cs)
    | .attachW _ ws => s5OpsCExt ws
    | .b2c1 ws => 1 ::ₘ s5OpsCExt ws

  private def s5OpsCExt : List S5Op → Multiset ℕ
    | [] => 0
    | op :: rest => s5OpCExt op + s5OpsCExt rest
end


private structure S5Item where
  deg : ℕ
  ops : List S5Op

private noncomputable instance instDecEqS5Item : DecidableEq S5Item := Classical.decEq S5Item

private def S5Item.valid (side : Bool) (it : S5Item) : Prop :=
  2 ≤ it.deg ∧ s5OpsValid side it.ops


private def S5Item.dF (it : S5Item) : ℕ := s5OpsDF it.ops

private def S5Item.ds (it : S5Item) : ℕ := s5OpsDS it.ops

private def S5Item.dbw (it : S5Item) : ℕ := s5OpsDBW it.ops

private def S5Item.dbc (it : S5Item) : ℕ := s5OpsDBC it.ops

private def S5Item.dAdd (it : S5Item) : ℕ := s5OpsDAdd it.ops

private def S5Item.bExt (it : S5Item) : Multiset ℕ := s5OpsBExt it.ops

private def S5Item.cExt (it : S5Item) : Multiset ℕ := s5OpsCExt it.ops


private def s5ItemsDF (L : List S5Item) : ℕ := (L.map S5Item.dF).sum

private def s5ItemsDS (L : List S5Item) : ℕ := (L.map S5Item.ds).sum

private def s5ItemsBExt (L : List S5Item) : Multiset ℕ := (L.map S5Item.bExt).sum

private def s5ItemsCExt (L : List S5Item) : Multiset ℕ := (L.map S5Item.cExt).sum

private def s5ItemsWMs (L : List S5Item) : Multiset ℕ := (L.map (fun it => it.deg + it.dbw) : Multiset ℕ)

private def s5ItemsCMs (L : List S5Item) : Multiset ℕ := (L.map (fun it => it.deg + it.dbc) : Multiset ℕ)


private lemma s5_place_ops_2 (ops : List S5Op) {f_pref f_alt : Fin 3} (hne : f_pref ≠ f_alt)
    {D_max : ℕ} (hD1 : 1 ≤ D_max) (hbd : ∀ op ∈ ops, s5OpDF op ≤ D_max) :
    ∀ {cap_pref cap_alt : ℕ},
      (ops.map s5OpDF).sum + (D_max - 1) ≤ cap_pref + cap_alt →
      ∃ placed : List (S5Op × Fin 3),
        placed.map Prod.fst = ops ∧
        (∀ p ∈ placed, p.2 = f_pref ∨ p.2 = f_alt) ∧
        (placed.map (fun p => if p.2 = f_pref then s5OpDF p.1 else 0)).sum ≤ cap_pref ∧
        (placed.map (fun p => if p.2 = f_alt then s5OpDF p.1 else 0)).sum ≤ cap_alt ∧
        ((placed.map (fun p => if p.2 = f_alt then s5OpDF p.1 else 0)).sum = 0 ∨
          cap_pref ≤ (placed.map (fun p => if p.2 = f_pref then s5OpDF p.1 else 0)).sum + (D_max - 1)) := by
  induction ops with
  | nil =>
    intro cap_pref cap_alt _
    exact ⟨[], rfl, by simp, by simp, by simp, Or.inl (by simp)⟩
  | cons op r ih =>
    intro cap_pref cap_alt hcap
    have hop_le : s5OpDF op ≤ D_max := hbd op (by simp)
    have hr_bd : ∀ z ∈ r, s5OpDF z ≤ D_max := fun z hz => hbd z (by simp [hz])
    simp only [List.map_cons, List.sum_cons] at hcap
    by_cases hfit : s5OpDF op ≤ cap_pref
    · rcases ih hr_bd (cap_pref := cap_pref - s5OpDF op) (cap_alt := cap_alt) (by omega) with
        ⟨pl, hmap, hfaces, h1, h2, hsat⟩
      refine ⟨(op, f_pref) :: pl, by simp [hmap], ?_, ?_, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hm
        · exact Or.inl rfl
        · exact hfaces p hm
      · simp only [List.map_cons, List.sum_cons, if_true]; omega
      · simp only [List.map_cons, List.sum_cons, if_neg hne, zero_add]; exact h2
      · rcases hsat with h0 | hfull
        · left; simp only [List.map_cons, List.sum_cons, if_neg hne, zero_add]; exact h0
        · right; simp only [List.map_cons, List.sum_cons, if_true]; omega
    · -- `cap_pref < s5OpDF op ≤ D_max`: all of `op :: r` fits in `f_alt`!
      have h0 : ((op :: r).map (fun z => (z, f_alt)) |>.map
          (fun p => if p.2 = f_pref then s5OpDF p.1 else 0)).sum = 0 := by
        rw [List.map_map]
        have hne' : f_alt ≠ f_pref := hne.symm
        have : ∀ L : List S5Op, (L.map (fun z => if f_alt = f_pref then s5OpDF z else 0)).sum = 0 := by
          intro L; induction L with | nil => simp | cons _ _ _ => simp [hne']
        exact this (op :: r)
      refine ⟨(op :: r).map (fun z => (z, f_alt)), by rw [List.map_map]; simp [Function.comp_def], ?_, ?_, ?_, ?_⟩
      · intro p hp; rcases List.mem_map.mp hp with ⟨z, _, rfl⟩; exact Or.inr rfl
      · rw [h0]; exact Nat.zero_le _
      · rw [List.map_map]; simp only [Function.comp_def, if_true]
        change s5OpDF op + (r.map s5OpDF).sum ≤ cap_alt; omega
      · right; rw [h0]; omega


private lemma s5_place_ops_3 (ops : List S5Op) {f1 f2 f0 : Fin 3}
    (h12 : f1 ≠ f2) (h10 : f1 ≠ f0) (h20 : f2 ≠ f0)
    {D_max : ℕ} (hD1 : 1 ≤ D_max) (hbd : ∀ op ∈ ops, s5OpDF op ≤ D_max) :
    ∀ {cap1 cap2 cap0 : ℕ},
      (ops.map s5OpDF).sum + 2 * (D_max - 1) ≤ cap1 + cap2 + cap0 →
      ∃ placed : List (S5Op × Fin 3),
        placed.map Prod.fst = ops ∧
        (placed.map (fun p => if p.2 = f1 then s5OpDF p.1 else 0)).sum ≤ cap1 ∧
        (placed.map (fun p => if p.2 = f2 then s5OpDF p.1 else 0)).sum ≤ cap2 ∧
        (placed.map (fun p => if p.2 = f0 then s5OpDF p.1 else 0)).sum ≤ cap0 := by
  induction ops with
  | nil =>
    intro cap1 cap2 cap0 _
    exact ⟨[], rfl, by simp, by simp, by simp⟩
  | cons op r ih =>
    intro cap1 cap2 cap0 hcap
    have hop_le : s5OpDF op ≤ D_max := hbd op (by simp)
    have hr_bd : ∀ z ∈ r, s5OpDF z ≤ D_max := fun z hz => hbd z (by simp [hz])
    simp only [List.map_cons, List.sum_cons] at hcap
    by_cases h1 : s5OpDF op ≤ cap1
    · rcases ih hr_bd (cap1 := cap1 - s5OpDF op) (cap2 := cap2) (cap0 := cap0) (by omega) with
        ⟨pl, hmap, hc1, hc2, hc0⟩
      refine ⟨(op, f1) :: pl, by simp [hmap], ?_, ?_, ?_⟩
      · simp only [List.map_cons, List.sum_cons, if_true]; omega
      · simp only [List.map_cons, List.sum_cons, if_neg h12, zero_add]; exact hc2
      · simp only [List.map_cons, List.sum_cons, if_neg h10, zero_add]; exact hc0
    · by_cases h2 : s5OpDF op ≤ cap2
      · rcases ih hr_bd (cap1 := cap1) (cap2 := cap2 - s5OpDF op) (cap0 := cap0) (by omega) with
          ⟨pl, hmap, hc1, hc2, hc0⟩
        refine ⟨(op, f2) :: pl, by simp [hmap], ?_, ?_, ?_⟩
        · simp only [List.map_cons, List.sum_cons, if_neg h12.symm, zero_add]; exact hc1
        · simp only [List.map_cons, List.sum_cons, if_true]; omega
        · simp only [List.map_cons, List.sum_cons, if_neg h20, zero_add]; exact hc0
      · -- Both `cap1 < D_max` and `cap2 < D_max`, so all of `op :: r` fits in `cap0`!
        refine ⟨(op :: r).map (fun z => (z, f0)), by rw [List.map_map]; simp [Function.comp_def], ?_, ?_, ?_⟩
        · rw [List.map_map]
          have : ∀ L : List S5Op, (L.map (fun z => if f0 = f1 then s5OpDF z else 0)).sum = 0 := by
            intro L; induction L with | nil => simp | cons _ _ _ => simp [h10.symm]
          simpa [Function.comp_def] using (this (op :: r)).trans_le (Nat.zero_le _)
        · rw [List.map_map]
          have : ∀ L : List S5Op, (L.map (fun z => if f0 = f2 then s5OpDF z else 0)).sum = 0 := by
            intro L; induction L with | nil => simp | cons _ _ _ => simp [h20.symm]
          simpa [Function.comp_def] using (this (op :: r)).trans_le (Nat.zero_le _)
        · rw [List.map_map]; simp only [Function.comp_def, if_true]
          change s5OpDF op + (r.map s5OpDF).sum ≤ cap0; omega


private lemma s5e1_s5OpsValid_iff (side : Bool) (L : List S5Op) :
    s5OpsValid side L ↔ ∀ op ∈ L, op.isW = side ∧ s5OpValid op := by
  induction L with
  | nil => simp [s5OpsValid]
  | cons op rest ih =>
    simp only [s5OpsValid, ih, List.mem_cons]
    constructor
    · rintro ⟨hs, hv, hr⟩ q (rfl | hq)
      · exact ⟨hs, hv⟩
      · exact hr q hq
    · intro h
      exact ⟨(h op (Or.inl rfl)).1, (h op (Or.inl rfl)).2, fun q hq => h q (Or.inr hq)⟩


private def s5InsertBy {α : Type*} (f : α → ℕ) (x : α) : List α → List α
  | [] => [x]
  | hd :: tl => if f x ≥ f hd then x :: hd :: tl else hd :: s5InsertBy f x tl


private def s5SortBy {α : Type*} (f : α → ℕ) : List α → List α
  | [] => []
  | x :: rest => s5InsertBy f x (s5SortBy f rest)


private lemma s5InsertBy_props {α : Type*} (f : α → ℕ) (x : α) (L : List α)
    (hpw : List.Pairwise (fun a b => f a ≥ f b) L) :
    ((s5InsertBy f x L : Multiset α) = x ::ₘ (L : Multiset α)) ∧
    List.Pairwise (fun a b => f a ≥ f b) (s5InsertBy f x L) := by
  induction L with
  | nil => simp [s5InsertBy]
  | cons hd tl ih =>
    rcases ih (List.pairwise_cons.mp hpw).2 with ⟨hms, hpw'⟩
    have hhd := (List.pairwise_cons.mp hpw).1
    simp only [s5InsertBy]
    split_ifs with h
    · refine ⟨by simp, List.pairwise_cons.mpr ⟨?_, hpw⟩⟩
      intro z hz; rcases List.mem_cons.mp hz with rfl | hzt
      · omega
      · have := hhd z hzt; omega
    · refine ⟨by simp only [← Multiset.cons_coe, hms, Multiset.cons_swap],
        List.pairwise_cons.mpr ⟨?_, hpw'⟩⟩
      intro z hz
      have hm : z ∈ (s5InsertBy f x tl : Multiset α) := Multiset.mem_coe.mpr hz
      rw [hms] at hm
      rcases Multiset.mem_cons.mp hm with rfl | hzt
      · omega
      · exact hhd z (Multiset.mem_coe.mp hzt)


private lemma s5SortBy_props {α : Type*} (f : α → ℕ) (L : List α) :
    ((s5SortBy f L : Multiset α) = (L : Multiset α)) ∧
    List.Pairwise (fun a b => f a ≥ f b) (s5SortBy f L) := by
  induction L with
  | nil => simp [s5SortBy]
  | cons x rest ih =>
    rcases s5InsertBy_props f x (s5SortBy f rest) ih.2 with ⟨hms, hpw⟩
    exact ⟨by simp only [s5SortBy, hms, ih.1, Multiset.cons_coe], hpw⟩


private lemma s5e1_itemsDF_split {M : ℕ} (L : List S5Item) (hL : L.length = M) (hM1 : 1 ≤ M) :
    (L[0]'(by omega)).dF +
    ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => (L[u.val + 1]'(by omega)).dF)).sum =
    s5ItemsDF L := by
  rcases List.exists_cons_of_ne_nil (show L ≠ [] by intro h; rw [h] at hL; simp at hL; omega) with ⟨a, tl, rfl⟩
  simp only [s5ItemsDF, List.map_cons, List.sum_cons, List.getElem_cons_zero]
  congr 1; conv_rhs => rw [← List.ofFn_getElem (xs := tl.map S5Item.dF)]
  congr 1; apply List.ext_getElem (by simp at hL ⊢; omega)
  intro i hi _; simp [List.getElem_cons_succ]


private def s5ArgMinBy {α : Type*} (f : α → ℕ) : (L : List α) → L ≠ [] → α
  | [x], _ => x
  | x :: y :: rest, _ =>
    let m := s5ArgMinBy f (y :: rest) (by simp)
    if f x ≤ f m then x else m


private lemma s5ArgMinBy_props {α : Type*} (f : α → ℕ) :
    ∀ (L : List α) (hne : L ≠ []),
      s5ArgMinBy f L hne ∈ L ∧ ∀ x ∈ L, f (s5ArgMinBy f L hne) ≤ f x := by
  intro L
  induction L with
  | nil => intro hne; exact (hne rfl).elim
  | cons a rest ih =>
    intro hne
    cases rest with
    | nil => simp [s5ArgMinBy]
    | cons b tl =>
      rcases ih (by simp) with ⟨hm_mem, hm_le⟩
      simp only [s5ArgMinBy]
      split_ifs with hle
      · refine ⟨by simp, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hxr
        · exact le_rfl
        · exact hle.trans (hm_le x hxr)
      · refine ⟨List.mem_cons_of_mem _ hm_mem, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hxr
        · omega
        · exact hm_le x hxr


private lemma s5_hall3_tokens_1_clean {hi0 hi1 hi2 F0 F1 F2 D_gt1 W0 W1 W3 u0 u1 u3 n0 : ℕ}
    (hFsum : F0 + F1 + F2 = D_gt1)
    (hHisum : hi0 + hi1 + hi2 = D_gt1 + (W0 + W1 + W3 + u0 + u1 + u3) + n0)
    (hF0 : F0 ≤ hi0) (hF1 : F1 ≤ hi1) (hF2 : F2 ≤ hi2)
    (hC0 : hi0 - F0 ≤ W0 + W1 + W3 + u0 + u1 + u3)
    (hC1 : hi1 - F1 ≤ W0 + W1 + u0 + u1 + n0)
    (hC2 : hi2 - F2 ≤ W0 + W3 + u0 + u3 + n0) :
    ∃ n0_1 n0_3 m0 m1 m2 a0 a1 a2 b0 b1 c0 c2 : ℕ,
      n0_1 + n0_3 = n0 ∧
      m0 + m1 + m2 = W0 + W1 + W3 ∧
      W1 ≤ m0 + m1 ∧ W3 ≤ m2 + m0 ∧
      a0 + a1 + a2 = u0 ∧ b0 + b1 = u1 ∧ c0 + c2 = u3 ∧
      F0 + m0 + a0 + b0 + c0 = hi0 ∧
      F1 + n0_1 + m1 + a1 + b1 = hi1 ∧
      F2 + n0_3 + m2 + a2 + c2 = hi2 := by
  have hstepA : ∃ n0_1 n0_3 ta0 ta1 ta2 tb0 tb1 tc0 tc2 : ℕ,
      n0_1 + n0_3 = n0 ∧
      ta0 + ta1 + ta2 = W0 + u0 ∧ tb0 + tb1 = W1 + u1 ∧ tc0 + tc2 = W3 + u3 ∧
      F0 + ta0 + tb0 + tc0 = hi0 ∧
      F1 + n0_1 + ta1 + tb1 = hi1 ∧
      F2 + n0_3 + ta2 + tc2 = hi2 := by
    let r0 := hi0 - F0; let r1 := hi1 - F1; let r2 := hi2 - F2
    let P0 := W0 + u0; let P1 := W1 + u1; let P3 := W3 + u3
    have hn0_ex : ∃ n0_1 n0_3 : ℕ, n0_1 + n0_3 = n0 ∧ n0_1 ≤ r1 ∧ n0_3 ≤ r2 ∧
        r1 - n0_1 ≤ P0 + P1 ∧ r2 - n0_3 ≤ P0 + P3 := by
      refine ⟨max (r1 - (P0 + P1)) (n0 - r2), n0 - max (r1 - (P0 + P1)) (n0 - r2), ?_, ?_, ?_, ?_, ?_⟩ <;>
        (dsimp only [r0, r1, r2, P0, P1, P3]; clear * - hFsum hHisum hF0 hF1 hF2 hC0 hC1 hC2; omega)
    rcases hn0_ex with ⟨n0_1, n0_3, hn0s, hn1r, hn3r, hr1', hr2'⟩
    have hr_sum : r0 + (r1 - n0_1) + (r2 - n0_3) = P0 + P1 + P3 := by
      dsimp only [r0, r1, r2, P0, P1, P3]; clear * - hn0s hn1r hn3r hFsum hHisum hF0 hF1 hF2; omega
    let tb1 := min P1 (r1 - n0_1); let tb0 := P1 - tb1
    let tc2 := min P3 (r2 - n0_3); let tc0 := P3 - tc2
    let ta1 := (r1 - n0_1) - tb1; let ta2 := (r2 - n0_3) - tc2; let ta0 := P0 - ta1 - ta2
    refine ⟨n0_1, n0_3, ta0, ta1, ta2, tb0, tb1, tc0, tc2, hn0s, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [ta0, ta1, ta2, tb1, tc2]; clear * - hr_sum hr1' hr2'; omega
    · dsimp only [tb0, tb1]; omega
    · dsimp only [tc0, tc2]; omega
    · dsimp only [ta0, ta1, ta2, tb0, tb1, tc0, tc2, r0]; clear * - hr_sum hr1' hr2' hF0; omega
    · dsimp only [ta1, tb1, r1]; clear * - hn1r hr1' hF1; omega
    · dsimp only [ta2, tc2, r2]; clear * - hn3r hr2' hF2; omega
  rcases hstepA with ⟨n0_1, n0_3, ta0, ta1, ta2, tb0, tb1, tc0, tc2,
    hn0s, hta, htb, htc, hF0e, hF1e, hF2e⟩
  have hsplit3 : ∀ {x0 x1 x2 U W : ℕ}, x0 + x1 + x2 = W + U →
      ∃ a0 a1 a2 w0 w1 w2 : ℕ, a0 + a1 + a2 = U ∧ w0 + w1 + w2 = W ∧
        a0 + w0 = x0 ∧ a1 + w1 = x1 ∧ a2 + w2 = x2 := by
    intro x0 x1 x2 U W h
    have ha0 : ∃ a0 w0 : ℕ, a0 ≤ U ∧ a0 + w0 = x0 ∧ U - a0 ≤ x1 + x2 :=
      ⟨min U x0, x0 - min U x0, by omega, by omega, by omega⟩
    rcases ha0 with ⟨a0, w0, ha0U, h0, hrem⟩
    refine ⟨a0, min (U - a0) x1, (U - a0) - min (U - a0) x1, w0, x1 - min (U - a0) x1,
      x2 - ((U - a0) - min (U - a0) x1), ?_, ?_, h0, ?_, ?_⟩ <;> (clear * - h ha0U h0 hrem; omega)
  have hsplit2 : ∀ {x0 x1 U W : ℕ}, x0 + x1 = W + U →
      ∃ a0 a1 w0 w1 : ℕ, a0 + a1 = U ∧ w0 + w1 = W ∧ a0 + w0 = x0 ∧ a1 + w1 = x1 := by
    intro x0 x1 U W h
    refine ⟨min U x0, U - min U x0, x0 - min U x0, x1 - (U - min U x0), ?_, ?_, ?_, ?_⟩ <;>
      (clear * - h; omega)
  rcases hsplit3 hta with ⟨a0, a1, a2, w0_0, w0_1, w0_2, haU, haW, ha0, ha1, ha2⟩
  rcases hsplit2 htb with ⟨b0, b1, w1_0, w1_1, hbU, hbW, hb0, hb1⟩
  rcases hsplit2 htc with ⟨c0, c2, w3_0, w3_2, hcU, hcW, hc0, hc2⟩
  refine ⟨n0_1, n0_3, w0_0 + w1_0 + w3_0, w0_1 + w1_1, w0_2 + w3_2, a0, a1, a2, b0, b1, c0, c2,
    hn0s, by clear * - haW hbW hcW; omega, by clear * - hbW; omega, by clear * - hcW; omega,
    haU, hbU, hcU, by clear * - hF0e ha0 hb0 hc0; omega,
    by clear * - hF1e ha1 hb1; omega, by clear * - hF2e ha2 hc2; omega⟩


private lemma s5_pullback_ops_placed :
    ∀ (ops : List S5Op) (bag : List (S5Op × Fin 3)),
      (bag.map Prod.fst : Multiset S5Op) = (ops : Multiset S5Op) →
      ∃ placed : List (S5Op × Fin 3),
        placed.map Prod.fst = ops ∧
        (placed : Multiset (S5Op × Fin 3)) = (bag : Multiset (S5Op × Fin 3)) := by
  intro ops
  induction ops with
  | nil =>
    intro bag h
    have hnil : bag = [] := by
      have := congrArg Multiset.card h; simpa using this
    subst hnil; exact ⟨[], rfl, rfl⟩
  | cons op rest ih =>
    intro bag h
    have hmem : op ∈ bag.map Prod.fst := Multiset.mem_coe.mp (by rw [h]; simp)
    rcases List.mem_map.mp hmem with ⟨p, hp_mem, hp_fst⟩
    rcases List.append_of_mem hp_mem with ⟨A, B, rfl⟩
    have hms_bag : ((A ++ p :: B : List (S5Op × Fin 3)) : Multiset (S5Op × Fin 3)) =
        p ::ₘ ((A ++ B : List (S5Op × Fin 3)) : Multiset (S5Op × Fin 3)) := by
      simp
    have h' : ((A ++ B).map Prod.fst : Multiset S5Op) = (rest : Multiset S5Op) := by
      have h1 := congrArg (Multiset.map Prod.fst) hms_bag
      simp only [Multiset.map_cons, Multiset.map_coe, hp_fst] at h1
      rw [h1, ← Multiset.cons_coe] at h
      exact (Multiset.cons_inj_right op).mp h
    rcases ih (A ++ B) h' with ⟨pl, hpl_fst, hpl_ms⟩
    refine ⟨p :: pl, by simp [hp_fst, hpl_fst], ?_⟩
    rw [hms_bag, ← Multiset.cons_coe, hpl_ms]


private lemma s5_split_placed_over_lists :
    ∀ (Ls : List (List S5Op)) (bag : List (S5Op × Fin 3)),
      (bag.map Prod.fst : Multiset S5Op) = (Ls.flatten : Multiset S5Op) →
      ∃ (pls : List (List (S5Op × Fin 3))) (_ : pls.length = Ls.length),
        (∀ i (hi : i < Ls.length), (pls[i]'(by omega)).map Prod.fst = Ls[i]'hi) ∧
        (pls.flatten : Multiset (S5Op × Fin 3)) = (bag : Multiset (S5Op × Fin 3)) := by
  intro Ls
  induction Ls with
  | nil =>
    intro bag h
    have hnil : bag = [] := by
      have := congrArg Multiset.card h; simpa using this
    subst hnil; exact ⟨[], rfl, fun _ hi => by simp at hi, rfl⟩
  | cons L rest ih =>
    intro bag h
    have haux : ∀ (A B : List S5Op) (bg : List (S5Op × Fin 3)),
        (bg.map Prod.fst : Multiset S5Op) = ((A ++ B : List S5Op) : Multiset S5Op) →
        ∃ bg1 bg2 : List (S5Op × Fin 3),
          (bg1 : Multiset (S5Op × Fin 3)) + (bg2 : Multiset (S5Op × Fin 3)) = (bg : Multiset (S5Op × Fin 3)) ∧
          (bg1.map Prod.fst : Multiset S5Op) = (A : Multiset S5Op) ∧
          (bg2.map Prod.fst : Multiset S5Op) = (B : Multiset S5Op) := by
      intro A
      induction A with
      | nil => intro B bg hb; exact ⟨[], bg, by simp, rfl, by simpa using hb⟩
      | cons a ar iha =>
        intro B bg hb
        have hmem : a ∈ bg.map Prod.fst := Multiset.mem_coe.mp (by rw [hb]; simp)
        rcases List.mem_map.mp hmem with ⟨p, hp_mem, hp_fst⟩
        rcases List.append_of_mem hp_mem with ⟨X, Y, rfl⟩
        have hms : ((X ++ p :: Y : List (S5Op × Fin 3)) : Multiset (S5Op × Fin 3)) =
            p ::ₘ ((X ++ Y : List (S5Op × Fin 3)) : Multiset (S5Op × Fin 3)) := by
          simp
        have h' : ((X ++ Y).map Prod.fst : Multiset S5Op) = ((ar ++ B : List S5Op) : Multiset S5Op) := by
          have h1 := congrArg (Multiset.map Prod.fst) hms
          simp only [Multiset.map_cons, Multiset.map_coe, hp_fst] at h1
          rw [h1, List.cons_append, ← Multiset.cons_coe] at hb
          exact (Multiset.cons_inj_right a).mp hb
        rcases iha B (X ++ Y) h' with ⟨bg1, bg2, hsum, h1, h2⟩
        refine ⟨p :: bg1, bg2, ?_, ?_, h2⟩
        · rw [hms, ← Multiset.cons_coe, Multiset.cons_add, hsum]
        · simp only [List.map_cons, ← Multiset.cons_coe, hp_fst, h1]
    rcases haux L rest.flatten bag (by simpa [List.flatten_cons] using h) with ⟨bg1, bg2, hbg_sum, hbg1, hbg2⟩
    rcases s5_pullback_ops_placed L bg1 hbg1 with ⟨pl1, hpl1_fst, hpl1_ms⟩
    rcases ih bg2 hbg2 with ⟨pls, hplsl, hpls_get, hpls_ms⟩
    refine ⟨pl1 :: pls, by simp [hplsl], ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => simpa using hpl1_fst
      | succ j => exact hpls_get j (by simp at hi; omega)
    · rw [List.flatten_cons, ← Multiset.coe_add, hpl1_ms, hpls_ms, hbg_sum]


private lemma s5_assign_1ops_2 (L : List S5Op) (f0 f1 : Fin 3) (hne : f0 ≠ f1)
    (h1 : ∀ op ∈ L, s5OpDF op = 1) {c0 c1 : ℕ} (hsum : c0 + c1 = L.length) :
    ∃ pl : List (S5Op × Fin 3),
      pl.map Prod.fst = L ∧
      (∀ p ∈ pl, p.2 = f0 ∨ p.2 = f1) ∧
      (pl.map (fun p : S5Op × Fin 3 => if p.2 = f0 then s5OpDF p.1 else 0)).sum = c0 ∧
      (pl.map (fun p : S5Op × Fin 3 => if p.2 = f1 then s5OpDF p.1 else 0)).sum = c1 ∧
      (∀ f : Fin 3, f ≠ f0 → f ≠ f1 → (pl.map (fun p : S5Op × Fin 3 => if p.2 = f then s5OpDF p.1 else 0)).sum = 0) := by
  let L0 := L.take c0
  let L1 := L.drop c0
  let pl := L0.map (fun op => (op, f0)) ++ L1.map (fun op => (op, f1))
  have hlen0 : L0.length = c0 := by simp [L0]; omega
  have hlen1 : L1.length = c1 := by simp [L1]; omega
  have hsum_1 : ∀ (K : List S5Op), (∀ op ∈ K, s5OpDF op = 1) → (K.map s5OpDF).sum = K.length := by
    intro K hK; induction K with | nil => simp | cons a r ih =>
      simp [hK a (by simp), ih (fun x hx => hK x (by simp [hx]))]; omega
  have hmap_f : ∀ (K : List S5Op) (t f : Fin 3), (∀ op ∈ K, s5OpDF op = 1) →
      ((K.map (fun op => (op, t))).map (fun p => if p.2 = f then s5OpDF p.1 else 0)).sum =
      if t = f then K.length else 0 := by
    intro K t f hK; induction K with
    | nil => simp
    | cons a r ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, hK a (by simp),
        ih (fun x hx => hK x (by simp [hx]))]; split_ifs <;> omega
  refine ⟨pl, ?_, ?_, ?_, ?_, ?_⟩
  · simp [pl, L0, L1, List.map_append, Function.comp_def, List.take_append_drop]
  · intro p hp; simp only [pl, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · simp only [pl, List.map_append, List.sum_append]
    rw [hmap_f L0 f0 f0 (fun op hop => h1 op (List.mem_of_mem_take hop)),
        hmap_f L1 f1 f0 (fun op hop => h1 op (List.mem_of_mem_drop hop))]
    simp [hlen0, hne.symm]
  · simp only [pl, List.map_append, List.sum_append]
    rw [hmap_f L0 f0 f1 (fun op hop => h1 op (List.mem_of_mem_take hop)),
        hmap_f L1 f1 f1 (fun op hop => h1 op (List.mem_of_mem_drop hop))]
    simp [hlen1, hne]
  · intro f hf0 hf1
    simp only [pl, List.map_append, List.sum_append]
    rw [hmap_f L0 f0 f (fun op hop => h1 op (List.mem_of_mem_take hop)),
        hmap_f L1 f1 f (fun op hop => h1 op (List.mem_of_mem_drop hop))]
    simp [hf0.symm, hf1.symm]


private lemma s5_assign_1ops_3 (L : List S5Op)
    (h1 : ∀ op ∈ L, s5OpDF op = 1) {c0 c1 c2 : ℕ} (hsum : c0 + c1 + c2 = L.length) :
    ∃ pl : List (S5Op × Fin 3),
      pl.map Prod.fst = L ∧
      (pl.map (fun p : S5Op × Fin 3 => if p.2 = 0 then s5OpDF p.1 else 0)).sum = c0 ∧
      (pl.map (fun p : S5Op × Fin 3 => if p.2 = 1 then s5OpDF p.1 else 0)).sum = c1 ∧
      (pl.map (fun p : S5Op × Fin 3 => if p.2 = 2 then s5OpDF p.1 else 0)).sum = c2 := by
  let L0 := L.take c0
  let L12 := L.drop c0
  rcases s5_assign_1ops_2 L12 1 2 (by decide) (fun op hop => h1 op (List.mem_of_mem_drop hop))
      (c0 := c1) (c1 := c2) (by simp [L12]; omega) with ⟨pl12, hfst12, _, h1s, h2s, h0s⟩
  have hmap_f : ∀ (K : List S5Op) (t f : Fin 3), (∀ op ∈ K, s5OpDF op = 1) →
      ((K.map (fun op => (op, t))).map (fun p => if p.2 = f then s5OpDF p.1 else 0)).sum =
      if t = f then K.length else 0 := by
    intro K t f hK; induction K with
    | nil => simp
    | cons a r ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, hK a (by simp),
        ih (fun x hx => hK x (by simp [hx]))]; split_ifs <;> omega
  refine ⟨L0.map (fun op => (op, (0 : Fin 3))) ++ pl12, ?_, ?_, ?_, ?_⟩
  · simp [List.map_append, Function.comp_def, hfst12, L0, L12, List.take_append_drop]
  · simp only [List.map_append, List.sum_append]
    rw [hmap_f L0 0 0 (fun op hop => h1 op (List.mem_of_mem_take hop)), h0s 0 (by decide) (by decide)]
    simp [L0]; omega
  · simp only [List.map_append, List.sum_append]
    rw [hmap_f L0 0 1 (fun op hop => h1 op (List.mem_of_mem_take hop)), h1s]; simp
  · simp only [List.map_append, List.sum_append]
    rw [hmap_f L0 0 2 (fun op hop => h1 op (List.mem_of_mem_take hop)), h2s]; simp


private lemma list_subset_sum_interval :
    ∀ (L : List S5Op) {D_max lo hi : ℕ},
      1 ≤ D_max → (∀ op ∈ L, s5OpDF op ≤ D_max) →
      lo ≤ (L.map s5OpDF).sum → lo + (D_max - 1) ≤ hi →
      ∃ L1 L2 : List S5Op,
        (L1 : Multiset S5Op) + (L2 : Multiset S5Op) = (L : Multiset S5Op) ∧
        lo ≤ (L1.map s5OpDF).sum ∧ (L1.map s5OpDF).sum ≤ hi ∧
        (L1.map s5OpDF).sum ≤ lo + (D_max - 1) := by
  intro L
  induction L with
  | nil =>
    intro D_max lo hi _ _ hlo hhi
    simp at hlo; subst hlo
    exact ⟨[], [], by simp, le_rfl, by simp, by simp⟩
  | cons op rest ih =>
    intro D_max lo hi hD1 hbd hlo hhi
    by_cases h0 : lo = 0
    · subst h0; exact ⟨[], op :: rest, by simp, le_rfl, by simp, by simp⟩
    · have hop := hbd op (by simp)
      simp only [List.map_cons, List.sum_cons] at hlo
      by_cases hge : lo ≤ s5OpDF op
      · exact ⟨[op], rest, by simp [← Multiset.cons_coe], by simpa using hge, by simp; omega, by simp; omega⟩
      · rcases ih (D_max := D_max) (lo := lo - s5OpDF op) (hi := hi - s5OpDF op) hD1
            (fun x hx => hbd x (by simp [hx])) (by omega) (by omega) with ⟨L1, L2, hms, h1, h2, h3⟩
        refine ⟨op :: L1, L2, ?_, ?_, ?_, ?_⟩
        · simp only [← Multiset.cons_coe, Multiset.cons_add, hms]
        · simp only [List.map_cons, List.sum_cons]; omega
        · simp only [List.map_cons, List.sum_cons]; omega
        · simp only [List.map_cons, List.sum_cons]; omega


private lemma s5_flip_one_to_0 {f_src : Fin 3} (hfne : f_src ≠ 0) {D_src : ℕ} :
    ∀ (pl : List (S5Op × Fin 3)),
      (∀ p ∈ pl, (p.2 = 0 ∨ p.2 = f_src) ∧ 1 ≤ s5OpDF p.1 ∧ s5OpDF p.1 ≤ D_src) →
      0 < (pl.map (fun p : S5Op × Fin 3 => if p.2 = f_src then s5OpDF p.1 else 0)).sum →
      ∃ (pl' : List (S5Op × Fin 3)) (v : ℕ),
        1 ≤ v ∧ v ≤ D_src ∧
        pl'.map Prod.fst = pl.map Prod.fst ∧
        (∀ p ∈ pl', p.2 = 0 ∨ p.2 = f_src) ∧
        (pl'.map (fun p : S5Op × Fin 3 => if p.2 = 0 then s5OpDF p.1 else 0)).sum =
          (pl.map (fun p : S5Op × Fin 3 => if p.2 = 0 then s5OpDF p.1 else 0)).sum + v ∧
        (pl'.map (fun p : S5Op × Fin 3 => if p.2 = f_src then s5OpDF p.1 else 0)).sum + v =
          (pl.map (fun p : S5Op × Fin 3 => if p.2 = f_src then s5OpDF p.1 else 0)).sum ∧
        (∀ f : Fin 3, f ≠ 0 → f ≠ f_src →
          (pl'.map (fun p : S5Op × Fin 3 => if p.2 = f then s5OpDF p.1 else 0)).sum =
            (pl.map (fun p : S5Op × Fin 3 => if p.2 = f then s5OpDF p.1 else 0)).sum) := by
  intro pl
  induction pl with
  | nil => intro _ hpos; simp at hpos
  | cons p rest ih =>
    intro hvalid hpos
    have hp := hvalid p (by simp)
    rcases hp.1 with hp0 | hpf
    · simp only [List.map_cons, List.sum_cons, hp0, hfne.symm, ↓reduceIte, zero_add] at hpos
      rcases ih (fun q hq => hvalid q (by simp [hq])) hpos with ⟨rest', v, hv1, hvD, hfst, hfac, hs0, hsf, hso⟩
      refine ⟨p :: rest', v, hv1, hvD, by simp [hfst], ?_, ?_, ?_, ?_⟩
      · intro q hq; rcases List.mem_cons.mp hq with rfl | hqr; exact Or.inl hp0; exact hfac q hqr
      · simp only [List.map_cons, List.sum_cons, hs0]; omega
      · simp only [List.map_cons, List.sum_cons, hp0, hfne.symm, ↓reduceIte, zero_add]; exact hsf
      · intro f hf0 hff; simp only [List.map_cons, List.sum_cons, hso f hf0 hff]
    · refine ⟨(p.1, 0) :: rest, s5OpDF p.1, hp.2.1, hp.2.2, by simp, ?_, ?_, ?_, ?_⟩
      · intro q hq; rcases List.mem_cons.mp hq with rfl | hqr; exact Or.inl rfl; exact (hvalid q (by simp [hqr])).1
      · simp only [List.map_cons, List.sum_cons, hpf, hfne, ↓reduceIte, zero_add]; omega
      · simp only [List.map_cons, List.sum_cons, hpf, hfne.symm, ↓reduceIte, zero_add]; omega
      · intro f hf0 hff; simp only [List.map_cons, List.sum_cons, hpf, hf0.symm, hff.symm, ↓reduceIte]


private lemma s5_shift_face_to_0 {D1 D3 lo0 hi0 lo1 lo2 : ℕ}
    (hD1 : 1 ≤ D1) (hD3 : 1 ≤ D3) (hCap0_1 : lo0 + (D1 - 1) ≤ hi0) (hCap0_3 : lo0 + (D3 - 1) ≤ hi0) :
    ∀ (fuel : ℕ) (pl1 pl3 : List (S5Op × Fin 3)),
      let F0 := (pl1.map (fun p : S5Op × Fin 3 => if p.2 = 0 then s5OpDF p.1 else 0)).sum +
        (pl3.map (fun p : S5Op × Fin 3 => if p.2 = 0 then s5OpDF p.1 else 0)).sum
      let F1 := (pl1.map (fun p : S5Op × Fin 3 => if p.2 = 1 then s5OpDF p.1 else 0)).sum
      let F2 := (pl3.map (fun p : S5Op × Fin 3 => if p.2 = 2 then s5OpDF p.1 else 0)).sum
      F1 + F2 ≤ fuel →
      (∀ p ∈ pl1, (p.2 = 0 ∨ p.2 = 1) ∧ 1 ≤ s5OpDF p.1 ∧ s5OpDF p.1 ≤ D1) →
      (∀ p ∈ pl3, (p.2 = 0 ∨ p.2 = 2) ∧ 1 ≤ s5OpDF p.1 ∧ s5OpDF p.1 ≤ D3) →
      F0 ≤ hi0 →
      ∃ pl1' pl3' : List (S5Op × Fin 3),
        let F0' := (pl1'.map (fun p : S5Op × Fin 3 => if p.2 = 0 then s5OpDF p.1 else 0)).sum +
          (pl3'.map (fun p : S5Op × Fin 3 => if p.2 = 0 then s5OpDF p.1 else 0)).sum
        let F1' := (pl1'.map (fun p : S5Op × Fin 3 => if p.2 = 1 then s5OpDF p.1 else 0)).sum
        let F2' := (pl3'.map (fun p : S5Op × Fin 3 => if p.2 = 2 then s5OpDF p.1 else 0)).sum
        pl1'.map Prod.fst = pl1.map Prod.fst ∧ pl3'.map Prod.fst = pl3.map Prod.fst ∧
        (∀ p ∈ pl1', p.2 = 0 ∨ p.2 = 1) ∧ (∀ p ∈ pl3', p.2 = 0 ∨ p.2 = 2) ∧
        F0' + F1' + F2' = F0 + F1 + F2 ∧ F0' ≤ hi0 ∧ F1' ≤ F1 ∧ F2' ≤ F2 ∧
        (lo1 ≤ F1 → lo1 ≤ F1') ∧ (lo2 ≤ F2 → lo2 ≤ F2') ∧
        (F1 < lo1 → F1' = F1) ∧ (F2 < lo2 → F2' = F2) ∧
        (lo0 ≤ F0' ∨
          ((lo1 = 0 → F1' = 0) ∧ (lo2 = 0 → F2' = 0) ∧
           F1' < lo1 + D1 ∧ F2' < lo2 + D3)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro pl1 pl3 F0 F1 F2 hfuel h1 h3 hF0
    have hF1 : F1 = 0 := by clear * - hfuel; omega
    have hF2 : F2 = 0 := by clear * - hfuel; omega
    exact ⟨pl1, pl3, rfl, rfl, fun p hp => (h1 p hp).1, fun p hp => (h3 p hp).1,
      rfl, hF0, le_rfl, le_rfl, id, id, fun _ => rfl, fun _ => rfl,
      Or.inr ⟨fun _ => hF1, fun _ => hF2, by omega, by omega⟩⟩
  | succ fuel ih =>
    intro pl1 pl3 F0 F1 F2 hfuel h1 h3 hF0
    by_cases hdone : lo0 ≤ F0
    · exact ⟨pl1, pl3, rfl, rfl, fun p hp => (h1 p hp).1, fun p hp => (h3 p hp).1,
        rfl, hF0, le_rfl, le_rfl, id, id, fun _ => rfl, fun _ => rfl, Or.inl hdone⟩
    · by_cases hflip2 : (lo2 = 0 ∧ 0 < F2) ∨ (lo2 + D3 ≤ F2)
      · have hF2_pos : 0 < F2 := by rcases hflip2 with ⟨_, h⟩ | h; exact h; omega
        rcases s5_flip_one_to_0 (f_src := 2) (by decide) pl3 h3 hF2_pos with
          ⟨pl3_next, v, hv1, hvD, hfst3, hfac3, hs0_3, hsf_3, _⟩
        have h3' : ∀ p ∈ pl3_next, (p.2 = 0 ∨ p.2 = 2) ∧ 1 ≤ s5OpDF p.1 ∧ s5OpDF p.1 ≤ D3 := by
          intro p hp
          have hmem : p.1 ∈ pl3.map Prod.fst := hfst3 ▸ List.mem_map_of_mem hp
          rcases List.mem_map.mp hmem with ⟨q, hq, hqeq⟩
          exact ⟨hfac3 p hp, by rw [← hqeq]; exact (h3 q hq).2.1, by rw [← hqeq]; exact (h3 q hq).2.2⟩
        rcases ih pl1 pl3_next (by dsimp only [F1, F2] at hfuel ⊢; omega) h1 h3'
            (by dsimp only [F0] at hdone ⊢; omega) with
          ⟨pl1', pl3', h1f, h3f, hf1, hf3, htot, hF0', hF1le, hF2le, hlo1, hlo2, hlt1, hlt2, hexit⟩
        refine ⟨pl1', pl3', h1f, h3f.trans hfst3, hf1, hf3, by dsimp only [F0, F1, F2] at *; omega,
          hF0', hF1le, by dsimp only [F2] at *; omega, hlo1,
          fun h => hlo2 (by rcases hflip2 with ⟨hz, _⟩ | hge <;> (dsimp only [F2] at *; omega)),
          hlt1, fun h => by exfalso; rcases hflip2 with ⟨hz, _⟩ | hge <;> (dsimp only [F2] at *; omega), hexit⟩
      · by_cases hflip1 : (lo1 = 0 ∧ 0 < F1) ∨ (lo1 + D1 ≤ F1)
        · have hF1_pos : 0 < F1 := by rcases hflip1 with ⟨_, h⟩ | h; exact h; omega
          rcases s5_flip_one_to_0 (f_src := 1) (by decide) pl1 h1 hF1_pos with
            ⟨pl1_next, v, hv1, hvD, hfst1, hfac1, hs0_1, hsf_1, _⟩
          have h1' : ∀ p ∈ pl1_next, (p.2 = 0 ∨ p.2 = 1) ∧ 1 ≤ s5OpDF p.1 ∧ s5OpDF p.1 ≤ D1 := by
            intro p hp
            have hmem : p.1 ∈ pl1.map Prod.fst := hfst1 ▸ List.mem_map_of_mem hp
            rcases List.mem_map.mp hmem with ⟨q, hq, hqeq⟩
            exact ⟨hfac1 p hp, by rw [← hqeq]; exact (h1 q hq).2.1, by rw [← hqeq]; exact (h1 q hq).2.2⟩
          rcases ih pl1_next pl3 (by dsimp only [F1, F2] at hfuel ⊢; omega) h1' h3
              (by dsimp only [F0] at hdone ⊢; omega) with
            ⟨pl1', pl3', h1f, h3f, hf1, hf3, htot, hF0', hF1le, hF2le, hlo1, hlo2, hlt1, hlt2, hexit⟩
          refine ⟨pl1', pl3', h1f.trans hfst1, h3f, hf1, hf3, by dsimp only [F0, F1, F2] at *; omega,
            hF0', by dsimp only [F1] at *; omega, hF2le,
            fun h => hlo1 (by rcases hflip1 with ⟨hz, _⟩ | hge <;> (dsimp only [F1] at *; omega)),
            hlo2, fun h => by exfalso; rcases hflip1 with ⟨hz, _⟩ | hge <;> (dsimp only [F1] at *; omega), hlt2, hexit⟩
        · exact ⟨pl1, pl3, rfl, rfl, fun p hp => (h1 p hp).1, fun p hp => (h3 p hp).1,
            rfl, hF0, le_rfl, le_rfl, id, id, fun _ => rfl, fun _ => rfl,
            Or.inr ⟨fun h => by dsimp only [F1] at *; omega, fun h => by dsimp only [F2] at *; omega,
              by dsimp only [F1] at *; omega, by dsimp only [F2] at *; omega⟩⟩


private lemma s5_place_hub_ops_box (ops0 : List S5Op) {D0 need0 need1 need2 cap0 cap1 cap2 slack : ℕ}
    (hD0 : 1 ≤ D0) (hbd : ∀ op ∈ ops0, s5OpDF op ≤ D0)
    (hsum : cap0 + cap1 + cap2 = (ops0.map s5OpDF).sum + slack)
    (hn0 : need0 ≤ cap0) (hn1 : need1 ≤ cap1) (hn2 : need2 ≤ cap2)
    (h2D : 2 * (D0 - 1) ≤ slack)
    (hw0 : 0 < need0 → D0 - 1 ≤ cap0 - need0)
    (hw1 : 0 < need1 → D0 - 1 ≤ cap1 - need1)
    (hw2 : 0 < need2 → D0 - 1 ≤ cap2 - need2)
    (hsum0 : need0 ≤ (ops0.map s5OpDF).sum)
    (hsum1 : need1 ≤ (ops0.map s5OpDF).sum)
    (hsum2 : need2 ≤ (ops0.map s5OpDF).sum)
    (h01 : 0 < need0 → 0 < need1 → need0 + need1 + (D0 - 1) ≤ (ops0.map s5OpDF).sum)
    (h02 : 0 < need0 → 0 < need2 → need0 + need2 + (D0 - 1) ≤ (ops0.map s5OpDF).sum)
    (h12 : 0 < need1 → 0 < need2 → need1 + need2 + (D0 - 1) ≤ (ops0.map s5OpDF).sum)
    (h012 : 0 < need0 → 0 < need1 → 0 < need2 → need0 + need1 + need2 + 2 * (D0 - 1) ≤ (ops0.map s5OpDF).sum) :
    ∃ pl0 : List (S5Op × Fin 3),
      pl0.map Prod.fst = ops0 ∧
      need0 ≤ (pl0.map (fun p : S5Op × Fin 3 => if p.2 = 0 then s5OpDF p.1 else 0)).sum ∧
      (pl0.map (fun p : S5Op × Fin 3 => if p.2 = 0 then s5OpDF p.1 else 0)).sum ≤ cap0 ∧
      need1 ≤ (pl0.map (fun p : S5Op × Fin 3 => if p.2 = 1 then s5OpDF p.1 else 0)).sum ∧
      (pl0.map (fun p : S5Op × Fin 3 => if p.2 = 1 then s5OpDF p.1 else 0)).sum ≤ cap1 ∧
      need2 ≤ (pl0.map (fun p : S5Op × Fin 3 => if p.2 = 2 then s5OpDF p.1 else 0)).sum ∧
      (pl0.map (fun p : S5Op × Fin 3 => if p.2 = 2 then s5OpDF p.1 else 0)).sum ≤ cap2 := by
  have hmap_const : ∀ (L : List S5Op) (f0 f : Fin 3),
      ((L.map (fun op => (op, f0))).map (fun p => if p.2 = f then s5OpDF p.1 else 0)).sum =
      if f0 = f then (L.map s5OpDF).sum else 0 := by
    intro L f0 f; induction L with
    | nil => simp
    | cons a r ih => simp only [List.map_cons, List.sum_cons, ih]; split_ifs <;> omega
  -- Extract L0 (for face 0) if need0 > 0, then L1 (for face 1) if need1 > 0, then L2 (for face 2) if need2 > 0.
  have hstep0 : ∃ L0 R0 : List S5Op,
      (L0 : Multiset S5Op) + (R0 : Multiset S5Op) = (ops0 : Multiset S5Op) ∧
      need0 ≤ (L0.map s5OpDF).sum ∧ (L0.map s5OpDF).sum ≤ cap0 ∧
      (need0 = 0 → L0 = []) ∧
      (0 < need0 → (L0.map s5OpDF).sum ≤ need0 + (D0 - 1)) := by
    by_cases h0 : need0 = 0
    · exact ⟨[], ops0, by simp, by simp; omega, by simp, fun _ => rfl, fun hp => by omega⟩
    · rcases list_subset_sum_interval ops0 (hi := cap0) hD0 hbd hsum0 (by have := hw0 (by omega); omega) with
        ⟨L0, R0, hms, h1, h2, h3⟩
      exact ⟨L0, R0, hms, h1, h2, fun hz => by omega, fun _ => h3⟩
  rcases hstep0 with ⟨L0, R0, hms0, hL0_lo, hL0_hi, hL0_z, hL0_tight⟩
  have hR0_sum : (L0.map s5OpDF).sum + (R0.map s5OpDF).sum = (ops0.map s5OpDF).sum := by
    simpa [Multiset.map_add, Multiset.sum_add] using congrArg (fun m => (m.map s5OpDF).sum) hms0
  have hR0_bd : ∀ op ∈ R0, s5OpDF op ≤ D0 := fun op hop =>
    hbd op (Multiset.mem_coe.mp (by rw [← hms0]; simp [hop]))
  have hstep1 : ∃ L1 R1 : List S5Op,
      (L1 : Multiset S5Op) + (R1 : Multiset S5Op) = (R0 : Multiset S5Op) ∧
      need1 ≤ (L1.map s5OpDF).sum ∧ (L1.map s5OpDF).sum ≤ cap1 ∧
      (need1 = 0 → L1 = []) ∧
      (0 < need1 → (L1.map s5OpDF).sum ≤ need1 + (D0 - 1)) := by
    by_cases h1 : need1 = 0
    · exact ⟨[], R0, by simp, by simp; omega, by simp, fun _ => rfl, fun hp => by omega⟩
    · have hR0_ge : need1 ≤ (R0.map s5OpDF).sum := by
        by_cases h0 : need0 = 0
        · rw [hL0_z h0] at hR0_sum; simp at hR0_sum; omega
        · have := hL0_tight (by omega); have := h01 (by omega) (by omega); omega
      rcases list_subset_sum_interval R0 (hi := cap1) hD0 hR0_bd hR0_ge (by have := hw1 (by omega); omega) with
        ⟨L1, R1, hms, ha, hb, hc⟩
      exact ⟨L1, R1, hms, ha, hb, fun hz => by omega, fun _ => hc⟩
  rcases hstep1 with ⟨L1, R1, hms1, hL1_lo, hL1_hi, hL1_z, hL1_tight⟩
  have hR1_sum : (L1.map s5OpDF).sum + (R1.map s5OpDF).sum = (R0.map s5OpDF).sum := by
    simpa [Multiset.map_add, Multiset.sum_add] using congrArg (fun m => (m.map s5OpDF).sum) hms1
  have hR1_bd : ∀ op ∈ R1, s5OpDF op ≤ D0 := fun op hop =>
    hR0_bd op (Multiset.mem_coe.mp (by rw [← hms1]; simp [hop]))
  have hstep2 : ∃ L2 R2 : List S5Op,
      (L2 : Multiset S5Op) + (R2 : Multiset S5Op) = (R1 : Multiset S5Op) ∧
      need2 ≤ (L2.map s5OpDF).sum ∧ (L2.map s5OpDF).sum ≤ cap2 := by
    by_cases h2 : need2 = 0
    · exact ⟨[], R1, by simp, by simp; omega, by simp⟩
    · have hR1_ge : need2 ≤ (R1.map s5OpDF).sum := by
        by_cases h0 : need0 = 0
        · rw [hL0_z h0] at hR0_sum; simp at hR0_sum
          by_cases h1 : need1 = 0
          · rw [hL1_z h1] at hR1_sum; simp at hR1_sum; omega
          · have := hL1_tight (by omega); have := h12 (by omega) (by omega); omega
        · have ht0 := hL0_tight (by omega)
          by_cases h1 : need1 = 0
          · rw [hL1_z h1] at hR1_sum; simp at hR1_sum
            have := h02 (by omega) (by omega); omega
          · have ht1 := hL1_tight (by omega)
            have := h012 (by omega) (by omega) (by omega); omega
      rcases list_subset_sum_interval R1 (hi := cap2) hD0 hR1_bd hR1_ge (by have := hw2 (by omega); omega) with
        ⟨L2, R2, hms, ha, hb, _⟩
      exact ⟨L2, R2, hms, ha, hb⟩
  rcases hstep2 with ⟨L2, R2, hms2, hL2_lo, hL2_hi⟩
  have hR2_sum : (L2.map s5OpDF).sum + (R2.map s5OpDF).sum = (R1.map s5OpDF).sum := by
    simpa [Multiset.map_add, Multiset.sum_add] using congrArg (fun m => (m.map s5OpDF).sum) hms2
  have hR2_bd : ∀ op ∈ R2, s5OpDF op ≤ D0 := fun op hop =>
    hR1_bd op (Multiset.mem_coe.mp (by rw [← hms2]; simp [hop]))
  rcases s5_place_ops_3 R2 (f1 := 1) (f2 := 2) (f0 := 0) (by decide) (by decide) (by decide)
      hD0 hR2_bd (cap1 := cap1 - (L1.map s5OpDF).sum) (cap2 := cap2 - (L2.map s5OpDF).sum)
      (cap0 := cap0 - (L0.map s5OpDF).sum)
      (by clear * - hsum hR0_sum hR1_sum hR2_sum hL0_hi hL1_hi hL2_hi h2D; omega) with
    ⟨plR, hplR_fst, hplR1, hplR2, hplR0⟩
  let bag := L0.map (fun op => (op, (0 : Fin 3))) ++ L1.map (fun op => (op, (1 : Fin 3))) ++
    L2.map (fun op => (op, (2 : Fin 3))) ++ plR
  have hbag_fst : (bag.map Prod.fst : Multiset S5Op) = (ops0 : Multiset S5Op) := by
    have h1 : (bag.map Prod.fst : Multiset S5Op) =
        (L0 : Multiset S5Op) + ((L1 : Multiset S5Op) + ((L2 : Multiset S5Op) + (R2 : Multiset S5Op))) := by
      simp only [bag, List.map_append, ← Multiset.coe_add, List.map_map, Function.comp_def, List.map_id', hplR_fst]
      abel
    rw [h1, hms2, hms1, hms0]
  rcases s5_pullback_ops_placed ops0 bag hbag_fst with ⟨pl0, hpl0_fst, hpl0_ms⟩
  have hpl0_sum : ∀ f : Fin 3,
      (pl0.map (fun p => if p.2 = f then s5OpDF p.1 else 0)).sum =
      (bag.map (fun p => if p.2 = f then s5OpDF p.1 else 0)).sum := fun f => by
    simpa using congrArg (fun m : Multiset (S5Op × Fin 3) =>
      (m.map (fun p => if p.2 = f then s5OpDF p.1 else 0)).sum) hpl0_ms
  refine ⟨pl0, hpl0_fst, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hpl0_sum 0]; dsimp only [bag]; simp only [List.map_append, List.sum_append]
    rw [hmap_const L0 0 0, hmap_const L1 1 0, hmap_const L2 2 0]; simp; omega
  · rw [hpl0_sum 0]; dsimp only [bag]; simp only [List.map_append, List.sum_append]
    rw [hmap_const L0 0 0, hmap_const L1 1 0, hmap_const L2 2 0]; simp; omega
  · rw [hpl0_sum 1]; dsimp only [bag]; simp only [List.map_append, List.sum_append]
    rw [hmap_const L0 0 1, hmap_const L1 1 1, hmap_const L2 2 1]; simp; omega
  · rw [hpl0_sum 1]; dsimp only [bag]; simp only [List.map_append, List.sum_append]
    rw [hmap_const L0 0 1, hmap_const L1 1 1, hmap_const L2 2 1]; simp; omega
  · rw [hpl0_sum 2]; dsimp only [bag]; simp only [List.map_append, List.sum_append]
    rw [hmap_const L0 0 2, hmap_const L1 1 2, hmap_const L2 2 2]; simp; omega
  · rw [hpl0_sum 2]; dsimp only [bag]; simp only [List.map_append, List.sum_append]
    rw [hmap_const L0 0 2, hmap_const L1 1 2, hmap_const L2 2 2]; simp; omega


private lemma s5_place_gt1_step1 (ops0 ops1 ops3 : List S5Op)
    {D0 D1 D3 hi0 hi1 hi2 W0 W1 W3 u0 u1 u3 n0 : ℕ}
    (hD1 : 1 ≤ D1) (hD3 : 1 ≤ D3)
    (hbd1 : ∀ op ∈ ops1, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ D1)
    (hbd3 : ∀ op ∈ ops3, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ D3)
    (hHisum : hi0 + hi1 + hi2 =
      (ops0.map s5OpDF).sum + (ops1.map s5OpDF).sum + (ops3.map s5OpDF).sum +
      (W0 + W1 + W3 + u0 + u1 + u3) + n0)
    (hCap1 : 0 < hi1 - (W0 + W1 + u0 + u1 + n0) →
      max D0 D1 - 1 ≤ W0 + W1 + u0 + u1 + n0)
    (hCap2 : 0 < hi2 - (W0 + W3 + u0 + u3 + n0) →
      max D0 D3 - 1 ≤ W0 + W3 + u0 + u3 + n0)
    (hD13_ov : hi1 < (ops1.map s5OpDF).sum → hi2 < (ops3.map s5OpDF).sum →
      min hi1 (D1 - 1) + min hi2 (D3 - 1) ≤ (ops0.map s5OpDF).sum + (W0 + W1 + W3 + u0 + u1 + u3) + n0 ∨
      ∃ pl1 pl3 : List (S5Op × Fin 3),
        pl1.map Prod.fst = ops1 ∧ pl3.map Prod.fst = ops3 ∧
        (∀ p ∈ pl1, p.2 = 0 ∨ p.2 = 1) ∧ (∀ p ∈ pl3, p.2 = 0 ∨ p.2 = 2) ∧
        (pl1.map (fun p : S5Op × Fin 3 => if p.2 = 1 then s5OpDF p.1 else 0)).sum ≤ hi1 ∧
        (pl3.map (fun p : S5Op × Fin 3 => if p.2 = 2 then s5OpDF p.1 else 0)).sum ≤ hi2 ∧
        (pl1.map (fun p : S5Op × Fin 3 => if p.2 = 0 then s5OpDF p.1 else 0)).sum +
          (pl3.map (fun p : S5Op × Fin 3 => if p.2 = 0 then s5OpDF p.1 else 0)).sum ≤ hi0 ∧
        hi1 - (W0 + W1 + u0 + u1 + n0) ≤ (pl1.map (fun p : S5Op × Fin 3 => if p.2 = 1 then s5OpDF p.1 else 0)).sum ∧
        hi2 - (W0 + W3 + u0 + u3 + n0) ≤ (pl3.map (fun p : S5Op × Fin 3 => if p.2 = 2 then s5OpDF p.1 else 0)).sum)
    (hO1ov : hi1 < (ops1.map s5OpDF).sum →
      ((ops1.map s5OpDF).sum + (D1 - 1) ≤ hi0 + hi1 ∨
        ((ops1.map s5OpDF).sum ≤ hi0 ∧ hi1 ≤ W0 + W1 + u0 + u1 + n0 ∧ (ops3.map s5OpDF).sum ≤ hi2)) ∨
      ((ops3.map s5OpDF).sum ≤ hi2 ∧
        ∃ pl1 : List (S5Op × Fin 3), pl1.map Prod.fst = ops1 ∧ (∀ p ∈ pl1, p.2 = 0 ∨ p.2 = 1) ∧
          (pl1.map (fun p : S5Op × Fin 3 => if p.2 = 0 then s5OpDF p.1 else 0)).sum ≤ hi0 ∧
          (pl1.map (fun p : S5Op × Fin 3 => if p.2 = 1 then s5OpDF p.1 else 0)).sum ≤ hi1 ∧
          hi1 - (W0 + W1 + u0 + u1 + n0) ≤ (pl1.map (fun p : S5Op × Fin 3 => if p.2 = 1 then s5OpDF p.1 else 0)).sum))
    (hO3ov : hi2 < (ops3.map s5OpDF).sum →
      ((ops3.map s5OpDF).sum + (D3 - 1) ≤ hi0 + hi2 ∨
        ((ops3.map s5OpDF).sum ≤ hi0 ∧ hi2 ≤ W0 + W3 + u0 + u3 + n0 ∧ (ops1.map s5OpDF).sum ≤ hi1)) ∨
      ((ops1.map s5OpDF).sum ≤ hi1 ∧
        ∃ pl3 : List (S5Op × Fin 3), pl3.map Prod.fst = ops3 ∧ (∀ p ∈ pl3, p.2 = 0 ∨ p.2 = 2) ∧
          (pl3.map (fun p : S5Op × Fin 3 => if p.2 = 0 then s5OpDF p.1 else 0)).sum ≤ hi0 ∧
          (pl3.map (fun p : S5Op × Fin 3 => if p.2 = 2 then s5OpDF p.1 else 0)).sum ≤ hi2 ∧
          hi2 - (W0 + W3 + u0 + u3 + n0) ≤ (pl3.map (fun p : S5Op × Fin 3 => if p.2 = 2 then s5OpDF p.1 else 0)).sum)) :
    let Cap1 := W0 + W1 + u0 + u1 + n0
    let Cap2 := W0 + W3 + u0 + u3 + n0
    ∃ pl1_a pl3_a : List (S5Op × Fin 3),
      pl1_a.map Prod.fst = ops1 ∧ pl3_a.map Prod.fst = ops3 ∧
      (∀ p ∈ pl1_a, (p.2 = 0 ∨ p.2 = 1) ∧ 1 ≤ s5OpDF p.1 ∧ s5OpDF p.1 ≤ D1) ∧
      (∀ p ∈ pl3_a, (p.2 = 0 ∨ p.2 = 2) ∧ 1 ≤ s5OpDF p.1 ∧ s5OpDF p.1 ≤ D3) ∧
      let f0_1 := (pl1_a.map (fun p : S5Op × Fin 3 => if p.2 = 0 then s5OpDF p.1 else 0)).sum
      let f1_1 := (pl1_a.map (fun p : S5Op × Fin 3 => if p.2 = 1 then s5OpDF p.1 else 0)).sum
      let f0_3 := (pl3_a.map (fun p : S5Op × Fin 3 => if p.2 = 0 then s5OpDF p.1 else 0)).sum
      let f2_3 := (pl3_a.map (fun p : S5Op × Fin 3 => if p.2 = 2 then s5OpDF p.1 else 0)).sum
      f0_1 + f1_1 = (ops1.map s5OpDF).sum ∧ f0_3 + f2_3 = (ops3.map s5OpDF).sum ∧
      f1_1 ≤ hi1 ∧ f2_3 ≤ hi2 ∧ f0_1 + f0_3 ≤ hi0 ∧
      (0 < f0_1 → hi1 - Cap1 ≤ f1_1) ∧ (0 < f0_3 → hi2 - Cap2 ≤ f2_3) := by
  intro Cap1 Cap2
  let O1 := (ops1.map s5OpDF).sum; let O3 := (ops3.map s5OpDF).sum
  let lo1 := hi1 - Cap1; let lo2 := hi2 - Cap2
  have hmap_c : ∀ (L : List S5Op) (t f : Fin 3),
      ((L.map (fun op => (op, t))).map (fun p => if p.2 = f then s5OpDF p.1 else 0)).sum =
      if t = f then (L.map s5OpDF).sum else 0 := by
    intro L t f; induction L with
    | nil => simp
    | cons a r ih => simp only [List.map_cons, List.sum_cons, ih]; split_ifs <;> omega
  have hsum_2 : ∀ (L : List (S5Op × Fin 3)) (fa fb : Fin 3), fa ≠ fb →
      (∀ p ∈ L, p.2 = fa ∨ p.2 = fb) →
      (L.map (fun p => if p.2 = fa then s5OpDF p.1 else 0)).sum +
      (L.map (fun p => if p.2 = fb then s5OpDF p.1 else 0)).sum = (L.map (fun p => s5OpDF p.1)).sum := by
    intro L fa fb hne hL; induction L with
    | nil => simp
    | cons a r ih =>
      simp only [List.map_cons, List.sum_cons]
      have ihr := ih (fun q hq => hL q (by simp [hq]))
      rcases hL a (by simp) with ha | hb
      · simp only [ha, ↓reduceIte, hne]; omega
      · simp only [hb, ↓reduceIte, hne.symm]; omega
  by_cases h1le : O1 ≤ hi1
  · by_cases h3le : O3 ≤ hi2
    · refine ⟨ops1.map (fun op => (op, 1)), ops3.map (fun op => (op, 2)),
        by simp [Function.comp_def], by simp [Function.comp_def],
        fun p hp => by rcases List.mem_map.mp hp with ⟨op, hop, rfl⟩; exact ⟨Or.inr rfl, hbd1 op hop⟩,
        fun p hp => by rcases List.mem_map.mp hp with ⟨op, hop, rfl⟩; exact ⟨Or.inr rfl, hbd3 op hop⟩,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [hmap_c]; simp
      · simp only [hmap_c]; simp
      · simp only [hmap_c]; simpa [O1] using h1le
      · simp only [hmap_c]; simpa [O3] using h3le
      · simp only [hmap_c]; simp
      · simp only [hmap_c]; simp
      · simp only [hmap_c]; simp
    · rcases hO3ov (by omega) with (h3ov | ⟨h3hi0, hhi2_le, _⟩) | ⟨_, pl3, hfst3, hfac3, h0le, h2le, h2lo⟩
      · rcases s5_place_ops_2 ops3 (f_pref := 2) (f_alt := 0) (by decide) hD3 (fun op hop => (hbd3 op hop).2)
            (cap_pref := hi2) (cap_alt := hi0) (by clear * - h3ov; omega) with ⟨pl3, hfst3, hfac3, h2le, h0le, htight⟩
        have hsum3 : (pl3.map (fun p => if p.2 = 0 then s5OpDF p.1 else 0)).sum +
            (pl3.map (fun p => if p.2 = 2 then s5OpDF p.1 else 0)).sum = O3 := by
          rw [hsum_2 pl3 0 2 (by decide) (fun p hp => (hfac3 p hp).symm)]
          dsimp only [O3]; rw [← hfst3, List.map_map]; rfl
        refine ⟨ops1.map (fun op => (op, 1)), pl3, by simp [Function.comp_def], hfst3,
          fun p hp => by rcases List.mem_map.mp hp with ⟨op, hop, rfl⟩; exact ⟨Or.inr rfl, hbd1 op hop⟩,
          fun p hp => ⟨(hfac3 p hp).symm, hbd3 p.1 (hfst3 ▸ List.mem_map_of_mem hp)⟩,
          by simp only [hmap_c]; simp, hsum3, by simp only [hmap_c]; simpa [O1] using h1le, h2le,
          by simp only [hmap_c]; simpa using h0le, by simp only [hmap_c]; simp,
          fun hpos => by
            have ht := htight.resolve_left (by clear * - hpos; omega)
            by_cases hlo2z : lo2 = 0
            · clear * - hlo2z; dsimp only [lo2, Cap2] at hlo2z ⊢; omega
            · have := hCap2 (by dsimp only [lo2, Cap2] at hlo2z; omega)
              clear * - ht this hD3; omega⟩
      · refine ⟨ops1.map (fun op => (op, 1)), ops3.map (fun op => (op, 0)),
          by simp [Function.comp_def], by simp [Function.comp_def],
          fun p hp => by rcases List.mem_map.mp hp with ⟨op, hop, rfl⟩; exact ⟨Or.inr rfl, hbd1 op hop⟩,
          fun p hp => by rcases List.mem_map.mp hp with ⟨op, hop, rfl⟩; exact ⟨Or.inl rfl, hbd3 op hop⟩,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [hmap_c]; simp
        · simp only [hmap_c]; simp
        · simp only [hmap_c]; simpa [O1] using h1le
        · simp only [hmap_c]; simp
        · simp only [hmap_c]; simpa using h3hi0
        · simp only [hmap_c]; simp
        · simp only [hmap_c]; simp [Cap2]; clear * - hhi2_le; omega
      · have hsum3 : (pl3.map (fun p => if p.2 = 0 then s5OpDF p.1 else 0)).sum +
            (pl3.map (fun p => if p.2 = 2 then s5OpDF p.1 else 0)).sum = O3 := by
          rw [hsum_2 pl3 0 2 (by decide) hfac3]; dsimp only [O3]; rw [← hfst3, List.map_map]; rfl
        refine ⟨ops1.map (fun op => (op, 1)), pl3, by simp [Function.comp_def], hfst3,
          fun p hp => by rcases List.mem_map.mp hp with ⟨op, hop, rfl⟩; exact ⟨Or.inr rfl, hbd1 op hop⟩,
          fun p hp => ⟨hfac3 p hp, hbd3 p.1 (hfst3 ▸ List.mem_map_of_mem hp)⟩,
          by simp only [hmap_c]; simp, hsum3, by simp only [hmap_c]; simpa [O1] using h1le, h2le,
          by simp only [hmap_c]; simpa using h0le, by simp only [hmap_c]; simp, fun _ => h2lo⟩
  · by_cases h3le : O3 ≤ hi2
    · rcases hO1ov (by omega) with (h1ov | ⟨h1hi0, hhi1_le, _⟩) | ⟨_, pl1, hfst1, hfac1, h0le, h1le', h1lo⟩
      · rcases s5_place_ops_2 ops1 (f_pref := 1) (f_alt := 0) (by decide) hD1 (fun op hop => (hbd1 op hop).2)
            (cap_pref := hi1) (cap_alt := hi0) (by clear * - h1ov; omega) with ⟨pl1, hfst1, hfac1, h1le', h0le, htight⟩
        have hsum1 : (pl1.map (fun p => if p.2 = 0 then s5OpDF p.1 else 0)).sum +
            (pl1.map (fun p => if p.2 = 1 then s5OpDF p.1 else 0)).sum = O1 := by
          rw [hsum_2 pl1 0 1 (by decide) (fun p hp => (hfac1 p hp).symm)]
          dsimp only [O1]; rw [← hfst1, List.map_map]; rfl
        refine ⟨pl1, ops3.map (fun op => (op, 2)), hfst1, by simp [Function.comp_def],
          fun p hp => ⟨(hfac1 p hp).symm, hbd1 p.1 (hfst1 ▸ List.mem_map_of_mem hp)⟩,
          fun p hp => by rcases List.mem_map.mp hp with ⟨op, hop, rfl⟩; exact ⟨Or.inr rfl, hbd3 op hop⟩,
          hsum1, by simp only [hmap_c]; simp, h1le', by simp only [hmap_c]; simpa [O3] using h3le,
          by simp only [hmap_c]; simpa using h0le,
          fun hpos => by
            have ht := htight.resolve_left (by clear * - hpos; omega)
            by_cases hlo1z : lo1 = 0
            · clear * - hlo1z; dsimp only [lo1, Cap1] at hlo1z ⊢; omega
            · have := hCap1 (by dsimp only [lo1, Cap1] at hlo1z; omega)
              clear * - ht this hD1; omega,
          by simp only [hmap_c]; simp⟩
      · refine ⟨ops1.map (fun op => (op, 0)), ops3.map (fun op => (op, 2)),
          by simp [Function.comp_def], by simp [Function.comp_def],
          fun p hp => by rcases List.mem_map.mp hp with ⟨op, hop, rfl⟩; exact ⟨Or.inl rfl, hbd1 op hop⟩,
          fun p hp => by rcases List.mem_map.mp hp with ⟨op, hop, rfl⟩; exact ⟨Or.inr rfl, hbd3 op hop⟩,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [hmap_c]; simp
        · simp only [hmap_c]; simp
        · simp only [hmap_c]; simp
        · simp only [hmap_c]; simpa [O3] using h3le
        · simp only [hmap_c]; simpa using h1hi0
        · simp only [hmap_c]; simp [Cap1]; clear * - hhi1_le; omega
        · simp only [hmap_c]; simp
      · have hsum1 : (pl1.map (fun p => if p.2 = 0 then s5OpDF p.1 else 0)).sum +
            (pl1.map (fun p => if p.2 = 1 then s5OpDF p.1 else 0)).sum = O1 := by
          rw [hsum_2 pl1 0 1 (by decide) hfac1]; dsimp only [O1]; rw [← hfst1, List.map_map]; rfl
        refine ⟨pl1, ops3.map (fun op => (op, 2)), hfst1, by simp [Function.comp_def],
          fun p hp => ⟨hfac1 p hp, hbd1 p.1 (hfst1 ▸ List.mem_map_of_mem hp)⟩,
          fun p hp => by rcases List.mem_map.mp hp with ⟨op, hop, rfl⟩; exact ⟨Or.inr rfl, hbd3 op hop⟩,
          hsum1, by simp only [hmap_c]; simp, h1le', by simp only [hmap_c]; simpa [O3] using h3le,
          by simp only [hmap_c]; simpa using h0le, fun _ => h1lo, by simp only [hmap_c]; simp⟩
    · rcases hD13_ov (by clear * - h1le; omega) (by clear * - h3le; omega) with hd13 |
          ⟨pl1, pl3, hfst1, hfst3, hfac1, hfac3, h1le', h2le', h0le, h1lo, h2lo⟩
      · have h1ov : O1 + (D1 - 1) ≤ hi0 + hi1 := by
          rcases hO1ov (by clear * - h1le; omega) with (h | ⟨_, _, h⟩) | ⟨h, _⟩
          · exact h
          · exfalso; clear * - h3le h; omega
          · exfalso; clear * - h3le h; omega
        have h3ov : O3 + (D3 - 1) ≤ hi0 + hi2 := by
          rcases hO3ov (by clear * - h3le; omega) with (h | ⟨_, _, h⟩) | ⟨h, _⟩
          · exact h
          · exfalso; clear * - h1le h; omega
          · exfalso; clear * - h1le h; omega
        rcases s5_place_ops_2 ops1 (f_pref := 1) (f_alt := 0) (by decide) hD1 (fun op hop => (hbd1 op hop).2)
            (cap_pref := hi1) (cap_alt := hi0) (by clear * - h1ov; omega) with ⟨pl1, hfst1, hfac1, h1le', h0le1, htight1⟩
        rcases s5_place_ops_2 ops3 (f_pref := 2) (f_alt := 0) (by decide) hD3 (fun op hop => (hbd3 op hop).2)
            (cap_pref := hi2) (cap_alt := hi0) (by clear * - h3ov; omega) with ⟨pl3, hfst3, hfac3, h2le', h0le3, htight3⟩
        have hsum1 : (pl1.map (fun p => if p.2 = 0 then s5OpDF p.1 else 0)).sum +
            (pl1.map (fun p => if p.2 = 1 then s5OpDF p.1 else 0)).sum = O1 := by
          rw [hsum_2 pl1 0 1 (by decide) (fun p hp => (hfac1 p hp).symm)]
          dsimp only [O1]; rw [← hfst1, List.map_map]; rfl
        have hsum3 : (pl3.map (fun p => if p.2 = 0 then s5OpDF p.1 else 0)).sum +
            (pl3.map (fun p => if p.2 = 2 then s5OpDF p.1 else 0)).sum = O3 := by
          rw [hsum_2 pl3 0 2 (by decide) (fun p hp => (hfac3 p hp).symm)]
          dsimp only [O3]; rw [← hfst3, List.map_map]; rfl
        have ht1 := htight1.resolve_left (by clear * - h1le hsum1 h1le'; omega)
        have ht3 := htight3.resolve_left (by clear * - h3le hsum3 h2le'; omega)
        refine ⟨pl1, pl3, hfst1, hfst3,
          fun p hp => ⟨(hfac1 p hp).symm, hbd1 p.1 (hfst1 ▸ List.mem_map_of_mem hp)⟩,
          fun p hp => ⟨(hfac3 p hp).symm, hbd3 p.1 (hfst3 ▸ List.mem_map_of_mem hp)⟩,
          hsum1, hsum3, h1le', h2le',
          by dsimp only [O1, O3] at *; clear * - hsum1 hsum3 ht1 ht3 h1le' h2le' hHisum hd13; omega,
          fun _ => by
            by_cases hlo1z : lo1 = 0
            · clear * - hlo1z; dsimp only [lo1, Cap1] at hlo1z ⊢; omega
            · have := hCap1 (by dsimp only [lo1, Cap1] at hlo1z; omega); clear * - ht1 this hD1; omega,
          fun _ => by
            by_cases hlo2z : lo2 = 0
            · clear * - hlo2z; dsimp only [lo2, Cap2] at hlo2z ⊢; omega
            · have := hCap2 (by dsimp only [lo2, Cap2] at hlo2z; omega); clear * - ht3 this hD3; omega⟩
      · have hsum1 : (pl1.map (fun p => if p.2 = 0 then s5OpDF p.1 else 0)).sum +
            (pl1.map (fun p => if p.2 = 1 then s5OpDF p.1 else 0)).sum = O1 := by
          rw [hsum_2 pl1 0 1 (by decide) hfac1]; dsimp only [O1]; rw [← hfst1, List.map_map]; rfl
        have hsum3 : (pl3.map (fun p => if p.2 = 0 then s5OpDF p.1 else 0)).sum +
            (pl3.map (fun p => if p.2 = 2 then s5OpDF p.1 else 0)).sum = O3 := by
          rw [hsum_2 pl3 0 2 (by decide) hfac3]; dsimp only [O3]; rw [← hfst3, List.map_map]; rfl
        refine ⟨pl1, pl3, hfst1, hfst3,
          fun p hp => ⟨hfac1 p hp, hbd1 p.1 (hfst1 ▸ List.mem_map_of_mem hp)⟩,
          fun p hp => ⟨hfac3 p hp, hbd3 p.1 (hfst3 ▸ List.mem_map_of_mem hp)⟩,
          hsum1, hsum3, h1le', h2le', h0le, fun _ => h1lo, fun _ => h2lo⟩


private lemma s5_place_gt1_box (ops0 ops1 ops3 : List S5Op)
    {D0 D1 D3 hi0 hi1 hi2 W0 W1 W3 u0 u1 u3 n0 : ℕ}
    (hD0 : 1 ≤ D0) (hD1 : 1 ≤ D1) (hD3 : 1 ≤ D3)
    (hbd0 : ∀ op ∈ ops0, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ D0)
    (hbd1 : ∀ op ∈ ops1, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ D1)
    (hbd3 : ∀ op ∈ ops3, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ D3)
    (hHisum : hi0 + hi1 + hi2 =
      (ops0.map s5OpDF).sum + (ops1.map s5OpDF).sum + (ops3.map s5OpDF).sum +
      (W0 + W1 + W3 + u0 + u1 + u3) + n0)
    (hB1 : (ops1.map s5OpDF).sum + W1 + u1 ≤ hi0 + hi1)
    (hB3 : (ops3.map s5OpDF).sum + W3 + u3 ≤ hi0 + hi2)
    (hn0_lt : n0 < hi1 + hi2)
    (hCap0 : 0 < hi0 - (W0 + W1 + W3 + u0 + u1 + u3) →
      max D0 (max D1 D3) - 1 ≤ W0 + W1 + W3 + u0 + u1 + u3)
    (hCap1 : 0 < hi1 - (W0 + W1 + u0 + u1 + n0) →
      max D0 D1 - 1 ≤ W0 + W1 + u0 + u1 + n0)
    (hCap2 : 0 < hi2 - (W0 + W3 + u0 + u3 + n0) →
      max D0 D3 - 1 ≤ W0 + W3 + u0 + u3 + n0)
    (h2D0 : 2 * (D0 - 1) ≤ (W0 + W1 + W3 + u0 + u1 + u3) + n0)
    (hD13_ov : hi1 < (ops1.map s5OpDF).sum → hi2 < (ops3.map s5OpDF).sum →
      min hi1 (D1 - 1) + min hi2 (D3 - 1) ≤ (ops0.map s5OpDF).sum + (W0 + W1 + W3 + u0 + u1 + u3) + n0 ∨
      ∃ pl1 pl3 : List (S5Op × Fin 3),
        pl1.map Prod.fst = ops1 ∧ pl3.map Prod.fst = ops3 ∧
        (∀ p ∈ pl1, p.2 = 0 ∨ p.2 = 1) ∧ (∀ p ∈ pl3, p.2 = 0 ∨ p.2 = 2) ∧
        (pl1.map (fun p : S5Op × Fin 3 => if p.2 = 1 then s5OpDF p.1 else 0)).sum ≤ hi1 ∧
        (pl3.map (fun p : S5Op × Fin 3 => if p.2 = 2 then s5OpDF p.1 else 0)).sum ≤ hi2 ∧
        (pl1.map (fun p : S5Op × Fin 3 => if p.2 = 0 then s5OpDF p.1 else 0)).sum +
          (pl3.map (fun p : S5Op × Fin 3 => if p.2 = 0 then s5OpDF p.1 else 0)).sum ≤ hi0 ∧
        hi1 - (W0 + W1 + u0 + u1 + n0) ≤ (pl1.map (fun p : S5Op × Fin 3 => if p.2 = 1 then s5OpDF p.1 else 0)).sum ∧
        hi2 - (W0 + W3 + u0 + u3 + n0) ≤ (pl3.map (fun p : S5Op × Fin 3 => if p.2 = 2 then s5OpDF p.1 else 0)).sum)
    (hD13 : (D1 - 1) + (D3 - 1) ≤ (W0 + W1 + W3 + u0 + u1 + u3) + (W0 + u0) + n0)
    (hD03 : (D0 - 1) + (D3 - 1) ≤ (W0 + W1 + W3 + u0 + u1 + u3) + (W0 + u0) + n0)
    (hD01 : (D0 - 1) + (D1 - 1) ≤ (W0 + W1 + W3 + u0 + u1 + u3) + (W0 + u0) + n0)
    (h3b : 0 < hi1 - (W0 + W1 + u0 + u1 + n0) → 0 < hi2 - (W0 + W3 + u0 + u3 + n0) →
      D0 - 1 ≤ hi0 + W0 + u0 + n0)
    (hO1ov : hi1 < (ops1.map s5OpDF).sum →
      ((ops1.map s5OpDF).sum + (D1 - 1) ≤ hi0 + hi1 ∨
        ((ops1.map s5OpDF).sum ≤ hi0 ∧ hi1 ≤ W0 + W1 + u0 + u1 + n0 ∧ (ops3.map s5OpDF).sum ≤ hi2)) ∨
      ((ops3.map s5OpDF).sum ≤ hi2 ∧
        ∃ pl1 : List (S5Op × Fin 3), pl1.map Prod.fst = ops1 ∧ (∀ p ∈ pl1, p.2 = 0 ∨ p.2 = 1) ∧
          (pl1.map (fun p : S5Op × Fin 3 => if p.2 = 0 then s5OpDF p.1 else 0)).sum ≤ hi0 ∧
          (pl1.map (fun p : S5Op × Fin 3 => if p.2 = 1 then s5OpDF p.1 else 0)).sum ≤ hi1 ∧
          hi1 - (W0 + W1 + u0 + u1 + n0) ≤ (pl1.map (fun p : S5Op × Fin 3 => if p.2 = 1 then s5OpDF p.1 else 0)).sum))
    (hO3ov : hi2 < (ops3.map s5OpDF).sum →
      ((ops3.map s5OpDF).sum + (D3 - 1) ≤ hi0 + hi2 ∨
        ((ops3.map s5OpDF).sum ≤ hi0 ∧ hi2 ≤ W0 + W3 + u0 + u3 + n0 ∧ (ops1.map s5OpDF).sum ≤ hi1)) ∨
      ((ops1.map s5OpDF).sum ≤ hi1 ∧
        ∃ pl3 : List (S5Op × Fin 3), pl3.map Prod.fst = ops3 ∧ (∀ p ∈ pl3, p.2 = 0 ∨ p.2 = 2) ∧
          (pl3.map (fun p : S5Op × Fin 3 => if p.2 = 0 then s5OpDF p.1 else 0)).sum ≤ hi0 ∧
          (pl3.map (fun p : S5Op × Fin 3 => if p.2 = 2 then s5OpDF p.1 else 0)).sum ≤ hi2 ∧
          hi2 - (W0 + W3 + u0 + u3 + n0) ≤ (pl3.map (fun p : S5Op × Fin 3 => if p.2 = 2 then s5OpDF p.1 else 0)).sum))
    (h4a : hi1 ≤ W0 + W1 + u0 + u1 + n0 → 0 < hi2 - (W0 + W3 + u0 + u3 + n0) →
      0 < hi0 - (W0 + W1 + W3 + u0 + u1 + u3) →
      max D0 D3 - 1 ≤ hi1 + W0 + W3 + u0 + u3)
    (h4b : hi2 ≤ W0 + W3 + u0 + u3 + n0 → 0 < hi1 - (W0 + W1 + u0 + u1 + n0) →
      0 < hi0 - (W0 + W1 + W3 + u0 + u1 + u3) →
      max D0 D1 - 1 ≤ hi2 + W0 + W1 + u0 + u1) :
    let Cap0 := W0 + W1 + W3 + u0 + u1 + u3
    let Cap1 := W0 + W1 + u0 + u1 + n0
    let Cap2 := W0 + W3 + u0 + u3 + n0
    ∃ pl0 pl1 pl3 : List (S5Op × Fin 3),
      pl0.map Prod.fst = ops0 ∧ pl1.map Prod.fst = ops1 ∧ pl3.map Prod.fst = ops3 ∧
      (∀ p ∈ pl1, p.2 = 0 ∨ p.2 = 1) ∧ (∀ p ∈ pl3, p.2 = 0 ∨ p.2 = 2) ∧
      let F0 := (pl0.map (fun p : S5Op × Fin 3 => if p.2 = 0 then s5OpDF p.1 else 0)).sum +
        (pl1.map (fun p : S5Op × Fin 3 => if p.2 = 0 then s5OpDF p.1 else 0)).sum +
        (pl3.map (fun p : S5Op × Fin 3 => if p.2 = 0 then s5OpDF p.1 else 0)).sum
      let F1 := (pl0.map (fun p : S5Op × Fin 3 => if p.2 = 1 then s5OpDF p.1 else 0)).sum +
        (pl1.map (fun p : S5Op × Fin 3 => if p.2 = 1 then s5OpDF p.1 else 0)).sum
      let F2 := (pl0.map (fun p : S5Op × Fin 3 => if p.2 = 2 then s5OpDF p.1 else 0)).sum +
        (pl3.map (fun p : S5Op × Fin 3 => if p.2 = 2 then s5OpDF p.1 else 0)).sum
      F0 + F1 + F2 = (ops0.map s5OpDF).sum + (ops1.map s5OpDF).sum + (ops3.map s5OpDF).sum ∧
      hi0 - Cap0 ≤ F0 ∧ F0 ≤ hi0 ∧
      hi1 - Cap1 ≤ F1 ∧ F1 ≤ hi1 ∧
      hi2 - Cap2 ≤ F2 ∧ F2 ≤ hi2 := by
  intro Cap0 Cap1 Cap2
  let O0 := (ops0.map s5OpDF).sum
  let O1 := (ops1.map s5OpDF).sum
  let O3 := (ops3.map s5OpDF).sum
  let lo0 := hi0 - Cap0
  let lo1 := hi1 - Cap1
  let lo2 := hi2 - Cap2
  rcases s5_place_gt1_step1 ops0 ops1 ops3 (D0 := D0) hD1 hD3 hbd1 hbd3 hHisum hCap1 hCap2 hD13_ov hO1ov hO3ov with
    ⟨pl1_a, pl3_a, hfst1a, hfst3a, hv1a, hv3a, hs1a, hs3a, hf1a, hf2a, hf0a, hov1, hov3⟩
  have hstep2 : ∃ pl1 pl3 : List (S5Op × Fin 3),
      pl1.map Prod.fst = ops1 ∧ pl3.map Prod.fst = ops3 ∧
      (∀ p ∈ pl1, p.2 = 0 ∨ p.2 = 1) ∧ (∀ p ∈ pl3, p.2 = 0 ∨ p.2 = 2) ∧
      let F0 := (pl1.map (fun p => if p.2 = 0 then s5OpDF p.1 else 0)).sum +
        (pl3.map (fun p => if p.2 = 0 then s5OpDF p.1 else 0)).sum
      let F1 := (pl1.map (fun p => if p.2 = 1 then s5OpDF p.1 else 0)).sum
      let F2 := (pl3.map (fun p => if p.2 = 2 then s5OpDF p.1 else 0)).sum
      F0 + F1 + F2 = O1 + O3 ∧ F0 ≤ hi0 ∧ F1 ≤ hi1 ∧ F2 ≤ hi2 ∧
      (F1 < lo1 → F1 = O1) ∧ (F2 < lo2 → F2 = O3) ∧
      (lo0 ≤ F0 ∨ ((lo1 = 0 → F1 = 0) ∧ (lo2 = 0 → F2 = 0) ∧ F1 < lo1 + D1 ∧ F2 < lo2 + D3)) := by
    by_cases hlo0z : lo0 = 0
    · refine ⟨pl1_a, pl3_a, hfst1a, hfst3a, fun p hp => (hv1a p hp).1, fun p hp => (hv3a p hp).1,
        by omega, hf0a, hf1a, hf2a,
        fun hlt => by
          have hz : (pl1_a.map (fun p => if p.2 = 0 then s5OpDF p.1 else 0)).sum = 0 := by
            by_contra hp; have := hov1 (by omega); omega
          omega,
        fun hlt => by
          have hz : (pl3_a.map (fun p => if p.2 = 0 then s5OpDF p.1 else 0)).sum = 0 := by
            by_contra hp; have := hov3 (by omega); omega
          omega,
        Or.inl (by omega)⟩
    · have hC0_bd := hCap0 (by dsimp only [lo0, Cap0] at hlo0z; omega)
      rcases s5_shift_face_to_0 (D1 := D1) (D3 := D3) (lo0 := lo0) (hi0 := hi0) (lo1 := lo1) (lo2 := lo2)
          hD1 hD3
          (by dsimp only [lo0, Cap0] at hlo0z ⊢; clear * - hlo0z hC0_bd hD1; omega)
          (by dsimp only [lo0, Cap0] at hlo0z ⊢; clear * - hlo0z hC0_bd hD3; omega)
          _ pl1_a pl3_a le_rfl hv1a hv3a hf0a with
        ⟨pl1, pl3, h1f, h3f, hf1, hf3, htot, hF0', hF1le, hF2le, hlo1p, hlo2p, hlt1, hlt2, hexit⟩
      refine ⟨pl1, pl3, h1f.trans hfst1a, h3f.trans hfst3a, hf1, hf3, by omega, hF0', by omega, by omega, ?_, ?_, hexit⟩
      · intro hlt
        have hprev : (pl1_a.map (fun p => if p.2 = 1 then s5OpDF p.1 else 0)).sum < lo1 := by
          by_contra hge; exact absurd (hlo1p (by omega)) (by omega)
        have hz : (pl1_a.map (fun p => if p.2 = 0 then s5OpDF p.1 else 0)).sum = 0 := by
          by_contra hp; have := hov1 (by omega); omega
        rw [hlt1 hprev]; omega
      · intro hlt
        have hprev : (pl3_a.map (fun p => if p.2 = 2 then s5OpDF p.1 else 0)).sum < lo2 := by
          by_contra hge; exact absurd (hlo2p (by omega)) (by omega)
        have hz : (pl3_a.map (fun p => if p.2 = 0 then s5OpDF p.1 else 0)).sum = 0 := by
          by_contra hp; have := hov3 (by omega); omega
        rw [hlt2 hprev]; omega
  rcases hstep2 with ⟨pl1, pl3, hfst1, hfst3, hfac1, hfac3, htot13, hF0_le, hF1_le, hF2_le, hF1_lt, hF2_lt, hexit⟩
  let F0_i := (pl1.map (fun p => if p.2 = 0 then s5OpDF p.1 else 0)).sum +
    (pl3.map (fun p => if p.2 = 0 then s5OpDF p.1 else 0)).sum
  let F1_i := (pl1.map (fun p => if p.2 = 1 then s5OpDF p.1 else 0)).sum
  let F2_i := (pl3.map (fun p => if p.2 = 2 then s5OpDF p.1 else 0)).sum
  let need0 := lo0 - F0_i
  let need1 := lo1 - F1_i
  let need2 := lo2 - F2_i
  let cap0 := hi0 - F0_i
  let cap1 := hi1 - F1_i
  let cap2 := hi2 - F2_i
  have hsum_caps : cap0 + cap1 + cap2 = O0 + (Cap0 + n0) := by
    clear * - hHisum htot13 hF0_le hF1_le hF2_le
    dsimp only [cap0, cap1, cap2, F0_i, F1_i, F2_i, O0, O1, O3, Cap0] at *; omega
  have hneed0_le : need0 ≤ O0 := by
    by_cases hz : need0 = 0; · clear * - hz; omega
    rcases hexit with hdone | ⟨hlo1z, hlo2z, hF1lt, hF2lt⟩
    · clear * - hz hdone; dsimp only [need0] at hz; omega
    · by_cases h1 : lo1 = 0
      · by_cases h2 : lo2 = 0
        · have hf1z := hlo1z h1; have hf2z := hlo2z h2
          clear * - hz htot13 hf1z hf2z hHisum hn0_lt
          dsimp only [need0, lo0, Cap0, F0_i, O0, O1, O3] at *; omega
        · have hf1z := hlo1z h1
          have h4 := h4a (by clear * - h1; dsimp only [lo1, Cap1] at h1; omega)
            (by clear * - h2; dsimp only [lo2, Cap2] at h2; omega)
            (by clear * - hz; dsimp only [need0, lo0, Cap0] at hz; omega)
          clear * - hz h2 htot13 hf1z hF2lt hHisum h4 hD3
          dsimp only [need0, lo0, lo2, Cap0, Cap2, F0_i, O0, O1, O3] at *; omega
      · by_cases h2 : lo2 = 0
        · have hf2z := hlo2z h2
          have h4 := h4b (by clear * - h2; dsimp only [lo2, Cap2] at h2; omega)
            (by clear * - h1; dsimp only [lo1, Cap1] at h1; omega)
            (by clear * - hz; dsimp only [need0, lo0, Cap0] at hz; omega)
          clear * - hz h1 htot13 hf2z hF1lt hHisum h4 hD1
          dsimp only [need0, lo0, lo1, Cap0, Cap1, F0_i, O0, O1, O3] at *; omega
        · clear * - hz h1 h2 htot13 hF1lt hF2lt hHisum hD13 hD1 hD3
          dsimp only [need0, lo0, lo1, lo2, Cap0, Cap1, Cap2, F0_i, O0, O1, O3] at *; omega
  have hneed1_le : need1 ≤ O0 := by
    by_cases hz : need1 = 0; · clear * - hz; omega
    have h1eq := hF1_lt (by clear * - hz; dsimp only [need1] at hz; omega)
    clear * - hz h1eq hHisum hB3
    dsimp only [need1, lo1, Cap1, F1_i, O0, O1] at *; omega
  have hneed2_le : need2 ≤ O0 := by
    by_cases hz : need2 = 0; · clear * - hz; omega
    have h2eq := hF2_lt (by clear * - hz; dsimp only [need2] at hz; omega)
    clear * - hz h2eq hHisum hB1
    dsimp only [need2, lo2, Cap2, F2_i, O0, O3] at *; omega
  have h01 : 0 < need0 → 0 < need1 → need0 + need1 + (D0 - 1) ≤ O0 := by
    intro hn0' hn1'
    rcases hexit with hdone | ⟨_, hlo2z, _, hF2lt⟩
    · clear * - hn0' hdone; dsimp only [need0] at hn0'; omega
    · by_cases h2 : lo2 = 0
      · have hf2z := hlo2z h2
        have h4 := h4b (by clear * - h2; dsimp only [lo2, Cap2] at h2; omega)
          (by clear * - hn1'; dsimp only [need1, lo1, Cap1] at hn1'; omega)
          (by clear * - hn0'; dsimp only [need0, lo0, Cap0] at hn0'; omega)
        clear * - hn0' hn1' htot13 hf2z hHisum h4 hF0_le hF1_le hF2_le hD0
        dsimp only [need0, need1, lo0, lo1, Cap0, Cap1, F0_i, F1_i, O0, O1, O3] at *; omega
      · clear * - hn0' hn1' h2 htot13 hF2lt hHisum hD03 hF0_le hF1_le hF2_le hD0 hD3
        dsimp only [need0, need1, lo0, lo1, lo2, Cap0, Cap1, Cap2, F0_i, F1_i, O0, O1, O3] at *; omega
  have h02 : 0 < need0 → 0 < need2 → need0 + need2 + (D0 - 1) ≤ O0 := by
    intro hn0' hn2'
    rcases hexit with hdone | ⟨hlo1z, _, hF1lt, _⟩
    · clear * - hn0' hdone; dsimp only [need0] at hn0'; omega
    · by_cases h1 : lo1 = 0
      · have hf1z := hlo1z h1
        have h4 := h4a (by clear * - h1; dsimp only [lo1, Cap1] at h1; omega)
          (by clear * - hn2'; dsimp only [need2, lo2, Cap2] at hn2'; omega)
          (by clear * - hn0'; dsimp only [need0, lo0, Cap0] at hn0'; omega)
        clear * - hn0' hn2' htot13 hf1z hHisum h4 hF0_le hF1_le hF2_le hD0
        dsimp only [need0, need2, lo0, lo2, Cap0, Cap2, F0_i, F2_i, O0, O1, O3] at *; omega
      · clear * - hn0' hn2' h1 htot13 hF1lt hHisum hD01 hF0_le hF1_le hF2_le hD0 hD1
        dsimp only [need0, need2, lo0, lo1, lo2, Cap0, Cap1, Cap2, F0_i, F2_i, O0, O1, O3] at *; omega
  have h12 : 0 < need1 → 0 < need2 → need1 + need2 + (D0 - 1) ≤ O0 := by
    intro hn1' hn2'
    have h1eq := hF1_lt (by clear * - hn1'; dsimp only [need1] at hn1'; omega)
    have h2eq := hF2_lt (by clear * - hn2'; dsimp only [need2] at hn2'; omega)
    have h3 := h3b (by clear * - hn1'; dsimp only [need1, lo1, Cap1] at hn1'; omega)
      (by clear * - hn2'; dsimp only [need2, lo2, Cap2] at hn2'; omega)
    clear * - hn1' hn2' htot13 h1eq h2eq hHisum h3
    dsimp only [need1, need2, lo1, lo2, Cap1, Cap2, F1_i, F2_i, O0, O1, O3] at *; omega
  have h012 : 0 < need0 → 0 < need1 → 0 < need2 → need0 + need1 + need2 + 2 * (D0 - 1) ≤ O0 := by
    intro hn0' hn1' hn2'
    clear * - htot13 hHisum h2D0 hn0' hn1' hn2'
    dsimp only [need0, need1, need2, lo0, lo1, lo2, Cap0, Cap1, Cap2, F0_i, F1_i, F2_i, O0, O1, O3] at *; omega
  rcases s5_place_hub_ops_box ops0 (D0 := D0) (need0 := need0) (need1 := need1) (need2 := need2)
      (cap0 := cap0) (cap1 := cap1) (cap2 := cap2) (slack := Cap0 + n0)
      hD0 (fun op hop => (hbd0 op hop).2) hsum_caps
      (by clear * -; dsimp only [need0, cap0, lo0]; omega)
      (by clear * -; dsimp only [need1, cap1, lo1]; omega)
      (by clear * -; dsimp only [need2, cap2, lo2]; omega)
      h2D0
      (fun h => by have := hCap0 (by clear * - h; dsimp only [need0, lo0, Cap0] at h; omega); clear * - h this; dsimp only [need0, cap0, lo0, Cap0] at h ⊢; omega)
      (fun h => by have := hCap1 (by clear * - h; dsimp only [need1, lo1, Cap1] at h; omega); clear * - h this; dsimp only [need1, cap1, lo1, Cap1] at h ⊢; omega)
      (fun h => by have := hCap2 (by clear * - h; dsimp only [need2, lo2, Cap2] at h; omega); clear * - h this; dsimp only [need2, cap2, lo2, Cap2] at h ⊢; omega)
      hneed0_le hneed1_le hneed2_le h01 h02 h12 h012 with
    ⟨pl0, hfst0, h0lo, h0hi, h1lo, h1hi, h2lo, h2hi⟩
  have hsum_pl0 : (pl0.map (fun p => if p.2 = 0 then s5OpDF p.1 else 0)).sum +
      (pl0.map (fun p => if p.2 = 1 then s5OpDF p.1 else 0)).sum +
      (pl0.map (fun p => if p.2 = 2 then s5OpDF p.1 else 0)).sum = O0 := by
    have h3 : ∀ L : List (S5Op × Fin 3),
        (L.map (fun p => if p.2 = 0 then s5OpDF p.1 else 0)).sum +
        (L.map (fun p => if p.2 = 1 then s5OpDF p.1 else 0)).sum +
        (L.map (fun p => if p.2 = 2 then s5OpDF p.1 else 0)).sum = (L.map (fun p => s5OpDF p.1)).sum := by
      intro L; induction L with | nil => simp | cons a r ih =>
        rcases a with ⟨op, f⟩; simp only [List.map_cons, List.sum_cons]
        fin_cases f <;> simp <;> omega
    rw [h3 pl0]; dsimp only [O0]; rw [← hfst0, List.map_map]; rfl
  refine ⟨pl0, pl1, pl3, hfst0, hfst1, hfst3, hfac1, hfac3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · clear * - hsum_pl0 htot13; dsimp only [O0, O1, O3] at hsum_pl0 htot13 ⊢; omega
  · clear * - h0lo; dsimp only [need0, lo0, Cap0, F0_i] at h0lo ⊢; omega
  · clear * - h0hi hF0_le; dsimp only [cap0, F0_i] at h0hi ⊢; omega
  · clear * - h1lo; dsimp only [need1, lo1, Cap1, F1_i] at h1lo ⊢; omega
  · clear * - h1hi hF1_le; dsimp only [cap1, F1_i] at h1hi ⊢; omega
  · clear * - h2lo; dsimp only [need2, lo2, Cap2, F2_i] at h2lo ⊢; omega
  · clear * - h2hi hF2_le; dsimp only [cap2, F2_i] at h2hi ⊢; omega




private def s5TwoBinRun {α : Type*} (cost : α → ℕ) (cap1_len cap1_sum cap3_len cap3_sum : ℕ)
    (choose1 : List α → List α → α → Bool) :
    List α → List α → List α → Option (List α × List α)
  | [], P1, P3 => some (P1, P3)
  | u :: rest, P1, P3 =>
    let can1 := P1.length + 1 ≤ cap1_len ∧ (P1.map cost).sum + cost u ≤ cap1_sum
    let can3 := P3.length + 1 ≤ cap3_len ∧ (P3.map cost).sum + cost u ≤ cap3_sum
    if can1 ∧ can3 then
      if choose1 P1 P3 u then s5TwoBinRun cost cap1_len cap1_sum cap3_len cap3_sum choose1 rest (u :: P1) P3
      else s5TwoBinRun cost cap1_len cap1_sum cap3_len cap3_sum choose1 rest P1 (u :: P3)
    else if can1 then
      s5TwoBinRun cost cap1_len cap1_sum cap3_len cap3_sum choose1 rest (u :: P1) P3
    else if can3 then
      s5TwoBinRun cost cap1_len cap1_sum cap3_len cap3_sum choose1 rest P1 (u :: P3)
    else none


private lemma s5TwoBinRun_sound {α : Type*} (cost : α → ℕ) (l1 s1 l3 s3 : ℕ)
    (choose1 : List α → List α → α → Bool) :
    ∀ (L P1 P3 : List α),
      P1.length ≤ l1 → (P1.map cost).sum ≤ s1 →
      P3.length ≤ l3 → (P3.map cost).sum ≤ s3 →
      (∀ P1' P3', s5TwoBinRun cost l1 s1 l3 s3 choose1 L P1 P3 = some (P1', P3') →
        (P1' : Multiset α) + (P3' : Multiset α) = (L : Multiset α) + (P1 : Multiset α) + (P3 : Multiset α) ∧
        P1'.length ≤ l1 ∧ (P1'.map cost).sum ≤ s1 ∧
        P3'.length ≤ l3 ∧ (P3'.map cost).sum ≤ s3) ∧
      (s5TwoBinRun cost l1 s1 l3 s3 choose1 L P1 P3 = none →
        ∃ (v : α) (pref suf Q1 Q3 : List α),
          L = pref ++ v :: suf ∧
          (Q1 : Multiset α) + (Q3 : Multiset α) = (pref : Multiset α) + (P1 : Multiset α) + (P3 : Multiset α) ∧
          Q1.length ≤ l1 ∧ (Q1.map cost).sum ≤ s1 ∧
          Q3.length ≤ l3 ∧ (Q3.map cost).sum ≤ s3 ∧
          ¬ (Q1.length + 1 ≤ l1 ∧ (Q1.map cost).sum + cost v ≤ s1) ∧
          ¬ (Q3.length + 1 ≤ l3 ∧ (Q3.map cost).sum + cost v ≤ s3)) := by
  intro L
  induction L with
  | nil =>
    intro P1 P3 hl1 hs1 hl3 hs3
    constructor
    · intro P1' P3' h; simp only [s5TwoBinRun, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; exact ⟨by simp, hl1, hs1, hl3, hs3⟩
    · intro h; simp [s5TwoBinRun] at h
  | cons u rest ih =>
    intro P1 P3 hl1 hs1 hl3 hs3
    have hstep1 : ∀ (h1 : P1.length + 1 ≤ l1 ∧ (P1.map cost).sum + cost u ≤ s1),
        (∀ P1' P3', s5TwoBinRun cost l1 s1 l3 s3 choose1 rest (u :: P1) P3 = some (P1', P3') →
          (P1' : Multiset α) + (P3' : Multiset α) =
            ((u :: rest : List α) : Multiset α) + (P1 : Multiset α) + (P3 : Multiset α) ∧
          P1'.length ≤ l1 ∧ (P1'.map cost).sum ≤ s1 ∧ P3'.length ≤ l3 ∧ (P3'.map cost).sum ≤ s3) ∧
        (s5TwoBinRun cost l1 s1 l3 s3 choose1 rest (u :: P1) P3 = none →
          ∃ (v : α) (pref suf Q1 Q3 : List α),
            u :: rest = pref ++ v :: suf ∧
            (Q1 : Multiset α) + (Q3 : Multiset α) = (pref : Multiset α) + (P1 : Multiset α) + (P3 : Multiset α) ∧
            Q1.length ≤ l1 ∧ (Q1.map cost).sum ≤ s1 ∧ Q3.length ≤ l3 ∧ (Q3.map cost).sum ≤ s3 ∧
            ¬ (Q1.length + 1 ≤ l1 ∧ (Q1.map cost).sum + cost v ≤ s1) ∧
            ¬ (Q3.length + 1 ≤ l3 ∧ (Q3.map cost).sum + cost v ≤ s3)) := by
      intro h1
      have hih := ih (u :: P1) P3 (by simp; omega) (by simp; omega) hl3 hs3
      refine ⟨fun P1' P3' hs => ?_, fun hn => ?_⟩
      · rcases hih.1 P1' P3' hs with ⟨hms, a, b, c, d⟩
        refine ⟨?_, a, b, c, d⟩; rw [hms]; simp only [← Multiset.cons_coe, ← Multiset.singleton_add]; abel
      · rcases hih.2 hn with ⟨v, pref, suf, Q1, Q3, hsp, hms, a, b, c, d, e, f⟩
        refine ⟨v, u :: pref, suf, Q1, Q3, by simp [hsp], ?_, a, b, c, d, e, f⟩
        rw [hms]; simp only [← Multiset.cons_coe, ← Multiset.singleton_add]; abel
    have hstep3 : ∀ (h3 : P3.length + 1 ≤ l3 ∧ (P3.map cost).sum + cost u ≤ s3),
        (∀ P1' P3', s5TwoBinRun cost l1 s1 l3 s3 choose1 rest P1 (u :: P3) = some (P1', P3') →
          (P1' : Multiset α) + (P3' : Multiset α) =
            ((u :: rest : List α) : Multiset α) + (P1 : Multiset α) + (P3 : Multiset α) ∧
          P1'.length ≤ l1 ∧ (P1'.map cost).sum ≤ s1 ∧ P3'.length ≤ l3 ∧ (P3'.map cost).sum ≤ s3) ∧
        (s5TwoBinRun cost l1 s1 l3 s3 choose1 rest P1 (u :: P3) = none →
          ∃ (v : α) (pref suf Q1 Q3 : List α),
            u :: rest = pref ++ v :: suf ∧
            (Q1 : Multiset α) + (Q3 : Multiset α) = (pref : Multiset α) + (P1 : Multiset α) + (P3 : Multiset α) ∧
            Q1.length ≤ l1 ∧ (Q1.map cost).sum ≤ s1 ∧ Q3.length ≤ l3 ∧ (Q3.map cost).sum ≤ s3 ∧
            ¬ (Q1.length + 1 ≤ l1 ∧ (Q1.map cost).sum + cost v ≤ s1) ∧
            ¬ (Q3.length + 1 ≤ l3 ∧ (Q3.map cost).sum + cost v ≤ s3)) := by
      intro h3
      have hih := ih P1 (u :: P3) hl1 hs1 (by simp; omega) (by simp; omega)
      refine ⟨fun P1' P3' hs => ?_, fun hn => ?_⟩
      · rcases hih.1 P1' P3' hs with ⟨hms, a, b, c, d⟩
        refine ⟨?_, a, b, c, d⟩; rw [hms]; simp only [← Multiset.cons_coe, ← Multiset.singleton_add]; abel
      · rcases hih.2 hn with ⟨v, pref, suf, Q1, Q3, hsp, hms, a, b, c, d, e, f⟩
        refine ⟨v, u :: pref, suf, Q1, Q3, by simp [hsp], ?_, a, b, c, d, e, f⟩
        rw [hms]; simp only [← Multiset.cons_coe, ← Multiset.singleton_add]; abel
    simp only [s5TwoBinRun]
    by_cases h1 : P1.length + 1 ≤ l1 ∧ (P1.map cost).sum + cost u ≤ s1
    · by_cases h3 : P3.length + 1 ≤ l3 ∧ (P3.map cost).sum + cost u ≤ s3
      · simp only [h1, h3, and_self, ↓reduceIte]
        by_cases hc : choose1 P1 P3 u = true
        · simp only [hc, ↓reduceIte]; exact hstep1 h1
        · simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact hstep3 h3
      · simp only [h1, h3, and_false, ↓reduceIte]; exact hstep1 h1
    · by_cases h3 : P3.length + 1 ≤ l3 ∧ (P3.map cost).sum + cost u ≤ s3
      · simp only [h1, h3, false_and, ↓reduceIte]; exact hstep3 h3
      · simp only [h1, h3, and_self, ↓reduceIte]
        exact ⟨fun _ _ h => by simp at h, fun _ => ⟨u, [], rest, P1, P3, rfl, by simp, hl1, hs1, hl3, hs3, h1, h3⟩⟩


private lemma s5_2bin_greedy {M p q t C0 O0 u0 W0 n0 : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hMpq : M ≤ p + q - 2) (hC0 : C0 = t - M)
    (cost : Fin (M - 1) → ℕ) (nt : List (Fin (M - 1)))
    (hnt_pw : List.Pairwise (fun a b => cost a ≥ cost b) nt)
    (hnt_ge2 : ∀ u ∈ nt, 2 ≤ cost u)
    (hnt_leB : ∀ u ∈ nt, cost u ≤ C0 + q - 1)
    (hnt_len : nt.length + n0 = M - 1)
    (hnt_sum : (nt.map cost).sum + n0 + (O0 + u0 + W0) = (p - 1) + (q - 1) + C0)
    (choose1 : List (Fin (M - 1)) → List (Fin (M - 1)) → Fin (M - 1) → Bool) :
    (∃ P1 P3 : List (Fin (M - 1)),
      (P1 : Multiset (Fin (M - 1))) + (P3 : Multiset (Fin (M - 1))) = (nt : Multiset (Fin (M - 1))) ∧
      P1.length ≤ p - 1 ∧ (P1.map cost).sum ≤ C0 + p - 1 ∧
      P3.length ≤ q - 1 ∧ (P3.map cost).sum ≤ C0 + q - 1 ∧
      s5TwoBinRun cost (p - 1) (C0 + p - 1) (q - 1) (C0 + q - 1) choose1 nt [] [] = some (P1, P3)) ∨
    (M = 4 ∧ p = q ∧ q = t ∧ O0 + u0 + W0 = 0 ∧ n0 = 0 ∧ ∀ u ∈ nt, cost u = t - 2) := by
  have hC0_1 : 1 ≤ C0 := by clear * - hMt1 hC0; omega
  have hsound := s5TwoBinRun_sound cost (p - 1) (C0 + p - 1) (q - 1) (C0 + q - 1) choose1 nt [] []
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
  cases hrun : s5TwoBinRun cost (p - 1) (C0 + p - 1) (q - 1) (C0 + q - 1) choose1 nt [] [] with
  | some res =>
    rcases res with ⟨P1, P3⟩
    rcases hsound.1 P1 P3 hrun with ⟨hms, hl1, hs1, hl3, hs3⟩
    exact Or.inl ⟨P1, P3, by simpa using hms, hl1, hs1, hl3, hs3, rfl⟩
  | none =>
    rcases hsound.2 hrun with ⟨v, pref, suf, Q1, Q3, hsp, hms, hl1, hs1, hl3, hs3, hno1, hno3⟩
    simp only [Multiset.coe_nil, add_zero] at hms
    have hv_in : v ∈ nt := by rw [hsp]; simp
    have hcv2 : 2 ≤ cost v := hnt_ge2 v hv_in
    have hcvB : cost v ≤ C0 + q - 1 := hnt_leB v hv_in
    have hpref_ge : ∀ x ∈ pref, cost v ≤ cost x := fun x hx => by
      rw [hsp] at hnt_pw
      exact (List.pairwise_append.mp hnt_pw).2.2 x hx v (by simp)
    have hQ1_ge : ∀ x ∈ Q1, cost v ≤ cost x := fun x hx =>
      hpref_ge x (Multiset.mem_coe.mp (by rw [← hms]; simp [hx]))
    have hQ3_ge : ∀ x ∈ Q3, cost v ≤ cost x := fun x hx =>
      hpref_ge x (Multiset.mem_coe.mp (by rw [← hms]; simp [hx]))
    have hQ1_lb : Q1.length * cost v ≤ (Q1.map cost).sum := by
      simpa using list_length_mul_le_sum (L := Q1.map cost) (a := cost v) (fun c hc => by
        rcases List.mem_map.mp hc with ⟨x, hx, rfl⟩; exact hQ1_ge x hx)
    have hQ3_lb : Q3.length * cost v ≤ (Q3.map cost).sum := by
      simpa using list_length_mul_le_sum (L := Q3.map cost) (a := cost v) (fun c hc => by
        rcases List.mem_map.mp hc with ⟨x, hx, rfl⟩; exact hQ3_ge x hx)
    have hsuf_lb : suf.length * 2 ≤ (suf.map cost).sum := by
      simpa using list_length_mul_le_sum (L := suf.map cost) (a := 2) (fun c hc => by
        rcases List.mem_map.mp hc with ⟨x, hx, rfl⟩; exact hnt_ge2 x (by rw [hsp]; simp [hx]))
    have hQ_len : Q1.length + Q3.length = pref.length := by
      have := congrArg Multiset.card hms; simpa using this
    have hQ_sum : (Q1.map cost).sum + (Q3.map cost).sum = (pref.map cost).sum := by
      have := congrArg (fun m : Multiset (Fin (M - 1)) => (m.map cost).sum) hms
      simpa [Multiset.map_add, Multiset.sum_add] using this
    have hnt_sp_len : pref.length + 1 + suf.length = nt.length := by
      have := congrArg List.length hsp; simp at this; omega
    have hnt_sp_sum : (pref.map cost).sum + cost v + (suf.map cost).sum = (nt.map cost).sum := by
      rw [hsp]; simp [List.map_append, List.sum_append]; omega
    have hfail1 : Q1.length = p - 1 ∨ C0 + p - 1 < (Q1.map cost).sum + cost v := by
      clear * - hl1 hno1; omega
    have hfail3 : Q3.length = q - 1 ∨ C0 + q - 1 < (Q3.map cost).sum + cost v := by
      clear * - hl3 hno3; omega
    rcases hfail1 with hlen1 | hsum1'
    · rcases hfail3 with hlen3 | hsum3'
      · exfalso; clear * - hlen1 hlen3 hQ_len hnt_sp_len hnt_len hMpq hM3; omega
      · exfalso; rw [hlen1] at hQ1_lb
        have : 2 * (p - 1) ≤ (p - 1) * cost v := by nlinarith only [hcv2, hp2]
        clear * - this hQ1_lb hsum3' hQ_sum hnt_sp_sum hnt_sum hp2 hC0_1; omega
    · rcases hfail3 with hlen3 | hsum3'
      · exfalso; rw [hlen3] at hQ3_lb
        have : 2 * (q - 1) ≤ (q - 1) * cost v := by nlinarith only [hcv2, hq3]
        clear * - this hQ3_lb hsum1' hQ_sum hnt_sp_sum hnt_sum hq3 hC0_1; omega
      · let k := pref.length
        have hk_ge1 : 1 ≤ k := by
          by_contra hk0
          have hkz : k = 0 := by omega
          have hQ3_nil : Q3 = [] := List.eq_nil_of_length_eq_zero (by omega)
          rw [hQ3_nil] at hsum3'; simp at hsum3'; clear * - hsum3' hcvB; omega
        by_cases hk1 : k = 1
        · exfalso
          have hcv_gtA : C0 + p - 1 < cost v := by
            by_cases hq10 : Q1.length = 0
            · have hQ1_nil : Q1 = [] := List.eq_nil_of_length_eq_zero hq10
              rw [hQ1_nil] at hsum1'; simpa using hsum1'
            · have hq30 : Q3.length = 0 := by omega
              have hQ3_nil : Q3 = [] := List.eq_nil_of_length_eq_zero hq30
              rw [hQ3_nil] at hsum3'; simp at hsum3'; omega
          have hpref_lb : cost v ≤ (pref.map cost).sum := by
            have : (Q1.length + Q3.length) * cost v ≤ (pref.map cost).sum := by
              rw [Nat.add_mul, ← hQ_sum]; omega
            rw [hQ_len] at this; change k * cost v ≤ _ at this; rw [hk1, one_mul] at this; exact this
          clear * - hcv_gtA hpref_lb hsuf_lb hnt_sp_len hnt_sp_sum hnt_len hnt_sum hC0 hqt hp2 hM3 hk1; omega
        · by_cases hk2 : k = 2
          · right
            have hpref_lb : 2 * cost v ≤ (pref.map cost).sum := by
              have : (Q1.length + Q3.length) * cost v ≤ (pref.map cost).sum := by
                rw [Nat.add_mul, ← hQ_sum]; omega
              rw [hQ_len] at this; change k * cost v ≤ _ at this; rw [hk2] at this; exact this
            have hcv_lb : C0 + (O0 + u0 + W0) + n0 + (suf.map cost).sum + 2 ≤ cost v := by
              clear * - hsum1' hsum3' hQ_sum hnt_sp_sum hnt_sum hC0_1 hp2 hq3; omega
            have hM_eq : M = 4 ∧ p = q ∧ q = t ∧ O0 + u0 + W0 = 0 ∧ n0 = 0 ∧
                suf.length = 0 ∧ cost v = t - 2 ∧ (pref.map cost).sum = 2 * (t - 2) := by
              clear * - hpref_lb hcv_lb hsuf_lb hnt_sp_len hnt_sp_sum hnt_len hnt_sum hC0 hpq hqt hM3 hMt1 hk2
              omega
            rcases hM_eq with ⟨hM4, hpq_eq, hqt_eq, h0z, hn0z, hsuf0, hcv_t2, hpref_eq⟩
            have hsuf_nil : suf = [] := List.eq_nil_of_length_eq_zero hsuf0
            refine ⟨hM4, hpq_eq, hqt_eq, h0z, hn0z, fun u hu => ?_⟩
            rw [hsp, hsuf_nil] at hu
            rcases List.mem_append.mp hu with hup | huv
            · have hge : cost v ≤ cost u := hpref_ge u hup
              have hpref2 : pref.length = 2 := hk2
              rcases List.length_eq_two.mp hpref2 with ⟨a, b, rfl⟩
              have ha := hpref_ge a (by simp); have hb := hpref_ge b (by simp)
              simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hpref_eq
              rcases List.mem_cons.mp hup with rfl | hmem_b
              · clear * - ha hb hpref_eq hcv_t2; omega
              · simp at hmem_b; subst hmem_b; clear * - ha hb hpref_eq hcv_t2; omega
            · simp at huv; subst huv; exact hcv_t2
          · exfalso
            have hk3 : 3 ≤ k := by omega
            have hpref_lb : k * cost v ≤ (pref.map cost).sum := by
              have : (Q1.length + Q3.length) * cost v ≤ (pref.map cost).sum := by
                rw [Nat.add_mul, ← hQ_sum]; omega
              rw [hQ_len] at this; exact this
            have hcv_lb : C0 + 2 + suf.length + n0 ≤ cost v := by
              clear * - hsum1' hsum3' hQ_sum hnt_sp_sum hnt_sum hsuf_lb hC0_1 hp2 hq3; omega
            have hbound : (k + 1) * (C0 + 2 + suf.length + n0) + suf.length + n0 ≤
                2 * (M + C0 - 1) + C0 := by
              have h1 : (k + 1) * cost v ≤ (pref.map cost).sum + cost v := by
                rw [Nat.add_mul, one_mul]; omega
              have h2 : (k + 1) * (C0 + 2 + suf.length + n0) ≤ (k + 1) * cost v :=
                Nat.mul_le_mul_left _ hcv_lb
              clear * - h1 h2 hsuf_lb hnt_sp_sum hnt_sum hpq hqt hC0 hM3; omega
            have hbound' : (k + 1) * (C0 + 2 + suf.length + n0) + suf.length + n0 + 2 ≤
                2 * M + 3 * C0 := by clear * - hbound hM3 hC0_1; omega
            have hM_k : M = k + 2 + suf.length + n0 := by
              clear * - hnt_sp_len hnt_len hM3; omega
            nlinarith only [hbound', hM_k, hk3, hC0_1]


private lemma s5_op_df_ge1 (side : Bool) (it : S5Item) (hv : it.valid side) :
    ∀ op ∈ it.ops, 1 ≤ s5OpDF op := by
  intro op hop
  have hopv := ((s5e1_s5OpsValid_iff side it.ops).mp hv.2 op hop).2
  cases op with
  | partC y k => simp [s5OpValid] at hopv; simp [s5OpDF]; omega
  | loop12 _ => simp [s5OpDF]; omega
  | pairW _ _ _ _ => simp [s5OpDF]; omega
  | attachC _ _ => simp [s5OpDF]
  | pairC _ _ _ _ => simp [s5OpDF]; omega
  | attachW _ _ => simp [s5OpDF]
  | b2c1 _ => simp [s5OpDF]; omega


private lemma s5_ops_split_2_1 (L : List S5Op) (hL : ∀ op ∈ L, 1 ≤ s5OpDF op) :
    ((L.filter (fun op => decide (2 ≤ s5OpDF op)) : Multiset S5Op) +
      (L.filter (fun op => decide (s5OpDF op = 1)) : Multiset S5Op) = (L : Multiset S5Op)) ∧
    ((L.filter (fun op => decide (2 ≤ s5OpDF op))).map s5OpDF).sum +
      (L.filter (fun op => decide (s5OpDF op = 1))).length = s5OpsDF L := by
  induction L with
  | nil => simp [s5OpsDF]
  | cons op r ih =>
    have hp := hL op (by simp); rcases ih (fun x hx => hL x (by simp [hx])) with ⟨hms, hsum⟩
    by_cases h1 : s5OpDF op = 1
    · refine ⟨by simp only [List.filter_cons, h1, show ¬ (2 ≤ 1) by omega, decide_false, decide_true,
          Bool.false_eq_true, ↓reduceIte, ← Multiset.cons_coe, Multiset.add_cons, hms],
        by simp only [List.filter_cons, h1, show ¬ (2 ≤ 1) by omega, decide_false, decide_true,
          Bool.false_eq_true, ↓reduceIte, List.length_cons, s5OpsDF]; omega⟩
    · have h2 : 2 ≤ s5OpDF op := by omega
      refine ⟨by simp only [List.filter_cons, h1, h2, decide_true, decide_false, Bool.false_eq_true,
          ↓reduceIte, ← Multiset.cons_coe, Multiset.cons_add, hms],
        by simp only [List.filter_cons, h1, h2, decide_true, decide_false, Bool.false_eq_true,
          ↓reduceIte, List.map_cons, List.sum_cons, s5OpsDF]; omega⟩


private lemma s5_box_l1_split_ops {M : ℕ} (hM3 : 3 ≤ M) (b_cur c_in : List S5Item)
    (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (P1_nt P3_nt cl : List (Fin (M - 1)))
    (hpart : (P1_nt : Multiset (Fin (M - 1))) + (P3_nt : Multiset (Fin (M - 1))) +
      (cl : Multiset (Fin (M - 1))) = (List.finRange (M - 1) : Multiset (Fin (M - 1))))
    (hcl_ops_nil : ∀ u ∈ cl, (b_cur[u.val + 1]'(by clear * - hblen; omega)).ops = [] ∧
      (c_in[u.val + 1]'(by clear * - hclen; omega)).ops = [])
    (bag0 bag1 bag3 : List (S5Op × Fin 3))
    (hbag0 : (bag0.map Prod.fst : Multiset S5Op) = ((b_cur[0]'(by clear * - hblen hM3; omega)).ops ++ (c_in[0]'(by clear * - hclen hM3; omega)).ops : Multiset S5Op))
    (hbag1 : (bag1.map Prod.fst : Multiset S5Op) =
      ((P1_nt.map (fun u : Fin (M - 1) => (b_cur[u.val + 1]'(by clear * - hblen; omega)).ops ++ (c_in[u.val + 1]'(by clear * - hclen; omega)).ops)).flatten : Multiset S5Op))
    (hbag3 : (bag3.map Prod.fst : Multiset S5Op) =
      ((P3_nt.map (fun u : Fin (M - 1) => (b_cur[u.val + 1]'(by clear * - hblen; omega)).ops ++ (c_in[u.val + 1]'(by clear * - hclen; omega)).ops)).flatten : Multiset S5Op))
    (hbag1_fac : ∀ p ∈ bag1, p.2 = 0 ∨ p.2 = 1) (hbag3_fac : ∀ p ∈ bag3, p.2 = 0 ∨ p.2 = 2) :
    ∃ (wOps0 cOps0 : List (S5Op × Fin 3)) (wOpsI cOpsI : Fin (M - 1) → List (S5Op × Fin 3)),
      wOps0.map Prod.fst = (b_cur[0]'(by clear * - hblen hM3; omega)).ops ∧
      cOps0.map Prod.fst = (c_in[0]'(by clear * - hclen hM3; omega)).ops ∧
      (∀ u : Fin (M - 1), (wOpsI u).map Prod.fst = (b_cur[u.val + 1]'(by clear * - hblen; omega)).ops) ∧
      (∀ u : Fin (M - 1), (cOpsI u).map Prod.fst = (c_in[u.val + 1]'(by clear * - hclen; omega)).ops) ∧
      (∀ u ∈ P1_nt, (∀ p ∈ wOpsI u, p.2 = 0 ∨ p.2 = 1) ∧ (∀ p ∈ cOpsI u, p.2 = 0 ∨ p.2 = 1)) ∧
      (∀ u ∈ P3_nt, (∀ p ∈ wOpsI u, p.2 = 0 ∨ p.2 = 2) ∧ (∀ p ∈ cOpsI u, p.2 = 0 ∨ p.2 = 2)) ∧
      (∀ u ∈ cl, wOpsI u = [] ∧ cOpsI u = []) ∧
      (∀ f : Fin 3, (wOps0.map (fun z : S5Op × Fin 3 => if z.2 = f then s5OpDF z.1 else 0)).sum +
        (cOps0.map (fun z : S5Op × Fin 3 => if z.2 = f then s5OpDF z.1 else 0)).sum =
        (bag0.map (fun z : S5Op × Fin 3 => if z.2 = f then s5OpDF z.1 else 0)).sum) ∧
      (∀ f : Fin 3,
        (∑ u : Fin (M - 1), ((wOpsI u).map (fun z : S5Op × Fin 3 => if z.2 = f then s5OpDF z.1 else 0)).sum) +
        (∑ u : Fin (M - 1), ((cOpsI u).map (fun z : S5Op × Fin 3 => if z.2 = f then s5OpDF z.1 else 0)).sum) =
        (bag1.map (fun z : S5Op × Fin 3 => if z.2 = f then s5OpDF z.1 else 0)).sum +
        (bag3.map (fun z : S5Op × Fin 3 => if z.2 = f then s5OpDF z.1 else 0)).sum) := by
  rcases s5_split_placed_over_lists [(b_cur[0]'(by clear * - hblen hM3; omega)).ops, (c_in[0]'(by clear * - hclen hM3; omega)).ops] bag0
      (by simpa using hbag0) with ⟨pls0, hpls0_len, hpls0_get, hpls0_ms⟩
  let wOps0 := pls0[0]'(by simp [hpls0_len]); let cOps0 := pls0[1]'(by simp [hpls0_len])
  let L1_pairs := (P1_nt.map (fun u => [(b_cur[u.val + 1]'(by clear * - hblen; omega)).ops, (c_in[u.val + 1]'(by clear * - hclen; omega)).ops])).flatten
  let L3_pairs := (P3_nt.map (fun u => [(b_cur[u.val + 1]'(by clear * - hblen; omega)).ops, (c_in[u.val + 1]'(by clear * - hclen; omega)).ops])).flatten
  have hL1_flat : L1_pairs.flatten = (P1_nt.map (fun u => (b_cur[u.val + 1]'(by clear * - hblen; omega)).ops ++ (c_in[u.val + 1]'(by clear * - hclen; omega)).ops)).flatten := by
    dsimp only [L1_pairs]; clear * - ; induction P1_nt with | nil => simp | cons a r ih => simp [ih]
  have hL3_flat : L3_pairs.flatten = (P3_nt.map (fun u => (b_cur[u.val + 1]'(by clear * - hblen; omega)).ops ++ (c_in[u.val + 1]'(by clear * - hclen; omega)).ops)).flatten := by
    dsimp only [L3_pairs]; clear * - ; induction P3_nt with | nil => simp | cons a r ih => simp [ih]
  have hL1_len : L1_pairs.length = 2 * P1_nt.length := by
    dsimp only [L1_pairs]; clear * - ; induction P1_nt with | nil => simp | cons a r ih => simp [ih]; omega
  have hL3_len : L3_pairs.length = 2 * P3_nt.length := by
    dsimp only [L3_pairs]; clear * - ; induction P3_nt with | nil => simp | cons a r ih => simp [ih]; omega
  have hL_get_gen : ∀ (L : List (Fin (M - 1))) (j : ℕ) (hj : j < L.length),
      let K := (L.map (fun u => [(b_cur[u.val + 1]'(by clear * - hblen; omega)).ops, (c_in[u.val + 1]'(by clear * - hclen; omega)).ops])).flatten
      ∀ (h1 : 2 * j < K.length) (h2 : 2 * j + 1 < K.length),
        K[2 * j]'h1 = (b_cur[(L[j]'hj).val + 1]'(by have := (L[j]'hj).isLt; clear * - this hblen; omega)).ops ∧
        K[2 * j + 1]'h2 = (c_in[(L[j]'hj).val + 1]'(by have := (L[j]'hj).isLt; clear * - this hclen; omega)).ops := by
    intro L; induction L with
    | nil => intro _ hj; simp at hj
    | cons a r ih =>
      intro j hj K h1 h2; cases j with
      | zero => simp [K]
      | succ j' =>
        have hj' : j' < r.length := by simp at hj; omega
        have hK : K = (b_cur[a.val + 1]'(by clear * - hblen; omega)).ops :: (c_in[a.val + 1]'(by clear * - hclen; omega)).ops ::
            (r.map (fun u => [(b_cur[u.val + 1]'(by clear * - hblen; omega)).ops, (c_in[u.val + 1]'(by clear * - hclen; omega)).ops])).flatten := by simp [K]
        have := ih j' hj' (by rw [hK, List.length_cons, List.length_cons] at h1; omega)
          (by rw [hK, List.length_cons, List.length_cons] at h2; omega)
        simpa [hK, show 2 * (j' + 1) = (2 * j') + 2 by omega, show 2 * (j' + 1) + 1 = (2 * j' + 1) + 2 by omega] using this
  rcases s5_split_placed_over_lists L1_pairs bag1 (by rw [hL1_flat]; exact hbag1) with ⟨pls1, hpls1_len, hpls1_get, hpls1_ms⟩
  rcases s5_split_placed_over_lists L3_pairs bag3 (by rw [hL3_flat]; exact hbag3) with ⟨pls3, hpls3_len, hpls3_get, hpls3_ms⟩
  have hnd_all : (P1_nt ++ P3_nt ++ cl).Nodup :=
    (Multiset.coe_eq_coe.mp (by simpa [Multiset.coe_add] using hpart)).nodup_iff.mpr (List.nodup_finRange _)
  have hnd1 : P1_nt.Nodup := (List.nodup_append.mp (List.nodup_append.mp hnd_all).1).1
  have hnd3 : P3_nt.Nodup := (List.nodup_append.mp (List.nodup_append.mp hnd_all).1).2.1
  have hdisj13 : ∀ u ∈ P1_nt, u ∉ P3_nt := fun u h1 h3 => (List.nodup_append.mp (List.nodup_append.mp hnd_all).1).2.2 u h1 u h3 rfl
  have hdisj1c : ∀ u ∈ P1_nt, u ∉ cl := fun u h1 hc => (List.nodup_append.mp hnd_all).2.2 u (by simp [h1]) u hc rfl
  have hdisj3c : ∀ u ∈ P3_nt, u ∉ cl := fun u h3 hc => (List.nodup_append.mp hnd_all).2.2 u (by simp [h3]) u hc rfl
  let wOpsI : Fin (M - 1) → List (S5Op × Fin 3) := fun u =>
    if h1 : u ∈ P1_nt then pls1[2 * P1_nt.idxOf u]'(by have := List.idxOf_lt_length_of_mem h1; clear * - this hpls1_len hL1_len; omega)
    else if h3 : u ∈ P3_nt then pls3[2 * P3_nt.idxOf u]'(by have := List.idxOf_lt_length_of_mem h3; clear * - this hpls3_len hL3_len; omega)
    else []
  let cOpsI : Fin (M - 1) → List (S5Op × Fin 3) := fun u =>
    if h1 : u ∈ P1_nt then pls1[2 * P1_nt.idxOf u + 1]'(by have := List.idxOf_lt_length_of_mem h1; clear * - this hpls1_len hL1_len; omega)
    else if h3 : u ∈ P3_nt then pls3[2 * P3_nt.idxOf u + 1]'(by have := List.idxOf_lt_length_of_mem h3; clear * - this hpls3_len hL3_len; omega)
    else []
  have hmem_all : ∀ u : Fin (M - 1), u ∈ P1_nt ∨ u ∈ P3_nt ∨ u ∈ cl := fun u => by
    have hm : u ∈ ((P1_nt ++ P3_nt ++ cl : List _) : Multiset _) := by
      rw [← Multiset.coe_add, ← Multiset.coe_add, hpart]; exact Multiset.mem_coe.mpr (List.mem_finRange u)
    simpa [List.mem_append, or_assoc] using Multiset.mem_coe.mp hm
  refine ⟨wOps0, cOps0, wOpsI, cOpsI, hpls0_get 0 (by simp), hpls0_get 1 (by simp), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u; dsimp only [wOpsI]
    by_cases h1 : u ∈ P1_nt
    · have hidx := List.idxOf_lt_length_of_mem h1
      rw [dif_pos h1, hpls1_get (2 * P1_nt.idxOf u) (by clear * - hidx hL1_len; omega),
        (hL_get_gen P1_nt (P1_nt.idxOf u) hidx (by change 2 * _ < L1_pairs.length; clear * - hidx hL1_len; omega)
          (by change 2 * _ + 1 < L1_pairs.length; clear * - hidx hL1_len; omega)).1]
      simp only [List.getElem_idxOf]
    · rw [dif_neg h1]
      by_cases h3 : u ∈ P3_nt
      · have hidx := List.idxOf_lt_length_of_mem h3
        rw [dif_pos h3, hpls3_get (2 * P3_nt.idxOf u) (by clear * - hidx hL3_len; omega),
          (hL_get_gen P3_nt (P3_nt.idxOf u) hidx (by change 2 * _ < L3_pairs.length; clear * - hidx hL3_len; omega)
            (by change 2 * _ + 1 < L3_pairs.length; clear * - hidx hL3_len; omega)).1]
        simp only [List.getElem_idxOf]
      · rw [dif_neg h3]
        have huc : u ∈ cl := (hmem_all u).resolve_left h1 |>.resolve_left h3
        simp [(hcl_ops_nil u huc).1]
  · intro u; dsimp only [cOpsI]
    by_cases h1 : u ∈ P1_nt
    · have hidx := List.idxOf_lt_length_of_mem h1
      rw [dif_pos h1, hpls1_get (2 * P1_nt.idxOf u + 1) (by clear * - hidx hL1_len; omega),
        (hL_get_gen P1_nt (P1_nt.idxOf u) hidx (by change 2 * _ < L1_pairs.length; clear * - hidx hL1_len; omega)
          (by change 2 * _ + 1 < L1_pairs.length; clear * - hidx hL1_len; omega)).2]
      simp only [List.getElem_idxOf]
    · rw [dif_neg h1]
      by_cases h3 : u ∈ P3_nt
      · have hidx := List.idxOf_lt_length_of_mem h3
        rw [dif_pos h3, hpls3_get (2 * P3_nt.idxOf u + 1) (by clear * - hidx hL3_len; omega),
          (hL_get_gen P3_nt (P3_nt.idxOf u) hidx (by change 2 * _ < L3_pairs.length; clear * - hidx hL3_len; omega)
            (by change 2 * _ + 1 < L3_pairs.length; clear * - hidx hL3_len; omega)).2]
        simp only [List.getElem_idxOf]
      · rw [dif_neg h3]
        have huc : u ∈ cl := (hmem_all u).resolve_left h1 |>.resolve_left h3
        simp [(hcl_ops_nil u huc).2]
  · intro u h1
    have hidx := List.idxOf_lt_length_of_mem h1
    have hm1 : ∀ p ∈ pls1[2 * P1_nt.idxOf u]'(by clear * - hidx hpls1_len hL1_len; omega), p ∈ bag1 := fun p hp =>
      Multiset.mem_coe.mp (hpls1_ms ▸ Multiset.mem_coe.mpr (List.mem_flatten.mpr ⟨_, List.getElem_mem _, hp⟩))
    have hm2 : ∀ p ∈ pls1[2 * P1_nt.idxOf u + 1]'(by clear * - hidx hpls1_len hL1_len; omega), p ∈ bag1 := fun p hp =>
      Multiset.mem_coe.mp (hpls1_ms ▸ Multiset.mem_coe.mpr (List.mem_flatten.mpr ⟨_, List.getElem_mem _, hp⟩))
    exact ⟨fun p hp => by simp only [wOpsI, dif_pos h1] at hp; exact hbag1_fac p (hm1 p hp),
      fun p hp => by simp only [cOpsI, dif_pos h1] at hp; exact hbag1_fac p (hm2 p hp)⟩
  · intro u h3
    have hn1 : u ∉ P1_nt := fun h => hdisj13 u h h3
    have hidx := List.idxOf_lt_length_of_mem h3
    have hm1 : ∀ p ∈ pls3[2 * P3_nt.idxOf u]'(by clear * - hidx hpls3_len hL3_len; omega), p ∈ bag3 := fun p hp =>
      Multiset.mem_coe.mp (hpls3_ms ▸ Multiset.mem_coe.mpr (List.mem_flatten.mpr ⟨_, List.getElem_mem _, hp⟩))
    have hm2 : ∀ p ∈ pls3[2 * P3_nt.idxOf u + 1]'(by clear * - hidx hpls3_len hL3_len; omega), p ∈ bag3 := fun p hp =>
      Multiset.mem_coe.mp (hpls3_ms ▸ Multiset.mem_coe.mpr (List.mem_flatten.mpr ⟨_, List.getElem_mem _, hp⟩))
    exact ⟨fun p hp => by simp only [wOpsI, dif_neg hn1, dif_pos h3] at hp; exact hbag3_fac p (hm1 p hp),
      fun p hp => by simp only [cOpsI, dif_neg hn1, dif_pos h3] at hp; exact hbag3_fac p (hm2 p hp)⟩
  · intro u huc
    have h1 : u ∉ P1_nt := fun h => hdisj1c u h huc
    have h3 : u ∉ P3_nt := fun h => hdisj3c u h huc
    simp [wOpsI, cOpsI, h1, h3]
  · intro f
    have hms0 := congrArg (fun m : Multiset (S5Op × Fin 3) => (m.map (fun z => if z.2 = f then s5OpDF z.1 else 0)).sum) hpls0_ms
    simp only [Multiset.map_coe, Multiset.sum_coe] at hms0
    rcases List.length_eq_two.mp hpls0_len with ⟨A0, B0, hAB⟩
    have hfl : pls0.flatten = A0 ++ B0 := by simp [hAB]
    rw [hfl, List.map_append, List.sum_append] at hms0; simpa [wOps0, cOps0, hAB] using hms0
  · intro f
    let g : Fin (M - 1) → ℕ := fun u =>
      ((wOpsI u).map (fun z => if z.2 = f then s5OpDF z.1 else 0)).sum +
      ((cOpsI u).map (fun z => if z.2 = f then s5OpDF z.1 else 0)).sum
    rw [← Finset.sum_add_distrib]
    have hfr : (∑ u : Fin (M - 1), g u) = ((List.finRange (M - 1)).map g).sum := by
      rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem <;> simp
    rw [hfr]
    have hp_g := congrArg (fun m : Multiset (Fin (M - 1)) => (m.map g).sum) hpart
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_coe, Multiset.sum_coe] at hp_g
    rw [← hp_g]
    have hcl_g : (cl.map g).sum = 0 := List.sum_eq_zero (fun x hx => by
      rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
      have h1 : u ∉ P1_nt := fun h => hdisj1c u h hu
      have h3 : u ∉ P3_nt := fun h => hdisj3c u h hu
      simp [g, wOpsI, cOpsI, h1, h3])
    have hflat_g : ∀ (L : List (Fin (M - 1))) (pls : List (List (S5Op × Fin 3)))
        (hnd : L.Nodup) (hlp : pls.length = 2 * L.length)
        (hget : ∀ u (hu : u ∈ L), g u = ((pls[2 * L.idxOf u]'(by have := List.idxOf_lt_length_of_mem hu; clear * - this hlp; omega)).map
            (fun z => if z.2 = f then s5OpDF z.1 else 0)).sum +
            ((pls[2 * L.idxOf u + 1]'(by have := List.idxOf_lt_length_of_mem hu; clear * - this hlp; omega)).map
            (fun z => if z.2 = f then s5OpDF z.1 else 0)).sum),
        (L.map g).sum = (pls.flatten.map (fun z => if z.2 = f then s5OpDF z.1 else 0)).sum := by
      intro L pls hnd hlp hget
      let phi : List (S5Op × Fin 3) → ℕ := fun K => (K.map (fun z => if z.2 = f then s5OpDF z.1 else 0)).sum
      have hfl : (pls.flatten.map (fun z => if z.2 = f then s5OpDF z.1 else 0)).sum = (pls.map phi).sum := by
        clear * - ; induction pls with | nil => simp [phi] | cons a r ih =>
          simp only [List.flatten_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]; rfl
      rw [hfl]
      have hL_of : (L.map g).sum = ∑ i : Fin L.length, (phi (pls[2 * i.val]'(by clear * - hlp; omega)) + phi (pls[2 * i.val + 1]'(by clear * - hlp; omega))) := by
        rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp)
        intro i hi _; simp only [List.getElem_map, List.getElem_ofFn]
        have hm : L[i]'(by simpa using hi) ∈ L := List.getElem_mem _
        have hidx : L.idxOf (L[i]'(by simpa using hi)) = i := List.Nodup.idxOf_getElem hnd i (by simpa using hi)
        simpa [hidx, phi] using hget _ hm
      rw [hL_of]
      have h2sum : ∀ (n : ℕ) (K : List ℕ) (hK : K.length = 2 * n),
          (∑ i : Fin n, (K[2 * i.val]'(by clear * - hK; omega) + K[2 * i.val + 1]'(by clear * - hK; omega))) = K.sum := by
        intro n; induction n with
        | zero => intro K hK; have := List.eq_nil_of_length_eq_zero hK; subst this; simp
        | succ n ihn =>
          intro K hK
          cases K with
          | nil => simp at hK
          | cons a r1 => cases r1 with
            | nil => simp at hK; omega
            | cons b r2 =>
              rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, mul_zero, zero_add, Fin.val_succ,
                List.getElem_cons_zero, List.getElem_cons_succ, List.sum_cons]
              have hr2 := ihn r2 (by simp at hK; omega)
              have hcongr : (∑ i : Fin n, ((a :: b :: r2)[2 * (i.val + 1)]'(by simp at hK ⊢; omega) +
                  (b :: r2)[2 * (i.val + 1)]'(by simp at hK ⊢; omega))) =
                  ∑ i : Fin n, (r2[2 * i.val]'(by simp at hK; omega) + r2[2 * i.val + 1]'(by simp at hK; omega)) :=
                Finset.sum_congr rfl (fun i _ => by
                  simp only [show 2 * (i.val + 1) = (2 * i.val) + 2 by omega, List.getElem_cons_succ])
              rw [hcongr, hr2]; omega
      simpa using h2sum L.length (pls.map phi) (by simp [hlp])
    have hP1_g := hflat_g P1_nt pls1 hnd1 (by clear * - hpls1_len hL1_len; omega) (fun u hu => by simp [g, wOpsI, cOpsI, hu])
    have hP3_g := hflat_g P3_nt pls3 hnd3 (by clear * - hpls3_len hL3_len; omega) (fun u hu => by
      have hn1 : u ∉ P1_nt := fun h => hdisj13 u h hu
      simp [g, wOpsI, cOpsI, hn1, hu])
    have hms1 := congrArg (fun m : Multiset (S5Op × Fin 3) => (m.map (fun z => if z.2 = f then s5OpDF z.1 else 0)).sum) hpls1_ms
    have hms3 := congrArg (fun m : Multiset (S5Op × Fin 3) => (m.map (fun z => if z.2 = f then s5OpDF z.1 else 0)).sum) hpls3_ms
    simp only [Multiset.map_coe, Multiset.sum_coe] at hms1 hms3
    rw [hcl_g, add_zero, hP1_g, hP3_g, hms1, hms3]


private def s5Greedy1D {α : Type*} (w : α → ℕ) (target : ℕ) : List α → ℕ → List α × List α
  | [], _ => ([], [])
  | x :: rest, cur =>
    if cur + w x ≤ target then
      let (A, B) := s5Greedy1D w target rest (cur + w x)
      (x :: A, B)
    else
      let (A, B) := s5Greedy1D w target rest cur
      (A, x :: B)


private lemma s5Greedy1D_props {α : Type*} (w : α → ℕ) (target : ℕ) :
    ∀ (L : List α) (cur : ℕ), cur ≤ target →
      let res := s5Greedy1D w target L cur
      (res.1 : Multiset α) + (res.2 : Multiset α) = (L : Multiset α) ∧
      cur + (res.1.map w).sum ≤ target ∧
      (∀ x ∈ res.2, target < cur + (res.1.map w).sum + w x) := by
  intro L
  induction L with
  | nil => intro cur hcur; simp [s5Greedy1D, hcur]
  | cons x rest ih =>
    intro cur hcur
    simp only [s5Greedy1D]
    split_ifs with htake
    · have hih := ih (cur + w x) htake
      refine ⟨?_, ?_, ?_⟩
      · have h1 := hih.1; simp only [← Multiset.cons_coe, Multiset.cons_add]; rw [h1]
      · simp only [List.map_cons, List.sum_cons]; have := hih.2.1; omega
      · intro y hy; simp only [List.map_cons, List.sum_cons]; have := hih.2.2 y hy; omega
    · have hih := ih cur hcur
      refine ⟨?_, hih.2.1, ?_⟩
      · have h1 := hih.1; simp only [← Multiset.cons_coe, Multiset.add_cons]; rw [h1]
      · intro y hy; rcases List.mem_cons.mp hy with rfl | hr
        · omega
        · exact hih.2.2 y hr


private lemma s5_list_exists_min {α : Type*} (w : α → ℕ) :
    ∀ (L : List α), L ≠ [] → ∃ z ∈ L, ∀ y ∈ L, w z ≤ w y := by
  intro L
  induction L with
  | nil => intro h; exact (h rfl).elim
  | cons a rest ih =>
    intro _
    cases rest with
    | nil => exact ⟨a, by simp, fun y hy => by simp at hy; subst hy; exact le_rfl⟩
    | cons b tl =>
      rcases ih (by simp) with ⟨z, hz, hmin⟩
      by_cases hle : w a ≤ w z
      · refine ⟨a, by simp, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hyr
        · exact le_rfl
        · exact le_trans hle (hmin y hyr)
      · refine ⟨z, List.mem_cons_of_mem a hz, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hyr
        · omega
        · exact hmin y hyr


private lemma s5Greedy1D_gap_lt_of_min {α : Type*} (w : α → ℕ) (target : ℕ) :
    ∀ (L : List α) (cur : ℕ), cur ≤ target → List.Pairwise (fun a b => w a ≥ w b) L →
      ∀ z ∈ (s5Greedy1D w target L cur).2,
        (∀ y ∈ (s5Greedy1D w target L cur).2, w z ≤ w y) →
        target + ((L.filter (fun x => decide (w x < w z))).map w).sum <
          cur + ((s5Greedy1D w target L cur).1.map w).sum + w z := by
  intro L
  induction L with
  | nil => intro cur _ _ z hz _; simp [s5Greedy1D] at hz
  | cons x rest ih =>
    intro cur hcur hpw z hz hmin
    have hhd := (List.pairwise_cons.mp hpw).1
    have htl := (List.pairwise_cons.mp hpw).2
    simp only [s5Greedy1D] at hz hmin ⊢
    split_ifs at hz hmin ⊢ with htake
    · have hz_mem : z ∈ rest := by
        have hp := (s5Greedy1D_props w target rest (cur + w x) htake).1
        have : z ∈ (rest : Multiset α) := by rw [← hp]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hz))
        exact Multiset.mem_coe.mp this
      have hxz : w x ≥ w z := hhd z hz_mem
      have hih := ih (cur + w x) htake htl z hz hmin
      simp only [List.filter_cons, decide_eq_true_eq, show ¬ (w x < w z) by omega, ite_false,
        List.map_cons, List.sum_cons]
      omega
    · rcases List.mem_cons.mp hz with rfl | hzr
      · have hfilt_R : ((s5Greedy1D w target rest cur).2.filter (fun y => decide (w y < w z))) = [] := by
          rw [List.filter_eq_nil_iff]; intro y hy; simp
          exact hmin y (List.mem_cons_of_mem z hy)
        have hsub : ((rest.filter (fun y => decide (w y < w z))).map w).sum ≤
            ((s5Greedy1D w target rest cur).1.map w).sum := by
          have hp := (s5Greedy1D_props w target rest cur hcur).1
          have hf := congrArg (fun m : Multiset α => ((m.filter (fun y => w y < w z)).map w).sum) hp
          simp only [Multiset.filter_add, Multiset.map_add, Multiset.sum_add, Multiset.filter_coe,
            Multiset.map_coe, Multiset.sum_coe] at hf
          rw [hfilt_R, List.map_nil, List.sum_nil, add_zero] at hf
          rw [← hf]
          have hle_filt : ∀ (K : List α), ((K.filter (fun y => decide (w y < w z))).map w).sum ≤ (K.map w).sum := fun K => by
            induction K with | nil => simp | cons a r ihk => simp only [List.filter_cons]; split_ifs <;> simp <;> omega
          exact hle_filt (s5Greedy1D w target rest cur).1
        simp only [List.filter_cons, decide_eq_true_eq, lt_irrefl, ite_false]
        omega
      · have hz_mem : z ∈ rest := by
          have hp := (s5Greedy1D_props w target rest cur hcur).1
          have : z ∈ (rest : Multiset α) := by rw [← hp]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hzr))
          exact Multiset.mem_coe.mp this
        have hxz : w x ≥ w z := hhd z hz_mem
        have hih := ih cur hcur htl z hzr (fun y hy => hmin y (List.mem_cons_of_mem x hy))
        simp only [List.filter_cons, decide_eq_true_eq, show ¬ (w x < w z) by omega, ite_false]
        exact hih


private lemma s5_lt0 {M n : ℕ} (h1 : n = M) (h2 : 3 ≤ M) : 0 < n := by omega


private lemma s5_succ_lt {M n i : ℕ} (h1 : n = M) (hi : i < M - 1) : i + 1 < n := by omega


private def s5ItemU1 (it : S5Item) : ℕ :=
  (it.ops.filter (fun op => decide (s5OpDF op = 1))).length


private def s5Greedy1DPlace {α : Type*} (w : α → ℕ) (target : ℕ) (f_in f_out : Fin 3) :
    List α → ℕ → List (α × Fin 3)
  | [], _ => []
  | x :: rest, cur =>
    if cur + w x ≤ target then (x, f_in) :: s5Greedy1DPlace w target f_in f_out rest (cur + w x)
    else (x, f_out) :: s5Greedy1DPlace w target f_in f_out rest cur


private lemma s5Greedy1DPlace_props {α : Type*} (w : α → ℕ) (target : ℕ) (f_in f_out : Fin 3)
    (hne : f_in ≠ f_out) :
    ∀ (L : List α) (cur : ℕ),
      let pl := s5Greedy1DPlace w target f_in f_out L cur
      let gr := s5Greedy1D w target L cur
      pl.map Prod.fst = L ∧
      (∀ p ∈ pl, p.2 = f_in ∨ p.2 = f_out) ∧
      (pl.map (fun p : α × Fin 3 => if p.2 = f_in then w p.1 else 0)).sum = (gr.1.map w).sum ∧
      (pl.map (fun p : α × Fin 3 => if p.2 = f_out then w p.1 else 0)).sum = (gr.2.map w).sum ∧
      (∀ f : Fin 3, f ≠ f_in → f ≠ f_out →
        (pl.map (fun p : α × Fin 3 => if p.2 = f then w p.1 else 0)).sum = 0) := by
  intro L
  induction L with
  | nil => intro cur; simp [s5Greedy1DPlace, s5Greedy1D]
  | cons x rest ih =>
    intro cur
    simp only [s5Greedy1DPlace, s5Greedy1D]
    split_ifs with htake
    · rcases ih (cur + w x) with ⟨h1, h2, h3, h4, h5⟩
      rcases hgr : s5Greedy1D w target rest (cur + w x) with ⟨A, B⟩
      rw [hgr] at h3 h4
      refine ⟨by simp [h1], fun p hp => by rcases List.mem_cons.mp hp with rfl | hr; exact Or.inl rfl; exact h2 p hr,
        by simp [h3], by simp [hne, h4], fun f hf1 hf2 => by simp [Ne.symm hf1, h5 f hf1 hf2]⟩
    · rcases ih cur with ⟨h1, h2, h3, h4, h5⟩
      rcases hgr : s5Greedy1D w target rest cur with ⟨A, B⟩
      rw [hgr] at h3 h4
      refine ⟨by simp [h1], fun p hp => by rcases List.mem_cons.mp hp with rfl | hr; exact Or.inr rfl; exact h2 p hr,
        by simp [Ne.symm hne, h3], by simp [h4], fun f hf1 hf2 => by simp [Ne.symm hf2, h5 f hf1 hf2]⟩


private lemma s5_box_room_trace_aux {α : Type*} (cost key : α → ℕ)
    (_hkey_mono : ∀ a b, key a ≥ key b → cost a ≥ cost b) {l1 s1 l3 s3 : ℕ} :
    let ch : List α → List α → α → Bool :=
      fun Q1 Q3 _ => decide (s3 - (Q3.map cost).sum < s1 - (Q1.map cost).sum)
    ∀ (L Q1 Q3 P1 P3 : List α),
      List.Pairwise (fun a b => key a ≥ key b) L →
      (∀ x ∈ Q1, ∀ y ∈ L, key x ≥ key y) →
      (∀ x ∈ Q3, ∀ y ∈ L, key x ≥ key y) →
      Q1.length ≤ l1 → (Q1.map cost).sum ≤ s1 →
      Q3.length ≤ l3 → (Q3.map cost).sum ≤ s3 →
      s5TwoBinRun cost l1 s1 l3 s3 ch L Q1 Q3 = some (P1, P3) →
      (∃ R1 R3 : List α, P1 = R1 ++ Q1 ∧ P3 = R3 ++ Q3 ∧
        (∀ x ∈ R1, ∀ y ∈ Q1, key y ≥ key x) ∧ (∀ x ∈ R3, ∀ y ∈ Q3, key y ≥ key x) ∧
        (R1 ≠ [] → ∃ v T1 S3_a S3_b, P1 = v :: T1 ∧ P3 = S3_a ++ S3_b ∧
          (∀ x ∈ T1, key v ≤ key x) ∧ (∀ x ∈ S3_b, key v ≤ key x) ∧ (∀ x ∈ S3_a, key x ≤ key v) ∧
          (P3.length < l3 → s3 - (P3.map cost).sum + (S3_a.map cost).sum < s1 - (P1.map cost).sum + cost v)) ∧
        (R3 ≠ [] → ∃ v T3 S1_a S1_b, P3 = v :: T3 ∧ P1 = S1_a ++ S1_b ∧
          (∀ x ∈ T3, key v ≤ key x) ∧ (∀ x ∈ S1_b, key v ≤ key x) ∧ (∀ x ∈ S1_a, key x ≤ key v) ∧
          (P1.length < l1 → s1 - (P1.map cost).sum + (S1_a.map cost).sum ≤ s3 - (P3.map cost).sum + cost v))) := by
  intro ch L
  induction L with
  | nil =>
    intro Q1 Q3 P1 P3 _ _ _ _ _ _ _ hrun
    simp [s5TwoBinRun] at hrun; rcases hrun with ⟨rfl, rfl⟩
    exact ⟨[], [], rfl, rfl, fun _ h => by simp at h, fun _ h => by simp at h,
      fun h => (h rfl).elim, fun h => (h rfl).elim⟩
  | cons u rest ih =>
    intro Q1 Q3 P1 P3 hpw hQ1k hQ3k hl1 hs1 hl3 hs3 hrun
    have hhd := (List.pairwise_cons.mp hpw).1
    have htl := (List.pairwise_cons.mp hpw).2
    have hQ1_rest : ∀ x ∈ Q1, ∀ y ∈ rest, key x ≥ key y := fun x hx y hy => hQ1k x hx y (by simp [hy])
    have hQ3_rest : ∀ x ∈ Q3, ∀ y ∈ rest, key x ≥ key y := fun x hx y hy => hQ3k x hx y (by simp [hy])
    have hstep1 : ∀ (h1 : Q1.length + 1 ≤ l1 ∧ (Q1.map cost).sum + cost u ≤ s1)
        (hwhy : ¬ (Q3.length + 1 ≤ l3 ∧ (Q3.map cost).sum + cost u ≤ s3) ∨
          s3 - (Q3.map cost).sum < s1 - (Q1.map cost).sum),
        s5TwoBinRun cost l1 s1 l3 s3 ch rest (u :: Q1) Q3 = some (P1, P3) →
        ∃ R1 R3 : List α, P1 = R1 ++ Q1 ∧ P3 = R3 ++ Q3 ∧
          (∀ x ∈ R1, ∀ y ∈ Q1, key y ≥ key x) ∧ (∀ x ∈ R3, ∀ y ∈ Q3, key y ≥ key x) ∧
          (R1 ≠ [] → ∃ v T1 S3_a S3_b, P1 = v :: T1 ∧ P3 = S3_a ++ S3_b ∧
            (∀ x ∈ T1, key v ≤ key x) ∧ (∀ x ∈ S3_b, key v ≤ key x) ∧ (∀ x ∈ S3_a, key x ≤ key v) ∧
            (P3.length < l3 → s3 - (P3.map cost).sum + (S3_a.map cost).sum < s1 - (P1.map cost).sum + cost v)) ∧
          (R3 ≠ [] → ∃ v T3 S1_a S1_b, P3 = v :: T3 ∧ P1 = S1_a ++ S1_b ∧
            (∀ x ∈ T3, key v ≤ key x) ∧ (∀ x ∈ S1_b, key v ≤ key x) ∧ (∀ x ∈ S1_a, key x ≤ key v) ∧
            (P1.length < l1 → s1 - (P1.map cost).sum + (S1_a.map cost).sum ≤ s3 - (P3.map cost).sum + cost v)) := by
      intro h1 hwhy hr
      have huQ1 : ∀ x ∈ u :: Q1, ∀ y ∈ rest, key x ≥ key y := fun x hx y hy => by
        rcases List.mem_cons.mp hx with rfl | hx'; exact hhd y hy; exact hQ1_rest x hx' y hy
      rcases ih (u :: Q1) Q3 P1 P3 htl huQ1 hQ3_rest (by simp; omega) (by simp; omega) hl3 hs3 hr with
        ⟨R1', R3', hP1eq, hP3eq, hR1k, hR3k, htr1, htr3⟩
      have hP1s := (s5TwoBinRun_sound cost l1 s1 l3 s3 ch rest (u :: Q1) Q3
        (by simp; omega) (by simp; omega) hl3 hs3).1 P1 P3 hr
      refine ⟨R1' ++ [u], R3', by rw [hP1eq]; simp, hP3eq,
        fun x hx y hy => by
          rcases List.mem_append.mp hx with hx1 | hxu
          · exact hR1k x hx1 y (List.mem_cons_of_mem u hy)
          · simp at hxu; rw [hxu]; exact hQ1k y hy u (by simp),
        hR3k, fun _ => ?_, htr3⟩
      by_cases hR1nil : R1' = []
      · subst hR1nil; simp only [List.nil_append] at hP1eq
        refine ⟨u, Q1, R3', Q3, hP1eq, hP3eq, fun x hx => hQ1k x hx u (by simp),
          fun x hx => hQ3k x hx u (by simp), fun x hx => ?_, fun hP3lt => ?_⟩
        · have hx_rest : x ∈ rest := by
            have hcancel : (R3' : Multiset α) = (rest : Multiset α) := by
              have h2 := hP1s.1; rw [hP1eq, hP3eq] at h2
              simp only [Multiset.coe_add] at h2
              have h3 : ((u :: Q1 : List α) : Multiset α) + ((R3' : Multiset α) + (Q3 : Multiset α)) =
                  ((u :: Q1 : List α) : Multiset α) + ((rest : Multiset α) + (Q3 : Multiset α)) := by
                calc ((u :: Q1 : List α) : Multiset α) + ((R3' : Multiset α) + (Q3 : Multiset α))
                    = (rest : Multiset α) + ((u :: Q1 : List α) : Multiset α) + (Q3 : Multiset α) := h2
                  _ = ((u :: Q1 : List α) : Multiset α) + ((rest : Multiset α) + (Q3 : Multiset α)) := by ac_rfl
              exact add_right_cancel (add_left_cancel h3)
            exact Multiset.mem_coe.mp (hcancel ▸ Multiset.mem_coe.mpr hx)
          exact hhd x hx_rest
        · have hQ3l : Q3.length < l3 := by rw [hP3eq, List.length_append] at hP3lt; omega
          have hP3sum : (P3.map cost).sum = (R3'.map cost).sum + (Q3.map cost).sum := by
            rw [hP3eq, List.map_append, List.sum_append]
          have hP1sum : (P1.map cost).sum = cost u + (Q1.map cost).sum := by
            rw [hP1eq, List.map_cons, List.sum_cons]
          have hP3_le := hP1s.2.2.2.2
          rcases hwhy with hno3 | hroom
          · have hgt : s3 < (Q3.map cost).sum + cost u := by clear * - hno3 hQ3l; omega
            clear * - hgt hP3sum hP1sum hP3_le hs3 h1; omega
          · clear * - hroom hP3sum hP1sum hP3_le hs3 h1; omega
      · exact htr1 hR1nil
    have hstep3 : ∀ (h3 : Q3.length + 1 ≤ l3 ∧ (Q3.map cost).sum + cost u ≤ s3)
        (hwhy : ¬ (Q1.length + 1 ≤ l1 ∧ (Q1.map cost).sum + cost u ≤ s1) ∨
          s1 - (Q1.map cost).sum ≤ s3 - (Q3.map cost).sum),
        s5TwoBinRun cost l1 s1 l3 s3 ch rest Q1 (u :: Q3) = some (P1, P3) →
        ∃ R1 R3 : List α, P1 = R1 ++ Q1 ∧ P3 = R3 ++ Q3 ∧
          (∀ x ∈ R1, ∀ y ∈ Q1, key y ≥ key x) ∧ (∀ x ∈ R3, ∀ y ∈ Q3, key y ≥ key x) ∧
          (R1 ≠ [] → ∃ v T1 S3_a S3_b, P1 = v :: T1 ∧ P3 = S3_a ++ S3_b ∧
            (∀ x ∈ T1, key v ≤ key x) ∧ (∀ x ∈ S3_b, key v ≤ key x) ∧ (∀ x ∈ S3_a, key x ≤ key v) ∧
            (P3.length < l3 → s3 - (P3.map cost).sum + (S3_a.map cost).sum < s1 - (P1.map cost).sum + cost v)) ∧
          (R3 ≠ [] → ∃ v T3 S1_a S1_b, P3 = v :: T3 ∧ P1 = S1_a ++ S1_b ∧
            (∀ x ∈ T3, key v ≤ key x) ∧ (∀ x ∈ S1_b, key v ≤ key x) ∧ (∀ x ∈ S1_a, key x ≤ key v) ∧
            (P1.length < l1 → s1 - (P1.map cost).sum + (S1_a.map cost).sum ≤ s3 - (P3.map cost).sum + cost v)) := by
      intro h3 hwhy hr
      have huQ3 : ∀ x ∈ u :: Q3, ∀ y ∈ rest, key x ≥ key y := fun x hx y hy => by
        rcases List.mem_cons.mp hx with rfl | hx'; exact hhd y hy; exact hQ3_rest x hx' y hy
      rcases ih Q1 (u :: Q3) P1 P3 htl hQ1_rest huQ3 hl1 hs1 (by simp; omega) (by simp; omega) hr with
        ⟨R1', R3', hP1eq, hP3eq, hR1k, hR3k, htr1, htr3⟩
      have hP3s := (s5TwoBinRun_sound cost l1 s1 l3 s3 ch rest Q1 (u :: Q3)
        hl1 hs1 (by simp; omega) (by simp; omega)).1 P1 P3 hr
      refine ⟨R1', R3' ++ [u], hP1eq, by rw [hP3eq]; simp, hR1k,
        fun x hx y hy => by
          rcases List.mem_append.mp hx with hx3 | hxu
          · exact hR3k x hx3 y (List.mem_cons_of_mem u hy)
          · simp at hxu; rw [hxu]; exact hQ3k y hy u (by simp),
        htr1, fun _ => ?_⟩
      by_cases hR3nil : R3' = []
      · subst hR3nil; simp only [List.nil_append] at hP3eq
        refine ⟨u, Q3, R1', Q1, hP3eq, hP1eq, fun x hx => hQ3k x hx u (by simp),
          fun x hx => hQ1k x hx u (by simp), fun x hx => ?_, fun hP1lt => ?_⟩
        · have hcancel : (R1' : Multiset α) = (rest : Multiset α) := by
            have h2 := hP3s.1; rw [hP1eq, hP3eq] at h2
            simp only [Multiset.coe_add] at h2
            have h3' : ((u :: Q3 : List α) : Multiset α) + ((R1' : Multiset α) + (Q1 : Multiset α)) =
                ((u :: Q3 : List α) : Multiset α) + ((rest : Multiset α) + (Q1 : Multiset α)) := by
              calc ((u :: Q3 : List α) : Multiset α) + ((R1' : Multiset α) + (Q1 : Multiset α))
                  = ((R1' : Multiset α) + (Q1 : Multiset α)) + ((u :: Q3 : List α) : Multiset α) := by ac_rfl
                _ = (rest : Multiset α) + (Q1 : Multiset α) + ((u :: Q3 : List α) : Multiset α) := h2
                _ = ((u :: Q3 : List α) : Multiset α) + ((rest : Multiset α) + (Q1 : Multiset α)) := by ac_rfl
            exact add_right_cancel (add_left_cancel h3')
          exact hhd x (Multiset.mem_coe.mp (hcancel ▸ Multiset.mem_coe.mpr hx))
        · have hQ1l : Q1.length < l1 := by rw [hP1eq, List.length_append] at hP1lt; omega
          have hP1sum : (P1.map cost).sum = (R1'.map cost).sum + (Q1.map cost).sum := by
            rw [hP1eq, List.map_append, List.sum_append]
          have hP3sum : (P3.map cost).sum = cost u + (Q3.map cost).sum := by
            rw [hP3eq, List.map_cons, List.sum_cons]
          have hP1_le := hP3s.2.2.1
          rcases hwhy with hno1 | hroom
          · have hgt : s1 < (Q1.map cost).sum + cost u := by clear * - hno1 hQ1l; omega
            clear * - hgt hP1sum hP3sum hP1_le hs1 h3; omega
          · clear * - hroom hP1sum hP3sum hP1_le hs1 h3; omega
      · exact htr3 hR3nil
    simp only [s5TwoBinRun] at hrun
    by_cases h1 : Q1.length + 1 ≤ l1 ∧ (Q1.map cost).sum + cost u ≤ s1
    · by_cases h3 : Q3.length + 1 ≤ l3 ∧ (Q3.map cost).sum + cost u ≤ s3
      · simp only [h1, h3, and_self, ↓reduceIte] at hrun
        by_cases hch : ch Q1 Q3 u = true
        · simp only [hch, ↓reduceIte] at hrun
          exact hstep1 h1 (Or.inr (by dsimp only [ch] at hch; simpa using hch)) hrun
        · simp only [hch, Bool.false_eq_true, ↓reduceIte] at hrun
          exact hstep3 h3 (Or.inr (by dsimp only [ch] at hch; simp at hch; omega)) hrun
      · simp only [h1, h3, and_false, ↓reduceIte] at hrun
        exact hstep1 h1 (Or.inl h3) hrun
    · by_cases h3 : Q3.length + 1 ≤ l3 ∧ (Q3.map cost).sum + cost u ≤ s3
      · simp only [h1, h3, false_and, ↓reduceIte] at hrun
        exact hstep3 h3 (Or.inl h1) hrun
      · simp only [h1, h3, and_self, ↓reduceIte] at hrun; simp at hrun


private lemma s5_box_two_in_bin_trace {α : Type*} (cost : α → ℕ) (pred : α → Bool) {l1 s1 l3 s3 : ℕ} :
    let ch : List α → List α → α → Bool :=
      fun Q1 Q3 _ => decide (s3 - (Q3.map cost).sum < s1 - (Q1.map cost).sum)
    ∀ (L Q1 Q3 P1 P3 : List α),
      List.Pairwise (fun a b => cost a ≥ cost b) L →
      (∀ x ∈ Q1, ∀ y ∈ L, cost x ≥ cost y) →
      (∀ x ∈ Q3, ∀ y ∈ L, cost x ≥ cost y) →
      Q1.length ≤ l1 → (Q1.map cost).sum ≤ s1 →
      Q3.length ≤ l3 → (Q3.map cost).sum ≤ s3 →
      s5TwoBinRun cost l1 s1 l3 s3 ch L Q1 Q3 = some (P1, P3) →
      (((Q1.filter pred).length = 0 → 2 ≤ (P1.filter pred).length →
          ∃ v1 v2, v1 ∈ P1 ∧ v2 ∈ P1 ∧ pred v1 = true ∧ pred v2 = true ∧ cost v2 ≤ cost v1 ∧
            ((∃ x ∈ P3, cost v2 ≤ cost x) ∨ (Q3 = [] ∧ (l3 = 0 ∨ s3 < cost v2 ∨ s3 + cost v1 < s1)))) ∧
       ((Q3.filter pred).length = 0 → 2 ≤ (P3.filter pred).length →
          ∃ v1 v2, v1 ∈ P3 ∧ v2 ∈ P3 ∧ pred v1 = true ∧ pred v2 = true ∧ cost v2 ≤ cost v1 ∧
            ((∃ x ∈ P1, cost v2 ≤ cost x) ∨ (Q1 = [] ∧ (l1 = 0 ∨ s1 < cost v2 ∨ s1 + cost v1 ≤ s3)))) ∧
       (1 ≤ (Q1.filter pred).length → (Q1.filter pred).length < (P1.filter pred).length →
          ∃ v1 v2, v1 ∈ Q1 ∧ v2 ∈ P1 ∧ pred v1 = true ∧ pred v2 = true ∧ cost v2 ≤ cost v1 ∧
            ((∃ x ∈ P3, cost v2 ≤ cost x) ∨ (Q3 = [] ∧ (l3 = 0 ∨ s3 < cost v2 ∨ s3 + cost v1 < s1)))) ∧
       (1 ≤ (Q3.filter pred).length → (Q3.filter pred).length < (P3.filter pred).length →
          ∃ v1 v2, v1 ∈ Q3 ∧ v2 ∈ P3 ∧ pred v1 = true ∧ pred v2 = true ∧ cost v2 ≤ cost v1 ∧
            ((∃ x ∈ P1, cost v2 ≤ cost x) ∨ (Q1 = [] ∧ (l1 = 0 ∨ s1 < cost v2 ∨ s1 + cost v1 ≤ s3))))) := by
  intro ch L
  induction L with
  | nil =>
    intro Q1 Q3 P1 P3 _ _ _ _ _ _ _ hrun
    simp [s5TwoBinRun] at hrun; rcases hrun with ⟨rfl, rfl⟩
    exact ⟨fun h0 h2 => by omega, fun h0 h2 => by omega, fun _ h => by omega, fun _ h => by omega⟩
  | cons u rest ih =>
    intro Q1 Q3 P1 P3 hpw hQ1c hQ3c hl1 hs1 hl3 hs3 hrun
    have hhd := (List.pairwise_cons.mp hpw).1
    have htl := (List.pairwise_cons.mp hpw).2
    have hQ1r : ∀ x ∈ Q1, ∀ y ∈ rest, cost x ≥ cost y := fun x hx y hy => hQ1c x hx y (by simp [hy])
    have hQ3r : ∀ x ∈ Q3, ∀ y ∈ rest, cost x ≥ cost y := fun x hx y hy => hQ3c x hx y (by simp [hy])
    have hsub_of_run : ∀ (A B A' B' : List α),
        A.length ≤ l1 → (A.map cost).sum ≤ s1 → B.length ≤ l3 → (B.map cost).sum ≤ s3 →
        s5TwoBinRun cost l1 s1 l3 s3 ch rest A B = some (A', B') →
        (∀ x ∈ A, x ∈ A') ∧ (∀ x ∈ B, x ∈ B') := by
      intro A B A' B' _ _ _ _ hr
      have hinc : ∀ (K X Y X' Y' : List α), s5TwoBinRun cost l1 s1 l3 s3 ch K X Y = some (X', Y') →
          (∀ x ∈ X, x ∈ X') ∧ (∀ x ∈ Y, x ∈ Y') := by
        intro K; induction K with
        | nil => intro X Y X' Y' h; simp [s5TwoBinRun] at h; rcases h with ⟨rfl, rfl⟩; exact ⟨fun _ h => h, fun _ h => h⟩
        | cons a tl ihk =>
          intro X Y X' Y' h; simp only [s5TwoBinRun] at h
          split_ifs at h
          · rcases ihk (a :: X) Y X' Y' h with ⟨hX, hY⟩; exact ⟨fun z hz => hX z (List.mem_cons_of_mem a hz), hY⟩
          · rcases ihk X (a :: Y) X' Y' h with ⟨hX, hY⟩; exact ⟨hX, fun z hz => hY z (List.mem_cons_of_mem a hz)⟩
          · rcases ihk (a :: X) Y X' Y' h with ⟨hX, hY⟩; exact ⟨fun z hz => hX z (List.mem_cons_of_mem a hz), hY⟩
          · rcases ihk X (a :: Y) X' Y' h with ⟨hX, hY⟩; exact ⟨hX, fun z hz => hY z (List.mem_cons_of_mem a hz)⟩
      exact hinc rest A B A' B' hr
    have hstep1 : ∀ (h1 : Q1.length + 1 ≤ l1 ∧ (Q1.map cost).sum + cost u ≤ s1)
        (hwhy : ¬ (Q3.length + 1 ≤ l3 ∧ (Q3.map cost).sum + cost u ≤ s3) ∨
          s3 - (Q3.map cost).sum < s1 - (Q1.map cost).sum),
        s5TwoBinRun cost l1 s1 l3 s3 ch rest (u :: Q1) Q3 = some (P1, P3) →
        (((Q1.filter pred).length = 0 → 2 ≤ (P1.filter pred).length →
            ∃ v1 v2, v1 ∈ P1 ∧ v2 ∈ P1 ∧ pred v1 = true ∧ pred v2 = true ∧ cost v2 ≤ cost v1 ∧
              ((∃ x ∈ P3, cost v2 ≤ cost x) ∨ (Q3 = [] ∧ (l3 = 0 ∨ s3 < cost v2 ∨ s3 + cost v1 < s1)))) ∧
         ((Q3.filter pred).length = 0 → 2 ≤ (P3.filter pred).length →
            ∃ v1 v2, v1 ∈ P3 ∧ v2 ∈ P3 ∧ pred v1 = true ∧ pred v2 = true ∧ cost v2 ≤ cost v1 ∧
              ((∃ x ∈ P1, cost v2 ≤ cost x) ∨ (Q1 = [] ∧ (l1 = 0 ∨ s1 < cost v2 ∨ s1 + cost v1 ≤ s3)))) ∧
         (1 ≤ (Q1.filter pred).length → (Q1.filter pred).length < (P1.filter pred).length →
            ∃ v1 v2, v1 ∈ Q1 ∧ v2 ∈ P1 ∧ pred v1 = true ∧ pred v2 = true ∧ cost v2 ≤ cost v1 ∧
              ((∃ x ∈ P3, cost v2 ≤ cost x) ∨ (Q3 = [] ∧ (l3 = 0 ∨ s3 < cost v2 ∨ s3 + cost v1 < s1)))) ∧
         (1 ≤ (Q3.filter pred).length → (Q3.filter pred).length < (P3.filter pred).length →
            ∃ v1 v2, v1 ∈ Q3 ∧ v2 ∈ P3 ∧ pred v1 = true ∧ pred v2 = true ∧ cost v2 ≤ cost v1 ∧
              ((∃ x ∈ P1, cost v2 ≤ cost x) ∨ (Q1 = [] ∧ (l1 = 0 ∨ s1 < cost v2 ∨ s1 + cost v1 ≤ s3))))) := by
      intro h1 hwhy hr
      have huQ1 : ∀ x ∈ u :: Q1, ∀ y ∈ rest, cost x ≥ cost y := fun x hx y hy => by
        rcases List.mem_cons.mp hx with rfl | hx'; exact hhd y hy; exact hQ1r x hx' y hy
      rcases ih (u :: Q1) Q3 P1 P3 htl huQ1 hQ3r (by simp; omega) (by simp; omega) hl3 hs3 hr with
        ⟨ih1, ih2, ih3, ih4⟩
      rcases hsub_of_run (u :: Q1) Q3 P1 P3 (by simp; omega) (by simp; omega) hl3 hs3 hr with ⟨hsub1, hsub3⟩
      have hlift_p1 : ∀ {v1 v2}, (∃ x ∈ P1, cost v2 ≤ cost x) ∨
          (u :: Q1 = [] ∧ (l1 = 0 ∨ s1 < cost v2 ∨ s1 + cost v1 ≤ s3)) →
          (∃ x ∈ P1, cost v2 ≤ cost x) ∨ (Q1 = [] ∧ (l1 = 0 ∨ s1 < cost v2 ∨ s1 + cost v1 ≤ s3)) := by
        intro _ _ h; rcases h with h1' | ⟨hc, _⟩; exact Or.inl h1'; simp at hc
      have hfire1 : pred u = true → 1 ≤ (Q1.filter pred).length →
          ∃ v1 v2, v1 ∈ Q1 ∧ v2 ∈ P1 ∧ pred v1 = true ∧ pred v2 = true ∧ cost v2 ≤ cost v1 ∧
            ((∃ x ∈ P3, cost v2 ≤ cost x) ∨ (Q3 = [] ∧ (l3 = 0 ∨ s3 < cost v2 ∨ s3 + cost v1 < s1))) := by
        intro hpu hq1
        have hne : Q1.filter pred ≠ [] := by intro h; rw [h] at hq1; simp at hq1
        rcases List.exists_mem_of_ne_nil _ hne with ⟨v1, hv1f⟩
        rcases List.mem_filter.mp hv1f with ⟨hv1, hpv1⟩
        refine ⟨v1, u, hv1, hsub1 u (by simp), hpv1, hpu, hQ1c v1 hv1 u (by simp), ?_⟩
        cases hQ3 : Q3 with
        | cons x _ =>
          left; exact ⟨x, hsub3 x (by simp [hQ3]), hQ3c x (by simp [hQ3]) u (by simp)⟩
        | nil =>
          right; refine ⟨rfl, ?_⟩
          have hv1_le : cost v1 ≤ (Q1.map cost).sum :=
            List.le_sum_of_mem (List.mem_map_of_mem hv1)
          rw [hQ3] at hwhy; simp at hwhy
          rcases hwhy with hno3 | hroom
          · by_cases hl3z : l3 = 0; exact Or.inl hl3z
            exact Or.inr (Or.inl (by have := hno3 (by omega); omega))
          · exact Or.inr (Or.inr (by clear * - hroom hv1_le hs1; omega))
      refine ⟨fun h0 h2 => ?_, fun h0 h2 => ?_, fun hq1 hlt => ?_, fun hq3 hlt => ?_⟩
      · by_cases hpu : pred u = true
        · have hlen_u : ((u :: Q1).filter pred).length = 1 := by simp [hpu, h0]
          rcases ih3 (by omega) (by omega) with ⟨v1, v2, hv1, hv2, hp1, hp2, hle, hor⟩
          exact ⟨v1, v2, hsub1 v1 hv1, hv2, hp1, hp2, hle, hor⟩
        · have hlen_u : ((u :: Q1).filter pred).length = 0 := by simp [hpu, h0]
          exact ih1 hlen_u h2
      · rcases ih2 h0 h2 with ⟨v1, v2, hv1, hv2, hp1, hp2, hle, hor⟩
        exact ⟨v1, v2, hv1, hv2, hp1, hp2, hle, hlift_p1 hor⟩
      · by_cases hpu : pred u = true
        · exact hfire1 hpu hq1
        · have hlen_u : ((u :: Q1).filter pred).length = (Q1.filter pred).length := by simp [hpu]
          rcases ih3 (by omega) (by omega) with ⟨v1, v2, hv1, hv2, hp1, hp2, hle, hor⟩
          rcases List.mem_cons.mp hv1 with rfl | hv1'
          · exact absurd hp1 hpu
          · exact ⟨v1, v2, hv1', hv2, hp1, hp2, hle, hor⟩
      · rcases ih4 hq3 hlt with ⟨v1, v2, hv1, hv2, hp1, hp2, hle, hor⟩
        exact ⟨v1, v2, hv1, hv2, hp1, hp2, hle, hlift_p1 hor⟩
    have hstep3 : ∀ (h3 : Q3.length + 1 ≤ l3 ∧ (Q3.map cost).sum + cost u ≤ s3)
        (hwhy : ¬ (Q1.length + 1 ≤ l1 ∧ (Q1.map cost).sum + cost u ≤ s1) ∨
          s1 - (Q1.map cost).sum ≤ s3 - (Q3.map cost).sum),
        s5TwoBinRun cost l1 s1 l3 s3 ch rest Q1 (u :: Q3) = some (P1, P3) →
        (((Q1.filter pred).length = 0 → 2 ≤ (P1.filter pred).length →
            ∃ v1 v2, v1 ∈ P1 ∧ v2 ∈ P1 ∧ pred v1 = true ∧ pred v2 = true ∧ cost v2 ≤ cost v1 ∧
              ((∃ x ∈ P3, cost v2 ≤ cost x) ∨ (Q3 = [] ∧ (l3 = 0 ∨ s3 < cost v2 ∨ s3 + cost v1 < s1)))) ∧
         ((Q3.filter pred).length = 0 → 2 ≤ (P3.filter pred).length →
            ∃ v1 v2, v1 ∈ P3 ∧ v2 ∈ P3 ∧ pred v1 = true ∧ pred v2 = true ∧ cost v2 ≤ cost v1 ∧
              ((∃ x ∈ P1, cost v2 ≤ cost x) ∨ (Q1 = [] ∧ (l1 = 0 ∨ s1 < cost v2 ∨ s1 + cost v1 ≤ s3)))) ∧
         (1 ≤ (Q1.filter pred).length → (Q1.filter pred).length < (P1.filter pred).length →
            ∃ v1 v2, v1 ∈ Q1 ∧ v2 ∈ P1 ∧ pred v1 = true ∧ pred v2 = true ∧ cost v2 ≤ cost v1 ∧
              ((∃ x ∈ P3, cost v2 ≤ cost x) ∨ (Q3 = [] ∧ (l3 = 0 ∨ s3 < cost v2 ∨ s3 + cost v1 < s1)))) ∧
         (1 ≤ (Q3.filter pred).length → (Q3.filter pred).length < (P3.filter pred).length →
            ∃ v1 v2, v1 ∈ Q3 ∧ v2 ∈ P3 ∧ pred v1 = true ∧ pred v2 = true ∧ cost v2 ≤ cost v1 ∧
              ((∃ x ∈ P1, cost v2 ≤ cost x) ∨ (Q1 = [] ∧ (l1 = 0 ∨ s1 < cost v2 ∨ s1 + cost v1 ≤ s3))))) := by
      intro h3 hwhy hr
      have huQ3 : ∀ x ∈ u :: Q3, ∀ y ∈ rest, cost x ≥ cost y := fun x hx y hy => by
        rcases List.mem_cons.mp hx with rfl | hx'; exact hhd y hy; exact hQ3r x hx' y hy
      rcases ih Q1 (u :: Q3) P1 P3 htl hQ1r huQ3 hl1 hs1 (by simp; omega) (by simp; omega) hr with
        ⟨ih1, ih2, ih3, ih4⟩
      rcases hsub_of_run Q1 (u :: Q3) P1 P3 hl1 hs1 (by simp; omega) (by simp; omega) hr with ⟨hsub1, hsub3⟩
      have hlift_p3 : ∀ {v1 v2}, (∃ x ∈ P3, cost v2 ≤ cost x) ∨
          (u :: Q3 = [] ∧ (l3 = 0 ∨ s3 < cost v2 ∨ s3 + cost v1 < s1)) →
          (∃ x ∈ P3, cost v2 ≤ cost x) ∨ (Q3 = [] ∧ (l3 = 0 ∨ s3 < cost v2 ∨ s3 + cost v1 < s1)) := by
        intro _ _ h; rcases h with h1' | ⟨hc, _⟩; exact Or.inl h1'; simp at hc
      have hfire3 : pred u = true → 1 ≤ (Q3.filter pred).length →
          ∃ v1 v2, v1 ∈ Q3 ∧ v2 ∈ P3 ∧ pred v1 = true ∧ pred v2 = true ∧ cost v2 ≤ cost v1 ∧
            ((∃ x ∈ P1, cost v2 ≤ cost x) ∨ (Q1 = [] ∧ (l1 = 0 ∨ s1 < cost v2 ∨ s1 + cost v1 ≤ s3))) := by
        intro hpu hq3
        have hne : Q3.filter pred ≠ [] := by intro h; rw [h] at hq3; simp at hq3
        rcases List.exists_mem_of_ne_nil _ hne with ⟨v1, hv1f⟩
        rcases List.mem_filter.mp hv1f with ⟨hv1, hpv1⟩
        refine ⟨v1, u, hv1, hsub3 u (by simp), hpv1, hpu, hQ3c v1 hv1 u (by simp), ?_⟩
        cases hQ1 : Q1 with
        | cons x _ =>
          left; exact ⟨x, hsub1 x (by simp [hQ1]), hQ1c x (by simp [hQ1]) u (by simp)⟩
        | nil =>
          right; refine ⟨rfl, ?_⟩
          have hv1_le : cost v1 ≤ (Q3.map cost).sum :=
            List.le_sum_of_mem (List.mem_map_of_mem hv1)
          rw [hQ1] at hwhy; simp at hwhy
          rcases hwhy with hno1 | hroom
          · by_cases hl1z : l1 = 0; exact Or.inl hl1z
            exact Or.inr (Or.inl (by have := hno1 (by omega); omega))
          · exact Or.inr (Or.inr (by clear * - hroom hv1_le hs3; omega))
      refine ⟨fun h0 h2 => ?_, fun h0 h2 => ?_, fun hq1 hlt => ?_, fun hq3 hlt => ?_⟩
      · rcases ih1 h0 h2 with ⟨v1, v2, hv1, hv2, hp1, hp2, hle, hor⟩
        exact ⟨v1, v2, hv1, hv2, hp1, hp2, hle, hlift_p3 hor⟩
      · by_cases hpu : pred u = true
        · have hlen_u : ((u :: Q3).filter pred).length = 1 := by simp [hpu, h0]
          rcases ih4 (by omega) (by omega) with ⟨v1, v2, hv1, hv2, hp1, hp2, hle, hor⟩
          exact ⟨v1, v2, hsub3 v1 hv1, hv2, hp1, hp2, hle, hor⟩
        · have hlen_u : ((u :: Q3).filter pred).length = 0 := by simp [hpu, h0]
          exact ih2 hlen_u h2
      · rcases ih3 hq1 hlt with ⟨v1, v2, hv1, hv2, hp1, hp2, hle, hor⟩
        exact ⟨v1, v2, hv1, hv2, hp1, hp2, hle, hlift_p3 hor⟩
      · by_cases hpu : pred u = true
        · exact hfire3 hpu hq3
        · have hlen_u : ((u :: Q3).filter pred).length = (Q3.filter pred).length := by simp [hpu]
          rcases ih4 (by omega) (by omega) with ⟨v1, v2, hv1, hv2, hp1, hp2, hle, hor⟩
          rcases List.mem_cons.mp hv1 with rfl | hv1'
          · exact absurd hp1 hpu
          · exact ⟨v1, v2, hv1', hv2, hp1, hp2, hle, hor⟩
    simp only [s5TwoBinRun] at hrun
    by_cases h1 : Q1.length + 1 ≤ l1 ∧ (Q1.map cost).sum + cost u ≤ s1
    · by_cases h3 : Q3.length + 1 ≤ l3 ∧ (Q3.map cost).sum + cost u ≤ s3
      · simp only [h1, h3, and_self, ↓reduceIte] at hrun
        by_cases hch : ch Q1 Q3 u = true
        · simp only [hch, ↓reduceIte] at hrun
          exact hstep1 h1 (Or.inr (by dsimp only [ch] at hch; simpa using hch)) hrun
        · simp only [hch, Bool.false_eq_true, ↓reduceIte] at hrun
          exact hstep3 h3 (Or.inr (by dsimp only [ch] at hch; simp at hch; omega)) hrun
      · simp only [h1, h3, and_false, ↓reduceIte] at hrun
        exact hstep1 h1 (Or.inl h3) hrun
    · by_cases h3 : Q3.length + 1 ≤ l3 ∧ (Q3.map cost).sum + cost u ≤ s3
      · simp only [h1, h3, false_and, ↓reduceIte] at hrun
        exact hstep3 h3 (Or.inl h1) hrun
      · simp only [h1, h3, and_self, ↓reduceIte] at hrun; simp at hrun


private lemma s5_box_2bin_lock_pack (ops0 ops_em ops_fu : List S5Op)
    {Dm hi0 hi_em hi_fu Cap0 Cap_em Cap_fu : ℕ}
    (f_em f_fu : Fin 3) (hf_em0 : f_em ≠ 0) (hf_fu0 : f_fu ≠ 0) (hf_ne : f_em ≠ f_fu)
    (hDm2 : 2 ≤ Dm)
    (hbd0 : ∀ op ∈ ops0, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (hbd_fu : ∀ op ∈ ops_fu, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (hCap0 : 2 * (Dm - 1) ≤ Cap0) (hCap_em : Cap_em ≤ Dm - 2) (hCap_fu : Cap0 ≤ Cap_fu)
    (hsum : hi0 + hi_em + hi_fu = (ops0.map s5OpDF).sum + (ops_em.map s5OpDF).sum +
      (ops_fu.map s5OpDF).sum + Cap0)
    (hG_lo : hi_em - Cap_em ≤ ((s5Greedy1D s5OpDF hi_em ops_em 0).1.map s5OpDF).sum)
    (hR_le : ((s5Greedy1D s5OpDF hi_em ops_em 0).2.map s5OpDF).sum ≤ hi0) :
    ∃ pl0 pl_em pl_fu : List (S5Op × Fin 3),
      (pl0.map Prod.fst : Multiset S5Op) = (ops0 : Multiset S5Op) ∧
      (pl_em.map Prod.fst : Multiset S5Op) = (ops_em : Multiset S5Op) ∧
      (pl_fu.map Prod.fst : Multiset S5Op) = (ops_fu : Multiset S5Op) ∧
      (∀ p ∈ pl_em, p.2 = 0 ∨ p.2 = f_em) ∧
      (∀ p ∈ pl_fu, p.2 = 0 ∨ p.2 = f_fu) ∧
      (∀ p ∈ pl0, p.2 = 0 ∨ p.2 = f_fu) ∧
      let F0 := (pl0.map (fun p : S5Op × Fin 3 => if p.2 = 0 then s5OpDF p.1 else 0)).sum +
        (pl_em.map (fun p : S5Op × Fin 3 => if p.2 = 0 then s5OpDF p.1 else 0)).sum +
        (pl_fu.map (fun p : S5Op × Fin 3 => if p.2 = 0 then s5OpDF p.1 else 0)).sum
      let Fem := (pl0.map (fun p : S5Op × Fin 3 => if p.2 = f_em then s5OpDF p.1 else 0)).sum +
        (pl_em.map (fun p : S5Op × Fin 3 => if p.2 = f_em then s5OpDF p.1 else 0)).sum
      let Ffu := (pl0.map (fun p : S5Op × Fin 3 => if p.2 = f_fu then s5OpDF p.1 else 0)).sum +
        (pl_fu.map (fun p : S5Op × Fin 3 => if p.2 = f_fu then s5OpDF p.1 else 0)).sum
      hi0 - Cap0 ≤ F0 ∧ F0 ≤ hi0 ∧
      hi_em - Cap_em ≤ Fem ∧ Fem ≤ hi_em ∧
      hi_fu - Cap_fu ≤ Ffu ∧ Ffu ≤ hi_fu := by
  have hgr_em := s5Greedy1D_props s5OpDF hi_em ops_em 0 (Nat.zero_le _)
  have hpl_em_p := s5Greedy1DPlace_props s5OpDF hi_em f_em 0 hf_em0 ops_em 0
  let pl_em := s5Greedy1DPlace s5OpDF hi_em f_em 0 ops_em 0
  let Gsum := ((s5Greedy1D s5OpDF hi_em ops_em 0).1.map s5OpDF).sum
  let Rsum := ((s5Greedy1D s5OpDF hi_em ops_em 0).2.map s5OpDF).sum
  have hGR_sum : Gsum + Rsum = (ops_em.map s5OpDF).sum := by
    have h1 := congrArg (fun m : Multiset S5Op => (m.map s5OpDF).sum) hgr_em.1
    simpa [Multiset.map_add, Multiset.sum_add, Gsum, Rsum] using h1
  have hG_le : Gsum ≤ hi_em := by simpa [Gsum] using hgr_em.2.1
  let T := (ops0.map s5OpDF).sum + (ops_fu.map s5OpDF).sum
  let target := min (hi0 - Rsum) (T - (hi_fu - Cap_fu))
  let L_all := ops0 ++ ops_fu
  have hL_sum : (L_all.map s5OpDF).sum = T := by simp [L_all, T]
  have hL_bd : ∀ op ∈ L_all, s5OpDF op ≤ Dm := fun op hop => by
    rcases List.mem_append.mp hop with h | h; exact (hbd0 op h).2; exact (hbd_fu op h).2
  have hgr2 := s5Greedy1D_props s5OpDF target L_all 0 (Nat.zero_le _)
  let pl_all := s5Greedy1DPlace s5OpDF target 0 f_fu (ops0 ++ ops_fu) 0
  have hpl_all_p := s5Greedy1DPlace_props s5OpDF target 0 f_fu hf_fu0.symm (ops0 ++ ops_fu) 0
  let pl0 := pl_all.take ops0.length
  let pl_fu := pl_all.drop ops0.length
  have hpl_split : pl0 ++ pl_fu = pl_all := List.take_append_drop ops0.length pl_all
  have hfst_all : pl_all.map Prod.fst = ops0 ++ ops_fu := hpl_all_p.1
  have hlen_pl_all : pl_all.length = ops0.length + ops_fu.length := by
    have := congrArg List.length hfst_all; simp at this; exact this
  have hpl0_fst : pl0.map Prod.fst = ops0 := by
    dsimp only [pl0]; rw [List.map_take, hfst_all, List.take_left]
  have hpl_fu_fst : pl_fu.map Prod.fst = ops_fu := by
    dsimp only [pl_fu]; rw [List.map_drop, hfst_all, List.drop_left]
  let A_sum := ((s5Greedy1D s5OpDF target L_all 0).1.map s5OpDF).sum
  let B_sum := ((s5Greedy1D s5OpDF target L_all 0).2.map s5OpDF).sum
  have hAB_sum : A_sum + B_sum = T := by
    have h1 := congrArg (fun m : Multiset S5Op => (m.map s5OpDF).sum) hgr2.1
    simpa [Multiset.map_add, Multiset.sum_add, A_sum, B_sum, hL_sum] using h1
  have hA_le : A_sum ≤ target := by simpa [A_sum] using hgr2.2.1
  have hA_lb : (target - (Dm - 1) ≤ A_sum ∧ target < T) ∨ B_sum = 0 := by
    cases hB : (s5Greedy1D s5OpDF target L_all 0).2 with
    | nil => right; simp [B_sum, hB]
    | cons x _ =>
      left
      have hx_mem : x ∈ L_all := by
        have h1 := hgr2.1; rw [hB] at h1
        exact Multiset.mem_coe.mp (h1 ▸ Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr (by simp))))
      have hx_gt := hgr2.2.2 x (by simp [hB])
      have hx_le := hL_bd x hx_mem
      have hx_le_B : s5OpDF x ≤ B_sum := by
        dsimp only [B_sum]; rw [hB]; simp only [List.map_cons, List.sum_cons]; omega
      clear * - hx_gt hx_le hx_le_B hAB_sum hDm2; dsimp only [A_sum] at *; omega
  have h0_split : (pl0.map (fun p : S5Op × Fin 3 => if p.2 = 0 then s5OpDF p.1 else 0)).sum +
      (pl_fu.map (fun p : S5Op × Fin 3 => if p.2 = 0 then s5OpDF p.1 else 0)).sum = A_sum := by
    rw [← List.sum_append, ← List.map_append, hpl_split]; exact hpl_all_p.2.2.1
  have hfu_split : (pl0.map (fun p : S5Op × Fin 3 => if p.2 = f_fu then s5OpDF p.1 else 0)).sum +
      (pl_fu.map (fun p : S5Op × Fin 3 => if p.2 = f_fu then s5OpDF p.1 else 0)).sum = B_sum := by
    rw [← List.sum_append, ← List.map_append, hpl_split]; exact hpl_all_p.2.2.2.1
  have hpl0_em0 : (pl0.map (fun p : S5Op × Fin 3 => if p.2 = f_em then s5OpDF p.1 else 0)).sum = 0 := by
    have hall0 := hpl_all_p.2.2.2.2 f_em hf_em0 hf_ne
    change (pl_all.map (fun p : S5Op × Fin 3 => if p.2 = f_em then s5OpDF p.1 else 0)).sum = 0 at hall0
    rw [← hpl_split, List.map_append, List.sum_append] at hall0; omega
  have hslack : T + Dm ≤ (hi0 - Rsum) + hi_fu := by
    clear * - hsum hGR_sum hG_lo hG_le hR_le hCap0 hCap_em hDm2
    dsimp only [T] at *; omega
  refine ⟨pl0, pl_em, pl_fu, by rw [hpl0_fst], by rw [hpl_em_p.1], by rw [hpl_fu_fst],
    fun p hp => (hpl_em_p.2.1 p hp).symm,
    fun p hp => hpl_all_p.2.1 p (by change p ∈ pl_all; rw [← hpl_split]; exact List.mem_append_right _ hp),
    fun p hp => hpl_all_p.2.1 p (by change p ∈ pl_all; rw [← hpl_split]; exact List.mem_append_left _ hp),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [add_right_comm, h0_split, hpl_em_p.2.2.2.1]
    change hi0 - Cap0 ≤ A_sum + Rsum
    rcases hA_lb with ⟨hlb, ht_lt⟩ | hBz
    · dsimp only [target, T, Gsum, Rsum] at hlb ht_lt hslack hR_le hG_lo hG_le hGR_sum ⊢
      clear * - hlb ht_lt hslack hR_le hCap0 hCap_em hCap_fu hG_lo hG_le hGR_sum hsum hDm2; omega
    · dsimp only [T, Gsum, Rsum] at hAB_sum hslack hR_le hG_lo hG_le hGR_sum ⊢
      clear * - hBz hAB_sum hslack hR_le hCap0 hCap_em hCap_fu hG_lo hG_le hGR_sum hsum hDm2; omega
  · rw [add_right_comm, h0_split, hpl_em_p.2.2.2.1]
    change A_sum + Rsum ≤ hi0
    clear * - hA_le hR_le; dsimp only [target] at hA_le; omega
  · rw [hpl0_em0, zero_add, hpl_em_p.2.2.1]; exact hG_lo
  · rw [hpl0_em0, zero_add, hpl_em_p.2.2.1]; exact hG_le
  · rw [hfu_split]
    dsimp only [target, T, Gsum, Rsum] at hA_le hAB_sum hGR_sum hG_le hR_le ⊢
    clear * - hA_le hAB_sum hsum hGR_sum hG_le hR_le hCap_fu; omega
  · rw [hfu_split]
    rcases hA_lb with ⟨hlb, ht_lt⟩ | hBz
    · dsimp only [target] at hlb ht_lt
      clear * - hlb ht_lt hAB_sum hslack hR_le hCap0 hCap_em hCap_fu hDm2; omega
    · clear * - hBz; omega


private lemma s5_box_ov_kR1 {Dm hi0 hi_s O0_eff W0 n0 r_s w_s p1b : ℕ}
    (ops_s : List S5Op)
    (hDm3 : 3 ≤ Dm) (_hhi0_pos : 1 ≤ hi0) (_hp1b : p1b ≤ 1)
    (hbd_s : ∀ op ∈ ops_s, 2 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (hpw_s : List.Pairwise (fun a b => s5OpDF a ≥ s5OpDF b) ops_s)
    (hr_s_eq : r_s + (ops_s.map s5OpDF).sum + w_s = hi0 + hi_s)
    (cv : ℕ) (hG1 : hi0 + O0_eff + (Dm - 2) + W0 + n0 + p1b ≤ 2 * r_s + cv)
    (hcv_ub : cv ≤ 1 + O0_eff + Dm + w_s ∨
      (cv ≤ 3 + O0_eff + Dm + w_s ∧ ∃ op ∈ ops_s, s5OpDF op = 2)) :
    let gr := s5Greedy1D s5OpDF hi_s ops_s 0
    (gr.2.map s5OpDF).sum ≤ hi0 ∨
    (∃ m : S5Op, gr.2 = [m] ∧ hi0 < s5OpDF m ∧ s5OpDF m ≤ Dm ∧
      hi_s - (gr.1.map s5OpDF).sum < s5OpDF m) ∨
    (hi_s - (gr.1.map s5OpDF).sum = 1 ∧ r_s = 0 ∧ w_s = 0 ∧ 3 ≤ hi0 ∧ hi0 + W0 + n0 ≤ 5 ∧
      (gr.2.map s5OpDF).sum = hi0 + 1 ∧ cv ≤ 3 + O0_eff + Dm) ∨
    (W0 = 0 ∧ n0 = 0 ∧ w_s = 0 ∧ p1b = 0 ∧ 1 ≤ hi_s - (gr.1.map s5OpDF).sum ∧
      hi_s - (gr.1.map s5OpDF).sum ≤ Dm - 1 ∧ r_s = (hi_s - (gr.1.map s5OpDF).sum) - 1 ∧
      (gr.2.map s5OpDF).sum = 2 * ((hi_s - (gr.1.map s5OpDF).sum) + 1) ∧
      hi0 = 2 * (hi_s - (gr.1.map s5OpDF).sum) + 1 ∧ cv = 1 + O0_eff + Dm ∧
      gr.2 ≠ [] ∧ ∀ op ∈ gr.2, s5OpDF op = (hi_s - (gr.1.map s5OpDF).sum) + 1) := by
  intro gr
  by_cases hle : (gr.2.map s5OpDF).sum ≤ hi0
  · exact Or.inl hle
  · right
    have hgr := s5Greedy1D_props s5OpDF hi_s ops_s 0 (Nat.zero_le _)
    have hGR_sum : (gr.1.map s5OpDF).sum + (gr.2.map s5OpDF).sum = (ops_s.map s5OpDF).sum := by
      have h1 := congrArg (fun m : Multiset S5Op => (m.map s5OpDF).sum) hgr.1
      simpa [Multiset.map_add, Multiset.sum_add, gr] using h1
    have hG_le : (gr.1.map s5OpDF).sum ≤ hi_s := by simpa [gr] using hgr.2.1
    let e := hi_s - (gr.1.map s5OpDF).sum
    have hR_eq : (gr.2.map s5OpDF).sum + r_s + w_s = hi0 + e := by
      clear * - hGR_sum hr_s_eq hG_le; dsimp only [e]; omega
    have hrw_lt : r_s + w_s < e := by clear * - hR_eq hle; omega
    have hR_ne : gr.2 ≠ [] := by
      intro hnil; rw [hnil] at hle; simp at hle
    have hR_mem : ∀ x ∈ gr.2, x ∈ ops_s := fun x hx =>
      Multiset.mem_coe.mp (hgr.1 ▸ Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hx)))
    have hR_gt_e : ∀ x ∈ gr.2, e + 1 ≤ s5OpDF x := fun x hx => by
      have := hgr.2.2 x hx; clear * - this hG_le; dsimp only [e, gr] at *; omega
    cases hR : gr.2 with
    | nil => exact (hR_ne hR).elim
    | cons m rest =>
      cases rest with
      | nil =>
        left
        have hm_in : m ∈ ops_s := hR_mem m (by simp [hR])
        have hm_gt := hR_gt_e m (by simp [hR])
        have hm_sum : (gr.2.map s5OpDF).sum = s5OpDF m := by simp [hR]
        exact ⟨m, rfl, by omega, (hbd_s m hm_in).2, by dsimp only [e] at hm_gt; omega⟩
      | cons m2 rest2 =>
        have hR_lb : 2 * (e + 1) ≤ (gr.2.map s5OpDF).sum := by
          have hm1 := hR_gt_e m (by simp [hR])
          have hm2 := hR_gt_e m2 (by simp [hR])
          rw [hR]; simp only [List.map_cons, List.sum_cons]; clear * - hm1 hm2; omega
        rcases hcv_ub with hcv0 | ⟨hcv2, op2, hop2_mem, hop2_df⟩
        · right; right
          have hhi0_ub : hi0 + W0 + n0 + p1b ≤ 2 * r_s + w_s + 3 := by
            clear * - hG1 hcv0 hDm3; omega
          have htight : W0 = 0 ∧ n0 = 0 ∧ w_s = 0 ∧ p1b = 0 ∧ 1 ≤ e ∧ r_s = e - 1 ∧
              (gr.2.map s5OpDF).sum = 2 * (e + 1) ∧ hi0 = 2 * e + 1 ∧ cv = 1 + O0_eff + Dm := by
            clear * - hR_eq hR_lb hhi0_ub hrw_lt hG1 hcv0 hDm3; omega
          rcases htight with ⟨hW00, hn00, hws0, hp10, he1, hrs, hRsum, hhi0e, hcve⟩
          have hm1_le : s5OpDF m ≤ Dm := (hbd_s m (hR_mem m (by simp [hR]))).2
          have hm1_ge : e + 1 ≤ s5OpDF m := hR_gt_e m (by simp [hR])
          have hm2_ge : e + 1 ≤ s5OpDF m2 := hR_gt_e m2 (by simp [hR])
          have hrest2_nil : rest2 = [] := by
            cases rest2 with
            | nil => rfl
            | cons m3 rest3 =>
              exfalso; have hm3_ge := hR_gt_e m3 (by simp [hR])
              rw [hR] at hRsum; simp only [List.map_cons, List.sum_cons] at hRsum
              clear * - hm1_ge hm2_ge hm3_ge hRsum; omega
          have hall_eq : ∀ op ∈ gr.2, s5OpDF op = e + 1 := by
            intro op hop; rw [hR, hrest2_nil] at hop hRsum
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hRsum
            rcases List.mem_cons.mp hop with rfl | hop2
            · clear * - hm1_ge hm2_ge hRsum; omega
            · simp at hop2; subst hop2; clear * - hm1_ge hm2_ge hRsum; omega
          exact ⟨hW00, hn00, hws0, hp10, he1, by omega, hrs, by rw [← hR]; exact hRsum,
            hhi0e, hcve, by rw [← hR]; exact hR_ne, by rw [← hR]; exact hall_eq⟩
        · have hhi0_ub : hi0 + W0 + n0 + p1b ≤ 2 * r_s + w_s + 5 := by
            clear * - hG1 hcv2 hDm3; omega
          have he_ge1 : 1 ≤ e := by clear * - hrw_lt; omega
          by_cases he1 : e = 1
          · right; left
            have hrw0 : r_s = 0 ∧ w_s = 0 := by clear * - hrw_lt he1; omega
            have hR_ub : (gr.2.map s5OpDF).sum + W0 + n0 + p1b ≤ 6 := by
              clear * - hR_eq hhi0_ub hrw0 he1; omega
            exact ⟨he1, hrw0.1, hrw0.2,
              by clear * - hR_eq hR_lb hrw0 he1; omega,
              by clear * - hR_eq hR_ub hrw0 he1; omega,
              by rw [← hR]; clear * - hR_eq hrw0 he1; omega,
              by clear * - hcv2 hrw0; omega⟩
          · exfalso
            rcases s5_list_exists_min s5OpDF gr.2 hR_ne with ⟨z, hz_mem, hz_min⟩
            have hgap := s5Greedy1D_gap_lt_of_min s5OpDF hi_s ops_s 0 (Nat.zero_le _) hpw_s z hz_mem hz_min
            have hz_ge : e + 1 ≤ s5OpDF z := hR_gt_e z hz_mem
            have hop2_lt : s5OpDF op2 < s5OpDF z := by clear * - hop2_df hz_ge he1 he_ge1; omega
            have hfilt_ge2 : 2 ≤ ((ops_s.filter (fun x : S5Op => decide (s5OpDF x < s5OpDF z))).map s5OpDF).sum := by
              have hm : op2 ∈ ops_s.filter (fun x : S5Op => decide (s5OpDF x < s5OpDF z)) :=
                List.mem_filter.mpr ⟨hop2_mem, by simp [hop2_lt]⟩
              have := List.le_sum_of_mem (List.mem_map_of_mem (f := s5OpDF) hm); omega
            have hz_ge3 : e + 3 ≤ s5OpDF z := by
              clear * - hgap hfilt_ge2 hG_le; dsimp only [e, gr] at *; omega
            have hm1_ge : e + 3 ≤ s5OpDF m := le_trans hz_ge3 (hz_min m (by simp [hR]))
            have hm2_ge : e + 3 ≤ s5OpDF m2 := le_trans hz_ge3 (hz_min m2 (by simp [hR]))
            have hR_lb6 : 2 * e + 6 ≤ (gr.2.map s5OpDF).sum := by
              rw [hR]; simp only [List.map_cons, List.sum_cons]; clear * - hm1_ge hm2_ge; omega
            clear * - hR_eq hR_lb6 hhi0_ub hrw_lt; omega


private lemma s5_box_ov_kR1_core
    {Dm hi0 e r_s w_s W0 n0 O0_eff m kG_ge kG_lt G_sum P_len P_oth k cv p1b b2_bump : ℕ}
    (hDm3 : 3 ≤ Dm) (he1 : 1 ≤ e) (he_le : e ≤ Dm - 1) (hrw_lt : r_s + w_s ≤ e - 1)
    (hwpos : 1 ≤ W0 + n0 + w_s ∨ (w_s = 0 ∧ 3 ≤ cv)) (_hhi0_pos : 1 ≤ hi0) (_hp1b : p1b ≤ 1) (hb2 : b2_bump ≤ 2)
    (hm_eq : m + r_s + w_s = hi0 + e) (hm_gt : e + 1 ≤ m) (hm_le : m ≤ Dm) (hhi0_lt : hi0 < m)
    (hP_len1 : 1 ≤ P_len) (hP_len_ub : P_len ≤ kG_ge + kG_lt + 1 + w_s)
    (hG_lb : kG_ge * m + 2 * kG_lt ≤ G_sum)
    (hG_lt : kG_ge = 0 → G_sum + e + 1 ≤ m)
    (hG_lt_pos : 1 ≤ kG_lt → e + 3 ≤ m)
    (hP_mul : 2 ≤ P_len → (P_len - 1) * (cv - 1) ≤ G_sum + w_s)
    (hcv_eq1 : P_len = 1 → cv = 1 + G_sum + m + w_s)
    (hcv_lb_m : 2 ≤ P_len → kG_lt = 0 → w_s = 0 → 1 + m ≤ cv)
    (hcv_ub : cv ≤ 1 + O0_eff + Dm + b2_bump + w_s)
    (hP_min : O0_eff + 2 * (Dm - 1) ≤ hi0 + P_len + r_s + w_s)
    (hP_oth_lb : G_sum + e ≤ hi0 + n0 + P_oth)
    (hM3 : 2 ≤ P_len + P_oth + n0)
    (hk_le : k ≤ P_oth)
    (hG1 : hi0 + O0_eff + (Dm - 2) + W0 + n0 + p1b + 2 * (P_oth - k) ≤ 2 * r_s + cv)
    (hG1_w : k = 0 → hi0 + O0_eff + (Dm - 2) + W0 + n0 + p1b + P_oth + (Dm - W0 - w_s) ≤ 2 * r_s + cv)
    (hH3 : 1 ≤ k → k * (cv - 2) + P_oth + O0_eff + W0 + (Dm - 2) ≤ hi0 + P_len + r_s)
    (hTie : 1 ≤ k → w_s = 0 →
      (k * (cv - 1) + P_oth + O0_eff + W0 + (Dm - 2) ≤ hi0 + P_len + r_s) ∨
      (O0_eff + (cv - 1) + 2 * (Dm - 1) ≤ hi0 + P_len + r_s))
    (hW0_poth : W0 = 0 → w_s = 0 → 2 ≤ P_oth) :
    False := by
  by_cases hkG0 : kG_ge = 0
  · have hG_ub := hG_lt hkG0
    by_cases hP1 : P_len = 1
    · have hcv1 := hcv_eq1 hP1
      have htight : e = Dm - 1 ∧ O0_eff = 0 ∧ r_s + w_s = Dm - 2 ∧ m = Dm ∧ hi0 = Dm - 1 ∧ G_sum = 0 := by
        clear * - hP_min hP1 hm_eq hm_le hm_gt hhi0_lt hrw_lt he_le hDm3 hG_ub; omega
      rcases htight with ⟨he_eq, hO0_eq, hrw_eq, hm_Dm, hhi0_eq, hG0⟩
      by_cases hk0 : k = 0
      · have hw := hG1_w hk0
        by_cases hPo0 : P_oth = 0
        · have hn0_1 : 1 ≤ n0 := by clear * - hM3 hP1 hPo0; omega
          by_cases hW0_ge : Dm ≤ W0 + w_s
          · clear * - hG1 hcv1 hG0 hm_Dm hrw_eq hhi0_eq hO0_eq hn0_1 hW0_ge hDm3; omega
          · clear * - hw hcv1 hG0 hm_Dm hrw_eq hhi0_eq hO0_eq hn0_1 hW0_ge hDm3; omega
        · clear * - hw hcv1 hG0 hm_Dm hrw_eq hhi0_eq hO0_eq hPo0 hDm3; omega
      · have hk1 : 1 ≤ k := by omega
        have h3 := hH3 hk1
        have hcv_ge3 : 3 ≤ cv := by clear * - hcv1 hm_Dm hDm3; omega
        have hk_mul : cv - 2 ≤ k * (cv - 2) := Nat.le_mul_of_pos_left _ (by omega)
        have hzero : w_s = 0 ∧ W0 = 0 ∧ r_s = Dm - 2 := by
          clear * - h3 hk_mul hcv1 hG0 hm_Dm hrw_eq hhi0_eq hO0_eq hP1 hk1 hk_le hDm3; omega
        rcases hzero with ⟨hws0, hW00, hrs_eq⟩
        rcases hTie hk1 hws0 with hta | htb
        · have hk_mul' : cv - 1 ≤ k * (cv - 1) := Nat.le_mul_of_pos_left _ (by omega)
          clear * - hta hk_mul' hcv1 hG0 hm_Dm hhi0_eq hO0_eq hP1 hk1 hk_le hws0 hW00 hrs_eq hDm3; omega
        · clear * - htb hcv1 hG0 hm_Dm hhi0_eq hO0_eq hP1 hws0 hrs_eq hDm3; omega
    · have hP2 : 2 ≤ P_len := by omega
      have hmul := hP_mul hP2
      have hcv_ge : hi0 - r_s + 1 ≤ cv := by
        rcases hwpos with h1 | ⟨hws0, hcv3⟩
        · clear * - hG1 hDm3 hrw_lt he_le h1 hm_eq hm_gt; omega
        · clear * - hG1 hDm3 hrw_lt he_le hws0 hcv3 hm_eq hm_le hm_gt; omega
      have h1 : cv - 1 ≤ (P_len - 1) * (cv - 1) := Nat.le_mul_of_pos_left _ (by omega)
      clear * - hmul h1 hcv_ge hG_ub hm_eq; omega
  · have hkG1 : 1 ≤ kG_ge := by omega
    have hG_ge_m : m ≤ G_sum := by
      have : 1 * m ≤ kG_ge * m := Nat.mul_le_mul_right m hkG1
      clear * - hG_lb this; omega
    by_cases hk0 : k = 0
    · have hw := hG1_w hk0
      have hcomb : G_sum + e + O0_eff + (Dm - 2) + W0 + p1b + (Dm - W0 - w_s) ≤ 2 * r_s + cv := by
        clear * - hw hP_oth_lb; omega
      clear * - hcomb hcv_ub hG_ge_m hm_gt hrw_lt he1 he_le hDm3 hb2; omega
    · have hk1 : 1 ≤ k := by omega
      have h3 := hH3 hk1
      by_cases hP1 : P_len = 1
      · have hcv1 := hcv_eq1 hP1
        have hkm : cv - 2 ≤ k * (cv - 2) := Nat.le_mul_of_pos_left _ (by omega)
        clear * - h3 hkm hcv1 hG_ge_m hm_eq hm_gt hrw_lt he_le hP1 hk1 hk_le hDm3; omega
      · have hP2 : 2 ≤ P_len := by omega
        have hM2 : G_sum + e + O0_eff + (Dm - 2) + W0 + P_oth ≤ 2 * r_s + cv + 2 * k := by
          clear * - hG1 hP_oth_lb hk_le; omega
        have hcv_ge3 : 3 ≤ cv := by
          by_cases hkl0 : kG_lt = 0
          · by_cases hws0 : w_s = 0
            · have := hcv_lb_m hP2 hkl0 hws0; clear * - this hm_gt he1; omega
            · clear * - hG1 hm_eq hm_gt hrw_lt he_le hDm3 hws0; omega
          · have hm3 := hG_lt_pos (by omega)
            clear * - hG1 hm_eq hm3 hrw_lt he_le hm_le hDm3; omega
        by_cases hk2 : 2 ≤ k
        · have hadd : (k - 1) * (cv - 2) + G_sum + e + 2 * (P_oth - k) + 2 * O0_eff + 2 * W0 + 2 * (Dm - 2) ≤
              hi0 + P_len + 3 * r_s + 2 := by
            have h1 : k * (cv - 2) = (k - 1) * (cv - 2) + (cv - 2) := by
              rw [← Nat.succ_mul]; congr 1; omega
            clear * - h3 hM2 h1 hk_le hcv_ge3; omega
          have hcore : (k - 1) * (cv - 2) + (kG_ge - 1) * (m - 1) + kG_lt + 2 * O0_eff + 2 * W0 + 2 * w_s +
              2 * (Dm - 1 - e) ≤ 2 := by
            have h1 : (kG_ge - 1) * m + m = kG_ge * m := by
              rw [← Nat.succ_mul]; congr 1; omega
            have h2 : (kG_ge - 1) * (m - 1) + (kG_ge - 1) = (kG_ge - 1) * m := by
              rw [← Nat.mul_succ]; congr 1; clear * - hm_gt he1; omega
            clear * - hadd hG_lb hP_len_ub h1 h2 hm_eq hrw_lt hkG1 he1 he_le hDm3; omega
          have hkcv_pos : 1 ≤ (k - 1) * (cv - 2) := Nat.mul_pos (by omega) (by omega)
          have hws0 : w_s = 0 := by clear * - hcore hkcv_pos; omega
          have hW00 : W0 = 0 := by
            by_cases hcv4 : 4 ≤ cv
            · have h2le : 1 * 2 ≤ (k - 1) * (cv - 2) := Nat.mul_le_mul (by omega) (by omega)
              clear * - hcore h2le; omega
            · have hcv3 : cv = 3 := by omega
              by_cases hkl0 : kG_lt = 0
              · have := hcv_lb_m hP2 hkl0 hws0
                have hm2 : m = 2 := by clear * - this hcv3 hm_gt he1; omega
                have he1' : e = 1 := by clear * - hm2 hm_gt he1; omega
                clear * - hcore he1' hDm3 hk2 hcv3; omega
              · have hm3 := hG_lt_pos (by omega)
                clear * - hG1 hm_eq hm3 hrw_lt he_le hm_le hDm3 hcv3; omega
          have hkl0 : kG_lt = 0 := by
            by_contra hne; have hm3 := hG_lt_pos (by omega)
            have : 2 ≤ Dm - 1 - e := by clear * - hm3 hm_le hDm3; omega
            clear * - hcore this; omega
          have hcv4 : 4 ≤ cv := by
            have := hcv_lb_m hP2 hkl0 hws0
            have hge3 : 3 ≤ m := by
              by_contra hlt; have hm2 : m = 2 := by clear * - hlt hm_gt he1; omega
              have he1' : e = 1 := by clear * - hm2 hm_gt he1; omega
              have hd1 : 1 ≤ Dm - 1 - e := by clear * - he1' hDm3; omega
              clear * - hcore hd1 hkcv_pos; omega
            omega
          have htight : k = 2 ∧ cv = 4 ∧ kG_ge = 1 ∧ O0_eff = 0 ∧ e = Dm - 1 := by
            have h1 : 1 * 2 ≤ (k - 1) * (cv - 2) := Nat.mul_le_mul (by omega) (by omega)
            have h2 : (k - 1) * (cv - 2) ≤ 2 := by clear * - hcore; omega
            have h3' : k = 2 ∧ cv = 4 := by
              by_cases hk3 : 3 ≤ k
              · have h4 : 2 * 2 ≤ (k - 1) * (cv - 2) := Nat.mul_le_mul (by omega) (by omega)
                omega
              · have hk2' : k = 2 := by omega
                rw [hk2'] at h2; omega
            have hkG1' : kG_ge = 1 := by
              by_contra hne
              have hm3 : 3 ≤ m := by clear * - hcore h1 hm_gt he_le hDm3; omega
              have h2le : 1 * 2 ≤ (kG_ge - 1) * (m - 1) := Nat.mul_le_mul (by omega) (by omega)
              clear * - hcore h1 h2le; omega
            exact ⟨h3'.1, h3'.2, hkG1', by clear * - hcore h1; omega, by clear * - hcore h1 he_le; omega⟩
          rcases htight with ⟨hk_eq, hcv_eq, hkG_eq, hO0_eq, he_eq⟩
          rcases hTie hk1 hws0 with hta | htb
          · have hadd' : (k - 1) * (cv - 1) + G_sum + e + 2 * (P_oth - k) + 2 * O0_eff + 2 * W0 + 2 * (Dm - 2) ≤
                hi0 + P_len + 3 * r_s + 1 := by
              have h1 : k * (cv - 1) = (k - 1) * (cv - 1) + (cv - 1) := by
                rw [← Nat.succ_mul]; congr 1; omega
              clear * - hta hM2 h1 hk_le hcv_ge3; omega
            rw [hk_eq, hcv_eq] at hadd'
            rw [hkG_eq, one_mul] at hG_lb
            clear * - hadd' hG_lb hP_len_ub hm_eq hrw_lt hkG_eq hkl0 hws0 hO0_eq hW00 he_eq hDm3; omega
          · have hm_Dm : m = Dm := by clear * - hm_gt hm_le he_eq; omega
            have hcv_m := hcv_lb_m hP2 hkl0 hws0
            clear * - htb hP_len_ub hm_eq hrw_lt hkG_eq hkl0 hws0 hO0_eq he_eq hm_Dm hcv_m hDm3; omega
        · have hk_eq : k = 1 := by omega
          subst hk_eq
          by_cases hP3 : 3 ≤ P_len
          · have hmul := hP_mul hP2
            have h2cv : 2 * (cv - 1) ≤ G_sum + w_s := by
              have := Nat.mul_le_mul_right (cv - 1) (show 2 ≤ P_len - 1 by omega)
              omega
            clear * - hM2 h2cv hG_ge_m hm_gt hrw_lt he1 he_le hDm3 hk_le hcv_ge3; omega
          · have hP2_eq : P_len = 2 := by omega
            have hcomb : (kG_ge - 1) * m + 2 * kG_lt + P_oth + 2 * O0_eff + 2 * W0 + 3 * w_s +
                2 * (Dm - 1 - e) ≤ 3 := by
              have h1 : (kG_ge - 1) * m + m = kG_ge * m := by
                rw [← Nat.succ_mul]; congr 1; omega
              clear * - h3 hM2 hP2_eq h1 hG_lb hm_eq hrw_lt he1 he_le hDm3 hcv_ge3 hk_le; omega
            have hws0 : w_s = 0 := by clear * - hcomb hk_le; omega
            have hkl0 : kG_lt = 0 := by
              by_contra hne; have hm3 := hG_lt_pos (by omega)
              have : 2 ≤ Dm - 1 - e := by clear * - hm3 hm_le hDm3; omega
              clear * - hcomb this; omega
            have hcv_m := hcv_lb_m hP2 hkl0 hws0
            rcases hTie (le_refl 1) hws0 with hta | htb
            · have hta' : (cv - 1) + P_oth + O0_eff + W0 + (Dm - 2) ≤ hi0 + 2 + r_s := by
                simpa [hP2_eq] using hta
              have hzero : W0 = 0 ∧ O0_eff = 0 ∧ P_oth = 1 := by
                clear * - hta' hcv_m hm_eq hrw_lt he_le hDm3 hws0 hk_le; omega
              have := hW0_poth hzero.1 hws0
              omega
            · clear * - htb hcv_m hm_eq hrw_lt he_le hDm3 hP2_eq hws0; omega


private lemma s5_box_ov_e1_kR2_core
    {Dm hi0 W0 n0 O0_eff G_sum P_len P_oth k cv p1b : ℕ}
    (hDm3 : 3 ≤ Dm) (hhi0_lo : 3 ≤ hi0) (hhi0_hi : hi0 + W0 + n0 ≤ 5) (_hp1b : p1b ≤ 1)
    (hP_len1 : 1 ≤ P_len) (hk_le : k ≤ P_oth)
    (hcv_ub : cv ≤ 3 + O0_eff + Dm)
    (hP_mul : 2 ≤ P_len → P_len * (cv - 1) ≤ G_sum + (hi0 + 1))
    (hP_oth_lb : G_sum + 1 ≤ hi0 + n0 + P_oth)
    (hG1 : hi0 + O0_eff + (Dm - 2) + W0 + n0 + p1b + 2 * (P_oth - k) ≤ cv)
    (hG1_w : k = 0 → hi0 + O0_eff + (Dm - 2) + W0 + n0 + p1b + P_oth + (Dm - W0) ≤ cv)
    (hH3 : 1 ≤ k → k * (cv - 2) + P_oth + O0_eff + W0 + (Dm - 2) ≤ hi0 + P_len)
    (hW0_poth : W0 = 0 → 2 ≤ P_oth) :
    False := by
  by_cases hk0 : k = 0
  · have hw := hG1_w hk0
    clear * - hw hcv_ub hhi0_lo hDm3; omega
  · have hk1 : 1 ≤ k := by omega
    have h3 := hH3 hk1
    have hcv_lb : hi0 + O0_eff + (Dm - 2) + W0 + n0 ≤ cv := by clear * - hG1; omega
    have hkm : cv - 2 ≤ k * (cv - 2) := Nat.le_mul_of_pos_left _ (by omega)
    by_cases hP1 : P_len = 1
    · by_cases hW0z : W0 = 0
      · have hPo2 := hW0_poth hW0z
        clear * - h3 hkm hcv_lb hP1 hPo2 hDm3 hhi0_lo; omega
      · clear * - h3 hkm hcv_lb hP1 hk1 hk_le hDm3 hhi0_lo hW0z; omega
    · have hP2 : 2 ≤ P_len := by omega
      have hmul := hP_mul hP2
      have hP_le : P_len * (cv - 2) + (cv - 2) + O0_eff + W0 + (Dm - 2) ≤ 3 * hi0 + n0 := by
        have h1 : P_len * (cv - 1) = P_len * (cv - 2) + P_len := by
          rw [← Nat.mul_succ]; congr 1; clear * - hcv_lb hhi0_lo hDm3; omega
        clear * - hmul h1 h3 hkm hP_oth_lb; omega
      have h2m : 2 * (cv - 2) ≤ P_len * (cv - 2) := Nat.mul_le_mul_right _ hP2
      have hDm_eq : Dm = 3 ∧ O0_eff = 0 ∧ W0 = 0 := by
        clear * - hP_le h2m hcv_lb hDm3 hhi0_lo hhi0_hi; omega
      rcases hDm_eq with ⟨hDm3', hO00, hW00⟩
      have hPo2 := hW0_poth hW00
      by_cases hn0_pos : 1 ≤ n0
      · have hcv_lb' : hi0 + 2 ≤ cv := by clear * - hcv_lb hDm3' hO00 hW00 hn0_pos; omega
        have hPo_le : P_oth + 1 ≤ P_len := by
          clear * - h3 hkm hcv_lb' hDm3' hO00 hW00; omega
        have h3m : 3 * (cv - 2) ≤ P_len * (cv - 2) := Nat.mul_le_mul_right _ (by clear * - hPo2 hPo_le; omega)
        clear * - hP_le h3m hcv_lb' hDm3' hO00 hW00 hn0_pos hhi0_lo hhi0_hi; omega
      · have hn00 : n0 = 0 := by omega
        by_cases hP3 : 3 ≤ P_len
        · have h3m : 3 * (cv - 2) ≤ P_len * (cv - 2) := Nat.mul_le_mul_right _ hP3
          have hcv_tight : hi0 = 3 ∧ cv = 4 ∧ P_len = 3 := by
            have h4m : P_len = 3 ∨ 4 * (cv - 2) ≤ P_len * (cv - 2) := by
              by_cases h4 : 4 ≤ P_len; exact Or.inr (Nat.mul_le_mul_right _ h4); exact Or.inl (by omega)
            rcases h4m with hp3 | h4m'
            · exact ⟨by clear * - hP_le h3m hcv_lb hDm3' hO00 hW00 hn00 hhi0_lo hhi0_hi; omega,
                by clear * - hP_le h3m hcv_lb hDm3' hO00 hW00 hn00 hhi0_lo hhi0_hi; omega, hp3⟩
            · exfalso; clear * - hP_le h4m' hcv_lb hDm3' hO00 hW00 hn00 hhi0_lo hhi0_hi; omega
          by_cases hk2 : 2 ≤ k
          · have h2k : 2 * (cv - 2) ≤ k * (cv - 2) := Nat.mul_le_mul_right _ hk2
            clear * - h3 h2k hcv_tight hDm3' hO00 hW00 hPo2; omega
          · have hk1' : k = 1 := by omega
            clear * - hG1 hcv_tight hDm3' hO00 hW00 hn00 hk1' hPo2; omega
        · have hP2_eq : P_len = 2 := by omega
          by_cases hk2 : 2 ≤ k
          · have h2k : 2 * (cv - 2) ≤ k * (cv - 2) := Nat.mul_le_mul_right _ hk2
            clear * - h3 h2k hcv_lb hDm3' hO00 hW00 hn00 hPo2 hP2_eq hhi0_lo; omega
          · have hk1' : k = 1 := by omega
            have hcv_ge2 : hi0 + 3 ≤ cv := by clear * - hG1 hDm3' hO00 hW00 hn00 hk1' hPo2; omega
            rw [hk1', one_mul] at h3
            clear * - h3 hcv_ge2 hDm3' hO00 hW00 hn00 hPo2 hP2_eq; omega


private lemma s5_box_ov_W0z_tight_contra {M p q C0 Dm O0_eff hi_s hi_oth r_s e : ℕ}
    (hDm3 : 3 ≤ Dm) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q)
    (O W u_t : Fin (M - 1) → ℕ) (ops : Fin (M - 1) → List S5Op)
    (_hO_eq : ∀ u, ((ops u).map s5OpDF).sum = O u)
    (P_s P_oth : List (Fin (M - 1))) (ops_s : List S5Op) (v : Fin (M - 1))
    (hsort_pw : List.Pairwise (fun a b => s5OpDF a ≥ s5OpDF b) ops_s)
    (hops_s_bd : ∀ op ∈ ops_s, 2 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (hP1l : P_oth.length ≤ p - 1) (hP3l : P_s.length ≤ q - 1)
    (hhi_oth : hi_oth = p - 1 - P_oth.length) (hhi_s : hi_s = q - 1 - P_s.length)
    (hS_oth_le : ((P_oth.map ops).flatten.map s5OpDF).sum + (P_oth.map (fun u => W u + u_t u)).sum ≤ C0 + hi_oth)
    (hP_oth_cost : (P_oth.map (fun u => 1 + O u + W u + u_t u)).sum =
      P_oth.length + ((P_oth.map ops).flatten.map s5OpDF).sum + (P_oth.map (fun u => W u + u_t u)).sum)
    (hr_oth_eq : C0 + hi_oth - (((P_oth.map ops).flatten.map s5OpDF).sum + (P_oth.map (fun u => W u + u_t u)).sum) =
      C0 + O0_eff + (Dm - 2) - r_s)
    (hSb_k : ∀ x ∈ P_oth,
      2 * (1 + O v + W v + u_t v) + (if W v + u_t v = 0 then 1 else 0) ≤
      2 * (1 + O x + W x + u_t x) + (if W x + u_t x = 0 then 1 else 0))
    (hv_wu0 : W v + u_t v = 0)
    (h2wu_oth : 2 ≤ (P_oth.filter (fun u => decide (1 ≤ W u + u_t u))).length)
    (hcv_eq : 1 + O v + W v + u_t v = 1 + O0_eff + Dm)
    (hhi_s_ub : hi_s ≤ C0 + P_oth.length)
    (hPs_mul_all : P_s.length * ((1 + O v + W v + u_t v) - 1) ≤ (ops_s.map s5OpDF).sum)
    (he_def : e = hi_s - ((s5Greedy1D s5OpDF hi_s ops_s 0).1.map s5OpDF).sum)
    (he1 : 1 ≤ e) (he_le : e ≤ Dm - 1) (hrs_eq : r_s = e - 1)
    (hRsum_eq : ((s5Greedy1D s5OpDF hi_s ops_s 0).2.map s5OpDF).sum = 2 * (e + 1))
    (hC0_eq : C0 = 2 * e + 1)
    (hR_ne : (s5Greedy1D s5OpDF hi_s ops_s 0).2 ≠ [])
    (hR_all_eq : ∀ op ∈ (s5Greedy1D s5OpDF hi_s ops_s 0).2, s5OpDF op = e + 1) : False := by
  let cost : Fin (M - 1) → ℕ := fun u => 1 + O u + W u + u_t u
  let gr := s5Greedy1D s5OpDF hi_s ops_s 0
  have hgr := s5Greedy1D_props s5OpDF hi_s ops_s 0 (Nat.zero_le _)
  have hGR_sum : (gr.1.map s5OpDF).sum + (gr.2.map s5OpDF).sum = (ops_s.map s5OpDF).sum := by
    have h1 := congrArg (fun ms : Multiset S5Op => (ms.map s5OpDF).sum) hgr.1
    simpa [Multiset.map_add, Multiset.sum_add, gr] using h1
  have hG_le : (gr.1.map s5OpDF).sum ≤ hi_s := by simpa [gr] using hgr.2.1
  have hPo2 : 2 ≤ P_oth.length := le_trans h2wu_oth (List.length_filter_le _ _)
  have hPoth_cost_lb : P_oth.length * cost v + 2 ≤ (P_oth.map cost).sum := by
    have haux : ∀ L : List (Fin (M - 1)),
        (∀ x ∈ L, 2 * cost v + 1 ≤ 2 * cost x + (if W x + u_t x = 0 then 1 else 0)) →
        L.length * cost v + (L.filter (fun u => decide (1 ≤ W u + u_t u))).length ≤ (L.map cost).sum := by
      intro L; induction L with
      | nil => intro _; simp
      | cons a r ih =>
        intro hk
        have ihr := ih (fun x hx => hk x (List.mem_cons_of_mem a hx))
        have hka := hk a (by simp)
        simp only [List.length_cons, List.filter_cons, List.map_cons, List.sum_cons, Nat.add_mul, one_mul]
        split_ifs with hwu
        · simp only [decide_eq_true_eq] at hwu
          have ha_gt : cost v + 1 ≤ cost a := by clear * - hka hwu; split_ifs at hka <;> omega
          simp only [List.length_cons]; clear * - ihr ha_gt; omega
        · have ha_ge : cost v ≤ cost a := by clear * - hka; split_ifs at hka <;> omega
          clear * - ihr ha_ge; omega
    have h1 := haux P_oth (fun x hx => by have := hSb_k x hx; rw [hv_wu0] at this; simpa [cost] using this)
    clear * - h1 h2wu_oth; omega
  have hp_le_q_bd : O0_eff + (Dm - 2) + (P_oth.map cost).sum ≤ (gr.1.map s5OpDF).sum + e + P_s.length + r_s := by
    have hhi_le : hi_oth + P_oth.length ≤ hi_s + P_s.length := by
      clear * - hhi_oth hhi_s hpq hP1l hP3l hp2 hq3; omega
    have h1 : (P_oth.map cost).sum + (C0 + hi_oth - (((P_oth.map ops).flatten.map s5OpDF).sum +
        (P_oth.map (fun u => W u + u_t u)).sum)) = C0 + hi_oth + P_oth.length := by
      clear * - hP_oth_cost hS_oth_le; dsimp only [cost]; omega
    clear * - h1 hhi_le hr_oth_eq hG_le he_def; dsimp only [gr] at *; omega
  have hPo_mul_lo : P_oth.length * (1 + O0_eff + Dm) + 2 + O0_eff + (Dm - 2) ≤
      (gr.1.map s5OpDF).sum + e + P_s.length + r_s := by
    have : cost v = 1 + O0_eff + Dm := hcv_eq
    rw [this] at hPoth_cost_lb; clear * - hPoth_cost_lb hp_le_q_bd; omega
  have hG_ub : (gr.1.map s5OpDF).sum + e ≤ C0 + P_oth.length := by
    clear * - hhi_s_ub hG_le he_def; dsimp only [gr] at *; omega
  have hPs_mul_tight : P_s.length * (O0_eff + Dm) ≤ (gr.1.map s5OpDF).sum + 2 * (e + 1) := by
    rw [hcv_eq, ← hGR_sum, hRsum_eq] at hPs_mul_all
    have hsub1 : 1 + O0_eff + Dm - 1 = O0_eff + Dm := by omega
    rw [hsub1] at hPs_mul_all
    exact hPs_mul_all
  have hPo_step : (P_oth.length - 2) * Dm + 3 * Dm ≤ P_oth.length * (O0_eff + Dm) + Dm := by
    have h1 : (P_oth.length - 2) * Dm + 2 * Dm = P_oth.length * Dm := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hPo2]
    have h2 : P_oth.length * Dm ≤ P_oth.length * (O0_eff + Dm) := Nat.mul_le_mul_left _ (by clear * -; omega)
    clear * - h1 h2; omega
  have hPl_ge : (P_oth.length - 2) * Dm + 3 ≤ P_s.length := by
    have h2 : P_oth.length * (1 + O0_eff + Dm) = P_oth.length + P_oth.length * (O0_eff + Dm) := by
      rw [Nat.add_assoc, Nat.mul_add, Nat.mul_one]
    clear * - hPo_mul_lo hG_ub h2 hPo_step hC0_eq hrs_eq he1 he_le hDm3; omega
  have hPo_eq2 : P_oth.length = 2 := by
    by_contra hne
    have hPo3 : 3 ≤ P_oth.length := by clear * - hPo2 hne; omega
    have hmul1 : ((P_oth.length - 2) * Dm + 3) * Dm ≤ P_s.length * (O0_eff + Dm) :=
      le_trans (Nat.mul_le_mul_right Dm hPl_ge) (Nat.mul_le_mul_left _ (by clear * -; omega))
    have hsq : 9 ≤ Dm * Dm := Nat.mul_le_mul hDm3 hDm3
    have hexp : ((P_oth.length - 2) * Dm + 3) * Dm = (P_oth.length - 2) * (Dm * Dm) + 3 * Dm := by
      rw [Nat.add_mul, Nat.mul_assoc]
    have h9 : (P_oth.length - 2) * 9 ≤ (P_oth.length - 2) * (Dm * Dm) := Nat.mul_le_mul_left _ hsq
    clear * - hmul1 hexp h9 hPs_mul_tight hG_ub hC0_eq he_le hDm3 hPo3; omega
  have hPl_eq3 : P_s.length = 3 := by
    by_contra hne
    have h4 : 4 ≤ P_s.length := by clear * - hPl_ge hPo_eq2 hne; omega
    have h4m : 4 * (O0_eff + Dm) ≤ P_s.length * (O0_eff + Dm) := Nat.mul_le_mul_right _ h4
    clear * - h4m hPs_mul_tight hG_ub hC0_eq he_le hPo_eq2 hDm3; omega
  have hrest : e = Dm - 1 ∧ (gr.1.map s5OpDF).sum = Dm + 2 := by
    rw [hPo_eq2] at hPo_mul_lo hG_ub
    rw [hPl_eq3] at hPo_mul_lo hPs_mul_tight
    clear * - hPo_mul_lo hG_ub hPs_mul_tight hC0_eq hrs_eq he1 he_le hDm3; omega
  rcases hrest with ⟨he_Dm, hG_eq⟩
  rcases List.exists_mem_of_ne_nil _ hR_ne with ⟨r0, hr0⟩
  have hr0_Dm : s5OpDF r0 = Dm := by have := hR_all_eq r0 hr0; clear * - this he_Dm hDm3; omega
  have hgap := s5Greedy1D_gap_lt_of_min s5OpDF hi_s ops_s 0 (Nat.zero_le _) hsort_pw r0 hr0
    (fun y hy => by rw [hR_all_eq r0 hr0, hR_all_eq y hy])
  have hall_G_Dm : ∀ x ∈ gr.1, s5OpDF x = Dm := fun x hx => by
    have hx_in : x ∈ ops_s := Multiset.mem_coe.mp (hgr.1 ▸ Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr hx)))
    have hx_le := (hops_s_bd x hx_in).2
    by_contra hne
    have hx_lt : s5OpDF x < s5OpDF r0 := by clear * - hx_le hr0_Dm hne; omega
    have hmem_f : x ∈ ops_s.filter (fun z : S5Op => decide (s5OpDF z < s5OpDF r0)) :=
      List.mem_filter.mpr ⟨hx_in, by simp [hx_lt]⟩
    have hge2 : 2 ≤ ((ops_s.filter (fun z : S5Op => decide (s5OpDF z < s5OpDF r0))).map s5OpDF).sum :=
      le_trans (hops_s_bd x hx_in).1 (List.le_sum_of_mem (List.mem_map_of_mem hmem_f))
    clear * - hgap hge2 hG_le he_def he_Dm hr0_Dm hDm3; dsimp only [gr] at *; omega
  have hG_mul : (gr.1.map s5OpDF).sum = gr.1.length * Dm := by
    have haux : ∀ L : List S5Op, (∀ x ∈ L, s5OpDF x = Dm) → (L.map s5OpDF).sum = L.length * Dm := fun L hL => by
      induction L with
      | nil => simp
      | cons a r ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, hL a (by simp),
          ih (fun x hx => hL x (List.mem_cons_of_mem a hx)), Nat.succ_mul]
        omega
    exact haux gr.1 hall_G_Dm
  rw [hG_mul] at hG_eq
  rcases (show gr.1.length ≤ 1 ∨ 2 ≤ gr.1.length by clear * -; omega) with hle1 | hge2
  · have h1 : gr.1.length * Dm ≤ Dm := by simpa using Nat.mul_le_mul_right Dm hle1
    clear * - h1 hG_eq; omega
  · have h1 : 2 * Dm ≤ gr.1.length * Dm := Nat.mul_le_mul_right Dm hge2
    clear * - h1 hG_eq hDm3; omega


private lemma s5_box_ov_greedy_kR1 {M C0 Dm O0_eff hi_s r_s w_s W0 n0 p1b : ℕ}
    (hDm3 : 3 ≤ Dm) (hC0_pos : 1 ≤ C0) (hp1b : p1b ≤ 1)
    (O W u_t : Fin (M - 1) → ℕ) (ops : Fin (M - 1) → List S5Op)
    (hO_eq : ∀ u, ((ops u).map s5OpDF).sum = O u)
    (hops_bd : ∀ u, ∀ op ∈ ops u, 2 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (P_s P_oth Ts S_a S_b : List (Fin (M - 1))) (ops_s ops_oth : List S5Op) (v : Fin (M - 1)) (m_op : S5Op)
    (hM3_len : 2 ≤ P_s.length + P_oth.length + n0)
    (hPsv : P_s = v :: Ts) (hPoth_sp : P_oth = S_a ++ S_b)
    (hsort_p : (ops_s : Multiset S5Op) = ((P_s.map ops).flatten : Multiset S5Op) ∧
      List.Pairwise (fun a b => s5OpDF a ≥ s5OpDF b) ops_s)
    (hops_s_bd : ∀ op ∈ ops_s, 2 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (hR_eq : (s5Greedy1D s5OpDF hi_s ops_s 0).2 = [m_op])
    (hm_gt_C0 : C0 < s5OpDF m_op) (hm_le_Dm : s5OpDF m_op ≤ Dm)
    (hm_gt_e : hi_s - ((s5Greedy1D s5OpDF hi_s ops_s 0).1.map s5OpDF).sum < s5OpDF m_op)
    (hR_ok : ¬ ((s5Greedy1D s5OpDF hi_s ops_s 0).2.map s5OpDF).sum ≤ C0)
    (hr_s_eq : r_s + (ops_s.map s5OpDF).sum + w_s = C0 + hi_s)
    (hw_s_def : w_s = (P_s.map (fun u => W u + u_t u)).sum)
    (hops_oth_def : ops_oth = (P_oth.map ops).flatten)
    (hPs_ge2 : ∀ u ∈ P_s, 2 ≤ 1 + O u + W u + u_t u)
    (hPs_all_ge : ∀ x ∈ P_s, 1 + O v + W v + u_t v ≤ 1 + O x + W x + u_t x)
    (hSa_lb : 2 * S_a.length ≤ (S_a.map (fun u => 1 + O u + W u + u_t u)).sum)
    (hSb_k : ∀ x ∈ S_b,
      2 * (1 + O v + W v + u_t v) + (if W v + u_t v = 0 then 1 else 0) ≤
      2 * (1 + O x + W x + u_t x) + (if W x + u_t x = 0 then 1 else 0))
    (hv_wu_le : W v + u_t v ≤ w_s)
    (hcv_ub : 1 + O v + W v + u_t v ≤ 3 + O0_eff + Dm + w_s)
    (hP_min : O0_eff + (ops_oth.map s5OpDF).sum + 2 * (Dm - 1) ≤ C0 + P_s.length + r_s + w_s)
    (hhi_s_ub : hi_s ≤ C0 + P_oth.length + n0)
    (hH3_raw : (P_oth.map (fun u => 1 + O u + W u + u_t u)).sum + O0_eff + W0 + (Dm - 2) ≤
      C0 + P_s.length + P_oth.length + r_s)
    (hG1 : C0 + O0_eff + (Dm - 2) + W0 + n0 + p1b + 2 * (P_oth.length - S_b.length) ≤
      2 * r_s + (1 + O v + W v + u_t v))
    (hG1_w : S_b.length = 0 →
      C0 + O0_eff + (Dm - 2) + W0 + n0 + p1b + P_oth.length + (Dm - W0 - w_s) ≤
      2 * r_s + (1 + O v + W v + u_t v))
    (hH3 : 1 ≤ S_b.length →
      S_b.length * ((1 + O v + W v + u_t v) - 2) + P_oth.length + O0_eff + W0 + (Dm - 2) ≤
      C0 + P_s.length + r_s)
    (hwpos : 1 ≤ W0 + n0 + w_s ∨ w_s = 0)
    (hW0_poth : W0 = 0 → w_s = 0 → 2 ≤ P_oth.length) : False := by
  let cost : Fin (M - 1) → ℕ := fun u => 1 + O u + W u + u_t u
  let key : Fin (M - 1) → ℕ := fun u => 2 * cost u + (if W u + u_t u = 0 then 1 else 0)
  have hkey_mono : ∀ a b, key a ≥ key b → cost a ≥ cost b := fun a b h => by
    dsimp only [key] at h; split_ifs at h <;> omega
  have hcost_sum_split : ∀ L : List (Fin (M - 1)),
      (L.map cost).sum = L.length + ((L.map ops).flatten.map s5OpDF).sum + (L.map (fun u => W u + u_t u)).sum := by
    intro L; induction L with
    | nil => simp
    | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, List.flatten_cons, List.map_append,
        List.sum_append, ih, hO_eq a]; dsimp only [cost]; omega
  have hops_s_sum : (ops_s.map s5OpDF).sum = ((P_s.map ops).flatten.map s5OpDF).sum := by
    simpa using congrArg (fun m : Multiset S5Op => (m.map s5OpDF).sum) hsort_p.1
  have hPs_ne : P_s ≠ [] := by rw [hPsv]; simp
  have hPoth_len_sp : P_oth.length = S_a.length + S_b.length := by rw [hPoth_sp, List.length_append]
  have hPoth_cost_sp : (P_oth.map cost).sum = (S_a.map cost).sum + (S_b.map cost).sum := by
    rw [hPoth_sp, List.map_append, List.sum_append]
  let gr := s5Greedy1D s5OpDF hi_s ops_s 0
  have hgr := s5Greedy1D_props s5OpDF hi_s ops_s 0 (Nat.zero_le _)
  have hGR_ms : (gr.1 : Multiset S5Op) + (gr.2 : Multiset S5Op) = (ops_s : Multiset S5Op) := hgr.1
  have hGR_sum : (gr.1.map s5OpDF).sum + s5OpDF m_op = (ops_s.map s5OpDF).sum := by
    have h1 := congrArg (fun ms : Multiset S5Op => (ms.map s5OpDF).sum) hGR_ms
    dsimp only [gr] at h1 ⊢; rw [hR_eq] at h1; simpa [Multiset.map_add, Multiset.sum_add] using h1
  have hG_le : (gr.1.map s5OpDF).sum ≤ hi_s := by simpa [gr] using hgr.2.1
  let e := hi_s - (gr.1.map s5OpDF).sum
  let m := s5OpDF m_op
  let G_ge := gr.1.filter (fun x : S5Op => decide (m ≤ s5OpDF x))
  let G_lt := gr.1.filter (fun x : S5Op => decide (s5OpDF x < m))
  have hG_part : (G_ge : Multiset S5Op) + (G_lt : Multiset S5Op) = (gr.1 : Multiset S5Op) := by
    have h1 := Multiset.filter_add_not (fun x : S5Op => m ≤ s5OpDF x) (gr.1 : Multiset S5Op)
    have h2 : (G_lt : Multiset S5Op) = Multiset.filter (fun x : S5Op => ¬ m ≤ s5OpDF x) (gr.1 : Multiset S5Op) := by
      dsimp only [G_lt]; rw [Multiset.filter_coe]; congr 1
      exact List.filter_congr (fun x _ => by simp)
    rw [h2]; dsimp only [G_ge]; rw [← Multiset.filter_coe]; simpa using h1
  have hG_len_sp : G_ge.length + G_lt.length = gr.1.length := by
    have := congrArg Multiset.card hG_part; simpa using this
  have hG_sum_sp : (G_ge.map s5OpDF).sum + (G_lt.map s5OpDF).sum = (gr.1.map s5OpDF).sum := by
    have := congrArg (fun ms : Multiset S5Op => (ms.map s5OpDF).sum) hG_part
    simpa [Multiset.map_add, Multiset.sum_add] using this
  have hGge_lb : G_ge.length * m ≤ (G_ge.map s5OpDF).sum := by
    simpa using list_length_mul_le_sum (L := G_ge.map s5OpDF) (a := m) (fun c hc => by
      rcases List.mem_map.mp hc with ⟨x, hx, rfl⟩; simpa using (List.mem_filter.mp hx).2)
  have hGlt_lb : 2 * G_lt.length ≤ (G_lt.map s5OpDF).sum := by
    simpa [Nat.mul_comm] using list_length_mul_le_sum (L := G_lt.map s5OpDF) (a := 2) (fun c hc => by
      rcases List.mem_map.mp hc with ⟨x, hx, rfl⟩
      have hm1 : x ∈ ops_s := Multiset.mem_coe.mp (hGR_ms ▸ Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr (List.mem_filter.mp hx).1)))
      exact (hops_s_bd x hm1).1)
  have hgap := s5Greedy1D_gap_lt_of_min s5OpDF hi_s ops_s 0 (Nat.zero_le _) hsort_p.2 m_op
    (by rw [hR_eq]; simp) (fun y hy => by rw [hR_eq] at hy; simp at hy; subst hy; exact le_rfl)
  have hfilt_eq : ((ops_s.filter (fun x : S5Op => decide (s5OpDF x < m))).map s5OpDF).sum = (G_lt.map s5OpDF).sum := by
    have h1 := congrArg (fun ms : Multiset S5Op => ((ms.filter (fun x : S5Op => s5OpDF x < m)).map s5OpDF).sum) hGR_ms
    dsimp only [gr] at h1; rw [hR_eq] at h1
    simpa [Multiset.filter_add, Multiset.map_add, Multiset.sum_add, Multiset.filter_singleton, lt_irrefl, G_lt, m, gr] using h1.symm
  have hGlt_ub : (G_lt.map s5OpDF).sum + e + 1 ≤ m := by
    rw [hfilt_eq] at hgap; dsimp only [e, m, gr] at hgap hG_le ⊢; clear * - hgap hG_le; omega
  have hPs_len_ub : P_s.length ≤ G_ge.length + G_lt.length + 1 + w_s := by
    have hops_len : ops_s.length = G_ge.length + G_lt.length + 1 := by
      have := congrArg Multiset.card hGR_ms; dsimp only [gr] at this hG_len_sp; rw [hR_eq] at this; simp at this
      clear * - this hG_len_sp; omega
    have hcnt : ∀ L : List (Fin (M - 1)), (∀ u ∈ L, 2 ≤ cost u) →
        L.length ≤ (L.map ops).flatten.length + (L.map (fun u => W u + u_t u)).sum := by
      intro L; induction L with
      | nil => intro _; simp
      | cons a tl ih =>
        intro h2; simp only [List.length_cons, List.map_cons, List.flatten_cons, List.length_append, List.sum_cons]
        have iht := ih (fun x hx => h2 x (List.mem_cons_of_mem a hx))
        have ha := h2 a (by simp)
        by_cases hwu : 1 ≤ W a + u_t a
        · omega
        · have hOpos : 1 ≤ O a := by dsimp only [cost] at ha; omega
          have hne : ops a ≠ [] := by intro h; have := hO_eq a; rw [h] at this; simp at this; omega
          have := List.length_pos_of_ne_nil hne; omega
    have h1 := hcnt P_s hPs_ge2
    have h2 : ops_s.length = (P_s.map ops).flatten.length := by
      have := congrArg Multiset.card hsort_p.1; simpa using this
    clear * - h1 h2 hops_len hw_s_def; omega
  have hP_mul_1 : 2 ≤ P_s.length → (P_s.length - 1) * (cost v - 1) ≤ (gr.1.map s5OpDF).sum + w_s := by
    intro _
    have hm_in_flat : m_op ∈ (P_s.map ops).flatten := by
      have hm_r : m_op ∈ gr.2 := by dsimp only [gr]; rw [hR_eq]; simp
      have hm1 : m_op ∈ ops_s := Multiset.mem_coe.mp (hGR_ms ▸ Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hm_r)))
      exact Multiset.mem_coe.mp (hsort_p.1 ▸ Multiset.mem_coe.mpr hm1)
    rcases List.mem_flatten.mp hm_in_flat with ⟨L, hLm, hmL⟩
    rcases List.mem_map.mp hLm with ⟨u_R, huR_mem, rfl⟩
    have hm_le_OuR : m ≤ O u_R := by
      rw [← hO_eq u_R]; exact List.le_sum_of_mem (List.mem_map_of_mem hmL)
    let P_rem := P_s.erase u_R
    have hms_er : (u_R ::ₘ (P_rem : Multiset (Fin (M - 1)))) = (P_s : Multiset (Fin (M - 1))) :=
      Multiset.cons_erase (Multiset.mem_coe.mpr huR_mem)
    have hlen_er : P_rem.length + 1 = P_s.length := by
      have := congrArg Multiset.card hms_er; simp at this; omega
    have hcost_er : cost u_R + (P_rem.map cost).sum = (P_s.map cost).sum := by
      have := congrArg (fun ms : Multiset (Fin (M - 1)) => (ms.map cost).sum) hms_er; simpa using this
    have hrem_lb : P_rem.length * cost v ≤ (P_rem.map cost).sum := by
      simpa using list_length_mul_le_sum (L := P_rem.map cost) (a := cost v) (fun c hc => by
        rcases List.mem_map.mp hc with ⟨x, hx, rfl⟩
        exact hPs_all_ge x (List.mem_of_mem_erase hx))
    have hcPs := hcost_sum_split P_s
    have h1 : P_rem.length * (cost v - 1) + P_rem.length = P_rem.length * cost v := by
      have hcv2 : 2 ≤ cost v := hPs_ge2 v (by rw [hPsv]; simp)
      rw [← Nat.mul_succ]; congr 1; omega
    have hlen_eq : P_rem.length = P_s.length - 1 := by omega
    rw [← hlen_eq]; rw [hops_s_sum] at hGR_sum
    dsimp only [cost, m] at hcost_er hrem_lb hcPs h1 hm_le_OuR hGR_sum ⊢
    clear * - hcost_er hrem_lb hcPs h1 hm_le_OuR hGR_sum hlen_er hw_s_def; omega
  have hcv_eq1 : P_s.length = 1 → cost v = 1 + (gr.1.map s5OpDF).sum + m + w_s := by
    intro hP1
    have hTs_nil : Ts = [] := by rw [hPsv] at hP1; simpa using hP1
    have hPsv1 : P_s = [v] := by rw [hPsv, hTs_nil]
    have hc := hcost_sum_split P_s; rw [hPsv1] at hc; simp at hc
    rw [hops_s_sum] at hGR_sum
    dsimp only [cost, m] at hc hGR_sum ⊢; rw [hPsv1] at hw_s_def hGR_sum; simp at hw_s_def hGR_sum
    clear * - hc hGR_sum hw_s_def; omega
  have hcv_lb_m : 2 ≤ P_s.length → G_lt.length = 0 → w_s = 0 → 1 + m ≤ cost v := by
    intro _ hlt0 hws0
    have hwu_v : W v + u_t v = 0 := by clear * - hv_wu_le hws0; omega
    have hcv2 : 2 ≤ cost v := hPs_ge2 v (by rw [hPsv]; simp)
    have hOv_pos : 1 ≤ O v := by dsimp only [cost] at hcv2; omega
    have hv_ne : ops v ≠ [] := by intro h; have := hO_eq v; rw [h] at this; simp at this; omega
    rcases List.exists_mem_of_ne_nil _ hv_ne with ⟨opv, hopv⟩
    have hopv_s : opv ∈ ops_s := by
      have hm1 : opv ∈ (P_s.map ops).flatten := List.mem_flatten.mpr ⟨ops v, List.mem_map_of_mem (by rw [hPsv]; simp), hopv⟩
      exact Multiset.mem_coe.mp (hsort_p.1.symm ▸ Multiset.mem_coe.mpr hm1)
    have hm_le_opv : m ≤ s5OpDF opv := by
      by_contra hlt
      have hmem_gr : opv ∈ (gr.1 : Multiset S5Op) + (gr.2 : Multiset S5Op) := by
        rw [hGR_ms]; exact Multiset.mem_coe.mpr hopv_s
      rcases Multiset.mem_add.mp hmem_gr with h1 | h2
      · have hmem_lt : opv ∈ G_lt := List.mem_filter.mpr ⟨Multiset.mem_coe.mp h1, by simp; omega⟩
        have := List.length_pos_of_mem hmem_lt; omega
      · dsimp only [gr] at h2; rw [hR_eq] at h2; simp at h2; subst h2; dsimp only [m] at hlt; omega
    have hOv_ge : m ≤ O v := by rw [← hO_eq v]; exact le_trans hm_le_opv (List.le_sum_of_mem (List.mem_map_of_mem hopv))
    dsimp only [cost]; omega
  have hTie : 1 ≤ S_b.length → w_s = 0 →
      (S_b.length * (cost v - 1) + P_oth.length + O0_eff + W0 + (Dm - 2) ≤ C0 + P_s.length + r_s) ∨
      (O0_eff + (cost v - 1) + 2 * (Dm - 1) ≤ C0 + P_s.length + r_s) := by
    intro _ hws0
    by_cases hall : ∀ x ∈ S_b, cost v + 1 ≤ cost x
    · left
      have hSb_lb' : S_b.length * (cost v + 1) ≤ (S_b.map cost).sum := by
        simpa using list_length_mul_le_sum (L := S_b.map cost) (a := cost v + 1) (fun c hc => by
          rcases List.mem_map.mp hc with ⟨x, hx, rfl⟩; exact hall x hx)
      have h2 : S_b.length * (cost v - 1) + 2 * P_oth.length ≤ (P_oth.map cost).sum := by
        have hcv2 : 2 ≤ cost v := hPs_ge2 v (by rw [hPsv]; simp)
        have hmul_sub : S_b.length * (cost v - 1) + 2 * S_b.length = S_b.length * (cost v + 1) := by
          rw [mul_comm 2, ← Nat.mul_add]; congr 1; omega
        dsimp only [cost] at hPoth_cost_sp hSb_lb' hmul_sub ⊢
        clear * - hPoth_cost_sp hSa_lb hSb_lb' hPoth_len_sp hmul_sub; omega
      dsimp only [cost] at h2 ⊢; clear * - hH3_raw h2; omega
    · right
      push Not at hall; rcases hall with ⟨x, hx_mem, hx_lt⟩
      have hkx := hSb_k x hx_mem
      have hwu_v : W v + u_t v = 0 := by clear * - hv_wu_le hws0; omega
      have hx_ge := hkey_mono x v hkx
      have hx_eq : cost x = cost v := by omega
      have hwu_x : W x + u_t x = 0 := by
        dsimp only [cost] at hx_eq; rw [hx_eq, hwu_v] at hkx; simp at hkx; split_ifs at hkx with h
        · omega
        · omega
      have hOx_eq : O x = cost v - 1 := by dsimp only [cost] at hx_eq ⊢; clear * - hx_eq hwu_x hwu_v; omega
      have hSoth_ge : O x ≤ (ops_oth.map s5OpDF).sum := by
        rw [hops_oth_def]
        have hx_oth : x ∈ P_oth := by rw [hPoth_sp]; exact List.mem_append_right _ hx_mem
        clear * - hx_oth hO_eq
        induction P_oth with
        | nil => simp at hx_oth
        | cons a tl ih =>
          simp only [List.map_cons, List.flatten_cons, List.map_append, List.sum_append]
          rcases List.mem_cons.mp hx_oth with rfl | ht
          · rw [hO_eq]; omega
          · have := ih ht; omega
      clear * - hP_min hSoth_ge hOx_eq hws0; omega
  have hR_sum_m : ((s5Greedy1D s5OpDF hi_s ops_s 0).2.map s5OpDF).sum = s5OpDF m_op := by
    rw [hR_eq]; simp
  exact s5_box_ov_kR1_core (Dm := Dm) (hi0 := C0) (e := e) (r_s := r_s) (w_s := w_s) (W0 := W0) (n0 := n0)
    (O0_eff := O0_eff) (m := m) (kG_ge := G_ge.length) (kG_lt := G_lt.length)
    (G_sum := (gr.1.map s5OpDF).sum) (P_len := P_s.length) (P_oth := P_oth.length) (k := S_b.length)
    (cv := cost v) (p1b := p1b) (b2_bump := 2)
    hDm3 (by dsimp only [e, gr] at hGR_sum hG_le ⊢; clear * - hR_ok hR_sum_m hGR_sum hr_s_eq hG_le; omega)
    (by dsimp only [e, m, gr] at hm_gt_e ⊢; clear * - hm_gt_e hm_le_Dm; omega)
    (by dsimp only [e, gr] at hGR_sum hG_le ⊢; clear * - hR_ok hR_sum_m hGR_sum hr_s_eq hG_le; omega)
    (by
      rcases hwpos with h1 | hws0
      · exact Or.inl h1
      · right; refine ⟨hws0, ?_⟩
        have hwu_v : W v + u_t v = 0 := by clear * - hv_wu_le hws0; omega
        have hcv2 : 2 ≤ cost v := hPs_ge2 v (by rw [hPsv]; simp)
        have hOv_pos : 1 ≤ O v := by dsimp only [cost] at hcv2; omega
        have hv_ne : ops v ≠ [] := by intro h; have := hO_eq v; rw [h] at this; simp at this; omega
        rcases List.exists_mem_of_ne_nil _ hv_ne with ⟨opv, hopv⟩
        have hOv2 : 2 ≤ O v := by
          rw [← hO_eq v]; exact le_trans (hops_bd v opv hopv).1 (List.le_sum_of_mem (List.mem_map_of_mem hopv))
        dsimp only [cost]; omega)
    hC0_pos hp1b le_rfl
    (by dsimp only [e, m, gr] at hGR_sum hG_le ⊢; clear * - hGR_sum hr_s_eq hG_le; omega)
    (by dsimp only [e, m, gr] at hm_gt_e ⊢; clear * - hm_gt_e; omega)
    hm_le_Dm hm_gt_C0 (List.length_pos_of_ne_nil hPs_ne) hPs_len_ub
    (by clear * - hG_sum_sp hGge_lb hGlt_lb; omega)
    (fun h0 => by
      have hnil : G_ge = [] := List.eq_nil_of_length_eq_zero h0
      rw [hnil] at hG_sum_sp; simp at hG_sum_sp; clear * - hG_sum_sp hGlt_ub; omega)
    (fun hpos => by clear * - hGlt_lb hGlt_ub hpos; omega)
    hP_mul_1 hcv_eq1 hcv_lb_m (by dsimp only [cost]; clear * - hcv_ub; omega)
    (by clear * - hP_min; omega)
    (by dsimp only [e, gr] at hG_le ⊢; clear * - hhi_s_ub hG_le; omega)
    hM3_len (by rw [hPoth_len_sp]; omega) hG1 hG1_w hH3 hTie hW0_poth


private lemma s5_box_ov_greedy_core {M p q C0 Dm O0 u0 W0 n0 l_s l_oth p1b : ℕ}
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q)
    (hC0_pos : 1 ≤ C0) (hDm3 : 3 ≤ Dm) (hu0_ge : Dm - 2 ≤ u0) (hp1b : p1b ≤ 1)
    (O W u_t : Fin (M - 1) → ℕ) (ops : Fin (M - 1) → List S5Op)
    (hO_eq : ∀ u, ((ops u).map s5OpDF).sum = O u)
    (hops_bd : ∀ u, ∀ op ∈ ops u, 2 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (hO_ub : ∀ u, O u ≤ O0 + (u0 - (Dm - 2)) + Dm ∨
      (O u ≤ O0 + (u0 - (Dm - 2)) + Dm + 2 ∧ ∃ op ∈ ops u, s5OpDF op = 2))
    (P_s P_oth : List (Fin (M - 1)))
    (hPs_ge2 : ∀ u ∈ P_s, 2 ≤ 1 + O u + W u + u_t u)
    (hPoth_ge2 : ∀ u ∈ P_oth, 2 ≤ 1 + O u + W u + u_t u)
    (hPsl : P_s.length ≤ l_s) (hPothl : P_oth.length ≤ l_oth)
    (hPss : (P_s.map (fun u => 1 + O u + W u + u_t u)).sum ≤ C0 + l_s)
    (hPoths : (P_oth.map (fun u => 1 + O u + W u + u_t u)).sum ≤ C0 + l_oth)
    (hM3_len : 2 ≤ P_s.length + P_oth.length + n0)
    (hW_tot_ge : Dm ≤ W0 + (P_s.map (fun u => W u + u_t u)).sum + (P_oth.map (fun u => W u + u_t u)).sum)
    (hHi_eq : C0 + (l_s - P_s.length) + (l_oth - P_oth.length) =
      O0 + ((P_s.map ops).flatten.map s5OpDF).sum + ((P_oth.map ops).flatten.map s5OpDF).sum +
      (W0 + u0 + (P_s.map (fun u => W u + u_t u)).sum + (P_oth.map (fun u => W u + u_t u)).sum) + n0)
    (hhi_oth_ub : l_oth - P_oth.length ≤ C0 + P_s.length + n0)
    (hhi_s_ub : l_s - P_s.length ≤ C0 + P_oth.length + n0)
    (hp1_tight : p1b = 0 → l_oth = p - 1 ∧ l_s = q - 1)
    (htrace_raw : P_s ≠ [] → P_oth.length < l_oth →
      let cost : Fin (M - 1) → ℕ := fun u => 1 + O u + W u + u_t u
      let key : Fin (M - 1) → ℕ := fun u => 2 * cost u + (if W u + u_t u = 0 then 1 else 0)
      ∃ (v : Fin (M - 1)) (Ts S_a S_b : List (Fin (M - 1))),
        P_s = v :: Ts ∧ P_oth = S_a ++ S_b ∧
        (∀ x ∈ Ts, key v ≤ key x) ∧ (∀ x ∈ S_b, key v ≤ key x) ∧ (∀ x ∈ S_a, key x ≤ key v) ∧
        (C0 + l_oth - (P_oth.map cost).sum) + (S_a.map cost).sum + p1b ≤ (C0 + l_s - (P_s.map cost).sum) + cost v)
    (hov : l_s - P_s.length < ((s5SortBy s5OpDF ((P_s.map ops).flatten)).map s5OpDF).sum)
    (hwpos : 1 ≤ W0 + n0 + (P_s.map (fun u => W u + u_t u)).sum ∨
      (W0 = 0 ∧ n0 = 0 ∧ (P_s.map (fun u => W u + u_t u)).sum = 0 ∧
        2 ≤ (P_oth.filter (fun u => decide (1 ≤ W u + u_t u))).length))
    (hW0_poth : W0 = 0 → (P_s.map (fun u => W u + u_t u)).sum = 0 → 2 ≤ P_oth.length) :
    let hi_s := l_s - P_s.length
    let hi_oth := l_oth - P_oth.length
    let ops_s := s5SortBy s5OpDF ((P_s.map ops).flatten)
    let ops_oth := (P_oth.map ops).flatten
    ((ops_s.map s5OpDF).sum + (Dm - 1) ≤ C0 + hi_s ∨ (ops_oth.map s5OpDF).sum ≤ hi_oth) ∧
    ((s5Greedy1D s5OpDF hi_s ops_s 0).2.map s5OpDF).sum ≤ C0 := by
  intro hi_s hi_oth ops_s ops_oth
  let cost : Fin (M - 1) → ℕ := fun u => 1 + O u + W u + u_t u
  let key : Fin (M - 1) → ℕ := fun u => 2 * cost u + (if W u + u_t u = 0 then 1 else 0)
  have hkey_mono : ∀ a b, key a ≥ key b → cost a ≥ cost b := fun a b h => by
    dsimp only [key] at h; split_ifs at h <;> omega
  have hcost_sum_split : ∀ L : List (Fin (M - 1)),
      (L.map cost).sum = L.length + ((L.map ops).flatten.map s5OpDF).sum + (L.map (fun u => W u + u_t u)).sum := by
    intro L; induction L with
    | nil => simp
    | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, List.flatten_cons, List.map_append,
        List.sum_append, ih, hO_eq a]; dsimp only [cost]; omega
  have hsort_p := s5SortBy_props s5OpDF ((P_s.map ops).flatten)
  have hops_s_sum : (ops_s.map s5OpDF).sum = ((P_s.map ops).flatten.map s5OpDF).sum := by
    simpa [ops_s] using congrArg (fun m : Multiset S5Op => (m.map s5OpDF).sum) hsort_p.1
  have hops_s_bd : ∀ op ∈ ops_s, 2 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm := fun op hop => by
    have hm : op ∈ (P_s.map ops).flatten := Multiset.mem_coe.mp (hsort_p.1 ▸ Multiset.mem_coe.mpr hop)
    rcases List.mem_flatten.mp hm with ⟨L, hLm, hopL⟩; rcases List.mem_map.mp hLm with ⟨u, _, rfl⟩
    exact hops_bd u op hopL
  let w_s := (P_s.map (fun u => W u + u_t u)).sum
  let w_oth := (P_oth.map (fun u => W u + u_t u)).sum
  let O0_eff := O0 + (u0 - (Dm - 2))
  have hO0_eq : O0 + u0 = O0_eff + (Dm - 2) := by dsimp only [O0_eff]; clear * - hu0_ge; omega
  have hCap_tot : 2 * (Dm - 1) ≤ W0 + u0 + w_s + w_oth := by
    dsimp only [w_s, w_oth]; clear * - hW_tot_ge hu0_ge hDm3; omega
  have hHi_s_eq : C0 + hi_s + hi_oth = O0 + (ops_s.map s5OpDF).sum + (ops_oth.map s5OpDF).sum +
      (W0 + u0 + w_s + w_oth) + n0 := by
    rw [hops_s_sum]; exact hHi_eq
  have hPsc := hcost_sum_split P_s
  have hPothc := hcost_sum_split P_oth
  have hS_s_le : (ops_s.map s5OpDF).sum + w_s ≤ C0 + hi_s := by
    rw [hops_s_sum]; dsimp only [cost, hi_s, w_s] at hPsc ⊢; clear * - hPss hPsc hPsl; omega
  have hS_oth_le : (ops_oth.map s5OpDF).sum + w_oth ≤ C0 + hi_oth := by
    dsimp only [cost, hi_oth, w_oth, ops_oth] at hPothc ⊢; clear * - hPoths hPothc hPothl; omega
  have hOth_disj : (ops_s.map s5OpDF).sum + (Dm - 1) ≤ C0 + hi_s ∨ (ops_oth.map s5OpDF).sum ≤ hi_oth := by
    by_cases h1 : (ops_s.map s5OpDF).sum + (Dm - 1) ≤ C0 + hi_s
    · exact Or.inl h1
    · right; clear * - h1 hHi_s_eq hCap_tot hDm3; omega
  refine ⟨hOth_disj, ?_⟩
  by_cases hR_ok : ((s5Greedy1D s5OpDF hi_s ops_s 0).2.map s5OpDF).sum ≤ C0
  · exact hR_ok
  · exfalso
    have hR_gt_D : C0 + hi_s < (ops_s.map s5OpDF).sum + (Dm - 1) := by
      have hgr0 := s5Greedy1D_props s5OpDF hi_s ops_s 0 (Nat.zero_le _)
      have hR_ne0 : (s5Greedy1D s5OpDF hi_s ops_s 0).2 ≠ [] := by
        intro hnil; rw [hnil] at hR_ok; simp at hR_ok
      rcases List.exists_mem_of_ne_nil _ hR_ne0 with ⟨r0, hr0⟩
      have hr0_gt := hgr0.2.2 r0 hr0
      have hr0_in : r0 ∈ ops_s :=
        Multiset.mem_coe.mp (hgr0.1 ▸ Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hr0)))
      have hr0_le := (hops_s_bd r0 hr0_in).2
      have hGR0 : ((s5Greedy1D s5OpDF hi_s ops_s 0).1.map s5OpDF).sum +
          ((s5Greedy1D s5OpDF hi_s ops_s 0).2.map s5OpDF).sum = (ops_s.map s5OpDF).sum := by
        have h1 := congrArg (fun m : Multiset S5Op => (m.map s5OpDF).sum) hgr0.1
        simpa [Multiset.map_add, Multiset.sum_add] using h1
      clear * - hR_ok hr0_gt hr0_le hGR0 hDm3; omega
    let r_s := C0 + hi_s - ((ops_s.map s5OpDF).sum + w_s)
    let r_oth := C0 + hi_oth - ((ops_oth.map s5OpDF).sum + w_oth)
    have hr_s_eq : r_s + (ops_s.map s5OpDF).sum + w_s = C0 + hi_s := by
      dsimp only [r_s]; clear * - hS_s_le; omega
    have hr_oth_eq : r_oth = C0 + O0_eff + (Dm - 2) + W0 + n0 - r_s := by
      dsimp only [r_oth]; clear * - hHi_s_eq hr_s_eq hS_oth_le hO0_eq; omega
    have hPs_ne : P_s ≠ [] := by
      intro hnil; rw [hnil] at hops_s_sum; simp at hops_s_sum; dsimp only [ops_s] at hops_s_sum; clear * - hops_s_sum hov; omega
    have hhi_oth_pos : 1 ≤ hi_oth := by clear * - hR_gt_D hHi_s_eq hCap_tot hDm3; omega
    have hPoth_lt : P_oth.length < l_oth := by dsimp only [hi_oth] at hhi_oth_pos; clear * - hhi_oth_pos; omega
    rcases htrace_raw hPs_ne hPoth_lt with ⟨v, Ts, S_a, S_b, hPsv, hPoth_sp, hTs_k, hSb_k, _, hrm_raw⟩
    have hrm_ineq : r_oth + (S_a.map cost).sum + p1b ≤ r_s + cost v := by
      have hr1 : C0 + l_oth - (P_oth.map cost).sum = r_oth := by
        dsimp only [r_oth, hi_oth, w_oth, ops_oth, cost] at hPothc ⊢; clear * - hPothc hPothl hPoths; omega
      have hr2 : C0 + l_s - (P_s.map cost).sum = r_s := by
        dsimp only [r_s]; rw [hops_s_sum]; dsimp only [hi_s, w_s, cost] at hPsc ⊢; clear * - hPsc hPsl hPss; omega
      dsimp only [cost] at hr1 hr2 hrm_raw ⊢; clear * - hrm_raw hr1 hr2; omega
    have hSa_lb : 2 * S_a.length ≤ (S_a.map cost).sum := by
      simpa [Nat.mul_comm] using list_length_mul_le_sum (L := S_a.map cost) (a := 2) (fun c hc => by
        rcases List.mem_map.mp hc with ⟨x, hx, rfl⟩
        exact hPoth_ge2 x (by rw [hPoth_sp]; exact List.mem_append_left _ hx))
    have hSb_lb : S_b.length * cost v ≤ (S_b.map cost).sum := by
      simpa using list_length_mul_le_sum (L := S_b.map cost) (a := cost v) (fun c hc => by
        rcases List.mem_map.mp hc with ⟨x, hx, rfl⟩; exact hkey_mono x v (hSb_k x hx))
    have hPoth_len_sp : P_oth.length = S_a.length + S_b.length := by rw [hPoth_sp, List.length_append]
    have hPoth_cost_sp : (P_oth.map cost).sum = (S_a.map cost).sum + (S_b.map cost).sum := by
      rw [hPoth_sp, List.map_append, List.sum_append]
    have hG1 : C0 + O0_eff + (Dm - 2) + W0 + n0 + p1b + 2 * (P_oth.length - S_b.length) ≤ 2 * r_s + cost v := by
      clear * - hrm_ineq hr_oth_eq hSa_lb hPoth_len_sp; omega
    have hG1_w : S_b.length = 0 →
        C0 + O0_eff + (Dm - 2) + W0 + n0 + p1b + P_oth.length + (Dm - W0 - w_s) ≤ 2 * r_s + cost v := by
      intro hSb0
      have hSb_nil : S_b = [] := List.eq_nil_of_length_eq_zero hSb0
      have hSa_eq : S_a = P_oth := by rw [hPoth_sp, hSb_nil, List.append_nil]
      have hcost_po : P_oth.length + w_oth ≤ (S_a.map cost).sum := by
        rw [hSa_eq]; dsimp only [w_oth]; clear * - hPothc; omega
      have hw_oth_ge : Dm - W0 - w_s ≤ w_oth := by dsimp only [w_s, w_oth]; clear * - hW_tot_ge; omega
      clear * - hrm_ineq hr_oth_eq hcost_po hw_oth_ge; omega
    have hv_wu_le : W v + u_t v ≤ w_s := by dsimp only [w_s]; rw [hPsv]; simp
    have hcv_ub_kR1 : cost v ≤ 1 + O0_eff + Dm + w_s ∨
        (cost v ≤ 3 + O0_eff + Dm + w_s ∧ ∃ op ∈ ops_s, s5OpDF op = 2) := by
      rcases hO_ub v with h0 | ⟨h2, op2, hop2v, hop2_df⟩
      · left; dsimp only [cost, O0_eff]; clear * - h0 hv_wu_le; omega
      · right; refine ⟨by dsimp only [cost, O0_eff]; clear * - h2 hv_wu_le; omega, op2, ?_, hop2_df⟩
        have hm : op2 ∈ (P_s.map ops).flatten :=
          List.mem_flatten.mpr ⟨ops v, List.mem_map_of_mem (by rw [hPsv]; simp), hop2v⟩
        exact Multiset.mem_coe.mp (hsort_p.1.symm ▸ Multiset.mem_coe.mpr hm)
    have hP_min : O0_eff + (ops_oth.map s5OpDF).sum + 2 * (Dm - 1) ≤ C0 + P_s.length + r_s + w_s := by
      dsimp only [hi_oth, w_s, w_oth] at hHi_s_eq hhi_oth_ub hW_tot_ge ⊢
      clear * - hHi_s_eq hr_s_eq hhi_oth_ub hW_tot_ge hO0_eq hDm3; omega
    have hH3_raw : (P_oth.map cost).sum + O0_eff + W0 + (Dm - 2) ≤ C0 + P_s.length + P_oth.length + r_s := by
      have h1 : (P_oth.map cost).sum + r_oth = C0 + hi_oth + P_oth.length := by
        dsimp only [r_oth, w_oth, ops_oth] at hS_oth_le ⊢; clear * - hPothc hS_oth_le; omega
      dsimp only [hi_oth] at h1; clear * - h1 hr_oth_eq hhi_oth_ub; omega
    have hH3 : 1 ≤ S_b.length →
        S_b.length * (cost v - 2) + P_oth.length + O0_eff + W0 + (Dm - 2) ≤ C0 + P_s.length + r_s := by
      intro _
      have h2 : S_b.length * (cost v - 2) + 2 * P_oth.length ≤ (P_oth.map cost).sum := by
        have hcv2 : 2 ≤ cost v := hPs_ge2 v (by rw [hPsv]; simp)
        have hmul_sub : S_b.length * (cost v - 2) + 2 * S_b.length = S_b.length * cost v := by
          rw [mul_comm 2, ← Nat.mul_add, Nat.sub_add_cancel hcv2]
        clear * - hPoth_cost_sp hSa_lb hSb_lb hPoth_len_sp hmul_sub; omega
      clear * - hH3_raw h2; omega
    have hPs_all_ge : ∀ x ∈ P_s, cost v ≤ cost x := fun x hx => by
      rw [hPsv] at hx; rcases List.mem_cons.mp hx with rfl | hxt; exact le_rfl; exact hkey_mono x v (hTs_k x hxt)
    have hPs_mul_all : P_s.length * (cost v - 1) ≤ (ops_s.map s5OpDF).sum + w_s := by
      have hlb : P_s.length * cost v ≤ (P_s.map cost).sum := by
        simpa using list_length_mul_le_sum (L := P_s.map cost) (a := cost v) (fun c hc' => by
          rcases List.mem_map.mp hc' with ⟨x, hx, rfl⟩; exact hPs_all_ge x hx)
      have h1 : P_s.length * (cost v - 1) + P_s.length = P_s.length * cost v := by
        have hcv2 : 2 ≤ cost v := hPs_ge2 v (by rw [hPsv]; simp)
        rw [← Nat.mul_succ]; congr 1; omega
      rw [hops_s_sum]; dsimp only [w_s]; clear * - hPsc hlb h1; omega
    rcases s5_box_ov_kR1 (O0_eff := O0_eff) (W0 := W0) (n0 := n0) (p1b := p1b) ops_s hDm3 hC0_pos hp1b
        hops_s_bd hsort_p.2 hr_s_eq (cost v)
        (by clear * - hG1; omega) hcv_ub_kR1 with hok | ⟨m_op, hR_eq, hm_gt_C0, hm_le_Dm, hm_gt_e⟩ |
        ⟨he1, hrs0, hws0, hC0_3, hC0_5, hRsum_eq, hcv_ub2⟩ |
        ⟨hW00, hn00, hws0, hp10, he1, he_le, hrs_eq, hRsum_eq, hC0_eq, hcv_eq, hR_ne, hR_all_eq⟩
    · exact hR_ok hok
    · exact s5_box_ov_greedy_kR1 hDm3 hC0_pos hp1b
        O W u_t ops hO_eq hops_bd P_s P_oth Ts S_a S_b ops_s ops_oth v m_op
        hM3_len hPsv hPoth_sp hsort_p hops_s_bd hR_eq hm_gt_C0 hm_le_Dm hm_gt_e hR_ok hr_s_eq rfl rfl
        hPs_ge2 hPs_all_ge hSa_lb hSb_k hv_wu_le
        (by rcases hcv_ub_kR1 with h0 | ⟨h2, _⟩
            · dsimp only [cost] at h0; clear * - h0; omega
            · dsimp only [cost] at h2; clear * - h2; omega)
        hP_min hhi_s_ub hH3_raw hG1 hG1_w hH3
        (by rcases hwpos with h1 | ⟨_, _, hws0, _⟩; exact Or.inl h1; exact Or.inr hws0) hW0_poth
    · let gr := s5Greedy1D s5OpDF hi_s ops_s 0
      have hgr := s5Greedy1D_props s5OpDF hi_s ops_s 0 (Nat.zero_le _)
      have hGR_sum : (gr.1.map s5OpDF).sum + (gr.2.map s5OpDF).sum = (ops_s.map s5OpDF).sum := by
        have h1 := congrArg (fun ms : Multiset S5Op => (ms.map s5OpDF).sum) hgr.1
        simpa [Multiset.map_add, Multiset.sum_add, gr] using h1
      have hG_le : (gr.1.map s5OpDF).sum ≤ hi_s := by simpa [gr] using hgr.2.1
      exact s5_box_ov_e1_kR2_core (Dm := Dm) (hi0 := C0) (W0 := W0) (n0 := n0) (O0_eff := O0_eff)
        (G_sum := (gr.1.map s5OpDF).sum) (P_len := P_s.length) (P_oth := P_oth.length) (k := S_b.length)
        (cv := cost v) (p1b := p1b)
        hDm3 hC0_3 hC0_5 hp1b (List.length_pos_of_ne_nil hPs_ne) (by rw [hPoth_len_sp]; omega) hcv_ub2
        (fun _ => by dsimp only [gr] at hGR_sum hRsum_eq ⊢; clear * - hPs_mul_all hGR_sum hRsum_eq hws0; omega)
        (by dsimp only [gr, hi_s] at hG_le he1 ⊢; clear * - hhi_s_ub hG_le he1; omega)
        (by clear * - hG1 hrs0; omega)
        (fun hk0 => by have := hG1_w hk0; clear * - this hrs0 hws0; omega)
        (fun hk1 => by have := hH3 hk1; clear * - this hrs0; omega)
        (fun hW0 => hW0_poth hW0 hws0)
    · have h2wu_oth : 2 ≤ (P_oth.filter (fun u => decide (1 ≤ W u + u_t u))).length := by
        rcases hwpos with h1 | ⟨_, _, _, h2⟩
        · dsimp only [w_s] at hws0; clear * - h1 hW00 hn00 hws0; omega
        · exact h2
      rcases hp1_tight hp10 with ⟨hl_oth_eq, hl_s_eq⟩
      have hSa_nil : S_a = [] := by
        have h0 : P_oth.length - S_b.length = 0 := by
          clear * - hG1 hW00 hn00 hp10 he1 hrs_eq hC0_eq hcv_eq hDm3; omega
        exact List.eq_nil_of_length_eq_zero (by rw [hPoth_len_sp] at h0; clear * - h0; omega)
      have hSb_eq : S_b = P_oth := by rw [hPoth_sp, hSa_nil, List.nil_append]
      exact s5_box_ov_W0z_tight_contra hDm3 hp2 hpq hq3 O W u_t ops hO_eq P_s P_oth ops_s v
        hsort_p.2 hops_s_bd (hl_oth_eq ▸ hPothl) (hl_s_eq ▸ hPsl)
        (by dsimp only [hi_oth]; rw [hl_oth_eq]) (by dsimp only [hi_s]; rw [hl_s_eq])
        hS_oth_le hPothc
        (by dsimp only [r_oth, w_oth, ops_oth] at hr_oth_eq; clear * - hr_oth_eq hW00 hn00; omega)
        (fun x hx => hSb_k x (hSb_eq ▸ hx)) (by clear * - hv_wu_le hws0; omega)
        h2wu_oth hcv_eq (by dsimp only [hi_s]; clear * - hhi_s_ub hn00; omega)
        (by dsimp only [cost] at hPs_mul_all; clear * - hPs_mul_all hws0; omega) rfl he1 he_le hrs_eq hRsum_eq hC0_eq hR_ne hR_all_eq


private lemma s5_box_ov_greedy_universal {M p q t C0 Dm O0 u0 W0 n0 : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hC0 : C0 = t - M) (hDm3 : 3 ≤ Dm) (hu0_ge : Dm - 2 ≤ u0)
    (O W u_t : Fin (M - 1) → ℕ) (ops : Fin (M - 1) → List S5Op)
    (hO_eq : ∀ u, ((ops u).map s5OpDF).sum = O u)
    (hops_bd : ∀ u, ∀ op ∈ ops u, 2 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (hO_ub : ∀ u, O u ≤ O0 + (u0 - (Dm - 2)) + Dm ∨
      (O u ≤ O0 + (u0 - (Dm - 2)) + Dm + 2 ∧ ∃ op ∈ ops u, s5OpDF op = 2))
    (hCap0_ge : Dm + u0 ≤ W0 + u0 + ((List.finRange (M - 1)).map (fun u => W u + u_t u)).sum)
    (nt P1 P3 : List (Fin (M - 1)))
    (hnt_len : nt.length + n0 = M - 1)
    (hnt_ge2 : ∀ u ∈ nt, 2 ≤ 1 + O u + W u + u_t u)
    (hnt_sum : (nt.map (fun u => 1 + O u + W u + u_t u)).sum + n0 + (O0 + u0 + W0) =
      (p - 1) + (q - 1) + C0)
    (hnt_pw : List.Pairwise (fun a b =>
      2 * (1 + O a + W a + u_t a) + (if W a + u_t a = 0 then 1 else 0) ≥
      2 * (1 + O b + W b + u_t b) + (if W b + u_t b = 0 then 1 else 0)) nt)
    (hP_ms : (P1 : Multiset (Fin (M - 1))) + (P3 : Multiset (Fin (M - 1))) = (nt : Multiset (Fin (M - 1))))
    (hrun : s5TwoBinRun (fun u => 1 + O u + W u + u_t u) (p - 1) (C0 + p - 1) (q - 1) (C0 + q - 1)
      (fun Q1 Q3 _ => decide (C0 + q - 1 - (Q3.map (fun u => 1 + O u + W u + u_t u)).sum <
        C0 + p - 1 - (Q1.map (fun u => 1 + O u + W u + u_t u)).sum)) nt [] [] = some (P1, P3))
    (hW_tot_eq : (P1.map (fun u => W u + u_t u)).sum + (P3.map (fun u => W u + u_t u)).sum =
      ((List.finRange (M - 1)).map (fun u => W u + u_t u)).sum)
    (isP1 : Bool) :
    let P_s := if isP1 then P1 else P3
    let P_oth := if isP1 then P3 else P1
    let hi_s := if isP1 then p - 1 - P1.length else q - 1 - P3.length
    let hi_oth := if isP1 then q - 1 - P3.length else p - 1 - P1.length
    let w_s := (P_s.map (fun u => W u + u_t u)).sum
    let ops_s := s5SortBy s5OpDF ((P_s.map ops).flatten)
    let ops_oth := (P_oth.map ops).flatten
    hi_s < (ops_s.map s5OpDF).sum →
    (1 ≤ W0 + n0 + w_s ∨
      (W0 = 0 ∧ n0 = 0 ∧ w_s = 0 ∧ 2 ≤ (P_oth.filter (fun u => decide (1 ≤ W u + u_t u))).length)) →
    (W0 = 0 → w_s = 0 → 2 ≤ P_oth.length) →
    ((ops_s.map s5OpDF).sum + (Dm - 1) ≤ C0 + hi_s ∨ (ops_oth.map s5OpDF).sum ≤ hi_oth) ∧
    ((s5Greedy1D s5OpDF hi_s ops_s 0).2.map s5OpDF).sum ≤ C0 := by
  let cost : Fin (M - 1) → ℕ := fun u => 1 + O u + W u + u_t u
  let key : Fin (M - 1) → ℕ := fun u => 2 * cost u + (if W u + u_t u = 0 then 1 else 0)
  have hkey_mono : ∀ a b, key a ≥ key b → cost a ≥ cost b := fun a b h => by
    dsimp only [key] at h; split_ifs at h <;> omega
  have hsound := (s5TwoBinRun_sound cost (p - 1) (C0 + p - 1) (q - 1) (C0 + q - 1) _ nt [] []
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)).1 P1 P3 hrun
  rcases hsound with ⟨_, hP1l, hP1s, hP3l, hP3s⟩
  have hP_len_sum : P1.length + P3.length + n0 = M - 1 := by
    have := congrArg Multiset.card hP_ms; simp at this; clear * - this hnt_len; omega
  have hcost_sum_split : ∀ L : List (Fin (M - 1)),
      (L.map cost).sum = L.length + ((L.map ops).flatten.map s5OpDF).sum + (L.map (fun u => W u + u_t u)).sum := by
    intro L; induction L with
    | nil => simp
    | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, List.flatten_cons, List.map_append,
        List.sum_append, ih, hO_eq a]; dsimp only [cost]; omega
  have hsum_P13 : (P1.map cost).sum + (P3.map cost).sum = (nt.map cost).sum := by
    simpa [Multiset.map_add, Multiset.sum_add] using congrArg (fun m : Multiset (Fin (M - 1)) => (m.map cost).sum) hP_ms
  have hP1c := hcost_sum_split P1; have hP3c := hcost_sum_split P3
  have hC0_pos : 1 ≤ C0 := by clear * - hMt1 hC0; omega
  have hHi_eq : C0 + (p - 1 - P1.length) + (q - 1 - P3.length) =
      O0 + ((P1.map ops).flatten.map s5OpDF).sum + ((P3.map ops).flatten.map s5OpDF).sum +
      (W0 + u0 + (P1.map (fun u => W u + u_t u)).sum + (P3.map (fun u => W u + u_t u)).sum) + n0 := by
    dsimp only [cost] at hsum_P13 hP1c hP3c
    clear * - hsum_P13 hnt_sum hP1c hP3c hP1l hP3l; omega
  have hP1_ge2 : ∀ u ∈ P1, 2 ≤ cost u := fun u hu =>
    hnt_ge2 u (Multiset.mem_coe.mp (hP_ms ▸ Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr hu))))
  have hP3_ge2 : ∀ u ∈ P3, 2 ≤ cost u := fun u hu =>
    hnt_ge2 u (Multiset.mem_coe.mp (hP_ms ▸ Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hu))))
  rcases s5_box_room_trace_aux cost key hkey_mono nt [] [] P1 P3 hnt_pw
    (fun _ h => by simp at h) (fun _ h => by simp at h)
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) hrun with
    ⟨R1, R3, hR1e, hR3e, _, _, htr1, htr3⟩
  simp only [List.append_nil] at hR1e hR3e
  dsimp only [cost] at hP1s hP3s
  cases isP1
  · dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]
    intro hov hwpos hW0_poth
    exact s5_box_ov_greedy_core hp2 hpq hq3 hC0_pos hDm3 hu0_ge (Nat.zero_le 1)
      O W u_t ops hO_eq hops_bd hO_ub P3 P1 hP3_ge2 hP1_ge2 hP3l hP1l
      (by clear * - hP3s hq3 hC0_pos; omega) (by clear * - hP1s hp2 hC0_pos; omega)
      (by clear * - hP_len_sum hM3; omega) (by clear * - hCap0_ge hW_tot_eq; omega)
      (by clear * - hHi_eq; omega)
      (by clear * - hP_len_sum hpq hqt hC0 hM3 hp2 hq3; omega)
      (by clear * - hP_len_sum hpq hqt hC0 hM3 hp2 hq3; omega)
      (fun _ => ⟨rfl, rfl⟩)
      (fun hne hlt => by
        rcases htr3 (by rw [← hR3e]; exact hne) with ⟨v, T3, S1a, S1b, h3e, h1e, hT3, hS1b, hS1a, hrm⟩
        exact ⟨v, T3, S1a, S1b, h3e, h1e, hT3, hS1b, hS1a,
          by have := hrm hlt; dsimp only [cost] at this; dsimp only; clear * - this hp2 hq3 hC0_pos; omega⟩)
      hov hwpos hW0_poth
  · dsimp only; simp only [↓reduceIte]
    intro hov hwpos hW0_poth
    exact s5_box_ov_greedy_core hp2 hpq hq3 hC0_pos hDm3 hu0_ge le_rfl
      O W u_t ops hO_eq hops_bd hO_ub P1 P3 hP1_ge2 hP3_ge2 hP1l hP3l
      (by clear * - hP1s hp2 hC0_pos; omega) (by clear * - hP3s hq3 hC0_pos; omega)
      (by clear * - hP_len_sum hM3; omega) (by clear * - hCap0_ge hW_tot_eq; omega)
      hHi_eq
      (by clear * - hP_len_sum hpq hqt hC0 hM3 hp2 hq3; omega)
      (by clear * - hP_len_sum hpq hqt hC0 hM3 hp2 hq3; omega)
      (fun h0 => by exfalso; clear * - h0; omega)
      (fun hne hlt => by
        rcases htr1 (by rw [← hR1e]; exact hne) with ⟨v, T1, S3a, S3b, h1e, h3e, hT1, hS3b, hS3a, hrm⟩
        exact ⟨v, T1, S3a, S3b, h1e, h3e, hT1, hS3b, hS3a,
          by have := hrm hlt; dsimp only [cost] at this; dsimp only; clear * - this hp2 hq3 hC0_pos; omega⟩)
      hov hwpos hW0_poth


private def s5TakeUntilSumLe {α : Type*} (cost : α → ℕ) (cap_rem : ℕ) :
    List α → List α × List α
  | [] => ([], [])
  | x :: rest =>
    if (rest.map cost).sum ≤ cap_rem then ([x], rest)
    else
      let (pop, rem) := s5TakeUntilSumLe cost cap_rem rest
      (x :: pop, rem)


private lemma s5TakeUntilSumLe_props {α : Type*} (cost : α → ℕ) (cap_rem : ℕ) :
    ∀ L : List α, L ≠ [] →
      let (pop, rem) := s5TakeUntilSumLe cost cap_rem L
      pop ++ rem = L ∧ pop ≠ [] ∧ (rem.map cost).sum ≤ cap_rem ∧
      (∀ (init : List α) (xk : α), pop = init ++ [xk] →
        init ≠ [] → cap_rem < (rem.map cost).sum + cost xk) := by
  intro L
  induction L with
  | nil => intro h; exact (h rfl).elim
  | cons x rest ih =>
    intro _
    simp only [s5TakeUntilSumLe]
    split_ifs with hle
    · refine ⟨rfl, by simp, hle, fun init xk heq hne => ?_⟩
      exfalso; have hlen := congrArg List.length heq; simp at hlen
      exact hne hlen
    · have hrest_ne : rest ≠ [] := by intro h; rw [h] at hle; simp at hle
      have hih := ih hrest_ne
      generalize s5TakeUntilSumLe cost cap_rem rest = pr at hih ⊢
      rcases pr with ⟨pop, rem⟩
      rcases hih with ⟨happ, hpop_ne, hrem_le, hmin⟩
      refine ⟨by simp [happ], by simp, hrem_le, fun init xk heq hne => ?_⟩
      cases init with
      | nil => exact (hne rfl).elim
      | cons a init' =>
        simp only [List.cons_append, List.cons.injEq] at heq
        rcases heq with ⟨rfl, htail⟩
        by_cases hi' : init' = []
        · subst hi'; simp only [List.nil_append] at htail
          have hrem_eq : rest = xk :: rem := by rw [← happ, htail]; simp
          have hsum_eq : (rest.map cost).sum = cost xk + (rem.map cost).sum := by rw [hrem_eq]; simp
          dsimp only; clear * - hle hsum_eq; omega
        · exact hmin init' xk htail hi'


private lemma s5_tag_perm {A B : List S5Op} (plB : List (S5Op × Fin 3))
    (hAB : A.Perm B) (hB : plB.map Prod.fst = B) :
    ∃ plA : List (S5Op × Fin 3),
      plA.map Prod.fst = A ∧ (plA : Multiset (S5Op × Fin 3)) = (plB : Multiset (S5Op × Fin 3)) := by
  induction hAB generalizing plB with
  | nil => exact ⟨[], by simp, by cases plB <;> simp at hB ⊢⟩
  | cons x _ ih =>
    cases plB with
    | nil => simp at hB
    | cons p r =>
      simp only [List.map_cons, List.cons.injEq] at hB
      rcases ih r hB.2 with ⟨plA, hAf, hAm⟩
      exact ⟨(x, p.2) :: plA, by simp [hAf],
        by rw [← hB.1]; simpa [Multiset.cons_coe] using congrArg (p ::ₘ ·) hAm⟩
  | swap x y l =>
    cases plB with
    | nil => simp at hB
    | cons p1 r1 =>
      cases r1 with
      | nil => simp at hB
      | cons p2 r2 =>
        simp only [List.map_cons, List.cons.injEq] at hB
        refine ⟨p2 :: p1 :: r2, by simp [hB.1, hB.2.1, hB.2.2], ?_⟩
        simp only [← Multiset.cons_coe]; exact Multiset.cons_swap p2 p1 _
  | trans _ _ ih1 ih2 =>
    rcases ih2 plB hB with ⟨plM, hMf, hMm⟩
    rcases ih1 plM hMf with ⟨plA, hAf, hAm⟩
    exact ⟨plA, hAf, hAm.trans hMm⟩


private lemma s5_box_W0z_kfor1_swap {M C0 Dm O0 u0 l_em l_fu s_em s_fu hi_em hi_fu R_sum : ℕ}
    (hDm3 : 3 ≤ Dm) (hu0_eq : u0 = Dm - 2) (hC0_ge_Dm : Dm ≤ C0)
    (hs_em : s_em = C0 + l_em) (hs_fu : s_fu = C0 + l_fu)
    (O wu : Fin (M - 1) → ℕ) (ops : Fin (M - 1) → List S5Op)
    (hO_eq : ∀ u, ((ops u).map s5OpDF).sum = O u)
    (hops_bd : ∀ u, ∀ op ∈ ops u, 2 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (P_em P_fu nt : List (Fin (M - 1))) (v : Fin (M - 1))
    (hP_ms : (P_em : Multiset (Fin (M - 1))) + (P_fu : Multiset (Fin (M - 1))) = (nt : Multiset (Fin (M - 1))))
    (hlem_le : P_em.length ≤ l_em) (hlfu_le : P_fu.length ≤ l_fu)
    (hhi_em : hi_em = l_em - P_em.length) (hhi_fu : hi_fu = l_fu - P_fu.length)
    (hsem_le : (P_em.map (fun u => 1 + O u + wu u)).sum ≤ s_em)
    (hsfu_le : (P_fu.map (fun u => 1 + O u + wu u)).sum ≤ s_fu)
    (hl_ub : l_fu ≤ C0 + P_em.length + P_fu.length)
    (hem_hi_gt : u0 < hi_em) (hv_mem : v ∈ P_fu) (hv_wu1 : 1 ≤ wu v)
    (hP_fu_er_wu : 1 ≤ ((P_fu.erase v).map wu).sum)
    (hP_em_wu0 : ∀ u ∈ P_em, wu u = 0)
    (hP_em_ge3 : ∀ x ∈ P_em, 3 ≤ 1 + O x + wu x)
    (hno2_em : ∀ x ∈ P_em, O x ≤ O0 + Dm)
    (hP_fu_2cost : 2 * (1 + O v + wu v) + 2 * (P_fu.length - 2) ≤ (P_fu.map (fun u => 1 + O u + wu u)).sum)
    (hcv_le_sem : 1 + O v + wu v ≤ s_em)
    (hw_fu_ge : Dm ≤ (P_fu.map wu).sum)
    (hHi_eq : C0 + hi_em + hi_fu = O0 + (P_em.map O).sum + (P_fu.map O).sum + (u0 + (P_fu.map wu).sum))
    (hSem_eq : (P_em.map O).sum = hi_em - (Dm - 1) + R_sum)
    (hR_ge_Dm : Dm ≤ R_sum) (hR_le_C0 : R_sum ≤ C0)
    (hnmove : ¬ ((P_em.map (fun u => 1 + O u + wu u)).sum + (1 + O v + wu v) ≤ s_em ∧ R_sum + O v ≤ C0)) :
    ∃ (nP_em nP_fu : List (Fin (M - 1))),
      (nP_em : Multiset (Fin (M - 1))) + (nP_fu : Multiset (Fin (M - 1))) = (nt : Multiset (Fin (M - 1))) ∧
      nP_em.length ≤ l_em ∧ (nP_em.map (fun u => 1 + O u + wu u)).sum ≤ s_em ∧
      nP_fu.length ≤ l_fu ∧ (nP_fu.map (fun u => 1 + O u + wu u)).sum ≤ s_fu ∧
      1 ≤ (nP_em.map wu).sum ∧ 1 ≤ (nP_fu.map wu).sum ∧
      ((nP_em.map ops).flatten.map s5OpDF).sum + (Dm - 1) ≤ C0 + (l_em - nP_em.length) ∧
      ((nP_fu.map ops).flatten.map s5OpDF).sum + (Dm - 1) ≤ C0 + (l_fu - nP_fu.length) := by
  let cost : Fin (M - 1) → ℕ := fun u => 1 + O u + wu u
  change (P_em.map cost).sum ≤ s_em at hsem_le
  change (P_fu.map cost).sum ≤ s_fu at hsfu_le
  change ∀ x ∈ P_em, 3 ≤ cost x at hP_em_ge3
  change 2 * cost v + 2 * (P_fu.length - 2) ≤ (P_fu.map cost).sum at hP_fu_2cost
  change cost v ≤ s_em at hcv_le_sem
  change ¬ ((P_em.map cost).sum + cost v ≤ s_em ∧ R_sum + O v ≤ C0) at hnmove
  have hflat_eq : ∀ L : List (Fin (M - 1)), ((L.map ops).flatten.map s5OpDF).sum = (L.map O).sum := by
    intro L; induction L with
    | nil => simp
    | cons a r ih => simp only [List.map_cons, List.flatten_cons, List.map_append, List.sum_append, List.sum_cons, ih, hO_eq a]
  have hcost_split : ∀ L : List (Fin (M - 1)), (L.map cost).sum = L.length + (L.map O).sum + (L.map wu).sum := by
    intro L; induction L with | nil => simp | cons a r ih => simp [cost, ih]; clear * -; omega
  have hms_er : (v ::ₘ ((P_fu.erase v : List (Fin (M - 1))) : Multiset (Fin (M - 1)))) = (P_fu : Multiset (Fin (M - 1))) :=
    Multiset.cons_erase (Multiset.mem_coe.mpr hv_mem)
  have hcf_er : ((P_fu.erase v).map cost).sum + cost v = (P_fu.map cost).sum := by
    simpa [add_comm] using congrArg (fun m : Multiset (Fin (M - 1)) => (m.map cost).sum) hms_er
  have hlf_er : (P_fu.erase v).length + 1 = P_fu.length := by
    have := congrArg Multiset.card hms_er; simp at this; clear * - this; omega
  have hSf_er : ((P_fu.erase v).map O).sum + O v = (P_fu.map O).sum := by
    simpa [add_comm] using congrArg (fun m : Multiset (Fin (M - 1)) => (m.map O).sum) hms_er
  have hPem_ne : P_em ≠ [] := by
    intro hnil; rw [hnil] at hSem_eq; simp at hSem_eq; clear * - hSem_eq hR_ge_Dm hDm3; omega
  let P_em_s := s5SortBy cost P_em
  have hPem_sp := s5SortBy_props cost P_em
  have hPem_s_ne : P_em_s ≠ [] := by
    intro hnil; have := congrArg Multiset.card hPem_sp.1
    change (P_em_s : Multiset (Fin (M - 1))).card = (P_em : Multiset (Fin (M - 1))).card at this
    rw [hnil] at this; simp at this
    exact hPem_ne (List.eq_nil_of_length_eq_zero this.symm)
  let cap_rem := min (s_em - cost v) ((P_em.map cost).sum + (C0 - R_sum) - (O v + 1))
  rcases s5TakeUntilSumLe_props cost cap_rem P_em_s hPem_s_ne with ⟨hpop_app, hpop_ne, hrem_le, hpop_min⟩
  let popped := (s5TakeUntilSumLe cost cap_rem P_em_s).1
  let rem_em := (s5TakeUntilSumLe cost cap_rem P_em_s).2
  change popped ++ rem_em = P_em_s at hpop_app
  change popped ≠ [] at hpop_ne
  change (rem_em.map cost).sum ≤ cap_rem at hrem_le
  change ∀ init xk, popped = init ++ [xk] → init ≠ [] → cap_rem < (rem_em.map cost).sum + cost xk at hpop_min
  have hpop_pos : 1 ≤ popped.length := List.length_pos_of_ne_nil hpop_ne
  let nP_em := v :: rem_em
  let nP_fu := popped ++ P_fu.erase v
  have hPem_split_ms : (popped : Multiset (Fin (M - 1))) + (rem_em : Multiset (Fin (M - 1))) = (P_em : Multiset (Fin (M - 1))) := by
    rw [Multiset.coe_add, hpop_app]; exact hPem_sp.1
  have hnms : (nP_em : Multiset (Fin (M - 1))) + (nP_fu : Multiset (Fin (M - 1))) = (nt : Multiset (Fin (M - 1))) := by
    rw [← hP_ms, ← hPem_split_ms, ← hms_er]; dsimp only [nP_em, nP_fu]
    rw [← Multiset.cons_coe, ← Multiset.coe_add, Multiset.cons_add, Multiset.add_cons]; congr 1; abel
  have hpop_len_eq : popped.length + rem_em.length = P_em.length := by
    have := congrArg Multiset.card hPem_split_ms; simp at this; clear * - this; omega
  have hpop_cost_eq : (popped.map cost).sum + (rem_em.map cost).sum = (P_em.map cost).sum := by
    simpa [Multiset.map_add, Multiset.sum_add] using congrArg (fun m : Multiset (Fin (M - 1)) => (m.map cost).sum) hPem_split_ms
  have hpop_O_eq : (popped.map O).sum + (rem_em.map O).sum = (P_em.map O).sum := by
    simpa [Multiset.map_add, Multiset.sum_add] using congrArg (fun m : Multiset (Fin (M - 1)) => (m.map O).sum) hPem_split_ms
  have hpop_c_to_O : ∀ L : List (Fin (M - 1)), (∀ x ∈ L, x ∈ P_em) → (L.map cost).sum = L.length + (L.map O).sum := by
    intro L hL; induction L with | nil => simp | cons a r ih =>
      have hw0 := hP_em_wu0 a (hL a (by simp))
      have ihr := ih (fun y hy => hL y (List.mem_cons_of_mem a hy))
      simp only [List.map_cons, List.sum_cons, List.length_cons, ihr]; clear * - hw0; dsimp only [cost]; omega
  have hpop_sub : ∀ x ∈ popped, x ∈ P_em := fun x hx =>
    Multiset.mem_coe.mp (hPem_split_ms ▸ Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr hx)))
  have hrem_sub : ∀ x ∈ rem_em, x ∈ P_em := fun x hx =>
    Multiset.mem_coe.mp (hPem_split_ms ▸ Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hx)))
  have hpop_co := hpop_c_to_O popped hpop_sub
  have hPem_co := hpop_c_to_O P_em (fun _ h => h)
  have hcap_rem_cond2 : O v + 1 ≤ (P_em.map cost).sum + (C0 - R_sum) := by
    have h1 : (P_em.map cost).sum + (C0 - R_sum) = C0 + l_em - (Dm - 1) := by
      clear * - hPem_co hSem_eq hR_le_C0 hlem_le hem_hi_gt hu0_eq hDm3 hhi_em; omega
    by_contra hgt
    have hOv_ge : C0 + l_em - Dm + 1 ≤ O v := by clear * - hgt h1 hC0_ge_Dm hDm3; omega
    have hcv_ge : C0 + l_em - Dm + 3 ≤ cost v := by clear * - hOv_ge hv_wu1; dsimp only [cost]; omega
    have h2 : 2 * (C0 + l_em - Dm + 3) + 2 * (P_fu.length - 2) ≤ C0 + l_fu := by
      clear * - hcv_ge hP_fu_2cost hsfu_le hs_fu; omega
    have h3 : P_em.length + (Dm - 1) ≤ l_em := by clear * - hem_hi_gt hu0_eq hDm3 hlem_le hhi_em; omega
    clear * - h2 h3 hl_ub hDm3; omega
  have hrem_le1 : (rem_em.map cost).sum + cost v ≤ s_em := by
    dsimp only [cap_rem] at hrem_le; clear * - hrem_le hcv_le_sem; omega
  have hrem_le2 : R_sum + O v + 1 ≤ C0 + (popped.map cost).sum := by
    clear * - hrem_le hpop_cost_eq hcap_rem_cond2 hR_le_C0; dsimp only [cap_rem] at hrem_le; omega
  have hlast_split : ∃ (init : List (Fin (M - 1))) (xk : Fin (M - 1)), popped = init ++ [xk] := by
    cases hrev : popped.reverse with
    | nil => exfalso; exact hpop_ne (List.reverse_eq_nil_iff.mp hrev)
    | cons xk rt => exact ⟨rt.reverse, xk, by simpa using congrArg List.reverse hrev⟩
  rcases hlast_split with ⟨init, xk, hpop_eq⟩
  have hxk_mem : xk ∈ P_em := hpop_sub xk (by rw [hpop_eq]; simp)
  have hxk_def : cost xk = 1 + O xk := by
    have hw0 := hP_em_wu0 xk hxk_mem; clear * - hw0; dsimp only [cost]; omega
  have hxk_ub : cost xk ≤ 1 + O0 + Dm := by
    have h1 := hno2_em xk hxk_mem; clear * - h1 hxk_def; omega
  let r_em := s_em - (P_em.map cost).sum
  let r_fu := s_fu - (P_fu.map cost).sum
  have hr_em_val : r_em = C0 + (Dm - 1) - R_sum := by
    clear * - hPem_co hSem_eq hR_le_C0 hlem_le hsem_le hem_hi_gt hu0_eq hDm3 hs_em hhi_em; dsimp only [r_em]; omega
  have hr_fu_val : r_fu = O0 + R_sum - 1 := by
    have hcf := hcost_split P_fu
    dsimp only [r_fu]
    clear * - hHi_eq hSem_eq hcf hsfu_le hlfu_le hR_ge_Dm hu0_eq hem_hi_gt hDm3 hs_fu hhi_fu; omega
  have hC0_fu_eq : C0 + hi_fu + 1 = O0 + R_sum + (P_fu.map O).sum + (P_fu.map wu).sum := by
    clear * - hHi_eq hSem_eq hu0_eq hem_hi_gt hDm3; omega
  have hP_fu_ge2 : 2 ≤ P_fu.length := by
    have hne : P_fu.erase v ≠ [] := by intro h; rw [h] at hP_fu_er_wu; simp at hP_fu_er_wu
    have := List.length_pos_of_ne_nil hne; clear * - this hlf_er; omega
  have hinit_sum_ub : (popped.map cost).sum ≤ cost v + r_fu ∧
      (popped.map O).sum + (P_fu.map O).sum + (popped.length - 1) + (Dm - 1) ≤ O v + C0 + hi_fu ∧
      popped.length - 1 ≤ hi_fu := by
    by_cases hinit0 : init = []
    · subst hinit0; simp only [List.nil_append] at hpop_eq
      have hpl1 : popped.length = 1 := by simp [hpop_eq]
      have hpc1 : (popped.map cost).sum = cost xk := by simp [hpop_eq]
      have hpO1 : (popped.map O).sum = O xk := by simp [hpop_eq]
      have hcv_lb : r_em + 1 ≤ cost v ∨ C0 + 1 ≤ R_sum + O v := by
        by_contra hnot; push Not at hnot
        exact hnmove ⟨by clear * - hnot hsem_le; dsimp only [r_em] at hnot; omega, by clear * - hnot; omega⟩
      have h1 : cost xk ≤ cost v + r_fu := by
        rcases hcv_lb with h1' | h2'
        · clear * - h1' hr_em_val hr_fu_val hxk_ub hC0_ge_Dm hDm3; omega
        · have hOv2 : 2 ≤ O v := by
            have hpos : 1 ≤ O v := by clear * - h2' hR_le_C0; omega
            have hne : ops v ≠ [] := by intro h; have h0 := hO_eq v; rw [h] at h0; simp at h0; clear * - hpos h0; omega
            rcases List.exists_mem_of_ne_nil _ hne with ⟨opv, hopv⟩
            rw [← hO_eq v]; exact le_trans (hops_bd v opv hopv).1 (List.le_sum_of_mem (List.mem_map_of_mem hopv))
          have hcv_def : cost v = 1 + O v + wu v := rfl
          clear * - h2' hOv2 hcv_def hv_wu1 hr_fu_val hxk_ub hC0_ge_Dm hR_ge_Dm hDm3; omega
      refine ⟨by rw [hpc1]; exact h1, ?_, by rw [hpl1]; clear * -; omega⟩
      rw [hpO1, hpl1]; have hOxk := hno2_em xk hxk_mem
      clear * - hOxk hC0_fu_eq hw_fu_ge hR_ge_Dm hDm3; omega
    · have hmin_gt := hpop_min init xk hpop_eq hinit0
      have hpop_init_sum : (popped.map cost).sum = (init.map cost).sum + cost xk := by
        rw [hpop_eq, List.map_append, List.sum_append]; simp
      have hinit_len : init.length = popped.length - 1 := by rw [hpop_eq]; simp
      have hinit_ge3 : 3 * init.length ≤ (init.map cost).sum := by
        simpa [Nat.mul_comm] using list_length_mul_le_sum (L := init.map cost) (a := 3) (fun c hc => by
          rcases List.mem_map.mp hc with ⟨y, hy, rfl⟩
          exact hP_em_ge3 y (hpop_sub y (by rw [hpop_eq]; exact List.mem_append_left _ hy)))
      have h2cv_fu : 2 * cost v + O0 + R_sum ≤ C0 + hi_fu + 3 := by
        have hcf := hcost_split P_fu
        clear * - hcf hP_fu_2cost hC0_fu_eq hP_fu_ge2; omega
      have hbranch : (init.map cost).sum + 1 + r_em ≤ cost v ∨
          (init.map cost).sum + 1 + (C0 - R_sum) ≤ O v + 1 := by
        clear * - hmin_gt hpop_cost_eq hpop_init_sum hcv_le_sem hcap_rem_cond2 hsem_le hR_le_C0
        dsimp only [cap_rem, r_em] at hmin_gt ⊢; omega
      rcases hbranch with hb1 | hb2
      · refine ⟨by clear * - hb1 hpop_init_sum hr_em_val hr_fu_val hxk_ub hC0_ge_Dm hDm3; omega, ?_, ?_⟩
        · have hcv_def : cost v = 1 + O v + wu v := rfl
          have hOxk := hno2_em xk hxk_mem
          have hw_rem : wu v + 1 ≤ (P_fu.map wu).sum := by
            have h1 := congrArg (fun m : Multiset (Fin (M - 1)) => (m.map wu).sum) hms_er
            simp at h1; clear * - h1 hP_fu_er_wu; omega
          clear * - hb1 hpop_init_sum hpop_co hcv_def hxk_def hpop_pos hOxk hr_em_val hR_le_C0 hC0_fu_eq hw_rem hC0_ge_Dm hDm3; omega
        · clear * - hinit_ge3 hinit_len hb1 hr_em_val h2cv_fu hR_le_C0 hDm3; omega
      · have hC0_ge_2Dm : 2 * Dm ≤ C0 ∨ (popped.map cost).sum ≤ cost v + r_fu := by
          by_cases hkr2 : 2 * Dm ≤ R_sum
          · exact Or.inl (le_trans hkr2 hR_le_C0)
          · right; have hcv_def : cost v = 1 + O v + wu v := rfl
            clear * - hb2 hpop_init_sum hcv_def hv_wu1 hr_fu_val hxk_ub hR_le_C0 hC0_ge_Dm hDm3 hkr2; omega
        have h1 : (popped.map cost).sum ≤ cost v + r_fu := by
          rcases hC0_ge_2Dm with h2Dm | hok
          · have hcv_def : cost v = 1 + O v + wu v := rfl
            clear * - hb2 hpop_init_sum hcv_def hv_wu1 hr_fu_val hxk_ub hR_le_C0 h2Dm hDm3; omega
          · exact hok
        have h2 : (popped.map O).sum + (P_fu.map O).sum + (popped.length - 1) + (Dm - 1) ≤ O v + C0 + hi_fu := by
          have hOxk := hno2_em xk hxk_mem
          clear * - hb2 hpop_init_sum hpop_co hxk_def hpop_pos hOxk hR_le_C0 hC0_fu_eq hw_fu_ge hC0_ge_Dm hDm3; omega
        have h3 : popped.length - 1 ≤ hi_fu := by
          have hcv_def : cost v = 1 + O v + wu v := rfl
          clear * - hinit_ge3 hinit_len hb2 hcv_def hv_wu1 h2cv_fu hR_le_C0; omega
        exact ⟨h1, h2, h3⟩
  have hwu0_of_sub : ∀ L : List (Fin (M - 1)), (∀ x ∈ L, x ∈ P_em) → (L.map wu).sum = 0 := fun L hL => by
    induction L with | nil => simp | cons a r ih =>
      simp [hP_em_wu0 a (hL a (by simp)), ih (fun y hy => hL y (List.mem_cons_of_mem a hy))]
  have hpop_wu0 : (popped.map wu).sum = 0 := hwu0_of_sub popped hpop_sub
  have hrem_wu0 : (rem_em.map wu).sum = 0 := hwu0_of_sub rem_em hrem_sub
  refine ⟨nP_em, nP_fu, hnms, ?_, ?_, ?_, ?_, by simp [nP_em, hrem_wu0]; exact hv_wu1,
    by simp [nP_fu, hpop_wu0]; exact hP_fu_er_wu, ?_, ?_⟩
  · clear * - hpop_len_eq hlem_le hpop_pos; dsimp only [nP_em]; simp; omega
  · simp only [nP_em, List.map_cons, List.sum_cons]; clear * - hrem_le1; dsimp only [cost] at hrem_le1; omega
  · simp only [nP_fu, List.length_append]; clear * - hlf_er hlfu_le hinit_sum_ub hhi_fu; omega
  · simp only [nP_fu, List.map_append, List.sum_append]
    dsimp only [cost, r_fu] at hcf_er hsfu_le hinit_sum_ub ⊢
    clear * - hcf_er hsfu_le hinit_sum_ub; omega
  · rw [hflat_eq]; simp only [nP_em, List.map_cons, List.sum_cons, List.length_cons]
    clear * - hrem_le2 hpop_co hpop_O_eq hSem_eq hpop_len_eq hlem_le hDm3 hem_hi_gt hu0_eq hpop_pos hhi_em; omega
  · rw [hflat_eq]; simp only [nP_fu, List.map_append, List.sum_append, List.length_append]
    clear * - hSf_er hlf_er hlfu_le hinit_sum_ub hhi_fu hDm3 hpop_pos; omega


private lemma s5_box_W0z_finish_core {M p q t C0 Dm O0 u0 : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hq3 : 3 ≤ q)
    (hMt1 : M + 1 ≤ t) (hMpq : M ≤ p + q - 2) (hC0 : C0 = t - M) (hDm3 : 3 ≤ Dm)
    (hu0_eq : u0 = Dm - 2)
    (ops0 : List S5Op) (hO0_eq : (ops0.map s5OpDF).sum = O0)
    (hbd0 : ∀ op ∈ ops0, 2 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (O W u_t : Fin (M - 1) → ℕ) (ops : Fin (M - 1) → List S5Op)
    (hO_eq : ∀ u, ((ops u).map s5OpDF).sum = O u)
    (hops_bd : ∀ u, ∀ op ∈ ops u, 2 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (hCap0_ge : 2 * (Dm - 1) ≤ u0 + ((List.finRange (M - 1)).map (fun u => W u + u_t u)).sum)
    (nt P1 P3 : List (Fin (M - 1))) (hnt_len : nt.length = M - 1)
    (hnt_sum : (nt.map (fun u => 1 + O u + W u + u_t u)).sum + (O0 + u0) = (p - 1) + (q - 1) + C0)
    (hP_ms : (P1 : Multiset (Fin (M - 1))) + (P3 : Multiset (Fin (M - 1))) = (nt : Multiset (Fin (M - 1))))
    (hW_tot_eq : (P1.map (fun u => W u + u_t u)).sum + (P3.map (fun u => W u + u_t u)).sum =
      ((List.finRange (M - 1)).map (fun u => W u + u_t u)).sum)
    (P1' P3' : List (Fin (M - 1)))
    (hP13'_ms : (P1' : Multiset (Fin (M - 1))) + (P3' : Multiset (Fin (M - 1))) = (nt : Multiset (Fin (M - 1))))
    (hP1'l : P1'.length ≤ p - 1)
    (hP1's : (P1'.map (fun u => 1 + O u + W u + u_t u)).sum ≤ C0 + (p - 1))
    (hP3'l : P3'.length ≤ q - 1)
    (hP3's : (P3'.map (fun u => 1 + O u + W u + u_t u)).sum ≤ C0 + (q - 1))
    (hnw1 : 1 ≤ (P1'.map (fun u => W u + u_t u)).sum)
    (hnw3 : 1 ≤ (P3'.map (fun u => W u + u_t u)).sum)
    (hO1ov : p - 1 - P1'.length < ((P1'.map ops).flatten.map s5OpDF).sum →
      ((((P1'.map ops).flatten.map s5OpDF).sum + (Dm - 1) ≤ C0 + (p - 1 - P1'.length) ∨
        (((P1'.map ops).flatten.map s5OpDF).sum ≤ C0 ∧
          p - 1 - P1'.length ≤ 0 + (P1'.map (fun u => W u + u_t u)).sum + u0 + 0 + 0 ∧
          ((P3'.map ops).flatten.map s5OpDF).sum ≤ q - 1 - P3'.length)) ∨
       (((P3'.map ops).flatten.map s5OpDF).sum ≤ q - 1 - P3'.length ∧
        ∃ pl1 : List (S5Op × Fin 3), pl1.map Prod.fst = (P1'.map ops).flatten ∧ (∀ z ∈ pl1, z.2 = 0 ∨ z.2 = 1) ∧
          (pl1.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum ≤ C0 ∧
          (pl1.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum ≤ p - 1 - P1'.length ∧
          p - 1 - P1'.length - (0 + (P1'.map (fun u => W u + u_t u)).sum + u0 + 0 + 0) ≤
            (pl1.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum)))
    (hO3ov : q - 1 - P3'.length < ((P3'.map ops).flatten.map s5OpDF).sum →
      ((((P3'.map ops).flatten.map s5OpDF).sum + (Dm - 1) ≤ C0 + (q - 1 - P3'.length) ∨
        (((P3'.map ops).flatten.map s5OpDF).sum ≤ C0 ∧
          q - 1 - P3'.length ≤ 0 + (P3'.map (fun u => W u + u_t u)).sum + u0 + 0 + 0 ∧
          ((P1'.map ops).flatten.map s5OpDF).sum ≤ p - 1 - P1'.length)) ∨
       (((P1'.map ops).flatten.map s5OpDF).sum ≤ p - 1 - P1'.length ∧
        ∃ pl3 : List (S5Op × Fin 3), pl3.map Prod.fst = (P3'.map ops).flatten ∧ (∀ z ∈ pl3, z.2 = 0 ∨ z.2 = 2) ∧
          (pl3.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum ≤ C0 ∧
          (pl3.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum ≤ q - 1 - P3'.length ∧
          q - 1 - P3'.length - (0 + (P3'.map (fun u => W u + u_t u)).sum + u0 + 0 + 0) ≤
            (pl3.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum))) :
    ∃ (P1'' P3'' : List (Fin (M - 1))) (pl0 pl1 pl3 : List (S5Op × Fin 3)),
      (P1'' : Multiset (Fin (M - 1))) + (P3'' : Multiset (Fin (M - 1))) = (nt : Multiset (Fin (M - 1))) ∧
      P1''.length ≤ p - 1 ∧ P3''.length ≤ q - 1 ∧
      (pl0.map Prod.fst : Multiset S5Op) = (ops0 : Multiset S5Op) ∧
      (pl1.map Prod.fst : Multiset S5Op) = (((P1''.map ops).flatten) : Multiset S5Op) ∧
      (pl3.map Prod.fst : Multiset S5Op) = (((P3''.map ops).flatten) : Multiset S5Op) ∧
      (∀ z ∈ pl1, z.2 = 0 ∨ z.2 = 1) ∧ (∀ z ∈ pl3, z.2 = 0 ∨ z.2 = 2) ∧
      let Cap0 := u0 + (P1''.map (fun u => W u + u_t u)).sum + (P3''.map (fun u => W u + u_t u)).sum
      let Cap1 := u0 + (P1''.map (fun u => W u + u_t u)).sum
      let Cap2 := u0 + (P3''.map (fun u => W u + u_t u)).sum
      let F0 := (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
        (pl1.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
        (pl3.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum
      let F1 := (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum +
        (pl1.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum
      let F2 := (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum +
        (pl3.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum
      C0 - Cap0 ≤ F0 ∧ F0 ≤ C0 ∧
      (p - 1 - P1''.length) - Cap1 ≤ F1 ∧ F1 ≤ p - 1 - P1''.length ∧
      (q - 1 - P3''.length) - Cap2 ≤ F2 ∧ F2 ≤ q - 1 - P3''.length := by
  let cost : Fin (M - 1) → ℕ := fun u => 1 + O u + W u + u_t u
  let wu : Fin (M - 1) → ℕ := fun u => W u + u_t u
  have hC0_pos : 1 ≤ C0 := by clear * - hMt1 hC0; omega
  have hcost_split : ∀ L : List (Fin (M - 1)),
      (L.map cost).sum = L.length + ((L.map ops).flatten.map s5OpDF).sum + (L.map wu).sum := by
    intro L; induction L with
    | nil => simp
    | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, List.flatten_cons, List.map_append,
        List.sum_append, ih, hO_eq a]; clear * -; dsimp only [cost, wu]; omega
  have hw_sum' : (P1'.map wu).sum + (P3'.map wu).sum = ((List.finRange (M - 1)).map wu).sum := by
    have h1 := congrArg (fun m : Multiset (Fin (M - 1)) => (m.map wu).sum) (hP13'_ms.trans hP_ms.symm)
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_coe, Multiset.sum_coe] at h1
    rw [h1]; exact hW_tot_eq
  have hsum_c' : (P1'.map cost).sum + (P3'.map cost).sum = (nt.map cost).sum := by
    have h1 := congrArg (fun m : Multiset (Fin (M - 1)) => (m.map cost).sum) hP13'_ms
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_coe, Multiset.sum_coe] at h1
    exact h1
  have hc1' := hcost_split P1'; have hc3' := hcost_split P3'
  have hCap0_2 : 2 * (Dm - 1) ≤ u0 + (P1'.map wu).sum + (P3'.map wu).sum := by
    dsimp only [wu] at hw_sum' ⊢; clear * - hCap0_ge hw_sum'; omega
  have hCap1_ge : Dm - 1 ≤ u0 + (P1'.map wu).sum := by
    dsimp only [wu]; clear * - hnw1 hu0_eq hDm3; omega
  have hCap2_ge : Dm - 1 ≤ u0 + (P3'.map wu).sum := by
    dsimp only [wu]; clear * - hnw3 hu0_eq hDm3; omega
  have hhi12_pos : 0 < (p - 1 - P1'.length) + (q - 1 - P3'.length) := by
    have hlen' : P1'.length + P3'.length = M - 1 := by
      have := congrArg Multiset.card hP13'_ms; simp at this; clear * - this hnt_len; omega
    clear * - hlen' hP1'l hP3'l hMpq hp2 hq3 hM3; omega
  have hDm1 : 1 ≤ Dm := by clear * - hDm3; omega
  have hbd0' : ∀ op ∈ ops0, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm := fun op hop =>
    ⟨by have h := (hbd0 op hop).1; clear * - h; omega, (hbd0 op hop).2⟩
  have hbd1' : ∀ op ∈ (P1'.map ops).flatten, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm := fun op hop => by
    rcases List.mem_flatten.mp hop with ⟨L, hL, ho⟩
    rcases List.mem_map.mp hL with ⟨u, _, rfl⟩
    exact ⟨by have h := (hops_bd u op ho).1; clear * - h; omega, (hops_bd u op ho).2⟩
  have hbd3' : ∀ op ∈ (P3'.map ops).flatten, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm := fun op hop => by
    rcases List.mem_flatten.mp hop with ⟨L, hL, ho⟩
    rcases List.mem_map.mp hL with ⟨u, _, rfl⟩
    exact ⟨by have h := (hops_bd u op ho).1; clear * - h; omega, (hops_bd u op ho).2⟩
  have hHisum : C0 + (p - 1 - P1'.length) + (q - 1 - P3'.length) =
      (ops0.map s5OpDF).sum + ((P1'.map ops).flatten.map s5OpDF).sum + ((P3'.map ops).flatten.map s5OpDF).sum +
      (0 + (P1'.map wu).sum + (P3'.map wu).sum + u0 + 0 + 0) + 0 := by
    rw [hO0_eq]; dsimp only [cost, wu] at hc1' hc3' hsum_c' ⊢
    clear * - hc1' hc3' hsum_c' hnt_sum hP1'l hP3'l; omega
  have hB1 : ((P1'.map ops).flatten.map s5OpDF).sum + (P1'.map wu).sum + 0 ≤ C0 + (p - 1 - P1'.length) := by
    dsimp only [cost, wu] at hc1' ⊢; clear * - hc1' hP1'l hP1's; omega
  have hB3 : ((P3'.map ops).flatten.map s5OpDF).sum + (P3'.map wu).sum + 0 ≤ C0 + (q - 1 - P3'.length) := by
    dsimp only [cost, wu] at hc3' ⊢; clear * - hc3' hP3'l hP3's; omega
  have hCap0_b : 0 < C0 - (0 + (P1'.map wu).sum + (P3'.map wu).sum + u0 + 0 + 0) →
      max Dm (max Dm Dm) - 1 ≤ 0 + (P1'.map wu).sum + (P3'.map wu).sum + u0 + 0 + 0 := fun _ => by
    simp only [max_self]; clear * - hCap0_2 hDm3; omega
  have hCap1_b : 0 < (p - 1 - P1'.length) - (0 + (P1'.map wu).sum + u0 + 0 + 0) →
      max Dm Dm - 1 ≤ 0 + (P1'.map wu).sum + u0 + 0 + 0 := fun _ => by
    simp only [max_self]; clear * - hCap1_ge hDm3; omega
  have hCap2_b : 0 < (q - 1 - P3'.length) - (0 + (P3'.map wu).sum + u0 + 0 + 0) →
      max Dm Dm - 1 ≤ 0 + (P3'.map wu).sum + u0 + 0 + 0 := fun _ => by
    simp only [max_self]; clear * - hCap2_ge hDm3; omega
  have h2D0 : 2 * (Dm - 1) ≤ (0 + (P1'.map wu).sum + (P3'.map wu).sum + u0 + 0 + 0) + 0 := by
    clear * - hCap0_2; omega
  have hD13_pair : (Dm - 1) + (Dm - 1) ≤ (0 + (P1'.map wu).sum + (P3'.map wu).sum + u0 + 0 + 0) + (0 + u0) + 0 := by
    clear * - hCap0_2; omega
  have h3b : 0 < (p - 1 - P1'.length) - (0 + (P1'.map wu).sum + u0 + 0 + 0) →
      0 < (q - 1 - P3'.length) - (0 + (P3'.map wu).sum + u0 + 0 + 0) →
      Dm - 1 ≤ C0 + 0 + u0 + 0 := fun _ _ => by clear * - hC0_pos hu0_eq hDm3; omega
  have h4a : p - 1 - P1'.length ≤ 0 + (P1'.map wu).sum + u0 + 0 + 0 →
      0 < (q - 1 - P3'.length) - (0 + (P3'.map wu).sum + u0 + 0 + 0) →
      0 < C0 - (0 + (P1'.map wu).sum + (P3'.map wu).sum + u0 + 0 + 0) →
      max Dm Dm - 1 ≤ (p - 1 - P1'.length) + 0 + (P3'.map wu).sum + u0 + 0 := fun _ _ _ => by
    simp only [max_self]; clear * - hCap2_ge; omega
  have h4b : q - 1 - P3'.length ≤ 0 + (P3'.map wu).sum + u0 + 0 + 0 →
      0 < (p - 1 - P1'.length) - (0 + (P1'.map wu).sum + u0 + 0 + 0) →
      0 < C0 - (0 + (P1'.map wu).sum + (P3'.map wu).sum + u0 + 0 + 0) →
      max Dm Dm - 1 ≤ (q - 1 - P3'.length) + 0 + (P1'.map wu).sum + u0 + 0 := fun _ _ _ => by
    simp only [max_self]; clear * - hCap1_ge; omega
  rcases s5_place_gt1_box ops0 ((P1'.map ops).flatten) ((P3'.map ops).flatten)
      (D0 := Dm) (D1 := Dm) (D3 := Dm) (hi0 := C0) (hi1 := p - 1 - P1'.length) (hi2 := q - 1 - P3'.length)
      (W0 := 0) (W1 := (P1'.map wu).sum) (W3 := (P3'.map wu).sum) (u0 := u0) (u1 := 0) (u3 := 0) (n0 := 0)
      hDm1 hDm1 hDm1 hbd0' hbd1' hbd3' hHisum hB1 hB3 hhi12_pos
      hCap0_b hCap1_b hCap2_b h2D0
      (fun _ _ => Or.inl (by clear * - h2D0; omega))
      hD13_pair hD13_pair hD13_pair h3b hO1ov hO3ov h4a h4b with
    ⟨pl0, pl1, pl3, hfst0, hfst1, hfst3, hfac1, hfac3, _, h0lo, h0hi, h1lo, h1hi, h2lo, h2hi⟩
  have heq0 : 0 + (P1'.map wu).sum + (P3'.map wu).sum + u0 + 0 + 0 =
      u0 + (P1'.map wu).sum + (P3'.map wu).sum := by clear * -; omega
  have heq1 : 0 + (P1'.map wu).sum + u0 + 0 + 0 = u0 + (P1'.map wu).sum := by clear * -; omega
  have heq2 : 0 + (P3'.map wu).sum + u0 + 0 + 0 = u0 + (P3'.map wu).sum := by clear * -; omega
  rw [heq0] at h0lo; rw [heq1] at h1lo; rw [heq2] at h2lo
  exact ⟨P1', P3', pl0, pl1, pl3, hP13'_ms, hP1'l, hP3'l, by rw [hfst0], by rw [hfst1], by rw [hfst3],
    hfac1, hfac3, h0lo, h0hi, h1lo, h1hi, h2lo, h2hi⟩


private lemma s5_box_W0z_repair_lt {M C0 Dm u0 l_em l_fu : ℕ}
    (hDm3 : 3 ≤ Dm) (hu0_eq : u0 = Dm - 2)
    (O wu : Fin (M - 1) → ℕ) (ops : Fin (M - 1) → List S5Op)
    (hO_eq : ∀ u, ((ops u).map s5OpDF).sum = O u)
    (P_em P_fu nt : List (Fin (M - 1))) (v : Fin (M - 1))
    (hP_ms : (P_em : Multiset (Fin (M - 1))) + (P_fu : Multiset (Fin (M - 1))) = (nt : Multiset (Fin (M - 1))))
    (hlem_le : P_em.length ≤ l_em) (hlfu_le : P_fu.length ≤ l_fu)
    (hsem_le : (P_em.map (fun u => 1 + O u + wu u)).sum ≤ C0 + l_em)
    (hsfu_le : (P_fu.map (fun u => 1 + O u + wu u)).sum ≤ C0 + l_fu)
    (hl_ub : l_em ≤ C0 + P_em.length + P_fu.length ∧ l_fu ≤ C0 + P_em.length + P_fu.length)
    (hem_w0 : (P_em.map wu).sum = 0)
    (hem_hi_gt : u0 < l_em - P_em.length)
    (hv_mem : v ∈ P_fu) (hv_wu1 : 1 ≤ wu v)
    (hP_fu_er_wu : 1 ≤ ((P_fu.erase v).map wu).sum)
    (hP_em_ge3 : ∀ x ∈ P_em, 3 ≤ 1 + O x + wu x)
    (hSem_ge2a : 2 * P_em.length ≤ ((P_em.map ops).flatten.map s5OpDF).sum)
    (hP_fu_2cost : 2 * (1 + O v + wu v) + 2 * (P_fu.length - 2) ≤ (P_fu.map (fun u => 1 + O u + wu u)).sum)
    (htwo_tr : (∃ x ∈ P_em, 1 + O v + wu v ≤ 1 + O x + wu x) ∨
      (l_em = 0 ∨ C0 + l_em < 1 + O v + wu v ∨ C0 + l_em + (1 + O v + wu v) ≤ C0 + l_fu))
    (hcv_le_sem : 1 + O v + wu v ≤ C0 + l_em)
    (hw_fu_ge : Dm ≤ (P_fu.map wu).sum)
    (hlt : ((P_em.map ops).flatten.map s5OpDF).sum < (l_em - P_em.length) - u0) :
    ∃ (nP_em nP_fu : List (Fin (M - 1))),
      (nP_em : Multiset (Fin (M - 1))) + (nP_fu : Multiset (Fin (M - 1))) = (nt : Multiset (Fin (M - 1))) ∧
      nP_em.length ≤ l_em ∧ (nP_em.map (fun u => 1 + O u + wu u)).sum ≤ C0 + l_em ∧
      nP_fu.length ≤ l_fu ∧ (nP_fu.map (fun u => 1 + O u + wu u)).sum ≤ C0 + l_fu ∧
      1 ≤ (nP_em.map wu).sum ∧ 1 ≤ (nP_fu.map wu).sum ∧
      ((nP_em.map ops).flatten.map s5OpDF).sum + (Dm - 1) ≤ C0 + (l_em - nP_em.length) ∧
      ((nP_fu.map ops).flatten.map s5OpDF).sum + (Dm - 1) ≤ C0 + (l_fu - nP_fu.length) := by
  let cost : Fin (M - 1) → ℕ := fun u => 1 + O u + wu u
  have hcost_split : ∀ L : List (Fin (M - 1)),
      (L.map cost).sum = L.length + ((L.map ops).flatten.map s5OpDF).sum + (L.map wu).sum := by
    intro L; induction L with
    | nil => simp
    | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, List.flatten_cons, List.map_append,
        List.sum_append, ih, hO_eq a]; dsimp only [cost]; clear * -; omega
  let nP_em := v :: P_em
  let nP_fu := P_fu.erase v
  have hms_er : (v ::ₘ (nP_fu : Multiset (Fin (M - 1)))) = (P_fu : Multiset (Fin (M - 1))) :=
    Multiset.cons_erase (Multiset.mem_coe.mpr hv_mem)
  have hnms : (nP_em : Multiset (Fin (M - 1))) + (nP_fu : Multiset (Fin (M - 1))) = (nt : Multiset (Fin (M - 1))) := by
    rw [← hP_ms, ← hms_er]; dsimp only [nP_em]; rw [← Multiset.cons_coe, Multiset.cons_add, Multiset.add_cons]
  have hr_em_eq : C0 + l_em - (P_em.map cost).sum =
      C0 + ((l_em - P_em.length) - ((P_em.map ops).flatten.map s5OpDF).sum) := by
    have hce := hcost_split P_em
    dsimp only [cost] at hce hsem_le ⊢; clear * - hce hem_w0 hsem_le hlem_le hlt; omega
  have hbd_both : ∀ (B : ℕ), B ≤ Dm - 2 →
      cost v ≤ C0 + ((l_em - P_em.length) - ((P_em.map ops).flatten.map s5OpDF).sum) - B := by
    intro B hB; by_contra hgt
    let d := (l_em - P_em.length) - ((P_em.map ops).flatten.map s5OpDF).sum
    have hd_ge : Dm - 1 ≤ d := by dsimp only [d]; clear * - hlt hu0_eq hDm3; omega
    have hcv_ge : C0 + d + 1 - B ≤ cost v := by dsimp only [d, cost] at hgt ⊢; clear * - hgt; omega
    have h1 : 2 * d + P_fu.length ≤ P_em.length + 2 * B + 2 := by
      dsimp only [cost] at hcv_ge; clear * - hP_fu_2cost hsfu_le hcv_ge hl_ub hB hd_ge hDm3; omega
    rcases htwo_tr with ⟨x, hx, hxv⟩ | (hl0 | hcvgt | hle_sfu)
    · have hSem_x : (cost x - 1) + 2 * (P_em.length - 1) ≤ ((P_em.map ops).flatten.map s5OpDF).sum := by
        have hms_x : (x ::ₘ ((P_em.erase x : List (Fin (M - 1))) : Multiset (Fin (M - 1)))) = (P_em : Multiset (Fin (M - 1))) :=
          Multiset.cons_erase (Multiset.mem_coe.mpr hx)
        have hlen_x : (P_em.erase x).length + 1 = P_em.length := by
          have := congrArg Multiset.card hms_x; simp at this; clear * - this; omega
        have hsum_x : cost x + ((P_em.erase x).map cost).sum = (P_em.map cost).sum := by
          have := congrArg (fun m : Multiset (Fin (M - 1)) => (m.map cost).sum) hms_x; simpa using this
        have hlb_x : 3 * (P_em.erase x).length ≤ ((P_em.erase x).map cost).sum := by
          simpa [Nat.mul_comm] using list_length_mul_le_sum (L := (P_em.erase x).map cost) (a := 3) (fun c hc => by
            rcases List.mem_map.mp hc with ⟨y, hy, rfl⟩; exact hP_em_ge3 y (List.mem_of_mem_erase hy))
        have hce := hcost_split P_em
        have hcx3 : 3 ≤ cost x := hP_em_ge3 x hx
        clear * - hlen_x hsum_x hlb_x hce hem_w0 hcx3; omega
      have hlem_lb : C0 + 3 * P_em.length + 2 * d ≤ l_em + B + 2 := by
        have hpos : 1 ≤ P_em.length := List.length_pos_of_mem hx
        dsimp only [d, cost] at hSem_x hcv_ge ⊢
        clear * - hSem_x hxv hcv_ge hlem_le hpos hB hd_ge hDm3 hlt; omega
      clear * - h1 hlem_lb hl_ub hB hd_ge hDm3; omega
    · clear * - hl0 hem_hi_gt hlem_le; omega
    · exact absurd hcv_le_sem (by clear * - hcvgt; omega)
    · have h2 : 2 * d + 2 * P_em.length + 1 ≤ P_fu.length + B := by
        dsimp only [d, cost] at hcv_ge ⊢
        clear * - hle_sfu hcv_ge hl_ub hSem_ge2a hlem_le hB hd_ge hDm3; omega
      clear * - h1 h2 hB hd_ge hDm3; omega
  have hcv_s1 := hbd_both (Dm - 2) le_rfl
  have hcv_s2 : cost v ≤ C0 + l_em - (P_em.map cost).sum := by rw [hr_em_eq]; exact hbd_both 0 (Nat.zero_le _)
  have hcf_er : (nP_fu.map cost).sum + cost v = (P_fu.map cost).sum := by
    simpa [add_comm] using congrArg (fun m : Multiset (Fin (M - 1)) => (m.map cost).sum) hms_er
  have hlf_er : nP_fu.length + 1 = P_fu.length := by
    have := congrArg Multiset.card hms_er; simp at this; clear * - this; omega
  have hflat_eq : ∀ L : List (Fin (M - 1)), ((L.map ops).flatten.map s5OpDF).sum = (L.map O).sum := by
    intro L; induction L with
    | nil => simp
    | cons a r ih => simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.map_append, List.sum_append, ih, hO_eq a]
  have hSf_er : ((nP_fu.map ops).flatten.map s5OpDF).sum + O v = ((P_fu.map ops).flatten.map s5OpDF).sum := by
    rw [hflat_eq, hflat_eq]
    simpa [add_comm] using congrArg (fun m : Multiset (Fin (M - 1)) => (m.map O).sum) hms_er
  refine ⟨nP_em, nP_fu, hnms,
    by simp only [nP_em, List.length_cons]; clear * - hem_hi_gt hu0_eq hDm3 hlem_le; omega,
    by simp only [nP_em, List.map_cons, List.sum_cons]; dsimp only [cost] at hcv_s2; clear * - hcv_s2 hsem_le; omega,
    by clear * - hlf_er hlfu_le; omega,
    by dsimp only [cost] at hcf_er; clear * - hcf_er hsfu_le; omega,
    by simp only [nP_em, List.map_cons, List.sum_cons]; clear * - hv_wu1; omega,
    hP_fu_er_wu, ?_, ?_⟩
  · have h1 : ((nP_em.map ops).flatten.map s5OpDF).sum = O v + ((P_em.map ops).flatten.map s5OpDF).sum := by
      simp only [nP_em, List.map_cons, List.flatten_cons, List.map_append, List.sum_append, hO_eq v]
    rw [h1]; simp only [nP_em, List.length_cons]
    dsimp only [cost] at hcv_s1; clear * - hcv_s1 hv_wu1 hlt hu0_eq hDm3 hlem_le; omega
  · have hcf := hcost_split P_fu
    dsimp only [cost] at hcf; clear * - hcf hsfu_le hlfu_le hlf_er hSf_er hw_fu_ge hDm3; omega


private lemma s5_box_W0z_repair_ge {M C0 Dm O0 u0 l_em l_fu : ℕ}
    (hDm3 : 3 ≤ Dm) (hu0_eq : u0 = Dm - 2)
    (O wu : Fin (M - 1) → ℕ) (ops : Fin (M - 1) → List S5Op)
    (hO_eq : ∀ u, ((ops u).map s5OpDF).sum = O u)
    (hops_bd : ∀ u, ∀ op ∈ ops u, 2 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (hO_ub : ∀ u, O u ≤ O0 + Dm ∨ (O u ≤ O0 + Dm + 2 ∧ ∃ op ∈ ops u, s5OpDF op = 2))
    (P_em P_fu nt : List (Fin (M - 1))) (v : Fin (M - 1)) (f_em : Fin 3) (hf0 : f_em ≠ 0)
    (hP_ms : (P_em : Multiset (Fin (M - 1))) + (P_fu : Multiset (Fin (M - 1))) = (nt : Multiset (Fin (M - 1))))
    (hlem_le : P_em.length ≤ l_em) (hlfu_le : P_fu.length ≤ l_fu)
    (hsem_le : (P_em.map (fun u => 1 + O u + wu u)).sum ≤ C0 + l_em)
    (hsfu_le : (P_fu.map (fun u => 1 + O u + wu u)).sum ≤ C0 + l_fu)
    (hl_ub : l_fu ≤ C0 + P_em.length + P_fu.length)
    (_hem_w0 : (P_em.map wu).sum = 0)
    (hem_hi_gt : u0 < l_em - P_em.length)
    (hv_mem : v ∈ P_fu) (hv_wu1 : 1 ≤ wu v)
    (hP_fu_er_wu : 1 ≤ ((P_fu.erase v).map wu).sum)
    (hP_em_wu0 : ∀ u ∈ P_em, wu u = 0)
    (hP_em_ge3 : ∀ x ∈ P_em, 3 ≤ 1 + O x + wu x)
    (hP_fu_2cost : 2 * (1 + O v + wu v) + 2 * (P_fu.length - 2) ≤ (P_fu.map (fun u => 1 + O u + wu u)).sum)
    (hcv_le_sem : 1 + O v + wu v ≤ C0 + l_em)
    (hw_fu_ge : Dm ≤ (P_fu.map wu).sum)
    (hHi_eq : C0 + (l_em - P_em.length) + (l_fu - P_fu.length) =
      O0 + ((P_em.map ops).flatten.map s5OpDF).sum + ((P_fu.map ops).flatten.map s5OpDF).sum + (u0 + (P_fu.map wu).sum))
    (hge : (l_em - P_em.length) - u0 ≤ ((P_em.map ops).flatten.map s5OpDF).sum)
    (hnlock : ¬ ((l_em - P_em.length) - u0 ≤
        ((s5Greedy1D s5OpDF (l_em - P_em.length) (s5SortBy s5OpDF ((P_em.map ops).flatten)) 0).1.map s5OpDF).sum ∧
      ((s5Greedy1D s5OpDF (l_em - P_em.length) (s5SortBy s5OpDF ((P_em.map ops).flatten)) 0).2.map s5OpDF).sum ≤ C0))
    (hem_R_le : l_em - P_em.length < ((P_em.map ops).flatten.map s5OpDF).sum →
      ((s5Greedy1D s5OpDF (l_em - P_em.length) (s5SortBy s5OpDF ((P_em.map ops).flatten)) 0).2.map s5OpDF).sum ≤ C0) :
    ∃ (nP_em nP_fu : List (Fin (M - 1))),
      (nP_em : Multiset (Fin (M - 1))) + (nP_fu : Multiset (Fin (M - 1))) = (nt : Multiset (Fin (M - 1))) ∧
      nP_em.length ≤ l_em ∧ (nP_em.map (fun u => 1 + O u + wu u)).sum ≤ C0 + l_em ∧
      nP_fu.length ≤ l_fu ∧ (nP_fu.map (fun u => 1 + O u + wu u)).sum ≤ C0 + l_fu ∧
      1 ≤ (nP_em.map wu).sum ∧ 1 ≤ (nP_fu.map wu).sum ∧
      (l_em - nP_em.length < ((nP_em.map ops).flatten.map s5OpDF).sum →
        ((nP_em.map ops).flatten.map s5OpDF).sum + (Dm - 1) ≤ C0 + (l_em - nP_em.length) ∨
        (((nP_fu.map ops).flatten.map s5OpDF).sum ≤ l_fu - nP_fu.length ∧
         ∃ pl_em : List (S5Op × Fin 3),
           pl_em.map Prod.fst = (nP_em.map ops).flatten ∧ (∀ z ∈ pl_em, z.2 = 0 ∨ z.2 = f_em) ∧
           (pl_em.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum ≤ C0 ∧
           (pl_em.map (fun z : S5Op × Fin 3 => if z.2 = f_em then s5OpDF z.1 else 0)).sum ≤ l_em - nP_em.length ∧
           (l_em - nP_em.length) - (u0 + (nP_em.map wu).sum) ≤
             (pl_em.map (fun z : S5Op × Fin 3 => if z.2 = f_em then s5OpDF z.1 else 0)).sum)) ∧
      (l_fu - nP_fu.length < ((nP_fu.map ops).flatten.map s5OpDF).sum →
        ((nP_fu.map ops).flatten.map s5OpDF).sum + (Dm - 1) ≤ C0 + (l_fu - nP_fu.length)) := by
  let cost : Fin (M - 1) → ℕ := fun u => 1 + O u + wu u
  let hi_em := l_em - P_em.length
  let hi_fu := l_fu - P_fu.length
  let ops_em_raw := (P_em.map ops).flatten
  let ops_em := s5SortBy s5OpDF ops_em_raw
  let ops_fu := (P_fu.map ops).flatten
  have hsort_em := s5SortBy_props s5OpDF ops_em_raw
  have hops_em_sum : (ops_em.map s5OpDF).sum = (ops_em_raw.map s5OpDF).sum := by
    simpa [ops_em] using congrArg (fun m : Multiset S5Op => (m.map s5OpDF).sum) hsort_em.1
  let gr := s5Greedy1D s5OpDF hi_em ops_em 0
  have hgr := s5Greedy1D_props s5OpDF hi_em ops_em 0 (Nat.zero_le _)
  have hGR_sum : (gr.1.map s5OpDF).sum + (gr.2.map s5OpDF).sum = (ops_em.map s5OpDF).sum := by
    have h1 := congrArg (fun m : Multiset S5Op => (m.map s5OpDF).sum) hgr.1
    simpa [Multiset.map_add, Multiset.sum_add, gr] using h1
  have hcost_split : ∀ L : List (Fin (M - 1)),
      (L.map cost).sum = L.length + ((L.map ops).flatten.map s5OpDF).sum + (L.map wu).sum := by
    intro L; induction L with
    | nil => simp
    | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, List.flatten_cons, List.map_append,
        List.sum_append, ih, hO_eq a]; dsimp only [cost]; clear * -; omega
  have hflat_eq : ∀ L : List (Fin (M - 1)), ((L.map ops).flatten.map s5OpDF).sum = (L.map O).sum := by
    intro L; induction L with
    | nil => simp
    | cons a r ih => simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.map_append, List.sum_append, ih, hO_eq a]
  have hov_em : hi_em < (ops_em.map s5OpDF).sum := by
    by_contra hle_em
    have hR_nil : gr.2 = [] := by
      by_contra hne; rcases List.exists_mem_of_ne_nil _ hne with ⟨x, hx⟩
      have hgt := hgr.2.2 x hx
      have hle1 : (gr.1.map s5OpDF).sum + s5OpDF x ≤ (ops_em.map s5OpDF).sum := by
        have h := List.le_sum_of_mem (List.mem_map_of_mem (f := s5OpDF) hx); clear * - h hGR_sum; omega
      dsimp only [gr] at hle1; clear * - hgt hle1 hle_em; omega
    have hR0 : (gr.2.map s5OpDF).sum = 0 := by simp [hR_nil]
    rw [hops_em_sum] at hGR_sum
    exact hnlock ⟨by dsimp only [gr, hi_em, ops_em, ops_em_raw] at hGR_sum hR0 ⊢; clear * - hGR_sum hR0 hge; omega,
      by dsimp only [gr, hi_em, ops_em, ops_em_raw] at hR0 ⊢; clear * - hR0; omega⟩
  have hR_le_C0 : (gr.2.map s5OpDF).sum ≤ C0 := hem_R_le (by rw [← hops_em_sum]; exact hov_em)
  have hG_lt_lo : (gr.1.map s5OpDF).sum < hi_em - u0 := by
    by_contra hge1
    exact hnlock ⟨by dsimp only [gr, hi_em, ops_em, ops_em_raw] at hge1; clear * - hge1; omega, hR_le_C0⟩
  have hG_le : (gr.1.map s5OpDF).sum ≤ hi_em := by simpa [gr] using hgr.2.1
  have hR_ne : gr.2 ≠ [] := by
    intro hnil; rw [hnil] at hGR_sum; simp at hGR_sum; clear * - hGR_sum hov_em hG_le; omega
  have hR_all_Dm : ∀ op ∈ gr.2, s5OpDF op = Dm := fun op hop => by
    have hgt := hgr.2.2 op hop
    have hmem : op ∈ ops_em_raw :=
      Multiset.mem_coe.mp (hsort_em.1 ▸ (hgr.1 ▸ Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hop))))
    rcases List.mem_flatten.mp hmem with ⟨L, hLm, hopL⟩; rcases List.mem_map.mp hLm with ⟨u, _, rfl⟩
    have hle := (hops_bd u op hopL).2
    dsimp only [gr] at hG_lt_lo; clear * - hgt hle hG_lt_lo hu0_eq hDm3; omega
  have hG_eq : (gr.1.map s5OpDF).sum = hi_em - (Dm - 1) := by
    rcases List.exists_mem_of_ne_nil _ hR_ne with ⟨r0, hr0⟩
    have hgt := hgr.2.2 r0 hr0; have heq := hR_all_Dm r0 hr0
    dsimp only [gr, hi_em] at hgt hG_lt_lo hG_le ⊢; clear * - hgt heq hG_lt_lo hG_le hu0_eq hDm3 hem_hi_gt; omega
  have hSem_eq : (ops_em.map s5OpDF).sum = hi_em - (Dm - 1) + (gr.2.map s5OpDF).sum := by
    clear * - hGR_sum hG_eq; omega
  have hR_ge_Dm : Dm ≤ (gr.2.map s5OpDF).sum := by
    rcases List.exists_mem_of_ne_nil _ hR_ne with ⟨r0, hr0⟩
    rw [← hR_all_Dm r0 hr0]; exact List.le_sum_of_mem (List.mem_map_of_mem hr0)
  have hC0_ge_Dm : Dm ≤ C0 := le_trans hR_ge_Dm hR_le_C0
  have hno2_em : ∀ x ∈ P_em, O x ≤ O0 + Dm := fun x hx => by
    rcases hO_ub x with h0 | ⟨_, op2, hop2, hdf2⟩
    · exact h0
    · exfalso
      have hop2_em : op2 ∈ ops_em := by
        have hm : op2 ∈ ops_em_raw := List.mem_flatten.mpr ⟨ops x, List.mem_map_of_mem hx, hop2⟩
        exact Multiset.mem_coe.mp (hsort_em.1.symm ▸ Multiset.mem_coe.mpr hm)
      rcases List.exists_mem_of_ne_nil _ hR_ne with ⟨r0, hr0⟩
      have hgap := s5Greedy1D_gap_lt_of_min s5OpDF hi_em ops_em 0 (Nat.zero_le _) hsort_em.2 r0 hr0
        (fun y hy => by rw [hR_all_Dm r0 hr0, hR_all_Dm y hy])
      have hfilt_ge2 : 2 ≤ ((ops_em.filter (fun z : S5Op => decide (s5OpDF z < s5OpDF r0))).map s5OpDF).sum := by
        have hm : op2 ∈ ops_em.filter (fun z : S5Op => decide (s5OpDF z < s5OpDF r0)) :=
          List.mem_filter.mpr ⟨hop2_em, by rw [hdf2, hR_all_Dm r0 hr0]; simp; clear * - hDm3; omega⟩
        have h := List.le_sum_of_mem (List.mem_map_of_mem (f := s5OpDF) hm); clear * - h hdf2; omega
      have hr0_eq := hR_all_Dm r0 hr0
      dsimp only [gr, hi_em] at hgap hG_eq; clear * - hgap hfilt_ge2 hG_eq hr0_eq hDm3 hem_hi_gt hu0_eq; omega
  have hms_er : (v ::ₘ ((P_fu.erase v : List (Fin (M - 1))) : Multiset (Fin (M - 1)))) = (P_fu : Multiset (Fin (M - 1))) :=
    Multiset.cons_erase (Multiset.mem_coe.mpr hv_mem)
  have hcf_er : ((P_fu.erase v).map cost).sum + cost v = (P_fu.map cost).sum := by
    simpa [add_comm] using congrArg (fun m : Multiset (Fin (M - 1)) => (m.map cost).sum) hms_er
  have hlf_er : (P_fu.erase v).length + 1 = P_fu.length := by
    have := congrArg Multiset.card hms_er; simp at this; clear * - this; omega
  have hSf_er : (((P_fu.erase v).map ops).flatten.map s5OpDF).sum + O v = (ops_fu.map s5OpDF).sum := by
    rw [hflat_eq, show (ops_fu.map s5OpDF).sum = (P_fu.map O).sum from hflat_eq P_fu]
    simpa [add_comm] using congrArg (fun m : Multiset (Fin (M - 1)) => (m.map O).sum) hms_er
  by_cases hmove : (P_em.map cost).sum + cost v ≤ C0 + l_em ∧ (gr.2.map s5OpDF).sum + O v ≤ C0
  · let nP_em := v :: P_em
    let nP_fu := P_fu.erase v
    have hnms : (nP_em : Multiset (Fin (M - 1))) + (nP_fu : Multiset (Fin (M - 1))) = (nt : Multiset (Fin (M - 1))) := by
      rw [← hP_ms, ← hms_er]; dsimp only [nP_em]; rw [← Multiset.cons_coe, Multiset.cons_add, Multiset.add_cons]
    refine ⟨nP_em, nP_fu, hnms,
      by simp only [nP_em, List.length_cons]; clear * - hem_hi_gt hu0_eq hDm3 hlem_le; omega,
      by simp only [nP_em, List.map_cons, List.sum_cons]; dsimp only [cost] at hmove; clear * - hmove; omega,
      by dsimp only [nP_fu]; clear * - hlf_er hlfu_le; omega,
      by dsimp only [nP_fu, cost] at hcf_er ⊢; clear * - hcf_er hsfu_le; omega,
      by simp only [nP_em, List.map_cons, List.sum_cons]; clear * - hv_wu1; omega,
      hP_fu_er_wu, fun _ => ?_, fun _ => ?_⟩
    · by_cases hstrict : (gr.2.map s5OpDF).sum + O v < C0
      · left
        have h1 : ((nP_em.map ops).flatten.map s5OpDF).sum = O v + ((P_em.map ops).flatten.map s5OpDF).sum := by
          simp only [nP_em, List.map_cons, List.flatten_cons, List.map_append, List.sum_append, hO_eq v]
        rw [h1]; simp only [nP_em, List.length_cons]
        rw [hops_em_sum] at hSem_eq
        dsimp only [hi_em, ops_em_raw] at hSem_eq
        clear * - hSem_eq hstrict hem_hi_gt hu0_eq hDm3 hlem_le; omega
      · right
        refine ⟨by
          rw [hops_em_sum] at hSem_eq
          dsimp only [nP_fu, hi_em, ops_em_raw, ops_fu] at hSem_eq hSf_er ⊢
          clear * - hHi_eq hSem_eq hSf_er hlf_er hmove hstrict hu0_eq hem_hi_gt hw_fu_ge hDm3 hlem_le hlfu_le; omega, ?_⟩
        have hgr_pl := s5Greedy1DPlace_props s5OpDF hi_em f_em 0 hf0 ops_em 0
        rcases s5_tag_perm (s5Greedy1DPlace s5OpDF hi_em f_em 0 ops_em 0)
          (Multiset.coe_eq_coe.mp hsort_em.1.symm) hgr_pl.1 with ⟨pl_raw, hraw_f, hraw_ms⟩
        let pl_v : List (S5Op × Fin 3) := (ops v).map (fun op => (op, (0 : Fin 3)))
        have h0_raw : (pl_raw.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum = (gr.2.map s5OpDF).sum := by
          have := congrArg (fun m : Multiset (S5Op × Fin 3) => (m.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum) hraw_ms
          simpa [hgr_pl.2.2.2.1] using this
        have h0_v : (pl_v.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum = O v := by
          rw [← hO_eq v]; dsimp only [pl_v]; clear * -
          induction (ops v) with | nil => simp | cons a r ih => simp only [List.map_cons, List.sum_cons, ↓reduceIte, ih]
        have hf_raw : (pl_raw.map (fun z : S5Op × Fin 3 => if z.2 = f_em then s5OpDF z.1 else 0)).sum = (gr.1.map s5OpDF).sum := by
          have := congrArg (fun m : Multiset (S5Op × Fin 3) => (m.map (fun z : S5Op × Fin 3 => if z.2 = f_em then s5OpDF z.1 else 0)).sum) hraw_ms
          simpa [hgr_pl.2.2.1] using this
        have hf_v : (pl_v.map (fun z : S5Op × Fin 3 => if z.2 = f_em then s5OpDF z.1 else 0)).sum = 0 := by
          dsimp only [pl_v]; clear * - hf0
          induction (ops v) with | nil => simp | cons a r ih => simp only [List.map_cons, List.sum_cons, if_neg hf0.symm, ih, zero_add]
        refine ⟨pl_v ++ pl_raw, by simp [pl_v, hraw_f, nP_em, ops_em_raw, Function.comp_def],
          fun z hz => by
            rcases List.mem_append.mp hz with h1 | h2
            · rcases List.mem_map.mp h1 with ⟨_, _, rfl⟩; exact Or.inl rfl
            · exact (hgr_pl.2.1 z (Multiset.mem_coe.mp (hraw_ms ▸ Multiset.mem_coe.mpr h2))).symm, ?_, ?_, ?_⟩
        · rw [List.map_append, List.sum_append, h0_v, h0_raw]; clear * - hmove; omega
        · rw [List.map_append, List.sum_append, hf_v, hf_raw, zero_add, hG_eq]
          dsimp only [nP_em, hi_em]; simp only [List.length_cons]; clear * - hDm3 hlem_le hem_hi_gt hu0_eq; omega
        · rw [List.map_append, List.sum_append, hf_v, hf_raw, zero_add, hG_eq]
          dsimp only [nP_em, hi_em]; simp only [List.length_cons, List.map_cons, List.sum_cons]
          clear * - hv_wu1 hu0_eq hDm3 hlem_le hem_hi_gt; omega
    · have hcf := hcost_split P_fu
      dsimp only [nP_fu, cost, ops_fu] at hcf hSf_er ⊢
      clear * - hcf hsfu_le hlfu_le hlf_er hSf_er hw_fu_ge hDm3; omega
  · rcases s5_box_W0z_kfor1_swap hDm3 hu0_eq hC0_ge_Dm rfl rfl O wu ops hO_eq hops_bd P_em P_fu nt v
        hP_ms hlem_le hlfu_le rfl rfl hsem_le hsfu_le hl_ub hem_hi_gt hv_mem hv_wu1 hP_fu_er_wu
        hP_em_wu0 hP_em_ge3 hno2_em hP_fu_2cost hcv_le_sem hw_fu_ge
        (by rw [← hflat_eq P_em, ← hflat_eq P_fu]; exact hHi_eq)
        (by rw [← hflat_eq P_em, ← hops_em_sum]; exact hSem_eq)
        hR_ge_Dm hR_le_C0 hmove with
      ⟨nP_em, nP_fu, hnms, hnl_em, hns_em, hnl_fu, hns_fu, hnw_em, hnw_fu, hov_em', hov_fu'⟩
    exact ⟨nP_em, nP_fu, hnms, hnl_em, hns_em, hnl_fu, hns_fu, hnw_em, hnw_fu,
      fun _ => Or.inl hov_em', fun _ => hov_fu'⟩


private lemma s5_box_W0z_repair_core {M C0 Dm O0 u0 l_em l_fu P_fu_w : ℕ}
    (hDm3 : 3 ≤ Dm) (hu0_eq : u0 = Dm - 2)
    (ops0 : List S5Op) (hO0_eq : (ops0.map s5OpDF).sum = O0)
    (hbd0 : ∀ op ∈ ops0, 2 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (O wu : Fin (M - 1) → ℕ) (ops : Fin (M - 1) → List S5Op)
    (hO_eq : ∀ u, ((ops u).map s5OpDF).sum = O u)
    (hops_bd : ∀ u, ∀ op ∈ ops u, 2 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (hO_ub : ∀ u, O u ≤ O0 + Dm ∨ (O u ≤ O0 + Dm + 2 ∧ ∃ op ∈ ops u, s5OpDF op = 2))
    (hCap0_ge : 2 * (Dm - 1) ≤ u0 + (P_fu_w : ℕ))
    (P_em P_fu nt : List (Fin (M - 1))) (f_em f_fu : Fin 3)
    (hf_em0 : f_em ≠ 0) (hf_fu0 : f_fu ≠ 0) (hf_ne : f_em ≠ f_fu)
    (hP_ms : (P_em : Multiset (Fin (M - 1))) + (P_fu : Multiset (Fin (M - 1))) = (nt : Multiset (Fin (M - 1))))
    (hnt_ge2 : ∀ u ∈ nt, 2 ≤ 1 + O u + wu u)
    (hnt_sum : (nt.map (fun u => 1 + O u + wu u)).sum + (O0 + u0) = l_em + l_fu + C0)
    (hlem_le : P_em.length ≤ l_em) (hlfu_le : P_fu.length ≤ l_fu)
    (hsem_le : (P_em.map (fun u => 1 + O u + wu u)).sum ≤ C0 + l_em)
    (hsfu_le : (P_fu.map (fun u => 1 + O u + wu u)).sum ≤ C0 + l_fu)
    (hl_ub : l_em ≤ C0 + P_em.length + P_fu.length ∧ l_fu ≤ C0 + P_em.length + P_fu.length)
    (hP_fu_w : (P_fu.map wu).sum = P_fu_w)
    (h2wu : 2 ≤ (nt.filter (fun u => decide (1 ≤ wu u))).length)
    (hem_w0 : (P_em.map wu).sum = 0)
    (hem_hi_gt : u0 < l_em - P_em.length)
    (hem_R_le : l_em - P_em.length < ((P_em.map ops).flatten.map s5OpDF).sum →
      ((s5Greedy1D s5OpDF (l_em - P_em.length) (s5SortBy s5OpDF ((P_em.map ops).flatten)) 0).2.map s5OpDF).sum ≤ C0)
    (htr_em : 2 ≤ (P_fu.filter (fun u => decide (1 ≤ wu u))).length →
      ∃ v1 v2, v1 ∈ P_fu ∧ v2 ∈ P_fu ∧ decide (1 ≤ wu v1) = true ∧ decide (1 ≤ wu v2) = true ∧
        1 + O v2 + wu v2 ≤ 1 + O v1 + wu v1 ∧
        ((∃ x ∈ P_em, 1 + O v2 + wu v2 ≤ 1 + O x + wu x) ∨
          (l_em = 0 ∨ C0 + l_em < 1 + O v2 + wu v2 ∨ C0 + l_em + (1 + O v1 + wu v1) ≤ C0 + l_fu))) :
    (∃ pl0 pl_em pl_fu : List (S5Op × Fin 3),
      (pl0.map Prod.fst : Multiset S5Op) = (ops0 : Multiset S5Op) ∧
      (pl_em.map Prod.fst : Multiset S5Op) = (((P_em.map ops).flatten) : Multiset S5Op) ∧
      (pl_fu.map Prod.fst : Multiset S5Op) = (((P_fu.map ops).flatten) : Multiset S5Op) ∧
      (∀ z ∈ pl_em, z.2 = 0 ∨ z.2 = f_em) ∧ (∀ z ∈ pl_fu, z.2 = 0 ∨ z.2 = f_fu) ∧
      C0 - (u0 + (P_fu.map wu).sum) ≤
        (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
        (pl_em.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
        (pl_fu.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum ∧
      (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
        (pl_em.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
        (pl_fu.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum ≤ C0 ∧
      (l_em - P_em.length) - u0 ≤
        (pl0.map (fun z : S5Op × Fin 3 => if z.2 = f_em then s5OpDF z.1 else 0)).sum +
        (pl_em.map (fun z : S5Op × Fin 3 => if z.2 = f_em then s5OpDF z.1 else 0)).sum ∧
      (pl0.map (fun z : S5Op × Fin 3 => if z.2 = f_em then s5OpDF z.1 else 0)).sum +
        (pl_em.map (fun z : S5Op × Fin 3 => if z.2 = f_em then s5OpDF z.1 else 0)).sum ≤ l_em - P_em.length ∧
      (l_fu - P_fu.length) - (u0 + (P_fu.map wu).sum) ≤
        (pl0.map (fun z : S5Op × Fin 3 => if z.2 = f_fu then s5OpDF z.1 else 0)).sum +
        (pl_fu.map (fun z : S5Op × Fin 3 => if z.2 = f_fu then s5OpDF z.1 else 0)).sum ∧
      (pl0.map (fun z : S5Op × Fin 3 => if z.2 = f_fu then s5OpDF z.1 else 0)).sum +
        (pl_fu.map (fun z : S5Op × Fin 3 => if z.2 = f_fu then s5OpDF z.1 else 0)).sum ≤ l_fu - P_fu.length) ∨
    (∃ (nP_em nP_fu : List (Fin (M - 1))),
      (nP_em : Multiset (Fin (M - 1))) + (nP_fu : Multiset (Fin (M - 1))) = (nt : Multiset (Fin (M - 1))) ∧
      nP_em.length ≤ l_em ∧ (nP_em.map (fun u => 1 + O u + wu u)).sum ≤ C0 + l_em ∧
      nP_fu.length ≤ l_fu ∧ (nP_fu.map (fun u => 1 + O u + wu u)).sum ≤ C0 + l_fu ∧
      1 ≤ (nP_em.map wu).sum ∧ 1 ≤ (nP_fu.map wu).sum ∧
      (l_em - nP_em.length < ((nP_em.map ops).flatten.map s5OpDF).sum →
        ((nP_em.map ops).flatten.map s5OpDF).sum + (Dm - 1) ≤ C0 + (l_em - nP_em.length) ∨
        (((nP_fu.map ops).flatten.map s5OpDF).sum ≤ l_fu - nP_fu.length ∧
         ∃ pl_em : List (S5Op × Fin 3),
           pl_em.map Prod.fst = (nP_em.map ops).flatten ∧ (∀ z ∈ pl_em, z.2 = 0 ∨ z.2 = f_em) ∧
           (pl_em.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum ≤ C0 ∧
           (pl_em.map (fun z : S5Op × Fin 3 => if z.2 = f_em then s5OpDF z.1 else 0)).sum ≤ l_em - nP_em.length ∧
           (l_em - nP_em.length) - (u0 + (nP_em.map wu).sum) ≤
             (pl_em.map (fun z : S5Op × Fin 3 => if z.2 = f_em then s5OpDF z.1 else 0)).sum)) ∧
      (l_fu - nP_fu.length < ((nP_fu.map ops).flatten.map s5OpDF).sum →
        ((nP_fu.map ops).flatten.map s5OpDF).sum + (Dm - 1) ≤ C0 + (l_fu - nP_fu.length))) := by
  let cost : Fin (M - 1) → ℕ := fun u => 1 + O u + wu u
  have hcost_split : ∀ L : List (Fin (M - 1)),
      (L.map cost).sum = L.length + ((L.map ops).flatten.map s5OpDF).sum + (L.map wu).sum := by
    intro L; induction L with
    | nil => simp
    | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, List.flatten_cons, List.map_append,
        List.sum_append, ih, hO_eq a]; dsimp only [cost]; clear * -; omega
  have hsum_emfu : (P_em.map cost).sum + (P_fu.map cost).sum = (nt.map cost).sum := by
    have h1 := congrArg (fun m : Multiset (Fin (M - 1)) => (m.map cost).sum) hP_ms
    simpa [Multiset.map_add, Multiset.sum_add] using h1
  have hw_fu_ge : Dm ≤ (P_fu.map wu).sum := by clear * - hCap0_ge hP_fu_w hu0_eq hDm3; omega
  have hHi_eq : C0 + (l_em - P_em.length) + (l_fu - P_fu.length) =
      O0 + ((P_em.map ops).flatten.map s5OpDF).sum + ((P_fu.map ops).flatten.map s5OpDF).sum + (u0 + (P_fu.map wu).sum) := by
    have hce := hcost_split P_em; have hcf := hcost_split P_fu
    dsimp only [cost] at hce hcf hsum_emfu; clear * - hce hcf hsum_emfu hnt_sum hlem_le hlfu_le hem_w0; omega
  let ops_em_raw := (P_em.map ops).flatten
  let ops_em := s5SortBy s5OpDF ops_em_raw
  have hsort_em := s5SortBy_props s5OpDF ops_em_raw
  have hops_em_sum : (ops_em.map s5OpDF).sum = (ops_em_raw.map s5OpDF).sum := by
    simpa [ops_em] using congrArg (fun m : Multiset S5Op => (m.map s5OpDF).sum) hsort_em.1
  let gr := s5Greedy1D s5OpDF (l_em - P_em.length) ops_em 0
  by_cases hlock : (l_em - P_em.length) - u0 ≤ (gr.1.map s5OpDF).sum ∧ (gr.2.map s5OpDF).sum ≤ C0
  · left
    rcases s5_box_2bin_lock_pack ops0 ops_em ((P_fu.map ops).flatten) f_em f_fu hf_em0 hf_fu0 hf_ne
        (by clear * - hDm3; omega) (fun op hop => ⟨by have h := (hbd0 op hop).1; clear * - h; omega, (hbd0 op hop).2⟩)
        (fun op hop => by
          rcases List.mem_flatten.mp hop with ⟨L, hLm, hopL⟩; rcases List.mem_map.mp hLm with ⟨u, _, rfl⟩
          exact ⟨by have h := (hops_bd u op hopL).1; clear * - h; omega, (hops_bd u op hopL).2⟩)
        hCap0_ge (by clear * - hu0_eq; omega) le_rfl
        (by rw [hO0_eq, hops_em_sum, ← hP_fu_w]; exact hHi_eq) hlock.1 hlock.2 with
      ⟨pl0, pl_em, pl_fu, hpl0f, hplemf, hplfuf, hfem, hffu, _, hF0lo, hF0hi, hFemlo, hFemhi, hFfulo, hFfuhi⟩
    exact ⟨pl0, pl_em, pl_fu, hpl0f, hplemf.trans hsort_em.1, hplfuf, hfem, hffu,
      by rw [hP_fu_w]; exact hF0lo, hF0hi, hFemlo, hFemhi, by rw [hP_fu_w]; exact hFfulo, hFfuhi⟩
  · right
    have hP_em_wu0 : ∀ u ∈ P_em, wu u = 0 := fun u hu => by
      have hle : wu u ≤ (P_em.map wu).sum := List.le_sum_of_mem (List.mem_map_of_mem hu)
      clear * - hle hem_w0; omega
    have hP_fu_2wu : 2 ≤ (P_fu.filter (fun u => decide (1 ≤ wu u))).length := by
      have h1 := congrArg (fun m : Multiset (Fin (M - 1)) => (m.filter (fun u => 1 ≤ wu u)).card) hP_ms
      simp only [Multiset.filter_add, Multiset.card_add, Multiset.filter_coe, Multiset.coe_card] at h1
      have h0 : (P_em.filter (fun u => decide (1 ≤ wu u))).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro u hu; simp [hP_em_wu0 u hu]
      clear * - h1 h0 h2wu; omega
    let wuCands := P_fu.filter (fun u => decide (1 ≤ wu u))
    have hwuC_ne : wuCands ≠ [] := by
      intro h; have h1 : wuCands.length = 0 := by simp [h]
      dsimp only [wuCands] at h1; clear * - h1 hP_fu_2wu; omega
    let v := s5ArgMinBy cost wuCands hwuC_ne
    rcases s5ArgMinBy_props cost wuCands hwuC_ne with ⟨hv_f, hv_min⟩
    have hv_mem : v ∈ P_fu := (List.mem_filter.mp hv_f).1
    have hv_wu1 : 1 ≤ wu v := by simpa using (List.mem_filter.mp hv_f).2
    have hP_em_ge3 : ∀ x ∈ P_em, 3 ≤ cost x := fun x hx => by
      have hx_nt : x ∈ nt := Multiset.mem_coe.mp (hP_ms ▸ Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr hx)))
      have hx2 := hnt_ge2 x hx_nt
      have hxw := hP_em_wu0 x hx
      have hOx_pos : 1 ≤ O x := by clear * - hx2 hxw; omega
      have hne : ops x ≠ [] := by intro h; have h1 := hO_eq x; rw [h] at h1; simp at h1; clear * - h1 hOx_pos; omega
      rcases List.exists_mem_of_ne_nil _ hne with ⟨opx, hopx⟩
      have hOx2 : 2 ≤ O x := by
        rw [← hO_eq x]; exact le_trans (hops_bd x opx hopx).1 (List.le_sum_of_mem (List.mem_map_of_mem hopx))
      dsimp only [cost]; clear * - hxw hOx2; omega
    have hSem_ge2a : 2 * P_em.length ≤ ((P_em.map ops).flatten.map s5OpDF).sum := by
      have hc := hcost_split P_em
      have hlb : 3 * P_em.length ≤ (P_em.map cost).sum := by
        simpa [Nat.mul_comm] using list_length_mul_le_sum (L := P_em.map cost) (a := 3) (fun c hc' => by
          rcases List.mem_map.mp hc' with ⟨x, hx, rfl⟩; exact hP_em_ge3 x hx)
      clear * - hc hlb hem_w0; omega
    have hP_fu_2cost : 2 * cost v + 2 * (P_fu.length - 2) ≤ (P_fu.map cost).sum := by
      have hP_fu_ge2 : ∀ u ∈ P_fu, 2 ≤ cost u := fun u hu =>
        hnt_ge2 u (Multiset.mem_coe.mp (hP_ms ▸ Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hu))))
      have hrem_ne : wuCands.erase v ≠ [] := by
        intro h
        have hlen := List.length_erase_of_mem hv_f
        rw [h] at hlen; dsimp only [wuCands] at hlen; simp at hlen; clear * - hlen hP_fu_2wu; omega
      rcases List.exists_mem_of_ne_nil _ hrem_ne with ⟨v2, hv2_er⟩
      have hv2_f : v2 ∈ wuCands := List.mem_of_mem_erase hv2_er
      have hv2_ge : cost v ≤ cost v2 := hv_min v2 hv2_f
      have hsub_ms : ({v, v2} : Multiset (Fin (M - 1))) ≤ (P_fu : Multiset (Fin (M - 1))) := by
        have h1 : (v ::ₘ ((wuCands.erase v : List (Fin (M - 1))) : Multiset (Fin (M - 1)))) = (wuCands : Multiset (Fin (M - 1))) :=
          Multiset.cons_erase (Multiset.mem_coe.mpr hv_f)
        have h2 : (v2 ::ₘ (((wuCands.erase v).erase v2 : List (Fin (M - 1))) : Multiset (Fin (M - 1)))) =
            (wuCands.erase v : Multiset (Fin (M - 1))) := Multiset.cons_erase (Multiset.mem_coe.mpr hv2_er)
        have h3 : (wuCands : Multiset (Fin (M - 1))) ≤ (P_fu : Multiset (Fin (M - 1))) :=
          Multiset.coe_le.mpr List.filter_sublist.subperm
        have h4 : (v ::ₘ v2 ::ₘ 0) ≤ (wuCands : Multiset (Fin (M - 1))) := by
          rw [← h1, ← h2]; exact Multiset.cons_le_cons v (Multiset.cons_le_cons v2 (Multiset.zero_le _))
        exact le_trans h4 h3
      rcases Multiset.le_iff_exists_add.mp hsub_ms with ⟨rest_ms, hrest_eq⟩
      rcases Quotient.exists_rep rest_ms with ⟨rest_L, rfl⟩
      have hlen_r : rest_L.length = P_fu.length - 2 := by
        have := congrArg Multiset.card hrest_eq; simp at this; clear * - this hP_fu_2wu; omega
      have hsum_r : cost v + cost v2 + (rest_L.map cost).sum = (P_fu.map cost).sum := by
        have := congrArg (fun m : Multiset (Fin (M - 1)) => (m.map cost).sum) hrest_eq
        simpa [Multiset.map_add, Multiset.sum_add, add_assoc] using this.symm
      have hrlb : 2 * rest_L.length ≤ (rest_L.map cost).sum := by
        simpa [Nat.mul_comm] using list_length_mul_le_sum (L := rest_L.map cost) (a := 2) (fun c hc => by
          rcases List.mem_map.mp hc with ⟨x, hx, rfl⟩
          exact hP_fu_ge2 x (Multiset.mem_coe.mp (hrest_eq ▸ Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hx)))))
      clear * - hsum_r hrlb hlen_r hv2_ge; omega
    have hP_fu_er_wu : 1 ≤ ((P_fu.erase v).map wu).sum := by
      have hms_er : (v ::ₘ ((P_fu.erase v : List (Fin (M - 1))) : Multiset (Fin (M - 1)))) = (P_fu : Multiset (Fin (M - 1))) :=
        Multiset.cons_erase (Multiset.mem_coe.mpr hv_mem)
      have hfilt := congrArg (fun m : Multiset (Fin (M - 1)) => (m.filter (fun u => 1 ≤ wu u)).card) hms_er
      rw [Multiset.filter_cons_of_pos (p := fun u => 1 ≤ wu u) _ hv_wu1, Multiset.card_cons, Multiset.filter_coe, Multiset.filter_coe,
        Multiset.coe_card, Multiset.coe_card] at hfilt
      have hne : (P_fu.erase v).filter (fun u => decide (1 ≤ wu u)) ≠ [] := by
        intro h; rw [h] at hfilt; simp at hfilt; clear * - hfilt hP_fu_2wu; omega
      rcases List.exists_mem_of_ne_nil _ hne with ⟨u2, hu2⟩
      have hu2m := (List.mem_filter.mp hu2).1
      have hu2w : 1 ≤ wu u2 := by simpa using (List.mem_filter.mp hu2).2
      exact le_trans hu2w (List.le_sum_of_mem (List.mem_map_of_mem hu2m))
    have htwo_tr : (∃ x ∈ P_em, cost v ≤ cost x) ∨ (l_em = 0 ∨ C0 + l_em < cost v ∨ C0 + l_em + cost v ≤ C0 + l_fu) := by
      rcases htr_em hP_fu_2wu with ⟨v1, v2, hv1, hv2, hp1, hp2', _, hor⟩
      have hv1_ge : cost v ≤ cost v1 := hv_min v1 (List.mem_filter.mpr ⟨hv1, hp1⟩)
      have hv2_ge : cost v ≤ cost v2 := hv_min v2 (List.mem_filter.mpr ⟨hv2, hp2'⟩)
      rcases hor with ⟨x, hx, hxv2⟩ | (h0 | hlt | hsum)
      · exact Or.inl ⟨x, hx, le_trans hv2_ge hxv2⟩
      · exact Or.inr (Or.inl h0)
      · by_cases heqv : v2 = v
        · subst heqv; exact Or.inr (Or.inr (Or.inl hlt))
        · have hv2_er : v2 ∈ P_fu.erase v := (List.mem_erase_of_ne heqv).mpr hv2
          have hms_er : (v ::ₘ ((P_fu.erase v : List (Fin (M - 1))) : Multiset (Fin (M - 1)))) = (P_fu : Multiset (Fin (M - 1))) :=
            Multiset.cons_erase (Multiset.mem_coe.mpr hv_mem)
          have hsum_er : cost v + ((P_fu.erase v).map cost).sum = (P_fu.map cost).sum := by
            simpa using congrArg (fun m : Multiset (Fin (M - 1)) => (m.map cost).sum) hms_er
          have hv2_le : cost v2 ≤ ((P_fu.erase v).map cost).sum := List.le_sum_of_mem (List.mem_map_of_mem hv2_er)
          exact Or.inr (Or.inr (Or.inr (by dsimp only [cost] at hsum_er hv2_le ⊢; clear * - hlt hsum_er hv2_le hsfu_le; omega)))
      · exact Or.inr (Or.inr (Or.inr (by dsimp only [cost] at hv1_ge ⊢; clear * - hsum hv1_ge; omega)))
    have hcv_le_sem : cost v ≤ C0 + l_em := by
      by_contra hgt
      have h1 : 2 * (C0 + l_em + 1) + 2 * (P_fu.length - 2) ≤ C0 + l_fu := by
        dsimp only [cost] at hgt hP_fu_2cost; clear * - hgt hP_fu_2cost hsfu_le; omega
      have h2 : P_em.length + 2 ≤ l_em := by clear * - hem_hi_gt hu0_eq hDm3 hlem_le; omega
      clear * - h1 h2 hl_ub; omega
    by_cases hlt : ((P_em.map ops).flatten.map s5OpDF).sum < (l_em - P_em.length) - u0
    · rcases s5_box_W0z_repair_lt hDm3 hu0_eq O wu ops hO_eq P_em P_fu nt v hP_ms hlem_le hlfu_le
          hsem_le hsfu_le hl_ub hem_w0 hem_hi_gt hv_mem hv_wu1 hP_fu_er_wu hP_em_ge3 hSem_ge2a
          hP_fu_2cost htwo_tr hcv_le_sem hw_fu_ge hlt with
        ⟨nP_em, nP_fu, hnms, hnl_em, hns_em, hnl_fu, hns_fu, hnw_em, hnw_fu, hov_em, hov_fu⟩
      exact ⟨nP_em, nP_fu, hnms, hnl_em, hns_em, hnl_fu, hns_fu, hnw_em, hnw_fu,
        fun _ => Or.inl hov_em, fun _ => hov_fu⟩
    · exact s5_box_W0z_repair_ge hDm3 hu0_eq O wu ops hO_eq hops_bd hO_ub P_em P_fu nt v f_em hf_em0
        hP_ms hlem_le hlfu_le hsem_le hsfu_le hl_ub.2 hem_w0 hem_hi_gt hv_mem hv_wu1 hP_fu_er_wu
        hP_em_wu0 hP_em_ge3 hP_fu_2cost hcv_le_sem hw_fu_ge hHi_eq (by clear * - hlt; omega) hlock hem_R_le


private lemma s5_box_W0z_repair {M p q t C0 Dm O0 u0 : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hMpq : M ≤ p + q - 2) (hC0 : C0 = t - M) (hDm3 : 3 ≤ Dm)
    (hu0_eq : u0 = Dm - 2)
    (ops0 : List S5Op) (hO0_eq : (ops0.map s5OpDF).sum = O0)
    (hbd0 : ∀ op ∈ ops0, 2 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (O W u_t : Fin (M - 1) → ℕ) (ops : Fin (M - 1) → List S5Op)
    (hO_eq : ∀ u, ((ops u).map s5OpDF).sum = O u)
    (hops_bd : ∀ u, ∀ op ∈ ops u, 2 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (hO_ub : ∀ u, O u ≤ O0 + Dm ∨ (O u ≤ O0 + Dm + 2 ∧ ∃ op ∈ ops u, s5OpDF op = 2))
    (hCap0_ge : 2 * (Dm - 1) ≤ u0 + ((List.finRange (M - 1)).map (fun u => W u + u_t u)).sum)
    (nt P1 P3 : List (Fin (M - 1)))
    (hnt_len : nt.length = M - 1)
    (hnt_ge2 : ∀ u ∈ nt, 2 ≤ 1 + O u + W u + u_t u)
    (hnt_sum : (nt.map (fun u => 1 + O u + W u + u_t u)).sum + (O0 + u0) = (p - 1) + (q - 1) + C0)
    (hnt_pw : List.Pairwise (fun a b =>
      2 * (1 + O a + W a + u_t a) + (if W a + u_t a = 0 then 1 else 0) ≥
      2 * (1 + O b + W b + u_t b) + (if W b + u_t b = 0 then 1 else 0)) nt)
    (hP_ms : (P1 : Multiset (Fin (M - 1))) + (P3 : Multiset (Fin (M - 1))) = (nt : Multiset (Fin (M - 1))))
    (hrun : s5TwoBinRun (fun u => 1 + O u + W u + u_t u) (p - 1) (C0 + p - 1) (q - 1) (C0 + q - 1)
      (fun Q1 Q3 _ => decide (C0 + q - 1 - (Q3.map (fun u => 1 + O u + W u + u_t u)).sum <
        C0 + p - 1 - (Q1.map (fun u => 1 + O u + W u + u_t u)).sum)) nt [] [] = some (P1, P3))
    (hW_tot_eq : (P1.map (fun u => W u + u_t u)).sum + (P3.map (fun u => W u + u_t u)).sum =
      ((List.finRange (M - 1)).map (fun u => W u + u_t u)).sum)
    (h2wu : 2 ≤ (nt.filter (fun u => decide (1 ≤ W u + u_t u))).length)
    (isP1_em : Bool)
    (hem_w0 : ((if isP1_em then P1 else P3).map (fun u => W u + u_t u)).sum = 0)
    (hem_hi_gt : u0 < (if isP1_em then p - 1 - P1.length else q - 1 - P3.length))
    (hem_R_le : (if isP1_em then p - 1 - P1.length else q - 1 - P3.length) <
        (((if isP1_em then P1 else P3).map ops).flatten.map s5OpDF).sum →
      ((s5Greedy1D s5OpDF (if isP1_em then p - 1 - P1.length else q - 1 - P3.length)
        (s5SortBy s5OpDF (((if isP1_em then P1 else P3).map ops).flatten)) 0).2.map s5OpDF).sum ≤ C0) :
    ∃ (P1' P3' : List (Fin (M - 1))) (pl0 pl1 pl3 : List (S5Op × Fin 3)),
      (P1' : Multiset (Fin (M - 1))) + (P3' : Multiset (Fin (M - 1))) = (nt : Multiset (Fin (M - 1))) ∧
      P1'.length ≤ p - 1 ∧ P3'.length ≤ q - 1 ∧
      (pl0.map Prod.fst : Multiset S5Op) = (ops0 : Multiset S5Op) ∧
      (pl1.map Prod.fst : Multiset S5Op) = (((P1'.map ops).flatten) : Multiset S5Op) ∧
      (pl3.map Prod.fst : Multiset S5Op) = (((P3'.map ops).flatten) : Multiset S5Op) ∧
      (∀ z ∈ pl1, z.2 = 0 ∨ z.2 = 1) ∧ (∀ z ∈ pl3, z.2 = 0 ∨ z.2 = 2) ∧
      let Cap0 := u0 + (P1'.map (fun u => W u + u_t u)).sum + (P3'.map (fun u => W u + u_t u)).sum
      let Cap1 := u0 + (P1'.map (fun u => W u + u_t u)).sum
      let Cap2 := u0 + (P3'.map (fun u => W u + u_t u)).sum
      let F0 := (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
        (pl1.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
        (pl3.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum
      let F1 := (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum +
        (pl1.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum
      let F2 := (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum +
        (pl3.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum
      C0 - Cap0 ≤ F0 ∧ F0 ≤ C0 ∧
      (p - 1 - P1'.length) - Cap1 ≤ F1 ∧ F1 ≤ p - 1 - P1'.length ∧
      (q - 1 - P3'.length) - Cap2 ≤ F2 ∧ F2 ≤ q - 1 - P3'.length := by
  let wu : Fin (M - 1) → ℕ := fun u => W u + u_t u
  have hC0_pos : 1 ≤ C0 := by clear * - hMt1 hC0; omega
  have hsound := (s5TwoBinRun_sound (fun u => 1 + O u + W u + u_t u) (p - 1) (C0 + p - 1) (q - 1) (C0 + q - 1) _ nt [] []
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)).1 P1 P3 hrun
  rcases hsound with ⟨_, hP1l, hP1s, hP3l, hP3s⟩
  have hcost_conv : ∀ L : List (Fin (M - 1)),
      (L.map (fun u => 1 + O u + wu u)).sum = (L.map (fun u => 1 + O u + W u + u_t u)).sum := by
    intro L; induction L with
    | nil => simp
    | cons a r ih => simp only [List.map_cons, List.sum_cons, ih]; dsimp only [wu]; clear * -; omega
  have hP_len_sum : P1.length + P3.length = M - 1 := by
    have := congrArg Multiset.card hP_ms; simp at this; clear * - this hnt_len; omega
  have hnt_pw_cost : List.Pairwise (fun a b => 1 + O a + W a + u_t a ≥ 1 + O b + W b + u_t b) nt :=
    hnt_pw.imp (fun {a b} h => by clear * - h; split_ifs at h <;> omega)
  have htr := s5_box_two_in_bin_trace (fun u => 1 + O u + W u + u_t u) (fun u => decide (1 ≤ wu u))
    nt [] [] P1 P3 hnt_pw_cost (fun _ h => by simp at h) (fun _ h => by simp at h)
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) hrun
  have hnt_ge2' : ∀ u ∈ nt, 2 ≤ 1 + O u + wu u := fun u hu => by have h := hnt_ge2 u hu; dsimp only [wu]; clear * - h; omega
  have hnt_sum' : (nt.map (fun u => 1 + O u + wu u)).sum + (O0 + u0) = (p - 1) + (q - 1) + C0 := by
    rw [hcost_conv]; exact hnt_sum
  have hP1s' : (P1.map (fun u => 1 + O u + wu u)).sum ≤ C0 + (p - 1) := by
    rw [hcost_conv]; clear * - hP1s hp2 hC0_pos; omega
  have hP3s' : (P3.map (fun u => 1 + O u + wu u)).sum ≤ C0 + (q - 1) := by
    rw [hcost_conv]; clear * - hP3s hq3 hC0_pos; omega
  have heq_cap : ∀ L : List (Fin (M - 1)), 0 + (L.map (fun u => W u + u_t u)).sum + u0 + 0 + 0 =
      u0 + (L.map (fun u => W u + u_t u)).sum := fun _ => by clear * -; omega
  cases isP1_em
  · simp only [Bool.false_eq_true, ↓reduceIte] at hem_w0 hem_hi_gt hem_R_le
    rcases s5_box_W0z_repair_core hDm3 hu0_eq ops0 hO0_eq hbd0 O wu ops hO_eq hops_bd hO_ub hCap0_ge
        P3 P1 nt 2 1 (by decide) (by decide) (by decide) (by rw [add_comm]; exact hP_ms) hnt_ge2'
        (by clear * - hnt_sum'; omega) hP3l hP1l hP3s' hP1s'
        ⟨by clear * - hP_len_sum hpq hqt hC0 hM3 hp2 hq3; omega,
         by clear * - hP_len_sum hpq hqt hC0 hM3 hp2 hq3; omega⟩
        (by dsimp only [wu]; clear * - hW_tot_eq hem_w0; omega) h2wu hem_w0 hem_hi_gt hem_R_le
        (fun h2 => by
          rcases htr.1 (by simp) h2 with ⟨v1, v2, hv1, hv2, hp1, hp2', h21, hor⟩
          refine ⟨v1, v2, hv1, hv2, hp1, hp2', by dsimp only [wu]; clear * - h21; omega, ?_⟩
          rcases hor with ⟨x, hx, hxv2⟩ | ⟨_, h0 | hlt | hsum⟩
          · exact Or.inl ⟨x, hx, by dsimp only [wu]; clear * - hxv2; omega⟩
          · exact Or.inr (Or.inl h0)
          · exact Or.inr (Or.inr (Or.inl (by dsimp only [wu]; clear * - hlt hq3; omega)))
          · exact Or.inr (Or.inr (Or.inr (by dsimp only [wu]; clear * - hsum hp2 hq3; omega)))) with
      ⟨pl0, pl_em, pl_fu, hf0, hfem, hffu, ha_em, ha_fu, h0lo, h0hi, hemlo, hemhi, hfulo, hfuhi⟩ |
      ⟨nP_em, nP_fu, hnms, hnl_em, hns_em, hnl_fu, hns_fu, hnw_em, hnw_fu, hov_em, hov_fu⟩
    · refine ⟨P1, P3, pl0, pl_fu, pl_em, hP_ms, hP1l, hP3l, hf0, hffu, hfem, ha_fu, ha_em, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [wu] at h0lo; clear * - h0lo hem_w0; omega
      · clear * - h0hi; omega
      · dsimp only [wu] at hfulo; exact hfulo
      · exact hfuhi
      · clear * - hemlo hem_w0; omega
      · exact hemhi
    · rcases s5_box_W0z_finish_core hM3 hp2 hq3 hMt1 hMpq hC0 hDm3 hu0_eq ops0 hO0_eq hbd0
          O W u_t ops hO_eq hops_bd hCap0_ge nt P1 P3 hnt_len hnt_sum hP_ms hW_tot_eq
          nP_fu nP_em (by rw [add_comm]; exact hnms) hnl_fu (by rw [← hcost_conv]; exact hns_fu)
          hnl_em (by rw [← hcost_conv]; exact hns_em) hnw_fu hnw_em
          (fun h1 => Or.inl (Or.inl (hov_fu h1)))
          (fun h3 => by
            rcases hov_em h3 with hd | ⟨h2, pl3, hf3, hfa3, h03, h23, hlo3⟩
            · exact Or.inl (Or.inl hd)
            · exact Or.inr ⟨h2, pl3, hf3, hfa3, h03, h23, by rw [heq_cap nP_em]; exact hlo3⟩) with
        ⟨P1', P3', pl0, pl1, pl3, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
      exact ⟨P1', P3', pl0, pl1, pl3, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
  · simp only [↓reduceIte] at hem_w0 hem_hi_gt hem_R_le
    rcases s5_box_W0z_repair_core hDm3 hu0_eq ops0 hO0_eq hbd0 O wu ops hO_eq hops_bd hO_ub hCap0_ge
        P1 P3 nt 1 2 (by decide) (by decide) (by decide) hP_ms hnt_ge2' hnt_sum' hP1l hP3l hP1s' hP3s'
        ⟨by clear * - hP_len_sum hpq hqt hC0 hM3 hp2 hq3; omega,
         by clear * - hP_len_sum hpq hqt hC0 hM3 hp2 hq3; omega⟩
        (by dsimp only [wu]; clear * - hW_tot_eq hem_w0; omega) h2wu hem_w0 hem_hi_gt hem_R_le
        (fun h2 => by
          rcases htr.2.1 (by simp) h2 with ⟨v1, v2, hv1, hv2, hp1, hp2', h21, hor⟩
          refine ⟨v1, v2, hv1, hv2, hp1, hp2', by dsimp only [wu]; clear * - h21; omega, ?_⟩
          rcases hor with ⟨x, hx, hxv2⟩ | ⟨_, h0 | hlt | hsum⟩
          · exact Or.inl ⟨x, hx, by dsimp only [wu]; clear * - hxv2; omega⟩
          · exact Or.inr (Or.inl h0)
          · exact Or.inr (Or.inr (Or.inl (by dsimp only [wu]; clear * - hlt hp2; omega)))
          · exact Or.inr (Or.inr (Or.inr (by dsimp only [wu]; clear * - hsum hp2 hq3; omega)))) with
      ⟨pl0, pl_em, pl_fu, hf0, hfem, hffu, ha_em, ha_fu, h0lo, h0hi, hemlo, hemhi, hfulo, hfuhi⟩ |
      ⟨nP_em, nP_fu, hnms, hnl_em, hns_em, hnl_fu, hns_fu, hnw_em, hnw_fu, hov_em, hov_fu⟩
    · refine ⟨P1, P3, pl0, pl_em, pl_fu, hP_ms, hP1l, hP3l, hf0, hfem, hffu, ha_em, ha_fu, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [wu] at h0lo; clear * - h0lo hem_w0; omega
      · exact h0hi
      · clear * - hemlo hem_w0; omega
      · exact hemhi
      · dsimp only [wu] at hfulo; exact hfulo
      · exact hfuhi
    · rcases s5_box_W0z_finish_core hM3 hp2 hq3 hMt1 hMpq hC0 hDm3 hu0_eq ops0 hO0_eq hbd0
          O W u_t ops hO_eq hops_bd hCap0_ge nt P1 P3 hnt_len hnt_sum hP_ms hW_tot_eq
          nP_em nP_fu hnms hnl_em (by rw [← hcost_conv]; exact hns_em)
          hnl_fu (by rw [← hcost_conv]; exact hns_fu) hnw_em hnw_fu
          (fun h1 => by
            rcases hov_em h1 with hd | ⟨h2, pl1, hf1, hfa1, h01, h11, hlo1⟩
            · exact Or.inl (Or.inl hd)
            · exact Or.inr ⟨h2, pl1, hf1, hfa1, h01, h11, by rw [heq_cap nP_em]; exact hlo1⟩)
          (fun h3 => Or.inl (Or.inl (hov_fu h3))) with
        ⟨P1', P3', pl0, pl1, pl3, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
      exact ⟨P1', P3', pl0, pl1, pl3, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩


private lemma s5_box_hi0_pack (ops0 ops_z ops_oth : List S5Op)
    {Dm hi0 hi_oth Cap0 Cap_oth n0 δ : ℕ}
    (f_z f_oth : Fin 3) (hf_z0 : f_z ≠ 0) (hf_oth0 : f_oth ≠ 0) (hf_ne : f_z ≠ f_oth)
    (hDm2 : 2 ≤ Dm) (hδ : δ ≤ 1)
    (hbd0 : ∀ op ∈ ops0, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (hbd_oth : ∀ op ∈ ops_oth, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (hCap0 : 2 * (Dm - 1) ≤ Cap0) (hCap_oth : Dm - 1 ≤ Cap_oth)
    (hCap_oth_n0 : Dm - 1 ≤ Cap_oth + δ - n0) (hn0_le : n0 ≤ hi_oth + δ)
    (hOz_le : (ops_z.map s5OpDF).sum ≤ hi0)
    (hOz_cap : (ops_z.map s5OpDF).sum + Cap0 + n0 ≤ hi0 + Cap_oth + δ)
    (hsum : hi0 + hi_oth + δ = (ops0.map s5OpDF).sum + (ops_z.map s5OpDF).sum +
      (ops_oth.map s5OpDF).sum + Cap0 + n0) :
    ∃ pl0 pl_z pl_oth : List (S5Op × Fin 3),
      (pl0.map Prod.fst : Multiset S5Op) = (ops0 : Multiset S5Op) ∧
      (pl_z.map Prod.fst : Multiset S5Op) = (ops_z : Multiset S5Op) ∧
      (pl_oth.map Prod.fst : Multiset S5Op) = (ops_oth : Multiset S5Op) ∧
      (∀ p ∈ pl_z, p.2 = 0 ∨ p.2 = f_z) ∧
      (∀ p ∈ pl_oth, p.2 = 0 ∨ p.2 = f_oth) ∧
      let F0 := (pl0.map (fun p : S5Op × Fin 3 => if p.2 = 0 then s5OpDF p.1 else 0)).sum +
        (pl_z.map (fun p : S5Op × Fin 3 => if p.2 = 0 then s5OpDF p.1 else 0)).sum +
        (pl_oth.map (fun p : S5Op × Fin 3 => if p.2 = 0 then s5OpDF p.1 else 0)).sum
      let Fz := (pl0.map (fun p : S5Op × Fin 3 => if p.2 = f_z then s5OpDF p.1 else 0)).sum +
        (pl_z.map (fun p : S5Op × Fin 3 => if p.2 = f_z then s5OpDF p.1 else 0)).sum
      let Foth := (pl0.map (fun p : S5Op × Fin 3 => if p.2 = f_oth then s5OpDF p.1 else 0)).sum +
        (pl_oth.map (fun p : S5Op × Fin 3 => if p.2 = f_oth then s5OpDF p.1 else 0)).sum
      hi0 - Cap0 ≤ F0 ∧ F0 ≤ hi0 ∧
      Fz = 0 ∧
      hi_oth - Cap_oth ≤ Foth ∧ Foth ≤ hi_oth := by
  let Oz := (ops_z.map s5OpDF).sum
  let T := (ops0.map s5OpDF).sum + (ops_oth.map s5OpDF).sum
  let L_all := ops0 ++ ops_oth
  let target := min (hi0 - Oz) (T - (hi_oth - Cap_oth))
  have hL_sum : (L_all.map s5OpDF).sum = T := by simp [L_all, T]
  have hL_bd : ∀ op ∈ L_all, s5OpDF op ≤ Dm := fun op hop => by
    rcases List.mem_append.mp hop with h | h; exact (hbd0 op h).2; exact (hbd_oth op h).2
  have hgr := s5Greedy1D_props s5OpDF target L_all 0 (Nat.zero_le _)
  let pl_all := s5Greedy1DPlace s5OpDF target 0 f_oth L_all 0
  have hpl_p := s5Greedy1DPlace_props s5OpDF target 0 f_oth hf_oth0.symm L_all 0
  let pl0 := pl_all.take ops0.length
  let pl_oth := pl_all.drop ops0.length
  let pl_z := ops_z.map (fun op => (op, (0 : Fin 3)))
  have hsplit : pl0 ++ pl_oth = pl_all := List.take_append_drop ops0.length pl_all
  have hpl0_fst : pl0.map Prod.fst = ops0 := by
    have h1 := congrArg (List.take ops0.length) hpl_p.1
    rw [← List.map_take, List.take_left] at h1; exact h1
  have hpl_oth_fst : pl_oth.map Prod.fst = ops_oth := by
    have h1 := congrArg (List.drop ops0.length) hpl_p.1
    rw [← List.map_drop, List.drop_left] at h1; exact h1
  let A_sum := ((s5Greedy1D s5OpDF target L_all 0).1.map s5OpDF).sum
  let B_sum := ((s5Greedy1D s5OpDF target L_all 0).2.map s5OpDF).sum
  have hAB : A_sum + B_sum = T := by
    have h1 := congrArg (fun m : Multiset S5Op => (m.map s5OpDF).sum) hgr.1
    simpa [Multiset.map_add, Multiset.sum_add, A_sum, B_sum, hL_sum] using h1
  have hA_le : A_sum ≤ target := by simpa [A_sum] using hgr.2.1
  have hA_lb : (target - (Dm - 1) ≤ A_sum ∧ target < T) ∨ B_sum = 0 := by
    cases hB : (s5Greedy1D s5OpDF target L_all 0).2 with
    | nil => right; simp [B_sum, hB]
    | cons x _ =>
      left
      have hx_in : x ∈ L_all := Multiset.mem_coe.mp (hgr.1 ▸ Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr (by simp [hB]))))
      have hx_gt := hgr.2.2 x (by simp [hB])
      have hx_le := hL_bd x hx_in
      have hx_leB : s5OpDF x ≤ B_sum := by dsimp only [B_sum]; rw [hB]; simp
      dsimp only [A_sum] at hx_gt hAB ⊢
      exact ⟨by clear * - hx_gt hx_le hDm2; omega, by clear * - hx_gt hx_leB hAB; omega⟩
  have h0_sp : (pl0.map (fun p : S5Op × Fin 3 => if p.2 = 0 then s5OpDF p.1 else 0)).sum +
      (pl_oth.map (fun p : S5Op × Fin 3 => if p.2 = 0 then s5OpDF p.1 else 0)).sum = A_sum := by
    rw [← List.sum_append, ← List.map_append, hsplit]; exact hpl_p.2.2.1
  have hoth_sp : (pl0.map (fun p : S5Op × Fin 3 => if p.2 = f_oth then s5OpDF p.1 else 0)).sum +
      (pl_oth.map (fun p : S5Op × Fin 3 => if p.2 = f_oth then s5OpDF p.1 else 0)).sum = B_sum := by
    rw [← List.sum_append, ← List.map_append, hsplit]; exact hpl_p.2.2.2.1
  have hpl0_z0 : (pl0.map (fun p : S5Op × Fin 3 => if p.2 = f_z then s5OpDF p.1 else 0)).sum = 0 := by
    have hall0 := hpl_p.2.2.2.2 f_z hf_z0 hf_ne
    change (pl_all.map (fun p : S5Op × Fin 3 => if p.2 = f_z then s5OpDF p.1 else 0)).sum = 0 at hall0
    rw [← hsplit, List.map_append, List.sum_append] at hall0; omega
  have hplz_0 : (pl_z.map (fun p : S5Op × Fin 3 => if p.2 = 0 then s5OpDF p.1 else 0)).sum = Oz := by
    simp only [pl_z, Oz, List.map_map, Function.comp_def, ↓reduceIte]
  have hplz_z : (pl_z.map (fun p : S5Op × Fin 3 => if p.2 = f_z then s5OpDF p.1 else 0)).sum = 0 := by
    simp only [pl_z, List.map_map, Function.comp_def, if_neg hf_z0.symm, List.map_const', List.sum_replicate, smul_zero]
  have hslack : T + Cap0 + n0 = (hi0 - Oz) + hi_oth + δ := by
    dsimp only [T, Oz] at *; clear * - hsum hOz_le; omega
  have hhi_le_T : hi_oth - Cap_oth ≤ T := by
    dsimp only [T, Oz] at hslack ⊢; clear * - hslack hOz_cap hOz_le; omega
  refine ⟨pl0, pl_z, pl_oth, by rw [hpl0_fst], by simp [pl_z, Function.comp_def], by rw [hpl_oth_fst],
    fun p hp => by rcases List.mem_map.mp hp with ⟨_, _, rfl⟩; exact Or.inl rfl,
    fun p hp => hpl_p.2.1 p (by change p ∈ pl_all; rw [← hsplit]; exact List.mem_append_right _ hp),
    ?_, ?_, by rw [hpl0_z0, hplz_z], ?_, ?_⟩
  · rw [add_right_comm, h0_sp, hplz_0]
    rcases hA_lb with ⟨hlb, ht_lt⟩ | hBz
    · dsimp only [target] at hlb ht_lt
      clear * - hlb ht_lt hslack hOz_le hCap0 hCap_oth hCap_oth_n0 hDm2 hδ; omega
    · clear * - hBz hAB hslack hOz_le hn0_le; omega
  · rw [add_right_comm, h0_sp, hplz_0]
    dsimp only [target] at hA_le; clear * - hA_le hOz_le; omega
  · rw [hoth_sp]
    dsimp only [target] at hA_le; clear * - hA_le hAB hhi_le_T; omega
  · rw [hoth_sp]
    rcases hA_lb with ⟨hlb, ht_lt⟩ | hBz
    · dsimp only [target] at hlb ht_lt
      clear * - hlb ht_lt hAB hslack hOz_le hCap0 hCap_oth hDm2 hδ; omega
    · clear * - hBz; omega


private lemma s5_box_hi_zero_pack_core (ops0 ops_z ops_oth : List S5Op)
    {Dm C0 hi_oth Cap0 Cap_oth n0 : ℕ} (fz foth : Fin 3)
    (hfz0 : fz ≠ 0) (hfoth0 : foth ≠ 0) (hdiff : fz ≠ foth) (hDm3 : 3 ≤ Dm)
    (hbd0 : ∀ op ∈ ops0, 2 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (hbdo : ∀ op ∈ ops_oth, 2 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (hCap0 : 2 * (Dm - 1) ≤ Cap0)
    (hCap_oth_n0 : 0 < hi_oth - Cap_oth → Dm - 1 ≤ Cap_oth - n0)
    (hn0_le : n0 ≤ hi_oth)
    (hOz_cap : (ops_z.map s5OpDF).sum + Cap0 + n0 ≤ C0 + Cap_oth)
    (hhi_eq : C0 + hi_oth = (ops0.map s5OpDF).sum + (ops_z.map s5OpDF).sum +
      (ops_oth.map s5OpDF).sum + Cap0 + n0)
    (hov_z : 0 < (ops_z.map s5OpDF).sum →
      ((s5Greedy1D s5OpDF 0 (s5SortBy s5OpDF ops_z) 0).2.map s5OpDF).sum ≤ C0) :
    ∃ (pl0 pl_z pl_oth : List (S5Op × Fin 3)),
      (pl0.map Prod.fst : Multiset S5Op) = (ops0 : Multiset S5Op) ∧
      (pl_z.map Prod.fst : Multiset S5Op) = (ops_z : Multiset S5Op) ∧
      (pl_oth.map Prod.fst : Multiset S5Op) = (ops_oth : Multiset S5Op) ∧
      (∀ z ∈ pl_z, z.2 = 0 ∨ z.2 = fz) ∧ (∀ z ∈ pl_oth, z.2 = 0 ∨ z.2 = foth) ∧
      C0 - Cap0 ≤ (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
        (pl_z.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
        (pl_oth.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum ∧
      (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
        (pl_z.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
        (pl_oth.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum ≤ C0 ∧
      (pl0.map (fun z : S5Op × Fin 3 => if z.2 = fz then s5OpDF z.1 else 0)).sum +
        (pl_z.map (fun z : S5Op × Fin 3 => if z.2 = fz then s5OpDF z.1 else 0)).sum = 0 ∧
      hi_oth - Cap_oth ≤ (pl0.map (fun z : S5Op × Fin 3 => if z.2 = foth then s5OpDF z.1 else 0)).sum +
        (pl_oth.map (fun z : S5Op × Fin 3 => if z.2 = foth then s5OpDF z.1 else 0)).sum ∧
      (pl0.map (fun z : S5Op × Fin 3 => if z.2 = foth then s5OpDF z.1 else 0)).sum +
        (pl_oth.map (fun z : S5Op × Fin 3 => if z.2 = foth then s5OpDF z.1 else 0)).sum ≤ hi_oth := by
  have hOz_le : (ops_z.map s5OpDF).sum ≤ C0 := by
    by_cases hpos : 0 < (ops_z.map s5OpDF).sum
    · have hs := s5SortBy_props s5OpDF ops_z
      have hsum_s : ((s5SortBy s5OpDF ops_z).map s5OpDF).sum = (ops_z.map s5OpDF).sum := by
        simpa using congrArg (fun m : Multiset S5Op => (m.map s5OpDF).sum) hs.1
      have hR := hov_z hpos
      have hgr := s5Greedy1D_props s5OpDF 0 (s5SortBy s5OpDF ops_z) 0 (Nat.zero_le _)
      have hG0 : ((s5Greedy1D s5OpDF 0 (s5SortBy s5OpDF ops_z) 0).1.map s5OpDF).sum = 0 := by
        have := hgr.2.1; clear * - this; omega
      have hGR := congrArg (fun m : Multiset S5Op => (m.map s5OpDF).sum) hgr.1
      simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_coe, Multiset.sum_coe] at hGR
      clear * - hsum_s hR hG0 hGR; omega
    · clear * - hpos; omega
  by_cases hge : Dm - 1 ≤ Cap_oth - n0
  · exact s5_box_hi0_pack ops0 ops_z ops_oth (Dm := Dm) (hi0 := C0) (hi_oth := hi_oth)
      (Cap0 := Cap0) (Cap_oth := Cap_oth) (n0 := n0) (δ := 0) fz foth hfz0 hfoth0 hdiff
      (by clear * - hDm3; omega) (Nat.zero_le 1)
      (fun op hop => ⟨by have := (hbd0 op hop).1; clear * - this; omega, (hbd0 op hop).2⟩)
      (fun op hop => ⟨by have := (hbdo op hop).1; clear * - this; omega, (hbdo op hop).2⟩)
      hCap0 (by clear * - hge; omega) (by clear * - hge; omega) (by clear * - hn0_le; omega)
      hOz_le (by clear * - hOz_cap; omega) (by clear * - hhi_eq; omega)
  · have hhi_le : hi_oth ≤ Cap_oth := by
      by_contra hgt; exact hge (hCap_oth_n0 (by clear * - hgt; omega))
    have hOtot_le : (ops0.map s5OpDF).sum + (ops_z.map s5OpDF).sum + (ops_oth.map s5OpDF).sum ≤ C0 := by
      clear * - hhi_eq hhi_le hge hCap0 hDm3; omega
    have hmap0 : ∀ L : List S5Op,
        ((L.map (fun op => (op, (0 : Fin 3)))).map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum =
        (L.map s5OpDF).sum := by
      intro L; induction L with | nil => simp | cons a r ih => simp only [List.map_cons, List.sum_cons, ↓reduceIte, ih]
    refine ⟨ops0.map (fun op => (op, 0)), ops_z.map (fun op => (op, 0)), ops_oth.map (fun op => (op, 0)),
      by simp [Function.comp_def], by simp [Function.comp_def], by simp [Function.comp_def],
      fun z hz => by rcases List.mem_map.mp hz with ⟨_, _, rfl⟩; exact Or.inl rfl,
      fun z hz => by rcases List.mem_map.mp hz with ⟨_, _, rfl⟩; exact Or.inl rfl, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hmap0, hmap0, hmap0]; clear * - hhi_eq hn0_le; omega
    · rw [hmap0, hmap0, hmap0]; exact hOtot_le
    · simp only [List.map_map, Function.comp_def, if_neg hfz0.symm, List.map_const', List.sum_replicate, smul_zero, add_zero]
    · simp only [List.map_map, Function.comp_def, if_neg hfoth0.symm, List.map_const', List.sum_replicate, smul_zero, add_zero]
      clear * - hhi_le; omega
    · simp only [List.map_map, Function.comp_def, if_neg hfoth0.symm, List.map_const', List.sum_replicate, smul_zero, add_zero]
      exact Nat.zero_le _


private abbrev S5Item.u1 (it : S5Item) : ℕ := s5ItemU1 it



private def mkDummyOp (w : Bool) (x : ℕ) : S5Op :=
  if x ≤ 1 then (if w then S5Op.attachC 2 [] else S5Op.attachW 2 [])
  else if w then S5Op.pairW 2 3 (List.replicate (x - 2) (S5Op.attachC 2 [])) []
  else S5Op.pairC 3 2 (List.replicate (x - 2) (S5Op.attachC 2 [])) []

private lemma mkDummyOp_props (w : Bool) (x : ℕ) (hx : 1 ≤ x) :
    (mkDummyOp w x).isW = w ∧ s5OpValid (mkDummyOp w x) ∧ s5OpDF (mkDummyOp w x) = x ∧
    ∀ y k, mkDummyOp w x ≠ S5Op.partC y k := by
  have hrep_v : ∀ m, s5OpsValid true (List.replicate m (S5Op.attachC 2 [])) := fun m => by
    induction m with | zero => trivial | succ m ih => exact ⟨rfl, ⟨le_rfl, trivial⟩, ih⟩
  have hrep_df : ∀ m, s5OpsDF (List.replicate m (S5Op.attachC 2 [])) = m := fun m => by
    induction m with
    | zero => rfl
    | succ m ih => simp only [List.replicate_succ, s5OpsDF, s5OpDF, add_zero, ih]; omega
  by_cases h1 : x ≤ 1
  · have hx1 : x = 1 := by omega
    subst hx1; cases w <;> simp [mkDummyOp, S5Op.isW, s5OpValid, s5OpsValid, s5OpDF, s5OpsDF]
  · cases w
    · refine ⟨by simp [mkDummyOp, h1, S5Op.isW],
        by simp [mkDummyOp, h1, s5OpValid, s5OpsValid, hrep_v],
        by simp [mkDummyOp, h1, s5OpDF, s5OpsDF, hrep_df]; omega,
        fun y k => by simp [mkDummyOp, h1]⟩
    · refine ⟨by simp [mkDummyOp, h1, S5Op.isW],
        by simp [mkDummyOp, h1, s5OpValid, s5OpsValid, hrep_v],
        by simp [mkDummyOp, h1, s5OpDF, s5OpsDF, hrep_df]; omega,
        fun y k => by simp [mkDummyOp, h1]⟩

private lemma mkDummyOps_props (w : Bool) (xs : List ℕ) (hxs : ∀ x ∈ xs, 1 ≤ x) :
    let ops := xs.map (mkDummyOp w)
    s5OpsValid w ops ∧ ops.map s5OpDF = xs ∧ (∀ op ∈ ops, ∀ y k, op ≠ S5Op.partC y k) := by
  induction xs with
  | nil => exact ⟨trivial, rfl, fun _ h => by simp at h⟩
  | cons x tl ih =>
    rcases ih (fun y hy => hxs y (by simp [hy])) with ⟨hv, hmap, hnp⟩
    rcases mkDummyOp_props w x (hxs x (by simp)) with ⟨hw, hvx, hdfx, hnpx⟩
    refine ⟨⟨hw, hvx, hv⟩, by simp [hdfx, hmap], fun op hop => by
      simp only [List.map_cons, List.mem_cons] at hop
      rcases hop with rfl | htl; exact hnpx; exact hnp op htl⟩

private lemma list_perm_to_equiv {α : Type*} :
    ∀ {L1 L2 : List α} (_hp : L1.Perm L2),
      ∃ σ : Perm (Fin L1.length), ∀ i : Fin L1.length,
        L1[i.val]'i.isLt = L2[(σ i).val]'(_hp.length_eq ▸ (σ i).isLt) := by
  intro L1 L2 hp
  induction hp with
  | nil => exact ⟨1, fun i => Fin.elim0 i⟩
  | @cons x l1 l2 h ih =>
    rcases ih with ⟨σ, hσ⟩
    let σ' : Perm (Fin (l1.length + 1)) :=
      { toFun := Fin.cases 0 (fun i => (σ i).succ)
        invFun := Fin.cases 0 (fun i => (σ.symm i).succ)
        left_inv := fun i => Fin.cases rfl (fun j => by simp) i
        right_inv := fun i => Fin.cases rfl (fun j => by simp) i }
    refine ⟨σ', fun i => Fin.cases rfl (fun j => by
      simpa [σ'] using hσ j) i⟩
  | @swap x y l =>
    let i0 : Fin (l.length + 2) := ⟨0, by omega⟩
    let i1 : Fin (l.length + 2) := ⟨1, by omega⟩
    refine ⟨Equiv.swap i0 i1, fun i => ?_⟩
    rcases i with ⟨k, hk⟩
    match k with
    | 0 => simp [i0, i1]
    | 1 => simp [i0, i1]
    | m + 2 =>
      have hne0 : (⟨m + 2, hk⟩ : Fin (l.length + 2)) ≠ i0 := by simp [i0]
      have hne1 : (⟨m + 2, hk⟩ : Fin (l.length + 2)) ≠ i1 := by simp [i1]
      simp [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
  | @trans l1 l2 l3 h12 h23 ih1 ih2 =>
    rcases ih1 with ⟨σ1, hσ1⟩
    rcases ih2 with ⟨σ2, hσ2⟩
    let e : Fin l1.length ≃ Fin l2.length := finCongr h12.length_eq
    let σ2' : Perm (Fin l1.length) := e.trans (σ2.trans e.symm)
    refine ⟨σ1.trans σ2', fun i => ?_⟩
    have h1 := hσ1 i
    have h2 := hσ2 (e (σ1 i))
    simpa [σ2', e] using h1.trans h2

private lemma list_finRange_filter_to_finset_card {N : ℕ} (P : Fin N → Fin 3) (k : Fin 3) :
    ((List.finRange N).filter (fun u => decide (P u = k))).length = (univ.filter (P · = k)).card := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange N).filter _)]
  congr 1; ext u; simp

private lemma list_nodup_filter_mem_iff {N : ℕ} (L : List (Fin N)) (hnd : L.Nodup) (P : Fin N → Fin 3) (k : Fin 3)
    (hiff : ∀ u, P u = k ↔ u ∈ L) :
    L.length = (univ.filter (P · = k)).card ∧
    ∀ (f : Fin N → ℕ), (L.map f).sum = ∑ u ∈ univ.filter (P · = k), f u := by
  have hfe : L.toFinset = univ.filter (P · = k) := by
    ext u; simp [hiff u]
  refine ⟨by rw [← List.toFinset_card_of_nodup hnd, hfe], fun f => ?_⟩
  rw [← Multiset.sum_coe, ← Multiset.map_coe, ← hfe, Finset.sum_eq_multiset_sum, List.toFinset_val, List.dedup_eq_self.mpr hnd]

private lemma card_fin_filter_eq_list_filter_length {α : Type*} {m : ℕ} (L : List α) (hL : L.length = m) (p : α → Bool) :
    (univ.filter (fun i : Fin m => p (L[i.val]'(hL.symm ▸ i.isLt)) = true)).card =
    (L.filter p).length := by
  induction L generalizing m with
  | nil => subst hL; simp
  | cons a tl ih =>
    cases m with
    | zero => simp at hL
    | succ m' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hL
      rw [Finset.card_filter, Fin.sum_univ_succ, List.filter_cons]
      have htail : (∑ i : Fin m', if p ((a :: tl)[i.succ.val]'(by simp [hL])) = true then 1 else 0) =
          (univ.filter (fun i : Fin m' => p (tl[i.val]'(hL.symm ▸ i.isLt)) = true)).card := by
        rw [Finset.card_filter]; rfl
      rw [htail, ih hL]
      cases hp : p a <;> simp [hp, Nat.add_comm]

private lemma list_count_eq_card_fin_filter {α : Type*} [DecidableEq α] {m : ℕ} (L : List α) (hL : L.length = m) (x : α) :
    L.count x = (univ.filter (fun i : Fin m => L[i.val]'(hL.symm ▸ i.isLt) = x)).card := by
  induction L generalizing m with
  | nil => subst hL; simp
  | cons a tl ih =>
    cases m with
    | zero => simp at hL
    | succ m' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hL
      rw [List.count_cons, Finset.card_filter, Fin.sum_univ_succ]
      have htl : (∑ j : Fin m', if (a :: tl)[j.succ.val]'(by simp [hL]) = x then 1 else 0) =
          (univ.filter (fun j : Fin m' => tl[j.val]'(hL.symm ▸ j.isLt) = x)).card := by
        rw [Finset.card_filter]; rfl
      rw [htl, ← ih hL]
      by_cases hax : a = x <;> simp [hax, Nat.add_comm]


private def S5BoxCert (_d p q t b₁ c₁ d_00 : ℕ) (eb_int ec_int : List ℕ) (b_cur c_in : List S5Item) : Prop :=
  ∀ (n : ℕ) (hbn : b_cur.length = n + 3) (hcn : c_in.length = n + 3)
    (hebn : eb_int.length = n + 2) (hecn : ec_int.length = n + 2),
    ∃ (m : Fin 3 → ℕ) (P : Fin (n + 2) → Fin 3) (tg : Bool → Fin (n + 3) → List (Fin 3)),
      let U k := univ.filter (P · = k)
      let O (s : Bool) (i : Fin (n + 3)) := (if s then b_cur[i.val]'(by omega) else c_in[i.val]'(by omega)).ops.map s5OpDF
      let F k := (U k).card + (U (k + 2)).card + 1 +
        (∑ s : Bool, ∑ i : Fin (n + 3), (((O s i).zip (tg s i)).map (fun z => if z.2 = k then z.1 else 0)).sum) + m k
      (∀ s i, (tg s i).length = (O s i).length) ∧ ((U 0).card = 0 ∨ (U 1).card = 0 ∨ (U 2).card = 0 ∨ d_00 = 0) ∧
      (∀ s u, ∀ f ∈ tg s u.succ, f ≠ P u + 2) ∧ (∑ k, m k) = b₁ + c₁ ∧ F 0 = t ∧ F 1 = p ∧ F 2 = q ∧
      ∀ k, (∑ u ∈ U k, (eb_int[u.val]'(by omega) + ec_int[u.val]'(by omega))) ≤ m k + m (k + 1)

private lemma s5_originA1_apply_theta {d M p q t sr b₁ c₁ l₁ l₂ l₃ m0 m1 m2
    d_00 d_start d_end eb0 ec0 : ℕ}
    (_hM3 : 3 ≤ M) (hl1 : 1 ≤ l₁) (hl2 : 1 ≤ l₂) (hl3 : 1 ≤ l₃)
    (_hM_eq : M = l₁ + l₂ + l₃ - 2) (hd00_ok : l₁ = 1 ∨ l₂ = 1 ∨ l₃ = 1 ∨ d_00 = 0)
    (b_cur c_in : List S5Item)
    (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (_hb_all : ∀ it ∈ b_cur, it.valid true) (_hc_all : ∀ it ∈ c_in, it.valid false)
    (wOps0 cOps0 : List (S5Op × Fin 3))
    (hw0_map : wOps0.map Prod.fst = (b_cur[0]'(by clear * - hblen _hM3; omega)).ops)
    (hc0_map : cOps0.map Prod.fst = (c_in[0]'(by clear * - hclen _hM3; omega)).ops)
    (wOpsI cOpsI : Fin (M - 1) → List (S5Op × Fin 3))
    (hwI_map : ∀ u : Fin (M - 1), (wOpsI u).map Prod.fst = (b_cur[u.val + 1]'(by clear * - hblen u; omega)).ops)
    (hcI_map : ∀ u : Fin (M - 1), (cOpsI u).map Prod.fst = (c_in[u.val + 1]'(by clear * - hclen u; omega)).ops)
    (_js _je : Fin (M - 1)) (_d_int eb_int ec_int : List ℕ)
    (_hdil : _d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1)
    (_hd_tot : d_00 + d_start + d_end + _d_int.sum = sr)
    (_hb0_eq : 3 + d_00 + d_start + eb0 = (b_cur[0]'(by clear * - hblen _hM3; omega)).deg)
    (_hc0_eq : 3 + d_00 + d_end + ec0 = (c_in[0]'(by clear * - hclen _hM3; omega)).deg)
    (_hpt : ∀ i (hi : i < M - 1),
      2 + _d_int[i]'(by clear * - _hdil hi; omega) + (if i = _je.val then d_end else 0) + eb_int[i]'(by clear * - hebl hi; omega) =
        (b_cur[i + 1]'(by clear * - hblen hi; omega)).deg ∧
      2 + _d_int[i]'(by clear * - _hdil hi; omega) + (if i = _js.val then d_start else 0) + ec_int[i]'(by clear * - hecl hi; omega) =
        (c_in[i + 1]'(by clear * - hclen hi; omega)).deg)
    (_heb_tot : eb0 + eb_int.sum = c₁) (_hec_tot : ec0 + ec_int.sum = b₁)
    (_hjs_ne : 0 < d_start → 0 < d_end → _js ≠ _je)
    (P1_0 P2_0 P3_0 : List (Fin (M - 1)))
    (hP1l : P1_0.length = l₁ - 1) (hP2l : P2_0.length = l₂ - 1) (hP3l : P3_0.length = l₃ - 1)
    (hP_ms : (P1_0 : Multiset (Fin (M - 1))) + (P2_0 : Multiset (Fin (M - 1))) +
      (P3_0 : Multiset (Fin (M - 1))) = (List.finRange (M - 1) : Multiset (Fin (M - 1))))
    (hP1_t : ∀ u ∈ P1_0, (∀ p ∈ wOpsI u, p.2.val = 0 ∨ p.2.val = 1) ∧
      (∀ p ∈ cOpsI u, p.2.val = 0 ∨ p.2.val = 1))
    (hP2_t : ∀ u ∈ P2_0, (∀ p ∈ wOpsI u, p.2.val = 1 ∨ p.2.val = 2) ∧
      (∀ p ∈ cOpsI u, p.2.val = 1 ∨ p.2.val = 2))
    (hP3_t : ∀ u ∈ P3_0, (∀ p ∈ wOpsI u, p.2.val = 2 ∨ p.2.val = 0) ∧
      (∀ p ∈ cOpsI u, p.2.val = 2 ∨ p.2.val = 0))
    (hF0 : (l₁ + l₃ - 1) +
      (wOps0.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
      (cOps0.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
      (∑ u : Fin (M - 1), ((wOpsI u).map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum) +
      (∑ u : Fin (M - 1), ((cOpsI u).map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum) + m0 = t)
    (hF1 : (l₁ + l₂ - 1) +
      (wOps0.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum +
      (cOps0.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum +
      (∑ u : Fin (M - 1), ((wOpsI u).map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum) +
      (∑ u : Fin (M - 1), ((cOpsI u).map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum) + m1 = p)
    (hF2 : (l₂ + l₃ - 1) +
      (wOps0.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum +
      (cOps0.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum +
      (∑ u : Fin (M - 1), ((wOpsI u).map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum) +
      (∑ u : Fin (M - 1), ((cOpsI u).map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum) + m2 = q)
    (hE_eq : m0 + m1 + m2 = b₁ + c₁)
    (hW1 : (P1_0.map (fun u : Fin (M - 1) => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt))).sum ≤ m0 + m1)
    (hW2 : (P2_0.map (fun u : Fin (M - 1) => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt))).sum ≤ m1 + m2)
    (hW3 : (P3_0.map (fun u : Fin (M - 1) => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt))).sum ≤ m2 + m0)
    (_hd : d = p + q + t + sr + s5ItemsDS b_cur + s5ItemsDS c_in) :
    S5BoxCert d p q t b₁ c₁ d_00 eb_int ec_int b_cur c_in := by
  intro n hbn _ _ _
  have hMn : M = n + 3 := hblen.symm.trans hbn
  subst hMn
  change List (Fin (n + 2)) at P1_0 P2_0 P3_0
  change Fin (n + 2) → List (S5Op × Fin 3) at wOpsI cOpsI
  have hnodup_all : ((P1_0 : Multiset (Fin (n + 2))) + (P2_0 : Multiset (Fin (n + 2))) + (P3_0 : Multiset (Fin (n + 2)))).Nodup := by
    change (P1_0 : Multiset (Fin (n + 2))) + (P2_0 : Multiset (Fin (n + 2))) + (P3_0 : Multiset (Fin (n + 2))) = (List.finRange (n + 2) : Multiset (Fin (n + 2))) at hP_ms
    rw [hP_ms]; exact Multiset.coe_nodup.mpr (List.nodup_finRange (n + 2))
  have hnd1 : P1_0.Nodup := Multiset.coe_nodup.mp (Multiset.nodup_of_le (Multiset.le_add_right _ _ |>.trans (Multiset.le_add_right _ _)) hnodup_all)
  have hnd2 : P2_0.Nodup := Multiset.coe_nodup.mp (Multiset.nodup_of_le (Multiset.le_add_left _ _ |>.trans (Multiset.le_add_right _ _)) hnodup_all)
  have hnd3 : P3_0.Nodup := Multiset.coe_nodup.mp (Multiset.nodup_of_le (Multiset.le_add_left _ _) hnodup_all)
  have hdisj12 : ∀ u, u ∈ P1_0 → u ∉ P2_0 := fun u h1 h2 => by
    have hc := Multiset.nodup_iff_count_le_one.mp hnodup_all u
    have h1' := Multiset.count_pos.mpr (Multiset.mem_coe.mpr h1); have h2' := Multiset.count_pos.mpr (Multiset.mem_coe.mpr h2)
    simp only [Multiset.count_add] at hc; omega
  have hdisj13 : ∀ u, u ∈ P1_0 → u ∉ P3_0 := fun u h1 h3 => by
    have hc := Multiset.nodup_iff_count_le_one.mp hnodup_all u
    have h1' := Multiset.count_pos.mpr (Multiset.mem_coe.mpr h1); have h3' := Multiset.count_pos.mpr (Multiset.mem_coe.mpr h3)
    simp only [Multiset.count_add] at hc; omega
  have hdisj23 : ∀ u, u ∈ P2_0 → u ∉ P3_0 := fun u h2 h3 => by
    have hc := Multiset.nodup_iff_count_le_one.mp hnodup_all u
    have h2' := Multiset.count_pos.mpr (Multiset.mem_coe.mpr h2); have h3' := Multiset.count_pos.mpr (Multiset.mem_coe.mpr h3)
    simp only [Multiset.count_add] at hc; omega
  have hcov : ∀ u : Fin (n + 2), u ∈ P1_0 ∨ u ∈ P2_0 ∨ u ∈ P3_0 := fun u => by
    change (P1_0 : Multiset (Fin (n + 2))) + (P2_0 : Multiset (Fin (n + 2))) + (P3_0 : Multiset (Fin (n + 2))) = (List.finRange (n + 2) : Multiset (Fin (n + 2))) at hP_ms
    have hm : u ∈ (P1_0 : Multiset (Fin (n + 2))) + (P2_0 : Multiset (Fin (n + 2))) + (P3_0 : Multiset (Fin (n + 2))) := by
      rw [hP_ms]; exact Multiset.mem_coe.mpr (List.mem_finRange u)
    simpa [Multiset.mem_add, or_assoc] using hm
  let P : Fin (n + 2) → Fin 3 := fun u => if u ∈ P1_0 then 0 else if u ∈ P2_0 then 1 else 2
  have hP0 : ∀ u, P u = 0 ↔ u ∈ P1_0 := fun u => by
    dsimp only [P]
    by_cases h1 : u ∈ P1_0
    · simp [h1]
    · by_cases h2 : u ∈ P2_0 <;> simp [h1, h2]
  have hP1 : ∀ u, P u = 1 ↔ u ∈ P2_0 := fun u => by
    dsimp only [P]; split_ifs with h1 h2
    · exact ⟨fun h => absurd h (by decide), fun h2' => absurd h2' (hdisj12 _ h1)⟩
    · simp [h2]
    · simp [h2]
  have hP2 : ∀ u, P u = 2 ↔ u ∈ P3_0 := fun u => by
    dsimp only [P]; split_ifs with h1 h2
    · exact ⟨fun h => absurd h (by decide), fun h3' => absurd h3' (hdisj13 _ h1)⟩
    · exact ⟨fun h => absurd h (by decide), fun h3' => absurd h3' (hdisj23 _ h2)⟩
    · exact ⟨fun _ => by rcases hcov u with a | b | c; exact absurd a h1; exact absurd b h2; exact c, fun _ => rfl⟩
  rcases list_nodup_filter_mem_iff P1_0 hnd1 P 0 hP0 with ⟨hU0c, hU0s⟩
  rcases list_nodup_filter_mem_iff P2_0 hnd2 P 1 hP1 with ⟨hU1c, hU1s⟩
  rcases list_nodup_filter_mem_iff P3_0 hnd3 P 2 hP2 with ⟨hU2c, hU2s⟩
  let m : Fin 3 → ℕ := fun k => match k with | 0 => m0 | 1 => m1 | 2 => m2
  let tg : Bool → Fin (n + 3) → List (Fin 3) := fun s i =>
    Fin.cases (if s then wOps0.map Prod.snd else cOps0.map Prod.snd)
      (fun u => if s then (wOpsI u).map Prod.snd else (cOpsI u).map Prod.snd) i
  have hzip_eq : ∀ (L : List (S5Op × Fin 3)) (k : Fin 3),
      (((L.map Prod.fst).map s5OpDF).zip (L.map Prod.snd) |>.map (fun z => if z.2 = k then z.1 else 0)).sum =
      (L.map (fun z : S5Op × Fin 3 => if z.2 = k then s5OpDF z.1 else 0)).sum := fun L k => by
    induction L with | nil => rfl | cons a tl ih => simp only [List.map_cons, List.zip_cons_cons, List.sum_cons, ih]
  have hsum_face : ∀ k : Fin 3,
      (∑ s : Bool, ∑ i : Fin (n + 3),
        ((((if s then b_cur[i.val]'(by omega) else c_in[i.val]'(by omega)).ops.map s5OpDF).zip (tg s i)).map
          (fun z => if z.2 = k then z.1 else 0)).sum) =
      (wOps0.map (fun z : S5Op × Fin 3 => if z.2 = k then s5OpDF z.1 else 0)).sum +
      (cOps0.map (fun z : S5Op × Fin 3 => if z.2 = k then s5OpDF z.1 else 0)).sum +
      (∑ u : Fin (n + 2), ((wOpsI u).map (fun z : S5Op × Fin 3 => if z.2 = k then s5OpDF z.1 else 0)).sum) +
      (∑ u : Fin (n + 2), ((cOpsI u).map (fun z : S5Op × Fin 3 => if z.2 = k then s5OpDF z.1 else 0)).sum) := fun k => by
    rw [Fintype.sum_bool, Fin.sum_univ_succ (n := n + 2), Fin.sum_univ_succ (n := n + 2)]
    have h0w : ((((b_cur[0]'(by omega)).ops.map s5OpDF).zip (tg true 0)).map (fun z => if z.2 = k then z.1 else 0)).sum =
        (wOps0.map (fun z : S5Op × Fin 3 => if z.2 = k then s5OpDF z.1 else 0)).sum := by
      rw [← hw0_map]; exact hzip_eq wOps0 k
    have h0c : ((((c_in[0]'(by omega)).ops.map s5OpDF).zip (tg false 0)).map (fun z => if z.2 = k then z.1 else 0)).sum =
        (cOps0.map (fun z : S5Op × Fin 3 => if z.2 = k then s5OpDF z.1 else 0)).sum := by
      rw [← hc0_map]; exact hzip_eq cOps0 k
    have hIw : ∀ u : Fin (n + 2), ((((b_cur[u.val + 1]'(by omega)).ops.map s5OpDF).zip (tg true u.succ)).map (fun z => if z.2 = k then z.1 else 0)).sum =
        ((wOpsI u).map (fun z : S5Op × Fin 3 => if z.2 = k then s5OpDF z.1 else 0)).sum := fun u => by
      rw [← hwI_map u]; exact hzip_eq (wOpsI u) k
    have hIc : ∀ u : Fin (n + 2), ((((c_in[u.val + 1]'(by omega)).ops.map s5OpDF).zip (tg false u.succ)).map (fun z => if z.2 = k then z.1 else 0)).sum =
        ((cOpsI u).map (fun z : S5Op × Fin 3 => if z.2 = k then s5OpDF z.1 else 0)).sum := fun u => by
      rw [← hcI_map u]; exact hzip_eq (cOpsI u) k
    simp only [↓reduceIte, Bool.false_eq_true, Fin.val_zero, Fin.val_succ, h0w, h0c, hIw, hIc]
    omega
  have hF0' : (l₁ + l₃ - 1) + (wOps0.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
      (cOps0.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
      (∑ u : Fin (n + 2), ((wOpsI u).map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum) +
      (∑ u : Fin (n + 2), ((cOpsI u).map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum) + m0 = t := hF0
  have hF1' : (l₁ + l₂ - 1) + (wOps0.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum +
      (cOps0.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum +
      (∑ u : Fin (n + 2), ((wOpsI u).map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum) +
      (∑ u : Fin (n + 2), ((cOpsI u).map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum) + m1 = p := hF1
  have hF2' : (l₂ + l₃ - 1) + (wOps0.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum +
      (cOps0.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum +
      (∑ u : Fin (n + 2), ((wOpsI u).map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum) +
      (∑ u : Fin (n + 2), ((cOpsI u).map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum) + m2 = q := hF2
  refine ⟨m, P, tg, ?_, ?_, ?_, by simp [Fin.sum_univ_three, m, hE_eq], ?_, ?_, ?_, ?_⟩
  · intro s i; refine Fin.cases ?_ ?_ i
    · cases s <;> simp [tg, ← hw0_map, ← hc0_map]
    · intro u; cases s <;> simp [tg, ← hwI_map u, ← hcI_map u]
  · rcases hd00_ok with h1 | h2 | h3 | h4
    · exact Or.inl (by rw [← hU0c, hP1l]; omega)
    · exact Or.inr (Or.inl (by rw [← hU1c, hP2l]; omega))
    · exact Or.inr (Or.inr (Or.inl (by rw [← hU2c, hP3l]; omega)))
    · exact Or.inr (Or.inr (Or.inr h4))
  · intro s u f hf
    dsimp only [tg] at hf; simp only [Fin.cases_succ] at hf
    rcases hcov u with h1 | h2 | h3
    · rw [(hP0 u).mpr h1]; intro heq; cases s <;> simp only [ite_true, Bool.false_eq_true, ite_false, List.mem_map] at hf <;>
        rcases hf with ⟨z, hz, rfl⟩
      · have := (hP1_t u h1).2 z hz; rw [heq] at this; simp at this
      · have := (hP1_t u h1).1 z hz; rw [heq] at this; simp at this
    · rw [(hP1 u).mpr h2]; intro heq; cases s <;> simp only [ite_true, Bool.false_eq_true, ite_false, List.mem_map] at hf <;>
        rcases hf with ⟨z, hz, rfl⟩
      · have := (hP2_t u h2).2 z hz; rw [heq] at this; simp at this
      · have := (hP2_t u h2).1 z hz; rw [heq] at this; simp at this
    · rw [(hP2 u).mpr h3]; intro heq; cases s <;> simp only [ite_true, Bool.false_eq_true, ite_false, List.mem_map] at hf <;>
        rcases hf with ⟨z, hz, rfl⟩
      · have := (hP3_t u h3).2 z hz; rw [heq] at this; simp at this
      · have := (hP3_t u h3).1 z hz; rw [heq] at this; simp at this
  · dsimp only; simp only [zero_add]; rw [← hU0c, ← hU2c, hP1l, hP3l, hsum_face 0]; dsimp only [m]; clear * - hl1 hl3 hF0'; omega
  · dsimp only; simp only [Fin.reduceAdd]; rw [← hU1c, ← hU0c, hP2l, hP1l, hsum_face 1]; dsimp only [m]; clear * - hl1 hl2 hF1'; omega
  · dsimp only; simp only [Fin.reduceAdd]; rw [← hU2c, ← hU1c, hP3l, hP2l, hsum_face 2]; dsimp only [m]; clear * - hl2 hl3 hF2'; omega
  · intro k; fin_cases k
    · simpa [m] using hU0s (fun u => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) ▸ hW1
    · simpa [m] using hU1s (fun u => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) ▸ hW2
    · simpa [m] using hU2s (fun u => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) ▸ hW3


private lemma s5_originA1_box_apply {d M p q t sr b₁ c₁ d_00 d_start d_end eb0 ec0 : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hq3 : 3 ≤ q) (hMt1 : M + 1 ≤ t)
    (b_cur c_in : List S5Item) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hc_all : ∀ it ∈ c_in, it.valid false)
    (js je : Fin (M - 1)) (d_int eb_int ec_int : List ℕ)
    (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1)
    (hd_tot : d_00 + d_start + d_end + d_int.sum = sr)
    (hb0_eq : 3 + d_00 + d_start + eb0 = (b_cur[0]'(by clear * - hblen hM3; omega)).deg)
    (hc0_eq : 3 + d_00 + d_end + ec0 = (c_in[0]'(by clear * - hclen hM3; omega)).deg)
    (hpt : ∀ i (hi : i < M - 1),
      2 + d_int[i]'(by omega) + (if i = je.val then d_end else 0) + eb_int[i]'(by omega) =
        (b_cur[i + 1]'(by omega)).deg ∧
      2 + d_int[i]'(by omega) + (if i = js.val then d_start else 0) + ec_int[i]'(by omega) =
        (c_in[i + 1]'(by omega)).deg)
    (heb_tot : eb0 + eb_int.sum = c₁) (hec_tot : ec0 + ec_int.sum = b₁)
    (hjs_ne : 0 < d_start → 0 < d_end → js ≠ je)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF b_cur + s5ItemsDF c_in + b₁ + c₁)
    (P1_nt P3_nt cl : List (Fin (M - 1)))
    (hpart : (P1_nt : Multiset (Fin (M - 1))) + (P3_nt : Multiset (Fin (M - 1))) +
      (cl : Multiset (Fin (M - 1))) = (List.finRange (M - 1) : Multiset (Fin (M - 1))))
    (hcl_z : ∀ u ∈ cl, (b_cur[u.val + 1]'(by clear * - hblen; omega)).dF + (c_in[u.val + 1]'(by clear * - hclen; omega)).dF +
      (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) = 0)
    (hP1_len : P1_nt.length ≤ p - 1) (hP3_len : P3_nt.length ≤ q - 1)
    (pl0 pl1 pl3 : List (S5Op × Fin 3))
    (hpl0_fst : (pl0.map Prod.fst : Multiset S5Op) =
      (((b_cur[0]'(by clear * - hblen hM3; omega)).ops ++ (c_in[0]'(by clear * - hclen hM3; omega)).ops).filter (fun op : S5Op => decide (2 ≤ s5OpDF op)) : Multiset S5Op))
    (hpl1_fst : (pl1.map Prod.fst : Multiset S5Op) =
      (((P1_nt.map (fun u : Fin (M - 1) => (b_cur[u.val + 1]'(by clear * - hblen; omega)).ops ++ (c_in[u.val + 1]'(by clear * - hclen; omega)).ops)).flatten).filter
        (fun op : S5Op => decide (2 ≤ s5OpDF op)) : Multiset S5Op))
    (hpl3_fst : (pl3.map Prod.fst : Multiset S5Op) =
      (((P3_nt.map (fun u : Fin (M - 1) => (b_cur[u.val + 1]'(by clear * - hblen; omega)).ops ++ (c_in[u.val + 1]'(by clear * - hclen; omega)).ops)).flatten).filter
        (fun op : S5Op => decide (2 ≤ s5OpDF op)) : Multiset S5Op))
    (hpl1_fac : ∀ z ∈ pl1, z.2 = 0 ∨ z.2 = 1)
    (hpl3_fac : ∀ z ∈ pl3, z.2 = 0 ∨ z.2 = 2)
    (hF0_lo : (t - M) - ((eb0 + ec0) +
      (P1_nt.map (fun u : Fin (M - 1) => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt))).sum +
      (P3_nt.map (fun u : Fin (M - 1) => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt))).sum +
      (((b_cur[0]'(by clear * - hblen hM3; omega)).ops ++ (c_in[0]'(by clear * - hclen hM3; omega)).ops).filter (fun op : S5Op => decide (s5OpDF op = 1))).length +
      (((P1_nt.map (fun u : Fin (M - 1) => (b_cur[u.val + 1]'(by clear * - hblen; omega)).ops ++ (c_in[u.val + 1]'(by clear * - hclen; omega)).ops)).flatten).filter
        (fun op : S5Op => decide (s5OpDF op = 1))).length +
      (((P3_nt.map (fun u : Fin (M - 1) => (b_cur[u.val + 1]'(by clear * - hblen; omega)).ops ++ (c_in[u.val + 1]'(by clear * - hclen; omega)).ops)).flatten).filter
        (fun op : S5Op => decide (s5OpDF op = 1))).length) ≤
      (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
      (pl1.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
      (pl3.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum)
    (hF0_hi : (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
      (pl1.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
      (pl3.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum ≤ t - M)
    (hF1_lo : (p - 1 - P1_nt.length) - ((eb0 + ec0) +
      (P1_nt.map (fun u : Fin (M - 1) => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt))).sum +
      (((b_cur[0]'(by clear * - hblen hM3; omega)).ops ++ (c_in[0]'(by clear * - hclen hM3; omega)).ops).filter (fun op : S5Op => decide (s5OpDF op = 1))).length +
      (((P1_nt.map (fun u : Fin (M - 1) => (b_cur[u.val + 1]'(by clear * - hblen; omega)).ops ++ (c_in[u.val + 1]'(by clear * - hclen; omega)).ops)).flatten).filter
        (fun op : S5Op => decide (s5OpDF op = 1))).length + cl.length) ≤
      (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum +
      (pl1.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum)
    (hF1_hi : (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum +
      (pl1.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum ≤ p - 1 - P1_nt.length)
    (hF2_lo : (q - 1 - P3_nt.length) - ((eb0 + ec0) +
      (P3_nt.map (fun u : Fin (M - 1) => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt))).sum +
      (((b_cur[0]'(by clear * - hblen hM3; omega)).ops ++ (c_in[0]'(by clear * - hclen hM3; omega)).ops).filter (fun op : S5Op => decide (s5OpDF op = 1))).length +
      (((P3_nt.map (fun u : Fin (M - 1) => (b_cur[u.val + 1]'(by clear * - hblen; omega)).ops ++ (c_in[u.val + 1]'(by clear * - hclen; omega)).ops)).flatten).filter
        (fun op : S5Op => decide (s5OpDF op = 1))).length + cl.length) ≤
      (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum +
      (pl3.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum)
    (hF2_hi : (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum +
      (pl3.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum ≤ q - 1 - P3_nt.length)
    (hd : d = p + q + t + sr + s5ItemsDS b_cur + s5ItemsDS c_in) :
    S5BoxCert d p q t b₁ c₁ d_00 eb_int ec_int b_cur c_in := by
  have hop_pos := s5_op_df_ge1
  have hsplit_ops := s5_ops_split_2_1
  let ops0_all := (b_cur[0]'(by clear * - hblen hM3; omega)).ops ++ (c_in[0]'(by clear * - hclen hM3; omega)).ops
  let ops1_all := (P1_nt.map (fun u => (b_cur[u.val + 1]'(by clear * - hblen; omega)).ops ++ (c_in[u.val + 1]'(by clear * - hclen; omega)).ops)).flatten
  let ops3_all := (P3_nt.map (fun u => (b_cur[u.val + 1]'(by clear * - hblen; omega)).ops ++ (c_in[u.val + 1]'(by clear * - hclen; omega)).ops)).flatten
  let u0L := ops0_all.filter (fun op => decide (s5OpDF op = 1))
  let u1L := ops1_all.filter (fun op => decide (s5OpDF op = 1))
  let u3L := ops3_all.filter (fun op => decide (s5OpDF op = 1))
  let W : Fin (M - 1) → ℕ := fun u => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)
  let W0 := eb0 + ec0; let W1 := (P1_nt.map W).sum; let W3 := (P3_nt.map W).sum
  let F0 := (pl0.map (fun z => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
    (pl1.map (fun z => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
    (pl3.map (fun z => if z.2 = 0 then s5OpDF z.1 else 0)).sum
  let F1 := (pl0.map (fun z => if z.2 = 1 then s5OpDF z.1 else 0)).sum +
    (pl1.map (fun z => if z.2 = 1 then s5OpDF z.1 else 0)).sum
  let F2 := (pl0.map (fun z => if z.2 = 2 then s5OpDF z.1 else 0)).sum +
    (pl3.map (fun z => if z.2 = 2 then s5OpDF z.1 else 0)).sum
  have hcl_ops_nil : ∀ u ∈ cl, (b_cur[u.val + 1]'(by clear * - hblen; omega)).ops = [] ∧ (c_in[u.val + 1]'(by clear * - hclen; omega)).ops = [] := by
    intro u hu
    have hz := hcl_z u hu
    constructor
    · cases h : (b_cur[u.val + 1]'(by clear * - hblen; omega)).ops with
      | nil => rfl
      | cons op r =>
        exfalso; have := hop_pos true _ (hb_all _ (List.getElem_mem _)) op (by rw [h]; simp)
        simp [S5Item.dF, h, s5OpsDF] at hz; clear * - this hz; omega
    · cases h : (c_in[u.val + 1]'(by clear * - hclen; omega)).ops with
      | nil => rfl
      | cons op r =>
        exfalso; have := hop_pos false _ (hc_all _ (List.getElem_mem _)) op (by rw [h]; simp)
        simp [S5Item.dF, h, s5OpsDF] at hz; clear * - this hz; omega
  have hW_tot : W0 + W1 + W3 = b₁ + c₁ := by
    have hcl_W : (cl.map W).sum = 0 := List.sum_eq_zero (fun x hx => by
      rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩; have := hcl_z u hu; dsimp only [W]; clear * - this; omega)
    have hfr_W : ((List.finRange (M - 1)).map W).sum = eb_int.sum + ec_int.sum := by
      have h1 : ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => eb_int[u.val]'(hebl.symm ▸ u.isLt))).sum = eb_int.sum := by
        conv_rhs => rw [← List.ofFn_getElem (xs := eb_int)]
        congr 1; apply List.ext_getElem (by simp [hebl]); intro i hi _; simp
      have h2 : ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => ec_int[u.val]'(hecl.symm ▸ u.isLt))).sum = ec_int.sum := by
        conv_rhs => rw [← List.ofFn_getElem (xs := ec_int)]
        congr 1; apply List.ext_getElem (by simp [hecl]); intro i hi _; simp
      have hadd : ∀ (l : List (Fin (M - 1))) (f g : Fin (M - 1) → ℕ),
          (l.map (fun u => f u + g u)).sum = (l.map f).sum + (l.map g).sum := by
        clear * - ; intro l f g; induction l with | nil => simp | cons a r ih => simp [ih]; omega
      rw [show ((List.finRange (M - 1)).map W).sum = _ from hadd _ _ _, h1, h2]
    have hp_W := congrArg (fun m : Multiset (Fin (M - 1)) => (m.map W).sum) hpart
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_coe, Multiset.sum_coe] at hp_W
    rw [hcl_W, add_zero, hfr_W] at hp_W
    dsimp only [W0, W1, W3]; clear * - hp_W heb_tot hec_tot; omega
  have hD_tot : s5OpsDF ops0_all + s5OpsDF ops1_all + s5OpsDF ops3_all = s5ItemsDF b_cur + s5ItemsDF c_in := by
    have hflat_df : ∀ L : List (List S5Op), s5OpsDF L.flatten = (L.map s5OpsDF).sum := by
      clear * - ; intro L; induction L with | nil => simp [s5OpsDF] | cons a r ih =>
        simp only [List.flatten_cons, List.map_cons, List.sum_cons, ← ih]
        induction a with | nil => simp [s5OpsDF] | cons x xs ihx => simp [s5OpsDF, ihx]; omega
    have happ_df : ∀ A B : List S5Op, s5OpsDF (A ++ B) = s5OpsDF A + s5OpsDF B := by
      clear * - ; intro A B; induction A with | nil => simp [s5OpsDF] | cons x xs ih => simp [s5OpsDF, ih]; omega
    have h0 : s5OpsDF ops0_all = (b_cur[0]'(by clear * - hblen hM3; omega)).dF + (c_in[0]'(by clear * - hclen hM3; omega)).dF := happ_df _ _
    have h1 : s5OpsDF ops1_all = (P1_nt.map (fun u => (b_cur[u.val + 1]'(by clear * - hblen; omega)).dF + (c_in[u.val + 1]'(by clear * - hclen; omega)).dF)).sum := by
      dsimp only [ops1_all]; rw [hflat_df, List.map_map]; congr 1
      exact List.map_congr_left (fun u _ => happ_df _ _)
    have h3 : s5OpsDF ops3_all = (P3_nt.map (fun u => (b_cur[u.val + 1]'(by clear * - hblen; omega)).dF + (c_in[u.val + 1]'(by clear * - hclen; omega)).dF)).sum := by
      dsimp only [ops3_all]; rw [hflat_df, List.map_map]; congr 1
      exact List.map_congr_left (fun u _ => happ_df _ _)
    have hcl_df : (cl.map (fun u => (b_cur[u.val + 1]'(by clear * - hblen; omega)).dF + (c_in[u.val + 1]'(by clear * - hclen; omega)).dF)).sum = 0 :=
      List.sum_eq_zero (fun x hx => by rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩; have := hcl_z u hu; clear * - this; omega)
    have hsp_b : (b_cur[0]'(by clear * - hblen hM3; omega)).dF +
        ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => (b_cur[u.val + 1]'(by clear * - hblen; omega)).dF)).sum = s5ItemsDF b_cur :=
      s5e1_itemsDF_split b_cur hblen (by clear * - hM3; omega)
    have hsp_c : (c_in[0]'(by clear * - hclen hM3; omega)).dF +
        ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => (c_in[u.val + 1]'(by clear * - hclen; omega)).dF)).sum = s5ItemsDF c_in :=
      s5e1_itemsDF_split c_in hclen (by clear * - hM3; omega)
    have hadd : ∀ (l : List (Fin (M - 1))) (f g : Fin (M - 1) → ℕ),
        (l.map (fun u => f u + g u)).sum = (l.map f).sum + (l.map g).sum := by
      clear * - ; intro l f g; induction l with | nil => simp | cons a r ih => simp [ih]; omega
    have hp_D := congrArg (fun m : Multiset (Fin (M - 1)) =>
      (m.map (fun u => (b_cur[u.val + 1]'(by clear * - hblen; omega)).dF + (c_in[u.val + 1]'(by clear * - hclen; omega)).dF)).sum) hpart
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_coe, Multiset.sum_coe] at hp_D
    rw [hcl_df, add_zero, hadd (List.finRange (M - 1))] at hp_D
    rw [h0, h1, h3]; clear * - hp_D hsp_b hsp_c; omega
  have hsum_pl3 : ∀ L : List (S5Op × Fin 3),
      (L.map (fun z => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
      (L.map (fun z => if z.2 = 1 then s5OpDF z.1 else 0)).sum +
      (L.map (fun z => if z.2 = 2 then s5OpDF z.1 else 0)).sum = ((L.map Prod.fst).map s5OpDF).sum := by
    clear * - ; intro L; induction L with | nil => simp | cons a r ih =>
      rcases a with ⟨op, f⟩; simp only [List.map_cons, List.sum_cons]
      have h012 : (if f = 0 then s5OpDF op else 0) + (if f = 1 then s5OpDF op else 0) +
          (if f = 2 then s5OpDF op else 0) = s5OpDF op := by fin_cases f <;> simp
      linarith only [ih, h012]
  have hpl1_z2 : (pl1.map (fun z => if z.2 = 2 then s5OpDF z.1 else 0)).sum = 0 :=
    List.sum_eq_zero (fun x hx => by
      rcases List.mem_map.mp hx with ⟨z, hz, rfl⟩
      rcases hpl1_fac z hz with h | h <;> simp [h])
  have hpl3_z1 : (pl3.map (fun z => if z.2 = 1 then s5OpDF z.1 else 0)).sum = 0 :=
    List.sum_eq_zero (fun x hx => by
      rcases List.mem_map.mp hx with ⟨z, hz, rfl⟩
      rcases hpl3_fac z hz with h | h <;> simp [h])
  have hsp0 := hsplit_ops ops0_all (fun op hop => by
    rcases List.mem_append.mp hop with h | h
    · exact hop_pos true _ (hb_all _ (List.getElem_mem _)) op h
    · exact hop_pos false _ (hc_all _ (List.getElem_mem _)) op h)
  have hsp1 := hsplit_ops ops1_all (fun op hop => by
    rcases List.mem_flatten.mp hop with ⟨L, hLm, hopL⟩
    rcases List.mem_map.mp hLm with ⟨u, _, rfl⟩
    rcases List.mem_append.mp hopL with h | h
    · exact hop_pos true _ (hb_all _ (List.getElem_mem _)) op h
    · exact hop_pos false _ (hc_all _ (List.getElem_mem _)) op h)
  have hsp3 := hsplit_ops ops3_all (fun op hop => by
    rcases List.mem_flatten.mp hop with ⟨L, hLm, hopL⟩
    rcases List.mem_map.mp hLm with ⟨u, _, rfl⟩
    rcases List.mem_append.mp hopL with h | h
    · exact hop_pos true _ (hb_all _ (List.getElem_mem _)) op h
    · exact hop_pos false _ (hc_all _ (List.getElem_mem _)) op h)
  have hF_tot : F0 + F1 + F2 + u0L.length + u1L.length + u3L.length = s5ItemsDF b_cur + s5ItemsDF c_in := by
    have h0 := congrArg (fun m : Multiset S5Op => (m.map s5OpDF).sum) hpl0_fst
    have h1 := congrArg (fun m : Multiset S5Op => (m.map s5OpDF).sum) hpl1_fst
    have h3 := congrArg (fun m : Multiset S5Op => (m.map s5OpDF).sum) hpl3_fst
    simp only [Multiset.map_coe, Multiset.sum_coe] at h0 h1 h3
    have hs0 := hsum_pl3 pl0; have hs1 := hsum_pl3 pl1; have hs3 := hsum_pl3 pl3
    rw [hpl1_z2, add_zero] at hs1; rw [hpl3_z1, add_zero] at hs3
    dsimp only [F0, F1, F2, u0L, u1L, u3L, ops0_all, ops1_all, ops3_all] at *
    clear * - h0 h1 h3 hs0 hs1 hs3 hsp0 hsp1 hsp3 hD_tot; omega
  have hpart_len : P1_nt.length + P3_nt.length + cl.length = M - 1 := by
    have := congrArg Multiset.card hpart; simp at this; clear * - this; omega
  rcases s5_hall3_tokens_1_clean (hi0 := t - M) (hi1 := p - 1 - P1_nt.length)
      (hi2 := q - 1 - P3_nt.length) (F0 := F0) (F1 := F1) (F2 := F2) (D_gt1 := F0 + F1 + F2)
      (W0 := W0) (W1 := W1) (W3 := W3) (u0 := u0L.length) (u1 := u1L.length) (u3 := u3L.length)
      (n0 := cl.length) rfl
      (by clear * - hsum_f hF_tot hW_tot hpart_len hMt1 hP1_len hP3_len hp2 hq3 hM3; omega)
      hF0_hi hF1_hi hF2_hi
      (by clear * - hF0_lo; dsimp only [F0, W0, W1, W3, u0L, u1L, u3L, ops0_all, ops1_all, ops3_all, W]; omega)
      (by clear * - hF1_lo; dsimp only [F1, W0, W1, u0L, u1L, ops0_all, ops1_all, W]; omega)
      (by clear * - hF2_lo; dsimp only [F2, W0, W3, u0L, u3L, ops0_all, ops3_all, W]; omega) with
    ⟨n0_1, n0_3, m0, m1, m2, a0, a1, a2, b0', b1', c0', c2',
      hn0_sum, hm_sum, hW1_le, hW3_le, ha_sum, hb_sum, hc_sum, hF0_eq, hF1_eq, hF2_eq⟩
  rcases s5_assign_1ops_3 u0L (fun op hop => by simpa using (List.mem_filter.mp hop).2) ha_sum with
    ⟨pl0_1, hpl01_fst, h01_0, h01_1, h01_2⟩
  rcases s5_assign_1ops_2 u1L 0 1 (by decide) (fun op hop => by simpa using (List.mem_filter.mp hop).2) hb_sum with
    ⟨pl1_1, hpl11_fst, hpl11_fac, h11_0, h11_1, h11_other⟩
  rcases s5_assign_1ops_2 u3L 0 2 (by decide) (fun op hop => by simpa using (List.mem_filter.mp hop).2) hc_sum with
    ⟨pl3_1, hpl31_fst, hpl31_fac, h31_0, h31_2, h31_other⟩
  have hbag0_fst : ((pl0 ++ pl0_1).map Prod.fst : Multiset S5Op) = (ops0_all : Multiset S5Op) := by
    rw [List.map_append, ← Multiset.coe_add, hpl0_fst, hpl01_fst]; exact hsp0.1
  have hbag1_fst : ((pl1 ++ pl1_1).map Prod.fst : Multiset S5Op) = (ops1_all : Multiset S5Op) := by
    rw [List.map_append, ← Multiset.coe_add, hpl1_fst, hpl11_fst]; exact hsp1.1
  have hbag3_fst : ((pl3 ++ pl3_1).map Prod.fst : Multiset S5Op) = (ops3_all : Multiset S5Op) := by
    rw [List.map_append, ← Multiset.coe_add, hpl3_fst, hpl31_fst]; exact hsp3.1
  rcases s5_box_l1_split_ops hM3 b_cur c_in hblen hclen P1_nt P3_nt cl hpart hcl_ops_nil
      (pl0 ++ pl0_1) (pl1 ++ pl1_1) (pl3 ++ pl3_1) hbag0_fst hbag1_fst hbag3_fst
      (fun p hp => by rcases List.mem_append.mp hp with h | h; exact hpl1_fac p h; exact hpl11_fac p h)
      (fun p hp => by rcases List.mem_append.mp hp with h | h; exact hpl3_fac p h; exact hpl31_fac p h) with
    ⟨wOps0, cOps0, wOpsI, cOpsI, hw0_fst, hc0_fst, hwI_fst, hcI_fst, hP1_fac, hP3_fac, hcl_opsI,
     hsum_face_0, hsum_face_I⟩
  let cl1 := cl.take n0_1; let cl3 := cl.drop n0_1
  let P1 := P1_nt ++ cl1; let P3 := P3_nt ++ cl3
  have hcl1_len : cl1.length = n0_1 := by simp [cl1]; clear * - hn0_sum; omega
  have hcl3_len : cl3.length = n0_3 := by simp [cl3]; clear * - hn0_sum; omega
  have hPms : (P1 : Multiset (Fin (M - 1))) + (P3 : Multiset (Fin (M - 1))) =
      (List.finRange (M - 1) : Multiset (Fin (M - 1))) := by
    have hsp : (cl1 : Multiset (Fin (M - 1))) + (cl3 : Multiset (Fin (M - 1))) = (cl : Multiset (Fin (M - 1))) := by
      rw [Multiset.coe_add, List.take_append_drop]
    dsimp only [P1, P3]
    calc _ = (P1_nt : Multiset _) + (P3_nt : Multiset _) + ((cl1 : Multiset _) + (cl3 : Multiset _)) := by
          simp only [← Multiset.coe_add]; abel
      _ = _ := by rw [hsp]; exact hpart
  have hP13_len : P1.length + P3.length = M - 1 := by
    have := congrArg Multiset.card hPms; simp at this; clear * - this; omega
  have hcl_W_fn : ∀ L : List (Fin (M - 1)), (∀ u ∈ L, u ∈ cl) → (L.map W).sum = 0 := fun L hL =>
    List.sum_eq_zero (fun x hx => by rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩; have := hcl_z u (hL u hu); dsimp only [W]; clear * - this; omega)
  exact s5_originA1_apply_theta (l₁ := P1.length + 1) (l₂ := 1) (l₃ := P3.length + 1)
    (m0 := m0) (m1 := m1) (m2 := m2) hM3 (by clear * - ; omega) le_rfl (by clear * - ; omega)
    (by clear * - hP13_len hM3; omega) (Or.inr (Or.inl rfl))
    b_cur c_in hblen hclen hb_all hc_all wOps0 cOps0 hw0_fst hc0_fst wOpsI cOpsI hwI_fst hcI_fst
    js je d_int eb_int ec_int hdil hebl hecl hd_tot hb0_eq hc0_eq hpt heb_tot hec_tot hjs_ne
    P1 [] P3 (by clear * - ; omega) rfl (by clear * - ; omega) (by simpa using hPms)
    (fun u hu => by
      rcases List.mem_append.mp hu with h1 | hc1'
      · exact ⟨fun p hp => by rcases (hP1_fac u h1).1 p hp with h | h <;> simp [h],
          fun p hp => by rcases (hP1_fac u h1).2 p hp with h | h <;> simp [h]⟩
      · have h0 := hcl_opsI u (List.mem_of_mem_take hc1'); simp [h0.1, h0.2])
    (fun _ h => (List.not_mem_nil h).elim)
    (fun u hu => by
      rcases List.mem_append.mp hu with h3 | hc3'
      · exact ⟨fun p hp => by rcases (hP3_fac u h3).1 p hp with h | h <;> [exact Or.inr (by simp [h]); exact Or.inl (by simp [h])],
          fun p hp => by rcases (hP3_fac u h3).2 p hp with h | h <;> [exact Or.inr (by simp [h]); exact Or.inl (by simp [h])]⟩
      · have h0 := hcl_opsI u (List.mem_of_mem_drop hc3'); simp [h0.1, h0.2])
    (by have h0 := hsum_face_0 0; have hI := hsum_face_I 0
        simp only [List.map_append, List.sum_append] at h0 hI
        rw [h01_0] at h0; rw [h11_0, h31_0] at hI
        dsimp only [F0] at hF0_eq
        clear * - h0 hI hF0_eq hP13_len hMt1 hM3; omega)
    (by have h0 := hsum_face_0 1; have hI := hsum_face_I 1
        simp only [List.map_append, List.sum_append] at h0 hI
        rw [h01_1] at h0; rw [h11_1, hpl3_z1, h31_other 1 (by decide) (by decide)] at hI
        have hP1l : P1.length = P1_nt.length + n0_1 := by simp [P1, hcl1_len]
        dsimp only [F1] at hF1_eq
        clear * - h0 hI hF1_eq hP1l hP1_len hp2; omega)
    (by have h0 := hsum_face_0 2; have hI := hsum_face_I 2
        simp only [List.map_append, List.sum_append] at h0 hI
        rw [h01_2] at h0; rw [hpl1_z2, h11_other 2 (by decide) (by decide), h31_2] at hI
        have hP3l : P3.length = P3_nt.length + n0_3 := by simp [P3, hcl3_len]
        dsimp only [F2] at hF2_eq
        clear * - h0 hI hF2_eq hP3l hP3_len hq3; omega)
    (by rw [hm_sum]; exact hW_tot)
    (by change (P1.map W).sum ≤ m0 + m1
        simp only [P1, List.map_append, List.sum_append, hcl_W_fn cl1 (fun u hu => List.mem_of_mem_take hu), add_zero]
        exact hW1_le)
    (by simp)
    (by change (P3.map W).sum ≤ m2 + m0
        simp only [P3, List.map_append, List.sum_append, hcl_W_fn cl3 (fun u hu => List.mem_of_mem_drop hu), add_zero]
        exact hW3_le)
    hd


private lemma s5_originA1_F3_box_core {d M p q t sr b₁ c₁ Dm d_00 d_start d_end eb0 ec0 : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hMpq : M ≤ p + q - 2) (hDm3 : 3 ≤ Dm)
    (b_cur c_in : List S5Item) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hc_all : ∀ it ∈ c_in, it.valid false)
    (hbd_b : ∀ it ∈ b_cur, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (hbd_c : ∀ it ∈ c_in, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (js je : Fin (M - 1)) (d_int eb_int ec_int : List ℕ)
    (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1)
    (hd_tot : d_00 + d_start + d_end + d_int.sum = sr)
    (hb0_eq : 3 + d_00 + d_start + eb0 = (b_cur[0]'(s5_lt0 hblen hM3)).deg)
    (hc0_eq : 3 + d_00 + d_end + ec0 = (c_in[0]'(s5_lt0 hclen hM3)).deg)
    (hpt : ∀ i (hi : i < M - 1),
      2 + d_int[i]'(hdil.symm ▸ hi) + (if i = je.val then d_end else 0) + eb_int[i]'(hebl.symm ▸ hi) =
        (b_cur[i + 1]'(s5_succ_lt hblen hi)).deg ∧
      2 + d_int[i]'(hdil.symm ▸ hi) + (if i = js.val then d_start else 0) + ec_int[i]'(hecl.symm ▸ hi) =
        (c_in[i + 1]'(s5_succ_lt hclen hi)).deg)
    (heb_tot : eb0 + eb_int.sum = c₁) (hec_tot : ec0 + ec_int.sum = b₁)
    (hjs_ne : 0 < d_start → 0 < d_end → js ≠ je)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF b_cur + s5ItemsDF c_in + b₁ + c₁)
    (hW0u0_ge : Dm - 2 ≤ (eb0 + ec0) +
      (((b_cur[0]'(s5_lt0 hblen hM3)).ops ++ (c_in[0]'(s5_lt0 hclen hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length)
    (hCap0_ge : Dm + max (Dm - 2)
      (((b_cur[0]'(s5_lt0 hblen hM3)).ops ++ (c_in[0]'(s5_lt0 hclen hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length ≤
      (eb0 + ec0) +
      (((b_cur[0]'(s5_lt0 hblen hM3)).ops ++ (c_in[0]'(s5_lt0 hclen hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length +
      ((List.finRange (M - 1)).map (fun u : Fin (M - 1) =>
        (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) +
        (((b_cur[u.val + 1]'(s5_succ_lt hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).ops).filter
          (fun op => decide (s5OpDF op = 1))).length)).sum)
    (hO_ub : ∀ u : Fin (M - 1),
      let ops0 := ((b_cur[0]'(s5_lt0 hblen hM3)).ops ++ (c_in[0]'(s5_lt0 hclen hM3)).ops).filter (fun op => decide (2 ≤ s5OpDF op))
      let u0_raw := (((b_cur[0]'(s5_lt0 hblen hM3)).ops ++ (c_in[0]'(s5_lt0 hclen hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length
      let O0_eff := (ops0.map s5OpDF).sum + (max (Dm - 2) u0_raw - (Dm - 2))
      let opsu := ((b_cur[u.val + 1]'(s5_succ_lt hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).ops).filter (fun op => decide (2 ≤ s5OpDF op))
      (opsu.map s5OpDF).sum ≤ O0_eff + Dm ∨
      ((opsu.map s5OpDF).sum ≤ O0_eff + Dm + 2 ∧ ∃ op ∈ opsu, s5OpDF op = 2))
    (hcost_leB : ∀ u : Fin (M - 1),
      1 + ((b_cur[u.val + 1]'(s5_succ_lt hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).dF) +
        (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) ≤ (t - M) + q - 1)
    (h2wu_if_tight : (eb0 + ec0) +
        (((b_cur[0]'(s5_lt0 hblen hM3)).ops ++ (c_in[0]'(s5_lt0 hclen hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length ≤
        max (Dm - 2) (((b_cur[0]'(s5_lt0 hblen hM3)).ops ++ (c_in[0]'(s5_lt0 hclen hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length →
      2 ≤ ((List.finRange (M - 1)).filter (fun u : Fin (M - 1) =>
        decide (1 ≤ (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) +
          (((b_cur[u.val + 1]'(s5_succ_lt hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).ops).filter
            (fun op => decide (s5OpDF op = 1))).length))).length)
    (hd : d = p + q + t + sr + s5ItemsDS b_cur + s5ItemsDS c_in) :
    S5BoxCert d p q t b₁ c₁ d_00 eb_int ec_int b_cur c_in := by
  let C0 := t - M
  have hC0_pos : 1 ≤ C0 := by clear * - hMt1; dsimp only [C0]; omega
  have hb0i : 0 < b_cur.length := s5_lt0 hblen hM3
  have hc0i : 0 < c_in.length := s5_lt0 hclen hM3
  have hbi : ∀ u : Fin (M - 1), u.val + 1 < b_cur.length := fun u => s5_succ_lt hblen u.isLt
  have hci : ∀ u : Fin (M - 1), u.val + 1 < c_in.length := fun u => s5_succ_lt hclen u.isLt
  have hebi : ∀ u : Fin (M - 1), u.val < eb_int.length := fun u => hebl.symm ▸ u.isLt
  have heci : ∀ u : Fin (M - 1), u.val < ec_int.length := fun u => hecl.symm ▸ u.isLt
  let ops0_all := (b_cur[0]'hb0i).ops ++ (c_in[0]'hc0i).ops
  let ops0 := ops0_all.filter (fun op => decide (2 ≤ s5OpDF op))
  let O0 := (ops0.map s5OpDF).sum
  let u0_raw := (ops0_all.filter (fun op => decide (s5OpDF op = 1))).length
  let W0_raw := eb0 + ec0
  let u0_box := max (Dm - 2) u0_raw
  let W0_box := (W0_raw + u0_raw) - u0_box
  have hu0_ge : Dm - 2 ≤ u0_box := le_max_left _ _
  have hW0u0_eq : W0_box + u0_box = W0_raw + u0_raw := by
    dsimp only [W0_box, u0_box, W0_raw, u0_raw, ops0_all]; clear * - hW0u0_ge; omega
  let ops : Fin (M - 1) → List S5Op := fun u =>
    ((b_cur[u.val + 1]'(hbi u)).ops ++ (c_in[u.val + 1]'(hci u)).ops).filter (fun op => decide (2 ≤ s5OpDF op))
  let O : Fin (M - 1) → ℕ := fun u => ((ops u).map s5OpDF).sum
  let u_t : Fin (M - 1) → ℕ := fun u =>
    (((b_cur[u.val + 1]'(hbi u)).ops ++ (c_in[u.val + 1]'(hci u)).ops).filter (fun op => decide (s5OpDF op = 1))).length
  let W : Fin (M - 1) → ℕ := fun u => eb_int[u.val]'(hebi u) + ec_int[u.val]'(heci u)
  let wu : Fin (M - 1) → ℕ := fun u => W u + u_t u
  let cost : Fin (M - 1) → ℕ := fun u => 1 + O u + W u + u_t u
  let key : Fin (M - 1) → ℕ := fun u => 2 * cost u + (if W u + u_t u = 0 then 1 else 0)
  have hbd_all : ∀ (i : ℕ) (hi : i < M), ∀ op ∈ (b_cur[i]'(by clear * - hblen hi; omega)).ops ++
      (c_in[i]'(by clear * - hclen hi; omega)).ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm := fun i hi op hop => by
    rcases List.mem_append.mp hop with h | h
    · exact hbd_b _ (List.getElem_mem _) op h
    · exact hbd_c _ (List.getElem_mem _) op h
  have hdf_split : ∀ (L : List S5Op), (∀ op ∈ L, 1 ≤ s5OpDF op) →
      s5OpsDF L = ((L.filter (fun op => decide (2 ≤ s5OpDF op))).map s5OpDF).sum +
        (L.filter (fun op => decide (s5OpDF op = 1))).length := by
    intro L; induction L with
    | nil => intro _; simp [s5OpsDF]
    | cons a r ih =>
      intro h1; have ha := h1 a (by simp); have ihr := ih (fun x hx => h1 x (List.mem_cons_of_mem a hx))
      simp only [s5OpsDF, List.filter_cons]
      by_cases h2 : 2 ≤ s5OpDF a
      · have hne1 : ¬ s5OpDF a = 1 := by clear * - h2; omega
        simp [h2, hne1]; clear * - ihr; omega
      · have heq1 : s5OpDF a = 1 := by clear * - ha h2; omega
        simp [heq1]; clear * - ihr; omega
  have hs5OpsDF_app : ∀ (L1 L2 : List S5Op), s5OpsDF (L1 ++ L2) = s5OpsDF L1 + s5OpsDF L2 := by
    intro L1; induction L1 with | nil => intro L2; simp [s5OpsDF] | cons a r ih => intro L2; simp [s5OpsDF, ih]; clear * -; omega
  have hD0_eq : (b_cur[0]'hb0i).dF + (c_in[0]'hc0i).dF = O0 + u0_raw := by
    have h := hdf_split ops0_all (fun op hop => (hbd_all 0 (by clear * - hM3; omega) op hop).1)
    dsimp only [S5Item.dF, ops0_all, ops0, O0, u0_raw] at h ⊢; rw [← hs5OpsDF_app]; exact h
  have hDu_eq : ∀ u : Fin (M - 1), (b_cur[u.val + 1]'(hbi u)).dF + (c_in[u.val + 1]'(hci u)).dF = O u + u_t u := by
    intro u; have h := hdf_split ((b_cur[u.val + 1]'(hbi u)).ops ++ (c_in[u.val + 1]'(hci u)).ops)
      (fun op hop => (hbd_all (u.val + 1) (by have := u.isLt; clear * - hM3 this; omega) op hop).1)
    dsimp only [S5Item.dF, ops, O, u_t] at h ⊢; rw [← hs5OpsDF_app]; exact h
  have hmap_fr : ∀ {n : ℕ} (f : Fin n → ℕ), ((List.finRange n).map f).sum = ∑ u : Fin n, f u := by
    intro n f; rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem <;> simp
  have hD_tot_eq : (O0 + u0_raw) + ((List.finRange (M - 1)).map (fun u => O u + u_t u)).sum =
      s5ItemsDF b_cur + s5ItemsDF c_in := by
    have hsum_L : ∀ (L : List S5Item) (hL : L.length = M),
        s5ItemsDF L = (L[0]'(s5_lt0 hL hM3)).dF +
          ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => (L[u.val + 1]'(s5_succ_lt hL u.isLt)).dF)).sum := by
      intro L hL; cases L with | nil => simp at hL; clear * - hL hM3; omega | cons a tl =>
        simp only [s5ItemsDF, List.map_cons, List.sum_cons, List.getElem_cons_zero, List.getElem_cons_succ]
        congr 1; rw [hmap_fr, ← List.sum_ofFn]; congr 1
        apply List.ext_getElem (by simp at hL ⊢; clear * - hL hM3; omega); intro i hi _; simp
    have hb := hsum_L b_cur hblen; have hc := hsum_L c_in hclen
    have hadd : ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => (b_cur[u.val + 1]'(hbi u)).dF)).sum +
        ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => (c_in[u.val + 1]'(hci u)).dF)).sum =
        ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => O u + u_t u)).sum := by
      rw [hmap_fr, hmap_fr, hmap_fr, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun u _ => hDu_eq u)
    clear * - hb hc hadd hD0_eq; omega
  have hW_tot_bc : W0_raw + ((List.finRange (M - 1)).map W).sum = b₁ + c₁ := by
    have hL : ∀ (L : List ℕ) (hL : L.length = M - 1),
        L.sum = ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => L[u.val]'(hL.symm ▸ u.isLt))).sum := by
      intro L hL; rw [hmap_fr, ← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hL]); intro i hi _; simp
    have h1 := hL eb_int hebl; have h2 := hL ec_int hecl
    have hadd : ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => eb_int[u.val]'(hebi u))).sum +
        ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => ec_int[u.val]'(heci u))).sum =
        ((List.finRange (M - 1)).map W).sum := by
      rw [hmap_fr, hmap_fr, hmap_fr, ← Finset.sum_add_distrib]
    clear * - h1 h2 hadd heb_tot hec_tot; dsimp only [W0_raw]; omega
  let nt_raw := (List.finRange (M - 1)).filter (fun u => decide (0 < O u + W u + u_t u))
  let cl := (List.finRange (M - 1)).filter (fun u => decide (O u + W u + u_t u = 0))
  let nt := s5SortBy key nt_raw
  have hsort_nt := s5SortBy_props key nt_raw
  have hpart_raw : (nt_raw : Multiset (Fin (M - 1))) + (cl : Multiset (Fin (M - 1))) =
      (List.finRange (M - 1) : Multiset (Fin (M - 1))) := by
    have h1 := Multiset.filter_add_not (fun u : Fin (M - 1) => 0 < O u + W u + u_t u) (List.finRange (M - 1) : Multiset (Fin (M - 1)))
    have h2 : (cl : Multiset (Fin (M - 1))) = Multiset.filter (fun u : Fin (M - 1) => ¬ 0 < O u + W u + u_t u)
        (List.finRange (M - 1) : Multiset (Fin (M - 1))) := by
      dsimp only [cl]; rw [Multiset.filter_coe]; congr 1
      exact List.filter_congr (fun u _ => by simp)
    rw [h2]; dsimp only [nt_raw]; rw [← Multiset.filter_coe]; simpa using h1
  have hpart_nt : (nt : Multiset (Fin (M - 1))) + (cl : Multiset (Fin (M - 1))) =
      (List.finRange (M - 1) : Multiset (Fin (M - 1))) := by
    rw [hsort_nt.1]; exact hpart_raw
  have hnt_len : nt.length + cl.length = M - 1 := by
    have := congrArg Multiset.card hpart_nt; simp at this; exact this
  have hcl_z : ∀ u ∈ cl, O u + W u + u_t u = 0 := fun u hu => by simpa using (List.mem_filter.mp hu).2
  have hnt_ge2 : ∀ u ∈ nt, 2 ≤ cost u := fun u hu => by
    have hm : u ∈ nt_raw := Multiset.mem_coe.mp (hsort_nt.1 ▸ Multiset.mem_coe.mpr hu)
    have hp : 0 < O u + W u + u_t u := by simpa using (List.mem_filter.mp hm).2
    clear * - hp; dsimp only [cost]; omega
  have hnt_sum : (nt.map cost).sum + cl.length + (O0 + u0_box + W0_box) = (p - 1) + (q - 1) + C0 := by
    have h1 := congrArg (fun m : Multiset (Fin (M - 1)) => (m.map cost).sum) hpart_nt
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_coe, Multiset.sum_coe] at h1
    have hcl_cost : (cl.map cost).sum = cl.length := by
      have haux : ∀ L : List (Fin (M - 1)), (∀ u ∈ L, O u + W u + u_t u = 0) → (L.map cost).sum = L.length := fun L hL => by
        induction L with
        | nil => simp
        | cons a r ih =>
          have ha := hL a (by simp)
          simp only [List.map_cons, List.sum_cons, List.length_cons, ih (fun x hx => hL x (List.mem_cons_of_mem a hx))]
          dsimp only [cost]; clear * - ha; omega
      exact haux cl hcl_z
    have hall_cost : ((List.finRange (M - 1)).map cost).sum =
        (M - 1) + ((List.finRange (M - 1)).map (fun u => O u + u_t u)).sum + ((List.finRange (M - 1)).map W).sum := by
      rw [hmap_fr, hmap_fr, hmap_fr]
      have : ∑ u : Fin (M - 1), cost u = ∑ u : Fin (M - 1), (1 + (O u + u_t u) + W u) :=
        Finset.sum_congr rfl (fun u _ => by clear * -; dsimp only [cost]; omega)
      rw [this, Finset.sum_add_distrib, Finset.sum_add_distrib]; simp
    clear * - h1 hcl_cost hall_cost hD_tot_eq hW_tot_bc hsum_f hW0u0_eq hp2 hq3 hM3 hMt1
    dsimp only [C0]; omega
  have hnt_pw_cost : List.Pairwise (fun a b => cost a ≥ cost b) nt :=
    hsort_nt.2.imp (fun {a b} h => by clear * - h; dsimp only [key] at h; split_ifs at h <;> omega)
  let ch : List (Fin (M - 1)) → List (Fin (M - 1)) → Fin (M - 1) → Bool :=
    fun Q1 Q3 _ => decide (C0 + q - 1 - (Q3.map cost).sum < C0 + p - 1 - (Q1.map cost).sum)
  have hgreedy := s5_2bin_greedy hM3 hp2 hpq hq3 hqt hMt1 hMpq (rfl : C0 = t - M) cost nt
    hnt_pw_cost hnt_ge2
    (fun u _ => by have h1 := hcost_leB u; have h2 := hDu_eq u; clear * - h1 h2; dsimp only [cost, C0, W]; omega)
    hnt_len hnt_sum ch
  rcases hgreedy with ⟨P1, P3, hP_ms, hP1l, hP1s, hP3l, hP3s, hrun⟩ | ⟨_, _, _, h0z, _, _⟩
  · have hW_tot_eq : (P1.map wu).sum + (P3.map wu).sum = ((List.finRange (M - 1)).map wu).sum := by
      have htot_ms : (P1 : Multiset (Fin (M - 1))) + (P3 : Multiset (Fin (M - 1))) + (cl : Multiset (Fin (M - 1))) =
          (List.finRange (M - 1) : Multiset (Fin (M - 1))) := by rw [hP_ms, hpart_nt]
      have h1 := congrArg (fun m : Multiset (Fin (M - 1)) => (m.map wu).sum) htot_ms
      simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_coe, Multiset.sum_coe] at h1
      have hcl_w : (cl.map wu).sum = 0 := List.sum_eq_zero (fun x hx => by
        rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩; have h := hcl_z u hu; clear * - h; dsimp only [wu]; omega)
      clear * - h1 hcl_w; omega
    have hbd_ops0 : ∀ op ∈ ops0, 2 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm := fun op hop => by
      rcases List.mem_filter.mp hop with ⟨hm, hge⟩
      exact ⟨by simpa using hge, (hbd_all 0 (by clear * - hM3; omega) op hm).2⟩
    have hbd_opsu : ∀ u : Fin (M - 1), ∀ op ∈ ops u, 2 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm := fun u op hop => by
      rcases List.mem_filter.mp hop with ⟨hm, hge⟩
      exact ⟨by simpa using hge, (hbd_all (u.val + 1) (by have := u.isLt; clear * - hM3 this; omega) op hm).2⟩
    have hflat_filter : ∀ (L : List (Fin (M - 1))),
        ((L.map (fun u => (b_cur[u.val + 1]'(hbi u)).ops ++ (c_in[u.val + 1]'(hci u)).ops)).flatten).filter
          (fun op => decide (2 ≤ s5OpDF op)) = (L.map ops).flatten := by
      intro L; induction L with | nil => simp | cons a r ih => simp [ops, List.filter_append, ih]
    have hflat_u1 : ∀ (L : List (Fin (M - 1))),
        (((L.map (fun u => (b_cur[u.val + 1]'(hbi u)).ops ++ (c_in[u.val + 1]'(hci u)).ops)).flatten).filter
          (fun op => decide (s5OpDF op = 1))).length = (L.map u_t).sum := by
      intro L; induction L with
      | nil => simp
      | cons a r ih =>
        rw [List.map_cons, List.flatten_cons, List.filter_append, List.length_append, List.map_cons, List.sum_cons, ih]
    have hwu_split : ∀ (L : List (Fin (M - 1))),
        (L.map wu).sum = (L.map W).sum + (L.map u_t).sum := by
      intro L; induction L with | nil => simp | cons a r ih => simp [wu, ih]; clear * -; omega
    have happly_box : ∀ (P1' P3' : List (Fin (M - 1))) (pl0 pl1 pl3 : List (S5Op × Fin 3)),
        (P1' : Multiset (Fin (M - 1))) + (P3' : Multiset (Fin (M - 1))) = (nt : Multiset (Fin (M - 1))) →
        P1'.length ≤ p - 1 → P3'.length ≤ q - 1 →
        (pl0.map Prod.fst : Multiset S5Op) = (ops0 : Multiset S5Op) →
        (pl1.map Prod.fst : Multiset S5Op) = (((P1'.map ops).flatten) : Multiset S5Op) →
        (pl3.map Prod.fst : Multiset S5Op) = (((P3'.map ops).flatten) : Multiset S5Op) →
        (∀ z ∈ pl1, z.2 = 0 ∨ z.2 = 1) → (∀ z ∈ pl3, z.2 = 0 ∨ z.2 = 2) →
        C0 - (W0_box + u0_box + (P1'.map wu).sum + (P3'.map wu).sum) ≤
          (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
          (pl1.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
          (pl3.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum →
        (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
          (pl1.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
          (pl3.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum ≤ C0 →
        (p - 1 - P1'.length) - (W0_box + u0_box + (P1'.map wu).sum + cl.length) ≤
          (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum +
          (pl1.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum →
        (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum +
          (pl1.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum ≤ p - 1 - P1'.length →
        (q - 1 - P3'.length) - (W0_box + u0_box + (P3'.map wu).sum + cl.length) ≤
          (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum +
          (pl3.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum →
        (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum +
          (pl3.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum ≤ q - 1 - P3'.length →
        S5BoxCert d p q t b₁ c₁ d_00 eb_int ec_int b_cur c_in := by
      intro P1' P3' pl0 pl1 pl3 hms' hl1' hl3' hf0 hf1 hf3 hfa1 hfa3 h0lo h0hi h1lo h1hi h2lo h2hi
      exact s5_originA1_box_apply hM3 hp2 hq3 hMt1 b_cur c_in hblen hclen hb_all hc_all
        js je d_int eb_int ec_int hdil hebl hecl hd_tot hb0_eq hc0_eq hpt heb_tot hec_tot hjs_ne
        hsum_f P1' P3' cl (by rw [hms', hpart_nt])
        (fun u hu => by have h1 := hcl_z u hu; have h2 := hDu_eq u; clear * - h1 h2; dsimp only [W] at h1; omega)
        hl1' hl3' pl0 pl1 pl3 hf0 (by rw [hflat_filter]; exact hf1) (by rw [hflat_filter]; exact hf3)
        hfa1 hfa3
        (by rw [hflat_u1 P1', hflat_u1 P3']; have hw1 := hwu_split P1'; have hw3 := hwu_split P3'
            dsimp only [C0, W0_raw, u0_raw, ops0_all, W] at h0lo hW0u0_eq hw1 hw3 ⊢
            clear * - h0lo hW0u0_eq hw1 hw3; omega)
        h0hi
        (by rw [hflat_u1 P1']; have hw1 := hwu_split P1'
            dsimp only [W0_raw, u0_raw, ops0_all, W] at h1lo hW0u0_eq hw1 ⊢
            clear * - h1lo hW0u0_eq hw1; omega)
        h1hi
        (by rw [hflat_u1 P3']; have hw3 := hwu_split P3'
            dsimp only [W0_raw, u0_raw, ops0_all, W] at h2lo hW0u0_eq hw3 ⊢
            clear * - h2lo hW0u0_eq hw3; omega)
        h2hi hd
    have h2wu_nt : W0_box = 0 → 2 ≤ (nt.filter (fun u => decide (1 ≤ wu u))).length := by
      intro hW0b0
      have htight : (eb0 + ec0) + u0_raw ≤ max (Dm - 2) u0_raw := by
        dsimp only [W0_box, u0_box, W0_raw, u0_raw, ops0_all] at hW0b0 hW0u0_eq ⊢
        clear * - hW0b0 hW0u0_eq; omega
      have h2f := h2wu_if_tight htight
      have h1 := congrArg (fun m : Multiset (Fin (M - 1)) => (m.filter (fun u => 1 ≤ wu u)).card) hpart_nt
      simp only [Multiset.filter_add, Multiset.card_add, Multiset.filter_coe, Multiset.coe_card] at h1
      have hcl_0 : (cl.filter (fun u => decide (1 ≤ wu u))).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro u hu; have h := hcl_z u hu; clear * - h; dsimp only [wu]; simp; omega
      dsimp only [wu, W, u_t] at h1 hcl_0 ⊢; clear * - h1 hcl_0 h2f; omega
    have h2wu_of_w0 : ∀ (isP1 : Bool), W0_box = 0 →
        ((if isP1 then P1 else P3).map wu).sum = 0 →
        2 ≤ ((if isP1 then P3 else P1).filter (fun u => decide (1 ≤ wu u))).length := by
      intro isP1 hW0b0 hws0
      have h2 := h2wu_nt hW0b0
      have h1 := congrArg (fun m : Multiset (Fin (M - 1)) => (m.filter (fun u => 1 ≤ wu u)).card) hP_ms
      simp only [Multiset.filter_add, Multiset.card_add, Multiset.filter_coe, Multiset.coe_card] at h1
      have h0 : ((if isP1 then P1 else P3).filter (fun u => decide (1 ≤ wu u))).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro u hu; have hle := List.le_sum_of_mem (List.mem_map_of_mem (f := wu) hu)
        clear * - hle hws0; simp; omega
      cases isP1 <;> simp only [Bool.false_eq_true, ↓reduceIte] at h0 ⊢ <;> clear * - h1 h0 h2 <;> omega
    have hW0_poth : ∀ (isP1 : Bool), W0_box = 0 → ((if isP1 then P1 else P3).map wu).sum = 0 →
        2 ≤ (if isP1 then P3 else P1).length := fun isP1 hW0b0 hws0 =>
      le_trans (h2wu_of_w0 isP1 hW0b0 hws0) (List.length_filter_le _ _)
    have hov_call : ∀ (isP1 : Bool),
        let P_s := if isP1 then P1 else P3
        let P_oth := if isP1 then P3 else P1
        let hi_s := if isP1 then p - 1 - P1.length else q - 1 - P3.length
        let hi_oth := if isP1 then q - 1 - P3.length else p - 1 - P1.length
        let ops_s := s5SortBy s5OpDF ((P_s.map ops).flatten)
        let ops_oth := (P_oth.map ops).flatten
        hi_s < (ops_s.map s5OpDF).sum →
        ((ops_s.map s5OpDF).sum + (Dm - 1) ≤ C0 + hi_s ∨ (ops_oth.map s5OpDF).sum ≤ hi_oth) ∧
        ((s5Greedy1D s5OpDF hi_s ops_s 0).2.map s5OpDF).sum ≤ C0 := fun isP1 hov =>
      s5_box_ov_greedy_universal hM3 hp2 hpq hq3 hqt hMt1 rfl hDm3 hu0_ge O W u_t ops
        (fun _ => rfl) hbd_opsu hO_ub (by rw [hW0u0_eq]; exact hCap0_ge) nt P1 P3 hnt_len hnt_ge2
        (by clear * - hnt_sum; omega) hsort_nt.2 hP_ms hrun hW_tot_eq isP1 hov
        (by by_cases h1 : 1 ≤ W0_box + cl.length + ((if isP1 then P1 else P3).map wu).sum
            · exact Or.inl h1
            · right; refine ⟨by clear * - h1; omega, by clear * - h1; omega,
                by dsimp only [wu] at h1; clear * - h1; omega,
                h2wu_of_w0 isP1 (by clear * - h1; omega) (by clear * - h1; omega)⟩)
        (hW0_poth isP1)
    by_cases hW0z_case : W0_box = 0 ∧ u0_box = Dm - 2 ∧ cl.length = 0 ∧
        (((P1.map wu).sum = 0 ∧ Dm - 2 < p - 1 - P1.length) ∨
         ((P3.map wu).sum = 0 ∧ Dm - 2 < q - 1 - P3.length))
    · rcases hW0z_case with ⟨hW0b0, hu0_eq, hcl0, hside⟩
      have hnt_len0 : nt.length = M - 1 := by clear * - hnt_len hcl0; omega
      have hnt_sum0 : (nt.map cost).sum + (O0 + u0_box) = (p - 1) + (q - 1) + C0 := by
        clear * - hnt_sum hW0b0 hcl0; omega
      have hO_ub0 : ∀ u, O u ≤ O0 + Dm ∨ (O u ≤ O0 + Dm + 2 ∧ ∃ op ∈ ops u, s5OpDF op = 2) := fun u => by
        have := hO_ub u; dsimp only at this
        have hu_le : u0_raw ≤ Dm - 2 := hu0_eq ▸ le_max_right (Dm - 2) u0_raw
        have hmax : max (Dm - 2) u0_raw = Dm - 2 := max_eq_left hu_le
        dsimp only [u0_raw, ops0_all] at hmax
        rw [hmax, Nat.sub_self, add_zero] at this; exact this
      have hrep : ∀ (isP1_em : Bool), ((if isP1_em then P1 else P3).map wu).sum = 0 →
          u0_box < (if isP1_em then p - 1 - P1.length else q - 1 - P3.length) →
          S5BoxCert d p q t b₁ c₁ d_00 eb_int ec_int b_cur c_in := by
        intro isP1_em hw0 hhi_gt
        have hCap0_rep : 2 * (Dm - 1) ≤ u0_box + ((List.finRange (M - 1)).map (fun u => W u + u_t u)).sum := by
          have h : Dm + u0_box ≤ W0_box + u0_box + ((List.finRange (M - 1)).map wu).sum := by
            rw [hW0u0_eq]; exact hCap0_ge
          dsimp only [wu] at h; clear * - h hW0b0 hu0_eq hDm3; omega
        rcases s5_box_W0z_repair hM3 hp2 hpq hq3 hqt hMt1 hMpq rfl hDm3 hu0_eq ops0 rfl hbd_ops0
            O W u_t ops (fun _ => rfl) hbd_opsu hO_ub0 hCap0_rep
            nt P1 P3 hnt_len0 hnt_ge2 hnt_sum0 hsort_nt.2 hP_ms hrun hW_tot_eq
            (h2wu_nt hW0b0) isP1_em hw0 hhi_gt
            (fun hov_raw => (hov_call isP1_em (by
              have hs := s5SortBy_props s5OpDF (((if isP1_em then P1 else P3).map ops).flatten)
              have hsum := congrArg (fun m : Multiset S5Op => (m.map s5OpDF).sum) hs.1
              simp only [Multiset.map_coe, Multiset.sum_coe] at hsum; rw [hsum]; exact hov_raw)).2) with
          ⟨P1', P3', pl0, pl1, pl3, hms', hl1', hl3', hf0, hf1, hf3, hfa1, hfa3, h0lo, h0hi, h1lo, h1hi, h2lo, h2hi⟩
        exact happly_box P1' P3' pl0 pl1 pl3 hms' hl1' hl3' hf0 hf1 hf3 hfa1 hfa3
          (by dsimp only [wu]; clear * - h0lo hW0b0; omega) h0hi
          (by dsimp only [wu]; clear * - h1lo hW0b0 hcl0; omega) h1hi
          (by dsimp only [wu]; clear * - h2lo hW0b0 hcl0; omega) h2hi
      rcases hside with ⟨hw0, hgt⟩ | ⟨hw0, hgt⟩
      · exact hrep true hw0 (by rw [hu0_eq]; exact hgt)
      · exact hrep false hw0 (by rw [hu0_eq]; exact hgt)
    · have hhi1_eq : C0 + (p - 1 - P1.length) + (q - 1 - P3.length) =
          O0 + ((P1.map ops).flatten.map s5OpDF).sum + ((P3.map ops).flatten.map s5OpDF).sum +
          (W0_box + u0_box + (P1.map wu).sum + (P3.map wu).sum) + cl.length := by
        have hcost_sp : ∀ L : List (Fin (M - 1)),
            (L.map cost).sum = L.length + ((L.map ops).flatten.map s5OpDF).sum + (L.map wu).sum := by
          intro L; induction L with | nil => simp | cons a r ih => simp [cost, wu, O, ih]; clear * -; omega
        have hsum_P13 : (P1.map cost).sum + (P3.map cost).sum = (nt.map cost).sum := by
          simpa [Multiset.map_add, Multiset.sum_add] using congrArg (fun m : Multiset (Fin (M - 1)) => (m.map cost).sum) hP_ms
        have hc1 := hcost_sp P1; have hc3 := hcost_sp P3
        clear * - hsum_P13 hnt_sum hc1 hc3 hP1l hP3l; omega
      have hCap1_ok : 0 < (p - 1 - P1.length) - (W0_box + u0_box + (P1.map wu).sum + cl.length) →
          Dm - 1 ≤ W0_box + u0_box + (P1.map wu).sum + cl.length := by
        intro hpos
        by_contra hlt
        have h1 : W0_box = 0 ∧ cl.length = 0 ∧ (P1.map wu).sum = 0 ∧ u0_box = Dm - 2 := by
          clear * - hlt hu0_ge hDm3; omega
        exact hW0z_case ⟨h1.1, h1.2.2.2, h1.2.1, Or.inl ⟨h1.2.2.1, by clear * - hpos h1; omega⟩⟩
      have hCap2_ok : 0 < (q - 1 - P3.length) - (W0_box + u0_box + (P3.map wu).sum + cl.length) →
          Dm - 1 ≤ W0_box + u0_box + (P3.map wu).sum + cl.length := by
        intro hpos
        by_contra hlt
        have h1 : W0_box = 0 ∧ cl.length = 0 ∧ (P3.map wu).sum = 0 ∧ u0_box = Dm - 2 := by
          clear * - hlt hu0_ge hDm3; omega
        exact hW0z_case ⟨h1.1, h1.2.2.2, h1.2.1, Or.inr ⟨h1.2.2.1, by clear * - hpos h1; omega⟩⟩
      have hCap0_ge' : 2 * (Dm - 1) ≤ W0_box + u0_box + (P1.map wu).sum + (P3.map wu).sum := by
        have h : Dm + u0_box ≤ W0_box + u0_box + ((List.finRange (M - 1)).map wu).sum := by
          rw [hW0u0_eq]; exact hCap0_ge
        rw [add_assoc, hW_tot_eq]; clear * - h hu0_ge hDm3; omega
      have hbd_flat : ∀ (L : List (Fin (M - 1))), ∀ op ∈ (L.map ops).flatten, 2 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm :=
        fun L op hop => by
          rcases List.mem_flatten.mp hop with ⟨A, hA, ho⟩; rcases List.mem_map.mp hA with ⟨u, _, rfl⟩
          exact hbd_opsu u op ho
      have hP_len_sum : P1.length + P3.length + cl.length = M - 1 := by
        have := congrArg Multiset.card hP_ms; simp at this; clear * - this hnt_len; omega
      have hcost_sp : ∀ L : List (Fin (M - 1)),
          (L.map cost).sum = L.length + ((L.map ops).flatten.map s5OpDF).sum + (L.map wu).sum := by
        intro L; induction L with
        | nil => simp
        | cons a r ih => simp only [List.map_cons, List.sum_cons, List.length_cons, List.flatten_cons,
            List.map_append, List.sum_append, cost, wu, O, ih]; clear * -; omega
      have hhi_zero_pack : ∀ (P_z P_oth : List (Fin (M - 1))) (l_z l_oth : ℕ) (fz foth : Fin 3),
          fz ≠ 0 → foth ≠ 0 → fz ≠ foth →
          (P_z : Multiset (Fin (M - 1))) + (P_oth : Multiset (Fin (M - 1))) = (nt : Multiset (Fin (M - 1))) →
          P_z.length = l_z → P_oth.length ≤ l_oth →
          (P_z.map cost).sum ≤ C0 + l_z →
          cl.length ≤ l_oth - P_oth.length →
          C0 + (l_oth - P_oth.length) = O0 + ((P_z.map ops).flatten.map s5OpDF).sum +
            ((P_oth.map ops).flatten.map s5OpDF).sum +
            (W0_box + u0_box + (P_z.map wu).sum + (P_oth.map wu).sum) + cl.length →
          (0 < ((P_z.map ops).flatten.map s5OpDF).sum →
            ((s5Greedy1D s5OpDF 0 (s5SortBy s5OpDF ((P_z.map ops).flatten)) 0).2.map s5OpDF).sum ≤ C0) →
          (W0_box = 0 → (P_oth.map wu).sum = 0 →
            2 ≤ (P_z.filter (fun u => decide (1 ≤ wu u))).length) →
          (0 < (l_oth - P_oth.length) - (W0_box + u0_box + (P_oth.map wu).sum + cl.length) →
            Dm - 1 ≤ W0_box + u0_box + (P_oth.map wu).sum + cl.length) →
          ∃ (P_z' P_oth' : List (Fin (M - 1))) (pl0 pl_z pl_oth : List (S5Op × Fin 3)),
            (P_z' : Multiset (Fin (M - 1))) + (P_oth' : Multiset (Fin (M - 1))) = (nt : Multiset (Fin (M - 1))) ∧
            P_z'.length ≤ l_z ∧ P_oth'.length ≤ l_oth ∧
            (pl0.map Prod.fst : Multiset S5Op) = (ops0 : Multiset S5Op) ∧
            (pl_z.map Prod.fst : Multiset S5Op) = (((P_z'.map ops).flatten) : Multiset S5Op) ∧
            (pl_oth.map Prod.fst : Multiset S5Op) = (((P_oth'.map ops).flatten) : Multiset S5Op) ∧
            (∀ z ∈ pl_z, z.2 = 0 ∨ z.2 = fz) ∧ (∀ z ∈ pl_oth, z.2 = 0 ∨ z.2 = foth) ∧
            C0 - (W0_box + u0_box + (P_z'.map wu).sum + (P_oth'.map wu).sum) ≤
              (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
              (pl_z.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
              (pl_oth.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum ∧
            (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
              (pl_z.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
              (pl_oth.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum ≤ C0 ∧
            (l_z - P_z'.length) - (W0_box + u0_box + (P_z'.map wu).sum + cl.length) ≤
              (pl0.map (fun z : S5Op × Fin 3 => if z.2 = fz then s5OpDF z.1 else 0)).sum +
              (pl_z.map (fun z : S5Op × Fin 3 => if z.2 = fz then s5OpDF z.1 else 0)).sum ∧
            (pl0.map (fun z : S5Op × Fin 3 => if z.2 = fz then s5OpDF z.1 else 0)).sum +
              (pl_z.map (fun z : S5Op × Fin 3 => if z.2 = fz then s5OpDF z.1 else 0)).sum ≤ l_z - P_z'.length ∧
            (l_oth - P_oth'.length) - (W0_box + u0_box + (P_oth'.map wu).sum + cl.length) ≤
              (pl0.map (fun z : S5Op × Fin 3 => if z.2 = foth then s5OpDF z.1 else 0)).sum +
              (pl_oth.map (fun z : S5Op × Fin 3 => if z.2 = foth then s5OpDF z.1 else 0)).sum ∧
            (pl0.map (fun z : S5Op × Fin 3 => if z.2 = foth then s5OpDF z.1 else 0)).sum +
              (pl_oth.map (fun z : S5Op × Fin 3 => if z.2 = foth then s5OpDF z.1 else 0)).sum ≤ l_oth - P_oth'.length := by
        intro P_z P_oth l_z l_oth fz foth hfz0 hfoth0 hdiff hms_z hlz hlo hsz hn0l hsum_z hov_z h2wu_z hCapo_ok
        have hCap0_z : 2 * (Dm - 1) ≤ W0_box + u0_box + (P_z.map wu).sum + (P_oth.map wu).sum := by
          have h1 := congrArg (fun m : Multiset (Fin (M - 1)) => (m.map wu).sum) (hms_z.trans hP_ms.symm)
          simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_coe, Multiset.sum_coe] at h1
          clear * - hCap0_ge' h1; omega
        have hOz_wu : ((P_z.map ops).flatten.map s5OpDF).sum + (P_z.map wu).sum ≤ C0 := by
          have hc := hcost_sp P_z; clear * - hc hsz hlz; omega
        by_cases hA : Dm - 1 ≤ W0_box + u0_box + (P_oth.map wu).sum ∨
            (l_oth - P_oth.length) ≤ W0_box + u0_box + (P_oth.map wu).sum + cl.length
        · rcases s5_box_hi_zero_pack_core ops0 ((P_z.map ops).flatten) ((P_oth.map ops).flatten)
              (Dm := Dm) (C0 := C0) (hi_oth := l_oth - P_oth.length)
              (Cap0 := W0_box + u0_box + (P_z.map wu).sum + (P_oth.map wu).sum)
              (Cap_oth := W0_box + u0_box + (P_oth.map wu).sum + cl.length) (n0 := cl.length)
              fz foth hfz0 hfoth0 hdiff hDm3 hbd_ops0 (hbd_flat P_oth) hCap0_z
              (fun hpos => by rcases hA with h1 | h2; clear * - h1; omega; clear * - hpos h2; omega)
              hn0l (by clear * - hOz_wu; omega) hsum_z hov_z with
            ⟨pl0, pl_z, pl_oth, hf0, hfz, hfo, hfaz, hfao, h0lo, h0hi, hFz0, holo, hohi⟩
          exact ⟨P_z, P_oth, pl0, pl_z, pl_oth, hms_z, le_of_eq hlz, hlo, hf0, hfz, hfo, hfaz, hfao,
            h0lo, h0hi, by rw [hlz, Nat.sub_self]; simp, by rw [hlz, Nat.sub_self, hFz0], holo, hohi⟩
        · push Not at hA
          rcases hA with ⟨hwo_lt, hhi_gt⟩
          have hCapo_ge := hCapo_ok (by clear * - hhi_gt; omega)
          have htight : W0_box = 0 ∧ u0_box = Dm - 2 ∧ (P_oth.map wu).sum = 0 ∧ 1 ≤ cl.length := by
            clear * - hwo_lt hCapo_ge hu0_ge hDm3; omega
          rcases htight with ⟨hW00, hu0e, hwo0, hcl1⟩
          have h2wu_f := h2wu_z hW00 hwo0
          have hne_f : P_z.filter (fun u => decide (1 ≤ wu u)) ≠ [] := by
            intro h; rw [h] at h2wu_f; simp at h2wu_f
          rcases List.exists_mem_of_ne_nil _ hne_f with ⟨v, hvf⟩
          have hv_mem : v ∈ P_z := (List.mem_filter.mp hvf).1
          have hv_wu1 : 1 ≤ wu v := by simpa using (List.mem_filter.mp hvf).2
          let P_z' := P_z.erase v
          let P_oth' := v :: P_oth
          have hms_er : (v ::ₘ (P_z' : Multiset (Fin (M - 1)))) = (P_z : Multiset (Fin (M - 1))) :=
            Multiset.cons_erase (Multiset.mem_coe.mpr hv_mem)
          have hms' : (P_z' : Multiset (Fin (M - 1))) + (P_oth' : Multiset (Fin (M - 1))) = (nt : Multiset (Fin (M - 1))) := by
            rw [← hms_z, ← hms_er]; dsimp only [P_oth']; rw [← Multiset.cons_coe, Multiset.cons_add, Multiset.add_cons]
          have hlz' : P_z'.length + 1 = l_z := by
            have := congrArg Multiset.card hms_er; simp at this; clear * - this hlz; omega
          have hlo' : P_oth'.length = P_oth.length + 1 := by simp [P_oth']
          have hlo_le' : P_oth'.length ≤ l_oth := by clear * - hlo' hlo hhi_gt hCapo_ge hDm3; omega
          have hwu_er : wu v + (P_z'.map wu).sum = (P_z.map wu).sum := by
            have := congrArg (fun m : Multiset (Fin (M - 1)) => (m.map wu).sum) hms_er; simpa using this
          have hwu_o' : (P_oth'.map wu).sum = wu v := by simp [P_oth', hwo0]
          have hO_flat : ∀ L : List (Fin (M - 1)), ((L.map ops).flatten.map s5OpDF).sum = (L.map O).sum := by
            intro L; induction L with
            | nil => simp
            | cons a r ih => simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.map_append, List.sum_append, O, ih]
          have hO_er : O v + ((P_z'.map ops).flatten.map s5OpDF).sum = ((P_z.map ops).flatten.map s5OpDF).sum := by
            rw [hO_flat, hO_flat]; simpa using congrArg (fun m : Multiset (Fin (M - 1)) => (m.map O).sum) hms_er
          have hO_o' : ((P_oth'.map ops).flatten.map s5OpDF).sum = O v + ((P_oth.map ops).flatten.map s5OpDF).sum := by
            rw [hO_flat, hO_flat]; simp [P_oth']
          rcases s5_box_hi0_pack ops0 ((P_z'.map ops).flatten) ((P_oth'.map ops).flatten)
              (Dm := Dm) (hi0 := C0) (hi_oth := l_oth - P_oth'.length)
              (Cap0 := W0_box + u0_box + (P_z'.map wu).sum + (P_oth'.map wu).sum)
              (Cap_oth := W0_box + u0_box + (P_oth'.map wu).sum + cl.length)
              (n0 := cl.length) (δ := 1) fz foth hfz0 hfoth0 hdiff
              (by clear * - hDm3; omega) le_rfl
              (fun op hop => ⟨by have := (hbd_ops0 op hop).1; clear * - this; omega, (hbd_ops0 op hop).2⟩)
              (fun op hop => ⟨by have := (hbd_flat P_oth' op hop).1; clear * - this; omega, (hbd_flat P_oth' op hop).2⟩)
              (by clear * - hCap0_z hwu_er hwu_o' hwo0; omega)
              (by clear * - hu0e hwu_o' hv_wu1 hDm3; omega)
              (by clear * - hu0e hwu_o' hv_wu1 hDm3; omega)
              (by clear * - hn0l hlo' hhi_gt hCapo_ge hDm3; omega)
              (by clear * - hOz_wu hO_er; omega)
              (by clear * - hOz_wu hO_er hwu_er hwu_o' hwo0; omega)
              (by dsimp only [O0] at hsum_z; clear * - hsum_z hO_er hO_o' hwu_er hwu_o' hwo0 hlo' hhi_gt hCapo_ge hDm3; omega) with
            ⟨pl0, pl_z, pl_oth, hf0, hfz, hfo, hfaz, hfao, h0lo, h0hi, hFz0, holo, hohi⟩
          exact ⟨P_z', P_oth', pl0, pl_z, pl_oth, hms', by clear * - hlz'; omega, hlo_le', hf0, hfz, hfo, hfaz, hfao,
            h0lo, h0hi, by clear * - hlz' hu0e hcl1 hDm3; omega, by rw [hFz0]; exact Nat.zero_le _, holo, hohi⟩
      by_cases hhi1_z : p - 1 - P1.length = 0
      · rcases hhi_zero_pack P1 P3 (p - 1) (q - 1) 1 2 (by decide) (by decide) (by decide) hP_ms
            (by clear * - hhi1_z hP1l; omega) hP3l (by clear * - hP1s hp2 hC0_pos; omega)
            (by clear * - hP_len_sum hhi1_z hP1l hP3l hMpq hp2 hq3 hM3; omega)
            (by rw [hhi1_z, add_zero] at hhi1_eq; exact hhi1_eq)
            (fun hpos => by
              have h := (hov_call true (by
                have hs := s5SortBy_props s5OpDF ((P1.map ops).flatten)
                have hsum := congrArg (fun m : Multiset S5Op => (m.map s5OpDF).sum) hs.1
                simp only [Multiset.map_coe, Multiset.sum_coe] at hsum
                simp only [↓reduceIte, hhi1_z, hsum]; exact hpos)).2
              simpa only [↓reduceIte, hhi1_z] using h)
            (fun hW0 hwo => by simpa using h2wu_of_w0 false hW0 hwo) hCap2_ok with
          ⟨P1', P3', pl0, pl1, pl3, hms', hl1', hl3', hf0, hf1, hf3, hfa1, hfa3, h0lo, h0hi, h1lo, h1hi, h2lo, h2hi⟩
        exact happly_box P1' P3' pl0 pl1 pl3 hms' hl1' hl3' hf0 hf1 hf3 hfa1 hfa3 h0lo h0hi h1lo h1hi h2lo h2hi
      · by_cases hhi2_z : q - 1 - P3.length = 0
        · rcases hhi_zero_pack P3 P1 (q - 1) (p - 1) 2 1 (by decide) (by decide) (by decide)
              (by rw [add_comm]; exact hP_ms) (by clear * - hhi2_z hP3l; omega) hP1l
              (by clear * - hP3s hq3 hC0_pos; omega)
              (by clear * - hP_len_sum hhi2_z hP1l hP3l hMpq hp2 hq3 hM3; omega)
              (by rw [hhi2_z, add_zero] at hhi1_eq; clear * - hhi1_eq; omega)
              (fun hpos => by
                have h := (hov_call false (by
                  have hs := s5SortBy_props s5OpDF ((P3.map ops).flatten)
                  have hsum := congrArg (fun m : Multiset S5Op => (m.map s5OpDF).sum) hs.1
                  simp only [Multiset.map_coe, Multiset.sum_coe] at hsum
                  simp only [Bool.false_eq_true, ↓reduceIte, hhi2_z, hsum]; exact hpos)).2
                simpa only [Bool.false_eq_true, ↓reduceIte, hhi2_z] using h)
              (fun hW0 hwo => by simpa using h2wu_of_w0 true hW0 hwo) hCap1_ok with
            ⟨P3', P1', pl0, pl3, pl1, hms', hl3', hl1', hf0, hf3, hf1, hfa3, hfa1, h0lo, h0hi, h2lo, h2hi, h1lo, h1hi⟩
          have h0w_eq : W0_box + u0_box + (P3'.map wu).sum + (P1'.map wu).sum =
              W0_box + u0_box + (P1'.map wu).sum + (P3'.map wu).sum := by clear * -; omega
          rw [h0w_eq] at h0lo
          exact happly_box P1' P3' pl0 pl1 pl3 (by rw [add_comm]; exact hms') hl1' hl3' hf0 hf1 hf3
            hfa1 hfa3 (by clear * - h0lo; omega) (by clear * - h0hi; omega) h1lo h1hi h2lo h2hi
        · have hpl_of_ov : ∀ (isP1 : Bool),
              let P_s := if isP1 then P1 else P3
              let P_oth := if isP1 then P3 else P1
              let hi_s := if isP1 then p - 1 - P1.length else q - 1 - P3.length
              let hi_oth := if isP1 then q - 1 - P3.length else p - 1 - P1.length
              let f_s : Fin 3 := if isP1 then 1 else 2
              let ops_raw := (P_s.map ops).flatten
              hi_s < (ops_raw.map s5OpDF).sum →
              (ops_raw.map s5OpDF).sum + (Dm - 1) ≤ C0 + hi_s ∨
              (((P_oth.map ops).flatten.map s5OpDF).sum ≤ hi_oth ∧
              ∃ pl_s : List (S5Op × Fin 3), pl_s.map Prod.fst = ops_raw ∧
                (∀ z ∈ pl_s, z.2 = 0 ∨ z.2 = f_s) ∧
                (pl_s.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum ≤ C0 ∧
                (pl_s.map (fun z : S5Op × Fin 3 => if z.2 = f_s then s5OpDF z.1 else 0)).sum ≤ hi_s ∧
                hi_s - (W0_box + u0_box + (P_s.map wu).sum + cl.length) ≤
                  (pl_s.map (fun z : S5Op × Fin 3 => if z.2 = f_s then s5OpDF z.1 else 0)).sum) := by
            intro isP1 P_s P_oth hi_s hi_oth f_s ops_raw hov_raw
            have hfs0 : f_s ≠ 0 := by cases isP1 <;> decide
            let ops_s := s5SortBy s5OpDF ops_raw
            have hsort_s := s5SortBy_props s5OpDF ops_raw
            have hsum_s : (ops_s.map s5OpDF).sum = (ops_raw.map s5OpDF).sum := by
              simpa [ops_s] using congrArg (fun m : Multiset S5Op => (m.map s5OpDF).sum) hsort_s.1
            rcases hov_call isP1 (by rw [hsum_s]; exact hov_raw) with ⟨hdisj, hR_le⟩
            rcases hdisj with hsum_ok | hoth_le
            · left; rw [hsum_s] at hsum_ok; exact hsum_ok
            · right
              have hgr := s5Greedy1D_props s5OpDF hi_s ops_s 0 (Nat.zero_le _)
              have hpl_p := s5Greedy1DPlace_props s5OpDF hi_s f_s 0 hfs0 ops_s 0
              have hperm : ops_raw.Perm ops_s := Multiset.coe_eq_coe.mp hsort_s.1.symm
              rcases s5_tag_perm (s5Greedy1DPlace s5OpDF hi_s f_s 0 ops_s 0) hperm hpl_p.1 with ⟨pl_s, hfst_s, hms_s⟩
              have h0_eq : (pl_s.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum =
                  ((s5Greedy1D s5OpDF hi_s ops_s 0).2.map s5OpDF).sum := by
                have := congrArg (fun m : Multiset (S5Op × Fin 3) => (m.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum) hms_s
                simpa [hpl_p.2.2.2.1] using this
              have hf_eq : (pl_s.map (fun z : S5Op × Fin 3 => if z.2 = f_s then s5OpDF z.1 else 0)).sum =
                  ((s5Greedy1D s5OpDF hi_s ops_s 0).1.map s5OpDF).sum := by
                have := congrArg (fun m : Multiset (S5Op × Fin 3) => (m.map (fun z : S5Op × Fin 3 => if z.2 = f_s then s5OpDF z.1 else 0)).sum) hms_s
                simpa [hpl_p.2.2.1] using this
              refine ⟨hoth_le, pl_s, hfst_s,
                fun z hz => (hpl_p.2.1 z (Multiset.mem_coe.mp (hms_s ▸ Multiset.mem_coe.mpr hz))).symm,
                by rw [h0_eq]; exact hR_le, by rw [hf_eq]; simpa using hgr.2.1, ?_⟩
              rw [hf_eq]
              by_cases hcap_lt : 0 < hi_s - (W0_box + u0_box + (P_s.map wu).sum + cl.length)
              · have hCap_ge : Dm - 1 ≤ W0_box + u0_box + (P_s.map wu).sum + cl.length := by
                  cases isP1
                  · exact hCap2_ok hcap_lt
                  · exact hCap1_ok hcap_lt
                have hR_ne : (s5Greedy1D s5OpDF hi_s ops_s 0).2 ≠ [] := by
                  intro hnil
                  have hGR := congrArg (fun m : Multiset S5Op => (m.map s5OpDF).sum) hgr.1
                  rw [hnil] at hGR; simp at hGR; have h1 := hgr.2.1; clear * - hGR h1 hsum_s hov_raw; omega
                rcases List.exists_mem_of_ne_nil _ hR_ne with ⟨r0, hr0⟩
                have hr0_gt := hgr.2.2 r0 hr0
                have hr0_in : r0 ∈ ops_raw :=
                  Multiset.mem_coe.mp (hsort_s.1 ▸ (hgr.1 ▸ Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hr0))))
                have hr0_le := (hbd_flat P_s r0 hr0_in).2
                clear * - hr0_gt hr0_le hCap_ge hDm3; omega
              · clear * - hcap_lt; omega
          have heq_cap0 : W0_box + (P1.map wu).sum + (P3.map wu).sum + u0_box + 0 + 0 =
              W0_box + u0_box + (P1.map wu).sum + (P3.map wu).sum := by clear * -; omega
          have heq_cap1 : W0_box + (P1.map wu).sum + u0_box + 0 + cl.length =
              W0_box + u0_box + (P1.map wu).sum + cl.length := by clear * -; omega
          have heq_cap2 : W0_box + (P3.map wu).sum + u0_box + 0 + cl.length =
              W0_box + u0_box + (P3.map wu).sum + cl.length := by clear * -; omega
          rcases s5_place_gt1_box ops0 ((P1.map ops).flatten) ((P3.map ops).flatten)
              (D0 := Dm) (D1 := Dm) (D3 := Dm) (hi0 := C0) (hi1 := p - 1 - P1.length) (hi2 := q - 1 - P3.length)
              (W0 := W0_box) (W1 := (P1.map wu).sum) (W3 := (P3.map wu).sum) (u0 := u0_box) (u1 := 0) (u3 := 0)
              (n0 := cl.length) (by clear * - hDm3; omega) (by clear * - hDm3; omega) (by clear * - hDm3; omega)
              (fun op hop => ⟨by have h := (hbd_ops0 op hop).1; clear * - h; omega, (hbd_ops0 op hop).2⟩)
              (fun op hop => ⟨by have h := (hbd_flat P1 op hop).1; clear * - h; omega, (hbd_flat P1 op hop).2⟩)
              (fun op hop => ⟨by have h := (hbd_flat P3 op hop).1; clear * - h; omega, (hbd_flat P3 op hop).2⟩)
              (by clear * - hhi1_eq; dsimp only [O0] at hhi1_eq; omega)
              (by have := hcost_sp P1; clear * - this hP1s hP1l hp2 hC0_pos; omega)
              (by have := hcost_sp P3; clear * - this hP3s hP3l hq3 hC0_pos; omega)
              (by clear * - hP_len_sum hP1l hP3l hMpq hp2 hq3 hM3; omega)
              (fun _ => by simp only [max_self]; clear * - hCap0_ge' hDm3; omega)
              (fun h => by rw [heq_cap1] at h ⊢; simp only [max_self]; exact hCap1_ok h)
              (fun h => by rw [heq_cap2] at h ⊢; simp only [max_self]; exact hCap2_ok h)
              (by clear * - hCap0_ge'; omega)
              (fun _ _ => Or.inl (by clear * - hCap0_ge' hDm3; omega))
              (by clear * - hCap0_ge'; omega) (by clear * - hCap0_ge'; omega) (by clear * - hCap0_ge'; omega)
              (fun _ _ => by clear * - hC0_pos hu0_ge hDm3; omega)
              (fun h1 => by
                rcases hpl_of_ov true h1 with hsum_ok | ⟨hoth_le, pl1, hf1, hfa1, h01, h11, hlo1⟩
                · exact Or.inl (Or.inl hsum_ok)
                · exact Or.inr ⟨hoth_le, pl1, hf1, hfa1, h01, h11, by rw [heq_cap1]; exact hlo1⟩)
              (fun h3 => by
                rcases hpl_of_ov false h3 with hsum_ok | ⟨hoth_le, pl3, hf3, hfa3, h03, h23, hlo3⟩
                · exact Or.inl (Or.inl hsum_ok)
                · exact Or.inr ⟨hoth_le, pl3, hf3, hfa3, h03, h23, by rw [heq_cap2]; exact hlo3⟩)
              (fun _ _ _ => by simp only [max_self]; clear * - hhi1_z hu0_ge hDm3; omega)
              (fun _ _ _ => by simp only [max_self]; clear * - hhi2_z hu0_ge hDm3; omega) with
            ⟨pl0, pl1, pl3, hf0, hf1, hf3, hfa1, hfa3, _, h0lo, h0hi, h1lo, h1hi, h2lo, h2hi⟩
          rw [heq_cap0] at h0lo; rw [heq_cap1] at h1lo; rw [heq_cap2] at h2lo
          exact happly_box P1 P3 pl0 pl1 pl3 hP_ms hP1l hP3l (by rw [hf0]) (by rw [hf1]) (by rw [hf3])
            hfa1 hfa3 h0lo h0hi h1lo h1hi h2lo h2hi
  · exfalso; clear * - h0z hu0_ge hDm3; omega


private lemma s5_F3A_box_core_W0pos {d M p q t sr b₁ c₁ Dm d_00 d_start d_end eb0 ec0 u0_box W0_box : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hMpq : M ≤ p + q - 2) (hDm3 : 3 ≤ Dm)
    (b_cur c_in : List S5Item) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hc_all : ∀ it ∈ c_in, it.valid false)
    (hbd_b : ∀ it ∈ b_cur, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (hbd_c : ∀ it ∈ c_in, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (js je : Fin (M - 1)) (d_int eb_int ec_int : List ℕ)
    (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1)
    (hd_tot : d_00 + d_start + d_end + d_int.sum = sr)
    (hb0_eq : 3 + d_00 + d_start + eb0 = (b_cur[0]'(s5_lt0 hblen hM3)).deg)
    (hc0_eq : 3 + d_00 + d_end + ec0 = (c_in[0]'(s5_lt0 hclen hM3)).deg)
    (hpt : ∀ i (hi : i < M - 1),
      2 + d_int[i]'(hdil.symm ▸ hi) + (if i = je.val then d_end else 0) + eb_int[i]'(hebl.symm ▸ hi) =
        (b_cur[i + 1]'(s5_succ_lt hblen hi)).deg ∧
      2 + d_int[i]'(hdil.symm ▸ hi) + (if i = js.val then d_start else 0) + ec_int[i]'(hecl.symm ▸ hi) =
        (c_in[i + 1]'(s5_succ_lt hclen hi)).deg)
    (heb_tot : eb0 + eb_int.sum = c₁) (hec_tot : ec0 + ec_int.sum = b₁)
    (hjs_ne : 0 < d_start → 0 < d_end → js ≠ je)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF b_cur + s5ItemsDF c_in + b₁ + c₁)
    (hu0_ge : Dm - 2 ≤ u0_box) (hW0_pos : 1 ≤ W0_box)
    (hW0u0_eq : W0_box + u0_box = (eb0 + ec0) +
      (((b_cur[0]'(s5_lt0 hblen hM3)).ops ++ (c_in[0]'(s5_lt0 hclen hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length)
    (hCap0_ge : Dm + u0_box ≤ (eb0 + ec0) +
      (((b_cur[0]'(s5_lt0 hblen hM3)).ops ++ (c_in[0]'(s5_lt0 hclen hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length +
      ((List.finRange (M - 1)).map (fun u : Fin (M - 1) =>
        (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) +
        (((b_cur[u.val + 1]'(s5_succ_lt hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).ops).filter
          (fun op => decide (s5OpDF op = 1))).length)).sum)
    (hO_ub : ∀ u : Fin (M - 1),
      let ops0 := ((b_cur[0]'(s5_lt0 hblen hM3)).ops ++ (c_in[0]'(s5_lt0 hclen hM3)).ops).filter (fun op => decide (2 ≤ s5OpDF op))
      let O0_eff := (ops0.map s5OpDF).sum + (u0_box - (Dm - 2))
      let opsu := ((b_cur[u.val + 1]'(s5_succ_lt hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).ops).filter (fun op => decide (2 ≤ s5OpDF op))
      (opsu.map s5OpDF).sum ≤ O0_eff + Dm ∨
      ((opsu.map s5OpDF).sum ≤ O0_eff + Dm + 2 ∧ ∃ op ∈ opsu, s5OpDF op = 2))
    (hcost_leB : ∀ u : Fin (M - 1),
      1 + ((b_cur[u.val + 1]'(s5_succ_lt hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).dF) +
        (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) ≤ (t - M) + q - 1)
    (hd : d = p + q + t + sr + s5ItemsDS b_cur + s5ItemsDS c_in) :
    S5BoxCert d p q t b₁ c₁ d_00 eb_int ec_int b_cur c_in := by
  let C0 := t - M
  have hC0_pos : 1 ≤ C0 := by clear * - hMt1; dsimp only [C0]; omega
  have hb0i : 0 < b_cur.length := s5_lt0 hblen hM3
  have hc0i : 0 < c_in.length := s5_lt0 hclen hM3
  have hbi : ∀ u : Fin (M - 1), u.val + 1 < b_cur.length := fun u => s5_succ_lt hblen u.isLt
  have hci : ∀ u : Fin (M - 1), u.val + 1 < c_in.length := fun u => s5_succ_lt hclen u.isLt
  have hebi : ∀ u : Fin (M - 1), u.val < eb_int.length := fun u => hebl.symm ▸ u.isLt
  have heci : ∀ u : Fin (M - 1), u.val < ec_int.length := fun u => hecl.symm ▸ u.isLt
  let ops0_all := (b_cur[0]'hb0i).ops ++ (c_in[0]'hc0i).ops
  let ops0 := ops0_all.filter (fun op => decide (2 ≤ s5OpDF op))
  let O0 := (ops0.map s5OpDF).sum
  let u0_raw := (ops0_all.filter (fun op => decide (s5OpDF op = 1))).length
  let W0_raw := eb0 + ec0
  let ops : Fin (M - 1) → List S5Op := fun u =>
    ((b_cur[u.val + 1]'(hbi u)).ops ++ (c_in[u.val + 1]'(hci u)).ops).filter (fun op => decide (2 ≤ s5OpDF op))
  let O : Fin (M - 1) → ℕ := fun u => ((ops u).map s5OpDF).sum
  let u_t : Fin (M - 1) → ℕ := fun u =>
    (((b_cur[u.val + 1]'(hbi u)).ops ++ (c_in[u.val + 1]'(hci u)).ops).filter (fun op => decide (s5OpDF op = 1))).length
  let W : Fin (M - 1) → ℕ := fun u => eb_int[u.val]'(hebi u) + ec_int[u.val]'(heci u)
  let wu : Fin (M - 1) → ℕ := fun u => W u + u_t u
  let cost : Fin (M - 1) → ℕ := fun u => 1 + O u + W u + u_t u
  let key : Fin (M - 1) → ℕ := fun u => 2 * cost u + (if W u + u_t u = 0 then 1 else 0)
  have hbd_all : ∀ (i : ℕ) (hi : i < M), ∀ op ∈ (b_cur[i]'(by clear * - hblen hi; omega)).ops ++
      (c_in[i]'(by clear * - hclen hi; omega)).ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm := fun i hi op hop => by
    rcases List.mem_append.mp hop with h | h
    · exact hbd_b _ (List.getElem_mem _) op h
    · exact hbd_c _ (List.getElem_mem _) op h
  have hdf_split : ∀ (L : List S5Op), (∀ op ∈ L, 1 ≤ s5OpDF op) →
      s5OpsDF L = ((L.filter (fun op => decide (2 ≤ s5OpDF op))).map s5OpDF).sum +
        (L.filter (fun op => decide (s5OpDF op = 1))).length := by
    intro L; induction L with
    | nil => intro _; simp [s5OpsDF]
    | cons a r ih =>
      intro h1; have ha := h1 a (by simp); have ihr := ih (fun x hx => h1 x (List.mem_cons_of_mem a hx))
      simp only [s5OpsDF, List.filter_cons]
      by_cases h2 : 2 ≤ s5OpDF a
      · have hne1 : ¬ s5OpDF a = 1 := by clear * - h2; omega
        simp [h2, hne1]; clear * - ihr; omega
      · have heq1 : s5OpDF a = 1 := by clear * - ha h2; omega
        simp [heq1]; clear * - ihr; omega
  have hs5OpsDF_app : ∀ (L1 L2 : List S5Op), s5OpsDF (L1 ++ L2) = s5OpsDF L1 + s5OpsDF L2 := by
    intro L1; induction L1 with | nil => intro L2; simp [s5OpsDF] | cons a r ih => intro L2; simp [s5OpsDF, ih]; clear * -; omega
  have hD0_eq : (b_cur[0]'hb0i).dF + (c_in[0]'hc0i).dF = O0 + u0_raw := by
    have h := hdf_split ops0_all (fun op hop => (hbd_all 0 (by clear * - hM3; omega) op hop).1)
    dsimp only [S5Item.dF, ops0_all, ops0, O0, u0_raw] at h ⊢; rw [← hs5OpsDF_app]; exact h
  have hDu_eq : ∀ u : Fin (M - 1), (b_cur[u.val + 1]'(hbi u)).dF + (c_in[u.val + 1]'(hci u)).dF = O u + u_t u := by
    intro u; have h := hdf_split ((b_cur[u.val + 1]'(hbi u)).ops ++ (c_in[u.val + 1]'(hci u)).ops)
      (fun op hop => (hbd_all (u.val + 1) (by have := u.isLt; clear * - hM3 this; omega) op hop).1)
    dsimp only [S5Item.dF, ops, O, u_t] at h ⊢; rw [← hs5OpsDF_app]; exact h
  have hmap_fr : ∀ {n : ℕ} (f : Fin n → ℕ), ((List.finRange n).map f).sum = ∑ u : Fin n, f u := by
    intro n f; rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem <;> simp
  have hD_tot_eq : (O0 + u0_raw) + ((List.finRange (M - 1)).map (fun u => O u + u_t u)).sum =
      s5ItemsDF b_cur + s5ItemsDF c_in := by
    have hsum_L : ∀ (L : List S5Item) (hL : L.length = M),
        s5ItemsDF L = (L[0]'(s5_lt0 hL hM3)).dF +
          ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => (L[u.val + 1]'(s5_succ_lt hL u.isLt)).dF)).sum := by
      intro L hL; cases L with | nil => simp at hL; clear * - hL hM3; omega | cons a tl =>
        simp only [s5ItemsDF, List.map_cons, List.sum_cons, List.getElem_cons_zero, List.getElem_cons_succ]
        congr 1; rw [hmap_fr, ← List.sum_ofFn]; congr 1
        apply List.ext_getElem (by simp at hL ⊢; clear * - hL hM3; omega); intro i hi _; simp
    have hb := hsum_L b_cur hblen; have hc := hsum_L c_in hclen
    have hadd : ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => (b_cur[u.val + 1]'(hbi u)).dF)).sum +
        ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => (c_in[u.val + 1]'(hci u)).dF)).sum =
        ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => O u + u_t u)).sum := by
      rw [hmap_fr, hmap_fr, hmap_fr, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun u _ => hDu_eq u)
    clear * - hb hc hadd hD0_eq; omega
  have hW_tot_bc : W0_raw + ((List.finRange (M - 1)).map W).sum = b₁ + c₁ := by
    have hL : ∀ (L : List ℕ) (hL : L.length = M - 1),
        L.sum = ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => L[u.val]'(hL.symm ▸ u.isLt))).sum := by
      intro L hL; rw [hmap_fr, ← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hL]); intro i hi _; simp
    have h1 := hL eb_int hebl; have h2 := hL ec_int hecl
    have hadd : ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => eb_int[u.val]'(hebi u))).sum +
        ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => ec_int[u.val]'(heci u))).sum =
        ((List.finRange (M - 1)).map W).sum := by
      rw [hmap_fr, hmap_fr, hmap_fr, ← Finset.sum_add_distrib]
    clear * - h1 h2 hadd heb_tot hec_tot; dsimp only [W0_raw]; omega
  let nt_raw := (List.finRange (M - 1)).filter (fun u => decide (0 < O u + W u + u_t u))
  let cl := (List.finRange (M - 1)).filter (fun u => decide (O u + W u + u_t u = 0))
  let nt := s5SortBy key nt_raw
  have hsort_nt := s5SortBy_props key nt_raw
  have hpart_raw : (nt_raw : Multiset (Fin (M - 1))) + (cl : Multiset (Fin (M - 1))) =
      (List.finRange (M - 1) : Multiset (Fin (M - 1))) := by
    have h1 := Multiset.filter_add_not (fun u : Fin (M - 1) => 0 < O u + W u + u_t u) (List.finRange (M - 1) : Multiset (Fin (M - 1)))
    have h2 : (cl : Multiset (Fin (M - 1))) = Multiset.filter (fun u : Fin (M - 1) => ¬ 0 < O u + W u + u_t u)
        (List.finRange (M - 1) : Multiset (Fin (M - 1))) := by
      dsimp only [cl]; rw [Multiset.filter_coe]; congr 1
      exact List.filter_congr (fun u _ => by simp)
    rw [h2]; dsimp only [nt_raw]; rw [← Multiset.filter_coe]; simpa using h1
  have hpart_nt : (nt : Multiset (Fin (M - 1))) + (cl : Multiset (Fin (M - 1))) =
      (List.finRange (M - 1) : Multiset (Fin (M - 1))) := by rw [hsort_nt.1]; exact hpart_raw
  have hnt_len : nt.length + cl.length = M - 1 := by
    have := congrArg Multiset.card hpart_nt; simp at this; exact this
  have hcl_z : ∀ u ∈ cl, O u + W u + u_t u = 0 := fun u hu => by simpa using (List.mem_filter.mp hu).2
  have hnt_ge2 : ∀ u ∈ nt, 2 ≤ cost u := fun u hu => by
    have hm : u ∈ nt_raw := Multiset.mem_coe.mp (hsort_nt.1 ▸ Multiset.mem_coe.mpr hu)
    have hp : 0 < O u + W u + u_t u := by simpa using (List.mem_filter.mp hm).2
    clear * - hp; dsimp only [cost]; omega
  have hnt_sum : (nt.map cost).sum + cl.length + (O0 + u0_box + W0_box) = (p - 1) + (q - 1) + C0 := by
    have h1 := congrArg (fun m : Multiset (Fin (M - 1)) => (m.map cost).sum) hpart_nt
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_coe, Multiset.sum_coe] at h1
    have hcl_cost : (cl.map cost).sum = cl.length := by
      have haux : ∀ L : List (Fin (M - 1)), (∀ u ∈ L, O u + W u + u_t u = 0) → (L.map cost).sum = L.length := fun L hL => by
        induction L with
        | nil => simp
        | cons a r ih =>
          have ha := hL a (by simp)
          simp only [List.map_cons, List.sum_cons, List.length_cons, ih (fun x hx => hL x (List.mem_cons_of_mem a hx))]
          dsimp only [cost]; clear * - ha; omega
      exact haux cl hcl_z
    have hall_cost : ((List.finRange (M - 1)).map cost).sum =
        (M - 1) + ((List.finRange (M - 1)).map (fun u => O u + u_t u)).sum + ((List.finRange (M - 1)).map W).sum := by
      rw [hmap_fr, hmap_fr, hmap_fr]
      have : ∑ u : Fin (M - 1), cost u = ∑ u : Fin (M - 1), (1 + (O u + u_t u) + W u) :=
        Finset.sum_congr rfl (fun u _ => by clear * -; dsimp only [cost]; omega)
      rw [this, Finset.sum_add_distrib, Finset.sum_add_distrib]; simp
    dsimp only [W0_raw, u0_raw, ops0_all] at hW_tot_bc hD_tot_eq
    clear * - h1 hcl_cost hall_cost hD_tot_eq hW_tot_bc hsum_f hW0u0_eq hp2 hq3 hM3 hMt1
    dsimp only [C0]; omega
  have hnt_pw_cost : List.Pairwise (fun a b => cost a ≥ cost b) nt :=
    hsort_nt.2.imp (fun {a b} h => by clear * - h; dsimp only [key] at h; split_ifs at h <;> omega)
  let ch : List (Fin (M - 1)) → List (Fin (M - 1)) → Fin (M - 1) → Bool :=
    fun Q1 Q3 _ => decide (C0 + q - 1 - (Q3.map cost).sum < C0 + p - 1 - (Q1.map cost).sum)
  have hgreedy := s5_2bin_greedy hM3 hp2 hpq hq3 hqt hMt1 hMpq (rfl : C0 = t - M) cost nt
    hnt_pw_cost hnt_ge2
    (fun u _ => by have h1 := hcost_leB u; have h2 := hDu_eq u; clear * - h1 h2; dsimp only [cost, C0, W]; omega)
    hnt_len hnt_sum ch
  rcases hgreedy with ⟨P1, P3, hP_ms, hP1l, hP1s, hP3l, hP3s, hrun⟩ | ⟨_, _, _, h0z, _, _⟩
  · have hW_tot_eq : (P1.map wu).sum + (P3.map wu).sum = ((List.finRange (M - 1)).map wu).sum := by
      have htot_ms : (P1 : Multiset (Fin (M - 1))) + (P3 : Multiset (Fin (M - 1))) + (cl : Multiset (Fin (M - 1))) =
          (List.finRange (M - 1) : Multiset (Fin (M - 1))) := by rw [hP_ms, hpart_nt]
      have h1 := congrArg (fun m : Multiset (Fin (M - 1)) => (m.map wu).sum) htot_ms
      simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_coe, Multiset.sum_coe] at h1
      have hcl_w : (cl.map wu).sum = 0 := List.sum_eq_zero (fun x hx => by
        rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩; have h := hcl_z u hu; clear * - h; dsimp only [wu]; omega)
      clear * - h1 hcl_w; omega
    have hbd_ops0 : ∀ op ∈ ops0, 2 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm := fun op hop => by
      rcases List.mem_filter.mp hop with ⟨hm, hge⟩
      exact ⟨by simpa using hge, (hbd_all 0 (by clear * - hM3; omega) op hm).2⟩
    have hbd_opsu : ∀ u : Fin (M - 1), ∀ op ∈ ops u, 2 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm := fun u op hop => by
      rcases List.mem_filter.mp hop with ⟨hm, hge⟩
      exact ⟨by simpa using hge, (hbd_all (u.val + 1) (by have := u.isLt; clear * - hM3 this; omega) op hm).2⟩
    have hflat_filter : ∀ (L : List (Fin (M - 1))),
        ((L.map (fun u => (b_cur[u.val + 1]'(hbi u)).ops ++ (c_in[u.val + 1]'(hci u)).ops)).flatten).filter
          (fun op => decide (2 ≤ s5OpDF op)) = (L.map ops).flatten := by
      intro L; induction L with | nil => simp | cons a r ih => simp [ops, List.filter_append, ih]
    have hflat_u1 : ∀ (L : List (Fin (M - 1))),
        (((L.map (fun u => (b_cur[u.val + 1]'(hbi u)).ops ++ (c_in[u.val + 1]'(hci u)).ops)).flatten).filter
          (fun op => decide (s5OpDF op = 1))).length = (L.map u_t).sum := by
      intro L; induction L with
      | nil => simp
      | cons a r ih =>
        rw [List.map_cons, List.flatten_cons, List.filter_append, List.length_append, List.map_cons, List.sum_cons, ih]
    have hwu_split : ∀ (L : List (Fin (M - 1))),
        (L.map wu).sum = (L.map W).sum + (L.map u_t).sum := by
      intro L; induction L with | nil => simp | cons a r ih => simp [wu, ih]; clear * -; omega
    have happly_box : ∀ (P1' P3' : List (Fin (M - 1))) (pl0 pl1 pl3 : List (S5Op × Fin 3)),
        (P1' : Multiset (Fin (M - 1))) + (P3' : Multiset (Fin (M - 1))) = (nt : Multiset (Fin (M - 1))) →
        P1'.length ≤ p - 1 → P3'.length ≤ q - 1 →
        (pl0.map Prod.fst : Multiset S5Op) = (ops0 : Multiset S5Op) →
        (pl1.map Prod.fst : Multiset S5Op) = (((P1'.map ops).flatten) : Multiset S5Op) →
        (pl3.map Prod.fst : Multiset S5Op) = (((P3'.map ops).flatten) : Multiset S5Op) →
        (∀ z ∈ pl1, z.2 = 0 ∨ z.2 = 1) → (∀ z ∈ pl3, z.2 = 0 ∨ z.2 = 2) →
        C0 - (W0_box + u0_box + (P1'.map wu).sum + (P3'.map wu).sum) ≤
          (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
          (pl1.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
          (pl3.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum →
        (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
          (pl1.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
          (pl3.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum ≤ C0 →
        (p - 1 - P1'.length) - (W0_box + u0_box + (P1'.map wu).sum + cl.length) ≤
          (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum +
          (pl1.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum →
        (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum +
          (pl1.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum ≤ p - 1 - P1'.length →
        (q - 1 - P3'.length) - (W0_box + u0_box + (P3'.map wu).sum + cl.length) ≤
          (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum +
          (pl3.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum →
        (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum +
          (pl3.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum ≤ q - 1 - P3'.length →
        S5BoxCert d p q t b₁ c₁ d_00 eb_int ec_int b_cur c_in := by
      intro P1' P3' pl0 pl1 pl3 hms' hl1' hl3' hf0 hf1 hf3 hfa1 hfa3 h0lo h0hi h1lo h1hi h2lo h2hi
      exact s5_originA1_box_apply hM3 hp2 hq3 hMt1 b_cur c_in hblen hclen hb_all hc_all
        js je d_int eb_int ec_int hdil hebl hecl hd_tot hb0_eq hc0_eq hpt heb_tot hec_tot hjs_ne
        hsum_f P1' P3' cl (by rw [hms', hpart_nt])
        (fun u hu => by have h1 := hcl_z u hu; have h2 := hDu_eq u; clear * - h1 h2; dsimp only [W] at h1; omega)
        hl1' hl3' pl0 pl1 pl3 hf0 (by rw [hflat_filter]; exact hf1) (by rw [hflat_filter]; exact hf3)
        hfa1 hfa3
        (by rw [hflat_u1 P1', hflat_u1 P3']; have hw1 := hwu_split P1'; have hw3 := hwu_split P3'
            dsimp only [C0, W] at h0lo hw1 hw3 ⊢; clear * - h0lo hW0u0_eq hw1 hw3; omega)
        h0hi
        (by rw [hflat_u1 P1']; have hw1 := hwu_split P1'
            dsimp only [W] at h1lo hw1 ⊢; clear * - h1lo hW0u0_eq hw1; omega)
        h1hi
        (by rw [hflat_u1 P3']; have hw3 := hwu_split P3'
            dsimp only [W] at h2lo hw3 ⊢; clear * - h2lo hW0u0_eq hw3; omega)
        h2hi hd
    have hov_call : ∀ (isP1 : Bool),
        let P_s := if isP1 then P1 else P3
        let P_oth := if isP1 then P3 else P1
        let hi_s := if isP1 then p - 1 - P1.length else q - 1 - P3.length
        let hi_oth := if isP1 then q - 1 - P3.length else p - 1 - P1.length
        let ops_s := s5SortBy s5OpDF ((P_s.map ops).flatten)
        let ops_oth := (P_oth.map ops).flatten
        hi_s < (ops_s.map s5OpDF).sum →
        ((ops_s.map s5OpDF).sum + (Dm - 1) ≤ C0 + hi_s ∨ (ops_oth.map s5OpDF).sum ≤ hi_oth) ∧
        ((s5Greedy1D s5OpDF hi_s ops_s 0).2.map s5OpDF).sum ≤ C0 := fun isP1 hov =>
      s5_box_ov_greedy_universal hM3 hp2 hpq hq3 hqt hMt1 rfl hDm3 hu0_ge O W u_t ops
        (fun _ => rfl) hbd_opsu hO_ub (by rw [hW0u0_eq]; exact hCap0_ge) nt P1 P3 hnt_len hnt_ge2
        (by clear * - hnt_sum; omega) hsort_nt.2 hP_ms hrun hW_tot_eq isP1 hov
        (Or.inl (by clear * - hW0_pos; omega)) (fun h0 => by exfalso; clear * - h0 hW0_pos; omega)
    have hcost_sp : ∀ L : List (Fin (M - 1)),
        (L.map cost).sum = L.length + ((L.map ops).flatten.map s5OpDF).sum + (L.map wu).sum := by
      intro L; induction L with
      | nil => simp
      | cons a r ih => simp only [List.map_cons, List.sum_cons, List.length_cons, List.flatten_cons,
          List.map_append, List.sum_append, cost, wu, O, ih]; clear * -; omega
    have hhi1_eq : C0 + (p - 1 - P1.length) + (q - 1 - P3.length) =
        O0 + ((P1.map ops).flatten.map s5OpDF).sum + ((P3.map ops).flatten.map s5OpDF).sum +
        (W0_box + u0_box + (P1.map wu).sum + (P3.map wu).sum) + cl.length := by
      have hsum_P13 : (P1.map cost).sum + (P3.map cost).sum = (nt.map cost).sum := by
        simpa [Multiset.map_add, Multiset.sum_add] using congrArg (fun m : Multiset (Fin (M - 1)) => (m.map cost).sum) hP_ms
      have hc1 := hcost_sp P1; have hc3 := hcost_sp P3
      clear * - hsum_P13 hnt_sum hc1 hc3 hP1l hP3l; omega
    have hCap0_ge' : 2 * (Dm - 1) ≤ W0_box + u0_box + (P1.map wu).sum + (P3.map wu).sum := by
      have h : Dm + u0_box ≤ W0_box + u0_box + ((List.finRange (M - 1)).map wu).sum := by
        rw [hW0u0_eq]; exact hCap0_ge
      rw [add_assoc, hW_tot_eq]; clear * - h hu0_ge hDm3; omega
    have hbd_flat : ∀ (L : List (Fin (M - 1))), ∀ op ∈ (L.map ops).flatten, 2 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm :=
      fun L op hop => by
        rcases List.mem_flatten.mp hop with ⟨A, hA, ho⟩; rcases List.mem_map.mp hA with ⟨u, _, rfl⟩
        exact hbd_opsu u op ho
    have hP_len_sum : P1.length + P3.length + cl.length = M - 1 := by
      have := congrArg Multiset.card hP_ms; simp at this; clear * - this hnt_len; omega
    by_cases hhi1_z : p - 1 - P1.length = 0
    · have hOz_wu : ((P1.map ops).flatten.map s5OpDF).sum + (P1.map wu).sum ≤ C0 := by
        have hc := hcost_sp P1; clear * - hc hP1s hhi1_z hP1l hp2 hC0_pos; omega
      rcases s5_box_hi_zero_pack_core ops0 ((P1.map ops).flatten) ((P3.map ops).flatten)
          (Dm := Dm) (C0 := C0) (hi_oth := q - 1 - P3.length)
          (Cap0 := W0_box + u0_box + (P1.map wu).sum + (P3.map wu).sum)
          (Cap_oth := W0_box + u0_box + (P3.map wu).sum + cl.length) (n0 := cl.length)
          1 2 (by decide) (by decide) (by decide) hDm3 hbd_ops0 (hbd_flat P3) hCap0_ge'
          (fun _ => by clear * - hW0_pos hu0_ge hDm3; omega)
          (by clear * - hP_len_sum hhi1_z hP1l hP3l hMpq hp2 hq3 hM3; omega)
          (by clear * - hOz_wu; omega)
          (by rw [hhi1_z, add_zero] at hhi1_eq; exact hhi1_eq)
          (fun hpos => by
            have h := (hov_call true (by
              have hs := s5SortBy_props s5OpDF ((P1.map ops).flatten)
              have hsum := congrArg (fun m : Multiset S5Op => (m.map s5OpDF).sum) hs.1
              simp only [Multiset.map_coe, Multiset.sum_coe] at hsum
              simp only [↓reduceIte, hhi1_z, hsum]; exact hpos)).2
            simpa only [↓reduceIte, hhi1_z] using h) with
        ⟨pl0, pl1, pl3, hf0, hf1, hf3, hfa1, hfa3, h0lo, h0hi, hF10, h2lo, h2hi⟩
      exact happly_box P1 P3 pl0 pl1 pl3 hP_ms hP1l hP3l hf0 hf1 hf3 hfa1 hfa3
        h0lo h0hi (by rw [hhi1_z]; simp) (by rw [hhi1_z, hF10]) h2lo h2hi
    · by_cases hhi2_z : q - 1 - P3.length = 0
      · have hOz_wu : ((P3.map ops).flatten.map s5OpDF).sum + (P3.map wu).sum ≤ C0 := by
          have hc := hcost_sp P3; clear * - hc hP3s hhi2_z hP3l hq3 hC0_pos; omega
        rcases s5_box_hi_zero_pack_core ops0 ((P3.map ops).flatten) ((P1.map ops).flatten)
            (Dm := Dm) (C0 := C0) (hi_oth := p - 1 - P1.length)
            (Cap0 := W0_box + u0_box + (P3.map wu).sum + (P1.map wu).sum)
            (Cap_oth := W0_box + u0_box + (P1.map wu).sum + cl.length) (n0 := cl.length)
            2 1 (by decide) (by decide) (by decide) hDm3 hbd_ops0 (hbd_flat P1)
            (by clear * - hCap0_ge'; omega)
            (fun _ => by clear * - hW0_pos hu0_ge hDm3; omega)
            (by clear * - hP_len_sum hhi2_z hP1l hP3l hMpq hp2 hq3 hM3; omega)
            (by clear * - hOz_wu; omega)
            (by rw [hhi2_z, add_zero] at hhi1_eq; clear * - hhi1_eq; omega)
            (fun hpos => by
              have h := (hov_call false (by
                have hs := s5SortBy_props s5OpDF ((P3.map ops).flatten)
                have hsum := congrArg (fun m : Multiset S5Op => (m.map s5OpDF).sum) hs.1
                simp only [Multiset.map_coe, Multiset.sum_coe] at hsum
                simp only [Bool.false_eq_true, ↓reduceIte, hhi2_z, hsum]; exact hpos)).2
              simpa only [Bool.false_eq_true, ↓reduceIte, hhi2_z] using h) with
          ⟨pl0, pl3, pl1, hf0, hf3, hf1, hfa3, hfa1, h0lo, h0hi, hF20, h1lo, h1hi⟩
        have h0w_eq : W0_box + u0_box + (P3.map wu).sum + (P1.map wu).sum =
            W0_box + u0_box + (P1.map wu).sum + (P3.map wu).sum := by clear * -; omega
        rw [h0w_eq] at h0lo
        exact happly_box P1 P3 pl0 pl1 pl3 hP_ms hP1l hP3l hf0 hf1 hf3 hfa1 hfa3
          (by clear * - h0lo; omega) (by clear * - h0hi; omega) h1lo h1hi
          (by rw [hhi2_z]; simp) (by rw [hhi2_z, hF20])
      · have hpl_of_ov : ∀ (isP1 : Bool),
            let P_s := if isP1 then P1 else P3
            let P_oth := if isP1 then P3 else P1
            let hi_s := if isP1 then p - 1 - P1.length else q - 1 - P3.length
            let hi_oth := if isP1 then q - 1 - P3.length else p - 1 - P1.length
            let f_s : Fin 3 := if isP1 then 1 else 2
            let ops_raw := (P_s.map ops).flatten
            hi_s < (ops_raw.map s5OpDF).sum →
            (ops_raw.map s5OpDF).sum + (Dm - 1) ≤ C0 + hi_s ∨
            (((P_oth.map ops).flatten.map s5OpDF).sum ≤ hi_oth ∧
            ∃ pl_s : List (S5Op × Fin 3), pl_s.map Prod.fst = ops_raw ∧
              (∀ z ∈ pl_s, z.2 = 0 ∨ z.2 = f_s) ∧
              (pl_s.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum ≤ C0 ∧
              (pl_s.map (fun z : S5Op × Fin 3 => if z.2 = f_s then s5OpDF z.1 else 0)).sum ≤ hi_s ∧
              hi_s - (W0_box + u0_box + (P_s.map wu).sum + cl.length) ≤
                (pl_s.map (fun z : S5Op × Fin 3 => if z.2 = f_s then s5OpDF z.1 else 0)).sum) := by
          intro isP1 P_s P_oth hi_s hi_oth f_s ops_raw hov_raw
          have hfs0 : f_s ≠ 0 := by cases isP1 <;> decide
          let ops_s := s5SortBy s5OpDF ops_raw
          have hsort_s := s5SortBy_props s5OpDF ops_raw
          have hsum_s : (ops_s.map s5OpDF).sum = (ops_raw.map s5OpDF).sum := by
            simpa [ops_s] using congrArg (fun m : Multiset S5Op => (m.map s5OpDF).sum) hsort_s.1
          rcases hov_call isP1 (by rw [hsum_s]; exact hov_raw) with ⟨hdisj, hR_le⟩
          rcases hdisj with hsum_ok | hoth_le
          · left; rw [hsum_s] at hsum_ok; exact hsum_ok
          · right
            have hgr := s5Greedy1D_props s5OpDF hi_s ops_s 0 (Nat.zero_le _)
            have hpl_p := s5Greedy1DPlace_props s5OpDF hi_s f_s 0 hfs0 ops_s 0
            have hperm : ops_raw.Perm ops_s := Multiset.coe_eq_coe.mp hsort_s.1.symm
            rcases s5_tag_perm (s5Greedy1DPlace s5OpDF hi_s f_s 0 ops_s 0) hperm hpl_p.1 with ⟨pl_s, hfst_s, hms_s⟩
            have h0_eq : (pl_s.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum =
                ((s5Greedy1D s5OpDF hi_s ops_s 0).2.map s5OpDF).sum := by
              have := congrArg (fun m : Multiset (S5Op × Fin 3) => (m.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum) hms_s
              simpa [hpl_p.2.2.2.1] using this
            have hf_eq : (pl_s.map (fun z : S5Op × Fin 3 => if z.2 = f_s then s5OpDF z.1 else 0)).sum =
                ((s5Greedy1D s5OpDF hi_s ops_s 0).1.map s5OpDF).sum := by
              have := congrArg (fun m : Multiset (S5Op × Fin 3) => (m.map (fun z : S5Op × Fin 3 => if z.2 = f_s then s5OpDF z.1 else 0)).sum) hms_s
              simpa [hpl_p.2.2.1] using this
            refine ⟨hoth_le, pl_s, hfst_s,
              fun z hz => (hpl_p.2.1 z (Multiset.mem_coe.mp (hms_s ▸ Multiset.mem_coe.mpr hz))).symm,
              by rw [h0_eq]; exact hR_le, by rw [hf_eq]; simpa using hgr.2.1, ?_⟩
            rw [hf_eq]
            have hR_ne : (s5Greedy1D s5OpDF hi_s ops_s 0).2 ≠ [] := by
              intro hnil
              have hGR := congrArg (fun m : Multiset S5Op => (m.map s5OpDF).sum) hgr.1
              rw [hnil] at hGR; simp at hGR; have h1 := hgr.2.1; clear * - hGR h1 hsum_s hov_raw; omega
            rcases List.exists_mem_of_ne_nil _ hR_ne with ⟨r0, hr0⟩
            have hr0_gt := hgr.2.2 r0 hr0
            have hr0_in : r0 ∈ ops_raw :=
              Multiset.mem_coe.mp (hsort_s.1 ▸ (hgr.1 ▸ Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hr0))))
            have hr0_le := (hbd_flat P_s r0 hr0_in).2
            clear * - hr0_gt hr0_le hW0_pos hu0_ge hDm3; omega
        have heq_cap0 : W0_box + (P1.map wu).sum + (P3.map wu).sum + u0_box + 0 + 0 =
            W0_box + u0_box + (P1.map wu).sum + (P3.map wu).sum := by clear * -; omega
        have heq_cap1 : W0_box + (P1.map wu).sum + u0_box + 0 + cl.length =
            W0_box + u0_box + (P1.map wu).sum + cl.length := by clear * -; omega
        have heq_cap2 : W0_box + (P3.map wu).sum + u0_box + 0 + cl.length =
            W0_box + u0_box + (P3.map wu).sum + cl.length := by clear * -; omega
        rcases s5_place_gt1_box ops0 ((P1.map ops).flatten) ((P3.map ops).flatten)
            (D0 := Dm) (D1 := Dm) (D3 := Dm) (hi0 := C0) (hi1 := p - 1 - P1.length) (hi2 := q - 1 - P3.length)
            (W0 := W0_box) (W1 := (P1.map wu).sum) (W3 := (P3.map wu).sum) (u0 := u0_box) (u1 := 0) (u3 := 0)
            (n0 := cl.length) (by clear * - hDm3; omega) (by clear * - hDm3; omega) (by clear * - hDm3; omega)
            (fun op hop => ⟨by have h := (hbd_ops0 op hop).1; clear * - h; omega, (hbd_ops0 op hop).2⟩)
            (fun op hop => ⟨by have h := (hbd_flat P1 op hop).1; clear * - h; omega, (hbd_flat P1 op hop).2⟩)
            (fun op hop => ⟨by have h := (hbd_flat P3 op hop).1; clear * - h; omega, (hbd_flat P3 op hop).2⟩)
            (by clear * - hhi1_eq; dsimp only [O0] at hhi1_eq; omega)
            (by have := hcost_sp P1; clear * - this hP1s hP1l hp2 hC0_pos; omega)
            (by have := hcost_sp P3; clear * - this hP3s hP3l hq3 hC0_pos; omega)
            (by clear * - hP_len_sum hP1l hP3l hMpq hp2 hq3 hM3; omega)
            (fun _ => by simp only [max_self]; clear * - hCap0_ge' hDm3; omega)
            (fun _ => by simp only [max_self]; clear * - hW0_pos hu0_ge hDm3; omega)
            (fun _ => by simp only [max_self]; clear * - hW0_pos hu0_ge hDm3; omega)
            (by clear * - hCap0_ge'; omega)
            (fun _ _ => Or.inl (by clear * - hCap0_ge' hDm3; omega))
            (by clear * - hCap0_ge'; omega) (by clear * - hCap0_ge'; omega) (by clear * - hCap0_ge'; omega)
            (fun _ _ => by clear * - hC0_pos hu0_ge hW0_pos hDm3; omega)
            (fun h1 => by
              rcases hpl_of_ov true h1 with hsum_ok | ⟨hoth_le, pl1, hf1, hfa1, h01, h11, hlo1⟩
              · exact Or.inl (Or.inl hsum_ok)
              · exact Or.inr ⟨hoth_le, pl1, hf1, hfa1, h01, h11, by rw [heq_cap1]; exact hlo1⟩)
            (fun h3 => by
              rcases hpl_of_ov false h3 with hsum_ok | ⟨hoth_le, pl3, hf3, hfa3, h03, h23, hlo3⟩
              · exact Or.inl (Or.inl hsum_ok)
              · exact Or.inr ⟨hoth_le, pl3, hf3, hfa3, h03, h23, by rw [heq_cap2]; exact hlo3⟩)
            (fun _ _ _ => by simp only [max_self]; clear * - hhi1_z hu0_ge hW0_pos hDm3; omega)
            (fun _ _ _ => by simp only [max_self]; clear * - hhi2_z hu0_ge hW0_pos hDm3; omega) with
          ⟨pl0, pl1, pl3, hf0, hf1, hf3, hfa1, hfa3, _, h0lo, h0hi, h1lo, h1hi, h2lo, h2hi⟩
        rw [heq_cap0] at h0lo; rw [heq_cap1] at h1lo; rw [heq_cap2] at h2lo
        exact happly_box P1 P3 pl0 pl1 pl3 hP_ms hP1l hP3l (by rw [hf0]) (by rw [hf1]) (by rw [hf3])
          hfa1 hfa3 h0lo h0hi h1lo h1hi h2lo h2hi
  · exfalso; clear * - h0z hu0_ge hW0_pos hDm3; omega



private lemma fin_sum_eq_list_map_sum {α β : Type*} [AddCommMonoid β] {M : ℕ} (f : Fin M → α) (g : α → β) :
    (∑ i : Fin M, g (f i)) = ((List.ofFn f).map g).sum := by
  rw [List.map_ofFn, List.sum_ofFn]; rfl

private theorem main_proof : OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1.H2 := by
  intro n p q t sr b₁ c₁ Dm d0 e0 k0 j di ek O
  dsimp only
  intro hp2 hpq hq3 hqt hMt1 hMpq hDm3 hO hsr hkt hkf hj hsumf hcost hcond
  let D (s : Bool) : Fin (n + 3) → ℕ :=
    Fin.cases (3 + d0 + e0 s + k0 s) (fun u => 2 + di u + (if u = j !s then e0 !s else 0) + ek s u)
  let bi (i : Fin (n + 3)) : S5Item := ⟨D true i, (O true i).map (mkDummyOp true)⟩
  let ci (i : Fin (n + 3)) : S5Item := ⟨D false i, (O false i).map (mkDummyOp false)⟩
  let b_cur : List S5Item := List.ofFn bi
  let c_in : List S5Item := List.ofFn ci
  let d_int : List ℕ := List.ofFn di
  let eb_int : List ℕ := List.ofFn (ek true)
  let ec_int : List ℕ := List.ofFn (ek false)
  have hblen : b_cur.length = n + 3 := List.length_ofFn
  have hclen : c_in.length = n + 3 := List.length_ofFn
  have hdil : d_int.length = n + 2 := List.length_ofFn
  have hebl : eb_int.length = n + 2 := List.length_ofFn
  have hecl : ec_int.length = n + 2 := List.length_ofFn
  have hM3 : 3 ≤ n + 3 := by omega
  have hbi_p : ∀ i, s5OpsValid true (bi i).ops ∧ (bi i).ops.map s5OpDF = O true i := fun i => by
    have h := mkDummyOps_props true (O true i) (fun x hx => (hO true i x hx).1); exact ⟨h.1, h.2.1⟩
  have hci_p : ∀ i, s5OpsValid false (ci i).ops ∧ (ci i).ops.map s5OpDF = O false i := fun i => by
    have h := mkDummyOps_props false (O false i) (fun x hx => (hO false i x hx).1); exact ⟨h.1, h.2.1⟩
  have hOps_df : ∀ (ops : List S5Op), s5OpsDF ops = (ops.map s5OpDF).sum := fun ops => by
    induction ops with | nil => rfl | cons x tl ih => simp [s5OpsDF, ih]
  have hOps_u1 : ∀ (ops1 ops2 : List S5Op),
      ((ops1 ++ ops2).filter (fun op => decide (s5OpDF op = 1))).length =
      (ops1.map s5OpDF).count 1 + (ops2.map s5OpDF).count 1 := fun ops1 ops2 => by
    have aux : ∀ (ops : List S5Op), (ops.filter (fun op => decide (s5OpDF op = 1))).length = (ops.map s5OpDF).count 1 := fun ops => by
      induction ops with | nil => rfl | cons x tl ih =>
        simp only [List.filter_cons, List.map_cons, List.count_cons]; by_cases h1 : s5OpDF x = 1 <;> simp [h1, ih]
    rw [List.filter_append, List.length_append, aux, aux]
  have hOps_o2 : ∀ (ops1 ops2 : List S5Op),
      (((ops1 ++ ops2).filter (fun op => decide (2 ≤ s5OpDF op))).map s5OpDF).sum =
      ((ops1.map s5OpDF ++ ops2.map s5OpDF).filter (fun x => decide (2 ≤ x))).sum := fun ops1 ops2 => by
    rw [← List.map_append, List.filter_map]; simp [Function.comp_def]
  have hOps_has2 : ∀ (ops1 ops2 : List S5Op),
      (∃ op ∈ (ops1 ++ ops2).filter (fun op => decide (2 ≤ s5OpDF op)), s5OpDF op = 2) ↔
      (2 ∈ ops1.map s5OpDF ∨ 2 ∈ ops2.map s5OpDF) := fun ops1 ops2 => by
    constructor
    · rintro ⟨op, hop, h2⟩
      rcases List.mem_append.mp (List.mem_filter.mp hop).1 with h | h
      · exact Or.inl (List.mem_map.mpr ⟨op, h, h2⟩)
      · exact Or.inr (List.mem_map.mpr ⟨op, h, h2⟩)
    · rintro (h | h) <;> rcases List.mem_map.mp h with ⟨op, hop, h2⟩
      · exact ⟨op, List.mem_filter.mpr ⟨List.mem_append_left _ hop, by simp [h2]⟩, h2⟩
      · exact ⟨op, List.mem_filter.mpr ⟨List.mem_append_right _ hop, by simp [h2]⟩, h2⟩
  have hbi_df : ∀ i, (bi i).dF = (O true i).sum := fun i => by rw [S5Item.dF, hOps_df, (hbi_p i).2]
  have hci_df : ∀ i, (ci i).dF = (O false i).sum := fun i => by rw [S5Item.dF, hOps_df, (hci_p i).2]
  have hD_ge2 : ∀ s i, 2 ≤ D s i := fun s i => Fin.cases (by dsimp [D]; omega) (fun u => by dsimp [D]; omega) i
  have hb_all : ∀ it ∈ b_cur, it.valid true := fun it hit => by
    rcases List.mem_ofFn.mp hit with ⟨i, rfl⟩; exact ⟨hD_ge2 true i, (hbi_p i).1⟩
  have hc_all : ∀ it ∈ c_in, it.valid false := fun it hit => by
    rcases List.mem_ofFn.mp hit with ⟨i, rfl⟩; exact ⟨hD_ge2 false i, (hci_p i).1⟩
  have hbd_b : ∀ it ∈ b_cur, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm := fun it hit op hop => by
    rcases List.mem_ofFn.mp hit with ⟨i, rfl⟩
    exact hO true i _ (by rw [← (hbi_p i).2]; exact List.mem_map_of_mem hop)
  have hbd_c : ∀ it ∈ c_in, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm := fun it hit op hop => by
    rcases List.mem_ofFn.mp hit with ⟨i, rfl⟩
    exact hO false i _ (by rw [← (hci_p i).2]; exact List.mem_map_of_mem hop)
  have hdf_tot : s5ItemsDF b_cur + s5ItemsDF c_in = ∑ s : Bool, ∑ i : Fin (n + 3), (O s i).sum := by
    rw [Fintype.sum_bool, s5ItemsDF, s5ItemsDF, ← fin_sum_eq_list_map_sum bi S5Item.dF, ← fin_sum_eq_list_map_sum ci S5Item.dF]
    congr 1
    · exact Finset.sum_congr rfl (fun i _ => hbi_df i)
    · exact Finset.sum_congr rfl (fun i _ => hci_df i)
  have hdt : d0 + e0 true + e0 false + d_int.sum = sr := by dsimp [d_int]; rw [List.sum_ofFn]; exact hsr
  have hebt : k0 true + eb_int.sum = c₁ := by dsimp [eb_int]; rw [List.sum_ofFn]; exact hkt
  have hect : k0 false + ec_int.sum = b₁ := by dsimp [ec_int]; rw [List.sum_ofFn]; exact hkf
  have hpt : ∀ i (hi : i < n + 2),
      2 + d_int[i]'(hdil.symm ▸ hi) + (if i = (j false).val then e0 false else 0) + eb_int[i]'(hebl.symm ▸ hi) =
        (b_cur[i + 1]'(s5_succ_lt hblen hi)).deg ∧
      2 + d_int[i]'(hdil.symm ▸ hi) + (if i = (j true).val then e0 true else 0) + ec_int[i]'(hecl.symm ▸ hi) =
        (c_in[i + 1]'(s5_succ_lt hclen hi)).deg := fun i hi => by
    simp only [d_int, eb_int, ec_int, b_cur, c_in, List.getElem_ofFn, bi, ci, D]
    have h1 : (⟨i + 1, by omega⟩ : Fin (n + 3)) = (⟨i, hi⟩ : Fin (n + 2)).succ := rfl
    rw [h1]; simp only [Fin.cases_succ, Fin.ext_iff]; exact ⟨rfl, rfl⟩
  have hcost' : ∀ u : Fin (n + 2),
      1 + ((b_cur[u.val + 1]'(s5_succ_lt hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).dF) +
        (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) ≤ (t - (n + 3)) + q - 1 := fun u => by
    have h1 : (⟨u.val + 1, by omega⟩ : Fin (n + 3)) = u.succ := rfl
    simp only [b_cur, c_in, eb_int, ec_int, List.getElem_ofFn, h1, Fin.eta, hbi_df, hci_df]
    have := hcost u; clear * - this; omega
  have hb_ops : ∀ i : Fin (n + 3), (b_cur[i.val]'(hblen.symm ▸ i.isLt)).ops.map s5OpDF = O true i := fun i => by
    simp only [b_cur, List.getElem_ofFn, Fin.eta, (hbi_p i).2]
  have hc_ops : ∀ i : Fin (n + 3), (c_in[i.val]'(hclen.symm ▸ i.isLt)).ops.map s5OpDF = O false i := fun i => by
    simp only [c_in, List.getElem_ofFn, Fin.eta, (hci_p i).2]
  have hb0_ops : (b_cur[0]'(s5_lt0 hblen hM3)).ops.map s5OpDF = O true 0 := hb_ops 0
  have hc0_ops : (c_in[0]'(s5_lt0 hclen hM3)).ops.map s5OpDF = O false 0 := hc_ops 0
  have hbs_ops : ∀ u : Fin (n + 2), (b_cur[u.val + 1]'(s5_succ_lt hblen u.isLt)).ops.map s5OpDF = O true u.succ := fun u => hb_ops u.succ
  have hcs_ops : ∀ u : Fin (n + 2), (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).ops.map s5OpDF = O false u.succ := fun u => hc_ops u.succ
  have heb_get : ∀ u : Fin (n + 2), eb_int[u.val]'(hebl.symm ▸ u.isLt) = ek true u := fun u => by
    simp only [eb_int, List.getElem_ofFn, Fin.eta]
  have hec_get : ∀ u : Fin (n + 2), ec_int[u.val]'(hecl.symm ▸ u.isLt) = ek false u := fun u => by
    simp only [ec_int, List.getElem_ofFn, Fin.eta]
  have hsum_w_eq :
      (k0 true + k0 false) + (((b_cur[0]'(s5_lt0 hblen hM3)).ops ++ (c_in[0]'(s5_lt0 hclen hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length +
      ((List.finRange (n + 2)).map (fun u : Fin (n + 2) =>
        (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) +
        (((b_cur[u.val + 1]'(s5_succ_lt hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).ops).filter
          (fun op => decide (s5OpDF op = 1))).length)).sum =
      ∑ i : Fin (n + 3), (Fin.cases (k0 true + k0 false) (fun u => ek true u + ek false u) i +
        ((O true i).count 1 + (O false i).count 1)) := by
    rw [Fin.sum_univ_succ]; simp only [Fin.cases_zero, Fin.cases_succ, hOps_u1, hb0_ops, hc0_ops]
    congr 1; rw [← List.sum_ofFn]; congr 1
    apply List.ext_getElem (by simp only [List.length_map, List.length_finRange, List.length_ofFn]); intro i hi _
    simp only [List.length_map, List.length_finRange] at hi
    simp only [List.getElem_map, List.getElem_finRange, List.getElem_ofFn, heb_get, hec_get, hbs_ops, hcs_ops, Fin.cast_mk]
  have hsumf' : p + q + t = (2 * (n + 3) + 1) + s5ItemsDF b_cur + s5ItemsDF c_in + b₁ + c₁ := by
    clear * - hdf_tot hsumf; omega
  have hcert : S5BoxCert (p + q + t + sr + s5ItemsDS b_cur + s5ItemsDS c_in) p q t b₁ c₁ d0 eb_int ec_int b_cur c_in := by
    rcases hcond with ⟨h1, h2, h3, h4⟩ | ⟨u0, hu0, hu0lt, hcap, ho⟩
    · refine s5_originA1_F3_box_core (d := p + q + t + sr + s5ItemsDS b_cur + s5ItemsDS c_in)
        hM3 hp2 hpq hq3 hqt hMt1 hMpq hDm3 b_cur c_in hblen hclen hb_all hc_all hbd_b hbd_c
        (j true) (j false) d_int eb_int ec_int hdil hebl hecl hdt (by simp [b_cur, bi, D]) (by simp [c_in, ci, D]) hpt
        hebt hect hj hsumf' ?_ ?_ ?_ hcost' ?_ rfl
      · simp only [hOps_u1, hb0_ops, hc0_ops]; exact h1
      · change Dm + max (Dm - 2) (((b_cur[0]'(s5_lt0 hblen hM3)).ops ++ (c_in[0]'(s5_lt0 hclen hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length ≤
          (k0 true + k0 false) + (((b_cur[0]'(s5_lt0 hblen hM3)).ops ++ (c_in[0]'(s5_lt0 hclen hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length +
          ((List.finRange (n + 2)).map (fun u : Fin (n + 2) =>
            (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) +
            (((b_cur[u.val + 1]'(s5_succ_lt hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).ops).filter
              (fun op => decide (s5OpDF op = 1))).length)).sum
        rw [hsum_w_eq]; simp only [hOps_u1, hb0_ops, hc0_ops]; exact h2
      · intro u; dsimp only; simp only [hOps_o2, hOps_u1, hOps_has2, hb0_ops, hc0_ops, hbs_ops, hcs_ops]; exact h3 u
      · intro htight
        have hcard := h4 (by simp only [hOps_u1, hb0_ops, hc0_ops] at htight; exact htight)
        change 2 ≤ ((List.finRange (n + 2)).filter (fun u : Fin (n + 2) =>
            decide (1 ≤ (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) +
              (((b_cur[u.val + 1]'(s5_succ_lt hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).ops).filter
                (fun op => decide (s5OpDF op = 1))).length))).length
        rw [← List.toFinset_card_of_nodup ((List.nodup_finRange (n + 2)).filter _)]
        have hfe : ((List.finRange (n + 2)).filter (fun u : Fin (n + 2) =>
            decide (1 ≤ (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) +
              (((b_cur[u.val + 1]'(s5_succ_lt hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).ops).filter
                (fun op => decide (s5OpDF op = 1))).length))).toFinset =
            univ.filter (fun u : Fin (n + 2) => 1 ≤ ek true u + ek false u + ((O true u.succ).count 1 + (O false u.succ).count 1)) := by
          ext u; simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
            Finset.mem_filter, Finset.mem_univ, heb_get, hec_get, hOps_u1, hbs_ops, hcs_ops]
        rw [hfe]; exact hcard
    · refine s5_F3A_box_core_W0pos (d := p + q + t + sr + s5ItemsDS b_cur + s5ItemsDS c_in) (u0_box := u0)
        (W0_box := (k0 true + k0 false + ((O true 0).count 1 + (O false 0).count 1)) - u0)
        hM3 hp2 hpq hq3 hqt hMt1 hMpq hDm3 b_cur c_in hblen hclen hb_all hc_all hbd_b hbd_c
        (j true) (j false) d_int eb_int ec_int hdil hebl hecl hdt (by simp [b_cur, bi, D]) (by simp [c_in, ci, D]) hpt
        hebt hect hj hsumf' hu0 (by simp only [Fin.cases_zero] at hu0lt; clear * - hu0lt; omega)
        (by simp only [hOps_u1, hb0_ops, hc0_ops]; simp only [Fin.cases_zero] at hu0lt; clear * - hu0lt; omega)
        (by change Dm + u0 ≤
              (k0 true + k0 false) + (((b_cur[0]'(s5_lt0 hblen hM3)).ops ++ (c_in[0]'(s5_lt0 hclen hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length +
              ((List.finRange (n + 2)).map (fun u : Fin (n + 2) =>
                (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) +
                (((b_cur[u.val + 1]'(s5_succ_lt hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).ops).filter
                  (fun op => decide (s5OpDF op = 1))).length)).sum
            rw [hsum_w_eq]; exact hcap)
        (fun u => by dsimp only; simp only [hOps_o2, hOps_has2, hb0_ops, hc0_ops, hbs_ops, hcs_ops]; exact ho u)
        hcost' rfl
  rcases hcert n hblen hclen hebl hecl with ⟨m, P, tg, hlen, hd0, hforb, hm, hF0, hF1, hF2, hW⟩
  have hO_eq : ∀ s i, (if s then b_cur[i.val]'(by omega) else c_in[i.val]'(by omega)).ops.map s5OpDF = O s i := fun s i => by
    cases s
    · simp only [Bool.false_eq_true, ↓reduceIte, hc_ops i]
    · simp only [↓reduceIte, hb_ops i]
  exact ⟨m, P, tg, fun s i => by rw [← hO_eq s i]; exact hlen s i, hd0, hforb, hm,
    by simpa only [hO_eq] using hF0, by simpa only [hO_eq] using hF1, by simpa only [hO_eq] using hF2,
    fun k => by simpa only [heb_get, hec_get] using hW k⟩

end OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2

theorem OMA.solution : OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1.H2 :=
  OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2.main_proof
